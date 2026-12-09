// Lean compiler output
// Module: Lean.Data.Markdown.Block
// Imports: public import Init.Data.Hashable public import Std.Data.HashMap public import Init.Data.String.Subslice public import Init.Data.String.Lemmas.Order import Init.Data.String.OrderInstances import Init.Data.String.Iterate import Init.While import Init.Data.String.TakeDrop public import Init.Data.String.FindPos public import Lean.Data.Markdown.Inline public import Lean.Data.Markdown.InlineSource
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Inline_extentOf_x3f___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_span___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_LinkDestination_extent___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Nat_sub___boxed(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_add___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object*);
lean_object* l_Lean_Markdown_InlineSource_ofLines(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_instDecidableEqColumns_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instDecidableEqColumns_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_instDecidableEqColumns(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instDecidableEqColumns___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Markdown_instReprColumns_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "count"};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Markdown_instReprColumns_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__7;
static const lean_string_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Markdown_instReprColumns_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__9;
static lean_once_cell_t l_Lean_Markdown_instReprColumns_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__10;
static const lean_ctor_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Markdown_instReprColumns_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Markdown_instReprColumns_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprColumns_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprColumns_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprColumns_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instReprColumns___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instReprColumns_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instReprColumns___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprColumns___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instReprColumns = (const lean_object*)&l_Lean_Markdown_instReprColumns___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedColumns_default;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedColumns;
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instOfNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instOfNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instLE;
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instLT;
LEAN_EXPORT uint8_t l_Lean_Markdown_Columns_instDecidableLe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instDecidableLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_Columns_instDecidableLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instDecidableLt___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_Columns_instAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Columns_instAdd___closed__0 = (const lean_object*)&l_Lean_Markdown_Columns_instAdd___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_Columns_instAdd = (const lean_object*)&l_Lean_Markdown_Columns_instAdd___closed__0_value;
static const lean_closure_object l_Lean_Markdown_Columns_instSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_sub___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Columns_instSub___closed__0 = (const lean_object*)&l_Lean_Markdown_Columns_instSub___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_Columns_instSub = (const lean_object*)&l_Lean_Markdown_Columns_instSub___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_space(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_space___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_tabWidth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_tabWidth___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_tab(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_tab___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_star_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_star_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_star_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_star_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_hyphen_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_hyphen_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_hyphen_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_hyphen_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_plus_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_plus_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_plus_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_plus_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_instReprBulletKind_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Markdown.BulletKind.star"};
static const lean_object* l_Lean_Markdown_instReprBulletKind_repr___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_instReprBulletKind_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instReprBulletKind_repr___closed__1 = (const lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__1_value;
static const lean_string_object l_Lean_Markdown_instReprBulletKind_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Markdown.BulletKind.hyphen"};
static const lean_object* l_Lean_Markdown_instReprBulletKind_repr___closed__2 = (const lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__2_value;
static const lean_ctor_object l_Lean_Markdown_instReprBulletKind_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__2_value)}};
static const lean_object* l_Lean_Markdown_instReprBulletKind_repr___closed__3 = (const lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__3_value;
static const lean_string_object l_Lean_Markdown_instReprBulletKind_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Markdown.BulletKind.plus"};
static const lean_object* l_Lean_Markdown_instReprBulletKind_repr___closed__4 = (const lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__4_value;
static const lean_ctor_object l_Lean_Markdown_instReprBulletKind_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__4_value)}};
static const lean_object* l_Lean_Markdown_instReprBulletKind_repr___closed__5 = (const lean_object*)&l_Lean_Markdown_instReprBulletKind_repr___closed__5_value;
static lean_once_cell_t l_Lean_Markdown_instReprBulletKind_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprBulletKind_repr___closed__6;
static lean_once_cell_t l_Lean_Markdown_instReprBulletKind_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprBulletKind_repr___closed__7;
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprBulletKind_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprBulletKind_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instReprBulletKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instReprBulletKind_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instReprBulletKind___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprBulletKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instReprBulletKind = (const lean_object*)&l_Lean_Markdown_instReprBulletKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqBulletKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqBulletKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instBEqBulletKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instBEqBulletKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instBEqBulletKind___closed__0 = (const lean_object*)&l_Lean_Markdown_instBEqBulletKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instBEqBulletKind = (const lean_object*)&l_Lean_Markdown_instBEqBulletKind___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableBulletKind_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableBulletKind_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Markdown_instHashableBulletKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instHashableBulletKind_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instHashableBulletKind___closed__0 = (const lean_object*)&l_Lean_Markdown_instHashableBulletKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instHashableBulletKind = (const lean_object*)&l_Lean_Markdown_instHashableBulletKind___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_dot_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_dot_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_dot_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_dot_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_rparen_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_rparen_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_rparen_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_rparen_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_instReprOrderedDelim_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Markdown.OrderedDelim.dot"};
static const lean_object* l_Lean_Markdown_instReprOrderedDelim_repr___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprOrderedDelim_repr___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_instReprOrderedDelim_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprOrderedDelim_repr___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instReprOrderedDelim_repr___closed__1 = (const lean_object*)&l_Lean_Markdown_instReprOrderedDelim_repr___closed__1_value;
static const lean_string_object l_Lean_Markdown_instReprOrderedDelim_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Markdown.OrderedDelim.rparen"};
static const lean_object* l_Lean_Markdown_instReprOrderedDelim_repr___closed__2 = (const lean_object*)&l_Lean_Markdown_instReprOrderedDelim_repr___closed__2_value;
static const lean_ctor_object l_Lean_Markdown_instReprOrderedDelim_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprOrderedDelim_repr___closed__2_value)}};
static const lean_object* l_Lean_Markdown_instReprOrderedDelim_repr___closed__3 = (const lean_object*)&l_Lean_Markdown_instReprOrderedDelim_repr___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprOrderedDelim_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprOrderedDelim_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instReprOrderedDelim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instReprOrderedDelim_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instReprOrderedDelim___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprOrderedDelim___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instReprOrderedDelim = (const lean_object*)&l_Lean_Markdown_instReprOrderedDelim___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqOrderedDelim_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqOrderedDelim_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instBEqOrderedDelim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instBEqOrderedDelim_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instBEqOrderedDelim___closed__0 = (const lean_object*)&l_Lean_Markdown_instBEqOrderedDelim___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instBEqOrderedDelim = (const lean_object*)&l_Lean_Markdown_instBEqOrderedDelim___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableOrderedDelim_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableOrderedDelim_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Markdown_instHashableOrderedDelim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instHashableOrderedDelim_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instHashableOrderedDelim___closed__0 = (const lean_object*)&l_Lean_Markdown_instHashableOrderedDelim___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instHashableOrderedDelim = (const lean_object*)&l_Lean_Markdown_instHashableOrderedDelim___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_bullet_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_bullet_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ordered_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ordered_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_instReprListKind_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Markdown.ListKind.bullet"};
static const lean_object* l_Lean_Markdown_instReprListKind_repr___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_instReprListKind_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instReprListKind_repr___closed__1 = (const lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__1_value;
static const lean_ctor_object l_Lean_Markdown_instReprListKind_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_instReprListKind_repr___closed__2 = (const lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__2_value;
static const lean_string_object l_Lean_Markdown_instReprListKind_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Markdown.ListKind.ordered"};
static const lean_object* l_Lean_Markdown_instReprListKind_repr___closed__3 = (const lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__3_value;
static const lean_ctor_object l_Lean_Markdown_instReprListKind_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__3_value)}};
static const lean_object* l_Lean_Markdown_instReprListKind_repr___closed__4 = (const lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__4_value;
static const lean_ctor_object l_Lean_Markdown_instReprListKind_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_instReprListKind_repr___closed__5 = (const lean_object*)&l_Lean_Markdown_instReprListKind_repr___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprListKind_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprListKind_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instReprListKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instReprListKind_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instReprListKind___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprListKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instReprListKind = (const lean_object*)&l_Lean_Markdown_instReprListKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqListKind_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqListKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instBEqListKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instBEqListKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instBEqListKind___closed__0 = (const lean_object*)&l_Lean_Markdown_instBEqListKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instBEqListKind = (const lean_object*)&l_Lean_Markdown_instBEqListKind___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableListKind_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableListKind_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Markdown_instHashableListKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instHashableListKind_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instHashableListKind___closed__0 = (const lean_object*)&l_Lean_Markdown_instHashableListKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instHashableListKind = (const lean_object*)&l_Lean_Markdown_instHashableListKind___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_backtick_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_backtick_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_backtick_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_backtick_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_tilde_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_tilde_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_tilde_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_tilde_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_instReprFenceChar_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Markdown.FenceChar.backtick"};
static const lean_object* l_Lean_Markdown_instReprFenceChar_repr___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprFenceChar_repr___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_instReprFenceChar_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprFenceChar_repr___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instReprFenceChar_repr___closed__1 = (const lean_object*)&l_Lean_Markdown_instReprFenceChar_repr___closed__1_value;
static const lean_string_object l_Lean_Markdown_instReprFenceChar_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Markdown.FenceChar.tilde"};
static const lean_object* l_Lean_Markdown_instReprFenceChar_repr___closed__2 = (const lean_object*)&l_Lean_Markdown_instReprFenceChar_repr___closed__2_value;
static const lean_ctor_object l_Lean_Markdown_instReprFenceChar_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprFenceChar_repr___closed__2_value)}};
static const lean_object* l_Lean_Markdown_instReprFenceChar_repr___closed__3 = (const lean_object*)&l_Lean_Markdown_instReprFenceChar_repr___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprFenceChar_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprFenceChar_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instReprFenceChar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instReprFenceChar_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instReprFenceChar___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprFenceChar___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instReprFenceChar = (const lean_object*)&l_Lean_Markdown_instReprFenceChar___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqFenceChar_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqFenceChar_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instBEqFenceChar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instBEqFenceChar_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instBEqFenceChar___closed__0 = (const lean_object*)&l_Lean_Markdown_instBEqFenceChar___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instBEqFenceChar = (const lean_object*)&l_Lean_Markdown_instBEqFenceChar___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableFenceChar_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableFenceChar_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Markdown_instHashableFenceChar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instHashableFenceChar_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instHashableFenceChar___closed__0 = (const lean_object*)&l_Lean_Markdown_instHashableFenceChar___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instHashableFenceChar = (const lean_object*)&l_Lean_Markdown_instHashableFenceChar___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Markdown_instInhabitedFenceChar_default;
LEAN_EXPORT uint8_t l_Lean_Markdown_instInhabitedFenceChar;
static const lean_ctor_object l_Lean_Markdown_FenceChar_ofChar_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_FenceChar_ofChar_x3f___closed__0 = (const lean_object*)&l_Lean_Markdown_FenceChar_ofChar_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_FenceChar_ofChar_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_FenceChar_ofChar_x3f___closed__1 = (const lean_object*)&l_Lean_Markdown_FenceChar_ofChar_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ofChar_x3f(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ofChar_x3f___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Lean_Markdown_FenceChar_toChar(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_toChar___boxed(lean_object*);
static const lean_ctor_object l_Lean_Markdown_instInhabitedFenceInfo_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_instInhabitedFenceInfo_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedVerbatimLine_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedVerbatimLine_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedVerbatimLine(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedVerbatimLine___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Markdown_VerbatimLine_text_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_VerbatimLine_text___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Markdown_VerbatimLine_text___closed__0 = (const lean_object*)&l_Lean_Markdown_VerbatimLine_text___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_VerbatimLine_text(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_VerbatimLine_text___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_paragraph_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_paragraph_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_paragraph_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_atxHeading_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_atxHeading_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_atxHeading_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_setextHeading_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_setextHeading_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_setextHeading_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_fencedCode_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_fencedCode_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_fencedCode_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_indentedCode_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_indentedCode_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_indentedCode_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_html_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_html_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_html_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_blockquote_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_blockquote_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_blockquote_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_list_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_list_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_list_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_listItem_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_listItem_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_listItem_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_linkRefDef_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_linkRefDef_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_linkRefDef_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_thematicBreak_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_thematicBreak_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_thematicBreak_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_instInhabitedRaw_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_instInhabitedRaw_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_instInhabitedRaw(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_instInhabitedRaw___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_ListKind_sameKind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_sameKind___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_paragraph_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_paragraph_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_paragraph_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_atxHeading_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_atxHeading_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_atxHeading_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_setextHeading_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_setextHeading_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_setextHeading_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_fencedCode_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_fencedCode_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_fencedCode_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_indentedCode_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_indentedCode_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_indentedCode_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_html_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_html_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_html_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_blockquote_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_blockquote_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_blockquote_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_list_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_list_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_list_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_listItem_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_listItem_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_listItem_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_linkRefDef_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_linkRefDef_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_linkRefDef_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_thematicBreak_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_thematicBreak_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_thematicBreak_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Markdown_instInhabitedBlock_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Markdown_instInhabitedBlock_default___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_instInhabitedBlock_default___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_instInhabitedBlock_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_instInhabitedBlock_default___redArg___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instInhabitedBlock_default___redArg___closed__1 = (const lean_object*)&l_Lean_Markdown_instInhabitedBlock_default___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_instInhabitedBlock_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedBlock_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___boxed(lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_extent_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_extent_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_instDecidableEqColumns_decEq(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
uint8_t v___x_3_; 
v___x_3_ = lean_nat_dec_eq(v_x_1_, v_x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instDecidableEqColumns_decEq___boxed(lean_object* v_x_4_, lean_object* v_x_5_){
_start:
{
uint8_t v_res_6_; lean_object* v_r_7_; 
v_res_6_ = l_Lean_Markdown_instDecidableEqColumns_decEq(v_x_4_, v_x_5_);
lean_dec(v_x_5_);
lean_dec(v_x_4_);
v_r_7_ = lean_box(v_res_6_);
return v_r_7_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_instDecidableEqColumns(lean_object* v_x_8_, lean_object* v_x_9_){
_start:
{
uint8_t v___x_10_; 
v___x_10_ = lean_nat_dec_eq(v_x_8_, v_x_9_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instDecidableEqColumns___boxed(lean_object* v_x_11_, lean_object* v_x_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_Lean_Markdown_instDecidableEqColumns(v_x_11_, v_x_12_);
lean_dec(v_x_12_);
lean_dec(v_x_11_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Markdown_instReprColumns_repr_spec__0(lean_object* v_a_15_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_nat_to_int(v_a_15_);
return v___x_16_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprColumns_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_30_ = lean_unsigned_to_nat(9u);
v___x_31_ = lean_nat_to_int(v___x_30_);
return v___x_31_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprColumns_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = ((lean_object*)(l_Lean_Markdown_instReprColumns_repr___redArg___closed__0));
v___x_34_ = lean_string_length(v___x_33_);
return v___x_34_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprColumns_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = lean_obj_once(&l_Lean_Markdown_instReprColumns_repr___redArg___closed__9, &l_Lean_Markdown_instReprColumns_repr___redArg___closed__9_once, _init_l_Lean_Markdown_instReprColumns_repr___redArg___closed__9);
v___x_36_ = lean_nat_to_int(v___x_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprColumns_repr___redArg(lean_object* v_x_41_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; uint8_t v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_42_ = ((lean_object*)(l_Lean_Markdown_instReprColumns_repr___redArg___closed__6));
v___x_43_ = lean_obj_once(&l_Lean_Markdown_instReprColumns_repr___redArg___closed__7, &l_Lean_Markdown_instReprColumns_repr___redArg___closed__7_once, _init_l_Lean_Markdown_instReprColumns_repr___redArg___closed__7);
v___x_44_ = l_Nat_reprFast(v_x_41_);
v___x_45_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_45_, 0, v___x_44_);
v___x_46_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_46_, 0, v___x_43_);
lean_ctor_set(v___x_46_, 1, v___x_45_);
v___x_47_ = 0;
v___x_48_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_48_, 0, v___x_46_);
lean_ctor_set_uint8(v___x_48_, sizeof(void*)*1, v___x_47_);
v___x_49_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_49_, 0, v___x_42_);
lean_ctor_set(v___x_49_, 1, v___x_48_);
v___x_50_ = lean_obj_once(&l_Lean_Markdown_instReprColumns_repr___redArg___closed__10, &l_Lean_Markdown_instReprColumns_repr___redArg___closed__10_once, _init_l_Lean_Markdown_instReprColumns_repr___redArg___closed__10);
v___x_51_ = ((lean_object*)(l_Lean_Markdown_instReprColumns_repr___redArg___closed__11));
v___x_52_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
lean_ctor_set(v___x_52_, 1, v___x_49_);
v___x_53_ = ((lean_object*)(l_Lean_Markdown_instReprColumns_repr___redArg___closed__12));
v___x_54_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_54_, 0, v___x_52_);
lean_ctor_set(v___x_54_, 1, v___x_53_);
v___x_55_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_50_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
v___x_56_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set_uint8(v___x_56_, sizeof(void*)*1, v___x_47_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprColumns_repr___redArg___boxed(lean_object* v_x_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Markdown_instReprColumns_repr___redArg(v_x_57_);
lean_dec(v_x_57_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprColumns_repr(lean_object* v_x_59_, lean_object* v_prec_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lean_Markdown_instReprColumns_repr___redArg(v_x_59_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprColumns_repr___boxed(lean_object* v_x_62_, lean_object* v_prec_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_Markdown_instReprColumns_repr(v_x_62_, v_prec_63_);
lean_dec(v_prec_63_);
lean_dec(v_x_62_);
return v_res_64_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedColumns_default(void){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = lean_unsigned_to_nat(0u);
return v___x_67_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedColumns(void){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = lean_unsigned_to_nat(0u);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instOfNat(lean_object* v_n_69_){
_start:
{
lean_inc(v_n_69_);
return v_n_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instOfNat___boxed(lean_object* v_n_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_Lean_Markdown_Columns_instOfNat(v_n_70_);
lean_dec(v_n_70_);
return v_res_71_;
}
}
static lean_object* _init_l_Lean_Markdown_Columns_instLE(void){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = lean_box(0);
return v___x_72_;
}
}
static lean_object* _init_l_Lean_Markdown_Columns_instLT(void){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lean_box(0);
return v___x_73_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_Columns_instDecidableLe(lean_object* v_a_74_, lean_object* v_b_75_){
_start:
{
uint8_t v___x_76_; 
v___x_76_ = lean_nat_dec_le(v_a_74_, v_b_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instDecidableLe___boxed(lean_object* v_a_77_, lean_object* v_b_78_){
_start:
{
uint8_t v_res_79_; lean_object* v_r_80_; 
v_res_79_ = l_Lean_Markdown_Columns_instDecidableLe(v_a_77_, v_b_78_);
lean_dec(v_b_78_);
lean_dec(v_a_77_);
v_r_80_ = lean_box(v_res_79_);
return v_r_80_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_Columns_instDecidableLt(lean_object* v_a_81_, lean_object* v_b_82_){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v___x_83_ = lean_unsigned_to_nat(1u);
v___x_84_ = lean_nat_add(v_a_81_, v___x_83_);
v___x_85_ = lean_nat_dec_le(v___x_84_, v_b_82_);
lean_dec(v___x_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_instDecidableLt___boxed(lean_object* v_a_86_, lean_object* v_b_87_){
_start:
{
uint8_t v_res_88_; lean_object* v_r_89_; 
v_res_88_ = l_Lean_Markdown_Columns_instDecidableLt(v_a_86_, v_b_87_);
lean_dec(v_b_87_);
lean_dec(v_a_86_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_space(lean_object* v_c_94_){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(1u);
v___x_96_ = lean_nat_add(v_c_94_, v___x_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_space___boxed(lean_object* v_c_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l_Lean_Markdown_Columns_space(v_c_97_);
lean_dec(v_c_97_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_tabWidth(lean_object* v_c_99_){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_100_ = lean_unsigned_to_nat(4u);
v___x_101_ = lean_nat_mod(v_c_99_, v___x_100_);
v___x_102_ = lean_nat_sub(v___x_100_, v___x_101_);
lean_dec(v___x_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_tabWidth___boxed(lean_object* v_c_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_Lean_Markdown_Columns_tabWidth(v_c_103_);
lean_dec(v_c_103_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_tab(lean_object* v_c_105_){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_106_ = lean_unsigned_to_nat(4u);
v___x_107_ = lean_nat_mod(v_c_105_, v___x_106_);
v___x_108_ = lean_nat_sub(v___x_106_, v___x_107_);
lean_dec(v___x_107_);
v___x_109_ = lean_nat_add(v_c_105_, v___x_108_);
lean_dec(v___x_108_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Columns_tab___boxed(lean_object* v_c_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Lean_Markdown_Columns_tab(v_c_110_);
lean_dec(v_c_110_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorIdx___impl(uint8_t v_x_112_){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_113_ = lean_box(v_x_112_);
v___x_114_ = lean_obj_tag_nat(v___x_113_);
lean_dec(v___x_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorIdx___impl___boxed(lean_object* v_x_115_){
_start:
{
uint8_t v_x_4__boxed_116_; lean_object* v_res_117_; 
v_x_4__boxed_116_ = lean_unbox(v_x_115_);
v_res_117_ = l_Lean_Markdown_BulletKind_ctorIdx___impl(v_x_4__boxed_116_);
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorElim___redArg(lean_object* v_k_118_){
_start:
{
lean_inc(v_k_118_);
return v_k_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorElim___redArg___boxed(lean_object* v_k_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Lean_Markdown_BulletKind_ctorElim___redArg(v_k_119_);
lean_dec(v_k_119_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorElim(lean_object* v_motive_121_, lean_object* v_ctorIdx_122_, uint8_t v_t_123_, lean_object* v_h_124_, lean_object* v_k_125_){
_start:
{
lean_inc(v_k_125_);
return v_k_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_ctorElim___boxed(lean_object* v_motive_126_, lean_object* v_ctorIdx_127_, lean_object* v_t_128_, lean_object* v_h_129_, lean_object* v_k_130_){
_start:
{
uint8_t v_t_boxed_131_; lean_object* v_res_132_; 
v_t_boxed_131_ = lean_unbox(v_t_128_);
v_res_132_ = l_Lean_Markdown_BulletKind_ctorElim(v_motive_126_, v_ctorIdx_127_, v_t_boxed_131_, v_h_129_, v_k_130_);
lean_dec(v_k_130_);
lean_dec(v_ctorIdx_127_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_star_elim___redArg(lean_object* v_star_133_){
_start:
{
lean_inc(v_star_133_);
return v_star_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_star_elim___redArg___boxed(lean_object* v_star_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lean_Markdown_BulletKind_star_elim___redArg(v_star_134_);
lean_dec(v_star_134_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_star_elim(lean_object* v_motive_136_, uint8_t v_t_137_, lean_object* v_h_138_, lean_object* v_star_139_){
_start:
{
lean_inc(v_star_139_);
return v_star_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_star_elim___boxed(lean_object* v_motive_140_, lean_object* v_t_141_, lean_object* v_h_142_, lean_object* v_star_143_){
_start:
{
uint8_t v_t_boxed_144_; lean_object* v_res_145_; 
v_t_boxed_144_ = lean_unbox(v_t_141_);
v_res_145_ = l_Lean_Markdown_BulletKind_star_elim(v_motive_140_, v_t_boxed_144_, v_h_142_, v_star_143_);
lean_dec(v_star_143_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_hyphen_elim___redArg(lean_object* v_hyphen_146_){
_start:
{
lean_inc(v_hyphen_146_);
return v_hyphen_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_hyphen_elim___redArg___boxed(lean_object* v_hyphen_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_Markdown_BulletKind_hyphen_elim___redArg(v_hyphen_147_);
lean_dec(v_hyphen_147_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_hyphen_elim(lean_object* v_motive_149_, uint8_t v_t_150_, lean_object* v_h_151_, lean_object* v_hyphen_152_){
_start:
{
lean_inc(v_hyphen_152_);
return v_hyphen_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_hyphen_elim___boxed(lean_object* v_motive_153_, lean_object* v_t_154_, lean_object* v_h_155_, lean_object* v_hyphen_156_){
_start:
{
uint8_t v_t_boxed_157_; lean_object* v_res_158_; 
v_t_boxed_157_ = lean_unbox(v_t_154_);
v_res_158_ = l_Lean_Markdown_BulletKind_hyphen_elim(v_motive_153_, v_t_boxed_157_, v_h_155_, v_hyphen_156_);
lean_dec(v_hyphen_156_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_plus_elim___redArg(lean_object* v_plus_159_){
_start:
{
lean_inc(v_plus_159_);
return v_plus_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_plus_elim___redArg___boxed(lean_object* v_plus_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l_Lean_Markdown_BulletKind_plus_elim___redArg(v_plus_160_);
lean_dec(v_plus_160_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_plus_elim(lean_object* v_motive_162_, uint8_t v_t_163_, lean_object* v_h_164_, lean_object* v_plus_165_){
_start:
{
lean_inc(v_plus_165_);
return v_plus_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BulletKind_plus_elim___boxed(lean_object* v_motive_166_, lean_object* v_t_167_, lean_object* v_h_168_, lean_object* v_plus_169_){
_start:
{
uint8_t v_t_boxed_170_; lean_object* v_res_171_; 
v_t_boxed_170_ = lean_unbox(v_t_167_);
v_res_171_ = l_Lean_Markdown_BulletKind_plus_elim(v_motive_166_, v_t_boxed_170_, v_h_168_, v_plus_169_);
lean_dec(v_plus_169_);
return v_res_171_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6(void){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_181_ = lean_unsigned_to_nat(2u);
v___x_182_ = lean_nat_to_int(v___x_181_);
return v___x_182_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7(void){
_start:
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = lean_unsigned_to_nat(1u);
v___x_184_ = lean_nat_to_int(v___x_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprBulletKind_repr(uint8_t v_x_185_, lean_object* v_prec_186_){
_start:
{
lean_object* v___y_188_; lean_object* v___y_195_; lean_object* v___y_202_; 
switch(v_x_185_)
{
case 0:
{
lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_208_ = lean_unsigned_to_nat(1024u);
v___x_209_ = lean_nat_dec_le(v___x_208_, v_prec_186_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; 
v___x_210_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_188_ = v___x_210_;
goto v___jp_187_;
}
else
{
lean_object* v___x_211_; 
v___x_211_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_188_ = v___x_211_;
goto v___jp_187_;
}
}
case 1:
{
lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_212_ = lean_unsigned_to_nat(1024u);
v___x_213_ = lean_nat_dec_le(v___x_212_, v_prec_186_);
if (v___x_213_ == 0)
{
lean_object* v___x_214_; 
v___x_214_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_195_ = v___x_214_;
goto v___jp_194_;
}
else
{
lean_object* v___x_215_; 
v___x_215_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_195_ = v___x_215_;
goto v___jp_194_;
}
}
default: 
{
lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_216_ = lean_unsigned_to_nat(1024u);
v___x_217_ = lean_nat_dec_le(v___x_216_, v_prec_186_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; 
v___x_218_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_202_ = v___x_218_;
goto v___jp_201_;
}
else
{
lean_object* v___x_219_; 
v___x_219_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_202_ = v___x_219_;
goto v___jp_201_;
}
}
}
v___jp_187_:
{
lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_189_ = ((lean_object*)(l_Lean_Markdown_instReprBulletKind_repr___closed__1));
lean_inc(v___y_188_);
v___x_190_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_190_, 0, v___y_188_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
v___x_191_ = 0;
v___x_192_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_192_, 0, v___x_190_);
lean_ctor_set_uint8(v___x_192_, sizeof(void*)*1, v___x_191_);
v___x_193_ = l_Repr_addAppParen(v___x_192_, v_prec_186_);
return v___x_193_;
}
v___jp_194_:
{
lean_object* v___x_196_; lean_object* v___x_197_; uint8_t v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_196_ = ((lean_object*)(l_Lean_Markdown_instReprBulletKind_repr___closed__3));
lean_inc(v___y_195_);
v___x_197_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_197_, 0, v___y_195_);
lean_ctor_set(v___x_197_, 1, v___x_196_);
v___x_198_ = 0;
v___x_199_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_199_, 0, v___x_197_);
lean_ctor_set_uint8(v___x_199_, sizeof(void*)*1, v___x_198_);
v___x_200_ = l_Repr_addAppParen(v___x_199_, v_prec_186_);
return v___x_200_;
}
v___jp_201_:
{
lean_object* v___x_203_; lean_object* v___x_204_; uint8_t v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_203_ = ((lean_object*)(l_Lean_Markdown_instReprBulletKind_repr___closed__5));
lean_inc(v___y_202_);
v___x_204_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_204_, 0, v___y_202_);
lean_ctor_set(v___x_204_, 1, v___x_203_);
v___x_205_ = 0;
v___x_206_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_206_, 0, v___x_204_);
lean_ctor_set_uint8(v___x_206_, sizeof(void*)*1, v___x_205_);
v___x_207_ = l_Repr_addAppParen(v___x_206_, v_prec_186_);
return v___x_207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprBulletKind_repr___boxed(lean_object* v_x_220_, lean_object* v_prec_221_){
_start:
{
uint8_t v_x_171__boxed_222_; lean_object* v_res_223_; 
v_x_171__boxed_222_ = lean_unbox(v_x_220_);
v_res_223_ = l_Lean_Markdown_instReprBulletKind_repr(v_x_171__boxed_222_, v_prec_221_);
lean_dec(v_prec_221_);
return v_res_223_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqBulletKind_beq(uint8_t v_x_226_, uint8_t v_y_227_){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; 
v___x_228_ = lean_box(v_x_226_);
v___x_229_ = lean_obj_tag_nat(v___x_228_);
lean_dec(v___x_228_);
v___x_230_ = lean_box(v_y_227_);
v___x_231_ = lean_obj_tag_nat(v___x_230_);
lean_dec(v___x_230_);
v___x_232_ = lean_nat_dec_eq(v___x_229_, v___x_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqBulletKind_beq___boxed(lean_object* v_x_233_, lean_object* v_y_234_){
_start:
{
uint8_t v_x_24__boxed_235_; uint8_t v_y_25__boxed_236_; uint8_t v_res_237_; lean_object* v_r_238_; 
v_x_24__boxed_235_ = lean_unbox(v_x_233_);
v_y_25__boxed_236_ = lean_unbox(v_y_234_);
v_res_237_ = l_Lean_Markdown_instBEqBulletKind_beq(v_x_24__boxed_235_, v_y_25__boxed_236_);
v_r_238_ = lean_box(v_res_237_);
return v_r_238_;
}
}
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableBulletKind_hash(uint8_t v_x_241_){
_start:
{
switch(v_x_241_)
{
case 0:
{
uint64_t v___x_242_; 
v___x_242_ = 0ULL;
return v___x_242_;
}
case 1:
{
uint64_t v___x_243_; 
v___x_243_ = 1ULL;
return v___x_243_;
}
default: 
{
uint64_t v___x_244_; 
v___x_244_ = 2ULL;
return v___x_244_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableBulletKind_hash___boxed(lean_object* v_x_245_){
_start:
{
uint8_t v_x_40__boxed_246_; uint64_t v_res_247_; lean_object* v_r_248_; 
v_x_40__boxed_246_ = lean_unbox(v_x_245_);
v_res_247_ = l_Lean_Markdown_instHashableBulletKind_hash(v_x_40__boxed_246_);
v_r_248_ = lean_box_uint64(v_res_247_);
return v_r_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorIdx___impl(uint8_t v_x_251_){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_252_ = lean_box(v_x_251_);
v___x_253_ = lean_obj_tag_nat(v___x_252_);
lean_dec(v___x_252_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorIdx___impl___boxed(lean_object* v_x_254_){
_start:
{
uint8_t v_x_4__boxed_255_; lean_object* v_res_256_; 
v_x_4__boxed_255_ = lean_unbox(v_x_254_);
v_res_256_ = l_Lean_Markdown_OrderedDelim_ctorIdx___impl(v_x_4__boxed_255_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorElim___redArg(lean_object* v_k_257_){
_start:
{
lean_inc(v_k_257_);
return v_k_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorElim___redArg___boxed(lean_object* v_k_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_Markdown_OrderedDelim_ctorElim___redArg(v_k_258_);
lean_dec(v_k_258_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorElim(lean_object* v_motive_260_, lean_object* v_ctorIdx_261_, uint8_t v_t_262_, lean_object* v_h_263_, lean_object* v_k_264_){
_start:
{
lean_inc(v_k_264_);
return v_k_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_ctorElim___boxed(lean_object* v_motive_265_, lean_object* v_ctorIdx_266_, lean_object* v_t_267_, lean_object* v_h_268_, lean_object* v_k_269_){
_start:
{
uint8_t v_t_boxed_270_; lean_object* v_res_271_; 
v_t_boxed_270_ = lean_unbox(v_t_267_);
v_res_271_ = l_Lean_Markdown_OrderedDelim_ctorElim(v_motive_265_, v_ctorIdx_266_, v_t_boxed_270_, v_h_268_, v_k_269_);
lean_dec(v_k_269_);
lean_dec(v_ctorIdx_266_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_dot_elim___redArg(lean_object* v_dot_272_){
_start:
{
lean_inc(v_dot_272_);
return v_dot_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_dot_elim___redArg___boxed(lean_object* v_dot_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_Markdown_OrderedDelim_dot_elim___redArg(v_dot_273_);
lean_dec(v_dot_273_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_dot_elim(lean_object* v_motive_275_, uint8_t v_t_276_, lean_object* v_h_277_, lean_object* v_dot_278_){
_start:
{
lean_inc(v_dot_278_);
return v_dot_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_dot_elim___boxed(lean_object* v_motive_279_, lean_object* v_t_280_, lean_object* v_h_281_, lean_object* v_dot_282_){
_start:
{
uint8_t v_t_boxed_283_; lean_object* v_res_284_; 
v_t_boxed_283_ = lean_unbox(v_t_280_);
v_res_284_ = l_Lean_Markdown_OrderedDelim_dot_elim(v_motive_279_, v_t_boxed_283_, v_h_281_, v_dot_282_);
lean_dec(v_dot_282_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_rparen_elim___redArg(lean_object* v_rparen_285_){
_start:
{
lean_inc(v_rparen_285_);
return v_rparen_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_rparen_elim___redArg___boxed(lean_object* v_rparen_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_Lean_Markdown_OrderedDelim_rparen_elim___redArg(v_rparen_286_);
lean_dec(v_rparen_286_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_rparen_elim(lean_object* v_motive_288_, uint8_t v_t_289_, lean_object* v_h_290_, lean_object* v_rparen_291_){
_start:
{
lean_inc(v_rparen_291_);
return v_rparen_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OrderedDelim_rparen_elim___boxed(lean_object* v_motive_292_, lean_object* v_t_293_, lean_object* v_h_294_, lean_object* v_rparen_295_){
_start:
{
uint8_t v_t_boxed_296_; lean_object* v_res_297_; 
v_t_boxed_296_ = lean_unbox(v_t_293_);
v_res_297_ = l_Lean_Markdown_OrderedDelim_rparen_elim(v_motive_292_, v_t_boxed_296_, v_h_294_, v_rparen_295_);
lean_dec(v_rparen_295_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprOrderedDelim_repr(uint8_t v_x_304_, lean_object* v_prec_305_){
_start:
{
lean_object* v___y_307_; lean_object* v___y_314_; 
if (v_x_304_ == 0)
{
lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_320_ = lean_unsigned_to_nat(1024u);
v___x_321_ = lean_nat_dec_le(v___x_320_, v_prec_305_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; 
v___x_322_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_307_ = v___x_322_;
goto v___jp_306_;
}
else
{
lean_object* v___x_323_; 
v___x_323_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_307_ = v___x_323_;
goto v___jp_306_;
}
}
else
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = lean_unsigned_to_nat(1024u);
v___x_325_ = lean_nat_dec_le(v___x_324_, v_prec_305_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; 
v___x_326_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_314_ = v___x_326_;
goto v___jp_313_;
}
else
{
lean_object* v___x_327_; 
v___x_327_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_314_ = v___x_327_;
goto v___jp_313_;
}
}
v___jp_306_:
{
lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_308_ = ((lean_object*)(l_Lean_Markdown_instReprOrderedDelim_repr___closed__1));
lean_inc(v___y_307_);
v___x_309_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_309_, 0, v___y_307_);
lean_ctor_set(v___x_309_, 1, v___x_308_);
v___x_310_ = 0;
v___x_311_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_311_, 0, v___x_309_);
lean_ctor_set_uint8(v___x_311_, sizeof(void*)*1, v___x_310_);
v___x_312_ = l_Repr_addAppParen(v___x_311_, v_prec_305_);
return v___x_312_;
}
v___jp_313_:
{
lean_object* v___x_315_; lean_object* v___x_316_; uint8_t v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_315_ = ((lean_object*)(l_Lean_Markdown_instReprOrderedDelim_repr___closed__3));
lean_inc(v___y_314_);
v___x_316_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_316_, 0, v___y_314_);
lean_ctor_set(v___x_316_, 1, v___x_315_);
v___x_317_ = 0;
v___x_318_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_318_, 0, v___x_316_);
lean_ctor_set_uint8(v___x_318_, sizeof(void*)*1, v___x_317_);
v___x_319_ = l_Repr_addAppParen(v___x_318_, v_prec_305_);
return v___x_319_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprOrderedDelim_repr___boxed(lean_object* v_x_328_, lean_object* v_prec_329_){
_start:
{
uint8_t v_x_113__boxed_330_; lean_object* v_res_331_; 
v_x_113__boxed_330_ = lean_unbox(v_x_328_);
v_res_331_ = l_Lean_Markdown_instReprOrderedDelim_repr(v_x_113__boxed_330_, v_prec_329_);
lean_dec(v_prec_329_);
return v_res_331_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqOrderedDelim_beq(uint8_t v_x_334_, uint8_t v_y_335_){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; uint8_t v___x_340_; 
v___x_336_ = lean_box(v_x_334_);
v___x_337_ = lean_obj_tag_nat(v___x_336_);
lean_dec(v___x_336_);
v___x_338_ = lean_box(v_y_335_);
v___x_339_ = lean_obj_tag_nat(v___x_338_);
lean_dec(v___x_338_);
v___x_340_ = lean_nat_dec_eq(v___x_337_, v___x_339_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqOrderedDelim_beq___boxed(lean_object* v_x_341_, lean_object* v_y_342_){
_start:
{
uint8_t v_x_24__boxed_343_; uint8_t v_y_25__boxed_344_; uint8_t v_res_345_; lean_object* v_r_346_; 
v_x_24__boxed_343_ = lean_unbox(v_x_341_);
v_y_25__boxed_344_ = lean_unbox(v_y_342_);
v_res_345_ = l_Lean_Markdown_instBEqOrderedDelim_beq(v_x_24__boxed_343_, v_y_25__boxed_344_);
v_r_346_ = lean_box(v_res_345_);
return v_r_346_;
}
}
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableOrderedDelim_hash(uint8_t v_x_349_){
_start:
{
if (v_x_349_ == 0)
{
uint64_t v___x_350_; 
v___x_350_ = 0ULL;
return v___x_350_;
}
else
{
uint64_t v___x_351_; 
v___x_351_ = 1ULL;
return v___x_351_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableOrderedDelim_hash___boxed(lean_object* v_x_352_){
_start:
{
uint8_t v_x_28__boxed_353_; uint64_t v_res_354_; lean_object* v_r_355_; 
v_x_28__boxed_353_ = lean_unbox(v_x_352_);
v_res_354_ = l_Lean_Markdown_instHashableOrderedDelim_hash(v_x_28__boxed_353_);
v_r_355_ = lean_box_uint64(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorIdx___impl(lean_object* v_x_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = lean_obj_tag_nat(v_x_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorIdx___impl___boxed(lean_object* v_x_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l_Lean_Markdown_ListKind_ctorIdx___impl(v_x_360_);
lean_dec_ref(v_x_360_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorElim___redArg(lean_object* v_t_362_, lean_object* v_k_363_){
_start:
{
if (lean_obj_tag(v_t_362_) == 0)
{
uint8_t v_kind_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v_kind_364_ = lean_ctor_get_uint8(v_t_362_, 0);
lean_dec_ref_known(v_t_362_, 0);
v___x_365_ = lean_box(v_kind_364_);
v___x_366_ = lean_apply_1(v_k_363_, v___x_365_);
return v___x_366_;
}
else
{
lean_object* v_start_367_; uint8_t v_delim_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v_start_367_ = lean_ctor_get(v_t_362_, 0);
lean_inc(v_start_367_);
v_delim_368_ = lean_ctor_get_uint8(v_t_362_, sizeof(void*)*1);
lean_dec_ref_known(v_t_362_, 1);
v___x_369_ = lean_box(v_delim_368_);
v___x_370_ = lean_apply_2(v_k_363_, v_start_367_, v___x_369_);
return v___x_370_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorElim(lean_object* v_motive_371_, lean_object* v_ctorIdx_372_, lean_object* v_t_373_, lean_object* v_h_374_, lean_object* v_k_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l_Lean_Markdown_ListKind_ctorElim___redArg(v_t_373_, v_k_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ctorElim___boxed(lean_object* v_motive_377_, lean_object* v_ctorIdx_378_, lean_object* v_t_379_, lean_object* v_h_380_, lean_object* v_k_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Lean_Markdown_ListKind_ctorElim(v_motive_377_, v_ctorIdx_378_, v_t_379_, v_h_380_, v_k_381_);
lean_dec(v_ctorIdx_378_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_bullet_elim___redArg(lean_object* v_t_383_, lean_object* v_bullet_384_){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = l_Lean_Markdown_ListKind_ctorElim___redArg(v_t_383_, v_bullet_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_bullet_elim(lean_object* v_motive_386_, lean_object* v_t_387_, lean_object* v_h_388_, lean_object* v_bullet_389_){
_start:
{
lean_object* v___x_390_; 
v___x_390_ = l_Lean_Markdown_ListKind_ctorElim___redArg(v_t_387_, v_bullet_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ordered_elim___redArg(lean_object* v_t_391_, lean_object* v_ordered_392_){
_start:
{
lean_object* v___x_393_; 
v___x_393_ = l_Lean_Markdown_ListKind_ctorElim___redArg(v_t_391_, v_ordered_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_ordered_elim(lean_object* v_motive_394_, lean_object* v_t_395_, lean_object* v_h_396_, lean_object* v_ordered_397_){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l_Lean_Markdown_ListKind_ctorElim___redArg(v_t_395_, v_ordered_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprListKind_repr(lean_object* v_x_411_, lean_object* v_prec_412_){
_start:
{
if (lean_obj_tag(v_x_411_) == 0)
{
uint8_t v_kind_413_; lean_object* v___y_415_; lean_object* v___x_424_; uint8_t v___x_425_; 
v_kind_413_ = lean_ctor_get_uint8(v_x_411_, 0);
lean_dec_ref_known(v_x_411_, 0);
v___x_424_ = lean_unsigned_to_nat(1024u);
v___x_425_ = lean_nat_dec_le(v___x_424_, v_prec_412_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; 
v___x_426_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_415_ = v___x_426_;
goto v___jp_414_;
}
else
{
lean_object* v___x_427_; 
v___x_427_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_415_ = v___x_427_;
goto v___jp_414_;
}
v___jp_414_:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_416_ = ((lean_object*)(l_Lean_Markdown_instReprListKind_repr___closed__2));
v___x_417_ = lean_unsigned_to_nat(1024u);
v___x_418_ = l_Lean_Markdown_instReprBulletKind_repr(v_kind_413_, v___x_417_);
v___x_419_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_419_, 0, v___x_416_);
lean_ctor_set(v___x_419_, 1, v___x_418_);
lean_inc(v___y_415_);
v___x_420_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_420_, 0, v___y_415_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
v___x_421_ = 0;
v___x_422_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set_uint8(v___x_422_, sizeof(void*)*1, v___x_421_);
v___x_423_ = l_Repr_addAppParen(v___x_422_, v_prec_412_);
return v___x_423_;
}
}
else
{
lean_object* v_start_428_; uint8_t v_delim_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_454_; 
v_start_428_ = lean_ctor_get(v_x_411_, 0);
v_delim_429_ = lean_ctor_get_uint8(v_x_411_, sizeof(void*)*1);
v_isSharedCheck_454_ = !lean_is_exclusive(v_x_411_);
if (v_isSharedCheck_454_ == 0)
{
v___x_431_ = v_x_411_;
v_isShared_432_ = v_isSharedCheck_454_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_start_428_);
lean_dec(v_x_411_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_454_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v___y_434_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_450_ = lean_unsigned_to_nat(1024u);
v___x_451_ = lean_nat_dec_le(v___x_450_, v_prec_412_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; 
v___x_452_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_434_ = v___x_452_;
goto v___jp_433_;
}
else
{
lean_object* v___x_453_; 
v___x_453_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_434_ = v___x_453_;
goto v___jp_433_;
}
v___jp_433_:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v___x_445_; lean_object* v___x_447_; 
v___x_435_ = lean_box(1);
v___x_436_ = ((lean_object*)(l_Lean_Markdown_instReprListKind_repr___closed__5));
v___x_437_ = l_Nat_reprFast(v_start_428_);
lean_dec(v_start_428_);
v___x_438_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
v___x_439_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_436_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
v___x_440_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
lean_ctor_set(v___x_440_, 1, v___x_435_);
v___x_441_ = lean_unsigned_to_nat(1024u);
v___x_442_ = l_Lean_Markdown_instReprOrderedDelim_repr(v_delim_429_, v___x_441_);
v___x_443_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_440_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
lean_inc(v___y_434_);
v___x_444_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_444_, 0, v___y_434_);
lean_ctor_set(v___x_444_, 1, v___x_443_);
v___x_445_ = 0;
if (v_isShared_432_ == 0)
{
lean_ctor_set_tag(v___x_431_, 6);
lean_ctor_set(v___x_431_, 0, v___x_444_);
v___x_447_ = v___x_431_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v___x_444_);
v___x_447_ = v_reuseFailAlloc_449_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
lean_object* v___x_448_; 
lean_ctor_set_uint8(v___x_447_, sizeof(void*)*1, v___x_445_);
v___x_448_ = l_Repr_addAppParen(v___x_447_, v_prec_412_);
return v___x_448_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprListKind_repr___boxed(lean_object* v_x_455_, lean_object* v_prec_456_){
_start:
{
lean_object* v_res_457_; 
v_res_457_ = l_Lean_Markdown_instReprListKind_repr(v_x_455_, v_prec_456_);
lean_dec(v_prec_456_);
return v_res_457_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqListKind_beq(lean_object* v_x_460_, lean_object* v_x_461_){
_start:
{
if (lean_obj_tag(v_x_460_) == 0)
{
if (lean_obj_tag(v_x_461_) == 0)
{
uint8_t v_kind_462_; uint8_t v_kind_463_; uint8_t v___x_464_; 
v_kind_462_ = lean_ctor_get_uint8(v_x_460_, 0);
v_kind_463_ = lean_ctor_get_uint8(v_x_461_, 0);
v___x_464_ = l_Lean_Markdown_instBEqBulletKind_beq(v_kind_462_, v_kind_463_);
return v___x_464_;
}
else
{
uint8_t v___x_465_; 
v___x_465_ = 0;
return v___x_465_;
}
}
else
{
if (lean_obj_tag(v_x_461_) == 1)
{
lean_object* v_start_466_; uint8_t v_delim_467_; lean_object* v_start_468_; uint8_t v_delim_469_; uint8_t v___x_470_; 
v_start_466_ = lean_ctor_get(v_x_460_, 0);
v_delim_467_ = lean_ctor_get_uint8(v_x_460_, sizeof(void*)*1);
v_start_468_ = lean_ctor_get(v_x_461_, 0);
v_delim_469_ = lean_ctor_get_uint8(v_x_461_, sizeof(void*)*1);
v___x_470_ = lean_nat_dec_eq(v_start_466_, v_start_468_);
if (v___x_470_ == 0)
{
return v___x_470_;
}
else
{
uint8_t v___x_471_; 
v___x_471_ = l_Lean_Markdown_instBEqOrderedDelim_beq(v_delim_467_, v_delim_469_);
return v___x_471_;
}
}
else
{
uint8_t v___x_472_; 
v___x_472_ = 0;
return v___x_472_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqListKind_beq___boxed(lean_object* v_x_473_, lean_object* v_x_474_){
_start:
{
uint8_t v_res_475_; lean_object* v_r_476_; 
v_res_475_ = l_Lean_Markdown_instBEqListKind_beq(v_x_473_, v_x_474_);
lean_dec_ref(v_x_474_);
lean_dec_ref(v_x_473_);
v_r_476_ = lean_box(v_res_475_);
return v_r_476_;
}
}
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableListKind_hash(lean_object* v_x_479_){
_start:
{
if (lean_obj_tag(v_x_479_) == 0)
{
uint8_t v_kind_480_; uint64_t v___x_481_; uint64_t v___x_482_; uint64_t v___x_483_; 
v_kind_480_ = lean_ctor_get_uint8(v_x_479_, 0);
v___x_481_ = 0ULL;
v___x_482_ = l_Lean_Markdown_instHashableBulletKind_hash(v_kind_480_);
v___x_483_ = lean_uint64_mix_hash(v___x_481_, v___x_482_);
return v___x_483_;
}
else
{
lean_object* v_start_484_; uint8_t v_delim_485_; uint64_t v___x_486_; uint64_t v___x_487_; uint64_t v___x_488_; uint64_t v___x_489_; uint64_t v___x_490_; 
v_start_484_ = lean_ctor_get(v_x_479_, 0);
v_delim_485_ = lean_ctor_get_uint8(v_x_479_, sizeof(void*)*1);
v___x_486_ = 1ULL;
v___x_487_ = lean_uint64_of_nat(v_start_484_);
v___x_488_ = lean_uint64_mix_hash(v___x_486_, v___x_487_);
v___x_489_ = l_Lean_Markdown_instHashableOrderedDelim_hash(v_delim_485_);
v___x_490_ = lean_uint64_mix_hash(v___x_488_, v___x_489_);
return v___x_490_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableListKind_hash___boxed(lean_object* v_x_491_){
_start:
{
uint64_t v_res_492_; lean_object* v_r_493_; 
v_res_492_ = l_Lean_Markdown_instHashableListKind_hash(v_x_491_);
lean_dec_ref(v_x_491_);
v_r_493_ = lean_box_uint64(v_res_492_);
return v_r_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorIdx___impl(uint8_t v_x_496_){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_box(v_x_496_);
v___x_498_ = lean_obj_tag_nat(v___x_497_);
lean_dec(v___x_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorIdx___impl___boxed(lean_object* v_x_499_){
_start:
{
uint8_t v_x_4__boxed_500_; lean_object* v_res_501_; 
v_x_4__boxed_500_ = lean_unbox(v_x_499_);
v_res_501_ = l_Lean_Markdown_FenceChar_ctorIdx___impl(v_x_4__boxed_500_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorElim___redArg(lean_object* v_k_502_){
_start:
{
lean_inc(v_k_502_);
return v_k_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorElim___redArg___boxed(lean_object* v_k_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l_Lean_Markdown_FenceChar_ctorElim___redArg(v_k_503_);
lean_dec(v_k_503_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorElim(lean_object* v_motive_505_, lean_object* v_ctorIdx_506_, uint8_t v_t_507_, lean_object* v_h_508_, lean_object* v_k_509_){
_start:
{
lean_inc(v_k_509_);
return v_k_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ctorElim___boxed(lean_object* v_motive_510_, lean_object* v_ctorIdx_511_, lean_object* v_t_512_, lean_object* v_h_513_, lean_object* v_k_514_){
_start:
{
uint8_t v_t_boxed_515_; lean_object* v_res_516_; 
v_t_boxed_515_ = lean_unbox(v_t_512_);
v_res_516_ = l_Lean_Markdown_FenceChar_ctorElim(v_motive_510_, v_ctorIdx_511_, v_t_boxed_515_, v_h_513_, v_k_514_);
lean_dec(v_k_514_);
lean_dec(v_ctorIdx_511_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_backtick_elim___redArg(lean_object* v_backtick_517_){
_start:
{
lean_inc(v_backtick_517_);
return v_backtick_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_backtick_elim___redArg___boxed(lean_object* v_backtick_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = l_Lean_Markdown_FenceChar_backtick_elim___redArg(v_backtick_518_);
lean_dec(v_backtick_518_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_backtick_elim(lean_object* v_motive_520_, uint8_t v_t_521_, lean_object* v_h_522_, lean_object* v_backtick_523_){
_start:
{
lean_inc(v_backtick_523_);
return v_backtick_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_backtick_elim___boxed(lean_object* v_motive_524_, lean_object* v_t_525_, lean_object* v_h_526_, lean_object* v_backtick_527_){
_start:
{
uint8_t v_t_boxed_528_; lean_object* v_res_529_; 
v_t_boxed_528_ = lean_unbox(v_t_525_);
v_res_529_ = l_Lean_Markdown_FenceChar_backtick_elim(v_motive_524_, v_t_boxed_528_, v_h_526_, v_backtick_527_);
lean_dec(v_backtick_527_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_tilde_elim___redArg(lean_object* v_tilde_530_){
_start:
{
lean_inc(v_tilde_530_);
return v_tilde_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_tilde_elim___redArg___boxed(lean_object* v_tilde_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Lean_Markdown_FenceChar_tilde_elim___redArg(v_tilde_531_);
lean_dec(v_tilde_531_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_tilde_elim(lean_object* v_motive_533_, uint8_t v_t_534_, lean_object* v_h_535_, lean_object* v_tilde_536_){
_start:
{
lean_inc(v_tilde_536_);
return v_tilde_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_tilde_elim___boxed(lean_object* v_motive_537_, lean_object* v_t_538_, lean_object* v_h_539_, lean_object* v_tilde_540_){
_start:
{
uint8_t v_t_boxed_541_; lean_object* v_res_542_; 
v_t_boxed_541_ = lean_unbox(v_t_538_);
v_res_542_ = l_Lean_Markdown_FenceChar_tilde_elim(v_motive_537_, v_t_boxed_541_, v_h_539_, v_tilde_540_);
lean_dec(v_tilde_540_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprFenceChar_repr(uint8_t v_x_549_, lean_object* v_prec_550_){
_start:
{
lean_object* v___y_552_; lean_object* v___y_559_; 
if (v_x_549_ == 0)
{
lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_565_ = lean_unsigned_to_nat(1024u);
v___x_566_ = lean_nat_dec_le(v___x_565_, v_prec_550_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; 
v___x_567_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_552_ = v___x_567_;
goto v___jp_551_;
}
else
{
lean_object* v___x_568_; 
v___x_568_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_552_ = v___x_568_;
goto v___jp_551_;
}
}
else
{
lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_569_ = lean_unsigned_to_nat(1024u);
v___x_570_ = lean_nat_dec_le(v___x_569_, v_prec_550_);
if (v___x_570_ == 0)
{
lean_object* v___x_571_; 
v___x_571_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__6, &l_Lean_Markdown_instReprBulletKind_repr___closed__6_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__6);
v___y_559_ = v___x_571_;
goto v___jp_558_;
}
else
{
lean_object* v___x_572_; 
v___x_572_ = lean_obj_once(&l_Lean_Markdown_instReprBulletKind_repr___closed__7, &l_Lean_Markdown_instReprBulletKind_repr___closed__7_once, _init_l_Lean_Markdown_instReprBulletKind_repr___closed__7);
v___y_559_ = v___x_572_;
goto v___jp_558_;
}
}
v___jp_551_:
{
lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_553_ = ((lean_object*)(l_Lean_Markdown_instReprFenceChar_repr___closed__1));
lean_inc(v___y_552_);
v___x_554_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_554_, 0, v___y_552_);
lean_ctor_set(v___x_554_, 1, v___x_553_);
v___x_555_ = 0;
v___x_556_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_556_, 0, v___x_554_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*1, v___x_555_);
v___x_557_ = l_Repr_addAppParen(v___x_556_, v_prec_550_);
return v___x_557_;
}
v___jp_558_:
{
lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_560_ = ((lean_object*)(l_Lean_Markdown_instReprFenceChar_repr___closed__3));
lean_inc(v___y_559_);
v___x_561_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_561_, 0, v___y_559_);
lean_ctor_set(v___x_561_, 1, v___x_560_);
v___x_562_ = 0;
v___x_563_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_563_, 0, v___x_561_);
lean_ctor_set_uint8(v___x_563_, sizeof(void*)*1, v___x_562_);
v___x_564_ = l_Repr_addAppParen(v___x_563_, v_prec_550_);
return v___x_564_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprFenceChar_repr___boxed(lean_object* v_x_573_, lean_object* v_prec_574_){
_start:
{
uint8_t v_x_113__boxed_575_; lean_object* v_res_576_; 
v_x_113__boxed_575_ = lean_unbox(v_x_573_);
v_res_576_ = l_Lean_Markdown_instReprFenceChar_repr(v_x_113__boxed_575_, v_prec_574_);
lean_dec(v_prec_574_);
return v_res_576_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqFenceChar_beq(uint8_t v_x_579_, uint8_t v_y_580_){
_start:
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_581_ = lean_box(v_x_579_);
v___x_582_ = lean_obj_tag_nat(v___x_581_);
lean_dec(v___x_581_);
v___x_583_ = lean_box(v_y_580_);
v___x_584_ = lean_obj_tag_nat(v___x_583_);
lean_dec(v___x_583_);
v___x_585_ = lean_nat_dec_eq(v___x_582_, v___x_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqFenceChar_beq___boxed(lean_object* v_x_586_, lean_object* v_y_587_){
_start:
{
uint8_t v_x_24__boxed_588_; uint8_t v_y_25__boxed_589_; uint8_t v_res_590_; lean_object* v_r_591_; 
v_x_24__boxed_588_ = lean_unbox(v_x_586_);
v_y_25__boxed_589_ = lean_unbox(v_y_587_);
v_res_590_ = l_Lean_Markdown_instBEqFenceChar_beq(v_x_24__boxed_588_, v_y_25__boxed_589_);
v_r_591_ = lean_box(v_res_590_);
return v_r_591_;
}
}
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableFenceChar_hash(uint8_t v_x_594_){
_start:
{
if (v_x_594_ == 0)
{
uint64_t v___x_595_; 
v___x_595_ = 0ULL;
return v___x_595_;
}
else
{
uint64_t v___x_596_; 
v___x_596_ = 1ULL;
return v___x_596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableFenceChar_hash___boxed(lean_object* v_x_597_){
_start:
{
uint8_t v_x_28__boxed_598_; uint64_t v_res_599_; lean_object* v_r_600_; 
v_x_28__boxed_598_ = lean_unbox(v_x_597_);
v_res_599_ = l_Lean_Markdown_instHashableFenceChar_hash(v_x_28__boxed_598_);
v_r_600_ = lean_box_uint64(v_res_599_);
return v_r_600_;
}
}
static uint8_t _init_l_Lean_Markdown_instInhabitedFenceChar_default(void){
_start:
{
uint8_t v___x_603_; 
v___x_603_ = 0;
return v___x_603_;
}
}
static uint8_t _init_l_Lean_Markdown_instInhabitedFenceChar(void){
_start:
{
uint8_t v___x_604_; 
v___x_604_ = 0;
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ofChar_x3f(uint32_t v_x_611_){
_start:
{
uint32_t v___x_612_; uint8_t v___x_613_; 
v___x_612_ = 96;
v___x_613_ = lean_uint32_dec_eq(v_x_611_, v___x_612_);
if (v___x_613_ == 0)
{
uint32_t v___x_614_; uint8_t v___x_615_; 
v___x_614_ = 126;
v___x_615_ = lean_uint32_dec_eq(v_x_611_, v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; 
v___x_616_ = lean_box(0);
return v___x_616_;
}
else
{
lean_object* v___x_617_; 
v___x_617_ = ((lean_object*)(l_Lean_Markdown_FenceChar_ofChar_x3f___closed__0));
return v___x_617_;
}
}
else
{
lean_object* v___x_618_; 
v___x_618_ = ((lean_object*)(l_Lean_Markdown_FenceChar_ofChar_x3f___closed__1));
return v___x_618_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_ofChar_x3f___boxed(lean_object* v_x_619_){
_start:
{
uint32_t v_x_67__boxed_620_; lean_object* v_res_621_; 
v_x_67__boxed_620_ = lean_unbox_uint32(v_x_619_);
lean_dec(v_x_619_);
v_res_621_ = l_Lean_Markdown_FenceChar_ofChar_x3f(v_x_67__boxed_620_);
return v_res_621_;
}
}
LEAN_EXPORT uint32_t l_Lean_Markdown_FenceChar_toChar(uint8_t v_x_622_){
_start:
{
if (v_x_622_ == 0)
{
uint32_t v___x_623_; 
v___x_623_ = 96;
return v___x_623_;
}
else
{
uint32_t v___x_624_; 
v___x_624_ = 126;
return v___x_624_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_FenceChar_toChar___boxed(lean_object* v_x_625_){
_start:
{
uint8_t v_x_22__boxed_626_; uint32_t v_res_627_; lean_object* v_r_628_; 
v_x_22__boxed_626_ = lean_unbox(v_x_625_);
v_res_627_ = l_Lean_Markdown_FenceChar_toChar(v_x_22__boxed_626_);
v_r_628_ = lean_box_uint32(v_res_627_);
return v_r_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default___redArg(){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = ((lean_object*)(l_Lean_Markdown_instInhabitedFenceInfo_default___redArg___closed__0));
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default___redArg___boxed(lean_object* v___dummy_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Lean_Markdown_instInhabitedFenceInfo_default___redArg();
return v_res_636_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0(void){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = l_Lean_Markdown_instInhabitedFenceInfo_default___redArg();
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default(lean_object* v_s_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = lean_obj_once(&l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0, &l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo_default___boxed(lean_object* v_s_640_){
_start:
{
lean_object* v_res_641_; 
v_res_641_ = l_Lean_Markdown_instInhabitedFenceInfo_default(v_s_640_);
lean_dec_ref(v_s_640_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo___redArg(){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = lean_obj_once(&l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0, &l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo___redArg___boxed(lean_object* v___dummy_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Lean_Markdown_instInhabitedFenceInfo___redArg();
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo(lean_object* v_a_646_){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = lean_obj_once(&l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0, &l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedFenceInfo_default___closed__0);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedFenceInfo___boxed(lean_object* v_a_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_Lean_Markdown_instInhabitedFenceInfo(v_a_648_);
lean_dec_ref(v_a_648_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedVerbatimLine_default(lean_object* v_s_650_){
_start:
{
lean_object* v_startInclusive_651_; lean_object* v_endExclusive_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; 
v_startInclusive_651_ = lean_ctor_get(v_s_650_, 1);
v_endExclusive_652_ = lean_ctor_get(v_s_650_, 2);
v___x_653_ = lean_nat_sub(v_endExclusive_652_, v_startInclusive_651_);
lean_inc(v___x_653_);
v___x_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_654_, 0, v___x_653_);
lean_ctor_set(v___x_654_, 1, v___x_653_);
v___x_655_ = lean_unsigned_to_nat(0u);
v___x_656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_656_, 0, v___x_654_);
lean_ctor_set(v___x_656_, 1, v___x_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedVerbatimLine_default___boxed(lean_object* v_s_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_Lean_Markdown_instInhabitedVerbatimLine_default(v_s_657_);
lean_dec_ref(v_s_657_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedVerbatimLine(lean_object* v_a_659_){
_start:
{
lean_object* v___x_660_; 
v___x_660_ = l_Lean_Markdown_instInhabitedVerbatimLine_default(v_a_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedVerbatimLine___boxed(lean_object* v_a_661_){
_start:
{
lean_object* v_res_662_; 
v_res_662_ = l_Lean_Markdown_instInhabitedVerbatimLine(v_a_661_);
lean_dec_ref(v_a_661_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Markdown_VerbatimLine_text_spec__0(lean_object* v_x_663_, lean_object* v_x_664_){
_start:
{
lean_object* v_zero_665_; uint8_t v_isZero_666_; 
v_zero_665_ = lean_unsigned_to_nat(0u);
v_isZero_666_ = lean_nat_dec_eq(v_x_663_, v_zero_665_);
if (v_isZero_666_ == 1)
{
lean_dec(v_x_663_);
return v_x_664_;
}
else
{
uint32_t v___x_667_; lean_object* v_one_668_; lean_object* v_n_669_; lean_object* v___x_670_; 
v___x_667_ = 32;
v_one_668_ = lean_unsigned_to_nat(1u);
v_n_669_ = lean_nat_sub(v_x_663_, v_one_668_);
lean_dec(v_x_663_);
v___x_670_ = lean_string_push(v_x_664_, v___x_667_);
v_x_663_ = v_n_669_;
v_x_664_ = v___x_670_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_VerbatimLine_text(lean_object* v_s_673_, lean_object* v_line_674_){
_start:
{
lean_object* v_source_675_; lean_object* v_leadingSpaces_676_; lean_object* v_startInclusive_677_; lean_object* v_endExclusive_678_; lean_object* v_str_679_; lean_object* v_startInclusive_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v_source_675_ = lean_ctor_get(v_line_674_, 0);
lean_inc_ref(v_source_675_);
v_leadingSpaces_676_ = lean_ctor_get(v_line_674_, 1);
lean_inc(v_leadingSpaces_676_);
lean_dec_ref(v_line_674_);
v_startInclusive_677_ = lean_ctor_get(v_source_675_, 0);
lean_inc(v_startInclusive_677_);
v_endExclusive_678_ = lean_ctor_get(v_source_675_, 1);
lean_inc(v_endExclusive_678_);
lean_dec_ref(v_source_675_);
v_str_679_ = lean_ctor_get(v_s_673_, 0);
v_startInclusive_680_ = lean_ctor_get(v_s_673_, 1);
v___x_681_ = ((lean_object*)(l_Lean_Markdown_VerbatimLine_text___closed__0));
v___x_682_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Markdown_VerbatimLine_text_spec__0(v_leadingSpaces_676_, v___x_681_);
v___x_683_ = lean_nat_add(v_startInclusive_680_, v_startInclusive_677_);
lean_dec(v_startInclusive_677_);
v___x_684_ = lean_nat_add(v_startInclusive_680_, v_endExclusive_678_);
lean_dec(v_endExclusive_678_);
v___x_685_ = lean_string_utf8_extract_fast(v_str_679_, v___x_683_, v___x_684_);
lean_dec(v___x_684_);
lean_dec(v___x_683_);
v___x_686_ = lean_string_append(v___x_682_, v___x_685_);
lean_dec_ref(v___x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_VerbatimLine_text___boxed(lean_object* v_s_687_, lean_object* v_line_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l_Lean_Markdown_VerbatimLine_text(v_s_687_, v_line_688_);
lean_dec_ref(v_s_687_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorIdx___impl___redArg(lean_object* v_x_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = lean_obj_tag_nat(v_x_690_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorIdx___impl___redArg___boxed(lean_object* v_x_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l_Lean_Markdown_Block_Raw_ctorIdx___impl___redArg(v_x_692_);
lean_dec_ref(v_x_692_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorIdx___impl(lean_object* v_s_694_, lean_object* v_x_695_){
_start:
{
lean_object* v___x_696_; 
v___x_696_ = lean_obj_tag_nat(v_x_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorIdx___impl___boxed(lean_object* v_s_697_, lean_object* v_x_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l_Lean_Markdown_Block_Raw_ctorIdx___impl(v_s_697_, v_x_698_);
lean_dec_ref(v_x_698_);
lean_dec_ref(v_s_697_);
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorElim___redArg(lean_object* v_t_700_, lean_object* v_k_701_){
_start:
{
switch(lean_obj_tag(v_t_700_))
{
case 1:
{
lean_object* v_level_702_; lean_object* v_hashes_703_; lean_object* v_content_704_; lean_object* v_closeHashes_x3f_705_; lean_object* v___x_706_; 
v_level_702_ = lean_ctor_get(v_t_700_, 0);
lean_inc(v_level_702_);
v_hashes_703_ = lean_ctor_get(v_t_700_, 1);
lean_inc_ref(v_hashes_703_);
v_content_704_ = lean_ctor_get(v_t_700_, 2);
lean_inc_ref(v_content_704_);
v_closeHashes_x3f_705_ = lean_ctor_get(v_t_700_, 3);
lean_inc(v_closeHashes_x3f_705_);
lean_dec_ref_known(v_t_700_, 4);
v___x_706_ = lean_apply_4(v_k_701_, v_level_702_, v_hashes_703_, v_content_704_, v_closeHashes_x3f_705_);
return v___x_706_;
}
case 2:
{
lean_object* v_level_707_; lean_object* v_content_708_; lean_object* v_underline_709_; lean_object* v___x_710_; 
v_level_707_ = lean_ctor_get(v_t_700_, 0);
lean_inc(v_level_707_);
v_content_708_ = lean_ctor_get(v_t_700_, 1);
lean_inc_ref(v_content_708_);
v_underline_709_ = lean_ctor_get(v_t_700_, 2);
lean_inc_ref(v_underline_709_);
lean_dec_ref_known(v_t_700_, 3);
v___x_710_ = lean_apply_3(v_k_701_, v_level_707_, v_content_708_, v_underline_709_);
return v___x_710_;
}
case 3:
{
lean_object* v_info_711_; lean_object* v_openFence_712_; lean_object* v_closeFence_x3f_713_; lean_object* v_lines_714_; lean_object* v___x_715_; 
v_info_711_ = lean_ctor_get(v_t_700_, 0);
lean_inc_ref(v_info_711_);
v_openFence_712_ = lean_ctor_get(v_t_700_, 1);
lean_inc_ref(v_openFence_712_);
v_closeFence_x3f_713_ = lean_ctor_get(v_t_700_, 2);
lean_inc(v_closeFence_x3f_713_);
v_lines_714_ = lean_ctor_get(v_t_700_, 3);
lean_inc_ref(v_lines_714_);
lean_dec_ref_known(v_t_700_, 4);
v___x_715_ = lean_apply_4(v_k_701_, v_info_711_, v_openFence_712_, v_closeFence_x3f_713_, v_lines_714_);
return v___x_715_;
}
case 6:
{
lean_object* v_markers_716_; lean_object* v_children_717_; lean_object* v___x_718_; 
v_markers_716_ = lean_ctor_get(v_t_700_, 0);
lean_inc_ref(v_markers_716_);
v_children_717_ = lean_ctor_get(v_t_700_, 1);
lean_inc_ref(v_children_717_);
lean_dec_ref_known(v_t_700_, 2);
v___x_718_ = lean_apply_2(v_k_701_, v_markers_716_, v_children_717_);
return v___x_718_;
}
case 7:
{
lean_object* v_kind_719_; uint8_t v_tight_720_; lean_object* v_items_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_kind_719_ = lean_ctor_get(v_t_700_, 0);
lean_inc_ref(v_kind_719_);
v_tight_720_ = lean_ctor_get_uint8(v_t_700_, sizeof(void*)*2);
v_items_721_ = lean_ctor_get(v_t_700_, 1);
lean_inc_ref(v_items_721_);
lean_dec_ref_known(v_t_700_, 2);
v___x_722_ = lean_box(v_tight_720_);
v___x_723_ = lean_apply_3(v_k_701_, v_kind_719_, v___x_722_, v_items_721_);
return v___x_723_;
}
case 8:
{
lean_object* v_marker_724_; lean_object* v_children_725_; lean_object* v___x_726_; 
v_marker_724_ = lean_ctor_get(v_t_700_, 0);
lean_inc_ref(v_marker_724_);
v_children_725_ = lean_ctor_get(v_t_700_, 1);
lean_inc_ref(v_children_725_);
lean_dec_ref_known(v_t_700_, 2);
v___x_726_ = lean_apply_2(v_k_701_, v_marker_724_, v_children_725_);
return v___x_726_;
}
default: 
{
lean_object* v_content_727_; lean_object* v___x_728_; 
v_content_727_ = lean_ctor_get(v_t_700_, 0);
lean_inc_ref(v_content_727_);
lean_dec_ref(v_t_700_);
v___x_728_ = lean_apply_1(v_k_701_, v_content_727_);
return v___x_728_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorElim(lean_object* v_s_729_, lean_object* v_motive__1_730_, lean_object* v_ctorIdx_731_, lean_object* v_t_732_, lean_object* v_h_733_, lean_object* v_k_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_732_, v_k_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_ctorElim___boxed(lean_object* v_s_736_, lean_object* v_motive__1_737_, lean_object* v_ctorIdx_738_, lean_object* v_t_739_, lean_object* v_h_740_, lean_object* v_k_741_){
_start:
{
lean_object* v_res_742_; 
v_res_742_ = l_Lean_Markdown_Block_Raw_ctorElim(v_s_736_, v_motive__1_737_, v_ctorIdx_738_, v_t_739_, v_h_740_, v_k_741_);
lean_dec(v_ctorIdx_738_);
lean_dec_ref(v_s_736_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_paragraph_elim___redArg(lean_object* v_t_743_, lean_object* v_paragraph_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_743_, v_paragraph_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_paragraph_elim(lean_object* v_s_746_, lean_object* v_motive__1_747_, lean_object* v_t_748_, lean_object* v_h_749_, lean_object* v_paragraph_750_){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_748_, v_paragraph_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_paragraph_elim___boxed(lean_object* v_s_752_, lean_object* v_motive__1_753_, lean_object* v_t_754_, lean_object* v_h_755_, lean_object* v_paragraph_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_Lean_Markdown_Block_Raw_paragraph_elim(v_s_752_, v_motive__1_753_, v_t_754_, v_h_755_, v_paragraph_756_);
lean_dec_ref(v_s_752_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_atxHeading_elim___redArg(lean_object* v_t_758_, lean_object* v_atxHeading_759_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_758_, v_atxHeading_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_atxHeading_elim(lean_object* v_s_761_, lean_object* v_motive__1_762_, lean_object* v_t_763_, lean_object* v_h_764_, lean_object* v_atxHeading_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_763_, v_atxHeading_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_atxHeading_elim___boxed(lean_object* v_s_767_, lean_object* v_motive__1_768_, lean_object* v_t_769_, lean_object* v_h_770_, lean_object* v_atxHeading_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_Lean_Markdown_Block_Raw_atxHeading_elim(v_s_767_, v_motive__1_768_, v_t_769_, v_h_770_, v_atxHeading_771_);
lean_dec_ref(v_s_767_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_setextHeading_elim___redArg(lean_object* v_t_773_, lean_object* v_setextHeading_774_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_773_, v_setextHeading_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_setextHeading_elim(lean_object* v_s_776_, lean_object* v_motive__1_777_, lean_object* v_t_778_, lean_object* v_h_779_, lean_object* v_setextHeading_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_778_, v_setextHeading_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_setextHeading_elim___boxed(lean_object* v_s_782_, lean_object* v_motive__1_783_, lean_object* v_t_784_, lean_object* v_h_785_, lean_object* v_setextHeading_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Lean_Markdown_Block_Raw_setextHeading_elim(v_s_782_, v_motive__1_783_, v_t_784_, v_h_785_, v_setextHeading_786_);
lean_dec_ref(v_s_782_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_fencedCode_elim___redArg(lean_object* v_t_788_, lean_object* v_fencedCode_789_){
_start:
{
lean_object* v___x_790_; 
v___x_790_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_788_, v_fencedCode_789_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_fencedCode_elim(lean_object* v_s_791_, lean_object* v_motive__1_792_, lean_object* v_t_793_, lean_object* v_h_794_, lean_object* v_fencedCode_795_){
_start:
{
lean_object* v___x_796_; 
v___x_796_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_793_, v_fencedCode_795_);
return v___x_796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_fencedCode_elim___boxed(lean_object* v_s_797_, lean_object* v_motive__1_798_, lean_object* v_t_799_, lean_object* v_h_800_, lean_object* v_fencedCode_801_){
_start:
{
lean_object* v_res_802_; 
v_res_802_ = l_Lean_Markdown_Block_Raw_fencedCode_elim(v_s_797_, v_motive__1_798_, v_t_799_, v_h_800_, v_fencedCode_801_);
lean_dec_ref(v_s_797_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_indentedCode_elim___redArg(lean_object* v_t_803_, lean_object* v_indentedCode_804_){
_start:
{
lean_object* v___x_805_; 
v___x_805_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_803_, v_indentedCode_804_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_indentedCode_elim(lean_object* v_s_806_, lean_object* v_motive__1_807_, lean_object* v_t_808_, lean_object* v_h_809_, lean_object* v_indentedCode_810_){
_start:
{
lean_object* v___x_811_; 
v___x_811_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_808_, v_indentedCode_810_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_indentedCode_elim___boxed(lean_object* v_s_812_, lean_object* v_motive__1_813_, lean_object* v_t_814_, lean_object* v_h_815_, lean_object* v_indentedCode_816_){
_start:
{
lean_object* v_res_817_; 
v_res_817_ = l_Lean_Markdown_Block_Raw_indentedCode_elim(v_s_812_, v_motive__1_813_, v_t_814_, v_h_815_, v_indentedCode_816_);
lean_dec_ref(v_s_812_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_html_elim___redArg(lean_object* v_t_818_, lean_object* v_html_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_818_, v_html_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_html_elim(lean_object* v_s_821_, lean_object* v_motive__1_822_, lean_object* v_t_823_, lean_object* v_h_824_, lean_object* v_html_825_){
_start:
{
lean_object* v___x_826_; 
v___x_826_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_823_, v_html_825_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_html_elim___boxed(lean_object* v_s_827_, lean_object* v_motive__1_828_, lean_object* v_t_829_, lean_object* v_h_830_, lean_object* v_html_831_){
_start:
{
lean_object* v_res_832_; 
v_res_832_ = l_Lean_Markdown_Block_Raw_html_elim(v_s_827_, v_motive__1_828_, v_t_829_, v_h_830_, v_html_831_);
lean_dec_ref(v_s_827_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_blockquote_elim___redArg(lean_object* v_t_833_, lean_object* v_blockquote_834_){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_833_, v_blockquote_834_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_blockquote_elim(lean_object* v_s_836_, lean_object* v_motive__1_837_, lean_object* v_t_838_, lean_object* v_h_839_, lean_object* v_blockquote_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_838_, v_blockquote_840_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_blockquote_elim___boxed(lean_object* v_s_842_, lean_object* v_motive__1_843_, lean_object* v_t_844_, lean_object* v_h_845_, lean_object* v_blockquote_846_){
_start:
{
lean_object* v_res_847_; 
v_res_847_ = l_Lean_Markdown_Block_Raw_blockquote_elim(v_s_842_, v_motive__1_843_, v_t_844_, v_h_845_, v_blockquote_846_);
lean_dec_ref(v_s_842_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_list_elim___redArg(lean_object* v_t_848_, lean_object* v_list_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_848_, v_list_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_list_elim(lean_object* v_s_851_, lean_object* v_motive__1_852_, lean_object* v_t_853_, lean_object* v_h_854_, lean_object* v_list_855_){
_start:
{
lean_object* v___x_856_; 
v___x_856_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_853_, v_list_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_list_elim___boxed(lean_object* v_s_857_, lean_object* v_motive__1_858_, lean_object* v_t_859_, lean_object* v_h_860_, lean_object* v_list_861_){
_start:
{
lean_object* v_res_862_; 
v_res_862_ = l_Lean_Markdown_Block_Raw_list_elim(v_s_857_, v_motive__1_858_, v_t_859_, v_h_860_, v_list_861_);
lean_dec_ref(v_s_857_);
return v_res_862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_listItem_elim___redArg(lean_object* v_t_863_, lean_object* v_listItem_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_863_, v_listItem_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_listItem_elim(lean_object* v_s_866_, lean_object* v_motive__1_867_, lean_object* v_t_868_, lean_object* v_h_869_, lean_object* v_listItem_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_868_, v_listItem_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_listItem_elim___boxed(lean_object* v_s_872_, lean_object* v_motive__1_873_, lean_object* v_t_874_, lean_object* v_h_875_, lean_object* v_listItem_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l_Lean_Markdown_Block_Raw_listItem_elim(v_s_872_, v_motive__1_873_, v_t_874_, v_h_875_, v_listItem_876_);
lean_dec_ref(v_s_872_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_linkRefDef_elim___redArg(lean_object* v_t_878_, lean_object* v_linkRefDef_879_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_878_, v_linkRefDef_879_);
return v___x_880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_linkRefDef_elim(lean_object* v_s_881_, lean_object* v_motive__1_882_, lean_object* v_t_883_, lean_object* v_h_884_, lean_object* v_linkRefDef_885_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_883_, v_linkRefDef_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_linkRefDef_elim___boxed(lean_object* v_s_887_, lean_object* v_motive__1_888_, lean_object* v_t_889_, lean_object* v_h_890_, lean_object* v_linkRefDef_891_){
_start:
{
lean_object* v_res_892_; 
v_res_892_ = l_Lean_Markdown_Block_Raw_linkRefDef_elim(v_s_887_, v_motive__1_888_, v_t_889_, v_h_890_, v_linkRefDef_891_);
lean_dec_ref(v_s_887_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_thematicBreak_elim___redArg(lean_object* v_t_893_, lean_object* v_thematicBreak_894_){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_893_, v_thematicBreak_894_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_thematicBreak_elim(lean_object* v_s_896_, lean_object* v_motive__1_897_, lean_object* v_t_898_, lean_object* v_h_899_, lean_object* v_thematicBreak_900_){
_start:
{
lean_object* v___x_901_; 
v___x_901_ = l_Lean_Markdown_Block_Raw_ctorElim___redArg(v_t_898_, v_thematicBreak_900_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_Raw_thematicBreak_elim___boxed(lean_object* v_s_902_, lean_object* v_motive__1_903_, lean_object* v_t_904_, lean_object* v_h_905_, lean_object* v_thematicBreak_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Lean_Markdown_Block_Raw_thematicBreak_elim(v_s_902_, v_motive__1_903_, v_t_904_, v_h_905_, v_thematicBreak_906_);
lean_dec_ref(v_s_902_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_instInhabitedRaw_default(lean_object* v_s_908_){
_start:
{
lean_object* v_startInclusive_909_; lean_object* v_endExclusive_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v_startInclusive_909_ = lean_ctor_get(v_s_908_, 1);
v_endExclusive_910_ = lean_ctor_get(v_s_908_, 2);
v___x_911_ = lean_nat_sub(v_endExclusive_910_, v_startInclusive_909_);
lean_inc(v___x_911_);
v___x_912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_912_, 0, v___x_911_);
lean_ctor_set(v___x_912_, 1, v___x_911_);
v___x_913_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_912_);
v___x_914_ = l_Lean_Markdown_InlineSource_ofLines(v_s_908_, v___x_913_);
v___x_915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_instInhabitedRaw_default___boxed(lean_object* v_s_916_){
_start:
{
lean_object* v_res_917_; 
v_res_917_ = l_Lean_Markdown_Block_instInhabitedRaw_default(v_s_916_);
lean_dec_ref(v_s_916_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_instInhabitedRaw(lean_object* v_a_918_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = l_Lean_Markdown_Block_instInhabitedRaw_default(v_a_918_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_instInhabitedRaw___boxed(lean_object* v_a_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l_Lean_Markdown_Block_instInhabitedRaw(v_a_920_);
lean_dec_ref(v_a_920_);
return v_res_921_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_ListKind_sameKind(lean_object* v_x_922_, lean_object* v_x_923_){
_start:
{
if (lean_obj_tag(v_x_922_) == 0)
{
if (lean_obj_tag(v_x_923_) == 0)
{
uint8_t v_kind_924_; uint8_t v_kind_925_; uint8_t v___x_926_; 
v_kind_924_ = lean_ctor_get_uint8(v_x_922_, 0);
v_kind_925_ = lean_ctor_get_uint8(v_x_923_, 0);
v___x_926_ = l_Lean_Markdown_instBEqBulletKind_beq(v_kind_924_, v_kind_925_);
return v___x_926_;
}
else
{
uint8_t v___x_927_; 
v___x_927_ = 0;
return v___x_927_;
}
}
else
{
if (lean_obj_tag(v_x_923_) == 1)
{
uint8_t v_delim_928_; uint8_t v_delim_929_; uint8_t v___x_930_; 
v_delim_928_ = lean_ctor_get_uint8(v_x_922_, sizeof(void*)*1);
v_delim_929_ = lean_ctor_get_uint8(v_x_923_, sizeof(void*)*1);
v___x_930_ = l_Lean_Markdown_instBEqOrderedDelim_beq(v_delim_928_, v_delim_929_);
return v___x_930_;
}
else
{
uint8_t v___x_931_; 
v___x_931_ = 0;
return v___x_931_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ListKind_sameKind___boxed(lean_object* v_x_932_, lean_object* v_x_933_){
_start:
{
uint8_t v_res_934_; lean_object* v_r_935_; 
v_res_934_ = l_Lean_Markdown_ListKind_sameKind(v_x_932_, v_x_933_);
lean_dec_ref(v_x_933_);
lean_dec_ref(v_x_932_);
v_r_935_ = lean_box(v_res_934_);
return v_r_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorIdx___impl___redArg(lean_object* v_x_936_){
_start:
{
lean_object* v___x_937_; 
v___x_937_ = lean_obj_tag_nat(v_x_936_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorIdx___impl___redArg___boxed(lean_object* v_x_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l_Lean_Markdown_Block_ctorIdx___impl___redArg(v_x_938_);
lean_dec_ref(v_x_938_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorIdx___impl(lean_object* v_s_940_, lean_object* v_x_941_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = lean_obj_tag_nat(v_x_941_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorIdx___impl___boxed(lean_object* v_s_943_, lean_object* v_x_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_Lean_Markdown_Block_ctorIdx___impl(v_s_943_, v_x_944_);
lean_dec_ref(v_x_944_);
lean_dec_ref(v_s_943_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorElim___redArg(lean_object* v_t_946_, lean_object* v_k_947_){
_start:
{
switch(lean_obj_tag(v_t_946_))
{
case 1:
{
lean_object* v_level_948_; lean_object* v_hashes_949_; lean_object* v_content_950_; lean_object* v_closeHashes_x3f_951_; lean_object* v___x_952_; 
v_level_948_ = lean_ctor_get(v_t_946_, 0);
lean_inc(v_level_948_);
v_hashes_949_ = lean_ctor_get(v_t_946_, 1);
lean_inc_ref(v_hashes_949_);
v_content_950_ = lean_ctor_get(v_t_946_, 2);
lean_inc_ref(v_content_950_);
v_closeHashes_x3f_951_ = lean_ctor_get(v_t_946_, 3);
lean_inc(v_closeHashes_x3f_951_);
lean_dec_ref_known(v_t_946_, 4);
v___x_952_ = lean_apply_4(v_k_947_, v_level_948_, v_hashes_949_, v_content_950_, v_closeHashes_x3f_951_);
return v___x_952_;
}
case 2:
{
lean_object* v_level_953_; lean_object* v_content_954_; lean_object* v_underline_955_; lean_object* v___x_956_; 
v_level_953_ = lean_ctor_get(v_t_946_, 0);
lean_inc(v_level_953_);
v_content_954_ = lean_ctor_get(v_t_946_, 1);
lean_inc_ref(v_content_954_);
v_underline_955_ = lean_ctor_get(v_t_946_, 2);
lean_inc_ref(v_underline_955_);
lean_dec_ref_known(v_t_946_, 3);
v___x_956_ = lean_apply_3(v_k_947_, v_level_953_, v_content_954_, v_underline_955_);
return v___x_956_;
}
case 3:
{
lean_object* v_info_957_; lean_object* v_openFence_958_; lean_object* v_closeFence_x3f_959_; lean_object* v_lines_960_; lean_object* v___x_961_; 
v_info_957_ = lean_ctor_get(v_t_946_, 0);
lean_inc_ref(v_info_957_);
v_openFence_958_ = lean_ctor_get(v_t_946_, 1);
lean_inc_ref(v_openFence_958_);
v_closeFence_x3f_959_ = lean_ctor_get(v_t_946_, 2);
lean_inc(v_closeFence_x3f_959_);
v_lines_960_ = lean_ctor_get(v_t_946_, 3);
lean_inc_ref(v_lines_960_);
lean_dec_ref_known(v_t_946_, 4);
v___x_961_ = lean_apply_4(v_k_947_, v_info_957_, v_openFence_958_, v_closeFence_x3f_959_, v_lines_960_);
return v___x_961_;
}
case 6:
{
lean_object* v_markers_962_; lean_object* v_children_963_; lean_object* v___x_964_; 
v_markers_962_ = lean_ctor_get(v_t_946_, 0);
lean_inc_ref(v_markers_962_);
v_children_963_ = lean_ctor_get(v_t_946_, 1);
lean_inc_ref(v_children_963_);
lean_dec_ref_known(v_t_946_, 2);
v___x_964_ = lean_apply_2(v_k_947_, v_markers_962_, v_children_963_);
return v___x_964_;
}
case 7:
{
lean_object* v_kind_965_; uint8_t v_tight_966_; lean_object* v_items_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v_kind_965_ = lean_ctor_get(v_t_946_, 0);
lean_inc_ref(v_kind_965_);
v_tight_966_ = lean_ctor_get_uint8(v_t_946_, sizeof(void*)*2);
v_items_967_ = lean_ctor_get(v_t_946_, 1);
lean_inc_ref(v_items_967_);
lean_dec_ref_known(v_t_946_, 2);
v___x_968_ = lean_box(v_tight_966_);
v___x_969_ = lean_apply_3(v_k_947_, v_kind_965_, v___x_968_, v_items_967_);
return v___x_969_;
}
case 8:
{
lean_object* v_marker_970_; lean_object* v_children_971_; lean_object* v___x_972_; 
v_marker_970_ = lean_ctor_get(v_t_946_, 0);
lean_inc_ref(v_marker_970_);
v_children_971_ = lean_ctor_get(v_t_946_, 1);
lean_inc_ref(v_children_971_);
lean_dec_ref_known(v_t_946_, 2);
v___x_972_ = lean_apply_2(v_k_947_, v_marker_970_, v_children_971_);
return v___x_972_;
}
default: 
{
lean_object* v_content_973_; lean_object* v___x_974_; 
v_content_973_ = lean_ctor_get(v_t_946_, 0);
lean_inc_ref(v_content_973_);
lean_dec_ref(v_t_946_);
v___x_974_ = lean_apply_1(v_k_947_, v_content_973_);
return v___x_974_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorElim(lean_object* v_s_975_, lean_object* v_motive__1_976_, lean_object* v_ctorIdx_977_, lean_object* v_t_978_, lean_object* v_h_979_, lean_object* v_k_980_){
_start:
{
lean_object* v___x_981_; 
v___x_981_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_978_, v_k_980_);
return v___x_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_ctorElim___boxed(lean_object* v_s_982_, lean_object* v_motive__1_983_, lean_object* v_ctorIdx_984_, lean_object* v_t_985_, lean_object* v_h_986_, lean_object* v_k_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l_Lean_Markdown_Block_ctorElim(v_s_982_, v_motive__1_983_, v_ctorIdx_984_, v_t_985_, v_h_986_, v_k_987_);
lean_dec(v_ctorIdx_984_);
lean_dec_ref(v_s_982_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_paragraph_elim___redArg(lean_object* v_t_989_, lean_object* v_paragraph_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_989_, v_paragraph_990_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_paragraph_elim(lean_object* v_s_992_, lean_object* v_motive__1_993_, lean_object* v_t_994_, lean_object* v_h_995_, lean_object* v_paragraph_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_994_, v_paragraph_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_paragraph_elim___boxed(lean_object* v_s_998_, lean_object* v_motive__1_999_, lean_object* v_t_1000_, lean_object* v_h_1001_, lean_object* v_paragraph_1002_){
_start:
{
lean_object* v_res_1003_; 
v_res_1003_ = l_Lean_Markdown_Block_paragraph_elim(v_s_998_, v_motive__1_999_, v_t_1000_, v_h_1001_, v_paragraph_1002_);
lean_dec_ref(v_s_998_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_atxHeading_elim___redArg(lean_object* v_t_1004_, lean_object* v_atxHeading_1005_){
_start:
{
lean_object* v___x_1006_; 
v___x_1006_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1004_, v_atxHeading_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_atxHeading_elim(lean_object* v_s_1007_, lean_object* v_motive__1_1008_, lean_object* v_t_1009_, lean_object* v_h_1010_, lean_object* v_atxHeading_1011_){
_start:
{
lean_object* v___x_1012_; 
v___x_1012_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1009_, v_atxHeading_1011_);
return v___x_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_atxHeading_elim___boxed(lean_object* v_s_1013_, lean_object* v_motive__1_1014_, lean_object* v_t_1015_, lean_object* v_h_1016_, lean_object* v_atxHeading_1017_){
_start:
{
lean_object* v_res_1018_; 
v_res_1018_ = l_Lean_Markdown_Block_atxHeading_elim(v_s_1013_, v_motive__1_1014_, v_t_1015_, v_h_1016_, v_atxHeading_1017_);
lean_dec_ref(v_s_1013_);
return v_res_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_setextHeading_elim___redArg(lean_object* v_t_1019_, lean_object* v_setextHeading_1020_){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1019_, v_setextHeading_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_setextHeading_elim(lean_object* v_s_1022_, lean_object* v_motive__1_1023_, lean_object* v_t_1024_, lean_object* v_h_1025_, lean_object* v_setextHeading_1026_){
_start:
{
lean_object* v___x_1027_; 
v___x_1027_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1024_, v_setextHeading_1026_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_setextHeading_elim___boxed(lean_object* v_s_1028_, lean_object* v_motive__1_1029_, lean_object* v_t_1030_, lean_object* v_h_1031_, lean_object* v_setextHeading_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l_Lean_Markdown_Block_setextHeading_elim(v_s_1028_, v_motive__1_1029_, v_t_1030_, v_h_1031_, v_setextHeading_1032_);
lean_dec_ref(v_s_1028_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_fencedCode_elim___redArg(lean_object* v_t_1034_, lean_object* v_fencedCode_1035_){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1034_, v_fencedCode_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_fencedCode_elim(lean_object* v_s_1037_, lean_object* v_motive__1_1038_, lean_object* v_t_1039_, lean_object* v_h_1040_, lean_object* v_fencedCode_1041_){
_start:
{
lean_object* v___x_1042_; 
v___x_1042_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1039_, v_fencedCode_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_fencedCode_elim___boxed(lean_object* v_s_1043_, lean_object* v_motive__1_1044_, lean_object* v_t_1045_, lean_object* v_h_1046_, lean_object* v_fencedCode_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l_Lean_Markdown_Block_fencedCode_elim(v_s_1043_, v_motive__1_1044_, v_t_1045_, v_h_1046_, v_fencedCode_1047_);
lean_dec_ref(v_s_1043_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_indentedCode_elim___redArg(lean_object* v_t_1049_, lean_object* v_indentedCode_1050_){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1049_, v_indentedCode_1050_);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_indentedCode_elim(lean_object* v_s_1052_, lean_object* v_motive__1_1053_, lean_object* v_t_1054_, lean_object* v_h_1055_, lean_object* v_indentedCode_1056_){
_start:
{
lean_object* v___x_1057_; 
v___x_1057_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1054_, v_indentedCode_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_indentedCode_elim___boxed(lean_object* v_s_1058_, lean_object* v_motive__1_1059_, lean_object* v_t_1060_, lean_object* v_h_1061_, lean_object* v_indentedCode_1062_){
_start:
{
lean_object* v_res_1063_; 
v_res_1063_ = l_Lean_Markdown_Block_indentedCode_elim(v_s_1058_, v_motive__1_1059_, v_t_1060_, v_h_1061_, v_indentedCode_1062_);
lean_dec_ref(v_s_1058_);
return v_res_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_html_elim___redArg(lean_object* v_t_1064_, lean_object* v_html_1065_){
_start:
{
lean_object* v___x_1066_; 
v___x_1066_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1064_, v_html_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_html_elim(lean_object* v_s_1067_, lean_object* v_motive__1_1068_, lean_object* v_t_1069_, lean_object* v_h_1070_, lean_object* v_html_1071_){
_start:
{
lean_object* v___x_1072_; 
v___x_1072_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1069_, v_html_1071_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_html_elim___boxed(lean_object* v_s_1073_, lean_object* v_motive__1_1074_, lean_object* v_t_1075_, lean_object* v_h_1076_, lean_object* v_html_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_Markdown_Block_html_elim(v_s_1073_, v_motive__1_1074_, v_t_1075_, v_h_1076_, v_html_1077_);
lean_dec_ref(v_s_1073_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_blockquote_elim___redArg(lean_object* v_t_1079_, lean_object* v_blockquote_1080_){
_start:
{
lean_object* v___x_1081_; 
v___x_1081_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1079_, v_blockquote_1080_);
return v___x_1081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_blockquote_elim(lean_object* v_s_1082_, lean_object* v_motive__1_1083_, lean_object* v_t_1084_, lean_object* v_h_1085_, lean_object* v_blockquote_1086_){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1084_, v_blockquote_1086_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_blockquote_elim___boxed(lean_object* v_s_1088_, lean_object* v_motive__1_1089_, lean_object* v_t_1090_, lean_object* v_h_1091_, lean_object* v_blockquote_1092_){
_start:
{
lean_object* v_res_1093_; 
v_res_1093_ = l_Lean_Markdown_Block_blockquote_elim(v_s_1088_, v_motive__1_1089_, v_t_1090_, v_h_1091_, v_blockquote_1092_);
lean_dec_ref(v_s_1088_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_list_elim___redArg(lean_object* v_t_1094_, lean_object* v_list_1095_){
_start:
{
lean_object* v___x_1096_; 
v___x_1096_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1094_, v_list_1095_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_list_elim(lean_object* v_s_1097_, lean_object* v_motive__1_1098_, lean_object* v_t_1099_, lean_object* v_h_1100_, lean_object* v_list_1101_){
_start:
{
lean_object* v___x_1102_; 
v___x_1102_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1099_, v_list_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_list_elim___boxed(lean_object* v_s_1103_, lean_object* v_motive__1_1104_, lean_object* v_t_1105_, lean_object* v_h_1106_, lean_object* v_list_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_Lean_Markdown_Block_list_elim(v_s_1103_, v_motive__1_1104_, v_t_1105_, v_h_1106_, v_list_1107_);
lean_dec_ref(v_s_1103_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_listItem_elim___redArg(lean_object* v_t_1109_, lean_object* v_listItem_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1109_, v_listItem_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_listItem_elim(lean_object* v_s_1112_, lean_object* v_motive__1_1113_, lean_object* v_t_1114_, lean_object* v_h_1115_, lean_object* v_listItem_1116_){
_start:
{
lean_object* v___x_1117_; 
v___x_1117_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1114_, v_listItem_1116_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_listItem_elim___boxed(lean_object* v_s_1118_, lean_object* v_motive__1_1119_, lean_object* v_t_1120_, lean_object* v_h_1121_, lean_object* v_listItem_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_Lean_Markdown_Block_listItem_elim(v_s_1118_, v_motive__1_1119_, v_t_1120_, v_h_1121_, v_listItem_1122_);
lean_dec_ref(v_s_1118_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_linkRefDef_elim___redArg(lean_object* v_t_1124_, lean_object* v_linkRefDef_1125_){
_start:
{
lean_object* v___x_1126_; 
v___x_1126_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1124_, v_linkRefDef_1125_);
return v___x_1126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_linkRefDef_elim(lean_object* v_s_1127_, lean_object* v_motive__1_1128_, lean_object* v_t_1129_, lean_object* v_h_1130_, lean_object* v_linkRefDef_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1129_, v_linkRefDef_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_linkRefDef_elim___boxed(lean_object* v_s_1133_, lean_object* v_motive__1_1134_, lean_object* v_t_1135_, lean_object* v_h_1136_, lean_object* v_linkRefDef_1137_){
_start:
{
lean_object* v_res_1138_; 
v_res_1138_ = l_Lean_Markdown_Block_linkRefDef_elim(v_s_1133_, v_motive__1_1134_, v_t_1135_, v_h_1136_, v_linkRefDef_1137_);
lean_dec_ref(v_s_1133_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_thematicBreak_elim___redArg(lean_object* v_t_1139_, lean_object* v_thematicBreak_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1139_, v_thematicBreak_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_thematicBreak_elim(lean_object* v_s_1142_, lean_object* v_motive__1_1143_, lean_object* v_t_1144_, lean_object* v_h_1145_, lean_object* v_thematicBreak_1146_){
_start:
{
lean_object* v___x_1147_; 
v___x_1147_ = l_Lean_Markdown_Block_ctorElim___redArg(v_t_1144_, v_thematicBreak_1146_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_thematicBreak_elim___boxed(lean_object* v_s_1148_, lean_object* v_motive__1_1149_, lean_object* v_t_1150_, lean_object* v_h_1151_, lean_object* v_thematicBreak_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_Lean_Markdown_Block_thematicBreak_elim(v_s_1148_, v_motive__1_1149_, v_t_1150_, v_h_1151_, v_thematicBreak_1152_);
lean_dec_ref(v_s_1148_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock_default___redArg(){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = ((lean_object*)(l_Lean_Markdown_instInhabitedBlock_default___redArg___closed__1));
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock_default___redArg___boxed(lean_object* v___dummy_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Lean_Markdown_instInhabitedBlock_default___redArg();
return v_res_1161_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedBlock_default___closed__0(void){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Lean_Markdown_instInhabitedBlock_default___redArg();
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock_default(lean_object* v_s_1163_){
_start:
{
lean_object* v___x_1164_; 
v___x_1164_ = lean_obj_once(&l_Lean_Markdown_instInhabitedBlock_default___closed__0, &l_Lean_Markdown_instInhabitedBlock_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedBlock_default___closed__0);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock_default___boxed(lean_object* v_s_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l_Lean_Markdown_instInhabitedBlock_default(v_s_1165_);
lean_dec_ref(v_s_1165_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock___redArg(){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = lean_obj_once(&l_Lean_Markdown_instInhabitedBlock_default___closed__0, &l_Lean_Markdown_instInhabitedBlock_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedBlock_default___closed__0);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock___redArg___boxed(lean_object* v___dummy_1169_){
_start:
{
lean_object* v_res_1170_; 
v_res_1170_ = l_Lean_Markdown_instInhabitedBlock___redArg();
return v_res_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock(lean_object* v_a_1171_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = lean_obj_once(&l_Lean_Markdown_instInhabitedBlock_default___closed__0, &l_Lean_Markdown_instInhabitedBlock_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedBlock_default___closed__0);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlock___boxed(lean_object* v_a_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l_Lean_Markdown_instInhabitedBlock(v_a_1173_);
lean_dec_ref(v_a_1173_);
return v_res_1174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg(lean_object* v_rs_1175_){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1176_ = lean_unsigned_to_nat(0u);
v___x_1177_ = lean_array_get_size(v_rs_1175_);
v___x_1178_ = lean_nat_dec_lt(v___x_1176_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; 
v___x_1179_ = lean_box(0);
return v___x_1179_;
}
else
{
lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1180_ = lean_unsigned_to_nat(1u);
v___x_1181_ = lean_nat_sub(v___x_1177_, v___x_1180_);
v___x_1182_ = lean_nat_dec_lt(v___x_1181_, v___x_1177_);
if (v___x_1182_ == 0)
{
lean_object* v___x_1183_; 
lean_dec(v___x_1181_);
v___x_1183_ = lean_box(0);
return v___x_1183_;
}
else
{
lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1184_ = lean_array_fget_borrowed(v_rs_1175_, v___x_1176_);
v___x_1185_ = lean_array_fget_borrowed(v_rs_1175_, v___x_1181_);
lean_dec(v___x_1181_);
lean_inc(v___x_1185_);
lean_inc(v___x_1184_);
v___x_1186_ = l_Lean_Markdown_span___redArg(v___x_1184_, v___x_1185_);
v___x_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
return v___x_1187_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg___boxed(lean_object* v_rs_1188_){
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg(v_rs_1188_);
lean_dec_ref(v_rs_1188_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f(lean_object* v_s_1190_, lean_object* v_rs_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg(v_rs_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___boxed(lean_object* v_s_1193_, lean_object* v_rs_1194_){
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f(v_s_1193_, v_rs_1194_);
lean_dec_ref(v_rs_1194_);
lean_dec_ref(v_s_1193_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___redArg(lean_object* v_lines_1196_){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; 
v___x_1197_ = lean_unsigned_to_nat(0u);
v___x_1198_ = lean_array_get_size(v_lines_1196_);
v___x_1199_ = lean_nat_dec_lt(v___x_1197_, v___x_1198_);
if (v___x_1199_ == 0)
{
lean_object* v___x_1200_; 
v___x_1200_ = lean_box(0);
return v___x_1200_;
}
else
{
lean_object* v___x_1201_; lean_object* v___x_1202_; uint8_t v___x_1203_; 
v___x_1201_ = lean_unsigned_to_nat(1u);
v___x_1202_ = lean_nat_sub(v___x_1198_, v___x_1201_);
v___x_1203_ = lean_nat_dec_lt(v___x_1202_, v___x_1198_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; 
lean_dec(v___x_1202_);
v___x_1204_ = lean_box(0);
return v___x_1204_;
}
else
{
lean_object* v___x_1205_; lean_object* v_source_1206_; lean_object* v___x_1207_; lean_object* v_source_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1205_ = lean_array_fget_borrowed(v_lines_1196_, v___x_1197_);
v_source_1206_ = lean_ctor_get(v___x_1205_, 0);
v___x_1207_ = lean_array_fget_borrowed(v_lines_1196_, v___x_1202_);
lean_dec(v___x_1202_);
v_source_1208_ = lean_ctor_get(v___x_1207_, 0);
lean_inc_ref(v_source_1208_);
lean_inc_ref(v_source_1206_);
v___x_1209_ = l_Lean_Markdown_span___redArg(v_source_1206_, v_source_1208_);
v___x_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
return v___x_1210_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___redArg___boxed(lean_object* v_lines_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___redArg(v_lines_1211_);
lean_dec_ref(v_lines_1211_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f(lean_object* v_s_1213_, lean_object* v_lines_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___redArg(v_lines_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___boxed(lean_object* v_s_1216_, lean_object* v_lines_1217_){
_start:
{
lean_object* v_res_1218_; 
v_res_1218_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f(v_s_1216_, v_lines_1217_);
lean_dec_ref(v_lines_1217_);
lean_dec_ref(v_s_1216_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0(lean_object* v_s_1221_, lean_object* v_as_1222_, lean_object* v_start_1223_, lean_object* v_stop_1224_){
_start:
{
lean_object* v___x_1225_; uint8_t v___x_1226_; 
v___x_1225_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0___closed__0));
v___x_1226_ = lean_nat_dec_lt(v_start_1223_, v_stop_1224_);
if (v___x_1226_ == 0)
{
return v___x_1225_;
}
else
{
lean_object* v___x_1227_; uint8_t v___x_1228_; 
v___x_1227_ = lean_array_get_size(v_as_1222_);
v___x_1228_ = lean_nat_dec_le(v_stop_1224_, v___x_1227_);
if (v___x_1228_ == 0)
{
uint8_t v___x_1229_; 
v___x_1229_ = lean_nat_dec_lt(v_start_1223_, v___x_1227_);
if (v___x_1229_ == 0)
{
return v___x_1225_;
}
else
{
size_t v___x_1230_; size_t v___x_1231_; lean_object* v___x_1232_; 
v___x_1230_ = lean_usize_of_nat(v_start_1223_);
v___x_1231_ = lean_usize_of_nat(v___x_1227_);
v___x_1232_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0_spec__0(v_s_1221_, v_as_1222_, v___x_1230_, v___x_1231_, v___x_1225_);
return v___x_1232_;
}
}
else
{
size_t v___x_1233_; size_t v___x_1234_; lean_object* v___x_1235_; 
v___x_1233_ = lean_usize_of_nat(v_start_1223_);
v___x_1234_ = lean_usize_of_nat(v_stop_1224_);
v___x_1235_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0_spec__0(v_s_1221_, v_as_1222_, v___x_1233_, v___x_1234_, v___x_1225_);
return v___x_1235_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_extent_x3f(lean_object* v_s_1236_, lean_object* v_x_1237_){
_start:
{
lean_object* v___y_1239_; lean_object* v___y_1240_; lean_object* v___y_1244_; lean_object* v___y_1245_; 
switch(lean_obj_tag(v_x_1237_))
{
case 0:
{
lean_object* v_content_1248_; lean_object* v___x_1249_; 
v_content_1248_ = lean_ctor_get(v_x_1237_, 0);
lean_inc_ref(v_content_1248_);
lean_dec_ref_known(v_x_1237_, 1);
v___x_1249_ = l_Lean_Markdown_Inline_extentOf_x3f___redArg(v_content_1248_);
lean_dec_ref(v_content_1248_);
return v___x_1249_;
}
case 1:
{
lean_object* v_hashes_1250_; lean_object* v_content_1251_; lean_object* v_closeHashes_x3f_1252_; lean_object* v___y_1254_; 
v_hashes_1250_ = lean_ctor_get(v_x_1237_, 1);
lean_inc_ref(v_hashes_1250_);
v_content_1251_ = lean_ctor_get(v_x_1237_, 2);
lean_inc_ref(v_content_1251_);
v_closeHashes_x3f_1252_ = lean_ctor_get(v_x_1237_, 3);
lean_inc(v_closeHashes_x3f_1252_);
lean_dec_ref_known(v_x_1237_, 4);
if (lean_obj_tag(v_closeHashes_x3f_1252_) == 0)
{
lean_object* v___x_1259_; 
v___x_1259_ = l_Lean_Markdown_Inline_extentOf_x3f___redArg(v_content_1251_);
lean_dec_ref(v_content_1251_);
if (lean_obj_tag(v___x_1259_) == 0)
{
lean_object* v___x_1260_; 
v___x_1260_ = lean_box(0);
v___y_1254_ = v___x_1260_;
goto v___jp_1253_;
}
else
{
lean_object* v_val_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1269_; 
v_val_1261_ = lean_ctor_get(v___x_1259_, 0);
v_isSharedCheck_1269_ = !lean_is_exclusive(v___x_1259_);
if (v_isSharedCheck_1269_ == 0)
{
v___x_1263_ = v___x_1259_;
v_isShared_1264_ = v_isSharedCheck_1269_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_val_1261_);
lean_dec(v___x_1259_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1269_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v_endExclusive_1265_; lean_object* v___x_1267_; 
v_endExclusive_1265_ = lean_ctor_get(v_val_1261_, 1);
lean_inc(v_endExclusive_1265_);
lean_dec(v_val_1261_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set(v___x_1263_, 0, v_endExclusive_1265_);
v___x_1267_ = v___x_1263_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v_endExclusive_1265_);
v___x_1267_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
v___y_1254_ = v___x_1267_;
goto v___jp_1253_;
}
}
}
}
else
{
lean_object* v_val_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1278_; 
lean_dec_ref(v_content_1251_);
v_val_1270_ = lean_ctor_get(v_closeHashes_x3f_1252_, 0);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_closeHashes_x3f_1252_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1272_ = v_closeHashes_x3f_1252_;
v_isShared_1273_ = v_isSharedCheck_1278_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_val_1270_);
lean_dec(v_closeHashes_x3f_1252_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1278_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v_endExclusive_1274_; lean_object* v___x_1276_; 
v_endExclusive_1274_ = lean_ctor_get(v_val_1270_, 1);
lean_inc(v_endExclusive_1274_);
lean_dec(v_val_1270_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 0, v_endExclusive_1274_);
v___x_1276_ = v___x_1272_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_endExclusive_1274_);
v___x_1276_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
v___y_1254_ = v___x_1276_;
goto v___jp_1253_;
}
}
}
v___jp_1253_:
{
if (lean_obj_tag(v___y_1254_) == 0)
{
lean_object* v_startInclusive_1255_; lean_object* v_endExclusive_1256_; 
v_startInclusive_1255_ = lean_ctor_get(v_hashes_1250_, 0);
lean_inc(v_startInclusive_1255_);
v_endExclusive_1256_ = lean_ctor_get(v_hashes_1250_, 1);
lean_inc(v_endExclusive_1256_);
lean_dec_ref(v_hashes_1250_);
v___y_1239_ = v_startInclusive_1255_;
v___y_1240_ = v_endExclusive_1256_;
goto v___jp_1238_;
}
else
{
lean_object* v_startInclusive_1257_; lean_object* v_val_1258_; 
v_startInclusive_1257_ = lean_ctor_get(v_hashes_1250_, 0);
lean_inc(v_startInclusive_1257_);
lean_dec_ref(v_hashes_1250_);
v_val_1258_ = lean_ctor_get(v___y_1254_, 0);
lean_inc(v_val_1258_);
lean_dec_ref_known(v___y_1254_, 1);
v___y_1239_ = v_startInclusive_1257_;
v___y_1240_ = v_val_1258_;
goto v___jp_1238_;
}
}
}
case 2:
{
lean_object* v_content_1279_; lean_object* v_underline_1280_; lean_object* v___y_1282_; lean_object* v___x_1286_; 
v_content_1279_ = lean_ctor_get(v_x_1237_, 1);
lean_inc_ref(v_content_1279_);
v_underline_1280_ = lean_ctor_get(v_x_1237_, 2);
lean_inc_ref(v_underline_1280_);
lean_dec_ref_known(v_x_1237_, 3);
v___x_1286_ = l_Lean_Markdown_Inline_extentOf_x3f___redArg(v_content_1279_);
lean_dec_ref(v_content_1279_);
if (lean_obj_tag(v___x_1286_) == 0)
{
lean_object* v_startInclusive_1287_; 
v_startInclusive_1287_ = lean_ctor_get(v_underline_1280_, 0);
lean_inc(v_startInclusive_1287_);
v___y_1282_ = v_startInclusive_1287_;
goto v___jp_1281_;
}
else
{
lean_object* v_val_1288_; lean_object* v_startInclusive_1289_; 
v_val_1288_ = lean_ctor_get(v___x_1286_, 0);
lean_inc(v_val_1288_);
lean_dec_ref_known(v___x_1286_, 1);
v_startInclusive_1289_ = lean_ctor_get(v_val_1288_, 0);
lean_inc(v_startInclusive_1289_);
lean_dec(v_val_1288_);
v___y_1282_ = v_startInclusive_1289_;
goto v___jp_1281_;
}
v___jp_1281_:
{
lean_object* v_endExclusive_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; 
v_endExclusive_1283_ = lean_ctor_get(v_underline_1280_, 1);
lean_inc(v_endExclusive_1283_);
lean_dec_ref(v_underline_1280_);
v___x_1284_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_1282_, v_endExclusive_1283_);
v___x_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
return v___x_1285_;
}
}
case 3:
{
lean_object* v_openFence_1290_; lean_object* v_closeFence_x3f_1291_; lean_object* v_lines_1292_; lean_object* v___y_1294_; 
v_openFence_1290_ = lean_ctor_get(v_x_1237_, 1);
lean_inc_ref(v_openFence_1290_);
v_closeFence_x3f_1291_ = lean_ctor_get(v_x_1237_, 2);
lean_inc(v_closeFence_x3f_1291_);
v_lines_1292_ = lean_ctor_get(v_x_1237_, 3);
lean_inc_ref(v_lines_1292_);
lean_dec_ref_known(v_x_1237_, 4);
if (lean_obj_tag(v_closeFence_x3f_1291_) == 0)
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; uint8_t v___x_1302_; 
v___x_1299_ = lean_array_get_size(v_lines_1292_);
v___x_1300_ = lean_unsigned_to_nat(1u);
v___x_1301_ = lean_nat_sub(v___x_1299_, v___x_1300_);
v___x_1302_ = lean_nat_dec_lt(v___x_1301_, v___x_1299_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1303_; 
lean_dec(v___x_1301_);
lean_dec_ref(v_lines_1292_);
v___x_1303_ = lean_box(0);
v___y_1294_ = v___x_1303_;
goto v___jp_1293_;
}
else
{
lean_object* v___x_1304_; lean_object* v_source_1305_; lean_object* v_endExclusive_1306_; lean_object* v___x_1307_; 
v___x_1304_ = lean_array_fget(v_lines_1292_, v___x_1301_);
lean_dec(v___x_1301_);
lean_dec_ref(v_lines_1292_);
v_source_1305_ = lean_ctor_get(v___x_1304_, 0);
lean_inc_ref(v_source_1305_);
lean_dec(v___x_1304_);
v_endExclusive_1306_ = lean_ctor_get(v_source_1305_, 1);
lean_inc(v_endExclusive_1306_);
lean_dec_ref(v_source_1305_);
v___x_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1307_, 0, v_endExclusive_1306_);
v___y_1294_ = v___x_1307_;
goto v___jp_1293_;
}
}
else
{
lean_object* v_val_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1316_; 
lean_dec_ref(v_lines_1292_);
v_val_1308_ = lean_ctor_get(v_closeFence_x3f_1291_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_closeFence_x3f_1291_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1310_ = v_closeFence_x3f_1291_;
v_isShared_1311_ = v_isSharedCheck_1316_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_val_1308_);
lean_dec(v_closeFence_x3f_1291_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1316_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v_endExclusive_1312_; lean_object* v___x_1314_; 
v_endExclusive_1312_ = lean_ctor_get(v_val_1308_, 1);
lean_inc(v_endExclusive_1312_);
lean_dec(v_val_1308_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 0, v_endExclusive_1312_);
v___x_1314_ = v___x_1310_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v_endExclusive_1312_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
v___y_1294_ = v___x_1314_;
goto v___jp_1293_;
}
}
}
v___jp_1293_:
{
if (lean_obj_tag(v___y_1294_) == 0)
{
lean_object* v_startInclusive_1295_; lean_object* v_endExclusive_1296_; 
v_startInclusive_1295_ = lean_ctor_get(v_openFence_1290_, 0);
lean_inc(v_startInclusive_1295_);
v_endExclusive_1296_ = lean_ctor_get(v_openFence_1290_, 1);
lean_inc(v_endExclusive_1296_);
lean_dec_ref(v_openFence_1290_);
v___y_1244_ = v_startInclusive_1295_;
v___y_1245_ = v_endExclusive_1296_;
goto v___jp_1243_;
}
else
{
lean_object* v_startInclusive_1297_; lean_object* v_val_1298_; 
v_startInclusive_1297_ = lean_ctor_get(v_openFence_1290_, 0);
lean_inc(v_startInclusive_1297_);
lean_dec_ref(v_openFence_1290_);
v_val_1298_ = lean_ctor_get(v___y_1294_, 0);
lean_inc(v_val_1298_);
lean_dec_ref_known(v___y_1294_, 1);
v___y_1244_ = v_startInclusive_1297_;
v___y_1245_ = v_val_1298_;
goto v___jp_1243_;
}
}
}
case 6:
{
lean_object* v_markers_1317_; lean_object* v_children_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v_markers_1317_ = lean_ctor_get(v_x_1237_, 0);
lean_inc_ref(v_markers_1317_);
v_children_1318_ = lean_ctor_get(v_x_1237_, 1);
lean_inc_ref(v_children_1318_);
lean_dec_ref_known(v_x_1237_, 2);
v___x_1319_ = lean_unsigned_to_nat(0u);
v___x_1320_ = lean_array_get_size(v_markers_1317_);
v___x_1321_ = lean_nat_dec_lt(v___x_1319_, v___x_1320_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; 
lean_dec_ref(v_children_1318_);
lean_dec_ref(v_markers_1317_);
v___x_1322_ = lean_box(0);
return v___x_1322_;
}
else
{
lean_object* v___x_1323_; lean_object* v___x_1324_; uint8_t v___x_1325_; 
v___x_1323_ = lean_unsigned_to_nat(1u);
v___x_1324_ = lean_nat_sub(v___x_1320_, v___x_1323_);
v___x_1325_ = lean_nat_dec_lt(v___x_1324_, v___x_1320_);
if (v___x_1325_ == 0)
{
lean_object* v___x_1326_; 
lean_dec(v___x_1324_);
lean_dec_ref(v_children_1318_);
lean_dec_ref(v_markers_1317_);
v___x_1326_ = lean_box(0);
return v___x_1326_;
}
else
{
lean_object* v___x_1327_; lean_object* v___y_1329_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1327_ = lean_array_fget(v_markers_1317_, v___x_1319_);
v___x_1333_ = lean_array_fget(v_markers_1317_, v___x_1324_);
lean_dec(v___x_1324_);
lean_dec_ref(v_markers_1317_);
v___x_1334_ = lean_array_get_size(v_children_1318_);
v___x_1335_ = l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0(v_s_1236_, v_children_1318_, v___x_1319_, v___x_1334_);
lean_dec_ref(v_children_1318_);
v___x_1336_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg(v___x_1335_);
lean_dec_ref(v___x_1335_);
if (lean_obj_tag(v___x_1336_) == 0)
{
lean_object* v_endExclusive_1337_; 
v_endExclusive_1337_ = lean_ctor_get(v___x_1333_, 1);
lean_inc(v_endExclusive_1337_);
lean_dec(v___x_1333_);
v___y_1329_ = v_endExclusive_1337_;
goto v___jp_1328_;
}
else
{
lean_object* v_val_1338_; lean_object* v_endExclusive_1339_; lean_object* v_endExclusive_1340_; uint8_t v___x_1341_; 
v_val_1338_ = lean_ctor_get(v___x_1336_, 0);
lean_inc(v_val_1338_);
lean_dec_ref_known(v___x_1336_, 1);
v_endExclusive_1339_ = lean_ctor_get(v___x_1333_, 1);
lean_inc(v_endExclusive_1339_);
lean_dec(v___x_1333_);
v_endExclusive_1340_ = lean_ctor_get(v_val_1338_, 1);
lean_inc(v_endExclusive_1340_);
lean_dec(v_val_1338_);
v___x_1341_ = lean_nat_dec_le(v_endExclusive_1340_, v_endExclusive_1339_);
if (v___x_1341_ == 0)
{
lean_dec(v_endExclusive_1339_);
v___y_1329_ = v_endExclusive_1340_;
goto v___jp_1328_;
}
else
{
lean_dec(v_endExclusive_1340_);
v___y_1329_ = v_endExclusive_1339_;
goto v___jp_1328_;
}
}
v___jp_1328_:
{
lean_object* v_startInclusive_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v_startInclusive_1330_ = lean_ctor_get(v___x_1327_, 0);
lean_inc(v_startInclusive_1330_);
lean_dec(v___x_1327_);
v___x_1331_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_1330_, v___y_1329_);
v___x_1332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
return v___x_1332_;
}
}
}
}
case 7:
{
lean_object* v_items_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v_items_1342_ = lean_ctor_get(v_x_1237_, 1);
lean_inc_ref(v_items_1342_);
lean_dec_ref_known(v_x_1237_, 2);
v___x_1343_ = lean_unsigned_to_nat(0u);
v___x_1344_ = lean_array_get_size(v_items_1342_);
v___x_1345_ = l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0(v_s_1236_, v_items_1342_, v___x_1343_, v___x_1344_);
lean_dec_ref(v_items_1342_);
v___x_1346_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg(v___x_1345_);
lean_dec_ref(v___x_1345_);
return v___x_1346_;
}
case 8:
{
lean_object* v_marker_1347_; lean_object* v_children_1348_; lean_object* v___y_1350_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v_marker_1347_ = lean_ctor_get(v_x_1237_, 0);
lean_inc_ref(v_marker_1347_);
v_children_1348_ = lean_ctor_get(v_x_1237_, 1);
lean_inc_ref(v_children_1348_);
lean_dec_ref_known(v_x_1237_, 2);
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = lean_array_get_size(v_children_1348_);
v___x_1356_ = l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0(v_s_1236_, v_children_1348_, v___x_1354_, v___x_1355_);
lean_dec_ref(v_children_1348_);
v___x_1357_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_span_x3f___redArg(v___x_1356_);
lean_dec_ref(v___x_1356_);
if (lean_obj_tag(v___x_1357_) == 0)
{
lean_object* v_endExclusive_1358_; 
v_endExclusive_1358_ = lean_ctor_get(v_marker_1347_, 1);
lean_inc(v_endExclusive_1358_);
v___y_1350_ = v_endExclusive_1358_;
goto v___jp_1349_;
}
else
{
lean_object* v_val_1359_; lean_object* v_endExclusive_1360_; 
v_val_1359_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_val_1359_);
lean_dec_ref_known(v___x_1357_, 1);
v_endExclusive_1360_ = lean_ctor_get(v_val_1359_, 1);
lean_inc(v_endExclusive_1360_);
lean_dec(v_val_1359_);
v___y_1350_ = v_endExclusive_1360_;
goto v___jp_1349_;
}
v___jp_1349_:
{
lean_object* v_startInclusive_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v_startInclusive_1351_ = lean_ctor_get(v_marker_1347_, 0);
lean_inc(v_startInclusive_1351_);
lean_dec_ref(v_marker_1347_);
v___x_1352_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_1351_, v___y_1350_);
v___x_1353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
return v___x_1353_;
}
}
case 9:
{
lean_object* v_m_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1380_; 
v_m_1361_ = lean_ctor_get(v_x_1237_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v_x_1237_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1363_ = v_x_1237_;
v_isShared_1364_ = v_isSharedCheck_1380_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_m_1361_);
lean_dec(v_x_1237_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1380_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v_openBracket_1365_; lean_object* v_destination_1366_; lean_object* v_title_x3f_1367_; lean_object* v___y_1369_; 
v_openBracket_1365_ = lean_ctor_get(v_m_1361_, 0);
lean_inc_ref(v_openBracket_1365_);
v_destination_1366_ = lean_ctor_get(v_m_1361_, 4);
lean_inc_ref(v_destination_1366_);
v_title_x3f_1367_ = lean_ctor_get(v_m_1361_, 5);
lean_inc(v_title_x3f_1367_);
lean_dec_ref(v_m_1361_);
if (lean_obj_tag(v_title_x3f_1367_) == 0)
{
lean_object* v___x_1375_; lean_object* v_endExclusive_1376_; 
v___x_1375_ = l_Lean_Markdown_LinkDestination_extent___redArg(v_destination_1366_);
v_endExclusive_1376_ = lean_ctor_get(v___x_1375_, 1);
lean_inc(v_endExclusive_1376_);
lean_dec_ref(v___x_1375_);
v___y_1369_ = v_endExclusive_1376_;
goto v___jp_1368_;
}
else
{
lean_object* v_val_1377_; lean_object* v_closer_1378_; lean_object* v_endExclusive_1379_; 
lean_dec_ref(v_destination_1366_);
v_val_1377_ = lean_ctor_get(v_title_x3f_1367_, 0);
lean_inc(v_val_1377_);
lean_dec_ref_known(v_title_x3f_1367_, 1);
v_closer_1378_ = lean_ctor_get(v_val_1377_, 2);
lean_inc_ref(v_closer_1378_);
lean_dec(v_val_1377_);
v_endExclusive_1379_ = lean_ctor_get(v_closer_1378_, 1);
lean_inc(v_endExclusive_1379_);
lean_dec_ref(v_closer_1378_);
v___y_1369_ = v_endExclusive_1379_;
goto v___jp_1368_;
}
v___jp_1368_:
{
lean_object* v_startInclusive_1370_; lean_object* v___x_1371_; lean_object* v___x_1373_; 
v_startInclusive_1370_ = lean_ctor_get(v_openBracket_1365_, 0);
lean_inc(v_startInclusive_1370_);
lean_dec_ref(v_openBracket_1365_);
v___x_1371_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_1370_, v___y_1369_);
if (v_isShared_1364_ == 0)
{
lean_ctor_set_tag(v___x_1363_, 1);
lean_ctor_set(v___x_1363_, 0, v___x_1371_);
v___x_1373_ = v___x_1363_;
goto v_reusejp_1372_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v___x_1371_);
v___x_1373_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1372_;
}
v_reusejp_1372_:
{
return v___x_1373_;
}
}
}
}
case 10:
{
lean_object* v_line_1381_; lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1388_; 
v_line_1381_ = lean_ctor_get(v_x_1237_, 0);
v_isSharedCheck_1388_ = !lean_is_exclusive(v_x_1237_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1383_ = v_x_1237_;
v_isShared_1384_ = v_isSharedCheck_1388_;
goto v_resetjp_1382_;
}
else
{
lean_inc(v_line_1381_);
lean_dec(v_x_1237_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1388_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v___x_1386_; 
if (v_isShared_1384_ == 0)
{
lean_ctor_set_tag(v___x_1383_, 1);
v___x_1386_ = v___x_1383_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v_line_1381_);
v___x_1386_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
return v___x_1386_;
}
}
}
default: 
{
lean_object* v_lines_1389_; lean_object* v___x_1390_; 
v_lines_1389_ = lean_ctor_get(v_x_1237_, 0);
lean_inc_ref(v_lines_1389_);
lean_dec_ref(v_x_1237_);
v___x_1390_ = l___private_Lean_Data_Markdown_Block_0__Lean_Markdown_VerbatimLine_span_x3f___redArg(v_lines_1389_);
lean_dec_ref(v_lines_1389_);
return v___x_1390_;
}
}
v___jp_1238_:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; 
v___x_1241_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_1239_, v___y_1240_);
v___x_1242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1242_, 0, v___x_1241_);
return v___x_1242_;
}
v___jp_1243_:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1246_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_1244_, v___y_1245_);
v___x_1247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1246_);
return v___x_1247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0_spec__0(lean_object* v_s_1391_, lean_object* v_as_1392_, size_t v_i_1393_, size_t v_stop_1394_, lean_object* v_b_1395_){
_start:
{
lean_object* v___y_1397_; uint8_t v___x_1401_; 
v___x_1401_ = lean_usize_dec_eq(v_i_1393_, v_stop_1394_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = lean_array_uget_borrowed(v_as_1392_, v_i_1393_);
lean_inc(v___x_1402_);
v___x_1403_ = l_Lean_Markdown_Block_extent_x3f(v_s_1391_, v___x_1402_);
if (lean_obj_tag(v___x_1403_) == 0)
{
v___y_1397_ = v_b_1395_;
goto v___jp_1396_;
}
else
{
lean_object* v_val_1404_; lean_object* v___x_1405_; 
v_val_1404_ = lean_ctor_get(v___x_1403_, 0);
lean_inc(v_val_1404_);
lean_dec_ref_known(v___x_1403_, 1);
v___x_1405_ = lean_array_push(v_b_1395_, v_val_1404_);
v___y_1397_ = v___x_1405_;
goto v___jp_1396_;
}
}
else
{
return v_b_1395_;
}
v___jp_1396_:
{
size_t v___x_1398_; size_t v___x_1399_; 
v___x_1398_ = ((size_t)1ULL);
v___x_1399_ = lean_usize_add(v_i_1393_, v___x_1398_);
v_i_1393_ = v___x_1399_;
v_b_1395_ = v___y_1397_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0_spec__0___boxed(lean_object* v_s_1406_, lean_object* v_as_1407_, lean_object* v_i_1408_, lean_object* v_stop_1409_, lean_object* v_b_1410_){
_start:
{
size_t v_i_boxed_1411_; size_t v_stop_boxed_1412_; lean_object* v_res_1413_; 
v_i_boxed_1411_ = lean_unbox_usize(v_i_1408_);
lean_dec(v_i_1408_);
v_stop_boxed_1412_ = lean_unbox_usize(v_stop_1409_);
lean_dec(v_stop_1409_);
v_res_1413_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0_spec__0(v_s_1406_, v_as_1407_, v_i_boxed_1411_, v_stop_boxed_1412_, v_b_1410_);
lean_dec_ref(v_as_1407_);
lean_dec_ref(v_s_1406_);
return v_res_1413_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0___boxed(lean_object* v_s_1414_, lean_object* v_as_1415_, lean_object* v_start_1416_, lean_object* v_stop_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_Array_filterMapM___at___00Lean_Markdown_Block_extent_x3f_spec__0(v_s_1414_, v_as_1415_, v_start_1416_, v_stop_1417_);
lean_dec(v_stop_1417_);
lean_dec(v_start_1416_);
lean_dec_ref(v_as_1415_);
lean_dec_ref(v_s_1414_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Block_extent_x3f___boxed(lean_object* v_s_1419_, lean_object* v_x_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l_Lean_Markdown_Block_extent_x3f(v_s_1419_, v_x_1420_);
lean_dec_ref(v_s_1419_);
return v_res_1421_;
}
}
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_FindPos(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Inline(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Block(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Inline(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_InlineSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Markdown_instInhabitedColumns_default = _init_l_Lean_Markdown_instInhabitedColumns_default();
lean_mark_persistent(l_Lean_Markdown_instInhabitedColumns_default);
l_Lean_Markdown_instInhabitedColumns = _init_l_Lean_Markdown_instInhabitedColumns();
lean_mark_persistent(l_Lean_Markdown_instInhabitedColumns);
l_Lean_Markdown_Columns_instLE = _init_l_Lean_Markdown_Columns_instLE();
lean_mark_persistent(l_Lean_Markdown_Columns_instLE);
l_Lean_Markdown_Columns_instLT = _init_l_Lean_Markdown_Columns_instLT();
lean_mark_persistent(l_Lean_Markdown_Columns_instLT);
l_Lean_Markdown_instInhabitedFenceChar_default = _init_l_Lean_Markdown_instInhabitedFenceChar_default();
l_Lean_Markdown_instInhabitedFenceChar = _init_l_Lean_Markdown_instInhabitedFenceChar();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Block(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap(uint8_t builtin);
lean_object* initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_FindPos(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Inline(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Block(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Inline(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_InlineSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Block(builtin);
}
#ifdef __cplusplus
}
#endif
