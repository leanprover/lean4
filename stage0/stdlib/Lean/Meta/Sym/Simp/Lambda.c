// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Lambda
// Imports: public import Lean.Meta.Sym.Simp.SimpM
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* l_Lean_Meta_Sym_Simp_mkRflResultCD(uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lift"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__2;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sound"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "f'"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 166, 137, 10, 240, 99, 97, 180)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "g"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 12, 229, 162, 1, 36, 3, 29)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "f"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 183, 24, 128, 148, 178, 23)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLambda_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLambda_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Simp_simpLambda___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simp___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Simp_simpLambda___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpLambda___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_unsigned_to_nat(0u);
v___x_3_ = l_Lean_Expr_bvar___override(v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_unsigned_to_nat(1u);
v___x_5_ = l_Lean_Expr_bvar___override(v___x_4_);
return v___x_5_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__7(void){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_11_ = lean_unsigned_to_nat(1u);
v___x_12_ = l_Lean_Level_ofNat(v___x_11_);
return v___x_12_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0(lean_object* v___x_13_, lean_object* v_a_14_, lean_object* v___x_15_, lean_object* v_xs_16_, lean_object* v___x_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v___x_20_, lean_object* v___x_21_, lean_object* v_00_u03b2_22_, uint8_t v___x_23_, uint8_t v___x_24_, uint8_t v___x_25_, lean_object* v___x_26_, lean_object* v_f_27_, lean_object* v_g_28_, lean_object* v_h_29_, lean_object* v___x_30_, lean_object* v_f_x27_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; uint8_t v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___y_55_; uint8_t v___y_56_; 
v___x_37_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__0));
lean_inc_ref(v___x_13_);
v___x_38_ = l_Lean_Name_mkStr2(v___x_13_, v___x_37_);
lean_inc(v_a_14_);
v___x_39_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_39_, 0, v_a_14_);
lean_ctor_set(v___x_39_, 1, v___x_15_);
v___x_40_ = l_Lean_mkConst(v___x_38_, v___x_39_);
v___x_41_ = 0;
v___x_42_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__1, &l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__1);
v___x_43_ = l_Lean_mkAppN(v___x_42_, v_xs_16_);
lean_inc_ref(v___x_43_);
lean_inc_ref_n(v_a_18_, 4);
lean_inc(v___x_17_);
v___x_44_ = l_Lean_mkLambda(v___x_17_, v___x_41_, v_a_18_, v___x_43_);
v___x_45_ = lean_unsigned_to_nat(1u);
v___x_46_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__2, &l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__2);
lean_inc_ref_n(v_a_19_, 2);
v___x_47_ = l_Lean_mkAppB(v_a_19_, v___x_46_, v___x_42_);
v___x_48_ = l_Lean_mkLambda(v___x_20_, v___x_41_, v___x_47_, v___x_43_);
v___x_49_ = l_Lean_mkLambda(v___x_21_, v___x_41_, v_a_18_, v___x_48_);
v___x_50_ = l_Lean_mkLambda(v___x_17_, v___x_41_, v_a_18_, v___x_49_);
lean_inc_ref(v_f_x27_31_);
v___x_51_ = l_Lean_mkApp6(v___x_40_, v_a_18_, v_a_19_, v_00_u03b2_22_, v___x_44_, v___x_50_, v_f_x27_31_);
v___x_52_ = lean_mk_empty_array_with_capacity(v___x_45_);
v___x_53_ = lean_array_push(v___x_52_, v_f_x27_31_);
v___x_54_ = l_Array_append___redArg(v___x_53_, v_xs_16_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_54_, v___x_51_, v___x_23_, v___x_24_, v___x_23_, v___x_24_, v___x_25_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
v___y_55_ = _res.v0;
v___y_56_ = _res.v1;
}
lean_dec_ref(v___x_54_);
if (v___y_56_ == 0)
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___y_77_; uint8_t v___y_78_; 
v___x_57_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__3));
lean_inc_ref(v___x_13_);
v___x_58_ = l_Lean_Name_mkStr2(v___x_13_, v___x_57_);
lean_inc_n(v___x_26_, 2);
v___x_59_ = l_Lean_mkConst(v___x_58_, v___x_26_);
lean_inc_ref(v_h_29_);
lean_inc_ref_n(v_g_28_, 2);
lean_inc_ref_n(v_f_27_, 2);
lean_inc_ref_n(v_a_19_, 2);
lean_inc_ref_n(v_a_18_, 3);
v___x_60_ = l_Lean_mkApp5(v___x_59_, v_a_18_, v_a_19_, v_f_27_, v_g_28_, v_h_29_);
v___x_61_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__4));
v___x_62_ = l_Lean_Name_mkStr2(v___x_13_, v___x_61_);
v___x_63_ = l_Lean_mkConst(v___x_62_, v___x_26_);
lean_inc_ref(v___x_63_);
v___x_64_ = l_Lean_mkApp3(v___x_63_, v_a_18_, v_a_19_, v_f_27_);
v___x_65_ = l_Lean_mkApp3(v___x_63_, v_a_18_, v_a_19_, v_g_28_);
v___x_66_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__6));
v___x_67_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__7, &l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__7_once, _init_l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___closed__7);
v___x_68_ = l_Lean_mkLevelMax_x27(v___x_67_, v_a_14_);
v___x_69_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v___x_26_);
v___x_70_ = l_Lean_mkConst(v___x_66_, v___x_69_);
v___x_71_ = l_Lean_mkApp6(v___x_70_, v___x_30_, v_a_18_, v___x_64_, v___x_65_, v___y_55_, v___x_60_);
v___x_72_ = lean_unsigned_to_nat(3u);
v___x_73_ = lean_mk_empty_array_with_capacity(v___x_72_);
v___x_74_ = lean_array_push(v___x_73_, v_f_27_);
v___x_75_ = lean_array_push(v___x_74_, v_g_28_);
v___x_76_ = lean_array_push(v___x_75_, v_h_29_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_76_, v___x_71_, v___x_23_, v___x_24_, v___x_23_, v___x_24_, v___x_25_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
lean_dec_ref(v___x_76_);
struct lean_results_1 _res = {v___y_77_, v___y_78_};
return _res;
}
else
{
lean_dec_ref(v___x_30_);
lean_dec_ref(v_h_29_);
lean_dec_ref(v_g_28_);
lean_dec_ref(v_f_27_);
lean_dec(v___x_26_);
lean_dec_ref(v_a_19_);
lean_dec_ref(v_a_18_);
lean_dec(v_a_14_);
lean_dec_ref(v___x_13_);
struct lean_results_1 _res = {v___y_55_, v___y_56_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___boxed(lean_object** _args){
lean_object* v___x_79_ = _args[0];
lean_object* v_a_80_ = _args[1];
lean_object* v___x_81_ = _args[2];
lean_object* v_xs_82_ = _args[3];
lean_object* v___x_83_ = _args[4];
lean_object* v_a_84_ = _args[5];
lean_object* v_a_85_ = _args[6];
lean_object* v___x_86_ = _args[7];
lean_object* v___x_87_ = _args[8];
lean_object* v_00_u03b2_88_ = _args[9];
lean_object* v___x_89_ = _args[10];
lean_object* v___x_90_ = _args[11];
lean_object* v___x_91_ = _args[12];
lean_object* v___x_92_ = _args[13];
lean_object* v_f_93_ = _args[14];
lean_object* v_g_94_ = _args[15];
lean_object* v_h_95_ = _args[16];
lean_object* v___x_96_ = _args[17];
lean_object* v_f_x27_97_ = _args[18];
lean_object* v___y_98_ = _args[19];
lean_object* v___y_99_ = _args[20];
lean_object* v___y_100_ = _args[21];
lean_object* v___y_101_ = _args[22];
lean_object* v___y_102_ = _args[23];
_start:
{
uint8_t v___x_1883__boxed_103_; uint8_t v___x_1884__boxed_104_; uint8_t v___x_1885__boxed_105_; lean_object* v_res_106_; 
v___x_1883__boxed_103_ = lean_unbox(v___x_89_);
v___x_1884__boxed_104_ = lean_unbox(v___x_90_);
v___x_1885__boxed_105_ = lean_unbox(v___x_91_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0(v___x_79_, v_a_80_, v___x_81_, v_xs_82_, v___x_83_, v_a_84_, v_a_85_, v___x_86_, v___x_87_, v_00_u03b2_88_, v___x_1883__boxed_103_, v___x_1884__boxed_104_, v___x_1885__boxed_105_, v___x_92_, v_f_93_, v_g_94_, v_h_95_, v___x_96_, v_f_x27_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
v_res_106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_106_, 0, _res.v0);
}
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
lean_dec_ref(v_xs_82_);
return v_res_106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg___lam__0(lean_object* v_k_107_, lean_object* v_b_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
lean_object* v___x_114_; 
lean_inc(v___y_112_);
lean_inc_ref(v___y_111_);
lean_inc(v___y_110_);
lean_inc_ref(v___y_109_);
v___x_114_ = lean_apply_6(v_k_107_, v_b_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_114_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_114_);
lean_dec_ref(v___x_114_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_115_, lean_object* v_b_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg___lam__0(v_k_115_, v_b_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v___y_120_);
lean_dec_ref(v___y_119_);
lean_dec(v___y_118_);
lean_dec_ref(v___y_117_);
return v_res_122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg(lean_object* v_name_123_, uint8_t v_bi_124_, lean_object* v_type_125_, lean_object* v_k_126_, uint8_t v_kind_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
lean_object* v___f_133_; lean_object* v___y_134_; uint8_t v___y_135_; 
v___f_133_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_133_, 0, v_k_126_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_123_, v_bi_124_, v_type_125_, v___f_133_, v_kind_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_);
v___y_134_ = _res.v0;
v___y_135_ = _res.v1;
}
if (v___y_135_ == 0)
{
uint8_t v_tag_136_; 
v_tag_136_ = 0;
struct lean_results_1 _res = {v___y_134_, v_tag_136_};
return _res;
}
else
{
uint8_t v_tag_137_; 
v_tag_137_ = 1;
struct lean_results_1 _res = {v___y_134_, v_tag_137_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg___boxed(lean_object* v_name_138_, lean_object* v_bi_139_, lean_object* v_type_140_, lean_object* v_k_141_, lean_object* v_kind_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
uint8_t v_bi_boxed_148_; uint8_t v_kind_boxed_149_; lean_object* v_res_150_; 
v_bi_boxed_148_ = lean_unbox(v_bi_139_);
v_kind_boxed_149_ = lean_unbox(v_kind_142_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg(v_name_138_, v_bi_boxed_148_, v_type_140_, v_k_141_, v_kind_boxed_149_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v_res_150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_150_, 0, _res.v0);
}
lean_dec(v___y_146_);
lean_dec_ref(v___y_145_);
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
return v_res_150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg(lean_object* v_name_151_, lean_object* v_type_152_, lean_object* v_k_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
uint8_t v___x_159_; uint8_t v___x_160_; 
v___x_159_ = 0;
v___x_160_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg(v_name_151_, v___x_159_, v_type_152_, v_k_153_, v___x_160_, v___y_154_, v___y_155_, v___y_156_, v___y_157_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg___boxed(lean_object* v_name_163_, lean_object* v_type_164_, lean_object* v_k_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_){
_start:
{
lean_object* v_res_171_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg(v_name_163_, v_type_164_, v_k_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
v_res_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_171_, 0, _res.v0);
}
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
return v_res_171_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1(lean_object* v_xs_178_, lean_object* v___x_179_, uint8_t v___x_180_, uint8_t v___x_181_, uint8_t v___x_182_, lean_object* v_f_183_, lean_object* v_g_184_, lean_object* v_a_185_, lean_object* v___x_186_, lean_object* v_a_187_, lean_object* v___x_188_, lean_object* v___x_189_, lean_object* v___x_190_, lean_object* v___x_191_, lean_object* v_00_u03b2_192_, lean_object* v_h_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
lean_object* v___y_199_; uint8_t v___y_200_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_178_, v___x_179_, v___x_180_, v___x_181_, v___x_181_, v___x_182_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
v___y_199_ = _res.v0;
v___y_200_ = _res.v1;
}
if (v___y_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
v___x_201_ = lean_unsigned_to_nat(2u);
v___x_202_ = lean_mk_empty_array_with_capacity(v___x_201_);
lean_inc_ref(v_f_183_);
v___x_203_ = lean_array_push(v___x_202_, v_f_183_);
lean_inc_ref(v_g_184_);
v___x_204_ = lean_array_push(v___x_203_, v_g_184_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_204_, v___y_199_, v___x_180_, v___x_181_, v___x_180_, v___x_181_, v___x_182_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
lean_dec_ref(v___x_204_);
if (v___y_206_ == 0)
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___f_215_; lean_object* v___x_216_; 
v___x_207_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__0));
v___x_208_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__1));
lean_inc(v_a_185_);
v___x_209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_209_, 0, v_a_185_);
lean_ctor_set(v___x_209_, 1, v___x_186_);
lean_inc_ref(v___x_209_);
v___x_210_ = l_Lean_mkConst(v___x_208_, v___x_209_);
lean_inc(v___y_205_);
lean_inc_ref(v_a_187_);
v___x_211_ = l_Lean_mkAppB(v___x_210_, v_a_187_, v___y_205_);
v___x_212_ = lean_box(v___x_180_);
v___x_213_ = lean_box(v___x_181_);
v___x_214_ = lean_box(v___x_182_);
lean_inc_ref(v___x_211_);
v___f_215_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__0___boxed), 24, 18);
lean_closure_set(v___f_215_, 0, v___x_207_);
lean_closure_set(v___f_215_, 1, v_a_185_);
lean_closure_set(v___f_215_, 2, v___x_188_);
lean_closure_set(v___f_215_, 3, v_xs_178_);
lean_closure_set(v___f_215_, 4, v___x_189_);
lean_closure_set(v___f_215_, 5, v_a_187_);
lean_closure_set(v___f_215_, 6, v___y_205_);
lean_closure_set(v___f_215_, 7, v___x_190_);
lean_closure_set(v___f_215_, 8, v___x_191_);
lean_closure_set(v___f_215_, 9, v_00_u03b2_192_);
lean_closure_set(v___f_215_, 10, v___x_212_);
lean_closure_set(v___f_215_, 11, v___x_213_);
lean_closure_set(v___f_215_, 12, v___x_214_);
lean_closure_set(v___f_215_, 13, v___x_209_);
lean_closure_set(v___f_215_, 14, v_f_183_);
lean_closure_set(v___f_215_, 15, v_g_184_);
lean_closure_set(v___f_215_, 16, v_h_193_);
lean_closure_set(v___f_215_, 17, v___x_211_);
v___x_216_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___closed__3));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg(v___x_216_, v___x_211_, v___f_215_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
}
else
{
lean_dec_ref(v_h_193_);
lean_dec_ref(v_00_u03b2_192_);
lean_dec(v___x_191_);
lean_dec(v___x_190_);
lean_dec(v___x_189_);
lean_dec(v___x_188_);
lean_dec_ref(v_a_187_);
lean_dec(v___x_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_g_184_);
lean_dec_ref(v_f_183_);
lean_dec_ref(v_xs_178_);
struct lean_results_1 _res = {v___y_205_, v___y_206_};
return _res;
}
}
else
{
lean_dec_ref(v_h_193_);
lean_dec_ref(v_00_u03b2_192_);
lean_dec(v___x_191_);
lean_dec(v___x_190_);
lean_dec(v___x_189_);
lean_dec(v___x_188_);
lean_dec_ref(v_a_187_);
lean_dec(v___x_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_g_184_);
lean_dec_ref(v_f_183_);
lean_dec_ref(v_xs_178_);
struct lean_results_1 _res = {v___y_199_, v___y_200_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___boxed(lean_object** _args){
lean_object* v_xs_219_ = _args[0];
lean_object* v___x_220_ = _args[1];
lean_object* v___x_221_ = _args[2];
lean_object* v___x_222_ = _args[3];
lean_object* v___x_223_ = _args[4];
lean_object* v_f_224_ = _args[5];
lean_object* v_g_225_ = _args[6];
lean_object* v_a_226_ = _args[7];
lean_object* v___x_227_ = _args[8];
lean_object* v_a_228_ = _args[9];
lean_object* v___x_229_ = _args[10];
lean_object* v___x_230_ = _args[11];
lean_object* v___x_231_ = _args[12];
lean_object* v___x_232_ = _args[13];
lean_object* v_00_u03b2_233_ = _args[14];
lean_object* v_h_234_ = _args[15];
lean_object* v___y_235_ = _args[16];
lean_object* v___y_236_ = _args[17];
lean_object* v___y_237_ = _args[18];
lean_object* v___y_238_ = _args[19];
lean_object* v___y_239_ = _args[20];
_start:
{
uint8_t v___x_2115__boxed_240_; uint8_t v___x_2116__boxed_241_; uint8_t v___x_2117__boxed_242_; lean_object* v_res_243_; 
v___x_2115__boxed_240_ = lean_unbox(v___x_221_);
v___x_2116__boxed_241_ = lean_unbox(v___x_222_);
v___x_2117__boxed_242_ = lean_unbox(v___x_223_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1(v_xs_219_, v___x_220_, v___x_2115__boxed_240_, v___x_2116__boxed_241_, v___x_2117__boxed_242_, v_f_224_, v_g_225_, v_a_226_, v___x_227_, v_a_228_, v___x_229_, v___x_230_, v___x_231_, v___x_232_, v_00_u03b2_233_, v_h_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
lean_dec(v___y_236_);
lean_dec_ref(v___y_235_);
return v_res_243_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2(lean_object* v_a_250_, lean_object* v_f_251_, lean_object* v_xs_252_, lean_object* v_00_u03b2_253_, uint8_t v___x_254_, uint8_t v___x_255_, uint8_t v___x_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v___x_259_, lean_object* v___x_260_, lean_object* v_g_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___y_274_; uint8_t v___y_275_; 
v___x_267_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__1));
v___x_268_ = lean_box(0);
v___x_269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_269_, 0, v_a_250_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
lean_inc_ref(v___x_269_);
v___x_270_ = l_Lean_mkConst(v___x_267_, v___x_269_);
lean_inc_ref(v_f_251_);
v___x_271_ = l_Lean_mkAppN(v_f_251_, v_xs_252_);
lean_inc_ref(v_g_261_);
v___x_272_ = l_Lean_mkAppN(v_g_261_, v_xs_252_);
lean_inc_ref(v_00_u03b2_253_);
v___x_273_ = l_Lean_mkApp3(v___x_270_, v_00_u03b2_253_, v___x_271_, v___x_272_);
lean_inc_ref(v___x_273_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_252_, v___x_273_, v___x_254_, v___x_255_, v___x_255_, v___x_256_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___f_280_; 
v___x_276_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___closed__3));
v___x_277_ = lean_box(v___x_254_);
v___x_278_ = lean_box(v___x_255_);
v___x_279_ = lean_box(v___x_256_);
v___f_280_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__1___boxed), 21, 15);
lean_closure_set(v___f_280_, 0, v_xs_252_);
lean_closure_set(v___f_280_, 1, v___x_273_);
lean_closure_set(v___f_280_, 2, v___x_277_);
lean_closure_set(v___f_280_, 3, v___x_278_);
lean_closure_set(v___f_280_, 4, v___x_279_);
lean_closure_set(v___f_280_, 5, v_f_251_);
lean_closure_set(v___f_280_, 6, v_g_261_);
lean_closure_set(v___f_280_, 7, v_a_257_);
lean_closure_set(v___f_280_, 8, v___x_268_);
lean_closure_set(v___f_280_, 9, v_a_258_);
lean_closure_set(v___f_280_, 10, v___x_269_);
lean_closure_set(v___f_280_, 11, v___x_259_);
lean_closure_set(v___f_280_, 12, v___x_276_);
lean_closure_set(v___f_280_, 13, v___x_260_);
lean_closure_set(v___f_280_, 14, v_00_u03b2_253_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg(v___x_276_, v___y_274_, v___f_280_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
}
else
{
lean_dec_ref(v___x_273_);
lean_dec_ref_known(v___x_269_, 2);
lean_dec_ref(v_g_261_);
lean_dec(v___x_260_);
lean_dec(v___x_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_00_u03b2_253_);
lean_dec_ref(v_xs_252_);
lean_dec_ref(v_f_251_);
struct lean_results_1 _res = {v___y_274_, v___y_275_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___boxed(lean_object** _args){
lean_object* v_a_283_ = _args[0];
lean_object* v_f_284_ = _args[1];
lean_object* v_xs_285_ = _args[2];
lean_object* v_00_u03b2_286_ = _args[3];
lean_object* v___x_287_ = _args[4];
lean_object* v___x_288_ = _args[5];
lean_object* v___x_289_ = _args[6];
lean_object* v_a_290_ = _args[7];
lean_object* v_a_291_ = _args[8];
lean_object* v___x_292_ = _args[9];
lean_object* v___x_293_ = _args[10];
lean_object* v_g_294_ = _args[11];
lean_object* v___y_295_ = _args[12];
lean_object* v___y_296_ = _args[13];
lean_object* v___y_297_ = _args[14];
lean_object* v___y_298_ = _args[15];
lean_object* v___y_299_ = _args[16];
_start:
{
uint8_t v___x_2225__boxed_300_; uint8_t v___x_2226__boxed_301_; uint8_t v___x_2227__boxed_302_; lean_object* v_res_303_; 
v___x_2225__boxed_300_ = lean_unbox(v___x_287_);
v___x_2226__boxed_301_ = lean_unbox(v___x_288_);
v___x_2227__boxed_302_ = lean_unbox(v___x_289_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2(v_a_283_, v_f_284_, v_xs_285_, v_00_u03b2_286_, v___x_2225__boxed_300_, v___x_2226__boxed_301_, v___x_2227__boxed_302_, v_a_290_, v_a_291_, v___x_292_, v___x_293_, v_g_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3(lean_object* v_a_307_, lean_object* v_xs_308_, lean_object* v_00_u03b2_309_, uint8_t v___x_310_, uint8_t v___x_311_, uint8_t v___x_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v___x_315_, lean_object* v_f_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___f_326_; 
v___x_322_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___closed__1));
v___x_323_ = lean_box(v___x_310_);
v___x_324_ = lean_box(v___x_311_);
v___x_325_ = lean_box(v___x_312_);
lean_inc_ref(v_a_314_);
v___f_326_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__2___boxed), 17, 11);
lean_closure_set(v___f_326_, 0, v_a_307_);
lean_closure_set(v___f_326_, 1, v_f_316_);
lean_closure_set(v___f_326_, 2, v_xs_308_);
lean_closure_set(v___f_326_, 3, v_00_u03b2_309_);
lean_closure_set(v___f_326_, 4, v___x_323_);
lean_closure_set(v___f_326_, 5, v___x_324_);
lean_closure_set(v___f_326_, 6, v___x_325_);
lean_closure_set(v___f_326_, 7, v_a_313_);
lean_closure_set(v___f_326_, 8, v_a_314_);
lean_closure_set(v___f_326_, 9, v___x_315_);
lean_closure_set(v___f_326_, 10, v___x_322_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg(v___x_322_, v_a_314_, v___f_326_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___boxed(lean_object* v_a_329_, lean_object* v_xs_330_, lean_object* v_00_u03b2_331_, lean_object* v___x_332_, lean_object* v___x_333_, lean_object* v___x_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v___x_337_, lean_object* v_f_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
uint8_t v___x_2310__boxed_344_; uint8_t v___x_2311__boxed_345_; uint8_t v___x_2312__boxed_346_; lean_object* v_res_347_; 
v___x_2310__boxed_344_ = lean_unbox(v___x_332_);
v___x_2311__boxed_345_ = lean_unbox(v___x_333_);
v___x_2312__boxed_346_ = lean_unbox(v___x_334_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3(v_a_329_, v_xs_330_, v_00_u03b2_331_, v___x_2310__boxed_344_, v___x_2311__boxed_345_, v___x_2312__boxed_346_, v_a_335_, v_a_336_, v___x_337_, v_f_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v___y_342_);
lean_dec_ref(v___y_341_);
lean_dec(v___y_340_);
lean_dec_ref(v___y_339_);
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor(lean_object* v_xs_351_, lean_object* v_00_u03b2_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
uint8_t v___x_358_; uint8_t v___x_359_; uint8_t v___x_360_; lean_object* v___y_361_; uint8_t v___y_362_; 
v___x_358_ = 0;
v___x_359_ = 1;
v___x_360_ = 1;
lean_inc_ref(v_00_u03b2_352_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_351_, v_00_u03b2_352_, v___x_358_, v___x_359_, v___x_359_, v___x_360_, v_a_353_, v_a_354_, v_a_355_, v_a_356_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
if (v___y_362_ == 0)
{
lean_object* v___y_363_; uint8_t v___y_364_; 
lean_inc_ref(v_00_u03b2_352_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_00_u03b2_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_);
v___y_363_ = _res.v0;
v___y_364_ = _res.v1;
}
if (v___y_364_ == 0)
{
lean_object* v___y_365_; uint8_t v___y_366_; 
lean_inc(v___y_361_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_361_, v_a_353_, v_a_354_, v_a_355_, v_a_356_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
if (v___y_366_ == 0)
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___f_371_; 
v___x_367_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___closed__1));
v___x_368_ = lean_box(v___x_358_);
v___x_369_ = lean_box(v___x_359_);
v___x_370_ = lean_box(v___x_360_);
lean_inc(v___y_361_);
v___f_371_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___lam__3___boxed), 15, 9);
lean_closure_set(v___f_371_, 0, v___y_363_);
lean_closure_set(v___f_371_, 1, v_xs_351_);
lean_closure_set(v___f_371_, 2, v_00_u03b2_352_);
lean_closure_set(v___f_371_, 3, v___x_368_);
lean_closure_set(v___f_371_, 4, v___x_369_);
lean_closure_set(v___f_371_, 5, v___x_370_);
lean_closure_set(v___f_371_, 6, v___y_365_);
lean_closure_set(v___f_371_, 7, v___y_361_);
lean_closure_set(v___f_371_, 8, v___x_367_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg(v___x_367_, v___y_361_, v___f_371_, v_a_353_, v_a_354_, v_a_355_, v_a_356_);
}
else
{
uint8_t v_tag_374_; 
lean_dec(v___y_363_);
lean_dec(v___y_361_);
lean_dec_ref(v_00_u03b2_352_);
lean_dec_ref(v_xs_351_);
v_tag_374_ = 1;
struct lean_results_1 _res = {v___y_365_, v_tag_374_};
return _res;
}
}
else
{
uint8_t v_tag_375_; 
lean_dec(v___y_361_);
lean_dec_ref(v_00_u03b2_352_);
lean_dec_ref(v_xs_351_);
v_tag_375_ = 1;
struct lean_results_1 _res = {v___y_363_, v_tag_375_};
return _res;
}
}
else
{
lean_dec_ref(v_00_u03b2_352_);
lean_dec_ref(v_xs_351_);
struct lean_results_1 _res = {v___y_361_, v___y_362_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor___boxed(lean_object* v_xs_376_, lean_object* v_00_u03b2_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor(v_xs_376_, v_00_u03b2_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
v_res_383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_383_, 0, _res.v0);
}
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
return v_res_383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0(lean_object* v_00_u03b1_384_, lean_object* v_name_385_, uint8_t v_bi_386_, lean_object* v_type_387_, lean_object* v_k_388_, uint8_t v_kind_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___redArg(v_name_385_, v_bi_386_, v_type_387_, v_k_388_, v_kind_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0___boxed(lean_object* v_00_u03b1_397_, lean_object* v_name_398_, lean_object* v_bi_399_, lean_object* v_type_400_, lean_object* v_k_401_, lean_object* v_kind_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
uint8_t v_bi_boxed_408_; uint8_t v_kind_boxed_409_; lean_object* v_res_410_; 
v_bi_boxed_408_ = lean_unbox(v_bi_399_);
v_kind_boxed_409_ = lean_unbox(v_kind_402_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0_spec__0(v_00_u03b1_397_, v_name_398_, v_bi_boxed_408_, v_type_400_, v_k_401_, v_kind_boxed_409_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
return v_res_410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0(lean_object* v_00_u03b1_411_, lean_object* v_name_412_, lean_object* v_type_413_, lean_object* v_k_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___redArg(v_name_412_, v_type_413_, v_k_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0___boxed(lean_object* v_00_u03b1_422_, lean_object* v_name_423_, lean_object* v_type_424_, lean_object* v_k_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
lean_object* v_res_431_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor_spec__0(v_00_u03b1_422_, v_name_423_, v_type_424_, v_k_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
v_res_431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_431_, 0, _res.v0);
}
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec_ref(v___y_426_);
return v_res_431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_432_, lean_object* v_vals_433_, lean_object* v_k_434_, lean_object* v_miss_435_, size_t v_i_436_){
_start:
{
size_t v___x_437_; uint8_t v___x_438_; 
v___x_437_ = lean_array_size(v_keys_432_);
v___x_438_ = lean_usize_dec_lt(v_i_436_, v___x_437_);
if (v___x_438_ == 0)
{
lean_inc(v_miss_435_);
return v_miss_435_;
}
else
{
lean_object* v_key_439_; size_t v___x_440_; size_t v___x_441_; uint8_t v___x_442_; 
v_key_439_ = lean_array_uget_borrowed(v_keys_432_, v_i_436_);
v___x_440_ = lean_ptr_addr(v_k_434_);
v___x_441_ = lean_ptr_addr(v_key_439_);
v___x_442_ = lean_usize_dec_eq(v___x_440_, v___x_441_);
if (v___x_442_ == 0)
{
size_t v___x_443_; size_t v___x_444_; 
v___x_443_ = ((size_t)1ULL);
v___x_444_ = lean_usize_add(v_i_436_, v___x_443_);
v_i_436_ = v___x_444_;
goto _start;
}
else
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = lean_array_uget_borrowed(v_vals_433_, v_i_436_);
lean_inc(v___x_446_);
v___x_447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
return v___x_447_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_448_, lean_object* v_vals_449_, lean_object* v_k_450_, lean_object* v_miss_451_, lean_object* v_i_452_){
_start:
{
size_t v_i_boxed_453_; lean_object* v_res_454_; 
v_i_boxed_453_ = lean_unbox_usize(v_i_452_);
lean_dec(v_i_452_);
v_res_454_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___redArg(v_keys_448_, v_vals_449_, v_k_450_, v_miss_451_, v_i_boxed_453_);
lean_dec(v_miss_451_);
lean_dec_ref(v_k_450_);
lean_dec_ref(v_vals_449_);
lean_dec_ref(v_keys_448_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___redArg(lean_object* v_x_455_, size_t v_x_456_, lean_object* v_x_457_){
_start:
{
if (lean_ptr_tag(v_x_455_) == 0)
{
lean_object* v_es_458_; lean_object* v___x_459_; size_t v___x_460_; size_t v___x_461_; lean_object* v_j_462_; lean_object* v___x_463_; 
v_es_458_ = lean_ctor_get(v_x_455_, 0);
v___x_459_ = lean_box(2);
v___x_460_ = ((size_t)31ULL);
v___x_461_ = lean_usize_land(v_x_456_, v___x_460_);
v_j_462_ = lean_usize_to_nat(v___x_461_);
v___x_463_ = lean_array_get_borrowed(v___x_459_, v_es_458_, v_j_462_);
lean_dec(v_j_462_);
switch(lean_obj_tag(v___x_463_))
{
case 0:
{
lean_object* v_key_464_; lean_object* v_val_465_; size_t v___x_466_; size_t v___x_467_; uint8_t v___x_468_; 
v_key_464_ = lean_ctor_get(v___x_463_, 0);
v_val_465_ = lean_ctor_get(v___x_463_, 1);
v___x_466_ = lean_ptr_addr(v_x_457_);
v___x_467_ = lean_ptr_addr(v_key_464_);
v___x_468_ = lean_usize_dec_eq(v___x_466_, v___x_467_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; 
v___x_469_ = lean_box(0);
return v___x_469_;
}
else
{
lean_object* v___x_470_; 
lean_inc(v_val_465_);
v___x_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_470_, 0, v_val_465_);
return v___x_470_;
}
}
case 1:
{
lean_object* v_node_471_; size_t v___x_472_; size_t v___x_473_; 
v_node_471_ = lean_ctor_get(v___x_463_, 0);
v___x_472_ = ((size_t)5ULL);
v___x_473_ = lean_usize_shift_right(v_x_456_, v___x_472_);
v_x_455_ = v_node_471_;
v_x_456_ = v___x_473_;
goto _start;
}
case 2:
{
lean_object* v___x_475_; 
v___x_475_ = lean_box(0);
return v___x_475_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_476_; lean_object* v_vs_477_; lean_object* v___x_478_; size_t v_i_479_; lean_object* v___x_480_; 
v_ks_476_ = lean_ctor_get(v_x_455_, 0);
v_vs_477_ = lean_ctor_get(v_x_455_, 1);
v___x_478_ = lean_box(0);
v_i_479_ = ((size_t)0ULL);
v___x_480_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___redArg(v_ks_476_, v_vs_477_, v_x_457_, v___x_478_, v_i_479_);
return v___x_480_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___redArg___boxed(lean_object* v_x_481_, lean_object* v_x_482_, lean_object* v_x_483_){
_start:
{
size_t v_x_6498__boxed_484_; lean_object* v_res_485_; 
v_x_6498__boxed_484_ = lean_unbox_usize(v_x_482_);
lean_dec(v_x_482_);
v_res_485_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___redArg(v_x_481_, v_x_6498__boxed_484_, v_x_483_);
lean_dec_ref(v_x_483_);
lean_dec_ref(v_x_481_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___redArg(lean_object* v_x_486_, lean_object* v_x_487_){
_start:
{
size_t v___x_488_; size_t v___x_489_; size_t v___x_490_; uint64_t v___x_491_; size_t v___x_492_; lean_object* v___x_493_; 
v___x_488_ = lean_ptr_addr(v_x_487_);
v___x_489_ = ((size_t)3ULL);
v___x_490_ = lean_usize_shift_right(v___x_488_, v___x_489_);
v___x_491_ = lean_usize_to_uint64(v___x_490_);
v___x_492_ = lean_uint64_to_usize(v___x_491_);
v___x_493_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___redArg(v_x_486_, v___x_492_, v_x_487_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___redArg___boxed(lean_object* v_x_494_, lean_object* v_x_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___redArg(v_x_494_, v_x_495_);
lean_dec_ref(v_x_495_);
lean_dec_ref(v_x_494_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_497_, lean_object* v_x_498_, lean_object* v_x_499_, lean_object* v_x_500_){
_start:
{
lean_object* v_ks_501_; lean_object* v_vs_502_; lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_528_; 
v_ks_501_ = lean_ctor_get(v_x_497_, 0);
v_vs_502_ = lean_ctor_get(v_x_497_, 1);
v_isSharedCheck_528_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_528_ == 0)
{
v___x_504_ = v_x_497_;
v_isShared_505_ = v_isSharedCheck_528_;
goto v_resetjp_503_;
}
else
{
lean_inc(v_vs_502_);
lean_inc(v_ks_501_);
lean_dec(v_x_497_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_528_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_506_ = lean_array_get_size(v_ks_501_);
v___x_507_ = lean_nat_dec_lt(v_x_498_, v___x_506_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_511_; 
lean_dec(v_x_498_);
v___x_508_ = lean_array_push(v_ks_501_, v_x_499_);
v___x_509_ = lean_array_push(v_vs_502_, v_x_500_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 1, v___x_509_);
lean_ctor_set(v___x_504_, 0, v___x_508_);
v___x_511_ = v___x_504_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_512_, 1, v___x_509_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
else
{
lean_object* v_k_x27_513_; size_t v___x_514_; size_t v___x_515_; uint8_t v___x_516_; 
v_k_x27_513_ = lean_array_fget_borrowed(v_ks_501_, v_x_498_);
v___x_514_ = lean_ptr_addr(v_x_499_);
v___x_515_ = lean_ptr_addr(v_k_x27_513_);
v___x_516_ = lean_usize_dec_eq(v___x_514_, v___x_515_);
if (v___x_516_ == 0)
{
lean_object* v___x_518_; 
if (v_isShared_505_ == 0)
{
v___x_518_ = v___x_504_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_ks_501_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_vs_502_);
v___x_518_ = v_reuseFailAlloc_522_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = lean_unsigned_to_nat(1u);
v___x_520_ = lean_nat_add(v_x_498_, v___x_519_);
lean_dec(v_x_498_);
v_x_497_ = v___x_518_;
v_x_498_ = v___x_520_;
goto _start;
}
}
else
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_523_ = lean_array_fset(v_ks_501_, v_x_498_, v_x_499_);
v___x_524_ = lean_array_fset(v_vs_502_, v_x_498_, v_x_500_);
lean_dec(v_x_498_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 1, v___x_524_);
lean_ctor_set(v___x_504_, 0, v___x_523_);
v___x_526_ = v___x_504_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_523_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v___x_524_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4___redArg(lean_object* v_n_529_, lean_object* v_k_530_, lean_object* v_v_531_){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_532_ = lean_unsigned_to_nat(0u);
v___x_533_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4_spec__5___redArg(v_n_529_, v___x_532_, v_k_530_, v_v_531_);
return v___x_533_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg(lean_object* v_x_535_, size_t v_x_536_, size_t v_x_537_, lean_object* v_x_538_, lean_object* v_x_539_){
_start:
{
if (lean_ptr_tag(v_x_535_) == 0)
{
lean_object* v_es_540_; size_t v___x_541_; size_t v___x_542_; lean_object* v_j_543_; lean_object* v___x_544_; uint8_t v___x_545_; 
v_es_540_ = lean_ctor_get(v_x_535_, 0);
v___x_541_ = ((size_t)31ULL);
v___x_542_ = lean_usize_land(v_x_536_, v___x_541_);
v_j_543_ = lean_usize_to_nat(v___x_542_);
v___x_544_ = lean_array_get_size(v_es_540_);
v___x_545_ = lean_nat_dec_lt(v_j_543_, v___x_544_);
if (v___x_545_ == 0)
{
lean_dec(v_j_543_);
lean_dec(v_x_539_);
lean_dec_ref(v_x_538_);
return v_x_535_;
}
else
{
lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_587_; 
lean_inc_ref(v_es_540_);
v_isSharedCheck_587_ = !lean_is_exclusive(v_x_535_);
if (v_isSharedCheck_587_ == 0)
{
lean_object* v_unused_588_; 
v_unused_588_ = lean_ctor_get(v_x_535_, 0);
lean_dec(v_unused_588_);
v___x_547_ = v_x_535_;
v_isShared_548_ = v_isSharedCheck_587_;
goto v_resetjp_546_;
}
else
{
lean_dec(v_x_535_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_587_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v_xs_549_; lean_object* v_v_550_; lean_object* v___x_551_; lean_object* v_xs_x27_552_; lean_object* v___y_554_; 
v_xs_549_ = lean_ensure_exclusive_array(v_es_540_);
v_v_550_ = lean_array_fget_borrowed(v_xs_549_, v_j_543_);
v___x_551_ = lean_box(0);
v_xs_x27_552_ = lean_array_fset_exclusive_no_dec(v_xs_549_, v_j_543_, v___x_551_);
switch(lean_obj_tag(v_v_550_))
{
case 0:
{
lean_object* v_key_559_; lean_object* v_val_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_572_; 
v_key_559_ = lean_ctor_get(v_v_550_, 0);
v_val_560_ = lean_ctor_get(v_v_550_, 1);
v_isSharedCheck_572_ = !lean_is_exclusive(v_v_550_);
if (v_isSharedCheck_572_ == 0)
{
v___x_562_ = v_v_550_;
v_isShared_563_ = v_isSharedCheck_572_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_val_560_);
lean_inc(v_key_559_);
lean_dec(v_v_550_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_572_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
size_t v___x_564_; size_t v___x_565_; uint8_t v___x_566_; 
v___x_564_ = lean_ptr_addr(v_x_538_);
v___x_565_ = lean_ptr_addr(v_key_559_);
v___x_566_ = lean_usize_dec_eq(v___x_564_, v___x_565_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; 
lean_del_object(v___x_562_);
v___x_567_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_559_, v_val_560_, v_x_538_, v_x_539_);
v___x_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
v___y_554_ = v___x_568_;
goto v___jp_553_;
}
else
{
lean_object* v___x_570_; 
lean_dec(v_val_560_);
lean_dec(v_key_559_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 1, v_x_539_);
lean_ctor_set(v___x_562_, 0, v_x_538_);
v___x_570_ = v___x_562_;
goto v_reusejp_569_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_x_538_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v_x_539_);
v___x_570_ = v_reuseFailAlloc_571_;
goto v_reusejp_569_;
}
v_reusejp_569_:
{
v___y_554_ = v___x_570_;
goto v___jp_553_;
}
}
}
}
case 1:
{
lean_object* v_node_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_585_; 
v_node_573_ = lean_ctor_get(v_v_550_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v_v_550_);
if (v_isSharedCheck_585_ == 0)
{
v___x_575_ = v_v_550_;
v_isShared_576_ = v_isSharedCheck_585_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_node_573_);
lean_dec(v_v_550_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_585_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
size_t v___x_577_; size_t v___x_578_; size_t v___x_579_; size_t v___x_580_; lean_object* v___x_581_; lean_object* v___x_583_; 
v___x_577_ = ((size_t)5ULL);
v___x_578_ = lean_usize_shift_right(v_x_536_, v___x_577_);
v___x_579_ = ((size_t)1ULL);
v___x_580_ = lean_usize_add(v_x_537_, v___x_579_);
v___x_581_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg(v_node_573_, v___x_578_, v___x_580_, v_x_538_, v_x_539_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_581_);
v___x_583_ = v___x_575_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v___x_581_);
v___x_583_ = v_reuseFailAlloc_584_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
v___y_554_ = v___x_583_;
goto v___jp_553_;
}
}
}
case 2:
{
lean_object* v___x_586_; 
v___x_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_586_, 0, v_x_538_);
lean_ctor_set(v___x_586_, 1, v_x_539_);
v___y_554_ = v___x_586_;
goto v___jp_553_;
}
default: LEAN_UNREACHABLE();
}
v___jp_553_:
{
lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_555_ = lean_array_fset(v_xs_x27_552_, v_j_543_, v___y_554_);
lean_dec(v_j_543_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 0, v___x_555_);
v___x_557_ = v___x_547_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v___x_555_);
v___x_557_ = v_reuseFailAlloc_558_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
return v___x_557_;
}
}
}
}
}
else
{
lean_object* v_ks_589_; lean_object* v_vs_590_; lean_object* v___x_592_; uint8_t v_isShared_593_; uint8_t v_isSharedCheck_608_; 
v_ks_589_ = lean_ctor_get(v_x_535_, 0);
v_vs_590_ = lean_ctor_get(v_x_535_, 1);
v_isSharedCheck_608_ = !lean_is_exclusive(v_x_535_);
if (v_isSharedCheck_608_ == 0)
{
v___x_592_ = v_x_535_;
v_isShared_593_ = v_isSharedCheck_608_;
goto v_resetjp_591_;
}
else
{
lean_inc(v_vs_590_);
lean_inc(v_ks_589_);
lean_dec(v_x_535_);
v___x_592_ = lean_box(0);
v_isShared_593_ = v_isSharedCheck_608_;
goto v_resetjp_591_;
}
v_resetjp_591_:
{
lean_object* v___x_595_; 
if (v_isShared_593_ == 0)
{
v___x_595_ = v___x_592_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_ks_589_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_vs_590_);
v___x_595_ = v_reuseFailAlloc_607_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
lean_object* v_newNode_596_; size_t v___x_597_; uint8_t v___x_598_; 
v_newNode_596_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4___redArg(v___x_595_, v_x_538_, v_x_539_);
v___x_597_ = ((size_t)7ULL);
v___x_598_ = lean_usize_dec_le(v___x_597_, v_x_537_);
if (v___x_598_ == 0)
{
lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_599_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_596_);
v___x_600_ = lean_unsigned_to_nat(4u);
v___x_601_ = lean_nat_dec_lt(v___x_599_, v___x_600_);
lean_dec(v___x_599_);
if (v___x_601_ == 0)
{
lean_object* v_ks_602_; lean_object* v_vs_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v_ks_602_ = lean_ctor_get(v_newNode_596_, 0);
lean_inc_ref(v_ks_602_);
v_vs_603_ = lean_ctor_get(v_newNode_596_, 1);
lean_inc_ref(v_vs_603_);
lean_dec_ref(v_newNode_596_);
v___x_604_ = lean_unsigned_to_nat(0u);
v___x_605_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg___closed__0);
v___x_606_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___redArg(v_x_537_, v_ks_602_, v_vs_603_, v___x_604_, v___x_605_);
lean_dec_ref(v_vs_603_);
lean_dec_ref(v_ks_602_);
return v___x_606_;
}
else
{
return v_newNode_596_;
}
}
else
{
return v_newNode_596_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___redArg(size_t v_depth_609_, lean_object* v_keys_610_, lean_object* v_vals_611_, lean_object* v_i_612_, lean_object* v_entries_613_){
_start:
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = lean_array_get_size(v_keys_610_);
v___x_615_ = lean_nat_dec_lt(v_i_612_, v___x_614_);
if (v___x_615_ == 0)
{
lean_dec(v_i_612_);
return v_entries_613_;
}
else
{
lean_object* v_k_616_; lean_object* v_v_617_; size_t v___x_618_; size_t v___x_619_; size_t v___x_620_; uint64_t v___x_621_; size_t v_h_622_; size_t v___x_623_; lean_object* v___x_624_; size_t v___x_625_; size_t v___x_626_; size_t v___x_627_; size_t v_h_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v_k_616_ = lean_array_fget_borrowed(v_keys_610_, v_i_612_);
v_v_617_ = lean_array_fget_borrowed(v_vals_611_, v_i_612_);
v___x_618_ = lean_ptr_addr(v_k_616_);
v___x_619_ = ((size_t)3ULL);
v___x_620_ = lean_usize_shift_right(v___x_618_, v___x_619_);
v___x_621_ = lean_usize_to_uint64(v___x_620_);
v_h_622_ = lean_uint64_to_usize(v___x_621_);
v___x_623_ = ((size_t)5ULL);
v___x_624_ = lean_unsigned_to_nat(1u);
v___x_625_ = ((size_t)1ULL);
v___x_626_ = lean_usize_sub(v_depth_609_, v___x_625_);
v___x_627_ = lean_usize_mul(v___x_623_, v___x_626_);
v_h_628_ = lean_usize_shift_right(v_h_622_, v___x_627_);
v___x_629_ = lean_nat_add(v_i_612_, v___x_624_);
lean_dec(v_i_612_);
lean_inc(v_v_617_);
lean_inc(v_k_616_);
v___x_630_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg(v_entries_613_, v_h_628_, v_depth_609_, v_k_616_, v_v_617_);
v_i_612_ = v___x_629_;
v_entries_613_ = v___x_630_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_632_, lean_object* v_keys_633_, lean_object* v_vals_634_, lean_object* v_i_635_, lean_object* v_entries_636_){
_start:
{
size_t v_depth_boxed_637_; lean_object* v_res_638_; 
v_depth_boxed_637_ = lean_unbox_usize(v_depth_632_);
lean_dec(v_depth_632_);
v_res_638_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___redArg(v_depth_boxed_637_, v_keys_633_, v_vals_634_, v_i_635_, v_entries_636_);
lean_dec_ref(v_vals_634_);
lean_dec_ref(v_keys_633_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg___boxed(lean_object* v_x_639_, lean_object* v_x_640_, lean_object* v_x_641_, lean_object* v_x_642_, lean_object* v_x_643_){
_start:
{
size_t v_x_6650__boxed_644_; size_t v_x_6651__boxed_645_; lean_object* v_res_646_; 
v_x_6650__boxed_644_ = lean_unbox_usize(v_x_640_);
lean_dec(v_x_640_);
v_x_6651__boxed_645_ = lean_unbox_usize(v_x_641_);
lean_dec(v_x_641_);
v_res_646_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg(v_x_639_, v_x_6650__boxed_644_, v_x_6651__boxed_645_, v_x_642_, v_x_643_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1___redArg(lean_object* v_x_647_, lean_object* v_x_648_, lean_object* v_x_649_){
_start:
{
size_t v___x_650_; size_t v___x_651_; size_t v___x_652_; uint64_t v___x_653_; size_t v___x_654_; size_t v___x_655_; lean_object* v___x_656_; 
v___x_650_ = lean_ptr_addr(v_x_648_);
v___x_651_ = ((size_t)3ULL);
v___x_652_ = lean_usize_shift_right(v___x_650_, v___x_651_);
v___x_653_ = lean_usize_to_uint64(v___x_652_);
v___x_654_ = lean_uint64_to_usize(v___x_653_);
v___x_655_ = ((size_t)1ULL);
v___x_656_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg(v_x_647_, v___x_654_, v___x_655_, v_x_648_, v_x_649_);
return v___x_656_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___redArg(lean_object* v_e_657_, lean_object* v_xs_658_, lean_object* v_b_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = lean_infer_type(v_e_657_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
if (lean_ptr_tag(v___x_666_) == 0)
{
lean_object* v_a_667_; lean_object* v___x_668_; lean_object* v_funext_669_; lean_object* v___x_670_; 
v_a_667_ = lean_ctor_get(v___x_666_, 0);
lean_inc(v_a_667_);
lean_dec_ref_known(v___x_666_, 1);
v___x_668_ = lean_st_ref_get(v_a_660_);
v_funext_669_ = lean_ctor_get(v___x_668_, 3);
lean_inc_ref(v_funext_669_);
lean_dec(v___x_668_);
v___x_670_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___redArg(v_funext_669_, v_a_667_);
lean_dec_ref(v_funext_669_);
if (lean_obj_tag(v___x_670_) == 1)
{
lean_object* v_val_671_; uint8_t v_tag_672_; 
lean_dec(v_a_667_);
lean_dec_ref(v_b_659_);
lean_dec_ref(v_xs_658_);
v_val_671_ = lean_ctor_get(v___x_670_, 0);
lean_inc(v_val_671_);
lean_dec_ref_known(v___x_670_, 1);
v_tag_672_ = 0;
struct lean_results_1 _res = {v_val_671_, v_tag_672_};
return _res;
}
else
{
lean_object* v___x_673_; 
lean_dec(v___x_670_);
v___x_673_ = lean_infer_type(v_b_659_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
if (lean_ptr_tag(v___x_673_) == 0)
{
lean_object* v_a_674_; lean_object* v___y_675_; uint8_t v___y_676_; 
v_a_674_ = lean_ctor_get(v___x_673_, 0);
lean_inc(v_a_674_);
lean_dec_ref_known(v___x_673_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_mkFunextFor(v_xs_658_, v_a_674_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
v___y_675_ = _res.v0;
v___y_676_ = _res.v1;
}
if (v___y_676_ == 0)
{
lean_object* v___x_677_; lean_object* v_numSteps_678_; lean_object* v_persistentCache_679_; lean_object* v_transientCache_680_; lean_object* v_funext_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_691_; 
v___x_677_ = lean_st_ref_take(v_a_660_);
v_numSteps_678_ = lean_ctor_get(v___x_677_, 0);
v_persistentCache_679_ = lean_ctor_get(v___x_677_, 1);
v_transientCache_680_ = lean_ctor_get(v___x_677_, 2);
v_funext_681_ = lean_ctor_get(v___x_677_, 3);
v_isSharedCheck_691_ = !lean_is_exclusive(v___x_677_);
if (v_isSharedCheck_691_ == 0)
{
v___x_683_ = v___x_677_;
v_isShared_684_ = v_isSharedCheck_691_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_funext_681_);
lean_inc(v_transientCache_680_);
lean_inc(v_persistentCache_679_);
lean_inc(v_numSteps_678_);
lean_dec(v___x_677_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_691_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v___x_685_; lean_object* v___x_687_; 
lean_inc(v___y_675_);
v___x_685_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1___redArg(v_funext_681_, v_a_667_, v___y_675_);
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 3, v___x_685_);
v___x_687_ = v___x_683_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_numSteps_678_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_persistentCache_679_);
lean_ctor_set(v_reuseFailAlloc_690_, 2, v_transientCache_680_);
lean_ctor_set(v_reuseFailAlloc_690_, 3, v___x_685_);
v___x_687_ = v_reuseFailAlloc_690_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
lean_object* v___x_688_; uint8_t v_tag_689_; 
v___x_688_ = lean_st_ref_put(v_a_660_, v___x_687_);
v_tag_689_ = 0;
struct lean_results_1 _res = {v___y_675_, v_tag_689_};
return _res;
}
}
}
else
{
lean_dec(v_a_667_);
struct lean_results_1 _res = {v___y_675_, v___y_676_};
return _res;
}
}
else
{
lean_dec(v_a_667_);
lean_dec_ref(v_xs_658_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_673_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_673_);
lean_dec_ref(v___x_673_);
return _res;
}
}
}
else
{
lean_dec_ref(v_b_659_);
lean_dec_ref(v_xs_658_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_666_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_666_);
lean_dec_ref(v___x_666_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___redArg___boxed(lean_object* v_e_692_, lean_object* v_xs_693_, lean_object* v_b_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_){
_start:
{
lean_object* v_res_701_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___redArg(v_e_692_, v_xs_693_, v_b_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_);
v_res_701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_701_, 0, _res.v0);
}
lean_dec(v_a_699_);
lean_dec_ref(v_a_698_);
lean_dec(v_a_697_);
lean_dec_ref(v_a_696_);
lean_dec(v_a_695_);
return v_res_701_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext(lean_object* v_e_702_, lean_object* v_xs_703_, lean_object* v_b_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___redArg(v_e_702_, v_xs_703_, v_b_704_, v_a_707_, v_a_710_, v_a_711_, v_a_712_, v_a_713_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___boxed(lean_object* v_e_717_, lean_object* v_xs_718_, lean_object* v_b_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_){
_start:
{
lean_object* v_res_730_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext(v_e_717_, v_xs_718_, v_b_719_, v_a_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
lean_dec(v_a_728_);
lean_dec_ref(v_a_727_);
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec_ref(v_a_723_);
lean_dec(v_a_722_);
lean_dec_ref(v_a_721_);
lean_dec(v_a_720_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0(lean_object* v_00_u03b2_731_, lean_object* v_x_732_, lean_object* v_x_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___redArg(v_x_732_, v_x_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0___boxed(lean_object* v_00_u03b2_735_, lean_object* v_x_736_, lean_object* v_x_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0(v_00_u03b2_735_, v_x_736_, v_x_737_);
lean_dec_ref(v_x_737_);
lean_dec_ref(v_x_736_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1(lean_object* v_00_u03b2_739_, lean_object* v_x_740_, lean_object* v_x_741_, lean_object* v_x_742_){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1___redArg(v_x_740_, v_x_741_, v_x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0(lean_object* v_00_u03b2_744_, lean_object* v_x_745_, size_t v_x_746_, lean_object* v_x_747_){
_start:
{
lean_object* v___x_748_; 
v___x_748_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___redArg(v_x_745_, v_x_746_, v_x_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0___boxed(lean_object* v_00_u03b2_749_, lean_object* v_x_750_, lean_object* v_x_751_, lean_object* v_x_752_){
_start:
{
size_t v_x_6907__boxed_753_; lean_object* v_res_754_; 
v_x_6907__boxed_753_ = lean_unbox_usize(v_x_751_);
lean_dec(v_x_751_);
v_res_754_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0(v_00_u03b2_749_, v_x_750_, v_x_6907__boxed_753_, v_x_752_);
lean_dec_ref(v_x_752_);
lean_dec_ref(v_x_750_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2(lean_object* v_00_u03b2_755_, lean_object* v_x_756_, size_t v_x_757_, size_t v_x_758_, lean_object* v_x_759_, lean_object* v_x_760_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___redArg(v_x_756_, v_x_757_, v_x_758_, v_x_759_, v_x_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2___boxed(lean_object* v_00_u03b2_762_, lean_object* v_x_763_, lean_object* v_x_764_, lean_object* v_x_765_, lean_object* v_x_766_, lean_object* v_x_767_){
_start:
{
size_t v_x_6918__boxed_768_; size_t v_x_6919__boxed_769_; lean_object* v_res_770_; 
v_x_6918__boxed_768_ = lean_unbox_usize(v_x_764_);
lean_dec(v_x_764_);
v_x_6919__boxed_769_ = lean_unbox_usize(v_x_765_);
lean_dec(v_x_765_);
v_res_770_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2(v_00_u03b2_762_, v_x_763_, v_x_6918__boxed_768_, v_x_6919__boxed_769_, v_x_766_, v_x_767_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_771_, lean_object* v_keys_772_, lean_object* v_vals_773_, lean_object* v_heq_774_, lean_object* v_k_775_, lean_object* v_miss_776_, size_t v_i_777_){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___redArg(v_keys_772_, v_vals_773_, v_k_775_, v_miss_776_, v_i_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_779_, lean_object* v_keys_780_, lean_object* v_vals_781_, lean_object* v_heq_782_, lean_object* v_k_783_, lean_object* v_miss_784_, lean_object* v_i_785_){
_start:
{
size_t v_i_boxed_786_; lean_object* v_res_787_; 
v_i_boxed_786_ = lean_unbox_usize(v_i_785_);
lean_dec(v_i_785_);
v_res_787_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__0_spec__0_spec__1(v_00_u03b2_779_, v_keys_780_, v_vals_781_, v_heq_782_, v_k_783_, v_miss_784_, v_i_boxed_786_);
lean_dec(v_miss_784_);
lean_dec_ref(v_k_783_);
lean_dec_ref(v_vals_781_);
lean_dec_ref(v_keys_780_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_788_, lean_object* v_n_789_, lean_object* v_k_790_, lean_object* v_v_791_){
_start:
{
lean_object* v___x_792_; 
v___x_792_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4___redArg(v_n_789_, v_k_790_, v_v_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_793_, size_t v_depth_794_, lean_object* v_keys_795_, lean_object* v_vals_796_, lean_object* v_heq_797_, lean_object* v_i_798_, lean_object* v_entries_799_){
_start:
{
lean_object* v___x_800_; 
v___x_800_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___redArg(v_depth_794_, v_keys_795_, v_vals_796_, v_i_798_, v_entries_799_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_801_, lean_object* v_depth_802_, lean_object* v_keys_803_, lean_object* v_vals_804_, lean_object* v_heq_805_, lean_object* v_i_806_, lean_object* v_entries_807_){
_start:
{
size_t v_depth_boxed_808_; lean_object* v_res_809_; 
v_depth_boxed_808_ = lean_unbox_usize(v_depth_802_);
lean_dec(v_depth_802_);
v_res_809_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__5(v_00_u03b2_801_, v_depth_boxed_808_, v_keys_803_, v_vals_804_, v_heq_805_, v_i_806_, v_entries_807_);
lean_dec_ref(v_vals_804_);
lean_dec_ref(v_keys_803_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_810_, lean_object* v_x_811_, lean_object* v_x_812_, lean_object* v_x_813_, lean_object* v_x_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext_spec__1_spec__2_spec__4_spec__5___redArg(v_x_811_, v_x_812_, v_x_813_, v_x_814_);
return v___x_815_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_main(lean_object* v_simpBody_816_, lean_object* v_e_817_, lean_object* v_xs_818_, lean_object* v_b_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_){
_start:
{
lean_object* v___x_830_; 
lean_inc(v_a_828_);
lean_inc_ref(v_a_827_);
lean_inc(v_a_826_);
lean_inc_ref(v_a_825_);
lean_inc(v_a_824_);
lean_inc_ref(v_a_823_);
lean_inc(v_a_822_);
lean_inc_ref(v_a_821_);
lean_inc(v_a_820_);
lean_inc_ref(v_b_819_);
v___x_830_ = lean_apply_11(v_simpBody_816_, v_b_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, lean_box(0));
if (lean_ptr_tag(v___x_830_) == 0)
{
lean_object* v_a_831_; 
v_a_831_ = lean_ctor_get(v___x_830_, 0);
lean_inc(v_a_831_);
lean_dec_ref_known(v___x_830_, 1);
if (lean_obj_tag(v_a_831_) == 0)
{
uint8_t v_contextDependent_832_; lean_object* v___x_833_; uint8_t v_tag_834_; 
lean_dec_ref(v_b_819_);
lean_dec_ref(v_xs_818_);
lean_dec_ref(v_e_817_);
v_contextDependent_832_ = lean_ctor_get_uint8(v_a_831_, 1);
lean_dec_ref_known(v_a_831_, 0);
v___x_833_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_contextDependent_832_);
v_tag_834_ = 0;
struct lean_results_1 _res = {v___x_833_, v_tag_834_};
return _res;
}
else
{
lean_object* v_e_x27_835_; lean_object* v_proof_836_; uint8_t v_contextDependent_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_861_; 
v_e_x27_835_ = lean_ctor_get(v_a_831_, 0);
v_proof_836_ = lean_ctor_get(v_a_831_, 1);
v_contextDependent_837_ = lean_ctor_get_uint8(v_a_831_, sizeof(void*)*2 + 1);
v_isSharedCheck_861_ = !lean_is_exclusive(v_a_831_);
if (v_isSharedCheck_861_ == 0)
{
v___x_839_ = v_a_831_;
v_isShared_840_ = v_isSharedCheck_861_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_proof_836_);
lean_inc(v_e_x27_835_);
lean_dec(v_a_831_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_861_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
uint8_t v___x_841_; uint8_t v___x_842_; uint8_t v___x_843_; lean_object* v___y_844_; uint8_t v___y_845_; 
v___x_841_ = 0;
v___x_842_ = 1;
v___x_843_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_818_, v_proof_836_, v___x_841_, v___x_842_, v___x_841_, v___x_842_, v___x_843_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
if (v___y_845_ == 0)
{
lean_object* v___y_846_; uint8_t v___y_847_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_818_, v_e_x27_835_, v___x_841_, v___x_842_, v___x_841_, v___x_842_, v___x_843_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
v___y_846_ = _res.v0;
v___y_847_ = _res.v1;
}
if (v___y_847_ == 0)
{
lean_object* v___y_848_; uint8_t v___y_849_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_846_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
v___y_848_ = _res.v0;
v___y_849_ = _res.v1;
}
if (v___y_849_ == 0)
{
lean_object* v___y_850_; uint8_t v___y_851_; 
lean_inc_ref(v_e_817_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_getFunext___redArg(v_e_817_, v_xs_818_, v_b_819_, v_a_822_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
v___y_850_ = _res.v0;
v___y_851_ = _res.v1;
}
if (v___y_851_ == 0)
{
lean_object* v___x_852_; lean_object* v___x_854_; 
lean_inc(v___y_848_);
v___x_852_ = l_Lean_mkApp3(v___y_850_, v_e_817_, v___y_848_, v___y_844_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 1, v___x_852_);
lean_ctor_set(v___x_839_, 0, v___y_848_);
v___x_854_ = v___x_839_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___y_848_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v___x_852_);
lean_ctor_set_uint8(v_reuseFailAlloc_856_, sizeof(void*)*2 + 1, v_contextDependent_837_);
v___x_854_ = v_reuseFailAlloc_856_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
uint8_t v_tag_855_; 
lean_ctor_set_uint8(v___x_854_, sizeof(void*)*2, v___x_841_);
v_tag_855_ = 0;
struct lean_results_1 _res = {v___x_854_, v_tag_855_};
return _res;
}
}
else
{
uint8_t v_tag_857_; 
lean_dec(v___y_848_);
lean_dec(v___y_844_);
lean_del_object(v___x_839_);
lean_dec_ref(v_e_817_);
v_tag_857_ = 1;
struct lean_results_1 _res = {v___y_850_, v_tag_857_};
return _res;
}
}
else
{
uint8_t v_tag_858_; 
lean_dec(v___y_844_);
lean_del_object(v___x_839_);
lean_dec_ref(v_b_819_);
lean_dec_ref(v_xs_818_);
lean_dec_ref(v_e_817_);
v_tag_858_ = 1;
struct lean_results_1 _res = {v___y_848_, v_tag_858_};
return _res;
}
}
else
{
uint8_t v_tag_859_; 
lean_dec(v___y_844_);
lean_del_object(v___x_839_);
lean_dec_ref(v_b_819_);
lean_dec_ref(v_xs_818_);
lean_dec_ref(v_e_817_);
v_tag_859_ = 1;
struct lean_results_1 _res = {v___y_846_, v_tag_859_};
return _res;
}
}
else
{
uint8_t v_tag_860_; 
lean_del_object(v___x_839_);
lean_dec_ref(v_e_x27_835_);
lean_dec_ref(v_b_819_);
lean_dec_ref(v_xs_818_);
lean_dec_ref(v_e_817_);
v_tag_860_ = 1;
struct lean_results_1 _res = {v___y_844_, v_tag_860_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_b_819_);
lean_dec_ref(v_xs_818_);
lean_dec_ref(v_e_817_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_830_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_830_);
lean_dec_ref(v___x_830_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_main___boxed(lean_object* v_simpBody_862_, lean_object* v_e_863_, lean_object* v_xs_864_, lean_object* v_b_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_){
_start:
{
lean_object* v_res_876_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_main(v_simpBody_862_, v_e_863_, v_xs_864_, v_b_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v_res_876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_876_, 0, _res.v0);
}
lean_dec(v_a_874_);
lean_dec_ref(v_a_873_);
lean_dec(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v_a_870_);
lean_dec_ref(v_a_869_);
lean_dec(v_a_868_);
lean_dec_ref(v_a_867_);
lean_dec(v_a_866_);
return v_res_876_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg___lam__0(lean_object* v_k_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v_b_883_, lean_object* v_c_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
lean_object* v___x_890_; 
lean_inc(v___y_888_);
lean_inc_ref(v___y_887_);
lean_inc(v___y_886_);
lean_inc_ref(v___y_885_);
lean_inc(v___y_882_);
lean_inc_ref(v___y_881_);
lean_inc(v___y_880_);
lean_inc_ref(v___y_879_);
lean_inc(v___y_878_);
v___x_890_ = lean_apply_12(v_k_877_, v_b_883_, v_c_884_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_890_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_890_);
lean_dec_ref(v___x_890_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg___lam__0___boxed(lean_object* v_k_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v_b_897_, lean_object* v_c_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
lean_object* v_res_904_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg___lam__0(v_k_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_, v_b_897_, v_c_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
v_res_904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_904_, 0, _res.v0);
}
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec(v___y_896_);
lean_dec_ref(v___y_895_);
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec(v___y_892_);
return v_res_904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg(lean_object* v_e_905_, lean_object* v_k_906_, uint8_t v_cleanupAnnotations_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
lean_object* v___f_918_; uint8_t v___x_919_; uint8_t v___x_920_; lean_object* v___x_921_; lean_object* v___y_922_; uint8_t v___y_923_; 
lean_inc(v___y_912_);
lean_inc_ref(v___y_911_);
lean_inc(v___y_910_);
lean_inc_ref(v___y_909_);
lean_inc(v___y_908_);
v___f_918_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg___lam__0___boxed), 13, 6);
lean_closure_set(v___f_918_, 0, v_k_906_);
lean_closure_set(v___f_918_, 1, v___y_908_);
lean_closure_set(v___f_918_, 2, v___y_909_);
lean_closure_set(v___f_918_, 3, v___y_910_);
lean_closure_set(v___f_918_, 4, v___y_911_);
lean_closure_set(v___f_918_, 5, v___y_912_);
v___x_919_ = 1;
v___x_920_ = 0;
v___x_921_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_905_, v___x_919_, v___x_920_, v___x_919_, v___x_920_, v___x_921_, v___f_918_, v_cleanupAnnotations_907_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
v___y_922_ = _res.v0;
v___y_923_ = _res.v1;
}
if (v___y_923_ == 0)
{
struct lean_results_1 _res = {v___y_922_, v___y_923_};
return _res;
}
else
{
uint8_t v_tag_924_; 
v_tag_924_ = 1;
struct lean_results_1 _res = {v___y_922_, v_tag_924_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg___boxed(lean_object* v_e_925_, lean_object* v_k_926_, lean_object* v_cleanupAnnotations_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_938_; lean_object* v_res_939_; 
v_cleanupAnnotations_boxed_938_ = lean_unbox(v_cleanupAnnotations_927_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg(v_e_925_, v_k_926_, v_cleanupAnnotations_boxed_938_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0(lean_object* v_00_u03b1_940_, lean_object* v_e_941_, lean_object* v_k_942_, uint8_t v_cleanupAnnotations_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg(v_e_941_, v_k_942_, v_cleanupAnnotations_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___boxed(lean_object* v_00_u03b1_956_, lean_object* v_e_957_, lean_object* v_k_958_, lean_object* v_cleanupAnnotations_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_970_; lean_object* v_res_971_; 
v_cleanupAnnotations_boxed_970_ = lean_unbox(v_cleanupAnnotations_959_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0(v_00_u03b1_956_, v_e_957_, v_k_958_, v_cleanupAnnotations_boxed_970_, v___y_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v_res_971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_971_, 0, _res.v0);
}
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
return v_res_971_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__0(lean_object* v___y_972_, lean_object* v_transientCache_973_, lean_object* v_funext_974_, lean_object* v_a_x3f_975_){
_start:
{
lean_object* v___x_977_; lean_object* v_numSteps_978_; lean_object* v_persistentCache_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_989_; 
v___x_977_ = lean_st_ref_take(v___y_972_);
v_numSteps_978_ = lean_ctor_get(v___x_977_, 0);
v_persistentCache_979_ = lean_ctor_get(v___x_977_, 1);
v_isSharedCheck_989_ = !lean_is_exclusive(v___x_977_);
if (v_isSharedCheck_989_ == 0)
{
lean_object* v_unused_990_; lean_object* v_unused_991_; 
v_unused_990_ = lean_ctor_get(v___x_977_, 3);
lean_dec(v_unused_990_);
v_unused_991_ = lean_ctor_get(v___x_977_, 2);
lean_dec(v_unused_991_);
v___x_981_ = v___x_977_;
v_isShared_982_ = v_isSharedCheck_989_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_persistentCache_979_);
lean_inc(v_numSteps_978_);
lean_dec(v___x_977_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_989_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_983_ = lean_box(0);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 3, v_funext_974_);
lean_ctor_set(v___x_981_, 2, v_transientCache_973_);
v___x_985_ = v___x_981_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_numSteps_978_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v_persistentCache_979_);
lean_ctor_set(v_reuseFailAlloc_988_, 2, v_transientCache_973_);
lean_ctor_set(v_reuseFailAlloc_988_, 3, v_funext_974_);
v___x_985_ = v_reuseFailAlloc_988_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
lean_object* v___x_986_; uint8_t v_tag_987_; 
v___x_986_ = lean_st_ref_put(v___y_972_, v___x_985_);
v_tag_987_ = 0;
struct lean_results_1 _res = {v___x_983_, v_tag_987_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__0___boxed(lean_object* v___y_992_, lean_object* v_transientCache_993_, lean_object* v_funext_994_, lean_object* v_a_x3f_995_, lean_object* v___y_996_){
_start:
{
lean_object* v_res_997_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__0(v___y_992_, v_transientCache_993_, v_funext_994_, v_a_x3f_995_);
v_res_997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_997_, 0, _res.v0);
}
lean_dec(v_a_x3f_995_);
lean_dec(v___y_992_);
return v_res_997_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__1(lean_object* v_simpBody_998_, lean_object* v_e_999_, lean_object* v_xs_1000_, lean_object* v_b_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v___x_1012_; lean_object* v_transientCache_1013_; lean_object* v___x_1014_; lean_object* v_funext_1015_; lean_object* v_a_1017_; lean_object* v___y_1022_; uint8_t v___y_1023_; 
v___x_1012_ = lean_st_ref_get(v___y_1004_);
v_transientCache_1013_ = lean_ctor_get(v___x_1012_, 2);
lean_inc_ref(v_transientCache_1013_);
lean_dec(v___x_1012_);
v___x_1014_ = lean_st_ref_get(v___y_1004_);
v_funext_1015_ = lean_ctor_get(v___x_1014_, 3);
lean_inc_ref(v_funext_1015_);
lean_dec(v___x_1014_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_b_1001_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
v___y_1022_ = _res.v0;
v___y_1023_ = _res.v1;
}
if (v___y_1023_ == 0)
{
lean_object* v___y_1024_; uint8_t v___y_1025_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Lambda_0__Lean_Meta_Sym_Simp_simpLambda_x27_main(v_simpBody_998_, v_e_999_, v_xs_1000_, v___y_1022_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
if (v___y_1025_ == 0)
{
lean_object* v___x_1026_; lean_object* v___y_1027_; uint8_t v___y_1028_; uint8_t v_tag_1029_; 
lean_inc(v___y_1024_);
v___x_1026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1026_, 0, v___y_1024_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__0(v___y_1004_, v_transientCache_1013_, v_funext_1015_, v___x_1026_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
lean_dec_ref_known(v___x_1026_, 1);
lean_dec(v___y_1027_);
v_tag_1029_ = 0;
struct lean_results_1 _res = {v___y_1024_, v_tag_1029_};
return _res;
}
else
{
v_a_1017_ = v___y_1024_;
goto v___jp_1016_;
}
}
else
{
lean_dec_ref(v_xs_1000_);
lean_dec_ref(v_e_999_);
lean_dec_ref(v_simpBody_998_);
v_a_1017_ = v___y_1022_;
goto v___jp_1016_;
}
v___jp_1016_:
{
lean_object* v___x_1018_; lean_object* v___y_1019_; uint8_t v___y_1020_; uint8_t v_tag_1021_; 
v___x_1018_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__0(v___y_1004_, v_transientCache_1013_, v_funext_1015_, v___x_1018_);
v___y_1019_ = _res.v0;
v___y_1020_ = _res.v1;
}
lean_dec(v___y_1019_);
v_tag_1021_ = 1;
struct lean_results_1 _res = {v_a_1017_, v_tag_1021_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__1___boxed(lean_object* v_simpBody_1030_, lean_object* v_e_1031_, lean_object* v_xs_1032_, lean_object* v_b_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
lean_object* v_res_1044_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__1(v_simpBody_1030_, v_e_1031_, v_xs_1032_, v_b_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
v_res_1044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1044_, 0, _res.v0);
}
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
return v_res_1044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLambda_x27(lean_object* v_simpBody_1045_, lean_object* v_e_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_){
_start:
{
lean_object* v___f_1057_; uint8_t v___x_1058_; 
lean_inc_ref(v_e_1046_);
v___f_1057_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simpLambda_x27___lam__1___boxed), 14, 2);
lean_closure_set(v___f_1057_, 0, v_simpBody_1045_);
lean_closure_set(v___f_1057_, 1, v_e_1046_);
v___x_1058_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_Sym_Simp_simpLambda_x27_spec__0___redArg(v_e_1046_, v___f_1057_, v___x_1058_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLambda_x27___boxed(lean_object* v_simpBody_1061_, lean_object* v_e_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_){
_start:
{
lean_object* v_res_1073_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpLambda_x27(v_simpBody_1061_, v_e_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_);
v_res_1073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1073_, 0, _res.v0);
}
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
lean_dec(v_a_1069_);
lean_dec_ref(v_a_1068_);
lean_dec(v_a_1067_);
lean_dec_ref(v_a_1066_);
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
lean_dec(v_a_1063_);
return v_res_1073_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLambda(lean_object* v_e_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_){
_start:
{
lean_object* v___x_1086_; 
v___x_1086_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpLambda___closed__0));
return l_Lean_Meta_Sym_Simp_simpLambda_x27(v___x_1086_, v_e_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLambda___boxed(lean_object* v_e_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_){
_start:
{
lean_object* v_res_1100_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpLambda(v_e_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_);
v_res_1100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1100_, 0, _res.v0);
}
lean_dec(v_a_1098_);
lean_dec_ref(v_a_1097_);
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
lean_dec(v_a_1092_);
lean_dec_ref(v_a_1091_);
lean_dec(v_a_1090_);
return v_res_1100_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Lambda(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Lambda(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Lambda(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Lambda(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Lambda(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Lambda(builtin);
}
#ifdef __cplusplus
}
#endif
