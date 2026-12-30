// Lean compiler output
// Module: Lean.Compiler.LCNF.CoalesceRC
// Imports: public import Lean.Compiler.LCNF.CompilerM public import Lean.Compiler.LCNF.PassManager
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
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_CtorInfo_isScalar(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "ensureExclusive"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "usetExclusiveNoDec"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "setExclusiveNoDec"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ugetBorrowed"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "getInternalBorrowed"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "getInternal"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(91, 223, 205, 20, 178, 155, 84, 168)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "xs"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(152, 88, 60, 86, 131, 35, 117, 108)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "uset"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__5_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(94, 60, 218, 202, 150, 167, 67, 245)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__6_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "set"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__7_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(9, 27, 248, 22, 165, 105, 163, 43)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__8_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "uget"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(11, 244, 52, 162, 138, 167, 154, 217)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__10_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "idx"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 160, 71, 192, 5, 128, 186)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__3_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__4;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "getField"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__5_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__6;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ST"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prim"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Ref"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "get"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(lean_object*);
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Data.DHashMap.Internal.AssocList.Basic"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__0_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DHashMap.Internal.AssocList.get!"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__1_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "key is not present in hash table"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__2_value;
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_coalesceRC___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "coalesceRc"};
static const lean_object* l_Lean_Compiler_LCNF_coalesceRC___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_coalesceRC___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_coalesceRC___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_coalesceRC___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 114, 246, 206, 217, 190, 252, 129)}};
static const lean_object* l_Lean_Compiler_LCNF_coalesceRC___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_coalesceRC___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_coalesceRC___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_coalesceRC___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_coalesceRC___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_coalesceRC___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_coalesceRC___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_coalesceRC;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_coalesceRC___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 216, 54, 222, 197, 106, 200, 120)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "CoalesceRC"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(106, 64, 198, 19, 206, 33, 62, 79)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(107, 8, 174, 237, 20, 86, 219, 140)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(86, 31, 21, 218, 80, 138, 95, 71)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(244, 231, 9, 30, 247, 225, 35, 65)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(181, 100, 167, 44, 28, 227, 152, 210)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(92, 147, 252, 63, 173, 48, 139, 202)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(213, 48, 141, 29, 244, 35, 164, 12)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(192, 159, 167, 89, 224, 31, 118, 195)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(154, 248, 169, 172, 55, 216, 59, 199)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(123, 108, 213, 163, 132, 191, 152, 236)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(184, 118, 24, 174, 71, 162, 45, 148)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0(lean_object* v_k_1_, lean_object* v_x_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_box(0);
v___x_4_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4_, 0, v___x_3_);
lean_ctor_set(v___x_4_, 1, v_k_1_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0___boxed(lean_object* v_k_5_, lean_object* v_x_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0(v_k_5_, v_x_6_);
lean_dec(v_x_6_);
return v_res_7_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1(lean_object* v___x_13_, lean_object* v___x_14_, lean_object* v_fvarId_15_, lean_object* v___x_16_, lean_object* v_type_17_, lean_object* v_fvarId_18_, lean_object* v___x_19_, lean_object* v_read_20_, lean_object* v_fvarId_21_, lean_object* v___x_22_, lean_object* v_decl_23_, lean_object* v_k_24_, lean_object* v_fst_25_, uint8_t v_natIndex_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v___y_32_; uint8_t v___y_33_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_13_, v___y_28_);
v___y_32_ = _res.v0;
v___y_33_ = _res.v1;
}
if (v___y_33_ == 0)
{
uint8_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___y_43_; uint8_t v___y_44_; 
v___x_34_ = 1;
v___x_35_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__0));
lean_inc_ref(v___x_14_);
v___x_36_ = l_Lean_Name_mkStr2(v___x_14_, v___x_35_);
v___x_37_ = lean_box(0);
v___x_38_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_38_, 0, v_fvarId_15_);
v___x_39_ = lean_mk_empty_array_with_capacity(v___x_16_);
v___x_40_ = lean_array_push(v___x_39_, v___x_37_);
v___x_41_ = lean_array_push(v___x_40_, v___x_38_);
v___x_42_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_42_, 0, v___x_36_);
lean_ctor_set(v___x_42_, 1, v___x_41_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_34_, v___y_32_, v_type_17_, v___x_42_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_43_ = _res.v0;
v___y_44_ = _res.v1;
}
if (v___y_44_ == 0)
{
lean_object* v___y_46_; lean_object* v___y_47_; lean_object* v___y_52_; lean_object* v___y_53_; lean_object* v___y_81_; 
if (v_natIndex_26_ == 0)
{
lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_86_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__3));
lean_inc_ref(v___x_14_);
v___x_87_ = l_Lean_Name_mkStr2(v___x_14_, v___x_86_);
v___y_81_ = v___x_87_;
goto v___jp_80_;
}
else
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__4));
lean_inc_ref(v___x_14_);
v___x_89_ = l_Lean_Name_mkStr2(v___x_14_, v___x_88_);
v___y_81_ = v___x_89_;
goto v___jp_80_;
}
v___jp_45_:
{
lean_object* v___x_48_; lean_object* v___x_49_; uint8_t v_tag_50_; 
v___x_48_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_48_, 0, v___y_46_);
lean_ctor_set(v___x_48_, 1, v___y_47_);
v___x_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_49_, 0, v___y_43_);
lean_ctor_set(v___x_49_, 1, v___x_48_);
v_tag_50_ = 0;
struct lean_results_1 _res = {v___x_49_, v_tag_50_};
return _res;
}
v___jp_51_:
{
lean_object* v_fvarId_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___y_63_; uint8_t v___y_64_; 
v_fvarId_54_ = lean_ctor_get(v___y_43_, 0);
lean_inc(v_fvarId_54_);
v___x_55_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_55_, 0, v_fvarId_54_);
v___x_56_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_56_, 0, v_fvarId_18_);
v___x_57_ = lean_mk_empty_array_with_capacity(v___x_19_);
v___x_58_ = lean_array_push(v___x_57_, v___x_37_);
lean_inc_ref(v___x_55_);
v___x_59_ = lean_array_push(v___x_58_, v___x_55_);
lean_inc_ref(v___x_56_);
v___x_60_ = lean_array_push(v___x_59_, v___x_56_);
v___x_61_ = lean_array_push(v___x_60_, v___x_37_);
v___x_62_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_62_, 0, v___y_52_);
lean_ctor_set(v___x_62_, 1, v___x_61_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_34_, v_read_20_, v___x_62_, v___y_28_);
v___y_63_ = _res.v0;
v___y_64_ = _res.v1;
}
if (v___y_64_ == 0)
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___y_73_; uint8_t v___y_74_; 
v___x_65_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_65_, 0, v_fvarId_21_);
v___x_66_ = lean_mk_empty_array_with_capacity(v___x_22_);
v___x_67_ = lean_array_push(v___x_66_, v___x_37_);
v___x_68_ = lean_array_push(v___x_67_, v___x_55_);
v___x_69_ = lean_array_push(v___x_68_, v___x_56_);
v___x_70_ = lean_array_push(v___x_69_, v___x_65_);
v___x_71_ = lean_array_push(v___x_70_, v___x_37_);
v___x_72_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_72_, 0, v___y_53_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_34_, v_decl_23_, v___x_72_, v___y_28_);
v___y_73_ = _res.v0;
v___y_74_ = _res.v1;
}
if (v___y_74_ == 0)
{
lean_object* v___x_75_; 
v___x_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_75_, 0, v___y_73_);
lean_ctor_set(v___x_75_, 1, v_k_24_);
if (lean_obj_tag(v_fst_25_) == 1)
{
lean_object* v_val_76_; lean_object* v___x_77_; 
v_val_76_ = lean_ctor_get(v_fst_25_, 0);
lean_inc(v_val_76_);
v___x_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_77_, 0, v_val_76_);
lean_ctor_set(v___x_77_, 1, v___x_75_);
v___y_46_ = v___y_63_;
v___y_47_ = v___x_77_;
goto v___jp_45_;
}
else
{
v___y_46_ = v___y_63_;
v___y_47_ = v___x_75_;
goto v___jp_45_;
}
}
else
{
uint8_t v_tag_78_; 
lean_dec(v___y_63_);
lean_dec(v___y_43_);
lean_dec_ref(v_k_24_);
v_tag_78_ = 1;
struct lean_results_1 _res = {v___y_73_, v_tag_78_};
return _res;
}
}
else
{
uint8_t v_tag_79_; 
lean_dec_ref_known(v___x_56_, 1);
lean_dec_ref_known(v___x_55_, 1);
lean_dec(v___y_53_);
lean_dec(v___y_43_);
lean_dec_ref(v_k_24_);
lean_dec_ref(v_decl_23_);
lean_dec(v_fvarId_21_);
v_tag_79_ = 1;
struct lean_results_1 _res = {v___y_63_, v_tag_79_};
return _res;
}
}
v___jp_80_:
{
if (v_natIndex_26_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_82_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__1));
v___x_83_ = l_Lean_Name_mkStr2(v___x_14_, v___x_82_);
v___y_52_ = v___y_81_;
v___y_53_ = v___x_83_;
goto v___jp_51_;
}
else
{
lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_84_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__2));
v___x_85_ = l_Lean_Name_mkStr2(v___x_14_, v___x_84_);
v___y_52_ = v___y_81_;
v___y_53_ = v___x_85_;
goto v___jp_51_;
}
}
}
else
{
uint8_t v_tag_90_; 
lean_dec_ref(v_k_24_);
lean_dec_ref(v_decl_23_);
lean_dec(v_fvarId_21_);
lean_dec_ref(v_read_20_);
lean_dec(v_fvarId_18_);
lean_dec_ref(v___x_14_);
v_tag_90_ = 1;
struct lean_results_1 _res = {v___y_43_, v_tag_90_};
return _res;
}
}
else
{
uint8_t v_tag_91_; 
lean_dec_ref(v_k_24_);
lean_dec_ref(v_decl_23_);
lean_dec(v_fvarId_21_);
lean_dec_ref(v_read_20_);
lean_dec(v_fvarId_18_);
lean_dec_ref(v_type_17_);
lean_dec(v_fvarId_15_);
lean_dec_ref(v___x_14_);
v_tag_91_ = 1;
struct lean_results_1 _res = {v___y_32_, v_tag_91_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___boxed(lean_object** _args){
lean_object* v___x_92_ = _args[0];
lean_object* v___x_93_ = _args[1];
lean_object* v_fvarId_94_ = _args[2];
lean_object* v___x_95_ = _args[3];
lean_object* v_type_96_ = _args[4];
lean_object* v_fvarId_97_ = _args[5];
lean_object* v___x_98_ = _args[6];
lean_object* v_read_99_ = _args[7];
lean_object* v_fvarId_100_ = _args[8];
lean_object* v___x_101_ = _args[9];
lean_object* v_decl_102_ = _args[10];
lean_object* v_k_103_ = _args[11];
lean_object* v_fst_104_ = _args[12];
lean_object* v_natIndex_105_ = _args[13];
lean_object* v___y_106_ = _args[14];
lean_object* v___y_107_ = _args[15];
lean_object* v___y_108_ = _args[16];
lean_object* v___y_109_ = _args[17];
lean_object* v___y_110_ = _args[18];
_start:
{
uint8_t v_natIndex_boxed_111_; lean_object* v_res_112_; 
v_natIndex_boxed_111_ = lean_unbox(v_natIndex_105_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1(v___x_92_, v___x_93_, v_fvarId_94_, v___x_95_, v_type_96_, v_fvarId_97_, v___x_98_, v_read_99_, v_fvarId_100_, v___x_101_, v_decl_102_, v_k_103_, v_fst_104_, v_natIndex_boxed_111_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v_fst_104_);
lean_dec(v___x_101_);
lean_dec(v___x_98_);
lean_dec(v___x_95_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f(lean_object* v_read_133_, lean_object* v_k_134_){
_start:
{
lean_object* v_value_135_; 
v_value_135_ = lean_ctor_get(v_read_133_, 3);
if (lean_obj_tag(v_value_135_) == 9)
{
lean_object* v_fvarId_136_; lean_object* v_fn_137_; lean_object* v_args_138_; lean_object* v___x_139_; lean_object* v___x_140_; uint8_t v___x_141_; 
v_fvarId_136_ = lean_ctor_get(v_read_133_, 0);
v_fn_137_ = lean_ctor_get(v_value_135_, 0);
v_args_138_ = lean_ctor_get(v_value_135_, 1);
v___x_139_ = lean_array_get_size(v_args_138_);
v___x_140_ = lean_unsigned_to_nat(4u);
v___x_141_ = lean_nat_dec_eq(v___x_139_, v___x_140_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; 
lean_dec_ref(v_k_134_);
lean_dec_ref(v_read_133_);
v___x_142_ = lean_box(0);
return v___x_142_;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = lean_array_fget_borrowed(v_args_138_, v___x_143_);
if (lean_obj_tag(v___x_144_) == 0)
{
lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_145_ = lean_unsigned_to_nat(1u);
v___x_146_ = lean_array_fget(v_args_138_, v___x_145_);
if (lean_obj_tag(v___x_146_) == 1)
{
lean_object* v_fvarId_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_248_; 
v_fvarId_147_ = lean_ctor_get(v___x_146_, 0);
v_isSharedCheck_248_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_248_ == 0)
{
v___x_149_ = v___x_146_;
v_isShared_150_ = v_isSharedCheck_248_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_fvarId_147_);
lean_dec(v___x_146_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_248_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_unsigned_to_nat(2u);
v___x_152_ = lean_array_fget(v_args_138_, v___x_151_);
if (lean_obj_tag(v___x_152_) == 1)
{
lean_object* v_fvarId_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_246_; 
v_fvarId_153_ = lean_ctor_get(v___x_152_, 0);
v_isSharedCheck_246_ = !lean_is_exclusive(v___x_152_);
if (v_isSharedCheck_246_ == 0)
{
v___x_155_ = v___x_152_;
v_isShared_156_ = v_isSharedCheck_246_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_fvarId_153_);
lean_dec(v___x_152_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_246_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = lean_unsigned_to_nat(3u);
v___x_158_ = lean_array_fget_borrowed(v_args_138_, v___x_157_);
if (lean_obj_tag(v___x_158_) == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v_natIndex_161_; lean_object* v___y_163_; lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_166_; lean_object* v___y_167_; lean_object* v___y_168_; lean_object* v___y_169_; lean_object* v___y_170_; lean_object* v_fst_180_; lean_object* v_snd_181_; lean_object* v___y_216_; 
v___x_159_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0));
v___x_160_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__2));
v_natIndex_161_ = lean_name_eq(v_fn_137_, v___x_160_);
if (v_natIndex_161_ == 0)
{
lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_242_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__10));
v___x_243_ = lean_name_eq(v_fn_137_, v___x_242_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; 
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_del_object(v___x_149_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_k_134_);
lean_dec_ref(v_read_133_);
v___x_244_ = lean_box(0);
return v___x_244_;
}
else
{
goto v___jp_219_;
}
}
else
{
goto v___jp_219_;
}
v___jp_162_:
{
uint8_t v___x_171_; 
v___x_171_ = lean_name_eq(v___y_169_, v___y_170_);
lean_dec(v___y_169_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; 
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec(v___y_165_);
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_172_ = lean_box(0);
return v___x_172_;
}
else
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___f_175_; lean_object* v___x_177_; 
v___x_173_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__4));
v___x_174_ = lean_box(v_natIndex_161_);
v___f_175_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___boxed), 19, 14);
lean_closure_set(v___f_175_, 0, v___x_173_);
lean_closure_set(v___f_175_, 1, v___x_159_);
lean_closure_set(v___f_175_, 2, v_fvarId_147_);
lean_closure_set(v___f_175_, 3, v___x_151_);
lean_closure_set(v___f_175_, 4, v___y_166_);
lean_closure_set(v___f_175_, 5, v_fvarId_153_);
lean_closure_set(v___f_175_, 6, v___x_140_);
lean_closure_set(v___f_175_, 7, v_read_133_);
lean_closure_set(v___f_175_, 8, v___y_168_);
lean_closure_set(v___f_175_, 9, v___y_164_);
lean_closure_set(v___f_175_, 10, v___y_163_);
lean_closure_set(v___f_175_, 11, v___y_167_);
lean_closure_set(v___f_175_, 12, v___y_165_);
lean_closure_set(v___f_175_, 13, v___x_174_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 0, v___f_175_);
v___x_177_ = v___x_155_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v___f_175_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
v___jp_179_:
{
if (lean_ptr_tag(v_snd_181_) == 0)
{
lean_object* v_decl_182_; lean_object* v_value_183_; 
v_decl_182_ = lean_ctor_get(v_snd_181_, 0);
lean_inc_ref(v_decl_182_);
v_value_183_ = lean_ctor_get(v_decl_182_, 3);
if (lean_obj_tag(v_value_183_) == 9)
{
lean_object* v_k_184_; lean_object* v_type_185_; lean_object* v_fn_186_; lean_object* v_args_187_; lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v___x_190_; 
v_k_184_ = lean_ctor_get(v_snd_181_, 1);
lean_inc_ref(v_k_184_);
lean_dec_ref_known(v_snd_181_, 2);
v_type_185_ = lean_ctor_get(v_decl_182_, 2);
lean_inc_ref(v_type_185_);
v_fn_186_ = lean_ctor_get(v_value_183_, 0);
lean_inc(v_fn_186_);
v_args_187_ = lean_ctor_get(v_value_183_, 1);
v___x_188_ = lean_array_get_size(v_args_187_);
v___x_189_ = lean_unsigned_to_nat(5u);
v___x_190_ = lean_nat_dec_eq(v___x_188_, v___x_189_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; 
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_191_ = lean_box(0);
return v___x_191_;
}
else
{
lean_object* v___x_192_; 
v___x_192_ = lean_array_fget_borrowed(v_args_187_, v___x_143_);
if (lean_obj_tag(v___x_192_) == 0)
{
lean_object* v___x_193_; 
v___x_193_ = lean_array_fget_borrowed(v_args_187_, v___x_145_);
if (lean_obj_tag(v___x_193_) == 1)
{
lean_object* v_fvarId_194_; lean_object* v___x_195_; 
v_fvarId_194_ = lean_ctor_get(v___x_193_, 0);
v___x_195_ = lean_array_fget_borrowed(v_args_187_, v___x_151_);
if (lean_obj_tag(v___x_195_) == 1)
{
lean_object* v_fvarId_196_; lean_object* v___x_197_; 
v_fvarId_196_ = lean_ctor_get(v___x_195_, 0);
v___x_197_ = lean_array_fget_borrowed(v_args_187_, v___x_157_);
if (lean_obj_tag(v___x_197_) == 1)
{
lean_object* v_fvarId_198_; lean_object* v___x_199_; 
v_fvarId_198_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_fvarId_198_);
v___x_199_ = lean_array_fget_borrowed(v_args_187_, v___x_140_);
if (lean_obj_tag(v___x_199_) == 0)
{
uint8_t v___x_200_; 
v___x_200_ = l_Lean_instBEqFVarId_beq(v_fvarId_147_, v_fvarId_194_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; 
lean_dec(v_fvarId_198_);
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_201_ = lean_box(0);
return v___x_201_;
}
else
{
uint8_t v___x_202_; 
v___x_202_ = l_Lean_instBEqFVarId_beq(v_fvarId_153_, v_fvarId_196_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; 
lean_dec(v_fvarId_198_);
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_203_ = lean_box(0);
return v___x_203_;
}
else
{
uint8_t v___x_204_; 
v___x_204_ = l_Lean_instBEqFVarId_beq(v_fvarId_198_, v_fvarId_136_);
if (v___x_204_ == 0)
{
if (v_natIndex_161_ == 0)
{
lean_object* v___x_205_; 
v___x_205_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__6));
v___y_163_ = v_decl_182_;
v___y_164_ = v___x_189_;
v___y_165_ = v_fst_180_;
v___y_166_ = v_type_185_;
v___y_167_ = v_k_184_;
v___y_168_ = v_fvarId_198_;
v___y_169_ = v_fn_186_;
v___y_170_ = v___x_205_;
goto v___jp_162_;
}
else
{
lean_object* v___x_206_; 
v___x_206_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__8));
v___y_163_ = v_decl_182_;
v___y_164_ = v___x_189_;
v___y_165_ = v_fst_180_;
v___y_166_ = v_type_185_;
v___y_167_ = v_k_184_;
v___y_168_ = v_fvarId_198_;
v___y_169_ = v_fn_186_;
v___y_170_ = v___x_206_;
goto v___jp_162_;
}
}
else
{
lean_object* v___x_207_; 
lean_dec(v_fvarId_198_);
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_207_ = lean_box(0);
return v___x_207_;
}
}
}
}
else
{
lean_object* v___x_208_; 
lean_dec(v_fvarId_198_);
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_208_ = lean_box(0);
return v___x_208_;
}
}
else
{
lean_object* v___x_209_; 
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_209_ = lean_box(0);
return v___x_209_;
}
}
else
{
lean_object* v___x_210_; 
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_210_ = lean_box(0);
return v___x_210_;
}
}
else
{
lean_object* v___x_211_; 
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_211_ = lean_box(0);
return v___x_211_;
}
}
else
{
lean_object* v___x_212_; 
lean_dec(v_fn_186_);
lean_dec_ref(v_type_185_);
lean_dec_ref(v_k_184_);
lean_dec_ref(v_decl_182_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_212_ = lean_box(0);
return v___x_212_;
}
}
}
else
{
lean_object* v___x_213_; 
lean_dec_ref(v_decl_182_);
lean_dec_ref_known(v_snd_181_, 2);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_213_ = lean_box(0);
return v___x_213_;
}
}
else
{
lean_object* v___x_214_; 
lean_dec_ref(v_snd_181_);
lean_dec(v_fst_180_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_214_ = lean_box(0);
return v___x_214_;
}
}
v___jp_215_:
{
lean_object* v_fst_217_; lean_object* v_snd_218_; 
v_fst_217_ = lean_ctor_get(v___y_216_, 0);
lean_inc(v_fst_217_);
v_snd_218_ = lean_ctor_get(v___y_216_, 1);
lean_inc(v_snd_218_);
lean_dec_ref(v___y_216_);
v_fst_180_ = v_fst_217_;
v_snd_181_ = v_snd_218_;
goto v___jp_179_;
}
v___jp_219_:
{
if (lean_ptr_tag(v_k_134_) == 0)
{
lean_object* v_decl_220_; lean_object* v_value_221_; 
v_decl_220_ = lean_ctor_get(v_k_134_, 0);
v_value_221_ = lean_ctor_get(v_decl_220_, 3);
lean_inc(v_value_221_);
if (lean_obj_tag(v_value_221_) == 5)
{
lean_object* v_k_222_; lean_object* v_i_223_; lean_object* v_args_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_239_; 
v_k_222_ = lean_ctor_get(v_k_134_, 1);
v_i_223_ = lean_ctor_get(v_value_221_, 0);
v_args_224_ = lean_ctor_get(v_value_221_, 1);
v_isSharedCheck_239_ = !lean_is_exclusive(v_value_221_);
if (v_isSharedCheck_239_ == 0)
{
v___x_226_ = v_value_221_;
v_isShared_227_ = v_isSharedCheck_239_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_args_224_);
lean_inc(v_i_223_);
lean_dec(v_value_221_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_239_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___x_228_; uint8_t v___x_229_; 
v___x_228_ = lean_array_get_size(v_args_224_);
v___x_229_ = lean_nat_dec_eq(v___x_228_, v___x_143_);
if (v___x_229_ == 0)
{
lean_object* v___x_231_; 
lean_del_object(v___x_149_);
if (v_isShared_227_ == 0)
{
v___x_231_ = v___x_226_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_i_223_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v_args_224_);
v___x_231_ = v_reuseFailAlloc_233_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
lean_object* v___x_232_; 
v___x_232_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0(v_k_134_, v___x_231_);
lean_dec_ref(v___x_231_);
v___y_216_ = v___x_232_;
goto v___jp_215_;
}
}
else
{
uint8_t v___x_234_; 
lean_inc_ref(v_k_222_);
lean_inc_ref(v_decl_220_);
lean_del_object(v___x_226_);
lean_dec_ref(v_args_224_);
lean_dec_ref_known(v_k_134_, 2);
v___x_234_ = l_Lean_Compiler_LCNF_CtorInfo_isScalar(v_i_223_);
lean_dec_ref(v_i_223_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; 
lean_dec_ref(v_k_222_);
lean_dec_ref(v_decl_220_);
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_del_object(v___x_149_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_read_133_);
v___x_235_ = lean_box(0);
return v___x_235_;
}
else
{
lean_object* v___x_237_; 
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 0, v_decl_220_);
v___x_237_ = v___x_149_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_decl_220_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
v_fst_180_ = v___x_237_;
v_snd_181_ = v_k_222_;
goto v___jp_179_;
}
}
}
}
}
else
{
lean_object* v___x_240_; 
lean_del_object(v___x_149_);
v___x_240_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0(v_k_134_, v_value_221_);
lean_dec(v_value_221_);
v___y_216_ = v___x_240_;
goto v___jp_215_;
}
}
else
{
lean_object* v___x_241_; 
lean_del_object(v___x_149_);
v___x_241_ = lean_box(0);
v_fst_180_ = v___x_241_;
v_snd_181_ = v_k_134_;
goto v___jp_179_;
}
}
}
else
{
lean_object* v___x_245_; 
lean_del_object(v___x_155_);
lean_dec(v_fvarId_153_);
lean_del_object(v___x_149_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_k_134_);
lean_dec_ref(v_read_133_);
v___x_245_ = lean_box(0);
return v___x_245_;
}
}
}
else
{
lean_object* v___x_247_; 
lean_dec(v___x_152_);
lean_del_object(v___x_149_);
lean_dec(v_fvarId_147_);
lean_dec_ref(v_k_134_);
lean_dec_ref(v_read_133_);
v___x_247_ = lean_box(0);
return v___x_247_;
}
}
}
else
{
lean_object* v___x_249_; 
lean_dec(v___x_146_);
lean_dec_ref(v_k_134_);
lean_dec_ref(v_read_133_);
v___x_249_ = lean_box(0);
return v___x_249_;
}
}
else
{
lean_object* v___x_250_; 
lean_dec_ref(v_k_134_);
lean_dec_ref(v_read_133_);
v___x_250_ = lean_box(0);
return v___x_250_;
}
}
}
else
{
lean_object* v___x_251_; 
lean_dec_ref(v_k_134_);
lean_dec_ref(v_read_133_);
v___x_251_ = lean_box(0);
return v___x_251_;
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__4(void){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_258_ = lean_box(0);
v___x_259_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__3));
v___x_260_ = l_Lean_Expr_const___override(v___x_259_, v___x_258_);
return v___x_260_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__6(void){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_262_ = lean_box(0);
v___x_263_ = lean_unsigned_to_nat(5u);
v___x_264_ = lean_mk_empty_array_with_capacity(v___x_263_);
v___x_265_ = lean_array_push(v___x_264_, v___x_262_);
return v___x_265_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__7(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_266_ = lean_box(0);
v___x_267_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__6, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__6_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__6);
v___x_268_ = lean_array_push(v___x_267_, v___x_266_);
return v___x_268_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0(uint8_t v___x_269_, lean_object* v_read_270_, lean_object* v_i_271_, lean_object* v___x_272_, lean_object* v___x_273_, lean_object* v___x_274_, lean_object* v_fvarId_275_, lean_object* v_decl_276_, lean_object* v_k_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
lean_object* v___y_283_; uint8_t v___y_284_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_269_, v_read_270_, v___y_279_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
if (v___y_284_ == 0)
{
lean_object* v___x_285_; lean_object* v___y_286_; uint8_t v___y_287_; 
lean_dec(v___y_283_);
v___x_285_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_285_, v___y_279_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
if (v___y_287_ == 0)
{
lean_object* v___x_288_; uint32_t v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___y_292_; uint8_t v___y_293_; 
v___x_288_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__4, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__4_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__4);
v___x_289_ = lean_uint32_of_nat(v_i_271_);
v___x_290_ = lean_alloc_ctor(4, 0, 4);
lean_ctor_set_uint32(v___x_290_, 0, v___x_289_);
v___x_291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_269_, v___y_286_, v___x_288_, v___x_291_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
if (v___y_293_ == 0)
{
lean_object* v_fvarId_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___y_305_; uint8_t v___y_306_; 
v_fvarId_294_ = lean_ctor_get(v___y_292_, 0);
v___x_295_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__5));
v___x_296_ = l_Lean_Name_mkStr4(v___x_272_, v___x_273_, v___x_274_, v___x_295_);
v___x_297_ = lean_box(0);
v___x_298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_298_, 0, v_fvarId_275_);
lean_inc(v_fvarId_294_);
v___x_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_299_, 0, v_fvarId_294_);
v___x_300_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__7, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__7_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___closed__7);
v___x_301_ = lean_array_push(v___x_300_, v___x_298_);
v___x_302_ = lean_array_push(v___x_301_, v___x_299_);
v___x_303_ = lean_array_push(v___x_302_, v___x_297_);
v___x_304_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_296_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_269_, v_decl_276_, v___x_304_, v___y_279_);
v___y_305_ = _res.v0;
v___y_306_ = _res.v1;
}
if (v___y_306_ == 0)
{
lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v_tag_309_; 
v___x_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_307_, 0, v___y_305_);
lean_ctor_set(v___x_307_, 1, v_k_277_);
v___x_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_308_, 0, v___y_292_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
v_tag_309_ = 0;
struct lean_results_1 _res = {v___x_308_, v_tag_309_};
return _res;
}
else
{
uint8_t v_tag_310_; 
lean_dec(v___y_292_);
lean_dec_ref(v_k_277_);
v_tag_310_ = 1;
struct lean_results_1 _res = {v___y_305_, v_tag_310_};
return _res;
}
}
else
{
uint8_t v_tag_311_; 
lean_dec_ref(v_k_277_);
lean_dec_ref(v_decl_276_);
lean_dec(v_fvarId_275_);
lean_dec_ref(v___x_274_);
lean_dec_ref(v___x_273_);
lean_dec_ref(v___x_272_);
v_tag_311_ = 1;
struct lean_results_1 _res = {v___y_292_, v_tag_311_};
return _res;
}
}
else
{
uint8_t v_tag_312_; 
lean_dec_ref(v_k_277_);
lean_dec_ref(v_decl_276_);
lean_dec(v_fvarId_275_);
lean_dec_ref(v___x_274_);
lean_dec_ref(v___x_273_);
lean_dec_ref(v___x_272_);
v_tag_312_ = 1;
struct lean_results_1 _res = {v___y_286_, v_tag_312_};
return _res;
}
}
else
{
uint8_t v_tag_313_; 
lean_dec_ref(v_k_277_);
lean_dec_ref(v_decl_276_);
lean_dec(v_fvarId_275_);
lean_dec_ref(v___x_274_);
lean_dec_ref(v___x_273_);
lean_dec_ref(v___x_272_);
v_tag_313_ = 1;
struct lean_results_1 _res = {v___y_283_, v_tag_313_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___boxed(lean_object* v___x_314_, lean_object* v_read_315_, lean_object* v_i_316_, lean_object* v___x_317_, lean_object* v___x_318_, lean_object* v___x_319_, lean_object* v_fvarId_320_, lean_object* v_decl_321_, lean_object* v_k_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
uint8_t v___x_1824__boxed_328_; lean_object* v_res_329_; 
v___x_1824__boxed_328_ = lean_unbox(v___x_314_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0(v___x_1824__boxed_328_, v_read_315_, v_i_316_, v___x_317_, v___x_318_, v___x_319_, v_fvarId_320_, v_decl_321_, v_k_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v_res_329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_329_, 0, _res.v0);
}
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec(v_i_316_);
lean_dec_ref(v_read_315_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f(lean_object* v_read_334_, lean_object* v_k_335_){
_start:
{
lean_object* v_value_336_; 
v_value_336_ = lean_ctor_get(v_read_334_, 3);
if (lean_obj_tag(v_value_336_) == 9)
{
lean_object* v_fn_337_; 
v_fn_337_ = lean_ctor_get(v_value_336_, 0);
if (lean_obj_tag(v_fn_337_) == 1)
{
lean_object* v_pre_338_; 
v_pre_338_ = lean_ctor_get(v_fn_337_, 0);
if (lean_obj_tag(v_pre_338_) == 1)
{
lean_object* v_pre_339_; 
v_pre_339_ = lean_ctor_get(v_pre_338_, 0);
if (lean_obj_tag(v_pre_339_) == 1)
{
lean_object* v_pre_340_; 
v_pre_340_ = lean_ctor_get(v_pre_339_, 0);
if (lean_obj_tag(v_pre_340_) == 1)
{
lean_object* v_pre_341_; 
v_pre_341_ = lean_ctor_get(v_pre_340_, 0);
if (lean_obj_tag(v_pre_341_) == 0)
{
lean_object* v_fvarId_342_; lean_object* v_args_343_; lean_object* v_str_344_; lean_object* v_str_345_; lean_object* v_str_346_; lean_object* v_str_347_; lean_object* v___x_348_; uint8_t v___x_349_; 
v_fvarId_342_ = lean_ctor_get(v_read_334_, 0);
v_args_343_ = lean_ctor_get(v_value_336_, 1);
v_str_344_ = lean_ctor_get(v_fn_337_, 1);
v_str_345_ = lean_ctor_get(v_pre_338_, 1);
v_str_346_ = lean_ctor_get(v_pre_339_, 1);
v_str_347_ = lean_ctor_get(v_pre_340_, 1);
v___x_348_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__0));
v___x_349_ = lean_string_dec_eq(v_str_347_, v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_350_ = lean_box(0);
return v___x_350_;
}
else
{
lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_351_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__1));
v___x_352_ = lean_string_dec_eq(v_str_346_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_353_ = lean_box(0);
return v___x_353_;
}
else
{
lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_354_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__2));
v___x_355_ = lean_string_dec_eq(v_str_345_, v___x_354_);
if (v___x_355_ == 0)
{
lean_object* v___x_356_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_356_ = lean_box(0);
return v___x_356_;
}
else
{
lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_357_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___closed__3));
v___x_358_ = lean_string_dec_eq(v_str_344_, v___x_357_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_359_ = lean_box(0);
return v___x_359_;
}
else
{
lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_360_ = lean_array_get_size(v_args_343_);
v___x_361_ = lean_unsigned_to_nat(4u);
v___x_362_ = lean_nat_dec_eq(v___x_360_, v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_363_ = lean_box(0);
return v___x_363_;
}
else
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = lean_unsigned_to_nat(0u);
v___x_365_ = lean_array_fget_borrowed(v_args_343_, v___x_364_);
if (lean_obj_tag(v___x_365_) == 0)
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = lean_unsigned_to_nat(1u);
v___x_367_ = lean_array_fget_borrowed(v_args_343_, v___x_366_);
if (lean_obj_tag(v___x_367_) == 0)
{
lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_368_ = lean_unsigned_to_nat(2u);
v___x_369_ = lean_array_fget(v_args_343_, v___x_368_);
if (lean_obj_tag(v___x_369_) == 1)
{
lean_object* v_fvarId_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_413_; 
v_fvarId_370_ = lean_ctor_get(v___x_369_, 0);
v_isSharedCheck_413_ = !lean_is_exclusive(v___x_369_);
if (v_isSharedCheck_413_ == 0)
{
v___x_372_ = v___x_369_;
v_isShared_373_ = v_isSharedCheck_413_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_fvarId_370_);
lean_dec(v___x_369_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_413_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_374_ = lean_unsigned_to_nat(3u);
v___x_375_ = lean_array_fget_borrowed(v_args_343_, v___x_374_);
if (lean_obj_tag(v___x_375_) == 0)
{
if (lean_ptr_tag(v_k_335_) == 0)
{
lean_object* v_k_376_; 
v_k_376_ = lean_ctor_get(v_k_335_, 1);
lean_inc_ref(v_k_376_);
if (lean_ptr_tag(v_k_376_) == 11)
{
lean_object* v_decl_377_; lean_object* v_fvarId_378_; lean_object* v_n_379_; uint8_t v_persistent_380_; lean_object* v_k_381_; uint8_t v___x_382_; 
v_decl_377_ = lean_ctor_get(v_k_335_, 0);
lean_inc_ref(v_decl_377_);
lean_dec_ref_known(v_k_335_, 2);
v_fvarId_378_ = lean_ctor_get(v_k_376_, 0);
lean_inc(v_fvarId_378_);
v_n_379_ = lean_ctor_get(v_k_376_, 1);
lean_inc(v_n_379_);
v_persistent_380_ = lean_ctor_get_uint8(v_k_376_, sizeof(void*)*3 + 1);
v_k_381_ = lean_ctor_get(v_k_376_, 2);
lean_inc_ref(v_k_381_);
lean_dec_ref_known(v_k_376_, 3);
v___x_382_ = lean_nat_dec_eq(v_n_379_, v___x_366_);
lean_dec(v_n_379_);
if (v___x_382_ == 0)
{
lean_object* v___x_383_; 
lean_dec_ref(v_k_381_);
lean_dec(v_fvarId_378_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_383_ = lean_box(0);
return v___x_383_;
}
else
{
if (v_persistent_380_ == 0)
{
if (lean_ptr_tag(v_k_381_) == 12)
{
lean_object* v_fvarId_384_; lean_object* v_n_385_; uint8_t v_persistent_386_; lean_object* v_k_387_; uint8_t v___x_388_; 
v_fvarId_384_ = lean_ctor_get(v_k_381_, 0);
lean_inc(v_fvarId_384_);
v_n_385_ = lean_ctor_get(v_k_381_, 1);
lean_inc(v_n_385_);
v_persistent_386_ = lean_ctor_get_uint8(v_k_381_, sizeof(void*)*4 + 1);
v_k_387_ = lean_ctor_get(v_k_381_, 3);
lean_inc_ref(v_k_387_);
lean_dec_ref_known(v_k_381_, 4);
v___x_388_ = lean_nat_dec_eq(v_n_385_, v___x_366_);
lean_dec(v_n_385_);
if (v___x_388_ == 0)
{
lean_object* v___x_389_; 
lean_dec_ref(v_k_387_);
lean_dec(v_fvarId_384_);
lean_dec(v_fvarId_378_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_389_ = lean_box(0);
return v___x_389_;
}
else
{
if (v_persistent_386_ == 0)
{
lean_object* v_value_390_; 
v_value_390_ = lean_ctor_get(v_decl_377_, 3);
if (lean_obj_tag(v_value_390_) == 6)
{
lean_object* v_fvarId_391_; lean_object* v_i_392_; lean_object* v_var_393_; uint8_t v___x_394_; 
v_fvarId_391_ = lean_ctor_get(v_decl_377_, 0);
v_i_392_ = lean_ctor_get(v_value_390_, 0);
lean_inc(v_i_392_);
v_var_393_ = lean_ctor_get(v_value_390_, 1);
v___x_394_ = l_Lean_instBEqFVarId_beq(v_var_393_, v_fvarId_342_);
if (v___x_394_ == 0)
{
lean_object* v___x_395_; 
lean_dec(v_i_392_);
lean_dec_ref(v_k_387_);
lean_dec(v_fvarId_384_);
lean_dec(v_fvarId_378_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_395_ = lean_box(0);
return v___x_395_;
}
else
{
uint8_t v___x_396_; 
v___x_396_ = l_Lean_instBEqFVarId_beq(v_fvarId_378_, v_fvarId_391_);
lean_dec(v_fvarId_378_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; 
lean_dec(v_i_392_);
lean_dec_ref(v_k_387_);
lean_dec(v_fvarId_384_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_397_ = lean_box(0);
return v___x_397_;
}
else
{
uint8_t v___x_398_; 
v___x_398_ = l_Lean_instBEqFVarId_beq(v_fvarId_384_, v_var_393_);
lean_dec(v_fvarId_384_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; 
lean_dec(v_i_392_);
lean_dec_ref(v_k_387_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_399_ = lean_box(0);
return v___x_399_;
}
else
{
uint8_t v___x_400_; lean_object* v___x_401_; lean_object* v___f_402_; lean_object* v___x_404_; 
v___x_400_ = 1;
v___x_401_ = lean_box(v___x_400_);
v___f_402_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f___lam__0___boxed), 14, 9);
lean_closure_set(v___f_402_, 0, v___x_401_);
lean_closure_set(v___f_402_, 1, v_read_334_);
lean_closure_set(v___f_402_, 2, v_i_392_);
lean_closure_set(v___f_402_, 3, v___x_348_);
lean_closure_set(v___f_402_, 4, v___x_351_);
lean_closure_set(v___f_402_, 5, v___x_354_);
lean_closure_set(v___f_402_, 6, v_fvarId_370_);
lean_closure_set(v___f_402_, 7, v_decl_377_);
lean_closure_set(v___f_402_, 8, v_k_387_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 0, v___f_402_);
v___x_404_ = v___x_372_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___f_402_);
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
}
else
{
lean_object* v___x_406_; 
lean_dec_ref(v_k_387_);
lean_dec(v_fvarId_384_);
lean_dec(v_fvarId_378_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_406_ = lean_box(0);
return v___x_406_;
}
}
else
{
lean_object* v___x_407_; 
lean_dec_ref(v_k_387_);
lean_dec(v_fvarId_384_);
lean_dec(v_fvarId_378_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_407_ = lean_box(0);
return v___x_407_;
}
}
}
else
{
lean_object* v___x_408_; 
lean_dec_ref(v_k_381_);
lean_dec(v_fvarId_378_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_408_ = lean_box(0);
return v___x_408_;
}
}
else
{
lean_object* v___x_409_; 
lean_dec_ref(v_k_381_);
lean_dec(v_fvarId_378_);
lean_dec_ref(v_decl_377_);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_409_ = lean_box(0);
return v___x_409_;
}
}
}
else
{
lean_object* v___x_410_; 
lean_dec_ref(v_k_376_);
lean_dec_ref_known(v_k_335_, 2);
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_read_334_);
v___x_410_ = lean_box(0);
return v___x_410_;
}
}
else
{
lean_object* v___x_411_; 
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_411_ = lean_box(0);
return v___x_411_;
}
}
else
{
lean_object* v___x_412_; 
lean_del_object(v___x_372_);
lean_dec(v_fvarId_370_);
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_412_ = lean_box(0);
return v___x_412_;
}
}
}
else
{
lean_object* v___x_414_; 
lean_dec(v___x_369_);
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_414_ = lean_box(0);
return v___x_414_;
}
}
else
{
lean_object* v___x_415_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_415_ = lean_box(0);
return v___x_415_;
}
}
else
{
lean_object* v___x_416_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_416_ = lean_box(0);
return v___x_416_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_417_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_417_ = lean_box(0);
return v___x_417_;
}
}
else
{
lean_object* v___x_418_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_418_ = lean_box(0);
return v___x_418_;
}
}
else
{
lean_object* v___x_419_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_419_ = lean_box(0);
return v___x_419_;
}
}
else
{
lean_object* v___x_420_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_420_ = lean_box(0);
return v___x_420_;
}
}
else
{
lean_object* v___x_421_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_421_ = lean_box(0);
return v___x_421_;
}
}
else
{
lean_object* v___x_422_; 
lean_dec_ref(v_k_335_);
lean_dec_ref(v_read_334_);
v___x_422_ = lean_box(0);
return v___x_422_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(lean_object* v_a_423_, lean_object* v_x_424_){
_start:
{
if (!lean_is_scalar(v_x_424_))
{
lean_object* v_key_426_; lean_object* v_tail_427_; uint8_t v___x_428_; 
v_key_426_ = lean_ctor_get(v_x_424_, 0);
v_tail_427_ = lean_ctor_get(v_x_424_, 2);
v___x_428_ = l_Lean_instBEqFVarId_beq(v_key_426_, v_a_423_);
if (v___x_428_ == 0)
{
v_x_424_ = v_tail_427_;
goto _start;
}
else
{
return v___x_428_;
}
}
else
{
uint8_t v___x_425_; 
v___x_425_ = 0;
return v___x_425_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg___boxed(lean_object* v_a_430_, lean_object* v_x_431_){
_start:
{
uint8_t v_res_432_; lean_object* v_r_433_; 
v_res_432_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_430_, v_x_431_);
lean_dec(v_x_431_);
lean_dec(v_a_430_);
v_r_433_ = lean_box(v_res_432_);
return v_r_433_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(lean_object* v_m_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_buckets_436_; lean_object* v___x_437_; uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; uint64_t v_fold_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; size_t v___x_445_; size_t v___x_446_; size_t v___x_447_; size_t v___x_448_; size_t v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v_buckets_436_ = lean_ctor_get(v_m_434_, 1);
v___x_437_ = lean_array_get_size(v_buckets_436_);
v___x_438_ = l_Lean_instHashableFVarId_hash(v_a_435_);
v___x_439_ = 32ULL;
v___x_440_ = lean_uint64_shift_right(v___x_438_, v___x_439_);
v_fold_441_ = lean_uint64_xor(v___x_438_, v___x_440_);
v___x_442_ = 16ULL;
v___x_443_ = lean_uint64_shift_right(v_fold_441_, v___x_442_);
v___x_444_ = lean_uint64_xor(v_fold_441_, v___x_443_);
v___x_445_ = lean_uint64_to_usize(v___x_444_);
v___x_446_ = lean_usize_of_nat(v___x_437_);
v___x_447_ = ((size_t)1ULL);
v___x_448_ = lean_usize_sub(v___x_446_, v___x_447_);
v___x_449_ = lean_usize_land(v___x_445_, v___x_448_);
v___x_450_ = lean_array_uget_borrowed(v_buckets_436_, v___x_449_);
v___x_451_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_435_, v___x_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg___boxed(lean_object* v_m_452_, lean_object* v_a_453_){
_start:
{
uint8_t v_res_454_; lean_object* v_r_455_; 
v_res_454_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_m_452_, v_a_453_);
lean_dec(v_a_453_);
lean_dec_ref(v_m_452_);
v_r_455_ = lean_box(v_res_454_);
return v_r_455_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(lean_object* v_n_456_, lean_object* v_v_x3f_457_){
_start:
{
lean_object* v___y_459_; 
if (!lean_is_scalar(v_v_x3f_457_))
{
lean_object* v_val_463_; 
v_val_463_ = lean_ctor_get(v_v_x3f_457_, 0);
v___y_459_ = v_val_463_;
goto v___jp_458_;
}
else
{
lean_object* v___x_462_; 
v___x_462_ = lean_unsigned_to_nat(0u);
v___y_459_ = v___x_462_;
goto v___jp_458_;
}
v___jp_458_:
{
lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_460_ = lean_nat_add(v___y_459_, v_n_456_);
v___x_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
return v___x_461_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0___boxed(lean_object* v_n_464_, lean_object* v_v_x3f_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_464_, v_v_x3f_465_);
lean_dec(v_v_x3f_465_);
lean_dec(v_n_464_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(lean_object* v_n_467_, lean_object* v_a_468_, lean_object* v_x_469_){
_start:
{
if (!lean_is_scalar(v_x_469_))
{
lean_object* v_key_474_; lean_object* v_value_475_; lean_object* v_tail_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_491_; 
v_key_474_ = lean_ctor_get(v_x_469_, 0);
v_value_475_ = lean_ctor_get(v_x_469_, 1);
v_tail_476_ = lean_ctor_get(v_x_469_, 2);
v_isSharedCheck_491_ = !lean_is_exclusive(v_x_469_);
if (v_isSharedCheck_491_ == 0)
{
v___x_478_ = v_x_469_;
v_isShared_479_ = v_isSharedCheck_491_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_tail_476_);
lean_inc(v_value_475_);
lean_inc(v_key_474_);
lean_dec(v_x_469_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_491_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
uint8_t v___x_480_; 
v___x_480_ = l_Lean_instBEqFVarId_beq(v_key_474_, v_a_468_);
if (v___x_480_ == 0)
{
lean_object* v_tail_481_; lean_object* v___x_483_; 
v_tail_481_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_467_, v_a_468_, v_tail_476_);
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 2, v_tail_481_);
v___x_483_ = v___x_478_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_key_474_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v_value_475_);
lean_ctor_set(v_reuseFailAlloc_484_, 2, v_tail_481_);
v___x_483_ = v_reuseFailAlloc_484_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
return v___x_483_;
}
}
else
{
lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v_val_487_; lean_object* v___x_489_; 
lean_dec(v_key_474_);
v___x_485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_485_, 0, v_value_475_);
v___x_486_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_467_, v___x_485_);
lean_dec_ref_known(v___x_485_, 1);
v_val_487_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_val_487_);
lean_dec(v___x_486_);
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 1, v_val_487_);
lean_ctor_set(v___x_478_, 0, v_a_468_);
v___x_489_ = v___x_478_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v_a_468_);
lean_ctor_set(v_reuseFailAlloc_490_, 1, v_val_487_);
lean_ctor_set(v_reuseFailAlloc_490_, 2, v_tail_476_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
}
else
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v_val_472_; lean_object* v___x_473_; 
v___x_470_ = lean_box(0);
v___x_471_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_467_, v___x_470_);
v_val_472_ = lean_ctor_get(v___x_471_, 0);
lean_inc(v_val_472_);
lean_dec(v___x_471_);
v___x_473_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_473_, 0, v_a_468_);
lean_ctor_set(v___x_473_, 1, v_val_472_);
lean_ctor_set(v___x_473_, 2, v_x_469_);
return v___x_473_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___boxed(lean_object* v_n_492_, lean_object* v_a_493_, lean_object* v_x_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_492_, v_a_493_, v_x_494_);
lean_dec(v_n_492_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(lean_object* v_x_496_, lean_object* v_x_497_){
_start:
{
if (!lean_is_scalar(v_x_497_))
{
lean_object* v_key_498_; lean_object* v_value_499_; lean_object* v_tail_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_523_; 
v_key_498_ = lean_ctor_get(v_x_497_, 0);
v_value_499_ = lean_ctor_get(v_x_497_, 1);
v_tail_500_ = lean_ctor_get(v_x_497_, 2);
v_isSharedCheck_523_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_523_ == 0)
{
v___x_502_ = v_x_497_;
v_isShared_503_ = v_isSharedCheck_523_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_tail_500_);
lean_inc(v_value_499_);
lean_inc(v_key_498_);
lean_dec(v_x_497_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_523_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v___x_504_; uint64_t v___x_505_; uint64_t v___x_506_; uint64_t v___x_507_; uint64_t v_fold_508_; uint64_t v___x_509_; uint64_t v___x_510_; uint64_t v___x_511_; size_t v___x_512_; size_t v___x_513_; size_t v___x_514_; size_t v___x_515_; size_t v___x_516_; lean_object* v___x_517_; lean_object* v___x_519_; 
v___x_504_ = lean_array_get_size(v_x_496_);
v___x_505_ = l_Lean_instHashableFVarId_hash(v_key_498_);
v___x_506_ = 32ULL;
v___x_507_ = lean_uint64_shift_right(v___x_505_, v___x_506_);
v_fold_508_ = lean_uint64_xor(v___x_505_, v___x_507_);
v___x_509_ = 16ULL;
v___x_510_ = lean_uint64_shift_right(v_fold_508_, v___x_509_);
v___x_511_ = lean_uint64_xor(v_fold_508_, v___x_510_);
v___x_512_ = lean_uint64_to_usize(v___x_511_);
v___x_513_ = lean_usize_of_nat(v___x_504_);
v___x_514_ = ((size_t)1ULL);
v___x_515_ = lean_usize_sub(v___x_513_, v___x_514_);
v___x_516_ = lean_usize_land(v___x_512_, v___x_515_);
v___x_517_ = lean_array_uget_borrowed(v_x_496_, v___x_516_);
lean_inc(v___x_517_);
if (v_isShared_503_ == 0)
{
lean_ctor_set(v___x_502_, 2, v___x_517_);
v___x_519_ = v___x_502_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_key_498_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_value_499_);
lean_ctor_set(v_reuseFailAlloc_522_, 2, v___x_517_);
v___x_519_ = v_reuseFailAlloc_522_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_520_; 
v___x_520_ = lean_array_uset(v_x_496_, v___x_516_, v___x_519_);
v_x_496_ = v___x_520_;
v_x_497_ = v_tail_500_;
goto _start;
}
}
}
else
{
return v_x_496_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(lean_object* v_i_524_, lean_object* v_source_525_, lean_object* v_target_526_){
_start:
{
lean_object* v___x_527_; uint8_t v___x_528_; 
v___x_527_ = lean_array_get_size(v_source_525_);
v___x_528_ = lean_nat_dec_lt(v_i_524_, v___x_527_);
if (v___x_528_ == 0)
{
lean_dec_ref(v_source_525_);
lean_dec(v_i_524_);
return v_target_526_;
}
else
{
lean_object* v_xs_529_; lean_object* v_es_530_; lean_object* v___x_531_; lean_object* v_source_532_; lean_object* v_target_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v_xs_529_ = lean_ensure_exclusive_array(v_source_525_);
v_es_530_ = lean_array_fget_borrowed(v_xs_529_, v_i_524_);
v___x_531_ = lean_box(0);
v_source_532_ = lean_array_fset_exclusive_no_dec(v_xs_529_, v_i_524_, v___x_531_);
v_target_533_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(v_target_526_, v_es_530_);
v___x_534_ = lean_unsigned_to_nat(1u);
v___x_535_ = lean_nat_add(v_i_524_, v___x_534_);
lean_dec(v_i_524_);
v_i_524_ = v___x_535_;
v_source_525_ = v_source_532_;
v_target_526_ = v_target_533_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(lean_object* v_data_537_){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v_nbuckets_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_538_ = lean_array_get_size(v_data_537_);
v___x_539_ = lean_unsigned_to_nat(2u);
v_nbuckets_540_ = lean_nat_mul(v___x_538_, v___x_539_);
v___x_541_ = lean_unsigned_to_nat(0u);
v___x_542_ = lean_box(0);
v___x_543_ = lean_mk_array(v_nbuckets_540_, v___x_542_);
v___x_544_ = lean_array_propagate_mark(v_data_537_, v___x_543_);
v___x_545_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(v___x_541_, v_data_537_, v___x_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(lean_object* v_n_546_, lean_object* v_m_547_, lean_object* v_a_548_){
_start:
{
lean_object* v_size_549_; lean_object* v_buckets_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_598_; 
v_size_549_ = lean_ctor_get(v_m_547_, 0);
v_buckets_550_ = lean_ctor_get(v_m_547_, 1);
v_isSharedCheck_598_ = !lean_is_exclusive(v_m_547_);
if (v_isSharedCheck_598_ == 0)
{
v___x_552_ = v_m_547_;
v_isShared_553_ = v_isSharedCheck_598_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_buckets_550_);
lean_inc(v_size_549_);
lean_dec(v_m_547_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_598_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_554_; uint64_t v___x_555_; uint64_t v___x_556_; uint64_t v___x_557_; uint64_t v_fold_558_; uint64_t v___x_559_; uint64_t v___x_560_; uint64_t v___x_561_; size_t v___x_562_; size_t v___x_563_; size_t v___x_564_; size_t v___x_565_; size_t v___x_566_; lean_object* v_bkt_567_; uint8_t v___x_568_; 
v___x_554_ = lean_array_get_size(v_buckets_550_);
v___x_555_ = l_Lean_instHashableFVarId_hash(v_a_548_);
v___x_556_ = 32ULL;
v___x_557_ = lean_uint64_shift_right(v___x_555_, v___x_556_);
v_fold_558_ = lean_uint64_xor(v___x_555_, v___x_557_);
v___x_559_ = 16ULL;
v___x_560_ = lean_uint64_shift_right(v_fold_558_, v___x_559_);
v___x_561_ = lean_uint64_xor(v_fold_558_, v___x_560_);
v___x_562_ = lean_uint64_to_usize(v___x_561_);
v___x_563_ = lean_usize_of_nat(v___x_554_);
v___x_564_ = ((size_t)1ULL);
v___x_565_ = lean_usize_sub(v___x_563_, v___x_564_);
v___x_566_ = lean_usize_land(v___x_562_, v___x_565_);
v_bkt_567_ = lean_array_uget_borrowed(v_buckets_550_, v___x_566_);
v___x_568_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_548_, v_bkt_567_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; lean_object* v_size_x27_570_; lean_object* v___x_571_; lean_object* v_buckets_x27_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_569_ = lean_unsigned_to_nat(1u);
v_size_x27_570_ = lean_nat_add(v_size_549_, v___x_569_);
lean_dec(v_size_549_);
lean_inc(v_bkt_567_);
v___x_571_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_571_, 0, v_a_548_);
lean_ctor_set(v___x_571_, 1, v_n_546_);
lean_ctor_set(v___x_571_, 2, v_bkt_567_);
v_buckets_x27_572_ = lean_array_uset(v_buckets_550_, v___x_566_, v___x_571_);
v___x_573_ = lean_unsigned_to_nat(4u);
v___x_574_ = lean_nat_mul(v_size_x27_570_, v___x_573_);
v___x_575_ = lean_unsigned_to_nat(3u);
v___x_576_ = lean_nat_div(v___x_574_, v___x_575_);
lean_dec(v___x_574_);
v___x_577_ = lean_array_get_size(v_buckets_x27_572_);
v___x_578_ = lean_nat_dec_le(v___x_576_, v___x_577_);
lean_dec(v___x_576_);
if (v___x_578_ == 0)
{
lean_object* v_val_579_; lean_object* v___x_581_; 
v_val_579_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_buckets_x27_572_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v_val_579_);
lean_ctor_set(v___x_552_, 0, v_size_x27_570_);
v___x_581_ = v___x_552_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_size_x27_570_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_val_579_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
else
{
lean_object* v___x_584_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v_buckets_x27_572_);
lean_ctor_set(v___x_552_, 0, v_size_x27_570_);
v___x_584_ = v___x_552_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_size_x27_570_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_buckets_x27_572_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
else
{
lean_object* v___x_586_; lean_object* v_buckets_x27_587_; lean_object* v_bkt_x27_588_; lean_object* v___y_590_; uint8_t v___x_595_; 
lean_inc(v_bkt_567_);
v___x_586_ = lean_box(0);
v_buckets_x27_587_ = lean_array_uset(v_buckets_550_, v___x_566_, v___x_586_);
lean_inc(v_a_548_);
v_bkt_x27_588_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_546_, v_a_548_, v_bkt_567_);
lean_dec(v_n_546_);
v___x_595_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_548_, v_bkt_x27_588_);
lean_dec(v_a_548_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = lean_unsigned_to_nat(1u);
v___x_597_ = lean_nat_sub(v_size_549_, v___x_596_);
lean_dec(v_size_549_);
v___y_590_ = v___x_597_;
goto v___jp_589_;
}
else
{
v___y_590_ = v_size_549_;
goto v___jp_589_;
}
v___jp_589_:
{
lean_object* v___x_591_; lean_object* v___x_593_; 
v___x_591_ = lean_array_uset(v_buckets_x27_587_, v___x_566_, v_bkt_x27_588_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v___x_591_);
lean_ctor_set(v___x_552_, 0, v___y_590_);
v___x_593_ = v___x_552_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v___y_590_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v___x_591_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(lean_object* v_m_599_, lean_object* v_a_600_, lean_object* v_b_601_){
_start:
{
lean_object* v_size_602_; lean_object* v_buckets_603_; lean_object* v___x_604_; uint64_t v___x_605_; uint64_t v___x_606_; uint64_t v___x_607_; uint64_t v_fold_608_; uint64_t v___x_609_; uint64_t v___x_610_; uint64_t v___x_611_; size_t v___x_612_; size_t v___x_613_; size_t v___x_614_; size_t v___x_615_; size_t v___x_616_; lean_object* v_bkt_617_; uint8_t v___x_618_; 
v_size_602_ = lean_ctor_get(v_m_599_, 0);
v_buckets_603_ = lean_ctor_get(v_m_599_, 1);
v___x_604_ = lean_array_get_size(v_buckets_603_);
v___x_605_ = l_Lean_instHashableFVarId_hash(v_a_600_);
v___x_606_ = 32ULL;
v___x_607_ = lean_uint64_shift_right(v___x_605_, v___x_606_);
v_fold_608_ = lean_uint64_xor(v___x_605_, v___x_607_);
v___x_609_ = 16ULL;
v___x_610_ = lean_uint64_shift_right(v_fold_608_, v___x_609_);
v___x_611_ = lean_uint64_xor(v_fold_608_, v___x_610_);
v___x_612_ = lean_uint64_to_usize(v___x_611_);
v___x_613_ = lean_usize_of_nat(v___x_604_);
v___x_614_ = ((size_t)1ULL);
v___x_615_ = lean_usize_sub(v___x_613_, v___x_614_);
v___x_616_ = lean_usize_land(v___x_612_, v___x_615_);
v_bkt_617_ = lean_array_uget_borrowed(v_buckets_603_, v___x_616_);
v___x_618_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_600_, v_bkt_617_);
if (v___x_618_ == 0)
{
lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_639_; 
lean_inc_ref(v_buckets_603_);
lean_inc(v_size_602_);
v_isSharedCheck_639_ = !lean_is_exclusive(v_m_599_);
if (v_isSharedCheck_639_ == 0)
{
lean_object* v_unused_640_; lean_object* v_unused_641_; 
v_unused_640_ = lean_ctor_get(v_m_599_, 1);
lean_dec(v_unused_640_);
v_unused_641_ = lean_ctor_get(v_m_599_, 0);
lean_dec(v_unused_641_);
v___x_620_ = v_m_599_;
v_isShared_621_ = v_isSharedCheck_639_;
goto v_resetjp_619_;
}
else
{
lean_dec(v_m_599_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_639_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_622_; lean_object* v_size_x27_623_; lean_object* v___x_624_; lean_object* v_buckets_x27_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; uint8_t v___x_631_; 
v___x_622_ = lean_unsigned_to_nat(1u);
v_size_x27_623_ = lean_nat_add(v_size_602_, v___x_622_);
lean_dec(v_size_602_);
lean_inc(v_bkt_617_);
v___x_624_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_624_, 0, v_a_600_);
lean_ctor_set(v___x_624_, 1, v_b_601_);
lean_ctor_set(v___x_624_, 2, v_bkt_617_);
v_buckets_x27_625_ = lean_array_uset(v_buckets_603_, v___x_616_, v___x_624_);
v___x_626_ = lean_unsigned_to_nat(4u);
v___x_627_ = lean_nat_mul(v_size_x27_623_, v___x_626_);
v___x_628_ = lean_unsigned_to_nat(3u);
v___x_629_ = lean_nat_div(v___x_627_, v___x_628_);
lean_dec(v___x_627_);
v___x_630_ = lean_array_get_size(v_buckets_x27_625_);
v___x_631_ = lean_nat_dec_le(v___x_629_, v___x_630_);
lean_dec(v___x_629_);
if (v___x_631_ == 0)
{
lean_object* v_val_632_; lean_object* v___x_634_; 
v_val_632_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_buckets_x27_625_);
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 1, v_val_632_);
lean_ctor_set(v___x_620_, 0, v_size_x27_623_);
v___x_634_ = v___x_620_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v_size_x27_623_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_val_632_);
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
lean_object* v___x_637_; 
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 1, v_buckets_x27_625_);
lean_ctor_set(v___x_620_, 0, v_size_x27_623_);
v___x_637_ = v___x_620_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v_size_x27_623_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v_buckets_x27_625_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
else
{
lean_dec(v_b_601_);
lean_dec(v_a_600_);
return v_m_599_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(lean_object* v_msg_642_){
_start:
{
lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_643_ = lean_unsigned_to_nat(0u);
v___x_644_ = lean_panic_fn_borrowed(v___x_643_, v_msg_642_);
return v___x_644_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3(void){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_648_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__2));
v___x_649_ = lean_unsigned_to_nat(11u);
v___x_650_ = lean_unsigned_to_nat(163u);
v___x_651_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__1));
v___x_652_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__0));
v___x_653_ = l_mkPanicMessageWithDecl(v___x_652_, v___x_651_, v___x_650_, v___x_649_, v___x_648_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(lean_object* v_a_654_, lean_object* v_x_655_){
_start:
{
if (!lean_is_scalar(v_x_655_))
{
lean_object* v_key_658_; lean_object* v_value_659_; lean_object* v_tail_660_; uint8_t v___x_661_; 
v_key_658_ = lean_ctor_get(v_x_655_, 0);
v_value_659_ = lean_ctor_get(v_x_655_, 1);
v_tail_660_ = lean_ctor_get(v_x_655_, 2);
v___x_661_ = l_Lean_instBEqFVarId_beq(v_key_658_, v_a_654_);
if (v___x_661_ == 0)
{
v_x_655_ = v_tail_660_;
goto _start;
}
else
{
lean_inc(v_value_659_);
return v_value_659_;
}
}
else
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3);
v___x_657_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(v___x_656_);
return v___x_657_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___boxed(lean_object* v_a_663_, lean_object* v_x_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(v_a_663_, v_x_664_);
lean_dec(v_x_664_);
lean_dec(v_a_663_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(lean_object* v_m_666_, lean_object* v_a_667_){
_start:
{
lean_object* v_buckets_668_; lean_object* v___x_669_; uint64_t v___x_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v_fold_673_; uint64_t v___x_674_; uint64_t v___x_675_; uint64_t v___x_676_; size_t v___x_677_; size_t v___x_678_; size_t v___x_679_; size_t v___x_680_; size_t v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v_buckets_668_ = lean_ctor_get(v_m_666_, 1);
v___x_669_ = lean_array_get_size(v_buckets_668_);
v___x_670_ = l_Lean_instHashableFVarId_hash(v_a_667_);
v___x_671_ = 32ULL;
v___x_672_ = lean_uint64_shift_right(v___x_670_, v___x_671_);
v_fold_673_ = lean_uint64_xor(v___x_670_, v___x_672_);
v___x_674_ = 16ULL;
v___x_675_ = lean_uint64_shift_right(v_fold_673_, v___x_674_);
v___x_676_ = lean_uint64_xor(v_fold_673_, v___x_675_);
v___x_677_ = lean_uint64_to_usize(v___x_676_);
v___x_678_ = lean_usize_of_nat(v___x_669_);
v___x_679_ = ((size_t)1ULL);
v___x_680_ = lean_usize_sub(v___x_678_, v___x_679_);
v___x_681_ = lean_usize_land(v___x_677_, v___x_680_);
v___x_682_ = lean_array_uget_borrowed(v_buckets_668_, v___x_681_);
v___x_683_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(v_a_667_, v___x_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3___boxed(lean_object* v_m_684_, lean_object* v_a_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_m_684_, v_a_685_);
lean_dec(v_a_685_);
lean_dec_ref(v_m_684_);
return v_res_686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(lean_object* v_alt_687_, lean_object* v_f_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
lean_object* v___y_696_; 
switch(lean_ptr_tag(v_alt_687_))
{
case 0:
{
lean_object* v_code_703_; 
v_code_703_ = lean_ctor_get(v_alt_687_, 2);
lean_inc_ref(v_code_703_);
v___y_696_ = v_code_703_;
goto v___jp_695_;
}
case 1:
{
lean_object* v_code_704_; 
v_code_704_ = lean_ctor_get(v_alt_687_, 1);
lean_inc_ref(v_code_704_);
v___y_696_ = v_code_704_;
goto v___jp_695_;
}
case 2:
{
lean_object* v_code_705_; 
v_code_705_ = lean_ctor_get(v_alt_687_, 0);
lean_inc_ref(v_code_705_);
v___y_696_ = v_code_705_;
goto v___jp_695_;
}
default: LEAN_UNREACHABLE();
}
v___jp_695_:
{
lean_object* v___x_697_; 
lean_inc(v___y_693_);
lean_inc_ref(v___y_692_);
lean_inc(v___y_691_);
lean_inc_ref(v___y_690_);
lean_inc(v___y_689_);
v___x_697_ = lean_apply_7(v_f_688_, v___y_696_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, lean_box(0));
if (lean_ptr_tag(v___x_697_) == 0)
{
lean_object* v_a_698_; lean_object* v___x_699_; uint8_t v_tag_700_; 
v_a_698_ = lean_ctor_get(v___x_697_, 0);
lean_inc(v_a_698_);
lean_dec_ref_known(v___x_697_, 1);
v___x_699_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_687_, v_a_698_);
v_tag_700_ = 0;
struct lean_results_1 _res = {v___x_699_, v_tag_700_};
return _res;
}
else
{
lean_object* v_a_701_; uint8_t v_tag_702_; 
lean_dec_ref(v_alt_687_);
v_a_701_ = lean_ctor_get(v___x_697_, 0);
lean_inc(v_a_701_);
lean_dec_ref_known(v___x_697_, 1);
v_tag_702_ = 1;
struct lean_results_1 _res = {v_a_701_, v_tag_702_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg___boxed(lean_object* v_alt_706_, lean_object* v_f_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_){
_start:
{
lean_object* v_res_714_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_alt_706_, v_f_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_);
v_res_714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_714_, 0, _res.v0);
}
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
return v_res_714_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0(void){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_715_ = lean_box(0);
v___x_716_ = lean_unsigned_to_nat(16u);
v___x_717_ = lean_mk_array(v___x_716_, v___x_715_);
return v___x_717_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1(void){
_start:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_718_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0);
v___x_719_ = lean_unsigned_to_nat(0u);
v___x_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
lean_ctor_set(v___x_720_, 1, v___x_718_);
return v___x_720_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2(void){
_start:
{
lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_721_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1);
v___x_722_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
lean_ctor_set(v___x_722_, 1, v___x_721_);
lean_ctor_set(v___x_722_, 2, v___x_721_);
lean_ctor_set(v___x_722_, 3, v___x_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed(lean_object* v_x_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
lean_object* v_res_730_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(v_x_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
return v_res_730_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(lean_object* v_i_731_, lean_object* v_as_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_739_ = lean_array_get_size(v_as_732_);
v___x_740_ = lean_nat_dec_lt(v_i_731_, v___x_739_);
if (v___x_740_ == 0)
{
uint8_t v_tag_741_; 
lean_dec(v_i_731_);
v_tag_741_ = 0;
struct lean_results_1 _res = {v_as_732_, v_tag_741_};
return _res;
}
else
{
lean_object* v___f_742_; lean_object* v_a_743_; lean_object* v___y_744_; uint8_t v___y_745_; 
v___f_742_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed), 7, 0);
v_a_743_ = lean_array_fget_borrowed(v_as_732_, v_i_731_);
lean_inc(v_a_743_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_a_743_, v___f_742_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
size_t v___x_746_; size_t v___x_747_; uint8_t v___x_748_; 
v___x_746_ = lean_ptr_addr(v_a_743_);
v___x_747_ = lean_ptr_addr(v___y_744_);
v___x_748_ = lean_usize_dec_eq(v___x_746_, v___x_747_);
if (v___x_748_ == 0)
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v___x_749_ = lean_unsigned_to_nat(1u);
v___x_750_ = lean_nat_add(v_i_731_, v___x_749_);
v___x_751_ = lean_array_fset(v_as_732_, v_i_731_, v___y_744_);
lean_dec(v_i_731_);
v_i_731_ = v___x_750_;
v_as_732_ = v___x_751_;
goto _start;
}
else
{
lean_object* v___x_754_; lean_object* v___x_755_; 
lean_dec(v___y_744_);
v___x_754_ = lean_unsigned_to_nat(1u);
v___x_755_ = lean_nat_add(v_i_731_, v___x_754_);
lean_dec(v_i_731_);
v_i_731_ = v___x_755_;
goto _start;
}
}
else
{
uint8_t v_tag_758_; 
lean_dec_ref(v_as_732_);
lean_dec(v_i_731_);
v_tag_758_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_758_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(lean_object* v_code_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_){
_start:
{
switch(lean_ptr_tag(v_code_759_))
{
case 0:
{
lean_object* v_decl_766_; lean_object* v_k_767_; lean_object* v___y_768_; uint8_t v___y_769_; 
v_decl_766_ = lean_ctor_get(v_code_759_, 0);
v_k_767_ = lean_ctor_get(v_code_759_, 1);
lean_inc_ref(v_k_767_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_767_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_768_ = _res.v0;
v___y_769_ = _res.v1;
}
if (v___y_769_ == 0)
{
lean_object* v___x_770_; 
lean_inc(v___y_768_);
lean_inc_ref(v_decl_766_);
v___x_770_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f(v_decl_766_, v___y_768_);
if (lean_obj_tag(v___x_770_) == 1)
{
lean_object* v_val_771_; lean_object* v___x_772_; 
lean_dec(v___y_768_);
lean_dec_ref_known(v_code_759_, 2);
v_val_771_ = lean_ctor_get(v___x_770_, 0);
lean_inc(v_val_771_);
lean_dec_ref_known(v___x_770_, 1);
lean_inc(v_a_764_);
lean_inc_ref(v_a_763_);
lean_inc(v_a_762_);
lean_inc_ref(v_a_761_);
v___x_772_ = lean_apply_5(v_val_771_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_772_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_772_);
lean_dec_ref(v___x_772_);
return _res;
}
else
{
lean_object* v___x_773_; 
lean_dec(v___x_770_);
lean_inc(v___y_768_);
lean_inc_ref(v_decl_766_);
v___x_773_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f(v_decl_766_, v___y_768_);
if (lean_obj_tag(v___x_773_) == 1)
{
lean_object* v_val_774_; lean_object* v___x_775_; 
lean_dec(v___y_768_);
lean_dec_ref_known(v_code_759_, 2);
v_val_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_val_774_);
lean_dec_ref_known(v___x_773_, 1);
lean_inc(v_a_764_);
lean_inc_ref(v_a_763_);
lean_inc(v_a_762_);
lean_inc_ref(v_a_761_);
v___x_775_ = lean_apply_5(v_val_774_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_775_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_775_);
lean_dec_ref(v___x_775_);
return _res;
}
else
{
size_t v___x_776_; size_t v___x_777_; uint8_t v___x_778_; 
lean_dec(v___x_773_);
v___x_776_ = lean_ptr_addr(v_k_767_);
v___x_777_ = lean_ptr_addr(v___y_768_);
v___x_778_ = lean_usize_dec_eq(v___x_776_, v___x_777_);
if (v___x_778_ == 0)
{
lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_786_; 
lean_inc_ref(v_decl_766_);
v_isSharedCheck_786_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_786_ == 0)
{
lean_object* v_unused_787_; lean_object* v_unused_788_; 
v_unused_787_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_787_);
v_unused_788_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_788_);
v___x_780_ = v_code_759_;
v_isShared_781_ = v_isSharedCheck_786_;
goto v_resetjp_779_;
}
else
{
lean_dec(v_code_759_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_786_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___x_783_; 
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 1, v___y_768_);
v___x_783_ = v___x_780_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_decl_766_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v___y_768_);
v___x_783_ = v_reuseFailAlloc_785_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
uint8_t v_tag_784_; 
v_tag_784_ = 0;
struct lean_results_1 _res = {v___x_783_, v_tag_784_};
return _res;
}
}
}
else
{
uint8_t v_tag_789_; 
lean_dec(v___y_768_);
v_tag_789_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_789_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_code_759_, 2);
struct lean_results_1 _res = {v___y_768_, v___y_769_};
return _res;
}
}
case 2:
{
lean_object* v_decl_790_; lean_object* v_k_791_; lean_object* v_params_792_; lean_object* v_type_793_; lean_object* v_value_794_; uint8_t v___x_795_; lean_object* v___y_796_; uint8_t v___y_797_; 
v_decl_790_ = lean_ctor_get(v_code_759_, 0);
v_k_791_ = lean_ctor_get(v_code_759_, 1);
v_params_792_ = lean_ctor_get(v_decl_790_, 2);
v_type_793_ = lean_ctor_get(v_decl_790_, 3);
v_value_794_ = lean_ctor_get(v_decl_790_, 4);
v___x_795_ = 1;
lean_inc_ref(v_value_794_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_value_794_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_796_ = _res.v0;
v___y_797_ = _res.v1;
}
if (v___y_797_ == 0)
{
lean_object* v___y_798_; uint8_t v___y_799_; 
lean_inc_ref(v_params_792_);
lean_inc_ref(v_type_793_);
lean_inc_ref(v_decl_790_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_795_, v_decl_790_, v_type_793_, v_params_792_, v___y_796_, v_a_762_);
v___y_798_ = _res.v0;
v___y_799_ = _res.v1;
}
if (v___y_799_ == 0)
{
lean_object* v___y_800_; uint8_t v___y_801_; 
lean_inc_ref(v_k_791_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_791_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_800_ = _res.v0;
v___y_801_ = _res.v1;
}
if (v___y_801_ == 0)
{
size_t v___x_802_; size_t v___x_803_; uint8_t v___x_804_; 
v___x_802_ = lean_ptr_addr(v_k_791_);
v___x_803_ = lean_ptr_addr(v___y_800_);
v___x_804_ = lean_usize_dec_eq(v___x_802_, v___x_803_);
if (v___x_804_ == 0)
{
lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_812_; 
v_isSharedCheck_812_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_812_ == 0)
{
lean_object* v_unused_813_; lean_object* v_unused_814_; 
v_unused_813_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_813_);
v_unused_814_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_814_);
v___x_806_ = v_code_759_;
v_isShared_807_ = v_isSharedCheck_812_;
goto v_resetjp_805_;
}
else
{
lean_dec(v_code_759_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_812_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
lean_object* v___x_809_; 
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 1, v___y_800_);
lean_ctor_set(v___x_806_, 0, v___y_798_);
v___x_809_ = v___x_806_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___y_798_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v___y_800_);
v___x_809_ = v_reuseFailAlloc_811_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
uint8_t v_tag_810_; 
v_tag_810_ = 0;
struct lean_results_1 _res = {v___x_809_, v_tag_810_};
return _res;
}
}
}
else
{
size_t v___x_815_; size_t v___x_816_; uint8_t v___x_817_; 
v___x_815_ = lean_ptr_addr(v_decl_790_);
v___x_816_ = lean_ptr_addr(v___y_798_);
v___x_817_ = lean_usize_dec_eq(v___x_815_, v___x_816_);
if (v___x_817_ == 0)
{
lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_825_; 
v_isSharedCheck_825_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_825_ == 0)
{
lean_object* v_unused_826_; lean_object* v_unused_827_; 
v_unused_826_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_826_);
v_unused_827_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_827_);
v___x_819_ = v_code_759_;
v_isShared_820_ = v_isSharedCheck_825_;
goto v_resetjp_818_;
}
else
{
lean_dec(v_code_759_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_825_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_822_; 
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v___y_800_);
lean_ctor_set(v___x_819_, 0, v___y_798_);
v___x_822_ = v___x_819_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v___y_798_);
lean_ctor_set(v_reuseFailAlloc_824_, 1, v___y_800_);
v___x_822_ = v_reuseFailAlloc_824_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
uint8_t v_tag_823_; 
v_tag_823_ = 0;
struct lean_results_1 _res = {v___x_822_, v_tag_823_};
return _res;
}
}
}
else
{
uint8_t v_tag_828_; 
lean_dec(v___y_800_);
lean_dec(v___y_798_);
v_tag_828_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_828_};
return _res;
}
}
}
else
{
lean_dec(v___y_798_);
lean_dec_ref_known(v_code_759_, 2);
struct lean_results_1 _res = {v___y_800_, v___y_801_};
return _res;
}
}
else
{
uint8_t v_tag_829_; 
lean_dec_ref_known(v_code_759_, 2);
v_tag_829_ = 1;
struct lean_results_1 _res = {v___y_798_, v_tag_829_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_759_, 2);
struct lean_results_1 _res = {v___y_796_, v___y_797_};
return _res;
}
}
case 4:
{
lean_object* v_cases_830_; lean_object* v_typeName_831_; lean_object* v_resultType_832_; lean_object* v_discr_833_; lean_object* v_alts_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_858_; 
v_cases_830_ = lean_ctor_get(v_code_759_, 0);
lean_inc_ref(v_cases_830_);
v_typeName_831_ = lean_ctor_get(v_cases_830_, 0);
v_resultType_832_ = lean_ctor_get(v_cases_830_, 1);
v_discr_833_ = lean_ctor_get(v_cases_830_, 2);
v_alts_834_ = lean_ctor_get(v_cases_830_, 3);
v_isSharedCheck_858_ = !lean_is_exclusive(v_cases_830_);
if (v_isSharedCheck_858_ == 0)
{
v___x_836_ = v_cases_830_;
v_isShared_837_ = v_isSharedCheck_858_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_alts_834_);
lean_inc(v_discr_833_);
lean_inc(v_resultType_832_);
lean_inc(v_typeName_831_);
lean_dec(v_cases_830_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_858_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_838_; lean_object* v___y_839_; uint8_t v___y_840_; 
v___x_838_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_834_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(v___x_838_, v_alts_834_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
if (v___y_840_ == 0)
{
size_t v___x_841_; size_t v___x_842_; uint8_t v___x_843_; 
v___x_841_ = lean_ptr_addr(v_alts_834_);
lean_dec_ref(v_alts_834_);
v___x_842_ = lean_ptr_addr(v___y_839_);
v___x_843_ = lean_usize_dec_eq(v___x_841_, v___x_842_);
if (v___x_843_ == 0)
{
lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_854_; 
v_isSharedCheck_854_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_854_ == 0)
{
lean_object* v_unused_855_; 
v_unused_855_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_855_);
v___x_845_ = v_code_759_;
v_isShared_846_ = v_isSharedCheck_854_;
goto v_resetjp_844_;
}
else
{
lean_dec(v_code_759_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_854_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_848_; 
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 3, v___y_839_);
v___x_848_ = v___x_836_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_typeName_831_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_resultType_832_);
lean_ctor_set(v_reuseFailAlloc_853_, 2, v_discr_833_);
lean_ctor_set(v_reuseFailAlloc_853_, 3, v___y_839_);
v___x_848_ = v_reuseFailAlloc_853_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_850_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v___x_848_);
v___x_850_ = v___x_845_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_848_);
v___x_850_ = v_reuseFailAlloc_852_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
uint8_t v_tag_851_; 
v_tag_851_ = 0;
struct lean_results_1 _res = {v___x_850_, v_tag_851_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_856_; 
lean_dec(v___y_839_);
lean_del_object(v___x_836_);
lean_dec(v_discr_833_);
lean_dec_ref(v_resultType_832_);
lean_dec(v_typeName_831_);
v_tag_856_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_856_};
return _res;
}
}
else
{
uint8_t v_tag_857_; 
lean_del_object(v___x_836_);
lean_dec_ref(v_alts_834_);
lean_dec(v_discr_833_);
lean_dec_ref(v_resultType_832_);
lean_dec(v_typeName_831_);
lean_dec_ref_known(v_code_759_, 1);
v_tag_857_ = 1;
struct lean_results_1 _res = {v___y_839_, v_tag_857_};
return _res;
}
}
}
case 7:
{
lean_object* v_fvarId_859_; lean_object* v_i_860_; lean_object* v_y_861_; lean_object* v_k_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v_fvarId_859_ = lean_ctor_get(v_code_759_, 0);
v_i_860_ = lean_ctor_get(v_code_759_, 1);
v_y_861_ = lean_ctor_get(v_code_759_, 2);
v_k_862_ = lean_ctor_get(v_code_759_, 3);
lean_inc_ref(v_k_862_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_862_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
size_t v___x_865_; size_t v___x_866_; uint8_t v___x_867_; 
v___x_865_ = lean_ptr_addr(v_k_862_);
v___x_866_ = lean_ptr_addr(v___y_863_);
v___x_867_ = lean_usize_dec_eq(v___x_865_, v___x_866_);
if (v___x_867_ == 0)
{
lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_875_; 
lean_inc(v_y_861_);
lean_inc(v_i_860_);
lean_inc(v_fvarId_859_);
v_isSharedCheck_875_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_875_ == 0)
{
lean_object* v_unused_876_; lean_object* v_unused_877_; lean_object* v_unused_878_; lean_object* v_unused_879_; 
v_unused_876_ = lean_ctor_get(v_code_759_, 3);
lean_dec(v_unused_876_);
v_unused_877_ = lean_ctor_get(v_code_759_, 2);
lean_dec(v_unused_877_);
v_unused_878_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_878_);
v_unused_879_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_879_);
v___x_869_ = v_code_759_;
v_isShared_870_ = v_isSharedCheck_875_;
goto v_resetjp_868_;
}
else
{
lean_dec(v_code_759_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_875_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___x_872_; 
if (v_isShared_870_ == 0)
{
lean_ctor_set(v___x_869_, 3, v___y_863_);
v___x_872_ = v___x_869_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_fvarId_859_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_i_860_);
lean_ctor_set(v_reuseFailAlloc_874_, 2, v_y_861_);
lean_ctor_set(v_reuseFailAlloc_874_, 3, v___y_863_);
v___x_872_ = v_reuseFailAlloc_874_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
uint8_t v_tag_873_; 
v_tag_873_ = 0;
struct lean_results_1 _res = {v___x_872_, v_tag_873_};
return _res;
}
}
}
else
{
uint8_t v_tag_880_; 
lean_dec(v___y_863_);
v_tag_880_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_880_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_759_, 4);
struct lean_results_1 _res = {v___y_863_, v___y_864_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_881_; lean_object* v_i_882_; lean_object* v_y_883_; lean_object* v_k_884_; lean_object* v___y_885_; uint8_t v___y_886_; 
v_fvarId_881_ = lean_ctor_get(v_code_759_, 0);
v_i_882_ = lean_ctor_get(v_code_759_, 1);
v_y_883_ = lean_ctor_get(v_code_759_, 2);
v_k_884_ = lean_ctor_get(v_code_759_, 3);
lean_inc_ref(v_k_884_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_884_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_885_ = _res.v0;
v___y_886_ = _res.v1;
}
if (v___y_886_ == 0)
{
size_t v___x_887_; size_t v___x_888_; uint8_t v___x_889_; 
v___x_887_ = lean_ptr_addr(v_k_884_);
v___x_888_ = lean_ptr_addr(v___y_885_);
v___x_889_ = lean_usize_dec_eq(v___x_887_, v___x_888_);
if (v___x_889_ == 0)
{
lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_897_; 
lean_inc(v_y_883_);
lean_inc(v_i_882_);
lean_inc(v_fvarId_881_);
v_isSharedCheck_897_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_897_ == 0)
{
lean_object* v_unused_898_; lean_object* v_unused_899_; lean_object* v_unused_900_; lean_object* v_unused_901_; 
v_unused_898_ = lean_ctor_get(v_code_759_, 3);
lean_dec(v_unused_898_);
v_unused_899_ = lean_ctor_get(v_code_759_, 2);
lean_dec(v_unused_899_);
v_unused_900_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_900_);
v_unused_901_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_901_);
v___x_891_ = v_code_759_;
v_isShared_892_ = v_isSharedCheck_897_;
goto v_resetjp_890_;
}
else
{
lean_dec(v_code_759_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_897_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_894_; 
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 3, v___y_885_);
v___x_894_ = v___x_891_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_fvarId_881_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v_i_882_);
lean_ctor_set(v_reuseFailAlloc_896_, 2, v_y_883_);
lean_ctor_set(v_reuseFailAlloc_896_, 3, v___y_885_);
v___x_894_ = v_reuseFailAlloc_896_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
uint8_t v_tag_895_; 
v_tag_895_ = 0;
struct lean_results_1 _res = {v___x_894_, v_tag_895_};
return _res;
}
}
}
else
{
uint8_t v_tag_902_; 
lean_dec(v___y_885_);
v_tag_902_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_902_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_759_, 4);
struct lean_results_1 _res = {v___y_885_, v___y_886_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_903_; lean_object* v_i_904_; lean_object* v_offset_905_; lean_object* v_y_906_; lean_object* v_ty_907_; lean_object* v_k_908_; lean_object* v___y_909_; uint8_t v___y_910_; 
v_fvarId_903_ = lean_ctor_get(v_code_759_, 0);
v_i_904_ = lean_ctor_get(v_code_759_, 1);
v_offset_905_ = lean_ctor_get(v_code_759_, 2);
v_y_906_ = lean_ctor_get(v_code_759_, 3);
v_ty_907_ = lean_ctor_get(v_code_759_, 4);
v_k_908_ = lean_ctor_get(v_code_759_, 5);
lean_inc_ref(v_k_908_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_908_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_909_ = _res.v0;
v___y_910_ = _res.v1;
}
if (v___y_910_ == 0)
{
size_t v___x_911_; size_t v___x_912_; uint8_t v___x_913_; 
v___x_911_ = lean_ptr_addr(v_k_908_);
v___x_912_ = lean_ptr_addr(v___y_909_);
v___x_913_ = lean_usize_dec_eq(v___x_911_, v___x_912_);
if (v___x_913_ == 0)
{
lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_921_; 
lean_inc_ref(v_ty_907_);
lean_inc(v_y_906_);
lean_inc(v_offset_905_);
lean_inc(v_i_904_);
lean_inc(v_fvarId_903_);
v_isSharedCheck_921_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_921_ == 0)
{
lean_object* v_unused_922_; lean_object* v_unused_923_; lean_object* v_unused_924_; lean_object* v_unused_925_; lean_object* v_unused_926_; lean_object* v_unused_927_; 
v_unused_922_ = lean_ctor_get(v_code_759_, 5);
lean_dec(v_unused_922_);
v_unused_923_ = lean_ctor_get(v_code_759_, 4);
lean_dec(v_unused_923_);
v_unused_924_ = lean_ctor_get(v_code_759_, 3);
lean_dec(v_unused_924_);
v_unused_925_ = lean_ctor_get(v_code_759_, 2);
lean_dec(v_unused_925_);
v_unused_926_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_926_);
v_unused_927_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_927_);
v___x_915_ = v_code_759_;
v_isShared_916_ = v_isSharedCheck_921_;
goto v_resetjp_914_;
}
else
{
lean_dec(v_code_759_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_921_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_918_; 
if (v_isShared_916_ == 0)
{
lean_ctor_set(v___x_915_, 5, v___y_909_);
v___x_918_ = v___x_915_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_fvarId_903_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v_i_904_);
lean_ctor_set(v_reuseFailAlloc_920_, 2, v_offset_905_);
lean_ctor_set(v_reuseFailAlloc_920_, 3, v_y_906_);
lean_ctor_set(v_reuseFailAlloc_920_, 4, v_ty_907_);
lean_ctor_set(v_reuseFailAlloc_920_, 5, v___y_909_);
v___x_918_ = v_reuseFailAlloc_920_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
uint8_t v_tag_919_; 
v_tag_919_ = 0;
struct lean_results_1 _res = {v___x_918_, v_tag_919_};
return _res;
}
}
}
else
{
uint8_t v_tag_928_; 
lean_dec(v___y_909_);
v_tag_928_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_928_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_759_, 6);
struct lean_results_1 _res = {v___y_909_, v___y_910_};
return _res;
}
}
case 10:
{
lean_object* v_fvarId_929_; lean_object* v_cidx_930_; lean_object* v_k_931_; lean_object* v___y_932_; uint8_t v___y_933_; 
v_fvarId_929_ = lean_ctor_get(v_code_759_, 0);
v_cidx_930_ = lean_ctor_get(v_code_759_, 1);
v_k_931_ = lean_ctor_get(v_code_759_, 2);
lean_inc_ref(v_k_931_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_931_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_932_ = _res.v0;
v___y_933_ = _res.v1;
}
if (v___y_933_ == 0)
{
size_t v___x_934_; size_t v___x_935_; uint8_t v___x_936_; 
v___x_934_ = lean_ptr_addr(v_k_931_);
v___x_935_ = lean_ptr_addr(v___y_932_);
v___x_936_ = lean_usize_dec_eq(v___x_934_, v___x_935_);
if (v___x_936_ == 0)
{
lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_944_; 
lean_inc(v_cidx_930_);
lean_inc(v_fvarId_929_);
v_isSharedCheck_944_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_944_ == 0)
{
lean_object* v_unused_945_; lean_object* v_unused_946_; lean_object* v_unused_947_; 
v_unused_945_ = lean_ctor_get(v_code_759_, 2);
lean_dec(v_unused_945_);
v_unused_946_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_946_);
v_unused_947_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_947_);
v___x_938_ = v_code_759_;
v_isShared_939_ = v_isSharedCheck_944_;
goto v_resetjp_937_;
}
else
{
lean_dec(v_code_759_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_944_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v___x_941_; 
if (v_isShared_939_ == 0)
{
lean_ctor_set(v___x_938_, 2, v___y_932_);
v___x_941_ = v___x_938_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_fvarId_929_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v_cidx_930_);
lean_ctor_set(v_reuseFailAlloc_943_, 2, v___y_932_);
v___x_941_ = v_reuseFailAlloc_943_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
uint8_t v_tag_942_; 
v_tag_942_ = 0;
struct lean_results_1 _res = {v___x_941_, v_tag_942_};
return _res;
}
}
}
else
{
uint8_t v_tag_948_; 
lean_dec(v___y_932_);
v_tag_948_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_948_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_759_, 3);
struct lean_results_1 _res = {v___y_932_, v___y_933_};
return _res;
}
}
case 11:
{
lean_object* v_fvarId_949_; lean_object* v_n_950_; uint8_t v_check_951_; uint8_t v_persistent_952_; lean_object* v_k_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_998_; 
v_fvarId_949_ = lean_ctor_get(v_code_759_, 0);
v_n_950_ = lean_ctor_get(v_code_759_, 1);
v_check_951_ = lean_ctor_get_uint8(v_code_759_, sizeof(void*)*3);
v_persistent_952_ = lean_ctor_get_uint8(v_code_759_, sizeof(void*)*3 + 1);
v_k_953_ = lean_ctor_get(v_code_759_, 2);
v_isSharedCheck_998_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_998_ == 0)
{
v___x_955_ = v_code_759_;
v_isShared_956_ = v_isSharedCheck_998_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_k_953_);
lean_inc(v_n_950_);
lean_inc(v_fvarId_949_);
lean_dec(v_code_759_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_998_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_957_; lean_object* v_incTotal_958_; lean_object* v_decTotal_959_; lean_object* v_incAccum_960_; lean_object* v_decPlaced_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_997_; 
v___x_957_ = lean_st_ref_take(v_a_760_);
v_incTotal_958_ = lean_ctor_get(v___x_957_, 0);
v_decTotal_959_ = lean_ctor_get(v___x_957_, 1);
v_incAccum_960_ = lean_ctor_get(v___x_957_, 2);
v_decPlaced_961_ = lean_ctor_get(v___x_957_, 3);
v_isSharedCheck_997_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_997_ == 0)
{
v___x_963_ = v___x_957_;
v_isShared_964_ = v_isSharedCheck_997_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_decPlaced_961_);
lean_inc(v_incAccum_960_);
lean_inc(v_decTotal_959_);
lean_inc(v_incTotal_958_);
lean_dec(v___x_957_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_997_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_965_; lean_object* v___x_967_; 
lean_inc(v_fvarId_949_);
lean_inc(v_n_950_);
v___x_965_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_950_, v_incTotal_958_, v_fvarId_949_);
if (v_isShared_964_ == 0)
{
lean_ctor_set(v___x_963_, 0, v___x_965_);
v___x_967_ = v___x_963_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_996_, 1, v_decTotal_959_);
lean_ctor_set(v_reuseFailAlloc_996_, 2, v_incAccum_960_);
lean_ctor_set(v_reuseFailAlloc_996_, 3, v_decPlaced_961_);
v___x_967_ = v_reuseFailAlloc_996_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
lean_object* v___x_968_; lean_object* v___y_969_; uint8_t v___y_970_; 
v___x_968_ = lean_st_ref_put(v_a_760_, v___x_967_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_953_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
if (v___y_970_ == 0)
{
lean_object* v___x_971_; lean_object* v_incTotal_972_; lean_object* v_decTotal_973_; lean_object* v_incAccum_974_; lean_object* v_decPlaced_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_995_; 
v___x_971_ = lean_st_ref_take(v_a_760_);
v_incTotal_972_ = lean_ctor_get(v___x_971_, 0);
v_decTotal_973_ = lean_ctor_get(v___x_971_, 1);
v_incAccum_974_ = lean_ctor_get(v___x_971_, 2);
v_decPlaced_975_ = lean_ctor_get(v___x_971_, 3);
v_isSharedCheck_995_ = !lean_is_exclusive(v___x_971_);
if (v_isSharedCheck_995_ == 0)
{
v___x_977_ = v___x_971_;
v_isShared_978_ = v_isSharedCheck_995_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_decPlaced_975_);
lean_inc(v_incAccum_974_);
lean_inc(v_decTotal_973_);
lean_inc(v_incTotal_972_);
lean_dec(v___x_971_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_995_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v___x_979_; lean_object* v___x_981_; 
lean_inc(v_fvarId_949_);
v___x_979_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_950_, v_incAccum_974_, v_fvarId_949_);
if (v_isShared_978_ == 0)
{
lean_ctor_set(v___x_977_, 2, v___x_979_);
v___x_981_ = v___x_977_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v_incTotal_972_);
lean_ctor_set(v_reuseFailAlloc_994_, 1, v_decTotal_973_);
lean_ctor_set(v_reuseFailAlloc_994_, 2, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_994_, 3, v_decPlaced_975_);
v___x_981_ = v_reuseFailAlloc_994_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v_incTotal_984_; lean_object* v_incAccum_985_; lean_object* v___x_986_; lean_object* v___x_987_; uint8_t v___x_988_; 
v___x_982_ = lean_st_ref_put(v_a_760_, v___x_981_);
v___x_983_ = lean_st_ref_get(v_a_760_);
v_incTotal_984_ = lean_ctor_get(v___x_983_, 0);
lean_inc_ref(v_incTotal_984_);
v_incAccum_985_ = lean_ctor_get(v___x_983_, 2);
lean_inc_ref(v_incAccum_985_);
lean_dec(v___x_983_);
v___x_986_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_incAccum_985_, v_fvarId_949_);
lean_dec_ref(v_incAccum_985_);
v___x_987_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_incTotal_984_, v_fvarId_949_);
lean_dec_ref(v_incTotal_984_);
v___x_988_ = lean_nat_dec_eq(v___x_986_, v___x_987_);
lean_dec(v___x_986_);
if (v___x_988_ == 0)
{
uint8_t v_tag_989_; 
lean_dec(v___x_987_);
lean_del_object(v___x_955_);
lean_dec(v_fvarId_949_);
v_tag_989_ = 0;
struct lean_results_1 _res = {v___y_969_, v_tag_989_};
return _res;
}
else
{
lean_object* v___x_991_; 
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 2, v___y_969_);
lean_ctor_set(v___x_955_, 1, v___x_987_);
v___x_991_ = v___x_955_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_fvarId_949_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_993_, 2, v___y_969_);
lean_ctor_set_uint8(v_reuseFailAlloc_993_, sizeof(void*)*3, v_check_951_);
lean_ctor_set_uint8(v_reuseFailAlloc_993_, sizeof(void*)*3 + 1, v_persistent_952_);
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
else
{
lean_del_object(v___x_955_);
lean_dec(v_n_950_);
lean_dec(v_fvarId_949_);
struct lean_results_1 _res = {v___y_969_, v___y_970_};
return _res;
}
}
}
}
}
case 12:
{
lean_object* v_fvarId_999_; lean_object* v_n_1000_; uint8_t v_check_1001_; uint8_t v_persistent_1002_; lean_object* v_objs_x3f_1003_; lean_object* v_k_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1049_; 
v_fvarId_999_ = lean_ctor_get(v_code_759_, 0);
v_n_1000_ = lean_ctor_get(v_code_759_, 1);
v_check_1001_ = lean_ctor_get_uint8(v_code_759_, sizeof(void*)*4);
v_persistent_1002_ = lean_ctor_get_uint8(v_code_759_, sizeof(void*)*4 + 1);
v_objs_x3f_1003_ = lean_ctor_get(v_code_759_, 2);
v_k_1004_ = lean_ctor_get(v_code_759_, 3);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1006_ = v_code_759_;
v_isShared_1007_ = v_isSharedCheck_1049_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_k_1004_);
lean_inc(v_objs_x3f_1003_);
lean_inc(v_n_1000_);
lean_inc(v_fvarId_999_);
lean_dec(v_code_759_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1049_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1008_; lean_object* v_incTotal_1009_; lean_object* v_decTotal_1010_; lean_object* v_incAccum_1011_; lean_object* v_decPlaced_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1048_; 
v___x_1008_ = lean_st_ref_take(v_a_760_);
v_incTotal_1009_ = lean_ctor_get(v___x_1008_, 0);
v_decTotal_1010_ = lean_ctor_get(v___x_1008_, 1);
v_incAccum_1011_ = lean_ctor_get(v___x_1008_, 2);
v_decPlaced_1012_ = lean_ctor_get(v___x_1008_, 3);
v_isSharedCheck_1048_ = !lean_is_exclusive(v___x_1008_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1014_ = v___x_1008_;
v_isShared_1015_ = v_isSharedCheck_1048_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_decPlaced_1012_);
lean_inc(v_incAccum_1011_);
lean_inc(v_decTotal_1010_);
lean_inc(v_incTotal_1009_);
lean_dec(v___x_1008_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1048_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1016_; lean_object* v___x_1018_; 
lean_inc(v_fvarId_999_);
v___x_1016_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_1000_, v_decTotal_1010_, v_fvarId_999_);
if (v_isShared_1015_ == 0)
{
lean_ctor_set(v___x_1014_, 1, v___x_1016_);
v___x_1018_ = v___x_1014_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_incTotal_1009_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v___x_1016_);
lean_ctor_set(v_reuseFailAlloc_1047_, 2, v_incAccum_1011_);
lean_ctor_set(v_reuseFailAlloc_1047_, 3, v_decPlaced_1012_);
v___x_1018_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
lean_object* v___x_1019_; lean_object* v___y_1020_; uint8_t v___y_1021_; 
v___x_1019_ = lean_st_ref_put(v_a_760_, v___x_1018_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_1004_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_1020_ = _res.v0;
v___y_1021_ = _res.v1;
}
if (v___y_1021_ == 0)
{
lean_object* v___x_1022_; lean_object* v_decTotal_1023_; lean_object* v_decPlaced_1024_; uint8_t v___x_1025_; 
v___x_1022_ = lean_st_ref_get(v_a_760_);
v_decTotal_1023_ = lean_ctor_get(v___x_1022_, 1);
lean_inc_ref(v_decTotal_1023_);
v_decPlaced_1024_ = lean_ctor_get(v___x_1022_, 3);
lean_inc_ref(v_decPlaced_1024_);
lean_dec(v___x_1022_);
v___x_1025_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_decPlaced_1024_, v_fvarId_999_);
lean_dec_ref(v_decPlaced_1024_);
if (v___x_1025_ == 0)
{
lean_object* v___x_1026_; lean_object* v_incTotal_1027_; lean_object* v_decTotal_1028_; lean_object* v_incAccum_1029_; lean_object* v_decPlaced_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1045_; 
v___x_1026_ = lean_st_ref_take(v_a_760_);
v_incTotal_1027_ = lean_ctor_get(v___x_1026_, 0);
v_decTotal_1028_ = lean_ctor_get(v___x_1026_, 1);
v_incAccum_1029_ = lean_ctor_get(v___x_1026_, 2);
v_decPlaced_1030_ = lean_ctor_get(v___x_1026_, 3);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1026_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1032_ = v___x_1026_;
v_isShared_1033_ = v_isSharedCheck_1045_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_decPlaced_1030_);
lean_inc(v_incAccum_1029_);
lean_inc(v_decTotal_1028_);
lean_inc(v_incTotal_1027_);
lean_dec(v___x_1026_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1045_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1034_ = lean_box(0);
lean_inc(v_fvarId_999_);
v___x_1035_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(v_decPlaced_1030_, v_fvarId_999_, v___x_1034_);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 3, v___x_1035_);
v___x_1037_ = v___x_1032_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_incTotal_1027_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v_decTotal_1028_);
lean_ctor_set(v_reuseFailAlloc_1044_, 2, v_incAccum_1029_);
lean_ctor_set(v_reuseFailAlloc_1044_, 3, v___x_1035_);
v___x_1037_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1041_; 
v___x_1038_ = lean_st_ref_put(v_a_760_, v___x_1037_);
v___x_1039_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_decTotal_1023_, v_fvarId_999_);
lean_dec_ref(v_decTotal_1023_);
if (v_isShared_1007_ == 0)
{
lean_ctor_set(v___x_1006_, 3, v___y_1020_);
lean_ctor_set(v___x_1006_, 1, v___x_1039_);
v___x_1041_ = v___x_1006_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v_fvarId_999_);
lean_ctor_set(v_reuseFailAlloc_1043_, 1, v___x_1039_);
lean_ctor_set(v_reuseFailAlloc_1043_, 2, v_objs_x3f_1003_);
lean_ctor_set(v_reuseFailAlloc_1043_, 3, v___y_1020_);
lean_ctor_set_uint8(v_reuseFailAlloc_1043_, sizeof(void*)*4, v_check_1001_);
lean_ctor_set_uint8(v_reuseFailAlloc_1043_, sizeof(void*)*4 + 1, v_persistent_1002_);
v___x_1041_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
uint8_t v_tag_1042_; 
v_tag_1042_ = 0;
struct lean_results_1 _res = {v___x_1041_, v_tag_1042_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1046_; 
lean_dec_ref(v_decTotal_1023_);
lean_del_object(v___x_1006_);
lean_dec(v_objs_x3f_1003_);
lean_dec(v_fvarId_999_);
v_tag_1046_ = 0;
struct lean_results_1 _res = {v___y_1020_, v_tag_1046_};
return _res;
}
}
else
{
lean_del_object(v___x_1006_);
lean_dec(v_objs_x3f_1003_);
lean_dec(v_fvarId_999_);
struct lean_results_1 _res = {v___y_1020_, v___y_1021_};
return _res;
}
}
}
}
}
case 13:
{
lean_object* v_fvarId_1050_; lean_object* v_k_1051_; lean_object* v___y_1052_; uint8_t v___y_1053_; 
v_fvarId_1050_ = lean_ctor_get(v_code_759_, 0);
v_k_1051_ = lean_ctor_get(v_code_759_, 1);
lean_inc_ref(v_k_1051_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_1051_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_1052_ = _res.v0;
v___y_1053_ = _res.v1;
}
if (v___y_1053_ == 0)
{
size_t v___x_1054_; size_t v___x_1055_; uint8_t v___x_1056_; 
v___x_1054_ = lean_ptr_addr(v_k_1051_);
v___x_1055_ = lean_ptr_addr(v___y_1052_);
v___x_1056_ = lean_usize_dec_eq(v___x_1054_, v___x_1055_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1058_; uint8_t v_isShared_1059_; uint8_t v_isSharedCheck_1064_; 
lean_inc(v_fvarId_1050_);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_1064_ == 0)
{
lean_object* v_unused_1065_; lean_object* v_unused_1066_; 
v_unused_1065_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_1065_);
v_unused_1066_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_1066_);
v___x_1058_ = v_code_759_;
v_isShared_1059_ = v_isSharedCheck_1064_;
goto v_resetjp_1057_;
}
else
{
lean_dec(v_code_759_);
v___x_1058_ = lean_box(0);
v_isShared_1059_ = v_isSharedCheck_1064_;
goto v_resetjp_1057_;
}
v_resetjp_1057_:
{
lean_object* v___x_1061_; 
if (v_isShared_1059_ == 0)
{
lean_ctor_set(v___x_1058_, 1, v___y_1052_);
v___x_1061_ = v___x_1058_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_fvarId_1050_);
lean_ctor_set(v_reuseFailAlloc_1063_, 1, v___y_1052_);
v___x_1061_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
uint8_t v_tag_1062_; 
v_tag_1062_ = 0;
struct lean_results_1 _res = {v___x_1061_, v_tag_1062_};
return _res;
}
}
}
else
{
uint8_t v_tag_1067_; 
lean_dec(v___y_1052_);
v_tag_1067_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_1067_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_759_, 2);
struct lean_results_1 _res = {v___y_1052_, v___y_1053_};
return _res;
}
}
case 14:
{
lean_object* v_results_1068_; lean_object* v_fn_1069_; lean_object* v_args_1070_; lean_object* v_k_1071_; lean_object* v___y_1072_; uint8_t v___y_1073_; 
v_results_1068_ = lean_ctor_get(v_code_759_, 0);
v_fn_1069_ = lean_ctor_get(v_code_759_, 1);
v_args_1070_ = lean_ctor_get(v_code_759_, 2);
v_k_1071_ = lean_ctor_get(v_code_759_, 3);
lean_inc_ref(v_k_1071_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_1071_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_1072_ = _res.v0;
v___y_1073_ = _res.v1;
}
if (v___y_1073_ == 0)
{
size_t v___x_1074_; size_t v___x_1075_; uint8_t v___x_1076_; 
v___x_1074_ = lean_ptr_addr(v_k_1071_);
v___x_1075_ = lean_ptr_addr(v___y_1072_);
v___x_1076_ = lean_usize_dec_eq(v___x_1074_, v___x_1075_);
if (v___x_1076_ == 0)
{
lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1084_; 
lean_inc_ref(v_args_1070_);
lean_inc(v_fn_1069_);
lean_inc_ref(v_results_1068_);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_code_759_);
if (v_isSharedCheck_1084_ == 0)
{
lean_object* v_unused_1085_; lean_object* v_unused_1086_; lean_object* v_unused_1087_; lean_object* v_unused_1088_; 
v_unused_1085_ = lean_ctor_get(v_code_759_, 3);
lean_dec(v_unused_1085_);
v_unused_1086_ = lean_ctor_get(v_code_759_, 2);
lean_dec(v_unused_1086_);
v_unused_1087_ = lean_ctor_get(v_code_759_, 1);
lean_dec(v_unused_1087_);
v_unused_1088_ = lean_ctor_get(v_code_759_, 0);
lean_dec(v_unused_1088_);
v___x_1078_ = v_code_759_;
v_isShared_1079_ = v_isSharedCheck_1084_;
goto v_resetjp_1077_;
}
else
{
lean_dec(v_code_759_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1084_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1081_; 
if (v_isShared_1079_ == 0)
{
lean_ctor_set(v___x_1078_, 3, v___y_1072_);
v___x_1081_ = v___x_1078_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v_results_1068_);
lean_ctor_set(v_reuseFailAlloc_1083_, 1, v_fn_1069_);
lean_ctor_set(v_reuseFailAlloc_1083_, 2, v_args_1070_);
lean_ctor_set(v_reuseFailAlloc_1083_, 3, v___y_1072_);
v___x_1081_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
uint8_t v_tag_1082_; 
v_tag_1082_ = 0;
struct lean_results_1 _res = {v___x_1081_, v_tag_1082_};
return _res;
}
}
}
else
{
uint8_t v_tag_1089_; 
lean_dec(v___y_1072_);
v_tag_1089_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_1089_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_759_, 4);
struct lean_results_1 _res = {v___y_1072_, v___y_1073_};
return _res;
}
}
default: 
{
uint8_t v_tag_1090_; 
v_tag_1090_ = 0;
struct lean_results_1 _res = {v_code_759_, v_tag_1090_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(lean_object* v_code_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_){
_start:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___y_1099_; uint8_t v___y_1100_; 
v___x_1097_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2);
v___x_1098_ = lean_st_mk_ref(v___x_1097_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_code_1091_, v___x_1098_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_);
v___y_1099_ = _res.v0;
v___y_1100_ = _res.v1;
}
if (v___y_1100_ == 0)
{
lean_object* v___x_1101_; uint8_t v_tag_1102_; 
v___x_1101_ = lean_st_ref_get(v___x_1098_);
lean_dec(v___x_1098_);
lean_dec(v___x_1101_);
v_tag_1102_ = 0;
struct lean_results_1 _res = {v___y_1099_, v_tag_1102_};
return _res;
}
else
{
lean_dec(v___x_1098_);
struct lean_results_1 _res = {v___y_1099_, v___y_1100_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(lean_object* v_x_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
return l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_x_1103_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___boxed(lean_object* v_code_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_){
_start:
{
lean_object* v_res_1118_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_code_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
v_res_1118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1118_, 0, _res.v0);
}
lean_dec(v_a_1116_);
lean_dec_ref(v_a_1115_);
lean_dec(v_a_1114_);
lean_dec_ref(v_a_1113_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___boxed(lean_object* v_i_1119_, lean_object* v_as_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v_res_1127_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(v_i_1119_, v_as_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec(v___y_1121_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go___boxed(lean_object* v_code_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_code_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_);
v_res_1135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1135_, 0, _res.v0);
}
lean_dec(v_a_1133_);
lean_dec_ref(v_a_1132_);
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
return v_res_1135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(uint8_t v_pu_1136_, lean_object* v_alt_1137_, lean_object* v_f_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_alt_1137_, v_f_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___boxed(lean_object* v_pu_1147_, lean_object* v_alt_1148_, lean_object* v_f_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_){
_start:
{
uint8_t v_pu_boxed_1156_; lean_object* v_res_1157_; 
v_pu_boxed_1156_ = lean_unbox(v_pu_1147_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(v_pu_boxed_1156_, v_alt_1148_, v_f_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_);
v_res_1157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1157_, 0, _res.v0);
}
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v___y_1152_);
lean_dec_ref(v___y_1151_);
lean_dec(v___y_1150_);
return v_res_1157_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(lean_object* v_00_u03b2_1158_, lean_object* v_m_1159_, lean_object* v_a_1160_){
_start:
{
uint8_t v___x_1161_; 
v___x_1161_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_m_1159_, v_a_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___boxed(lean_object* v_00_u03b2_1162_, lean_object* v_m_1163_, lean_object* v_a_1164_){
_start:
{
uint8_t v_res_1165_; lean_object* v_r_1166_; 
v_res_1165_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(v_00_u03b2_1162_, v_m_1163_, v_a_1164_);
lean_dec(v_a_1164_);
lean_dec_ref(v_m_1163_);
v_r_1166_ = lean_box(v_res_1165_);
return v_r_1166_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5(lean_object* v_00_u03b2_1167_, lean_object* v_m_1168_, lean_object* v_a_1169_, lean_object* v_b_1170_){
_start:
{
lean_object* v___x_1171_; 
v___x_1171_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(v_m_1168_, v_a_1169_, v_b_1170_);
return v___x_1171_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(lean_object* v_00_u03b2_1172_, lean_object* v_a_1173_, lean_object* v_x_1174_){
_start:
{
uint8_t v___x_1175_; 
v___x_1175_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_1173_, v_x_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___boxed(lean_object* v_00_u03b2_1176_, lean_object* v_a_1177_, lean_object* v_x_1178_){
_start:
{
uint8_t v_res_1179_; lean_object* v_r_1180_; 
v_res_1179_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(v_00_u03b2_1176_, v_a_1177_, v_x_1178_);
lean_dec(v_x_1178_);
lean_dec(v_a_1177_);
v_r_1180_ = lean_box(v_res_1179_);
return v_r_1180_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4(lean_object* v_00_u03b2_1181_, lean_object* v_data_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_data_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1184_, lean_object* v_i_1185_, lean_object* v_source_1186_, lean_object* v_target_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(v_i_1185_, v_source_1186_, v_target_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9(lean_object* v_00_u03b2_1189_, lean_object* v_x_1190_, lean_object* v_x_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(v_x_1190_, v_x_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(lean_object* v_f_1193_, lean_object* v_v_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_){
_start:
{
if (lean_ptr_tag(v_v_1194_) == 0)
{
lean_object* v_code_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1212_; 
v_code_1200_ = lean_ctor_get(v_v_1194_, 0);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_v_1194_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1202_ = v_v_1194_;
v_isShared_1203_ = v_isSharedCheck_1212_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_code_1200_);
lean_dec(v_v_1194_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1212_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1204_; 
lean_inc(v___y_1198_);
lean_inc_ref(v___y_1197_);
lean_inc(v___y_1196_);
lean_inc_ref(v___y_1195_);
v___x_1204_ = lean_apply_6(v_f_1193_, v_code_1200_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, lean_box(0));
if (lean_ptr_tag(v___x_1204_) == 0)
{
lean_object* v_a_1205_; lean_object* v___x_1207_; 
v_a_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc(v_a_1205_);
lean_dec_ref_known(v___x_1204_, 1);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 0, v_a_1205_);
v___x_1207_ = v___x_1202_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1209_; 
v_reuseFailAlloc_1209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1209_, 0, v_a_1205_);
v___x_1207_ = v_reuseFailAlloc_1209_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
uint8_t v_tag_1208_; 
v_tag_1208_ = 0;
struct lean_results_1 _res = {v___x_1207_, v_tag_1208_};
return _res;
}
}
else
{
lean_object* v_a_1210_; uint8_t v_tag_1211_; 
lean_del_object(v___x_1202_);
v_a_1210_ = lean_ctor_get(v___x_1204_, 0);
lean_inc(v_a_1210_);
lean_dec_ref_known(v___x_1204_, 1);
v_tag_1211_ = 1;
struct lean_results_1 _res = {v_a_1210_, v_tag_1211_};
return _res;
}
}
}
else
{
uint8_t v_tag_1213_; 
lean_dec_ref(v_f_1193_);
v_tag_1213_ = 0;
struct lean_results_1 _res = {v_v_1194_, v_tag_1213_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg___boxed(lean_object* v_f_1214_, lean_object* v_v_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v_f_1214_, v_v_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
v_res_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1221_, 0, _res.v0);
}
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
return v_res_1221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(uint8_t v_pu_1222_, lean_object* v_f_1223_, lean_object* v_v_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v_f_1223_, v_v_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___boxed(lean_object* v_pu_1232_, lean_object* v_f_1233_, lean_object* v_v_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
uint8_t v_pu_boxed_1240_; lean_object* v_res_1241_; 
v_pu_boxed_1240_ = lean_unbox(v_pu_1232_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(v_pu_boxed_1240_, v_f_1233_, v_v_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_);
v_res_1241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1241_, 0, _res.v0);
}
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec(v___y_1236_);
lean_dec_ref(v___y_1235_);
return v_res_1241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(lean_object* v_decl_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_){
_start:
{
lean_object* v_toSignature_1249_; lean_object* v_value_1250_; uint8_t v_recursive_1251_; lean_object* v_inlineAttr_x3f_1252_; lean_object* v___x_1254_; uint8_t v_isShared_1255_; uint8_t v_isSharedCheck_1264_; 
v_toSignature_1249_ = lean_ctor_get(v_decl_1243_, 0);
v_value_1250_ = lean_ctor_get(v_decl_1243_, 1);
v_recursive_1251_ = lean_ctor_get_uint8(v_decl_1243_, sizeof(void*)*3);
v_inlineAttr_x3f_1252_ = lean_ctor_get(v_decl_1243_, 2);
v_isSharedCheck_1264_ = !lean_is_exclusive(v_decl_1243_);
if (v_isSharedCheck_1264_ == 0)
{
v___x_1254_ = v_decl_1243_;
v_isShared_1255_ = v_isSharedCheck_1264_;
goto v_resetjp_1253_;
}
else
{
lean_inc(v_inlineAttr_x3f_1252_);
lean_inc(v_value_1250_);
lean_inc(v_toSignature_1249_);
lean_dec(v_decl_1243_);
v___x_1254_ = lean_box(0);
v_isShared_1255_ = v_isSharedCheck_1264_;
goto v_resetjp_1253_;
}
v_resetjp_1253_:
{
lean_object* v___x_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; 
v___x_1256_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v___x_1256_, v_value_1250_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
if (v___y_1258_ == 0)
{
lean_object* v___x_1260_; 
if (v_isShared_1255_ == 0)
{
lean_ctor_set(v___x_1254_, 1, v___y_1257_);
v___x_1260_ = v___x_1254_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v_toSignature_1249_);
lean_ctor_set(v_reuseFailAlloc_1262_, 1, v___y_1257_);
lean_ctor_set(v_reuseFailAlloc_1262_, 2, v_inlineAttr_x3f_1252_);
lean_ctor_set_uint8(v_reuseFailAlloc_1262_, sizeof(void*)*3, v_recursive_1251_);
v___x_1260_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
uint8_t v_tag_1261_; 
v_tag_1261_ = 0;
struct lean_results_1 _res = {v___x_1260_, v_tag_1261_};
return _res;
}
}
else
{
uint8_t v_tag_1263_; 
lean_del_object(v___x_1254_);
lean_dec(v_inlineAttr_x3f_1252_);
lean_dec_ref(v_toSignature_1249_);
v_tag_1263_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1263_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___boxed(lean_object* v_decl_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_res_1271_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(v_decl_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_);
v_res_1271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1271_, 0, _res.v0);
}
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
lean_dec(v_a_1267_);
lean_dec_ref(v_a_1266_);
return v_res_1271_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_coalesceRC___closed__3(void){
_start:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; uint8_t v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1276_ = lean_unsigned_to_nat(0u);
v___x_1277_ = ((lean_object*)(l_Lean_Compiler_LCNF_coalesceRC___closed__2));
v___x_1278_ = 2;
v___x_1279_ = ((lean_object*)(l_Lean_Compiler_LCNF_coalesceRC___closed__1));
v___x_1280_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_1279_, v___x_1278_, v___x_1277_, v___x_1276_);
return v___x_1280_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_coalesceRC(void){
_start:
{
lean_object* v___x_1281_; 
v___x_1281_ = lean_obj_once(&l_Lean_Compiler_LCNF_coalesceRC___closed__3, &l_Lean_Compiler_LCNF_coalesceRC___closed__3_once, _init_l_Lean_Compiler_LCNF_coalesceRC___closed__3);
return v___x_1281_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = lean_unsigned_to_nat(3124848603u);
v___x_1338_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1339_ = l_Lean_Name_num___override(v___x_1338_, v___x_1337_);
return v___x_1339_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1341_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1342_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1343_ = l_Lean_Name_str___override(v___x_1342_, v___x_1341_);
return v___x_1343_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1345_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1346_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1347_ = l_Lean_Name_str___override(v___x_1346_, v___x_1345_);
return v___x_1347_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1348_ = lean_unsigned_to_nat(2u);
v___x_1349_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1350_ = l_Lean_Name_num___override(v___x_1349_, v___x_1348_);
return v___x_1350_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1352_; uint8_t v___x_1353_; lean_object* v___x_1354_; 
v___x_1352_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1353_ = 1;
v___x_1354_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_1352_, v___x_1353_, v___x_1354_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2____boxed(lean_object* v_a_1357_){
_start:
{
lean_object* v_res_1358_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_();
v_res_1358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1358_, 0, _res.v0);
}
return v_res_1358_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_CoalesceRC(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_coalesceRC = _init_l_Lean_Compiler_LCNF_coalesceRC();
lean_mark_persistent(l_Lean_Compiler_LCNF_coalesceRC);
res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_CoalesceRC(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_CoalesceRC(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_CoalesceRC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_CoalesceRC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_CoalesceRC(builtin);
}
#ifdef __cplusplus
}
#endif
