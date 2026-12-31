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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_CtorInfo_isScalar(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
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
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateContImp"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_project(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_project___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f___boxed(lean_object*, lean_object*);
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
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_423_; 
v___x_423_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0(lean_object* v_msg_424_){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0___closed__0);
v___x_426_ = lean_panic_fn_borrowed(v___x_425_, v_msg_424_);
return v___x_426_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_430_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__2));
v___x_431_ = lean_unsigned_to_nat(9u);
v___x_432_ = lean_unsigned_to_nat(667u);
v___x_433_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__1));
v___x_434_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__0));
v___x_435_ = l_mkPanicMessageWithDecl(v___x_434_, v___x_433_, v___x_432_, v___x_431_, v___x_430_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go(lean_object* v_drop_436_, lean_object* v_parent_437_, lean_object* v_code_438_){
_start:
{
if (lean_ptr_tag(v_code_438_) == 0)
{
lean_object* v_decl_439_; lean_object* v_k_440_; lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_1316_; 
v_decl_439_ = lean_ctor_get(v_code_438_, 0);
v_k_440_ = lean_ctor_get(v_code_438_, 1);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_code_438_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_442_ = v_code_438_;
v_isShared_443_ = v_isSharedCheck_1316_;
goto v_resetjp_441_;
}
else
{
lean_inc(v_k_440_);
lean_inc(v_decl_439_);
lean_dec(v_code_438_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_1316_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v___y_445_; lean_object* v___y_451_; lean_object* v___y_455_; lean_object* v___y_459_; lean_object* v_value_462_; 
v_value_462_ = lean_ctor_get(v_decl_439_, 3);
lean_inc(v_value_462_);
switch(lean_obj_tag(v_value_462_))
{
case 6:
{
lean_del_object(v___x_442_);
if (lean_ptr_tag(v_k_440_) == 11)
{
lean_object* v_fvarId_463_; lean_object* v_var_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_706_; 
v_fvarId_463_ = lean_ctor_get(v_decl_439_, 0);
v_var_464_ = lean_ctor_get(v_value_462_, 1);
v_isSharedCheck_706_ = !lean_is_exclusive(v_value_462_);
if (v_isSharedCheck_706_ == 0)
{
lean_object* v_unused_707_; 
v_unused_707_ = lean_ctor_get(v_value_462_, 0);
lean_dec(v_unused_707_);
v___x_466_ = v_value_462_;
v_isShared_467_ = v_isSharedCheck_706_;
goto v_resetjp_465_;
}
else
{
lean_inc(v_var_464_);
lean_dec(v_value_462_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_706_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v_fvarId_468_; lean_object* v_n_469_; uint8_t v_check_470_; uint8_t v_persistent_471_; lean_object* v_k_472_; lean_object* v___y_474_; 
v_fvarId_468_ = lean_ctor_get(v_k_440_, 0);
v_n_469_ = lean_ctor_get(v_k_440_, 1);
v_check_470_ = lean_ctor_get_uint8(v_k_440_, sizeof(void*)*3);
v_persistent_471_ = lean_ctor_get_uint8(v_k_440_, sizeof(void*)*3 + 1);
v_k_472_ = lean_ctor_get(v_k_440_, 2);
if (v_persistent_471_ == 0)
{
if (lean_ptr_tag(v_k_472_) == 12)
{
lean_object* v_fvarId_488_; lean_object* v_n_489_; uint8_t v_persistent_490_; lean_object* v_k_491_; lean_object* v___x_681_; uint8_t v___x_682_; 
v_fvarId_488_ = lean_ctor_get(v_k_472_, 0);
v_n_489_ = lean_ctor_get(v_k_472_, 1);
v_persistent_490_ = lean_ctor_get_uint8(v_k_472_, sizeof(void*)*4 + 1);
v_k_491_ = lean_ctor_get(v_k_472_, 3);
v___x_681_ = lean_unsigned_to_nat(1u);
v___x_682_ = lean_nat_dec_eq(v_n_489_, v___x_681_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; 
lean_del_object(v___x_466_);
lean_dec(v_var_464_);
lean_dec_ref_known(v_k_440_, 3);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_683_ = lean_box(0);
return v___x_683_;
}
else
{
if (v_persistent_490_ == 0)
{
uint8_t v___x_684_; 
v___x_684_ = l_Lean_instBEqFVarId_beq(v_var_464_, v_parent_437_);
lean_dec(v_var_464_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; 
lean_del_object(v___x_466_);
lean_dec_ref_known(v_k_440_, 3);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_685_ = lean_box(0);
return v___x_685_;
}
else
{
uint8_t v___x_686_; 
v___x_686_ = l_Lean_instBEqFVarId_beq(v_fvarId_488_, v_parent_437_);
if (v___x_686_ == 0)
{
lean_object* v___x_687_; 
lean_del_object(v___x_466_);
lean_dec_ref_known(v_k_440_, 3);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_687_ = lean_box(0);
return v___x_687_;
}
else
{
uint8_t v___x_688_; 
v___x_688_ = l_Lean_instBEqFVarId_beq(v_fvarId_468_, v_fvarId_463_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; 
lean_del_object(v___x_466_);
lean_dec_ref_known(v_k_440_, 3);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_689_ = lean_box(0);
return v___x_689_;
}
else
{
uint8_t v___x_690_; 
v___x_690_ = lean_nat_dec_eq(v_n_469_, v___x_681_);
if (v___x_690_ == 0)
{
lean_del_object(v___x_466_);
goto v___jp_492_;
}
else
{
lean_object* v___x_691_; 
lean_inc_ref(v_k_491_);
lean_inc_ref(v_drop_436_);
v___x_691_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go(v_drop_436_, v_fvarId_468_, v_k_491_);
if (lean_obj_tag(v___x_691_) == 1)
{
lean_object* v_val_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_702_; 
lean_dec_ref_known(v_k_440_, 3);
lean_dec_ref(v_drop_436_);
v_val_692_ = lean_ctor_get(v___x_691_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_691_);
if (v_isSharedCheck_702_ == 0)
{
v___x_694_ = v___x_691_;
v_isShared_695_ = v_isSharedCheck_702_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_val_692_);
lean_dec(v___x_691_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_702_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_697_; 
if (v_isShared_467_ == 0)
{
lean_ctor_set_tag(v___x_466_, 0);
lean_ctor_set(v___x_466_, 1, v_val_692_);
lean_ctor_set(v___x_466_, 0, v_decl_439_);
v___x_697_ = v___x_466_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_decl_439_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v_val_692_);
v___x_697_ = v_reuseFailAlloc_701_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_699_; 
if (v_isShared_695_ == 0)
{
lean_ctor_set(v___x_694_, 0, v___x_697_);
v___x_699_ = v___x_694_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___x_697_);
v___x_699_ = v_reuseFailAlloc_700_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
return v___x_699_;
}
}
}
}
else
{
lean_dec(v___x_691_);
lean_del_object(v___x_466_);
goto v___jp_492_;
}
}
}
}
}
}
else
{
lean_object* v___x_703_; 
lean_del_object(v___x_466_);
lean_dec(v_var_464_);
lean_dec_ref_known(v_k_440_, 3);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_703_ = lean_box(0);
return v___x_703_;
}
}
v___jp_492_:
{
switch(lean_ptr_tag(v_drop_436_))
{
case 0:
{
lean_object* v_decl_493_; lean_object* v_k_494_; size_t v___x_495_; size_t v___x_496_; uint8_t v___x_497_; 
v_decl_493_ = lean_ctor_get(v_drop_436_, 0);
v_k_494_ = lean_ctor_get(v_drop_436_, 1);
v___x_495_ = lean_ptr_addr(v_k_494_);
v___x_496_ = lean_ptr_addr(v_k_491_);
v___x_497_ = lean_usize_dec_eq(v___x_495_, v___x_496_);
if (v___x_497_ == 0)
{
lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_504_; 
lean_inc_ref(v_decl_493_);
v_isSharedCheck_504_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_504_ == 0)
{
lean_object* v_unused_505_; lean_object* v_unused_506_; 
v_unused_505_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_505_);
v_unused_506_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_506_);
v___x_499_ = v_drop_436_;
v_isShared_500_ = v_isSharedCheck_504_;
goto v_resetjp_498_;
}
else
{
lean_dec(v_drop_436_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_504_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_502_; 
lean_inc_ref(v_k_491_);
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 1, v_k_491_);
v___x_502_ = v___x_499_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_decl_493_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_k_491_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
v___y_474_ = v___x_502_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 1:
{
lean_object* v_decl_507_; lean_object* v_k_508_; size_t v___x_509_; size_t v___x_510_; uint8_t v___x_511_; 
v_decl_507_ = lean_ctor_get(v_drop_436_, 0);
v_k_508_ = lean_ctor_get(v_drop_436_, 1);
v___x_509_ = lean_ptr_addr(v_k_508_);
v___x_510_ = lean_ptr_addr(v_k_491_);
v___x_511_ = lean_usize_dec_eq(v___x_509_, v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_518_; 
lean_inc_ref(v_decl_507_);
v_isSharedCheck_518_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_518_ == 0)
{
lean_object* v_unused_519_; lean_object* v_unused_520_; 
v_unused_519_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_519_);
v_unused_520_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_520_);
v___x_513_ = v_drop_436_;
v_isShared_514_ = v_isSharedCheck_518_;
goto v_resetjp_512_;
}
else
{
lean_dec(v_drop_436_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_518_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___x_516_; 
lean_inc_ref(v_k_491_);
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 1, v_k_491_);
v___x_516_ = v___x_513_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v_decl_507_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_k_491_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
v___y_474_ = v___x_516_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 2:
{
lean_object* v_decl_521_; lean_object* v_k_522_; size_t v___x_523_; size_t v___x_524_; uint8_t v___x_525_; 
v_decl_521_ = lean_ctor_get(v_drop_436_, 0);
v_k_522_ = lean_ctor_get(v_drop_436_, 1);
v___x_523_ = lean_ptr_addr(v_k_522_);
v___x_524_ = lean_ptr_addr(v_k_491_);
v___x_525_ = lean_usize_dec_eq(v___x_523_, v___x_524_);
if (v___x_525_ == 0)
{
lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_532_; 
lean_inc_ref(v_decl_521_);
v_isSharedCheck_532_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_532_ == 0)
{
lean_object* v_unused_533_; lean_object* v_unused_534_; 
v_unused_533_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_533_);
v_unused_534_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_534_);
v___x_527_ = v_drop_436_;
v_isShared_528_ = v_isSharedCheck_532_;
goto v_resetjp_526_;
}
else
{
lean_dec(v_drop_436_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_532_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v___x_530_; 
lean_inc_ref(v_k_491_);
if (v_isShared_528_ == 0)
{
lean_ctor_set(v___x_527_, 1, v_k_491_);
v___x_530_ = v___x_527_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v_decl_521_);
lean_ctor_set(v_reuseFailAlloc_531_, 1, v_k_491_);
v___x_530_ = v_reuseFailAlloc_531_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
v___y_474_ = v___x_530_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 7:
{
lean_object* v_fvarId_535_; lean_object* v_i_536_; lean_object* v_y_537_; lean_object* v_k_538_; size_t v___x_539_; size_t v___x_540_; uint8_t v___x_541_; 
v_fvarId_535_ = lean_ctor_get(v_drop_436_, 0);
v_i_536_ = lean_ctor_get(v_drop_436_, 1);
v_y_537_ = lean_ctor_get(v_drop_436_, 2);
v_k_538_ = lean_ctor_get(v_drop_436_, 3);
v___x_539_ = lean_ptr_addr(v_k_538_);
v___x_540_ = lean_ptr_addr(v_k_491_);
v___x_541_ = lean_usize_dec_eq(v___x_539_, v___x_540_);
if (v___x_541_ == 0)
{
lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_548_; 
lean_inc(v_y_537_);
lean_inc(v_i_536_);
lean_inc(v_fvarId_535_);
v_isSharedCheck_548_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; lean_object* v_unused_550_; lean_object* v_unused_551_; lean_object* v_unused_552_; 
v_unused_549_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_549_);
v_unused_550_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_550_);
v_unused_551_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_551_);
v_unused_552_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_552_);
v___x_543_ = v_drop_436_;
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
else
{
lean_dec(v_drop_436_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_546_; 
lean_inc_ref(v_k_491_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 3, v_k_491_);
v___x_546_ = v___x_543_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_fvarId_535_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_i_536_);
lean_ctor_set(v_reuseFailAlloc_547_, 2, v_y_537_);
lean_ctor_set(v_reuseFailAlloc_547_, 3, v_k_491_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
v___y_474_ = v___x_546_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 9:
{
lean_object* v_fvarId_553_; lean_object* v_i_554_; lean_object* v_offset_555_; lean_object* v_y_556_; lean_object* v_ty_557_; lean_object* v_k_558_; size_t v___x_559_; size_t v___x_560_; uint8_t v___x_561_; 
v_fvarId_553_ = lean_ctor_get(v_drop_436_, 0);
v_i_554_ = lean_ctor_get(v_drop_436_, 1);
v_offset_555_ = lean_ctor_get(v_drop_436_, 2);
v_y_556_ = lean_ctor_get(v_drop_436_, 3);
v_ty_557_ = lean_ctor_get(v_drop_436_, 4);
v_k_558_ = lean_ctor_get(v_drop_436_, 5);
v___x_559_ = lean_ptr_addr(v_k_558_);
v___x_560_ = lean_ptr_addr(v_k_491_);
v___x_561_ = lean_usize_dec_eq(v___x_559_, v___x_560_);
if (v___x_561_ == 0)
{
lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_568_; 
lean_inc_ref(v_ty_557_);
lean_inc(v_y_556_);
lean_inc(v_offset_555_);
lean_inc(v_i_554_);
lean_inc(v_fvarId_553_);
v_isSharedCheck_568_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_568_ == 0)
{
lean_object* v_unused_569_; lean_object* v_unused_570_; lean_object* v_unused_571_; lean_object* v_unused_572_; lean_object* v_unused_573_; lean_object* v_unused_574_; 
v_unused_569_ = lean_ctor_get(v_drop_436_, 5);
lean_dec(v_unused_569_);
v_unused_570_ = lean_ctor_get(v_drop_436_, 4);
lean_dec(v_unused_570_);
v_unused_571_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_571_);
v_unused_572_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_572_);
v_unused_573_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_573_);
v_unused_574_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_574_);
v___x_563_ = v_drop_436_;
v_isShared_564_ = v_isSharedCheck_568_;
goto v_resetjp_562_;
}
else
{
lean_dec(v_drop_436_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_568_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___x_566_; 
lean_inc_ref(v_k_491_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 5, v_k_491_);
v___x_566_ = v___x_563_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_fvarId_553_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v_i_554_);
lean_ctor_set(v_reuseFailAlloc_567_, 2, v_offset_555_);
lean_ctor_set(v_reuseFailAlloc_567_, 3, v_y_556_);
lean_ctor_set(v_reuseFailAlloc_567_, 4, v_ty_557_);
lean_ctor_set(v_reuseFailAlloc_567_, 5, v_k_491_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
v___y_474_ = v___x_566_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 8:
{
lean_object* v_fvarId_575_; lean_object* v_i_576_; lean_object* v_y_577_; lean_object* v_k_578_; size_t v___x_579_; size_t v___x_580_; uint8_t v___x_581_; 
v_fvarId_575_ = lean_ctor_get(v_drop_436_, 0);
v_i_576_ = lean_ctor_get(v_drop_436_, 1);
v_y_577_ = lean_ctor_get(v_drop_436_, 2);
v_k_578_ = lean_ctor_get(v_drop_436_, 3);
v___x_579_ = lean_ptr_addr(v_k_578_);
v___x_580_ = lean_ptr_addr(v_k_491_);
v___x_581_ = lean_usize_dec_eq(v___x_579_, v___x_580_);
if (v___x_581_ == 0)
{
lean_object* v___x_583_; uint8_t v_isShared_584_; uint8_t v_isSharedCheck_588_; 
lean_inc(v_y_577_);
lean_inc(v_i_576_);
lean_inc(v_fvarId_575_);
v_isSharedCheck_588_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_588_ == 0)
{
lean_object* v_unused_589_; lean_object* v_unused_590_; lean_object* v_unused_591_; lean_object* v_unused_592_; 
v_unused_589_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_589_);
v_unused_590_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_590_);
v_unused_591_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_591_);
v_unused_592_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_592_);
v___x_583_ = v_drop_436_;
v_isShared_584_ = v_isSharedCheck_588_;
goto v_resetjp_582_;
}
else
{
lean_dec(v_drop_436_);
v___x_583_ = lean_box(0);
v_isShared_584_ = v_isSharedCheck_588_;
goto v_resetjp_582_;
}
v_resetjp_582_:
{
lean_object* v___x_586_; 
lean_inc_ref(v_k_491_);
if (v_isShared_584_ == 0)
{
lean_ctor_set(v___x_583_, 3, v_k_491_);
v___x_586_ = v___x_583_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_fvarId_575_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_i_576_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v_y_577_);
lean_ctor_set(v_reuseFailAlloc_587_, 3, v_k_491_);
v___x_586_ = v_reuseFailAlloc_587_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
v___y_474_ = v___x_586_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 10:
{
lean_object* v_fvarId_593_; lean_object* v_cidx_594_; lean_object* v_k_595_; size_t v___x_596_; size_t v___x_597_; uint8_t v___x_598_; 
v_fvarId_593_ = lean_ctor_get(v_drop_436_, 0);
v_cidx_594_ = lean_ctor_get(v_drop_436_, 1);
v_k_595_ = lean_ctor_get(v_drop_436_, 2);
v___x_596_ = lean_ptr_addr(v_k_595_);
v___x_597_ = lean_ptr_addr(v_k_491_);
v___x_598_ = lean_usize_dec_eq(v___x_596_, v___x_597_);
if (v___x_598_ == 0)
{
lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_605_; 
lean_inc(v_cidx_594_);
lean_inc(v_fvarId_593_);
v_isSharedCheck_605_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_605_ == 0)
{
lean_object* v_unused_606_; lean_object* v_unused_607_; lean_object* v_unused_608_; 
v_unused_606_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_606_);
v_unused_607_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_607_);
v_unused_608_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_608_);
v___x_600_ = v_drop_436_;
v_isShared_601_ = v_isSharedCheck_605_;
goto v_resetjp_599_;
}
else
{
lean_dec(v_drop_436_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_605_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___x_603_; 
lean_inc_ref(v_k_491_);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 2, v_k_491_);
v___x_603_ = v___x_600_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_604_; 
v_reuseFailAlloc_604_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_604_, 0, v_fvarId_593_);
lean_ctor_set(v_reuseFailAlloc_604_, 1, v_cidx_594_);
lean_ctor_set(v_reuseFailAlloc_604_, 2, v_k_491_);
v___x_603_ = v_reuseFailAlloc_604_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
v___y_474_ = v___x_603_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 11:
{
lean_object* v_fvarId_609_; lean_object* v_n_610_; uint8_t v_check_611_; uint8_t v_persistent_612_; lean_object* v_k_613_; size_t v___x_614_; size_t v___x_615_; uint8_t v___x_616_; 
v_fvarId_609_ = lean_ctor_get(v_drop_436_, 0);
v_n_610_ = lean_ctor_get(v_drop_436_, 1);
v_check_611_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*3);
v_persistent_612_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*3 + 1);
v_k_613_ = lean_ctor_get(v_drop_436_, 2);
v___x_614_ = lean_ptr_addr(v_k_613_);
v___x_615_ = lean_ptr_addr(v_k_491_);
v___x_616_ = lean_usize_dec_eq(v___x_614_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_623_; 
lean_inc(v_n_610_);
lean_inc(v_fvarId_609_);
v_isSharedCheck_623_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_623_ == 0)
{
lean_object* v_unused_624_; lean_object* v_unused_625_; lean_object* v_unused_626_; 
v_unused_624_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_626_);
v___x_618_ = v_drop_436_;
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
else
{
lean_dec(v_drop_436_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_621_; 
lean_inc_ref(v_k_491_);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 2, v_k_491_);
v___x_621_ = v___x_618_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_fvarId_609_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_n_610_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v_k_491_);
lean_ctor_set_uint8(v_reuseFailAlloc_622_, sizeof(void*)*3, v_check_611_);
lean_ctor_set_uint8(v_reuseFailAlloc_622_, sizeof(void*)*3 + 1, v_persistent_612_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
v___y_474_ = v___x_621_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 12:
{
lean_object* v_fvarId_627_; lean_object* v_n_628_; uint8_t v_check_629_; uint8_t v_persistent_630_; lean_object* v_objs_x3f_631_; lean_object* v_k_632_; size_t v___x_633_; size_t v___x_634_; uint8_t v___x_635_; 
v_fvarId_627_ = lean_ctor_get(v_drop_436_, 0);
v_n_628_ = lean_ctor_get(v_drop_436_, 1);
v_check_629_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*4);
v_persistent_630_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*4 + 1);
v_objs_x3f_631_ = lean_ctor_get(v_drop_436_, 2);
v_k_632_ = lean_ctor_get(v_drop_436_, 3);
v___x_633_ = lean_ptr_addr(v_k_632_);
v___x_634_ = lean_ptr_addr(v_k_491_);
v___x_635_ = lean_usize_dec_eq(v___x_633_, v___x_634_);
if (v___x_635_ == 0)
{
lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_642_; 
lean_inc(v_objs_x3f_631_);
lean_inc(v_n_628_);
lean_inc(v_fvarId_627_);
v_isSharedCheck_642_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_642_ == 0)
{
lean_object* v_unused_643_; lean_object* v_unused_644_; lean_object* v_unused_645_; lean_object* v_unused_646_; 
v_unused_643_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_643_);
v_unused_644_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_644_);
v_unused_645_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_645_);
v_unused_646_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_646_);
v___x_637_ = v_drop_436_;
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
else
{
lean_dec(v_drop_436_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_642_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_640_; 
lean_inc_ref(v_k_491_);
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 3, v_k_491_);
v___x_640_ = v___x_637_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_fvarId_627_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_n_628_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_objs_x3f_631_);
lean_ctor_set(v_reuseFailAlloc_641_, 3, v_k_491_);
lean_ctor_set_uint8(v_reuseFailAlloc_641_, sizeof(void*)*4, v_check_629_);
lean_ctor_set_uint8(v_reuseFailAlloc_641_, sizeof(void*)*4 + 1, v_persistent_630_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
v___y_474_ = v___x_640_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 14:
{
lean_object* v_results_647_; lean_object* v_fn_648_; lean_object* v_args_649_; lean_object* v_k_650_; size_t v___x_651_; size_t v___x_652_; uint8_t v___x_653_; 
v_results_647_ = lean_ctor_get(v_drop_436_, 0);
v_fn_648_ = lean_ctor_get(v_drop_436_, 1);
v_args_649_ = lean_ctor_get(v_drop_436_, 2);
v_k_650_ = lean_ctor_get(v_drop_436_, 3);
v___x_651_ = lean_ptr_addr(v_k_650_);
v___x_652_ = lean_ptr_addr(v_k_491_);
v___x_653_ = lean_usize_dec_eq(v___x_651_, v___x_652_);
if (v___x_653_ == 0)
{
lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_660_; 
lean_inc_ref(v_args_649_);
lean_inc(v_fn_648_);
lean_inc_ref(v_results_647_);
v_isSharedCheck_660_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_660_ == 0)
{
lean_object* v_unused_661_; lean_object* v_unused_662_; lean_object* v_unused_663_; lean_object* v_unused_664_; 
v_unused_661_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_661_);
v_unused_662_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_662_);
v_unused_663_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_663_);
v_unused_664_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_664_);
v___x_655_ = v_drop_436_;
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
else
{
lean_dec(v_drop_436_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_658_; 
lean_inc_ref(v_k_491_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 3, v_k_491_);
v___x_658_ = v___x_655_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_results_647_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v_fn_648_);
lean_ctor_set(v_reuseFailAlloc_659_, 2, v_args_649_);
lean_ctor_set(v_reuseFailAlloc_659_, 3, v_k_491_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
v___y_474_ = v___x_658_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
case 13:
{
lean_object* v_fvarId_665_; lean_object* v_k_666_; size_t v___x_667_; size_t v___x_668_; uint8_t v___x_669_; 
v_fvarId_665_ = lean_ctor_get(v_drop_436_, 0);
v_k_666_ = lean_ctor_get(v_drop_436_, 1);
v___x_667_ = lean_ptr_addr(v_k_666_);
v___x_668_ = lean_ptr_addr(v_k_491_);
v___x_669_ = lean_usize_dec_eq(v___x_667_, v___x_668_);
if (v___x_669_ == 0)
{
lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_676_; 
lean_inc(v_fvarId_665_);
v_isSharedCheck_676_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_676_ == 0)
{
lean_object* v_unused_677_; lean_object* v_unused_678_; 
v_unused_677_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_677_);
v_unused_678_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_678_);
v___x_671_ = v_drop_436_;
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
else
{
lean_dec(v_drop_436_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_674_; 
lean_inc_ref(v_k_491_);
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 1, v_k_491_);
v___x_674_ = v___x_671_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_fvarId_665_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_k_491_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
v___y_474_ = v___x_674_;
goto v___jp_473_;
}
}
}
else
{
v___y_474_ = v_drop_436_;
goto v___jp_473_;
}
}
default: 
{
lean_object* v___x_679_; lean_object* v___x_680_; 
lean_dec_ref(v_drop_436_);
v___x_679_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3);
v___x_680_ = l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0(v___x_679_);
v___y_474_ = v___x_680_;
goto v___jp_473_;
}
}
}
}
else
{
lean_object* v___x_704_; 
lean_del_object(v___x_466_);
lean_dec(v_var_464_);
lean_dec_ref_known(v_k_440_, 3);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_704_ = lean_box(0);
return v___x_704_;
}
}
else
{
lean_object* v___x_705_; 
lean_del_object(v___x_466_);
lean_dec(v_var_464_);
lean_dec_ref_known(v_k_440_, 3);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_705_ = lean_box(0);
return v___x_705_;
}
v___jp_473_:
{
size_t v___x_475_; size_t v___x_476_; uint8_t v___x_477_; 
v___x_475_ = lean_ptr_addr(v_k_472_);
v___x_476_ = lean_ptr_addr(v___y_474_);
v___x_477_ = lean_usize_dec_eq(v___x_475_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_484_; 
lean_inc(v_n_469_);
lean_inc(v_fvarId_468_);
v_isSharedCheck_484_ = !lean_is_exclusive(v_k_440_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; lean_object* v_unused_486_; lean_object* v_unused_487_; 
v_unused_485_ = lean_ctor_get(v_k_440_, 2);
lean_dec(v_unused_485_);
v_unused_486_ = lean_ctor_get(v_k_440_, 1);
lean_dec(v_unused_486_);
v_unused_487_ = lean_ctor_get(v_k_440_, 0);
lean_dec(v_unused_487_);
v___x_479_ = v_k_440_;
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
else
{
lean_dec(v_k_440_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v___x_482_; 
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 2, v___y_474_);
v___x_482_ = v___x_479_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v_fvarId_468_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v_n_469_);
lean_ctor_set(v_reuseFailAlloc_483_, 2, v___y_474_);
lean_ctor_set_uint8(v_reuseFailAlloc_483_, sizeof(void*)*3, v_check_470_);
lean_ctor_set_uint8(v_reuseFailAlloc_483_, sizeof(void*)*3 + 1, v_persistent_471_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
v___y_459_ = v___x_482_;
goto v___jp_458_;
}
}
}
else
{
lean_dec_ref(v___y_474_);
v___y_459_ = v_k_440_;
goto v___jp_458_;
}
}
}
}
else
{
lean_object* v___x_708_; 
lean_dec_ref_known(v_value_462_, 2);
lean_dec_ref(v_k_440_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_708_ = lean_box(0);
return v___x_708_;
}
}
case 14:
{
lean_del_object(v___x_442_);
if (lean_ptr_tag(v_k_440_) == 12)
{
lean_object* v_fvarId_709_; lean_object* v_fvarId_710_; lean_object* v_n_711_; uint8_t v_persistent_712_; lean_object* v_k_713_; lean_object* v___x_714_; uint8_t v___x_715_; 
v_fvarId_709_ = lean_ctor_get(v_value_462_, 0);
lean_inc(v_fvarId_709_);
lean_dec_ref_known(v_value_462_, 1);
v_fvarId_710_ = lean_ctor_get(v_k_440_, 0);
lean_inc(v_fvarId_710_);
v_n_711_ = lean_ctor_get(v_k_440_, 1);
lean_inc(v_n_711_);
v_persistent_712_ = lean_ctor_get_uint8(v_k_440_, sizeof(void*)*4 + 1);
v_k_713_ = lean_ctor_get(v_k_440_, 3);
lean_inc_ref(v_k_713_);
lean_dec_ref_known(v_k_440_, 4);
v___x_714_ = lean_unsigned_to_nat(1u);
v___x_715_ = lean_nat_dec_eq(v_n_711_, v___x_714_);
lean_dec(v_n_711_);
if (v___x_715_ == 0)
{
lean_object* v___x_716_; 
lean_dec_ref(v_k_713_);
lean_dec(v_fvarId_710_);
lean_dec(v_fvarId_709_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_716_ = lean_box(0);
return v___x_716_;
}
else
{
if (v_persistent_712_ == 0)
{
uint8_t v___x_717_; 
v___x_717_ = l_Lean_instBEqFVarId_beq(v_fvarId_709_, v_parent_437_);
lean_dec(v_fvarId_709_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; 
lean_dec_ref(v_k_713_);
lean_dec(v_fvarId_710_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_718_ = lean_box(0);
return v___x_718_;
}
else
{
uint8_t v___x_719_; 
v___x_719_ = l_Lean_instBEqFVarId_beq(v_fvarId_710_, v_parent_437_);
lean_dec(v_fvarId_710_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; 
lean_dec_ref(v_k_713_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_720_ = lean_box(0);
return v___x_720_;
}
else
{
switch(lean_ptr_tag(v_drop_436_))
{
case 0:
{
lean_object* v_decl_721_; lean_object* v_k_722_; size_t v___x_723_; size_t v___x_724_; uint8_t v___x_725_; 
v_decl_721_ = lean_ctor_get(v_drop_436_, 0);
v_k_722_ = lean_ctor_get(v_drop_436_, 1);
v___x_723_ = lean_ptr_addr(v_k_722_);
v___x_724_ = lean_ptr_addr(v_k_713_);
v___x_725_ = lean_usize_dec_eq(v___x_723_, v___x_724_);
if (v___x_725_ == 0)
{
lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_732_; 
lean_inc_ref(v_decl_721_);
v_isSharedCheck_732_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_732_ == 0)
{
lean_object* v_unused_733_; lean_object* v_unused_734_; 
v_unused_733_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_733_);
v_unused_734_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_734_);
v___x_727_ = v_drop_436_;
v_isShared_728_ = v_isSharedCheck_732_;
goto v_resetjp_726_;
}
else
{
lean_dec(v_drop_436_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_732_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
lean_object* v___x_730_; 
if (v_isShared_728_ == 0)
{
lean_ctor_set(v___x_727_, 1, v_k_713_);
v___x_730_ = v___x_727_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v_decl_721_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_k_713_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
v___y_455_ = v___x_730_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 1:
{
lean_object* v_decl_735_; lean_object* v_k_736_; size_t v___x_737_; size_t v___x_738_; uint8_t v___x_739_; 
v_decl_735_ = lean_ctor_get(v_drop_436_, 0);
v_k_736_ = lean_ctor_get(v_drop_436_, 1);
v___x_737_ = lean_ptr_addr(v_k_736_);
v___x_738_ = lean_ptr_addr(v_k_713_);
v___x_739_ = lean_usize_dec_eq(v___x_737_, v___x_738_);
if (v___x_739_ == 0)
{
lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_746_; 
lean_inc_ref(v_decl_735_);
v_isSharedCheck_746_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_746_ == 0)
{
lean_object* v_unused_747_; lean_object* v_unused_748_; 
v_unused_747_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_747_);
v_unused_748_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_748_);
v___x_741_ = v_drop_436_;
v_isShared_742_ = v_isSharedCheck_746_;
goto v_resetjp_740_;
}
else
{
lean_dec(v_drop_436_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_746_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___x_744_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v_k_713_);
v___x_744_ = v___x_741_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v_decl_735_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_k_713_);
v___x_744_ = v_reuseFailAlloc_745_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
v___y_455_ = v___x_744_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 2:
{
lean_object* v_decl_749_; lean_object* v_k_750_; size_t v___x_751_; size_t v___x_752_; uint8_t v___x_753_; 
v_decl_749_ = lean_ctor_get(v_drop_436_, 0);
v_k_750_ = lean_ctor_get(v_drop_436_, 1);
v___x_751_ = lean_ptr_addr(v_k_750_);
v___x_752_ = lean_ptr_addr(v_k_713_);
v___x_753_ = lean_usize_dec_eq(v___x_751_, v___x_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_760_; 
lean_inc_ref(v_decl_749_);
v_isSharedCheck_760_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_760_ == 0)
{
lean_object* v_unused_761_; lean_object* v_unused_762_; 
v_unused_761_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_761_);
v_unused_762_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_762_);
v___x_755_ = v_drop_436_;
v_isShared_756_ = v_isSharedCheck_760_;
goto v_resetjp_754_;
}
else
{
lean_dec(v_drop_436_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_760_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v___x_758_; 
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 1, v_k_713_);
v___x_758_ = v___x_755_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_decl_749_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_k_713_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
v___y_455_ = v___x_758_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 7:
{
lean_object* v_fvarId_763_; lean_object* v_i_764_; lean_object* v_y_765_; lean_object* v_k_766_; size_t v___x_767_; size_t v___x_768_; uint8_t v___x_769_; 
v_fvarId_763_ = lean_ctor_get(v_drop_436_, 0);
v_i_764_ = lean_ctor_get(v_drop_436_, 1);
v_y_765_ = lean_ctor_get(v_drop_436_, 2);
v_k_766_ = lean_ctor_get(v_drop_436_, 3);
v___x_767_ = lean_ptr_addr(v_k_766_);
v___x_768_ = lean_ptr_addr(v_k_713_);
v___x_769_ = lean_usize_dec_eq(v___x_767_, v___x_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_776_; 
lean_inc(v_y_765_);
lean_inc(v_i_764_);
lean_inc(v_fvarId_763_);
v_isSharedCheck_776_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_776_ == 0)
{
lean_object* v_unused_777_; lean_object* v_unused_778_; lean_object* v_unused_779_; lean_object* v_unused_780_; 
v_unused_777_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_777_);
v_unused_778_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_778_);
v_unused_779_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_779_);
v_unused_780_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_780_);
v___x_771_ = v_drop_436_;
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
else
{
lean_dec(v_drop_436_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_774_; 
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 3, v_k_713_);
v___x_774_ = v___x_771_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_fvarId_763_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_i_764_);
lean_ctor_set(v_reuseFailAlloc_775_, 2, v_y_765_);
lean_ctor_set(v_reuseFailAlloc_775_, 3, v_k_713_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
v___y_455_ = v___x_774_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 9:
{
lean_object* v_fvarId_781_; lean_object* v_i_782_; lean_object* v_offset_783_; lean_object* v_y_784_; lean_object* v_ty_785_; lean_object* v_k_786_; size_t v___x_787_; size_t v___x_788_; uint8_t v___x_789_; 
v_fvarId_781_ = lean_ctor_get(v_drop_436_, 0);
v_i_782_ = lean_ctor_get(v_drop_436_, 1);
v_offset_783_ = lean_ctor_get(v_drop_436_, 2);
v_y_784_ = lean_ctor_get(v_drop_436_, 3);
v_ty_785_ = lean_ctor_get(v_drop_436_, 4);
v_k_786_ = lean_ctor_get(v_drop_436_, 5);
v___x_787_ = lean_ptr_addr(v_k_786_);
v___x_788_ = lean_ptr_addr(v_k_713_);
v___x_789_ = lean_usize_dec_eq(v___x_787_, v___x_788_);
if (v___x_789_ == 0)
{
lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_796_; 
lean_inc_ref(v_ty_785_);
lean_inc(v_y_784_);
lean_inc(v_offset_783_);
lean_inc(v_i_782_);
lean_inc(v_fvarId_781_);
v_isSharedCheck_796_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_796_ == 0)
{
lean_object* v_unused_797_; lean_object* v_unused_798_; lean_object* v_unused_799_; lean_object* v_unused_800_; lean_object* v_unused_801_; lean_object* v_unused_802_; 
v_unused_797_ = lean_ctor_get(v_drop_436_, 5);
lean_dec(v_unused_797_);
v_unused_798_ = lean_ctor_get(v_drop_436_, 4);
lean_dec(v_unused_798_);
v_unused_799_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_799_);
v_unused_800_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_800_);
v_unused_801_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_801_);
v_unused_802_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_802_);
v___x_791_ = v_drop_436_;
v_isShared_792_ = v_isSharedCheck_796_;
goto v_resetjp_790_;
}
else
{
lean_dec(v_drop_436_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_796_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
lean_object* v___x_794_; 
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 5, v_k_713_);
v___x_794_ = v___x_791_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v_fvarId_781_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_i_782_);
lean_ctor_set(v_reuseFailAlloc_795_, 2, v_offset_783_);
lean_ctor_set(v_reuseFailAlloc_795_, 3, v_y_784_);
lean_ctor_set(v_reuseFailAlloc_795_, 4, v_ty_785_);
lean_ctor_set(v_reuseFailAlloc_795_, 5, v_k_713_);
v___x_794_ = v_reuseFailAlloc_795_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
v___y_455_ = v___x_794_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 8:
{
lean_object* v_fvarId_803_; lean_object* v_i_804_; lean_object* v_y_805_; lean_object* v_k_806_; size_t v___x_807_; size_t v___x_808_; uint8_t v___x_809_; 
v_fvarId_803_ = lean_ctor_get(v_drop_436_, 0);
v_i_804_ = lean_ctor_get(v_drop_436_, 1);
v_y_805_ = lean_ctor_get(v_drop_436_, 2);
v_k_806_ = lean_ctor_get(v_drop_436_, 3);
v___x_807_ = lean_ptr_addr(v_k_806_);
v___x_808_ = lean_ptr_addr(v_k_713_);
v___x_809_ = lean_usize_dec_eq(v___x_807_, v___x_808_);
if (v___x_809_ == 0)
{
lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_816_; 
lean_inc(v_y_805_);
lean_inc(v_i_804_);
lean_inc(v_fvarId_803_);
v_isSharedCheck_816_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_816_ == 0)
{
lean_object* v_unused_817_; lean_object* v_unused_818_; lean_object* v_unused_819_; lean_object* v_unused_820_; 
v_unused_817_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_817_);
v_unused_818_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_818_);
v_unused_819_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_819_);
v_unused_820_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_820_);
v___x_811_ = v_drop_436_;
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
else
{
lean_dec(v_drop_436_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_814_; 
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 3, v_k_713_);
v___x_814_ = v___x_811_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_fvarId_803_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v_i_804_);
lean_ctor_set(v_reuseFailAlloc_815_, 2, v_y_805_);
lean_ctor_set(v_reuseFailAlloc_815_, 3, v_k_713_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
v___y_455_ = v___x_814_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 10:
{
lean_object* v_fvarId_821_; lean_object* v_cidx_822_; lean_object* v_k_823_; size_t v___x_824_; size_t v___x_825_; uint8_t v___x_826_; 
v_fvarId_821_ = lean_ctor_get(v_drop_436_, 0);
v_cidx_822_ = lean_ctor_get(v_drop_436_, 1);
v_k_823_ = lean_ctor_get(v_drop_436_, 2);
v___x_824_ = lean_ptr_addr(v_k_823_);
v___x_825_ = lean_ptr_addr(v_k_713_);
v___x_826_ = lean_usize_dec_eq(v___x_824_, v___x_825_);
if (v___x_826_ == 0)
{
lean_object* v___x_828_; uint8_t v_isShared_829_; uint8_t v_isSharedCheck_833_; 
lean_inc(v_cidx_822_);
lean_inc(v_fvarId_821_);
v_isSharedCheck_833_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_833_ == 0)
{
lean_object* v_unused_834_; lean_object* v_unused_835_; lean_object* v_unused_836_; 
v_unused_834_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_834_);
v_unused_835_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_835_);
v_unused_836_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_836_);
v___x_828_ = v_drop_436_;
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
else
{
lean_dec(v_drop_436_);
v___x_828_ = lean_box(0);
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
v_resetjp_827_:
{
lean_object* v___x_831_; 
if (v_isShared_829_ == 0)
{
lean_ctor_set(v___x_828_, 2, v_k_713_);
v___x_831_ = v___x_828_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_fvarId_821_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v_cidx_822_);
lean_ctor_set(v_reuseFailAlloc_832_, 2, v_k_713_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
v___y_455_ = v___x_831_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 11:
{
lean_object* v_fvarId_837_; lean_object* v_n_838_; uint8_t v_check_839_; uint8_t v_persistent_840_; lean_object* v_k_841_; size_t v___x_842_; size_t v___x_843_; uint8_t v___x_844_; 
v_fvarId_837_ = lean_ctor_get(v_drop_436_, 0);
v_n_838_ = lean_ctor_get(v_drop_436_, 1);
v_check_839_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*3);
v_persistent_840_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*3 + 1);
v_k_841_ = lean_ctor_get(v_drop_436_, 2);
v___x_842_ = lean_ptr_addr(v_k_841_);
v___x_843_ = lean_ptr_addr(v_k_713_);
v___x_844_ = lean_usize_dec_eq(v___x_842_, v___x_843_);
if (v___x_844_ == 0)
{
lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_851_; 
lean_inc(v_n_838_);
lean_inc(v_fvarId_837_);
v_isSharedCheck_851_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_851_ == 0)
{
lean_object* v_unused_852_; lean_object* v_unused_853_; lean_object* v_unused_854_; 
v_unused_852_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_852_);
v_unused_853_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_853_);
v_unused_854_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_854_);
v___x_846_ = v_drop_436_;
v_isShared_847_ = v_isSharedCheck_851_;
goto v_resetjp_845_;
}
else
{
lean_dec(v_drop_436_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_851_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v___x_849_; 
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 2, v_k_713_);
v___x_849_ = v___x_846_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_fvarId_837_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v_n_838_);
lean_ctor_set(v_reuseFailAlloc_850_, 2, v_k_713_);
lean_ctor_set_uint8(v_reuseFailAlloc_850_, sizeof(void*)*3, v_check_839_);
lean_ctor_set_uint8(v_reuseFailAlloc_850_, sizeof(void*)*3 + 1, v_persistent_840_);
v___x_849_ = v_reuseFailAlloc_850_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
v___y_455_ = v___x_849_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 12:
{
lean_object* v_fvarId_855_; lean_object* v_n_856_; uint8_t v_check_857_; uint8_t v_persistent_858_; lean_object* v_objs_x3f_859_; lean_object* v_k_860_; size_t v___x_861_; size_t v___x_862_; uint8_t v___x_863_; 
v_fvarId_855_ = lean_ctor_get(v_drop_436_, 0);
v_n_856_ = lean_ctor_get(v_drop_436_, 1);
v_check_857_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*4);
v_persistent_858_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*4 + 1);
v_objs_x3f_859_ = lean_ctor_get(v_drop_436_, 2);
v_k_860_ = lean_ctor_get(v_drop_436_, 3);
v___x_861_ = lean_ptr_addr(v_k_860_);
v___x_862_ = lean_ptr_addr(v_k_713_);
v___x_863_ = lean_usize_dec_eq(v___x_861_, v___x_862_);
if (v___x_863_ == 0)
{
lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_870_; 
lean_inc(v_objs_x3f_859_);
lean_inc(v_n_856_);
lean_inc(v_fvarId_855_);
v_isSharedCheck_870_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_870_ == 0)
{
lean_object* v_unused_871_; lean_object* v_unused_872_; lean_object* v_unused_873_; lean_object* v_unused_874_; 
v_unused_871_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_871_);
v_unused_872_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_872_);
v_unused_873_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_873_);
v_unused_874_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_874_);
v___x_865_ = v_drop_436_;
v_isShared_866_ = v_isSharedCheck_870_;
goto v_resetjp_864_;
}
else
{
lean_dec(v_drop_436_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_870_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v___x_868_; 
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 3, v_k_713_);
v___x_868_ = v___x_865_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_fvarId_855_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_n_856_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v_objs_x3f_859_);
lean_ctor_set(v_reuseFailAlloc_869_, 3, v_k_713_);
lean_ctor_set_uint8(v_reuseFailAlloc_869_, sizeof(void*)*4, v_check_857_);
lean_ctor_set_uint8(v_reuseFailAlloc_869_, sizeof(void*)*4 + 1, v_persistent_858_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
v___y_455_ = v___x_868_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 14:
{
lean_object* v_results_875_; lean_object* v_fn_876_; lean_object* v_args_877_; lean_object* v_k_878_; size_t v___x_879_; size_t v___x_880_; uint8_t v___x_881_; 
v_results_875_ = lean_ctor_get(v_drop_436_, 0);
v_fn_876_ = lean_ctor_get(v_drop_436_, 1);
v_args_877_ = lean_ctor_get(v_drop_436_, 2);
v_k_878_ = lean_ctor_get(v_drop_436_, 3);
v___x_879_ = lean_ptr_addr(v_k_878_);
v___x_880_ = lean_ptr_addr(v_k_713_);
v___x_881_ = lean_usize_dec_eq(v___x_879_, v___x_880_);
if (v___x_881_ == 0)
{
lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_888_; 
lean_inc_ref(v_args_877_);
lean_inc(v_fn_876_);
lean_inc_ref(v_results_875_);
v_isSharedCheck_888_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; lean_object* v_unused_890_; lean_object* v_unused_891_; lean_object* v_unused_892_; 
v_unused_889_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_889_);
v_unused_890_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_890_);
v_unused_891_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_891_);
v_unused_892_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_892_);
v___x_883_ = v_drop_436_;
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
else
{
lean_dec(v_drop_436_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_886_; 
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 3, v_k_713_);
v___x_886_ = v___x_883_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_results_875_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v_fn_876_);
lean_ctor_set(v_reuseFailAlloc_887_, 2, v_args_877_);
lean_ctor_set(v_reuseFailAlloc_887_, 3, v_k_713_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
v___y_455_ = v___x_886_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
case 13:
{
lean_object* v_fvarId_893_; lean_object* v_k_894_; size_t v___x_895_; size_t v___x_896_; uint8_t v___x_897_; 
v_fvarId_893_ = lean_ctor_get(v_drop_436_, 0);
v_k_894_ = lean_ctor_get(v_drop_436_, 1);
v___x_895_ = lean_ptr_addr(v_k_894_);
v___x_896_ = lean_ptr_addr(v_k_713_);
v___x_897_ = lean_usize_dec_eq(v___x_895_, v___x_896_);
if (v___x_897_ == 0)
{
lean_object* v___x_899_; uint8_t v_isShared_900_; uint8_t v_isSharedCheck_904_; 
lean_inc(v_fvarId_893_);
v_isSharedCheck_904_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_904_ == 0)
{
lean_object* v_unused_905_; lean_object* v_unused_906_; 
v_unused_905_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_905_);
v_unused_906_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_906_);
v___x_899_ = v_drop_436_;
v_isShared_900_ = v_isSharedCheck_904_;
goto v_resetjp_898_;
}
else
{
lean_dec(v_drop_436_);
v___x_899_ = lean_box(0);
v_isShared_900_ = v_isSharedCheck_904_;
goto v_resetjp_898_;
}
v_resetjp_898_:
{
lean_object* v___x_902_; 
if (v_isShared_900_ == 0)
{
lean_ctor_set(v___x_899_, 1, v_k_713_);
v___x_902_ = v___x_899_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v_fvarId_893_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v_k_713_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
v___y_455_ = v___x_902_;
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref(v_k_713_);
v___y_455_ = v_drop_436_;
goto v___jp_454_;
}
}
default: 
{
lean_object* v___x_907_; lean_object* v___x_908_; 
lean_dec_ref(v_k_713_);
lean_dec_ref(v_drop_436_);
v___x_907_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3);
v___x_908_ = l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0(v___x_907_);
v___y_455_ = v___x_908_;
goto v___jp_454_;
}
}
}
}
}
else
{
lean_object* v___x_909_; 
lean_dec_ref(v_k_713_);
lean_dec(v_fvarId_710_);
lean_dec(v_fvarId_709_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_909_ = lean_box(0);
return v___x_909_;
}
}
}
else
{
lean_object* v___x_910_; 
lean_dec_ref_known(v_value_462_, 1);
lean_dec_ref(v_k_440_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_910_ = lean_box(0);
return v___x_910_;
}
}
case 7:
{
lean_del_object(v___x_442_);
if (lean_ptr_tag(v_k_440_) == 12)
{
lean_object* v_var_911_; lean_object* v_fvarId_912_; lean_object* v_n_913_; uint8_t v_persistent_914_; lean_object* v_k_915_; lean_object* v___x_916_; uint8_t v___x_917_; 
v_var_911_ = lean_ctor_get(v_value_462_, 1);
lean_inc(v_var_911_);
lean_dec_ref_known(v_value_462_, 2);
v_fvarId_912_ = lean_ctor_get(v_k_440_, 0);
lean_inc(v_fvarId_912_);
v_n_913_ = lean_ctor_get(v_k_440_, 1);
lean_inc(v_n_913_);
v_persistent_914_ = lean_ctor_get_uint8(v_k_440_, sizeof(void*)*4 + 1);
v_k_915_ = lean_ctor_get(v_k_440_, 3);
lean_inc_ref(v_k_915_);
lean_dec_ref_known(v_k_440_, 4);
v___x_916_ = lean_unsigned_to_nat(1u);
v___x_917_ = lean_nat_dec_eq(v_n_913_, v___x_916_);
lean_dec(v_n_913_);
if (v___x_917_ == 0)
{
lean_object* v___x_918_; 
lean_dec_ref(v_k_915_);
lean_dec(v_fvarId_912_);
lean_dec(v_var_911_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_918_ = lean_box(0);
return v___x_918_;
}
else
{
if (v_persistent_914_ == 0)
{
uint8_t v___x_919_; 
v___x_919_ = l_Lean_instBEqFVarId_beq(v_var_911_, v_parent_437_);
lean_dec(v_var_911_);
if (v___x_919_ == 0)
{
lean_object* v___x_920_; 
lean_dec_ref(v_k_915_);
lean_dec(v_fvarId_912_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_920_ = lean_box(0);
return v___x_920_;
}
else
{
uint8_t v___x_921_; 
v___x_921_ = l_Lean_instBEqFVarId_beq(v_fvarId_912_, v_parent_437_);
lean_dec(v_fvarId_912_);
if (v___x_921_ == 0)
{
lean_object* v___x_922_; 
lean_dec_ref(v_k_915_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_922_ = lean_box(0);
return v___x_922_;
}
else
{
switch(lean_ptr_tag(v_drop_436_))
{
case 0:
{
lean_object* v_decl_923_; lean_object* v_k_924_; size_t v___x_925_; size_t v___x_926_; uint8_t v___x_927_; 
v_decl_923_ = lean_ctor_get(v_drop_436_, 0);
v_k_924_ = lean_ctor_get(v_drop_436_, 1);
v___x_925_ = lean_ptr_addr(v_k_924_);
v___x_926_ = lean_ptr_addr(v_k_915_);
v___x_927_ = lean_usize_dec_eq(v___x_925_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_934_; 
lean_inc_ref(v_decl_923_);
v_isSharedCheck_934_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_934_ == 0)
{
lean_object* v_unused_935_; lean_object* v_unused_936_; 
v_unused_935_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_935_);
v_unused_936_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_936_);
v___x_929_ = v_drop_436_;
v_isShared_930_ = v_isSharedCheck_934_;
goto v_resetjp_928_;
}
else
{
lean_dec(v_drop_436_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_934_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
lean_object* v___x_932_; 
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 1, v_k_915_);
v___x_932_ = v___x_929_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_decl_923_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_k_915_);
v___x_932_ = v_reuseFailAlloc_933_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
v___y_451_ = v___x_932_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 1:
{
lean_object* v_decl_937_; lean_object* v_k_938_; size_t v___x_939_; size_t v___x_940_; uint8_t v___x_941_; 
v_decl_937_ = lean_ctor_get(v_drop_436_, 0);
v_k_938_ = lean_ctor_get(v_drop_436_, 1);
v___x_939_ = lean_ptr_addr(v_k_938_);
v___x_940_ = lean_ptr_addr(v_k_915_);
v___x_941_ = lean_usize_dec_eq(v___x_939_, v___x_940_);
if (v___x_941_ == 0)
{
lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_948_; 
lean_inc_ref(v_decl_937_);
v_isSharedCheck_948_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_948_ == 0)
{
lean_object* v_unused_949_; lean_object* v_unused_950_; 
v_unused_949_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_949_);
v_unused_950_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_950_);
v___x_943_ = v_drop_436_;
v_isShared_944_ = v_isSharedCheck_948_;
goto v_resetjp_942_;
}
else
{
lean_dec(v_drop_436_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_948_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_946_; 
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 1, v_k_915_);
v___x_946_ = v___x_943_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v_decl_937_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_k_915_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
v___y_451_ = v___x_946_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 2:
{
lean_object* v_decl_951_; lean_object* v_k_952_; size_t v___x_953_; size_t v___x_954_; uint8_t v___x_955_; 
v_decl_951_ = lean_ctor_get(v_drop_436_, 0);
v_k_952_ = lean_ctor_get(v_drop_436_, 1);
v___x_953_ = lean_ptr_addr(v_k_952_);
v___x_954_ = lean_ptr_addr(v_k_915_);
v___x_955_ = lean_usize_dec_eq(v___x_953_, v___x_954_);
if (v___x_955_ == 0)
{
lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_962_; 
lean_inc_ref(v_decl_951_);
v_isSharedCheck_962_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_962_ == 0)
{
lean_object* v_unused_963_; lean_object* v_unused_964_; 
v_unused_963_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_963_);
v_unused_964_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_964_);
v___x_957_ = v_drop_436_;
v_isShared_958_ = v_isSharedCheck_962_;
goto v_resetjp_956_;
}
else
{
lean_dec(v_drop_436_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_962_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_960_; 
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 1, v_k_915_);
v___x_960_ = v___x_957_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_decl_951_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v_k_915_);
v___x_960_ = v_reuseFailAlloc_961_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
v___y_451_ = v___x_960_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 7:
{
lean_object* v_fvarId_965_; lean_object* v_i_966_; lean_object* v_y_967_; lean_object* v_k_968_; size_t v___x_969_; size_t v___x_970_; uint8_t v___x_971_; 
v_fvarId_965_ = lean_ctor_get(v_drop_436_, 0);
v_i_966_ = lean_ctor_get(v_drop_436_, 1);
v_y_967_ = lean_ctor_get(v_drop_436_, 2);
v_k_968_ = lean_ctor_get(v_drop_436_, 3);
v___x_969_ = lean_ptr_addr(v_k_968_);
v___x_970_ = lean_ptr_addr(v_k_915_);
v___x_971_ = lean_usize_dec_eq(v___x_969_, v___x_970_);
if (v___x_971_ == 0)
{
lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_978_; 
lean_inc(v_y_967_);
lean_inc(v_i_966_);
lean_inc(v_fvarId_965_);
v_isSharedCheck_978_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_978_ == 0)
{
lean_object* v_unused_979_; lean_object* v_unused_980_; lean_object* v_unused_981_; lean_object* v_unused_982_; 
v_unused_979_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_979_);
v_unused_980_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_980_);
v_unused_981_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_981_);
v_unused_982_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_982_);
v___x_973_ = v_drop_436_;
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
else
{
lean_dec(v_drop_436_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v___x_976_; 
if (v_isShared_974_ == 0)
{
lean_ctor_set(v___x_973_, 3, v_k_915_);
v___x_976_ = v___x_973_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_fvarId_965_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_i_966_);
lean_ctor_set(v_reuseFailAlloc_977_, 2, v_y_967_);
lean_ctor_set(v_reuseFailAlloc_977_, 3, v_k_915_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
v___y_451_ = v___x_976_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 9:
{
lean_object* v_fvarId_983_; lean_object* v_i_984_; lean_object* v_offset_985_; lean_object* v_y_986_; lean_object* v_ty_987_; lean_object* v_k_988_; size_t v___x_989_; size_t v___x_990_; uint8_t v___x_991_; 
v_fvarId_983_ = lean_ctor_get(v_drop_436_, 0);
v_i_984_ = lean_ctor_get(v_drop_436_, 1);
v_offset_985_ = lean_ctor_get(v_drop_436_, 2);
v_y_986_ = lean_ctor_get(v_drop_436_, 3);
v_ty_987_ = lean_ctor_get(v_drop_436_, 4);
v_k_988_ = lean_ctor_get(v_drop_436_, 5);
v___x_989_ = lean_ptr_addr(v_k_988_);
v___x_990_ = lean_ptr_addr(v_k_915_);
v___x_991_ = lean_usize_dec_eq(v___x_989_, v___x_990_);
if (v___x_991_ == 0)
{
lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_998_; 
lean_inc_ref(v_ty_987_);
lean_inc(v_y_986_);
lean_inc(v_offset_985_);
lean_inc(v_i_984_);
lean_inc(v_fvarId_983_);
v_isSharedCheck_998_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_998_ == 0)
{
lean_object* v_unused_999_; lean_object* v_unused_1000_; lean_object* v_unused_1001_; lean_object* v_unused_1002_; lean_object* v_unused_1003_; lean_object* v_unused_1004_; 
v_unused_999_ = lean_ctor_get(v_drop_436_, 5);
lean_dec(v_unused_999_);
v_unused_1000_ = lean_ctor_get(v_drop_436_, 4);
lean_dec(v_unused_1000_);
v_unused_1001_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1001_);
v_unused_1002_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1002_);
v_unused_1003_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1003_);
v_unused_1004_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1004_);
v___x_993_ = v_drop_436_;
v_isShared_994_ = v_isSharedCheck_998_;
goto v_resetjp_992_;
}
else
{
lean_dec(v_drop_436_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_998_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_996_; 
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 5, v_k_915_);
v___x_996_ = v___x_993_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v_fvarId_983_);
lean_ctor_set(v_reuseFailAlloc_997_, 1, v_i_984_);
lean_ctor_set(v_reuseFailAlloc_997_, 2, v_offset_985_);
lean_ctor_set(v_reuseFailAlloc_997_, 3, v_y_986_);
lean_ctor_set(v_reuseFailAlloc_997_, 4, v_ty_987_);
lean_ctor_set(v_reuseFailAlloc_997_, 5, v_k_915_);
v___x_996_ = v_reuseFailAlloc_997_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
v___y_451_ = v___x_996_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 8:
{
lean_object* v_fvarId_1005_; lean_object* v_i_1006_; lean_object* v_y_1007_; lean_object* v_k_1008_; size_t v___x_1009_; size_t v___x_1010_; uint8_t v___x_1011_; 
v_fvarId_1005_ = lean_ctor_get(v_drop_436_, 0);
v_i_1006_ = lean_ctor_get(v_drop_436_, 1);
v_y_1007_ = lean_ctor_get(v_drop_436_, 2);
v_k_1008_ = lean_ctor_get(v_drop_436_, 3);
v___x_1009_ = lean_ptr_addr(v_k_1008_);
v___x_1010_ = lean_ptr_addr(v_k_915_);
v___x_1011_ = lean_usize_dec_eq(v___x_1009_, v___x_1010_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1018_; 
lean_inc(v_y_1007_);
lean_inc(v_i_1006_);
lean_inc(v_fvarId_1005_);
v_isSharedCheck_1018_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1018_ == 0)
{
lean_object* v_unused_1019_; lean_object* v_unused_1020_; lean_object* v_unused_1021_; lean_object* v_unused_1022_; 
v_unused_1019_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1019_);
v_unused_1020_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1020_);
v_unused_1021_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1021_);
v_unused_1022_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1022_);
v___x_1013_ = v_drop_436_;
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
else
{
lean_dec(v_drop_436_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1016_; 
if (v_isShared_1014_ == 0)
{
lean_ctor_set(v___x_1013_, 3, v_k_915_);
v___x_1016_ = v___x_1013_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_fvarId_1005_);
lean_ctor_set(v_reuseFailAlloc_1017_, 1, v_i_1006_);
lean_ctor_set(v_reuseFailAlloc_1017_, 2, v_y_1007_);
lean_ctor_set(v_reuseFailAlloc_1017_, 3, v_k_915_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
v___y_451_ = v___x_1016_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 10:
{
lean_object* v_fvarId_1023_; lean_object* v_cidx_1024_; lean_object* v_k_1025_; size_t v___x_1026_; size_t v___x_1027_; uint8_t v___x_1028_; 
v_fvarId_1023_ = lean_ctor_get(v_drop_436_, 0);
v_cidx_1024_ = lean_ctor_get(v_drop_436_, 1);
v_k_1025_ = lean_ctor_get(v_drop_436_, 2);
v___x_1026_ = lean_ptr_addr(v_k_1025_);
v___x_1027_ = lean_ptr_addr(v_k_915_);
v___x_1028_ = lean_usize_dec_eq(v___x_1026_, v___x_1027_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1035_; 
lean_inc(v_cidx_1024_);
lean_inc(v_fvarId_1023_);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1035_ == 0)
{
lean_object* v_unused_1036_; lean_object* v_unused_1037_; lean_object* v_unused_1038_; 
v_unused_1036_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1036_);
v_unused_1037_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1037_);
v_unused_1038_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1038_);
v___x_1030_ = v_drop_436_;
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
else
{
lean_dec(v_drop_436_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1033_; 
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 2, v_k_915_);
v___x_1033_ = v___x_1030_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v_fvarId_1023_);
lean_ctor_set(v_reuseFailAlloc_1034_, 1, v_cidx_1024_);
lean_ctor_set(v_reuseFailAlloc_1034_, 2, v_k_915_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
v___y_451_ = v___x_1033_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 11:
{
lean_object* v_fvarId_1039_; lean_object* v_n_1040_; uint8_t v_check_1041_; uint8_t v_persistent_1042_; lean_object* v_k_1043_; size_t v___x_1044_; size_t v___x_1045_; uint8_t v___x_1046_; 
v_fvarId_1039_ = lean_ctor_get(v_drop_436_, 0);
v_n_1040_ = lean_ctor_get(v_drop_436_, 1);
v_check_1041_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*3);
v_persistent_1042_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*3 + 1);
v_k_1043_ = lean_ctor_get(v_drop_436_, 2);
v___x_1044_ = lean_ptr_addr(v_k_1043_);
v___x_1045_ = lean_ptr_addr(v_k_915_);
v___x_1046_ = lean_usize_dec_eq(v___x_1044_, v___x_1045_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1053_; 
lean_inc(v_n_1040_);
lean_inc(v_fvarId_1039_);
v_isSharedCheck_1053_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1053_ == 0)
{
lean_object* v_unused_1054_; lean_object* v_unused_1055_; lean_object* v_unused_1056_; 
v_unused_1054_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1054_);
v_unused_1055_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1055_);
v_unused_1056_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1056_);
v___x_1048_ = v_drop_436_;
v_isShared_1049_ = v_isSharedCheck_1053_;
goto v_resetjp_1047_;
}
else
{
lean_dec(v_drop_436_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1053_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1051_; 
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 2, v_k_915_);
v___x_1051_ = v___x_1048_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v_fvarId_1039_);
lean_ctor_set(v_reuseFailAlloc_1052_, 1, v_n_1040_);
lean_ctor_set(v_reuseFailAlloc_1052_, 2, v_k_915_);
lean_ctor_set_uint8(v_reuseFailAlloc_1052_, sizeof(void*)*3, v_check_1041_);
lean_ctor_set_uint8(v_reuseFailAlloc_1052_, sizeof(void*)*3 + 1, v_persistent_1042_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
v___y_451_ = v___x_1051_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 12:
{
lean_object* v_fvarId_1057_; lean_object* v_n_1058_; uint8_t v_check_1059_; uint8_t v_persistent_1060_; lean_object* v_objs_x3f_1061_; lean_object* v_k_1062_; size_t v___x_1063_; size_t v___x_1064_; uint8_t v___x_1065_; 
v_fvarId_1057_ = lean_ctor_get(v_drop_436_, 0);
v_n_1058_ = lean_ctor_get(v_drop_436_, 1);
v_check_1059_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*4);
v_persistent_1060_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*4 + 1);
v_objs_x3f_1061_ = lean_ctor_get(v_drop_436_, 2);
v_k_1062_ = lean_ctor_get(v_drop_436_, 3);
v___x_1063_ = lean_ptr_addr(v_k_1062_);
v___x_1064_ = lean_ptr_addr(v_k_915_);
v___x_1065_ = lean_usize_dec_eq(v___x_1063_, v___x_1064_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1072_; 
lean_inc(v_objs_x3f_1061_);
lean_inc(v_n_1058_);
lean_inc(v_fvarId_1057_);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; lean_object* v_unused_1074_; lean_object* v_unused_1075_; lean_object* v_unused_1076_; 
v_unused_1073_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1073_);
v_unused_1074_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1074_);
v_unused_1075_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1075_);
v_unused_1076_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1076_);
v___x_1067_ = v_drop_436_;
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
else
{
lean_dec(v_drop_436_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1070_; 
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 3, v_k_915_);
v___x_1070_ = v___x_1067_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_fvarId_1057_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v_n_1058_);
lean_ctor_set(v_reuseFailAlloc_1071_, 2, v_objs_x3f_1061_);
lean_ctor_set(v_reuseFailAlloc_1071_, 3, v_k_915_);
lean_ctor_set_uint8(v_reuseFailAlloc_1071_, sizeof(void*)*4, v_check_1059_);
lean_ctor_set_uint8(v_reuseFailAlloc_1071_, sizeof(void*)*4 + 1, v_persistent_1060_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
v___y_451_ = v___x_1070_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 14:
{
lean_object* v_results_1077_; lean_object* v_fn_1078_; lean_object* v_args_1079_; lean_object* v_k_1080_; size_t v___x_1081_; size_t v___x_1082_; uint8_t v___x_1083_; 
v_results_1077_ = lean_ctor_get(v_drop_436_, 0);
v_fn_1078_ = lean_ctor_get(v_drop_436_, 1);
v_args_1079_ = lean_ctor_get(v_drop_436_, 2);
v_k_1080_ = lean_ctor_get(v_drop_436_, 3);
v___x_1081_ = lean_ptr_addr(v_k_1080_);
v___x_1082_ = lean_ptr_addr(v_k_915_);
v___x_1083_ = lean_usize_dec_eq(v___x_1081_, v___x_1082_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1090_; 
lean_inc_ref(v_args_1079_);
lean_inc(v_fn_1078_);
lean_inc_ref(v_results_1077_);
v_isSharedCheck_1090_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1090_ == 0)
{
lean_object* v_unused_1091_; lean_object* v_unused_1092_; lean_object* v_unused_1093_; lean_object* v_unused_1094_; 
v_unused_1091_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1091_);
v_unused_1092_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1092_);
v_unused_1093_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1093_);
v_unused_1094_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1094_);
v___x_1085_ = v_drop_436_;
v_isShared_1086_ = v_isSharedCheck_1090_;
goto v_resetjp_1084_;
}
else
{
lean_dec(v_drop_436_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1090_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___x_1088_; 
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 3, v_k_915_);
v___x_1088_ = v___x_1085_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v_results_1077_);
lean_ctor_set(v_reuseFailAlloc_1089_, 1, v_fn_1078_);
lean_ctor_set(v_reuseFailAlloc_1089_, 2, v_args_1079_);
lean_ctor_set(v_reuseFailAlloc_1089_, 3, v_k_915_);
v___x_1088_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
v___y_451_ = v___x_1088_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
case 13:
{
lean_object* v_fvarId_1095_; lean_object* v_k_1096_; size_t v___x_1097_; size_t v___x_1098_; uint8_t v___x_1099_; 
v_fvarId_1095_ = lean_ctor_get(v_drop_436_, 0);
v_k_1096_ = lean_ctor_get(v_drop_436_, 1);
v___x_1097_ = lean_ptr_addr(v_k_1096_);
v___x_1098_ = lean_ptr_addr(v_k_915_);
v___x_1099_ = lean_usize_dec_eq(v___x_1097_, v___x_1098_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1106_; 
lean_inc(v_fvarId_1095_);
v_isSharedCheck_1106_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1106_ == 0)
{
lean_object* v_unused_1107_; lean_object* v_unused_1108_; 
v_unused_1107_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1107_);
v_unused_1108_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1108_);
v___x_1101_ = v_drop_436_;
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
else
{
lean_dec(v_drop_436_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1104_; 
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 1, v_k_915_);
v___x_1104_ = v___x_1101_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_fvarId_1095_);
lean_ctor_set(v_reuseFailAlloc_1105_, 1, v_k_915_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
v___y_451_ = v___x_1104_;
goto v___jp_450_;
}
}
}
else
{
lean_dec_ref(v_k_915_);
v___y_451_ = v_drop_436_;
goto v___jp_450_;
}
}
default: 
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
lean_dec_ref(v_k_915_);
lean_dec_ref(v_drop_436_);
v___x_1109_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3);
v___x_1110_ = l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0(v___x_1109_);
v___y_451_ = v___x_1110_;
goto v___jp_450_;
}
}
}
}
}
else
{
lean_object* v___x_1111_; 
lean_dec_ref(v_k_915_);
lean_dec(v_fvarId_912_);
lean_dec(v_var_911_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_1111_ = lean_box(0);
return v___x_1111_;
}
}
}
else
{
lean_object* v___x_1112_; 
lean_dec_ref_known(v_value_462_, 2);
lean_dec_ref(v_k_440_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_1112_ = lean_box(0);
return v___x_1112_;
}
}
case 8:
{
if (lean_ptr_tag(v_k_440_) == 12)
{
lean_object* v_var_1113_; lean_object* v_fvarId_1114_; lean_object* v_n_1115_; uint8_t v_persistent_1116_; lean_object* v_k_1117_; lean_object* v___x_1118_; uint8_t v___x_1119_; 
v_var_1113_ = lean_ctor_get(v_value_462_, 2);
lean_inc(v_var_1113_);
lean_dec_ref_known(v_value_462_, 3);
v_fvarId_1114_ = lean_ctor_get(v_k_440_, 0);
lean_inc(v_fvarId_1114_);
v_n_1115_ = lean_ctor_get(v_k_440_, 1);
lean_inc(v_n_1115_);
v_persistent_1116_ = lean_ctor_get_uint8(v_k_440_, sizeof(void*)*4 + 1);
v_k_1117_ = lean_ctor_get(v_k_440_, 3);
lean_inc_ref(v_k_1117_);
lean_dec_ref_known(v_k_440_, 4);
v___x_1118_ = lean_unsigned_to_nat(1u);
v___x_1119_ = lean_nat_dec_eq(v_n_1115_, v___x_1118_);
lean_dec(v_n_1115_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; 
lean_dec_ref(v_k_1117_);
lean_dec(v_fvarId_1114_);
lean_dec(v_var_1113_);
lean_del_object(v___x_442_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_1120_ = lean_box(0);
return v___x_1120_;
}
else
{
if (v_persistent_1116_ == 0)
{
uint8_t v___x_1121_; 
v___x_1121_ = l_Lean_instBEqFVarId_beq(v_var_1113_, v_parent_437_);
lean_dec(v_var_1113_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1122_; 
lean_dec_ref(v_k_1117_);
lean_dec(v_fvarId_1114_);
lean_del_object(v___x_442_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_1122_ = lean_box(0);
return v___x_1122_;
}
else
{
uint8_t v___x_1123_; 
v___x_1123_ = l_Lean_instBEqFVarId_beq(v_fvarId_1114_, v_parent_437_);
lean_dec(v_fvarId_1114_);
if (v___x_1123_ == 0)
{
lean_object* v___x_1124_; 
lean_dec_ref(v_k_1117_);
lean_del_object(v___x_442_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_1124_ = lean_box(0);
return v___x_1124_;
}
else
{
switch(lean_ptr_tag(v_drop_436_))
{
case 0:
{
lean_object* v_decl_1125_; lean_object* v_k_1126_; size_t v___x_1127_; size_t v___x_1128_; uint8_t v___x_1129_; 
v_decl_1125_ = lean_ctor_get(v_drop_436_, 0);
v_k_1126_ = lean_ctor_get(v_drop_436_, 1);
v___x_1127_ = lean_ptr_addr(v_k_1126_);
v___x_1128_ = lean_ptr_addr(v_k_1117_);
v___x_1129_ = lean_usize_dec_eq(v___x_1127_, v___x_1128_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1136_; 
lean_inc_ref(v_decl_1125_);
v_isSharedCheck_1136_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1136_ == 0)
{
lean_object* v_unused_1137_; lean_object* v_unused_1138_; 
v_unused_1137_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1137_);
v_unused_1138_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1138_);
v___x_1131_ = v_drop_436_;
v_isShared_1132_ = v_isSharedCheck_1136_;
goto v_resetjp_1130_;
}
else
{
lean_dec(v_drop_436_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1136_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___x_1134_; 
if (v_isShared_1132_ == 0)
{
lean_ctor_set(v___x_1131_, 1, v_k_1117_);
v___x_1134_ = v___x_1131_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_decl_1125_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v_k_1117_);
v___x_1134_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
v___y_445_ = v___x_1134_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 1:
{
lean_object* v_decl_1139_; lean_object* v_k_1140_; size_t v___x_1141_; size_t v___x_1142_; uint8_t v___x_1143_; 
v_decl_1139_ = lean_ctor_get(v_drop_436_, 0);
v_k_1140_ = lean_ctor_get(v_drop_436_, 1);
v___x_1141_ = lean_ptr_addr(v_k_1140_);
v___x_1142_ = lean_ptr_addr(v_k_1117_);
v___x_1143_ = lean_usize_dec_eq(v___x_1141_, v___x_1142_);
if (v___x_1143_ == 0)
{
lean_object* v___x_1145_; uint8_t v_isShared_1146_; uint8_t v_isSharedCheck_1150_; 
lean_inc_ref(v_decl_1139_);
v_isSharedCheck_1150_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1150_ == 0)
{
lean_object* v_unused_1151_; lean_object* v_unused_1152_; 
v_unused_1151_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1151_);
v_unused_1152_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1152_);
v___x_1145_ = v_drop_436_;
v_isShared_1146_ = v_isSharedCheck_1150_;
goto v_resetjp_1144_;
}
else
{
lean_dec(v_drop_436_);
v___x_1145_ = lean_box(0);
v_isShared_1146_ = v_isSharedCheck_1150_;
goto v_resetjp_1144_;
}
v_resetjp_1144_:
{
lean_object* v___x_1148_; 
if (v_isShared_1146_ == 0)
{
lean_ctor_set(v___x_1145_, 1, v_k_1117_);
v___x_1148_ = v___x_1145_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v_decl_1139_);
lean_ctor_set(v_reuseFailAlloc_1149_, 1, v_k_1117_);
v___x_1148_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
v___y_445_ = v___x_1148_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 2:
{
lean_object* v_decl_1153_; lean_object* v_k_1154_; size_t v___x_1155_; size_t v___x_1156_; uint8_t v___x_1157_; 
v_decl_1153_ = lean_ctor_get(v_drop_436_, 0);
v_k_1154_ = lean_ctor_get(v_drop_436_, 1);
v___x_1155_ = lean_ptr_addr(v_k_1154_);
v___x_1156_ = lean_ptr_addr(v_k_1117_);
v___x_1157_ = lean_usize_dec_eq(v___x_1155_, v___x_1156_);
if (v___x_1157_ == 0)
{
lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1164_; 
lean_inc_ref(v_decl_1153_);
v_isSharedCheck_1164_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1164_ == 0)
{
lean_object* v_unused_1165_; lean_object* v_unused_1166_; 
v_unused_1165_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1165_);
v_unused_1166_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1166_);
v___x_1159_ = v_drop_436_;
v_isShared_1160_ = v_isSharedCheck_1164_;
goto v_resetjp_1158_;
}
else
{
lean_dec(v_drop_436_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1164_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v___x_1162_; 
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 1, v_k_1117_);
v___x_1162_ = v___x_1159_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_decl_1153_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v_k_1117_);
v___x_1162_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1161_;
}
v_reusejp_1161_:
{
v___y_445_ = v___x_1162_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 7:
{
lean_object* v_fvarId_1167_; lean_object* v_i_1168_; lean_object* v_y_1169_; lean_object* v_k_1170_; size_t v___x_1171_; size_t v___x_1172_; uint8_t v___x_1173_; 
v_fvarId_1167_ = lean_ctor_get(v_drop_436_, 0);
v_i_1168_ = lean_ctor_get(v_drop_436_, 1);
v_y_1169_ = lean_ctor_get(v_drop_436_, 2);
v_k_1170_ = lean_ctor_get(v_drop_436_, 3);
v___x_1171_ = lean_ptr_addr(v_k_1170_);
v___x_1172_ = lean_ptr_addr(v_k_1117_);
v___x_1173_ = lean_usize_dec_eq(v___x_1171_, v___x_1172_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1180_; 
lean_inc(v_y_1169_);
lean_inc(v_i_1168_);
lean_inc(v_fvarId_1167_);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1180_ == 0)
{
lean_object* v_unused_1181_; lean_object* v_unused_1182_; lean_object* v_unused_1183_; lean_object* v_unused_1184_; 
v_unused_1181_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1181_);
v_unused_1182_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1182_);
v_unused_1183_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1183_);
v_unused_1184_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1184_);
v___x_1175_ = v_drop_436_;
v_isShared_1176_ = v_isSharedCheck_1180_;
goto v_resetjp_1174_;
}
else
{
lean_dec(v_drop_436_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1180_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v___x_1178_; 
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 3, v_k_1117_);
v___x_1178_ = v___x_1175_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_fvarId_1167_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v_i_1168_);
lean_ctor_set(v_reuseFailAlloc_1179_, 2, v_y_1169_);
lean_ctor_set(v_reuseFailAlloc_1179_, 3, v_k_1117_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
v___y_445_ = v___x_1178_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 9:
{
lean_object* v_fvarId_1185_; lean_object* v_i_1186_; lean_object* v_offset_1187_; lean_object* v_y_1188_; lean_object* v_ty_1189_; lean_object* v_k_1190_; size_t v___x_1191_; size_t v___x_1192_; uint8_t v___x_1193_; 
v_fvarId_1185_ = lean_ctor_get(v_drop_436_, 0);
v_i_1186_ = lean_ctor_get(v_drop_436_, 1);
v_offset_1187_ = lean_ctor_get(v_drop_436_, 2);
v_y_1188_ = lean_ctor_get(v_drop_436_, 3);
v_ty_1189_ = lean_ctor_get(v_drop_436_, 4);
v_k_1190_ = lean_ctor_get(v_drop_436_, 5);
v___x_1191_ = lean_ptr_addr(v_k_1190_);
v___x_1192_ = lean_ptr_addr(v_k_1117_);
v___x_1193_ = lean_usize_dec_eq(v___x_1191_, v___x_1192_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
lean_inc_ref(v_ty_1189_);
lean_inc(v_y_1188_);
lean_inc(v_offset_1187_);
lean_inc(v_i_1186_);
lean_inc(v_fvarId_1185_);
v_isSharedCheck_1200_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1200_ == 0)
{
lean_object* v_unused_1201_; lean_object* v_unused_1202_; lean_object* v_unused_1203_; lean_object* v_unused_1204_; lean_object* v_unused_1205_; lean_object* v_unused_1206_; 
v_unused_1201_ = lean_ctor_get(v_drop_436_, 5);
lean_dec(v_unused_1201_);
v_unused_1202_ = lean_ctor_get(v_drop_436_, 4);
lean_dec(v_unused_1202_);
v_unused_1203_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1203_);
v_unused_1204_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1204_);
v_unused_1205_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1205_);
v_unused_1206_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1206_);
v___x_1195_ = v_drop_436_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_dec(v_drop_436_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 5, v_k_1117_);
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_fvarId_1185_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_i_1186_);
lean_ctor_set(v_reuseFailAlloc_1199_, 2, v_offset_1187_);
lean_ctor_set(v_reuseFailAlloc_1199_, 3, v_y_1188_);
lean_ctor_set(v_reuseFailAlloc_1199_, 4, v_ty_1189_);
lean_ctor_set(v_reuseFailAlloc_1199_, 5, v_k_1117_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
v___y_445_ = v___x_1198_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 8:
{
lean_object* v_fvarId_1207_; lean_object* v_i_1208_; lean_object* v_y_1209_; lean_object* v_k_1210_; size_t v___x_1211_; size_t v___x_1212_; uint8_t v___x_1213_; 
v_fvarId_1207_ = lean_ctor_get(v_drop_436_, 0);
v_i_1208_ = lean_ctor_get(v_drop_436_, 1);
v_y_1209_ = lean_ctor_get(v_drop_436_, 2);
v_k_1210_ = lean_ctor_get(v_drop_436_, 3);
v___x_1211_ = lean_ptr_addr(v_k_1210_);
v___x_1212_ = lean_ptr_addr(v_k_1117_);
v___x_1213_ = lean_usize_dec_eq(v___x_1211_, v___x_1212_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1215_; uint8_t v_isShared_1216_; uint8_t v_isSharedCheck_1220_; 
lean_inc(v_y_1209_);
lean_inc(v_i_1208_);
lean_inc(v_fvarId_1207_);
v_isSharedCheck_1220_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1220_ == 0)
{
lean_object* v_unused_1221_; lean_object* v_unused_1222_; lean_object* v_unused_1223_; lean_object* v_unused_1224_; 
v_unused_1221_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1221_);
v_unused_1222_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1222_);
v_unused_1223_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1223_);
v_unused_1224_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1224_);
v___x_1215_ = v_drop_436_;
v_isShared_1216_ = v_isSharedCheck_1220_;
goto v_resetjp_1214_;
}
else
{
lean_dec(v_drop_436_);
v___x_1215_ = lean_box(0);
v_isShared_1216_ = v_isSharedCheck_1220_;
goto v_resetjp_1214_;
}
v_resetjp_1214_:
{
lean_object* v___x_1218_; 
if (v_isShared_1216_ == 0)
{
lean_ctor_set(v___x_1215_, 3, v_k_1117_);
v___x_1218_ = v___x_1215_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v_fvarId_1207_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v_i_1208_);
lean_ctor_set(v_reuseFailAlloc_1219_, 2, v_y_1209_);
lean_ctor_set(v_reuseFailAlloc_1219_, 3, v_k_1117_);
v___x_1218_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
v___y_445_ = v___x_1218_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 10:
{
lean_object* v_fvarId_1225_; lean_object* v_cidx_1226_; lean_object* v_k_1227_; size_t v___x_1228_; size_t v___x_1229_; uint8_t v___x_1230_; 
v_fvarId_1225_ = lean_ctor_get(v_drop_436_, 0);
v_cidx_1226_ = lean_ctor_get(v_drop_436_, 1);
v_k_1227_ = lean_ctor_get(v_drop_436_, 2);
v___x_1228_ = lean_ptr_addr(v_k_1227_);
v___x_1229_ = lean_ptr_addr(v_k_1117_);
v___x_1230_ = lean_usize_dec_eq(v___x_1228_, v___x_1229_);
if (v___x_1230_ == 0)
{
lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1237_; 
lean_inc(v_cidx_1226_);
lean_inc(v_fvarId_1225_);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1237_ == 0)
{
lean_object* v_unused_1238_; lean_object* v_unused_1239_; lean_object* v_unused_1240_; 
v_unused_1238_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1238_);
v_unused_1239_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1239_);
v_unused_1240_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1240_);
v___x_1232_ = v_drop_436_;
v_isShared_1233_ = v_isSharedCheck_1237_;
goto v_resetjp_1231_;
}
else
{
lean_dec(v_drop_436_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1237_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v___x_1235_; 
if (v_isShared_1233_ == 0)
{
lean_ctor_set(v___x_1232_, 2, v_k_1117_);
v___x_1235_ = v___x_1232_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_fvarId_1225_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_cidx_1226_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_k_1117_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
v___y_445_ = v___x_1235_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 11:
{
lean_object* v_fvarId_1241_; lean_object* v_n_1242_; uint8_t v_check_1243_; uint8_t v_persistent_1244_; lean_object* v_k_1245_; size_t v___x_1246_; size_t v___x_1247_; uint8_t v___x_1248_; 
v_fvarId_1241_ = lean_ctor_get(v_drop_436_, 0);
v_n_1242_ = lean_ctor_get(v_drop_436_, 1);
v_check_1243_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*3);
v_persistent_1244_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*3 + 1);
v_k_1245_ = lean_ctor_get(v_drop_436_, 2);
v___x_1246_ = lean_ptr_addr(v_k_1245_);
v___x_1247_ = lean_ptr_addr(v_k_1117_);
v___x_1248_ = lean_usize_dec_eq(v___x_1246_, v___x_1247_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1255_; 
lean_inc(v_n_1242_);
lean_inc(v_fvarId_1241_);
v_isSharedCheck_1255_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1255_ == 0)
{
lean_object* v_unused_1256_; lean_object* v_unused_1257_; lean_object* v_unused_1258_; 
v_unused_1256_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1256_);
v_unused_1257_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1257_);
v_unused_1258_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1258_);
v___x_1250_ = v_drop_436_;
v_isShared_1251_ = v_isSharedCheck_1255_;
goto v_resetjp_1249_;
}
else
{
lean_dec(v_drop_436_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1255_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1253_; 
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 2, v_k_1117_);
v___x_1253_ = v___x_1250_;
goto v_reusejp_1252_;
}
else
{
lean_object* v_reuseFailAlloc_1254_; 
v_reuseFailAlloc_1254_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1254_, 0, v_fvarId_1241_);
lean_ctor_set(v_reuseFailAlloc_1254_, 1, v_n_1242_);
lean_ctor_set(v_reuseFailAlloc_1254_, 2, v_k_1117_);
lean_ctor_set_uint8(v_reuseFailAlloc_1254_, sizeof(void*)*3, v_check_1243_);
lean_ctor_set_uint8(v_reuseFailAlloc_1254_, sizeof(void*)*3 + 1, v_persistent_1244_);
v___x_1253_ = v_reuseFailAlloc_1254_;
goto v_reusejp_1252_;
}
v_reusejp_1252_:
{
v___y_445_ = v___x_1253_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 12:
{
lean_object* v_fvarId_1259_; lean_object* v_n_1260_; uint8_t v_check_1261_; uint8_t v_persistent_1262_; lean_object* v_objs_x3f_1263_; lean_object* v_k_1264_; size_t v___x_1265_; size_t v___x_1266_; uint8_t v___x_1267_; 
v_fvarId_1259_ = lean_ctor_get(v_drop_436_, 0);
v_n_1260_ = lean_ctor_get(v_drop_436_, 1);
v_check_1261_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*4);
v_persistent_1262_ = lean_ctor_get_uint8(v_drop_436_, sizeof(void*)*4 + 1);
v_objs_x3f_1263_ = lean_ctor_get(v_drop_436_, 2);
v_k_1264_ = lean_ctor_get(v_drop_436_, 3);
v___x_1265_ = lean_ptr_addr(v_k_1264_);
v___x_1266_ = lean_ptr_addr(v_k_1117_);
v___x_1267_ = lean_usize_dec_eq(v___x_1265_, v___x_1266_);
if (v___x_1267_ == 0)
{
lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1274_; 
lean_inc(v_objs_x3f_1263_);
lean_inc(v_n_1260_);
lean_inc(v_fvarId_1259_);
v_isSharedCheck_1274_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1274_ == 0)
{
lean_object* v_unused_1275_; lean_object* v_unused_1276_; lean_object* v_unused_1277_; lean_object* v_unused_1278_; 
v_unused_1275_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1275_);
v_unused_1276_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1276_);
v_unused_1277_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1277_);
v_unused_1278_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1278_);
v___x_1269_ = v_drop_436_;
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
else
{
lean_dec(v_drop_436_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1272_; 
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 3, v_k_1117_);
v___x_1272_ = v___x_1269_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_fvarId_1259_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v_n_1260_);
lean_ctor_set(v_reuseFailAlloc_1273_, 2, v_objs_x3f_1263_);
lean_ctor_set(v_reuseFailAlloc_1273_, 3, v_k_1117_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*4, v_check_1261_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*4 + 1, v_persistent_1262_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
v___y_445_ = v___x_1272_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 14:
{
lean_object* v_results_1279_; lean_object* v_fn_1280_; lean_object* v_args_1281_; lean_object* v_k_1282_; size_t v___x_1283_; size_t v___x_1284_; uint8_t v___x_1285_; 
v_results_1279_ = lean_ctor_get(v_drop_436_, 0);
v_fn_1280_ = lean_ctor_get(v_drop_436_, 1);
v_args_1281_ = lean_ctor_get(v_drop_436_, 2);
v_k_1282_ = lean_ctor_get(v_drop_436_, 3);
v___x_1283_ = lean_ptr_addr(v_k_1282_);
v___x_1284_ = lean_ptr_addr(v_k_1117_);
v___x_1285_ = lean_usize_dec_eq(v___x_1283_, v___x_1284_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1292_; 
lean_inc_ref(v_args_1281_);
lean_inc(v_fn_1280_);
lean_inc_ref(v_results_1279_);
v_isSharedCheck_1292_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1292_ == 0)
{
lean_object* v_unused_1293_; lean_object* v_unused_1294_; lean_object* v_unused_1295_; lean_object* v_unused_1296_; 
v_unused_1293_ = lean_ctor_get(v_drop_436_, 3);
lean_dec(v_unused_1293_);
v_unused_1294_ = lean_ctor_get(v_drop_436_, 2);
lean_dec(v_unused_1294_);
v_unused_1295_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1295_);
v_unused_1296_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1296_);
v___x_1287_ = v_drop_436_;
v_isShared_1288_ = v_isSharedCheck_1292_;
goto v_resetjp_1286_;
}
else
{
lean_dec(v_drop_436_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1292_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
lean_object* v___x_1290_; 
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 3, v_k_1117_);
v___x_1290_ = v___x_1287_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_results_1279_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_fn_1280_);
lean_ctor_set(v_reuseFailAlloc_1291_, 2, v_args_1281_);
lean_ctor_set(v_reuseFailAlloc_1291_, 3, v_k_1117_);
v___x_1290_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
v___y_445_ = v___x_1290_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
case 13:
{
lean_object* v_fvarId_1297_; lean_object* v_k_1298_; size_t v___x_1299_; size_t v___x_1300_; uint8_t v___x_1301_; 
v_fvarId_1297_ = lean_ctor_get(v_drop_436_, 0);
v_k_1298_ = lean_ctor_get(v_drop_436_, 1);
v___x_1299_ = lean_ptr_addr(v_k_1298_);
v___x_1300_ = lean_ptr_addr(v_k_1117_);
v___x_1301_ = lean_usize_dec_eq(v___x_1299_, v___x_1300_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1308_; 
lean_inc(v_fvarId_1297_);
v_isSharedCheck_1308_ = !lean_is_exclusive(v_drop_436_);
if (v_isSharedCheck_1308_ == 0)
{
lean_object* v_unused_1309_; lean_object* v_unused_1310_; 
v_unused_1309_ = lean_ctor_get(v_drop_436_, 1);
lean_dec(v_unused_1309_);
v_unused_1310_ = lean_ctor_get(v_drop_436_, 0);
lean_dec(v_unused_1310_);
v___x_1303_ = v_drop_436_;
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
else
{
lean_dec(v_drop_436_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1306_; 
if (v_isShared_1304_ == 0)
{
lean_ctor_set(v___x_1303_, 1, v_k_1117_);
v___x_1306_ = v___x_1303_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_fvarId_1297_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_k_1117_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
v___y_445_ = v___x_1306_;
goto v___jp_444_;
}
}
}
else
{
lean_dec_ref(v_k_1117_);
v___y_445_ = v_drop_436_;
goto v___jp_444_;
}
}
default: 
{
lean_object* v___x_1311_; lean_object* v___x_1312_; 
lean_dec_ref(v_k_1117_);
lean_dec_ref(v_drop_436_);
v___x_1311_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3);
v___x_1312_ = l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0(v___x_1311_);
v___y_445_ = v___x_1312_;
goto v___jp_444_;
}
}
}
}
}
else
{
lean_object* v___x_1313_; 
lean_dec_ref(v_k_1117_);
lean_dec(v_fvarId_1114_);
lean_dec(v_var_1113_);
lean_del_object(v___x_442_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_1313_ = lean_box(0);
return v___x_1313_;
}
}
}
else
{
lean_object* v___x_1314_; 
lean_dec_ref_known(v_value_462_, 3);
lean_del_object(v___x_442_);
lean_dec_ref(v_k_440_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_1314_ = lean_box(0);
return v___x_1314_;
}
}
default: 
{
lean_object* v___x_1315_; 
lean_dec(v_value_462_);
lean_del_object(v___x_442_);
lean_dec_ref(v_k_440_);
lean_dec_ref(v_decl_439_);
lean_dec_ref(v_drop_436_);
v___x_1315_ = lean_box(0);
return v___x_1315_;
}
}
v___jp_444_:
{
lean_object* v___x_447_; 
if (v_isShared_443_ == 0)
{
lean_ctor_set(v___x_442_, 1, v___y_445_);
v___x_447_ = v___x_442_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_decl_439_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v___y_445_);
v___x_447_ = v_reuseFailAlloc_449_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
lean_object* v___x_448_; 
v___x_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
return v___x_448_;
}
}
v___jp_450_:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_452_, 0, v_decl_439_);
lean_ctor_set(v___x_452_, 1, v___y_451_);
v___x_453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
return v___x_453_;
}
v___jp_454_:
{
lean_object* v___x_456_; lean_object* v___x_457_; 
v___x_456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_456_, 0, v_decl_439_);
lean_ctor_set(v___x_456_, 1, v___y_455_);
v___x_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
return v___x_457_;
}
v___jp_458_:
{
lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_460_, 0, v_decl_439_);
lean_ctor_set(v___x_460_, 1, v___y_459_);
v___x_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
return v___x_461_;
}
}
}
else
{
lean_object* v___x_1317_; 
lean_dec_ref(v_code_438_);
lean_dec_ref(v_drop_436_);
v___x_1317_ = lean_box(0);
return v___x_1317_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___boxed(lean_object* v_drop_1318_, lean_object* v_parent_1319_, lean_object* v_code_1320_){
_start:
{
lean_object* v_res_1321_; 
v_res_1321_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go(v_drop_1318_, v_parent_1319_, v_code_1320_);
lean_dec(v_parent_1319_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f(lean_object* v_d_1322_, lean_object* v_k_1323_){
_start:
{
lean_object* v_value_1324_; 
v_value_1324_ = lean_ctor_get(v_d_1322_, 3);
if (lean_obj_tag(v_value_1324_) == 6)
{
if (lean_ptr_tag(v_k_1323_) == 11)
{
lean_object* v_fvarId_1325_; lean_object* v_var_1326_; lean_object* v_fvarId_1327_; lean_object* v_n_1328_; uint8_t v_persistent_1329_; lean_object* v_k_1330_; lean_object* v___x_1331_; uint8_t v___x_1332_; 
v_fvarId_1325_ = lean_ctor_get(v_d_1322_, 0);
v_var_1326_ = lean_ctor_get(v_value_1324_, 1);
v_fvarId_1327_ = lean_ctor_get(v_k_1323_, 0);
lean_inc(v_fvarId_1327_);
v_n_1328_ = lean_ctor_get(v_k_1323_, 1);
lean_inc(v_n_1328_);
v_persistent_1329_ = lean_ctor_get_uint8(v_k_1323_, sizeof(void*)*3 + 1);
v_k_1330_ = lean_ctor_get(v_k_1323_, 2);
lean_inc_ref(v_k_1330_);
lean_dec_ref_known(v_k_1323_, 3);
v___x_1331_ = lean_unsigned_to_nat(1u);
v___x_1332_ = lean_nat_dec_eq(v_n_1328_, v___x_1331_);
lean_dec(v_n_1328_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; 
lean_dec_ref(v_k_1330_);
lean_dec(v_fvarId_1327_);
v___x_1333_ = lean_box(0);
return v___x_1333_;
}
else
{
if (v_persistent_1329_ == 0)
{
if (lean_ptr_tag(v_k_1330_) == 12)
{
lean_object* v_fvarId_1334_; lean_object* v_n_1335_; uint8_t v_persistent_1336_; lean_object* v_k_1337_; uint8_t v___x_1338_; 
v_fvarId_1334_ = lean_ctor_get(v_k_1330_, 0);
v_n_1335_ = lean_ctor_get(v_k_1330_, 1);
v_persistent_1336_ = lean_ctor_get_uint8(v_k_1330_, sizeof(void*)*4 + 1);
v_k_1337_ = lean_ctor_get(v_k_1330_, 3);
lean_inc_ref(v_k_1337_);
v___x_1338_ = lean_nat_dec_eq(v_n_1335_, v___x_1331_);
if (v___x_1338_ == 0)
{
lean_object* v___x_1339_; 
lean_dec_ref(v_k_1337_);
lean_dec_ref_known(v_k_1330_, 4);
lean_dec(v_fvarId_1327_);
v___x_1339_ = lean_box(0);
return v___x_1339_;
}
else
{
if (v_persistent_1336_ == 0)
{
uint8_t v___x_1340_; 
v___x_1340_ = l_Lean_instBEqFVarId_beq(v_var_1326_, v_fvarId_1334_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; 
lean_dec_ref(v_k_1337_);
lean_dec_ref_known(v_k_1330_, 4);
lean_dec(v_fvarId_1327_);
v___x_1341_ = lean_box(0);
return v___x_1341_;
}
else
{
uint8_t v___x_1342_; 
v___x_1342_ = l_Lean_instBEqFVarId_beq(v_fvarId_1327_, v_fvarId_1325_);
if (v___x_1342_ == 0)
{
lean_object* v___x_1343_; 
lean_dec_ref(v_k_1337_);
lean_dec_ref_known(v_k_1330_, 4);
lean_dec(v_fvarId_1327_);
v___x_1343_ = lean_box(0);
return v___x_1343_;
}
else
{
lean_object* v___x_1344_; 
v___x_1344_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go(v_k_1330_, v_fvarId_1327_, v_k_1337_);
lean_dec(v_fvarId_1327_);
return v___x_1344_;
}
}
}
else
{
lean_object* v___x_1345_; 
lean_dec_ref(v_k_1337_);
lean_dec_ref_known(v_k_1330_, 4);
lean_dec(v_fvarId_1327_);
v___x_1345_ = lean_box(0);
return v___x_1345_;
}
}
}
else
{
lean_object* v___x_1346_; 
lean_dec_ref(v_k_1330_);
lean_dec(v_fvarId_1327_);
v___x_1346_ = lean_box(0);
return v___x_1346_;
}
}
else
{
lean_object* v___x_1347_; 
lean_dec_ref(v_k_1330_);
lean_dec(v_fvarId_1327_);
v___x_1347_ = lean_box(0);
return v___x_1347_;
}
}
}
else
{
lean_object* v___x_1348_; 
lean_dec_ref(v_k_1323_);
v___x_1348_ = lean_box(0);
return v___x_1348_;
}
}
else
{
lean_object* v___x_1349_; 
lean_dec_ref(v_k_1323_);
v___x_1349_ = lean_box(0);
return v___x_1349_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f___boxed(lean_object* v_d_1350_, lean_object* v_k_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f(v_d_1350_, v_k_1351_);
lean_dec_ref(v_d_1350_);
return v_res_1352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_project(lean_object* v_drop_1353_, lean_object* v_discr_1354_, lean_object* v_x_1355_, lean_object* v_code_1356_){
_start:
{
if (lean_ptr_tag(v_code_1356_) == 0)
{
lean_object* v_decl_1357_; lean_object* v_k_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1603_; 
v_decl_1357_ = lean_ctor_get(v_code_1356_, 0);
v_k_1358_ = lean_ctor_get(v_code_1356_, 1);
v_isSharedCheck_1603_ = !lean_is_exclusive(v_code_1356_);
if (v_isSharedCheck_1603_ == 0)
{
v___x_1360_ = v_code_1356_;
v_isShared_1361_ = v_isSharedCheck_1603_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_k_1358_);
lean_inc(v_decl_1357_);
lean_dec(v_code_1356_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1603_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___y_1363_; lean_object* v_fvarId_1368_; lean_object* v_value_1369_; 
v_fvarId_1368_ = lean_ctor_get(v_decl_1357_, 0);
v_value_1369_ = lean_ctor_get(v_decl_1357_, 3);
if (lean_obj_tag(v_value_1369_) == 6)
{
lean_object* v_var_1381_; uint8_t v___x_1382_; 
v_var_1381_ = lean_ctor_get(v_value_1369_, 1);
v___x_1382_ = l_Lean_instBEqFVarId_beq(v_var_1381_, v_x_1355_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; 
lean_del_object(v___x_1360_);
lean_dec_ref(v_k_1358_);
lean_dec_ref(v_decl_1357_);
lean_dec_ref(v_drop_1353_);
v___x_1383_ = lean_box(0);
return v___x_1383_;
}
else
{
if (lean_ptr_tag(v_k_1358_) == 11)
{
lean_object* v_fvarId_1384_; lean_object* v_n_1385_; uint8_t v_check_1386_; uint8_t v_persistent_1387_; lean_object* v_k_1388_; lean_object* v___y_1390_; 
v_fvarId_1384_ = lean_ctor_get(v_k_1358_, 0);
v_n_1385_ = lean_ctor_get(v_k_1358_, 1);
v_check_1386_ = lean_ctor_get_uint8(v_k_1358_, sizeof(void*)*3);
v_persistent_1387_ = lean_ctor_get_uint8(v_k_1358_, sizeof(void*)*3 + 1);
v_k_1388_ = lean_ctor_get(v_k_1358_, 2);
if (v_persistent_1387_ == 0)
{
if (lean_ptr_tag(v_k_1388_) == 12)
{
lean_object* v_fvarId_1404_; lean_object* v_n_1405_; uint8_t v_persistent_1406_; lean_object* v_k_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v_fvarId_1404_ = lean_ctor_get(v_k_1388_, 0);
v_n_1405_ = lean_ctor_get(v_k_1388_, 1);
v_persistent_1406_ = lean_ctor_get_uint8(v_k_1388_, sizeof(void*)*4 + 1);
v_k_1407_ = lean_ctor_get(v_k_1388_, 3);
v___x_1408_ = lean_unsigned_to_nat(1u);
v___x_1409_ = lean_nat_dec_eq(v_n_1405_, v___x_1408_);
if (v___x_1409_ == 0)
{
lean_del_object(v___x_1360_);
goto v___jp_1370_;
}
else
{
if (v_persistent_1406_ == 0)
{
uint8_t v___x_1410_; 
v___x_1410_ = l_Lean_instBEqFVarId_beq(v_fvarId_1384_, v_fvarId_1368_);
if (v___x_1410_ == 0)
{
lean_object* v___x_1411_; 
lean_dec_ref_known(v_k_1358_, 3);
lean_del_object(v___x_1360_);
lean_dec_ref(v_decl_1357_);
lean_dec_ref(v_drop_1353_);
v___x_1411_ = lean_box(0);
return v___x_1411_;
}
else
{
uint8_t v___x_1412_; 
v___x_1412_ = l_Lean_instBEqFVarId_beq(v_fvarId_1404_, v_discr_1354_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; 
lean_dec_ref_known(v_k_1358_, 3);
lean_del_object(v___x_1360_);
lean_dec_ref(v_decl_1357_);
lean_dec_ref(v_drop_1353_);
v___x_1413_ = lean_box(0);
return v___x_1413_;
}
else
{
switch(lean_ptr_tag(v_drop_1353_))
{
case 0:
{
lean_object* v_decl_1414_; lean_object* v_k_1415_; size_t v___x_1416_; size_t v___x_1417_; uint8_t v___x_1418_; 
v_decl_1414_ = lean_ctor_get(v_drop_1353_, 0);
v_k_1415_ = lean_ctor_get(v_drop_1353_, 1);
v___x_1416_ = lean_ptr_addr(v_k_1415_);
v___x_1417_ = lean_ptr_addr(v_k_1407_);
v___x_1418_ = lean_usize_dec_eq(v___x_1416_, v___x_1417_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1425_; 
lean_inc_ref(v_decl_1414_);
v_isSharedCheck_1425_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1425_ == 0)
{
lean_object* v_unused_1426_; lean_object* v_unused_1427_; 
v_unused_1426_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1426_);
v_unused_1427_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1427_);
v___x_1420_ = v_drop_1353_;
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1423_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 1, v_k_1407_);
v___x_1423_ = v___x_1420_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_decl_1414_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_k_1407_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
v___y_1390_ = v___x_1423_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 1:
{
lean_object* v_decl_1428_; lean_object* v_k_1429_; size_t v___x_1430_; size_t v___x_1431_; uint8_t v___x_1432_; 
v_decl_1428_ = lean_ctor_get(v_drop_1353_, 0);
v_k_1429_ = lean_ctor_get(v_drop_1353_, 1);
v___x_1430_ = lean_ptr_addr(v_k_1429_);
v___x_1431_ = lean_ptr_addr(v_k_1407_);
v___x_1432_ = lean_usize_dec_eq(v___x_1430_, v___x_1431_);
if (v___x_1432_ == 0)
{
lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1439_; 
lean_inc_ref(v_decl_1428_);
v_isSharedCheck_1439_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1439_ == 0)
{
lean_object* v_unused_1440_; lean_object* v_unused_1441_; 
v_unused_1440_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1440_);
v_unused_1441_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1441_);
v___x_1434_ = v_drop_1353_;
v_isShared_1435_ = v_isSharedCheck_1439_;
goto v_resetjp_1433_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1439_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1437_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 1, v_k_1407_);
v___x_1437_ = v___x_1434_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v_decl_1428_);
lean_ctor_set(v_reuseFailAlloc_1438_, 1, v_k_1407_);
v___x_1437_ = v_reuseFailAlloc_1438_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
v___y_1390_ = v___x_1437_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 2:
{
lean_object* v_decl_1442_; lean_object* v_k_1443_; size_t v___x_1444_; size_t v___x_1445_; uint8_t v___x_1446_; 
v_decl_1442_ = lean_ctor_get(v_drop_1353_, 0);
v_k_1443_ = lean_ctor_get(v_drop_1353_, 1);
v___x_1444_ = lean_ptr_addr(v_k_1443_);
v___x_1445_ = lean_ptr_addr(v_k_1407_);
v___x_1446_ = lean_usize_dec_eq(v___x_1444_, v___x_1445_);
if (v___x_1446_ == 0)
{
lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1453_; 
lean_inc_ref(v_decl_1442_);
v_isSharedCheck_1453_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1453_ == 0)
{
lean_object* v_unused_1454_; lean_object* v_unused_1455_; 
v_unused_1454_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1454_);
v_unused_1455_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1455_);
v___x_1448_ = v_drop_1353_;
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v___x_1451_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 1, v_k_1407_);
v___x_1451_ = v___x_1448_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_decl_1442_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v_k_1407_);
v___x_1451_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
v___y_1390_ = v___x_1451_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 7:
{
lean_object* v_fvarId_1456_; lean_object* v_i_1457_; lean_object* v_y_1458_; lean_object* v_k_1459_; size_t v___x_1460_; size_t v___x_1461_; uint8_t v___x_1462_; 
v_fvarId_1456_ = lean_ctor_get(v_drop_1353_, 0);
v_i_1457_ = lean_ctor_get(v_drop_1353_, 1);
v_y_1458_ = lean_ctor_get(v_drop_1353_, 2);
v_k_1459_ = lean_ctor_get(v_drop_1353_, 3);
v___x_1460_ = lean_ptr_addr(v_k_1459_);
v___x_1461_ = lean_ptr_addr(v_k_1407_);
v___x_1462_ = lean_usize_dec_eq(v___x_1460_, v___x_1461_);
if (v___x_1462_ == 0)
{
lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1469_; 
lean_inc(v_y_1458_);
lean_inc(v_i_1457_);
lean_inc(v_fvarId_1456_);
v_isSharedCheck_1469_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1469_ == 0)
{
lean_object* v_unused_1470_; lean_object* v_unused_1471_; lean_object* v_unused_1472_; lean_object* v_unused_1473_; 
v_unused_1470_ = lean_ctor_get(v_drop_1353_, 3);
lean_dec(v_unused_1470_);
v_unused_1471_ = lean_ctor_get(v_drop_1353_, 2);
lean_dec(v_unused_1471_);
v_unused_1472_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1472_);
v_unused_1473_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1473_);
v___x_1464_ = v_drop_1353_;
v_isShared_1465_ = v_isSharedCheck_1469_;
goto v_resetjp_1463_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1469_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1467_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 3, v_k_1407_);
v___x_1467_ = v___x_1464_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1468_; 
v_reuseFailAlloc_1468_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1468_, 0, v_fvarId_1456_);
lean_ctor_set(v_reuseFailAlloc_1468_, 1, v_i_1457_);
lean_ctor_set(v_reuseFailAlloc_1468_, 2, v_y_1458_);
lean_ctor_set(v_reuseFailAlloc_1468_, 3, v_k_1407_);
v___x_1467_ = v_reuseFailAlloc_1468_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
v___y_1390_ = v___x_1467_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 9:
{
lean_object* v_fvarId_1474_; lean_object* v_i_1475_; lean_object* v_offset_1476_; lean_object* v_y_1477_; lean_object* v_ty_1478_; lean_object* v_k_1479_; size_t v___x_1480_; size_t v___x_1481_; uint8_t v___x_1482_; 
v_fvarId_1474_ = lean_ctor_get(v_drop_1353_, 0);
v_i_1475_ = lean_ctor_get(v_drop_1353_, 1);
v_offset_1476_ = lean_ctor_get(v_drop_1353_, 2);
v_y_1477_ = lean_ctor_get(v_drop_1353_, 3);
v_ty_1478_ = lean_ctor_get(v_drop_1353_, 4);
v_k_1479_ = lean_ctor_get(v_drop_1353_, 5);
v___x_1480_ = lean_ptr_addr(v_k_1479_);
v___x_1481_ = lean_ptr_addr(v_k_1407_);
v___x_1482_ = lean_usize_dec_eq(v___x_1480_, v___x_1481_);
if (v___x_1482_ == 0)
{
lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1489_; 
lean_inc_ref(v_ty_1478_);
lean_inc(v_y_1477_);
lean_inc(v_offset_1476_);
lean_inc(v_i_1475_);
lean_inc(v_fvarId_1474_);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1489_ == 0)
{
lean_object* v_unused_1490_; lean_object* v_unused_1491_; lean_object* v_unused_1492_; lean_object* v_unused_1493_; lean_object* v_unused_1494_; lean_object* v_unused_1495_; 
v_unused_1490_ = lean_ctor_get(v_drop_1353_, 5);
lean_dec(v_unused_1490_);
v_unused_1491_ = lean_ctor_get(v_drop_1353_, 4);
lean_dec(v_unused_1491_);
v_unused_1492_ = lean_ctor_get(v_drop_1353_, 3);
lean_dec(v_unused_1492_);
v_unused_1493_ = lean_ctor_get(v_drop_1353_, 2);
lean_dec(v_unused_1493_);
v_unused_1494_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1495_);
v___x_1484_ = v_drop_1353_;
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1487_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 5, v_k_1407_);
v___x_1487_ = v___x_1484_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v_fvarId_1474_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_i_1475_);
lean_ctor_set(v_reuseFailAlloc_1488_, 2, v_offset_1476_);
lean_ctor_set(v_reuseFailAlloc_1488_, 3, v_y_1477_);
lean_ctor_set(v_reuseFailAlloc_1488_, 4, v_ty_1478_);
lean_ctor_set(v_reuseFailAlloc_1488_, 5, v_k_1407_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
v___y_1390_ = v___x_1487_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 8:
{
lean_object* v_fvarId_1496_; lean_object* v_i_1497_; lean_object* v_y_1498_; lean_object* v_k_1499_; size_t v___x_1500_; size_t v___x_1501_; uint8_t v___x_1502_; 
v_fvarId_1496_ = lean_ctor_get(v_drop_1353_, 0);
v_i_1497_ = lean_ctor_get(v_drop_1353_, 1);
v_y_1498_ = lean_ctor_get(v_drop_1353_, 2);
v_k_1499_ = lean_ctor_get(v_drop_1353_, 3);
v___x_1500_ = lean_ptr_addr(v_k_1499_);
v___x_1501_ = lean_ptr_addr(v_k_1407_);
v___x_1502_ = lean_usize_dec_eq(v___x_1500_, v___x_1501_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1509_; 
lean_inc(v_y_1498_);
lean_inc(v_i_1497_);
lean_inc(v_fvarId_1496_);
v_isSharedCheck_1509_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1509_ == 0)
{
lean_object* v_unused_1510_; lean_object* v_unused_1511_; lean_object* v_unused_1512_; lean_object* v_unused_1513_; 
v_unused_1510_ = lean_ctor_get(v_drop_1353_, 3);
lean_dec(v_unused_1510_);
v_unused_1511_ = lean_ctor_get(v_drop_1353_, 2);
lean_dec(v_unused_1511_);
v_unused_1512_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1512_);
v_unused_1513_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1513_);
v___x_1504_ = v_drop_1353_;
v_isShared_1505_ = v_isSharedCheck_1509_;
goto v_resetjp_1503_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1509_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v___x_1507_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1505_ == 0)
{
lean_ctor_set(v___x_1504_, 3, v_k_1407_);
v___x_1507_ = v___x_1504_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v_fvarId_1496_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_i_1497_);
lean_ctor_set(v_reuseFailAlloc_1508_, 2, v_y_1498_);
lean_ctor_set(v_reuseFailAlloc_1508_, 3, v_k_1407_);
v___x_1507_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
v___y_1390_ = v___x_1507_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 10:
{
lean_object* v_fvarId_1514_; lean_object* v_cidx_1515_; lean_object* v_k_1516_; size_t v___x_1517_; size_t v___x_1518_; uint8_t v___x_1519_; 
v_fvarId_1514_ = lean_ctor_get(v_drop_1353_, 0);
v_cidx_1515_ = lean_ctor_get(v_drop_1353_, 1);
v_k_1516_ = lean_ctor_get(v_drop_1353_, 2);
v___x_1517_ = lean_ptr_addr(v_k_1516_);
v___x_1518_ = lean_ptr_addr(v_k_1407_);
v___x_1519_ = lean_usize_dec_eq(v___x_1517_, v___x_1518_);
if (v___x_1519_ == 0)
{
lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1526_; 
lean_inc(v_cidx_1515_);
lean_inc(v_fvarId_1514_);
v_isSharedCheck_1526_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1526_ == 0)
{
lean_object* v_unused_1527_; lean_object* v_unused_1528_; lean_object* v_unused_1529_; 
v_unused_1527_ = lean_ctor_get(v_drop_1353_, 2);
lean_dec(v_unused_1527_);
v_unused_1528_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1528_);
v_unused_1529_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1529_);
v___x_1521_ = v_drop_1353_;
v_isShared_1522_ = v_isSharedCheck_1526_;
goto v_resetjp_1520_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1526_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v___x_1524_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 2, v_k_1407_);
v___x_1524_ = v___x_1521_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v_fvarId_1514_);
lean_ctor_set(v_reuseFailAlloc_1525_, 1, v_cidx_1515_);
lean_ctor_set(v_reuseFailAlloc_1525_, 2, v_k_1407_);
v___x_1524_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
v___y_1390_ = v___x_1524_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 11:
{
lean_object* v_fvarId_1530_; lean_object* v_n_1531_; uint8_t v_check_1532_; uint8_t v_persistent_1533_; lean_object* v_k_1534_; size_t v___x_1535_; size_t v___x_1536_; uint8_t v___x_1537_; 
v_fvarId_1530_ = lean_ctor_get(v_drop_1353_, 0);
v_n_1531_ = lean_ctor_get(v_drop_1353_, 1);
v_check_1532_ = lean_ctor_get_uint8(v_drop_1353_, sizeof(void*)*3);
v_persistent_1533_ = lean_ctor_get_uint8(v_drop_1353_, sizeof(void*)*3 + 1);
v_k_1534_ = lean_ctor_get(v_drop_1353_, 2);
v___x_1535_ = lean_ptr_addr(v_k_1534_);
v___x_1536_ = lean_ptr_addr(v_k_1407_);
v___x_1537_ = lean_usize_dec_eq(v___x_1535_, v___x_1536_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1544_; 
lean_inc(v_n_1531_);
lean_inc(v_fvarId_1530_);
v_isSharedCheck_1544_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1544_ == 0)
{
lean_object* v_unused_1545_; lean_object* v_unused_1546_; lean_object* v_unused_1547_; 
v_unused_1545_ = lean_ctor_get(v_drop_1353_, 2);
lean_dec(v_unused_1545_);
v_unused_1546_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1546_);
v_unused_1547_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1547_);
v___x_1539_ = v_drop_1353_;
v_isShared_1540_ = v_isSharedCheck_1544_;
goto v_resetjp_1538_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1544_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1542_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 2, v_k_1407_);
v___x_1542_ = v___x_1539_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v_fvarId_1530_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v_n_1531_);
lean_ctor_set(v_reuseFailAlloc_1543_, 2, v_k_1407_);
lean_ctor_set_uint8(v_reuseFailAlloc_1543_, sizeof(void*)*3, v_check_1532_);
lean_ctor_set_uint8(v_reuseFailAlloc_1543_, sizeof(void*)*3 + 1, v_persistent_1533_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
v___y_1390_ = v___x_1542_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 12:
{
lean_object* v_fvarId_1548_; lean_object* v_n_1549_; uint8_t v_check_1550_; uint8_t v_persistent_1551_; lean_object* v_objs_x3f_1552_; lean_object* v_k_1553_; size_t v___x_1554_; size_t v___x_1555_; uint8_t v___x_1556_; 
v_fvarId_1548_ = lean_ctor_get(v_drop_1353_, 0);
v_n_1549_ = lean_ctor_get(v_drop_1353_, 1);
v_check_1550_ = lean_ctor_get_uint8(v_drop_1353_, sizeof(void*)*4);
v_persistent_1551_ = lean_ctor_get_uint8(v_drop_1353_, sizeof(void*)*4 + 1);
v_objs_x3f_1552_ = lean_ctor_get(v_drop_1353_, 2);
v_k_1553_ = lean_ctor_get(v_drop_1353_, 3);
v___x_1554_ = lean_ptr_addr(v_k_1553_);
v___x_1555_ = lean_ptr_addr(v_k_1407_);
v___x_1556_ = lean_usize_dec_eq(v___x_1554_, v___x_1555_);
if (v___x_1556_ == 0)
{
lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1563_; 
lean_inc(v_objs_x3f_1552_);
lean_inc(v_n_1549_);
lean_inc(v_fvarId_1548_);
v_isSharedCheck_1563_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1563_ == 0)
{
lean_object* v_unused_1564_; lean_object* v_unused_1565_; lean_object* v_unused_1566_; lean_object* v_unused_1567_; 
v_unused_1564_ = lean_ctor_get(v_drop_1353_, 3);
lean_dec(v_unused_1564_);
v_unused_1565_ = lean_ctor_get(v_drop_1353_, 2);
lean_dec(v_unused_1565_);
v_unused_1566_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1566_);
v_unused_1567_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1567_);
v___x_1558_ = v_drop_1353_;
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v___x_1561_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1559_ == 0)
{
lean_ctor_set(v___x_1558_, 3, v_k_1407_);
v___x_1561_ = v___x_1558_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_fvarId_1548_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v_n_1549_);
lean_ctor_set(v_reuseFailAlloc_1562_, 2, v_objs_x3f_1552_);
lean_ctor_set(v_reuseFailAlloc_1562_, 3, v_k_1407_);
lean_ctor_set_uint8(v_reuseFailAlloc_1562_, sizeof(void*)*4, v_check_1550_);
lean_ctor_set_uint8(v_reuseFailAlloc_1562_, sizeof(void*)*4 + 1, v_persistent_1551_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
v___y_1390_ = v___x_1561_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 14:
{
lean_object* v_results_1568_; lean_object* v_fn_1569_; lean_object* v_args_1570_; lean_object* v_k_1571_; size_t v___x_1572_; size_t v___x_1573_; uint8_t v___x_1574_; 
v_results_1568_ = lean_ctor_get(v_drop_1353_, 0);
v_fn_1569_ = lean_ctor_get(v_drop_1353_, 1);
v_args_1570_ = lean_ctor_get(v_drop_1353_, 2);
v_k_1571_ = lean_ctor_get(v_drop_1353_, 3);
v___x_1572_ = lean_ptr_addr(v_k_1571_);
v___x_1573_ = lean_ptr_addr(v_k_1407_);
v___x_1574_ = lean_usize_dec_eq(v___x_1572_, v___x_1573_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1581_; 
lean_inc_ref(v_args_1570_);
lean_inc(v_fn_1569_);
lean_inc_ref(v_results_1568_);
v_isSharedCheck_1581_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1581_ == 0)
{
lean_object* v_unused_1582_; lean_object* v_unused_1583_; lean_object* v_unused_1584_; lean_object* v_unused_1585_; 
v_unused_1582_ = lean_ctor_get(v_drop_1353_, 3);
lean_dec(v_unused_1582_);
v_unused_1583_ = lean_ctor_get(v_drop_1353_, 2);
lean_dec(v_unused_1583_);
v_unused_1584_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1584_);
v_unused_1585_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1585_);
v___x_1576_ = v_drop_1353_;
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1577_ == 0)
{
lean_ctor_set(v___x_1576_, 3, v_k_1407_);
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v_results_1568_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v_fn_1569_);
lean_ctor_set(v_reuseFailAlloc_1580_, 2, v_args_1570_);
lean_ctor_set(v_reuseFailAlloc_1580_, 3, v_k_1407_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
v___y_1390_ = v___x_1579_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
case 13:
{
lean_object* v_fvarId_1586_; lean_object* v_k_1587_; size_t v___x_1588_; size_t v___x_1589_; uint8_t v___x_1590_; 
v_fvarId_1586_ = lean_ctor_get(v_drop_1353_, 0);
v_k_1587_ = lean_ctor_get(v_drop_1353_, 1);
v___x_1588_ = lean_ptr_addr(v_k_1587_);
v___x_1589_ = lean_ptr_addr(v_k_1407_);
v___x_1590_ = lean_usize_dec_eq(v___x_1588_, v___x_1589_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1597_; 
lean_inc(v_fvarId_1586_);
v_isSharedCheck_1597_ = !lean_is_exclusive(v_drop_1353_);
if (v_isSharedCheck_1597_ == 0)
{
lean_object* v_unused_1598_; lean_object* v_unused_1599_; 
v_unused_1598_ = lean_ctor_get(v_drop_1353_, 1);
lean_dec(v_unused_1598_);
v_unused_1599_ = lean_ctor_get(v_drop_1353_, 0);
lean_dec(v_unused_1599_);
v___x_1592_ = v_drop_1353_;
v_isShared_1593_ = v_isSharedCheck_1597_;
goto v_resetjp_1591_;
}
else
{
lean_dec(v_drop_1353_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1597_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v___x_1595_; 
lean_inc_ref(v_k_1407_);
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 1, v_k_1407_);
v___x_1595_ = v___x_1592_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_fvarId_1586_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v_k_1407_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
v___y_1390_ = v___x_1595_;
goto v___jp_1389_;
}
}
}
else
{
v___y_1390_ = v_drop_1353_;
goto v___jp_1389_;
}
}
default: 
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
lean_dec_ref(v_drop_1353_);
v___x_1600_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go___closed__3);
v___x_1601_ = l_panic___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f_go_spec__0(v___x_1600_);
v___y_1390_ = v___x_1601_;
goto v___jp_1389_;
}
}
}
}
}
else
{
lean_del_object(v___x_1360_);
goto v___jp_1370_;
}
}
}
else
{
lean_del_object(v___x_1360_);
goto v___jp_1370_;
}
}
else
{
lean_del_object(v___x_1360_);
goto v___jp_1370_;
}
v___jp_1389_:
{
size_t v___x_1391_; size_t v___x_1392_; uint8_t v___x_1393_; 
v___x_1391_ = lean_ptr_addr(v_k_1388_);
v___x_1392_ = lean_ptr_addr(v___y_1390_);
v___x_1393_ = lean_usize_dec_eq(v___x_1391_, v___x_1392_);
if (v___x_1393_ == 0)
{
lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1400_; 
lean_inc(v_n_1385_);
lean_inc(v_fvarId_1384_);
v_isSharedCheck_1400_ = !lean_is_exclusive(v_k_1358_);
if (v_isSharedCheck_1400_ == 0)
{
lean_object* v_unused_1401_; lean_object* v_unused_1402_; lean_object* v_unused_1403_; 
v_unused_1401_ = lean_ctor_get(v_k_1358_, 2);
lean_dec(v_unused_1401_);
v_unused_1402_ = lean_ctor_get(v_k_1358_, 1);
lean_dec(v_unused_1402_);
v_unused_1403_ = lean_ctor_get(v_k_1358_, 0);
lean_dec(v_unused_1403_);
v___x_1395_ = v_k_1358_;
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
else
{
lean_dec(v_k_1358_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1398_; 
if (v_isShared_1396_ == 0)
{
lean_ctor_set(v___x_1395_, 2, v___y_1390_);
v___x_1398_ = v___x_1395_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v_fvarId_1384_);
lean_ctor_set(v_reuseFailAlloc_1399_, 1, v_n_1385_);
lean_ctor_set(v_reuseFailAlloc_1399_, 2, v___y_1390_);
lean_ctor_set_uint8(v_reuseFailAlloc_1399_, sizeof(void*)*3, v_check_1386_);
lean_ctor_set_uint8(v_reuseFailAlloc_1399_, sizeof(void*)*3 + 1, v_persistent_1387_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
v___y_1363_ = v___x_1398_;
goto v___jp_1362_;
}
}
}
else
{
lean_dec_ref(v___y_1390_);
v___y_1363_ = v_k_1358_;
goto v___jp_1362_;
}
}
}
else
{
lean_del_object(v___x_1360_);
goto v___jp_1370_;
}
}
}
else
{
lean_object* v___x_1602_; 
lean_del_object(v___x_1360_);
lean_dec_ref(v_k_1358_);
lean_dec_ref(v_decl_1357_);
lean_dec_ref(v_drop_1353_);
v___x_1602_ = lean_box(0);
return v___x_1602_;
}
v___jp_1362_:
{
lean_object* v___x_1365_; 
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 1, v___y_1363_);
v___x_1365_ = v___x_1360_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_decl_1357_);
lean_ctor_set(v_reuseFailAlloc_1367_, 1, v___y_1363_);
v___x_1365_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1366_; 
v___x_1366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1366_, 0, v___x_1365_);
return v___x_1366_;
}
}
v___jp_1370_:
{
lean_object* v___x_1371_; 
v___x_1371_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_project(v_drop_1353_, v_discr_1354_, v_fvarId_1368_, v_k_1358_);
if (!lean_is_scalar(v___x_1371_))
{
lean_object* v_val_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1380_; 
v_val_1372_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1374_ = v___x_1371_;
v_isShared_1375_ = v_isSharedCheck_1380_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_val_1372_);
lean_dec(v___x_1371_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1380_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v___x_1376_; lean_object* v___x_1378_; 
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v_decl_1357_);
lean_ctor_set(v___x_1376_, 1, v_val_1372_);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 0, v___x_1376_);
v___x_1378_ = v___x_1374_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1376_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
}
else
{
lean_dec_ref(v_decl_1357_);
return v___x_1371_;
}
}
}
}
else
{
lean_object* v___x_1604_; 
lean_dec_ref(v_code_1356_);
lean_dec_ref(v_drop_1353_);
v___x_1604_ = lean_box(0);
return v___x_1604_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_project___boxed(lean_object* v_drop_1605_, lean_object* v_discr_1606_, lean_object* v_x_1607_, lean_object* v_code_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_project(v_drop_1605_, v_discr_1606_, v_x_1607_, v_code_1608_);
lean_dec(v_x_1607_);
lean_dec(v_discr_1606_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before_spec__0(lean_object* v_k_1610_, lean_object* v_x_1611_, lean_object* v_k_1612_, lean_object* v_fvarId_1613_, lean_object* v_n_1614_, uint8_t v_check_1615_, uint8_t v_persistent_1616_, lean_object* v_objs_x3f_1617_, lean_object* v_as_1618_, size_t v_sz_1619_, size_t v_i_1620_, lean_object* v_b_1621_){
_start:
{
lean_object* v_a_1623_; uint8_t v___x_1627_; 
v___x_1627_ = lean_usize_dec_lt(v_i_1620_, v_sz_1619_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1628_; 
lean_dec(v_objs_x3f_1617_);
lean_dec(v_n_1614_);
lean_dec(v_fvarId_1613_);
lean_dec_ref(v_k_1610_);
v___x_1628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1628_, 0, v_b_1621_);
return v___x_1628_;
}
else
{
lean_object* v_a_1629_; lean_object* v___y_1631_; 
v_a_1629_ = lean_array_uget_borrowed(v_as_1618_, v_i_1620_);
if (lean_obj_tag(v_a_1629_) == 1)
{
lean_object* v_info_1634_; lean_object* v_code_1635_; uint8_t v___x_1636_; 
v_info_1634_ = lean_ctor_get(v_a_1629_, 0);
v_code_1635_ = lean_ctor_get(v_a_1629_, 1);
v___x_1636_ = l_Lean_Compiler_LCNF_CtorInfo_isScalar(v_info_1634_);
if (v___x_1636_ == 0)
{
lean_object* v___x_1637_; 
lean_inc_ref(v_code_1635_);
lean_inc_ref(v_k_1610_);
v___x_1637_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_project(v_k_1610_, v_x_1611_, v_x_1611_, v_code_1635_);
if (!lean_is_scalar(v___x_1637_))
{
lean_object* v_val_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v_val_1639_ = lean_ctor_get(v___x_1637_, 0);
lean_inc(v_val_1639_);
lean_dec_ref_known(v___x_1637_, 1);
lean_inc_ref(v_a_1629_);
v___x_1640_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1629_, v_val_1639_);
v___x_1641_ = lean_array_push(v_b_1621_, v___x_1640_);
v_a_1623_ = v___x_1641_;
goto v___jp_1622_;
}
else
{
lean_object* v___x_1638_; 
lean_dec_ref(v_b_1621_);
lean_dec(v_objs_x3f_1617_);
lean_dec(v_n_1614_);
lean_dec(v_fvarId_1613_);
lean_dec_ref(v_k_1610_);
v___x_1638_ = lean_box(0);
return v___x_1638_;
}
}
else
{
size_t v___x_1642_; size_t v___x_1643_; uint8_t v___x_1644_; 
v___x_1642_ = lean_ptr_addr(v_k_1612_);
v___x_1643_ = lean_ptr_addr(v_code_1635_);
v___x_1644_ = lean_usize_dec_eq(v___x_1642_, v___x_1643_);
if (v___x_1644_ == 0)
{
lean_object* v___x_1645_; 
lean_inc_ref(v_code_1635_);
lean_inc(v_objs_x3f_1617_);
lean_inc(v_n_1614_);
lean_inc(v_fvarId_1613_);
v___x_1645_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_1645_, 0, v_fvarId_1613_);
lean_ctor_set(v___x_1645_, 1, v_n_1614_);
lean_ctor_set(v___x_1645_, 2, v_objs_x3f_1617_);
lean_ctor_set(v___x_1645_, 3, v_code_1635_);
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*4, v_check_1615_);
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*4 + 1, v_persistent_1616_);
v___y_1631_ = v___x_1645_;
goto v___jp_1630_;
}
else
{
lean_inc_ref(v_k_1610_);
v___y_1631_ = v_k_1610_;
goto v___jp_1630_;
}
}
}
else
{
lean_object* v___x_1646_; 
lean_dec_ref(v_b_1621_);
lean_dec(v_objs_x3f_1617_);
lean_dec(v_n_1614_);
lean_dec(v_fvarId_1613_);
lean_dec_ref(v_k_1610_);
v___x_1646_ = lean_box(0);
return v___x_1646_;
}
v___jp_1630_:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
lean_inc(v_a_1629_);
v___x_1632_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1629_, v___y_1631_);
v___x_1633_ = lean_array_push(v_b_1621_, v___x_1632_);
v_a_1623_ = v___x_1633_;
goto v___jp_1622_;
}
}
v___jp_1622_:
{
size_t v___x_1624_; size_t v___x_1625_; 
v___x_1624_ = ((size_t)1ULL);
v___x_1625_ = lean_usize_add(v_i_1620_, v___x_1624_);
v_i_1620_ = v___x_1625_;
v_b_1621_ = v_a_1623_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before_spec__0___boxed(lean_object* v_k_1647_, lean_object* v_x_1648_, lean_object* v_k_1649_, lean_object* v_fvarId_1650_, lean_object* v_n_1651_, lean_object* v_check_1652_, lean_object* v_persistent_1653_, lean_object* v_objs_x3f_1654_, lean_object* v_as_1655_, lean_object* v_sz_1656_, lean_object* v_i_1657_, lean_object* v_b_1658_){
_start:
{
uint8_t v_check_1716__boxed_1659_; uint8_t v_persistent_1717__boxed_1660_; size_t v_sz_boxed_1661_; size_t v_i_boxed_1662_; lean_object* v_res_1663_; 
v_check_1716__boxed_1659_ = lean_unbox(v_check_1652_);
v_persistent_1717__boxed_1660_ = lean_unbox(v_persistent_1653_);
v_sz_boxed_1661_ = lean_unbox_usize(v_sz_1656_);
lean_dec(v_sz_1656_);
v_i_boxed_1662_ = lean_unbox_usize(v_i_1657_);
lean_dec(v_i_1657_);
v_res_1663_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before_spec__0(v_k_1647_, v_x_1648_, v_k_1649_, v_fvarId_1650_, v_n_1651_, v_check_1716__boxed_1659_, v_persistent_1717__boxed_1660_, v_objs_x3f_1654_, v_as_1655_, v_sz_boxed_1661_, v_i_boxed_1662_, v_b_1658_);
lean_dec_ref(v_as_1655_);
lean_dec_ref(v_k_1649_);
lean_dec(v_x_1648_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before(lean_object* v_root_1666_, lean_object* v_x_1667_, lean_object* v_code_1668_){
_start:
{
if (lean_ptr_tag(v_code_1668_) == 0)
{
lean_object* v_decl_1669_; lean_object* v_value_1670_; 
v_decl_1669_ = lean_ctor_get(v_code_1668_, 0);
v_value_1670_ = lean_ctor_get(v_decl_1669_, 3);
if (lean_obj_tag(v_value_1670_) == 6)
{
lean_object* v_k_1671_; lean_object* v_fvarId_1672_; lean_object* v_var_1673_; uint8_t v___x_1674_; 
v_k_1671_ = lean_ctor_get(v_code_1668_, 1);
v_fvarId_1672_ = lean_ctor_get(v_decl_1669_, 0);
v_var_1673_ = lean_ctor_get(v_value_1670_, 1);
v___x_1674_ = l_Lean_instBEqFVarId_beq(v_var_1673_, v_x_1667_);
if (v___x_1674_ == 0)
{
lean_object* v___x_1675_; 
lean_dec_ref_known(v_code_1668_, 2);
v___x_1675_ = lean_box(0);
return v___x_1675_;
}
else
{
lean_object* v___x_1676_; 
lean_inc_ref(v_k_1671_);
v___x_1676_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before(v_root_1666_, v_fvarId_1672_, v_k_1671_);
if (!lean_is_scalar(v___x_1676_))
{
lean_object* v_val_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1699_; 
v_val_1677_ = lean_ctor_get(v___x_1676_, 0);
v_isSharedCheck_1699_ = !lean_is_exclusive(v___x_1676_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1679_ = v___x_1676_;
v_isShared_1680_ = v_isSharedCheck_1699_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_val_1677_);
lean_dec(v___x_1676_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1699_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
size_t v___x_1681_; size_t v___x_1682_; uint8_t v___x_1683_; 
v___x_1681_ = lean_ptr_addr(v_k_1671_);
v___x_1682_ = lean_ptr_addr(v_val_1677_);
v___x_1683_ = lean_usize_dec_eq(v___x_1681_, v___x_1682_);
if (v___x_1683_ == 0)
{
lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1693_; 
lean_inc_ref(v_decl_1669_);
v_isSharedCheck_1693_ = !lean_is_exclusive(v_code_1668_);
if (v_isSharedCheck_1693_ == 0)
{
lean_object* v_unused_1694_; lean_object* v_unused_1695_; 
v_unused_1694_ = lean_ctor_get(v_code_1668_, 1);
lean_dec(v_unused_1694_);
v_unused_1695_ = lean_ctor_get(v_code_1668_, 0);
lean_dec(v_unused_1695_);
v___x_1685_ = v_code_1668_;
v_isShared_1686_ = v_isSharedCheck_1693_;
goto v_resetjp_1684_;
}
else
{
lean_dec(v_code_1668_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1693_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1688_; 
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 1, v_val_1677_);
v___x_1688_ = v___x_1685_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v_decl_1669_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v_val_1677_);
v___x_1688_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
lean_object* v___x_1690_; 
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 0, v___x_1688_);
v___x_1690_ = v___x_1679_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v___x_1688_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
}
}
else
{
lean_object* v___x_1697_; 
lean_dec(v_val_1677_);
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 0, v_code_1668_);
v___x_1697_ = v___x_1679_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_code_1668_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return v___x_1697_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_1668_, 2);
return v___x_1676_;
}
}
}
else
{
lean_object* v___x_1700_; 
lean_dec_ref_known(v_code_1668_, 2);
v___x_1700_ = lean_box(0);
return v___x_1700_;
}
}
else
{
if (lean_ptr_tag(v_code_1668_) == 11)
{
lean_object* v_fvarId_1701_; lean_object* v_n_1702_; uint8_t v_persistent_1703_; lean_object* v_k_1704_; lean_object* v___x_1705_; uint8_t v___x_1706_; 
v_fvarId_1701_ = lean_ctor_get(v_code_1668_, 0);
lean_inc(v_fvarId_1701_);
v_n_1702_ = lean_ctor_get(v_code_1668_, 1);
lean_inc(v_n_1702_);
v_persistent_1703_ = lean_ctor_get_uint8(v_code_1668_, sizeof(void*)*3 + 1);
v_k_1704_ = lean_ctor_get(v_code_1668_, 2);
lean_inc_ref(v_k_1704_);
lean_dec_ref_known(v_code_1668_, 3);
v___x_1705_ = lean_unsigned_to_nat(1u);
v___x_1706_ = lean_nat_dec_eq(v_n_1702_, v___x_1705_);
lean_dec(v_n_1702_);
if (v___x_1706_ == 0)
{
lean_object* v___x_1707_; 
lean_dec_ref(v_k_1704_);
lean_dec(v_fvarId_1701_);
v___x_1707_ = lean_box(0);
return v___x_1707_;
}
else
{
if (v_persistent_1703_ == 0)
{
if (lean_ptr_tag(v_k_1704_) == 12)
{
lean_object* v_fvarId_1708_; lean_object* v_n_1709_; uint8_t v_check_1710_; uint8_t v_persistent_1711_; lean_object* v_objs_x3f_1712_; lean_object* v_k_1713_; uint8_t v___x_1714_; 
v_fvarId_1708_ = lean_ctor_get(v_k_1704_, 0);
lean_inc(v_fvarId_1708_);
v_n_1709_ = lean_ctor_get(v_k_1704_, 1);
lean_inc(v_n_1709_);
v_check_1710_ = lean_ctor_get_uint8(v_k_1704_, sizeof(void*)*4);
v_persistent_1711_ = lean_ctor_get_uint8(v_k_1704_, sizeof(void*)*4 + 1);
v_objs_x3f_1712_ = lean_ctor_get(v_k_1704_, 2);
lean_inc(v_objs_x3f_1712_);
v_k_1713_ = lean_ctor_get(v_k_1704_, 3);
lean_inc_ref(v_k_1713_);
v___x_1714_ = lean_nat_dec_eq(v_n_1709_, v___x_1705_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; 
lean_dec_ref(v_k_1713_);
lean_dec(v_objs_x3f_1712_);
lean_dec(v_n_1709_);
lean_dec(v_fvarId_1708_);
lean_dec_ref_known(v_k_1704_, 4);
lean_dec(v_fvarId_1701_);
v___x_1715_ = lean_box(0);
return v___x_1715_;
}
else
{
if (v_persistent_1711_ == 0)
{
if (lean_obj_tag(v_objs_x3f_1712_) == 0)
{
if (lean_ptr_tag(v_k_1713_) == 4)
{
lean_object* v_cases_1716_; uint8_t v___x_1717_; 
v_cases_1716_ = lean_ctor_get(v_k_1713_, 0);
lean_inc_ref(v_cases_1716_);
v___x_1717_ = l_Lean_instBEqFVarId_beq(v_fvarId_1701_, v_x_1667_);
lean_dec(v_fvarId_1701_);
if (v___x_1717_ == 0)
{
lean_object* v___x_1718_; 
lean_dec_ref(v_cases_1716_);
lean_dec_ref_known(v_k_1713_, 1);
lean_dec(v_n_1709_);
lean_dec_ref_known(v_k_1704_, 4);
lean_dec(v_fvarId_1708_);
v___x_1718_ = lean_box(0);
return v___x_1718_;
}
else
{
uint8_t v___x_1719_; 
v___x_1719_ = l_Lean_instBEqFVarId_beq(v_fvarId_1708_, v_root_1666_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; 
lean_dec_ref(v_cases_1716_);
lean_dec_ref_known(v_k_1713_, 1);
lean_dec(v_n_1709_);
lean_dec_ref_known(v_k_1704_, 4);
lean_dec(v_fvarId_1708_);
v___x_1720_ = lean_box(0);
return v___x_1720_;
}
else
{
lean_object* v_typeName_1721_; lean_object* v_resultType_1722_; lean_object* v_discr_1723_; lean_object* v_alts_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1764_; 
v_typeName_1721_ = lean_ctor_get(v_cases_1716_, 0);
v_resultType_1722_ = lean_ctor_get(v_cases_1716_, 1);
v_discr_1723_ = lean_ctor_get(v_cases_1716_, 2);
v_alts_1724_ = lean_ctor_get(v_cases_1716_, 3);
v_isSharedCheck_1764_ = !lean_is_exclusive(v_cases_1716_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1726_ = v_cases_1716_;
v_isShared_1727_ = v_isSharedCheck_1764_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_alts_1724_);
lean_inc(v_discr_1723_);
lean_inc(v_resultType_1722_);
lean_inc(v_typeName_1721_);
lean_dec(v_cases_1716_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1764_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
uint8_t v___x_1728_; 
v___x_1728_ = l_Lean_instBEqFVarId_beq(v_discr_1723_, v_x_1667_);
if (v___x_1728_ == 0)
{
lean_object* v___x_1729_; 
lean_del_object(v___x_1726_);
lean_dec_ref(v_alts_1724_);
lean_dec(v_discr_1723_);
lean_dec_ref(v_resultType_1722_);
lean_dec(v_typeName_1721_);
lean_dec_ref_known(v_k_1713_, 1);
lean_dec(v_n_1709_);
lean_dec(v_fvarId_1708_);
lean_dec_ref_known(v_k_1704_, 4);
v___x_1729_ = lean_box(0);
return v___x_1729_;
}
else
{
lean_object* v___x_1730_; lean_object* v___x_1731_; uint8_t v___x_1732_; 
v___x_1730_ = lean_array_get_size(v_alts_1724_);
v___x_1731_ = lean_unsigned_to_nat(2u);
v___x_1732_ = lean_nat_dec_eq(v___x_1730_, v___x_1731_);
if (v___x_1732_ == 0)
{
lean_object* v___x_1733_; 
lean_del_object(v___x_1726_);
lean_dec_ref(v_alts_1724_);
lean_dec(v_discr_1723_);
lean_dec_ref(v_resultType_1722_);
lean_dec(v_typeName_1721_);
lean_dec_ref_known(v_k_1713_, 1);
lean_dec(v_n_1709_);
lean_dec(v_fvarId_1708_);
lean_dec_ref_known(v_k_1704_, 4);
v___x_1733_ = lean_box(0);
return v___x_1733_;
}
else
{
lean_object* v___x_1734_; size_t v_sz_1735_; size_t v___x_1736_; lean_object* v___x_1737_; 
v___x_1734_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before___closed__0));
v_sz_1735_ = lean_array_size(v_alts_1724_);
v___x_1736_ = ((size_t)0ULL);
v___x_1737_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before_spec__0(v_k_1704_, v_x_1667_, v_k_1713_, v_fvarId_1708_, v_n_1709_, v_check_1710_, v_persistent_1711_, v_objs_x3f_1712_, v_alts_1724_, v_sz_1735_, v___x_1736_, v___x_1734_);
if (!lean_is_scalar(v___x_1737_))
{
lean_object* v_val_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1763_; 
v_val_1739_ = lean_ctor_get(v___x_1737_, 0);
v_isSharedCheck_1763_ = !lean_is_exclusive(v___x_1737_);
if (v_isSharedCheck_1763_ == 0)
{
v___x_1741_ = v___x_1737_;
v_isShared_1742_ = v_isSharedCheck_1763_;
goto v_resetjp_1740_;
}
else
{
lean_inc(v_val_1739_);
lean_dec(v___x_1737_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1763_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
size_t v___x_1743_; size_t v___x_1744_; uint8_t v___x_1745_; 
v___x_1743_ = lean_ptr_addr(v_alts_1724_);
lean_dec_ref(v_alts_1724_);
v___x_1744_ = lean_ptr_addr(v_val_1739_);
v___x_1745_ = lean_usize_dec_eq(v___x_1743_, v___x_1744_);
if (v___x_1745_ == 0)
{
lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1758_; 
v_isSharedCheck_1758_ = !lean_is_exclusive(v_k_1713_);
if (v_isSharedCheck_1758_ == 0)
{
lean_object* v_unused_1759_; 
v_unused_1759_ = lean_ctor_get(v_k_1713_, 0);
lean_dec(v_unused_1759_);
v___x_1747_ = v_k_1713_;
v_isShared_1748_ = v_isSharedCheck_1758_;
goto v_resetjp_1746_;
}
else
{
lean_dec(v_k_1713_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1758_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1750_; 
if (v_isShared_1727_ == 0)
{
lean_ctor_set(v___x_1726_, 3, v_val_1739_);
v___x_1750_ = v___x_1726_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v_typeName_1721_);
lean_ctor_set(v_reuseFailAlloc_1757_, 1, v_resultType_1722_);
lean_ctor_set(v_reuseFailAlloc_1757_, 2, v_discr_1723_);
lean_ctor_set(v_reuseFailAlloc_1757_, 3, v_val_1739_);
v___x_1750_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
lean_object* v___x_1752_; 
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1750_);
v___x_1752_ = v___x_1747_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1750_);
v___x_1752_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
lean_object* v___x_1754_; 
if (v_isShared_1742_ == 0)
{
lean_ctor_set(v___x_1741_, 0, v___x_1752_);
v___x_1754_ = v___x_1741_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v___x_1752_);
v___x_1754_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
return v___x_1754_;
}
}
}
}
}
else
{
lean_object* v___x_1761_; 
lean_dec(v_val_1739_);
lean_del_object(v___x_1726_);
lean_dec(v_discr_1723_);
lean_dec_ref(v_resultType_1722_);
lean_dec(v_typeName_1721_);
if (v_isShared_1742_ == 0)
{
lean_ctor_set(v___x_1741_, 0, v_k_1713_);
v___x_1761_ = v___x_1741_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v_k_1713_);
v___x_1761_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
return v___x_1761_;
}
}
}
}
else
{
lean_object* v___x_1738_; 
lean_del_object(v___x_1726_);
lean_dec_ref(v_alts_1724_);
lean_dec(v_discr_1723_);
lean_dec_ref(v_resultType_1722_);
lean_dec(v_typeName_1721_);
lean_dec_ref_known(v_k_1713_, 1);
v___x_1738_ = lean_box(0);
return v___x_1738_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1765_; 
lean_dec_ref(v_k_1713_);
lean_dec(v_n_1709_);
lean_dec(v_fvarId_1708_);
lean_dec_ref_known(v_k_1704_, 4);
lean_dec(v_fvarId_1701_);
v___x_1765_ = lean_box(0);
return v___x_1765_;
}
}
else
{
lean_object* v___x_1766_; 
lean_dec_ref(v_k_1713_);
lean_dec(v_objs_x3f_1712_);
lean_dec(v_n_1709_);
lean_dec(v_fvarId_1708_);
lean_dec_ref_known(v_k_1704_, 4);
lean_dec(v_fvarId_1701_);
v___x_1766_ = lean_box(0);
return v___x_1766_;
}
}
else
{
lean_object* v___x_1767_; 
lean_dec_ref(v_k_1713_);
lean_dec(v_objs_x3f_1712_);
lean_dec(v_n_1709_);
lean_dec(v_fvarId_1708_);
lean_dec_ref_known(v_k_1704_, 4);
lean_dec(v_fvarId_1701_);
v___x_1767_ = lean_box(0);
return v___x_1767_;
}
}
}
else
{
lean_object* v___x_1768_; 
lean_dec_ref(v_k_1704_);
lean_dec(v_fvarId_1701_);
v___x_1768_ = lean_box(0);
return v___x_1768_;
}
}
else
{
lean_object* v___x_1769_; 
lean_dec_ref(v_k_1704_);
lean_dec(v_fvarId_1701_);
v___x_1769_ = lean_box(0);
return v___x_1769_;
}
}
}
else
{
lean_object* v___x_1770_; 
lean_dec_ref(v_code_1668_);
v___x_1770_ = lean_box(0);
return v___x_1770_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before___boxed(lean_object* v_root_1771_, lean_object* v_x_1772_, lean_object* v_code_1773_){
_start:
{
lean_object* v_res_1774_; 
v_res_1774_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before(v_root_1771_, v_x_1772_, v_code_1773_);
lean_dec(v_x_1772_);
lean_dec(v_root_1771_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f(lean_object* v_d_1775_, lean_object* v_k_1776_){
_start:
{
lean_object* v_value_1777_; 
v_value_1777_ = lean_ctor_get(v_d_1775_, 3);
if (lean_obj_tag(v_value_1777_) == 6)
{
lean_object* v_fvarId_1778_; lean_object* v_var_1779_; lean_object* v___x_1780_; 
v_fvarId_1778_ = lean_ctor_get(v_d_1775_, 0);
v_var_1779_ = lean_ctor_get(v_value_1777_, 1);
v___x_1780_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f_before(v_var_1779_, v_fvarId_1778_, v_k_1776_);
return v___x_1780_;
}
else
{
lean_object* v___x_1781_; 
lean_dec_ref(v_k_1776_);
v___x_1781_ = lean_box(0);
return v___x_1781_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f___boxed(lean_object* v_d_1782_, lean_object* v_k_1783_){
_start:
{
lean_object* v_res_1784_; 
v_res_1784_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f(v_d_1782_, v_k_1783_);
lean_dec_ref(v_d_1782_);
return v_res_1784_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(lean_object* v_a_1785_, lean_object* v_x_1786_){
_start:
{
if (!lean_is_scalar(v_x_1786_))
{
lean_object* v_key_1788_; lean_object* v_tail_1789_; uint8_t v___x_1790_; 
v_key_1788_ = lean_ctor_get(v_x_1786_, 0);
v_tail_1789_ = lean_ctor_get(v_x_1786_, 2);
v___x_1790_ = l_Lean_instBEqFVarId_beq(v_key_1788_, v_a_1785_);
if (v___x_1790_ == 0)
{
v_x_1786_ = v_tail_1789_;
goto _start;
}
else
{
return v___x_1790_;
}
}
else
{
uint8_t v___x_1787_; 
v___x_1787_ = 0;
return v___x_1787_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg___boxed(lean_object* v_a_1792_, lean_object* v_x_1793_){
_start:
{
uint8_t v_res_1794_; lean_object* v_r_1795_; 
v_res_1794_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_1792_, v_x_1793_);
lean_dec(v_x_1793_);
lean_dec(v_a_1792_);
v_r_1795_ = lean_box(v_res_1794_);
return v_r_1795_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(lean_object* v_m_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v_buckets_1798_; lean_object* v___x_1799_; uint64_t v___x_1800_; uint64_t v___x_1801_; uint64_t v___x_1802_; uint64_t v_fold_1803_; uint64_t v___x_1804_; uint64_t v___x_1805_; uint64_t v___x_1806_; size_t v___x_1807_; size_t v___x_1808_; size_t v___x_1809_; size_t v___x_1810_; size_t v___x_1811_; lean_object* v___x_1812_; uint8_t v___x_1813_; 
v_buckets_1798_ = lean_ctor_get(v_m_1796_, 1);
v___x_1799_ = lean_array_get_size(v_buckets_1798_);
v___x_1800_ = l_Lean_instHashableFVarId_hash(v_a_1797_);
v___x_1801_ = 32ULL;
v___x_1802_ = lean_uint64_shift_right(v___x_1800_, v___x_1801_);
v_fold_1803_ = lean_uint64_xor(v___x_1800_, v___x_1802_);
v___x_1804_ = 16ULL;
v___x_1805_ = lean_uint64_shift_right(v_fold_1803_, v___x_1804_);
v___x_1806_ = lean_uint64_xor(v_fold_1803_, v___x_1805_);
v___x_1807_ = lean_uint64_to_usize(v___x_1806_);
v___x_1808_ = lean_usize_of_nat(v___x_1799_);
v___x_1809_ = ((size_t)1ULL);
v___x_1810_ = lean_usize_sub(v___x_1808_, v___x_1809_);
v___x_1811_ = lean_usize_land(v___x_1807_, v___x_1810_);
v___x_1812_ = lean_array_uget_borrowed(v_buckets_1798_, v___x_1811_);
v___x_1813_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_1797_, v___x_1812_);
return v___x_1813_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg___boxed(lean_object* v_m_1814_, lean_object* v_a_1815_){
_start:
{
uint8_t v_res_1816_; lean_object* v_r_1817_; 
v_res_1816_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_m_1814_, v_a_1815_);
lean_dec(v_a_1815_);
lean_dec_ref(v_m_1814_);
v_r_1817_ = lean_box(v_res_1816_);
return v_r_1817_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(lean_object* v_n_1818_, lean_object* v_v_x3f_1819_){
_start:
{
lean_object* v___y_1821_; 
if (!lean_is_scalar(v_v_x3f_1819_))
{
lean_object* v_val_1825_; 
v_val_1825_ = lean_ctor_get(v_v_x3f_1819_, 0);
v___y_1821_ = v_val_1825_;
goto v___jp_1820_;
}
else
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_unsigned_to_nat(0u);
v___y_1821_ = v___x_1824_;
goto v___jp_1820_;
}
v___jp_1820_:
{
lean_object* v___x_1822_; lean_object* v___x_1823_; 
v___x_1822_ = lean_nat_add(v___y_1821_, v_n_1818_);
v___x_1823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
return v___x_1823_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0___boxed(lean_object* v_n_1826_, lean_object* v_v_x3f_1827_){
_start:
{
lean_object* v_res_1828_; 
v_res_1828_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_1826_, v_v_x3f_1827_);
lean_dec(v_v_x3f_1827_);
lean_dec(v_n_1826_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(lean_object* v_n_1829_, lean_object* v_a_1830_, lean_object* v_x_1831_){
_start:
{
if (!lean_is_scalar(v_x_1831_))
{
lean_object* v_key_1836_; lean_object* v_value_1837_; lean_object* v_tail_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1853_; 
v_key_1836_ = lean_ctor_get(v_x_1831_, 0);
v_value_1837_ = lean_ctor_get(v_x_1831_, 1);
v_tail_1838_ = lean_ctor_get(v_x_1831_, 2);
v_isSharedCheck_1853_ = !lean_is_exclusive(v_x_1831_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1840_ = v_x_1831_;
v_isShared_1841_ = v_isSharedCheck_1853_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_tail_1838_);
lean_inc(v_value_1837_);
lean_inc(v_key_1836_);
lean_dec(v_x_1831_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1853_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
uint8_t v___x_1842_; 
v___x_1842_ = l_Lean_instBEqFVarId_beq(v_key_1836_, v_a_1830_);
if (v___x_1842_ == 0)
{
lean_object* v_tail_1843_; lean_object* v___x_1845_; 
v_tail_1843_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_1829_, v_a_1830_, v_tail_1838_);
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 2, v_tail_1843_);
v___x_1845_ = v___x_1840_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v_key_1836_);
lean_ctor_set(v_reuseFailAlloc_1846_, 1, v_value_1837_);
lean_ctor_set(v_reuseFailAlloc_1846_, 2, v_tail_1843_);
v___x_1845_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
return v___x_1845_;
}
}
else
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v_val_1849_; lean_object* v___x_1851_; 
lean_dec(v_key_1836_);
v___x_1847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1847_, 0, v_value_1837_);
v___x_1848_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_1829_, v___x_1847_);
lean_dec_ref_known(v___x_1847_, 1);
v_val_1849_ = lean_ctor_get(v___x_1848_, 0);
lean_inc(v_val_1849_);
lean_dec(v___x_1848_);
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 1, v_val_1849_);
lean_ctor_set(v___x_1840_, 0, v_a_1830_);
v___x_1851_ = v___x_1840_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_a_1830_);
lean_ctor_set(v_reuseFailAlloc_1852_, 1, v_val_1849_);
lean_ctor_set(v_reuseFailAlloc_1852_, 2, v_tail_1838_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
return v___x_1851_;
}
}
}
}
else
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v_val_1834_; lean_object* v___x_1835_; 
v___x_1832_ = lean_box(0);
v___x_1833_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_1829_, v___x_1832_);
v_val_1834_ = lean_ctor_get(v___x_1833_, 0);
lean_inc(v_val_1834_);
lean_dec(v___x_1833_);
v___x_1835_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1835_, 0, v_a_1830_);
lean_ctor_set(v___x_1835_, 1, v_val_1834_);
lean_ctor_set(v___x_1835_, 2, v_x_1831_);
return v___x_1835_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___boxed(lean_object* v_n_1854_, lean_object* v_a_1855_, lean_object* v_x_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_1854_, v_a_1855_, v_x_1856_);
lean_dec(v_n_1854_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(lean_object* v_x_1858_, lean_object* v_x_1859_){
_start:
{
if (!lean_is_scalar(v_x_1859_))
{
lean_object* v_key_1860_; lean_object* v_value_1861_; lean_object* v_tail_1862_; lean_object* v___x_1864_; uint8_t v_isShared_1865_; uint8_t v_isSharedCheck_1885_; 
v_key_1860_ = lean_ctor_get(v_x_1859_, 0);
v_value_1861_ = lean_ctor_get(v_x_1859_, 1);
v_tail_1862_ = lean_ctor_get(v_x_1859_, 2);
v_isSharedCheck_1885_ = !lean_is_exclusive(v_x_1859_);
if (v_isSharedCheck_1885_ == 0)
{
v___x_1864_ = v_x_1859_;
v_isShared_1865_ = v_isSharedCheck_1885_;
goto v_resetjp_1863_;
}
else
{
lean_inc(v_tail_1862_);
lean_inc(v_value_1861_);
lean_inc(v_key_1860_);
lean_dec(v_x_1859_);
v___x_1864_ = lean_box(0);
v_isShared_1865_ = v_isSharedCheck_1885_;
goto v_resetjp_1863_;
}
v_resetjp_1863_:
{
lean_object* v___x_1866_; uint64_t v___x_1867_; uint64_t v___x_1868_; uint64_t v___x_1869_; uint64_t v_fold_1870_; uint64_t v___x_1871_; uint64_t v___x_1872_; uint64_t v___x_1873_; size_t v___x_1874_; size_t v___x_1875_; size_t v___x_1876_; size_t v___x_1877_; size_t v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1881_; 
v___x_1866_ = lean_array_get_size(v_x_1858_);
v___x_1867_ = l_Lean_instHashableFVarId_hash(v_key_1860_);
v___x_1868_ = 32ULL;
v___x_1869_ = lean_uint64_shift_right(v___x_1867_, v___x_1868_);
v_fold_1870_ = lean_uint64_xor(v___x_1867_, v___x_1869_);
v___x_1871_ = 16ULL;
v___x_1872_ = lean_uint64_shift_right(v_fold_1870_, v___x_1871_);
v___x_1873_ = lean_uint64_xor(v_fold_1870_, v___x_1872_);
v___x_1874_ = lean_uint64_to_usize(v___x_1873_);
v___x_1875_ = lean_usize_of_nat(v___x_1866_);
v___x_1876_ = ((size_t)1ULL);
v___x_1877_ = lean_usize_sub(v___x_1875_, v___x_1876_);
v___x_1878_ = lean_usize_land(v___x_1874_, v___x_1877_);
v___x_1879_ = lean_array_uget_borrowed(v_x_1858_, v___x_1878_);
lean_inc(v___x_1879_);
if (v_isShared_1865_ == 0)
{
lean_ctor_set(v___x_1864_, 2, v___x_1879_);
v___x_1881_ = v___x_1864_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v_key_1860_);
lean_ctor_set(v_reuseFailAlloc_1884_, 1, v_value_1861_);
lean_ctor_set(v_reuseFailAlloc_1884_, 2, v___x_1879_);
v___x_1881_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
lean_object* v___x_1882_; 
v___x_1882_ = lean_array_uset(v_x_1858_, v___x_1878_, v___x_1881_);
v_x_1858_ = v___x_1882_;
v_x_1859_ = v_tail_1862_;
goto _start;
}
}
}
else
{
return v_x_1858_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(lean_object* v_i_1886_, lean_object* v_source_1887_, lean_object* v_target_1888_){
_start:
{
lean_object* v___x_1889_; uint8_t v___x_1890_; 
v___x_1889_ = lean_array_get_size(v_source_1887_);
v___x_1890_ = lean_nat_dec_lt(v_i_1886_, v___x_1889_);
if (v___x_1890_ == 0)
{
lean_dec_ref(v_source_1887_);
lean_dec(v_i_1886_);
return v_target_1888_;
}
else
{
lean_object* v_xs_1891_; lean_object* v_es_1892_; lean_object* v___x_1893_; lean_object* v_source_1894_; lean_object* v_target_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; 
v_xs_1891_ = lean_ensure_exclusive_array(v_source_1887_);
v_es_1892_ = lean_array_fget_borrowed(v_xs_1891_, v_i_1886_);
v___x_1893_ = lean_box(0);
v_source_1894_ = lean_array_fset_exclusive_no_dec(v_xs_1891_, v_i_1886_, v___x_1893_);
v_target_1895_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(v_target_1888_, v_es_1892_);
v___x_1896_ = lean_unsigned_to_nat(1u);
v___x_1897_ = lean_nat_add(v_i_1886_, v___x_1896_);
lean_dec(v_i_1886_);
v_i_1886_ = v___x_1897_;
v_source_1887_ = v_source_1894_;
v_target_1888_ = v_target_1895_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(lean_object* v_data_1899_){
_start:
{
lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v_nbuckets_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1900_ = lean_array_get_size(v_data_1899_);
v___x_1901_ = lean_unsigned_to_nat(2u);
v_nbuckets_1902_ = lean_nat_mul(v___x_1900_, v___x_1901_);
v___x_1903_ = lean_unsigned_to_nat(0u);
v___x_1904_ = lean_box(0);
v___x_1905_ = lean_mk_array(v_nbuckets_1902_, v___x_1904_);
v___x_1906_ = lean_array_propagate_mark(v_data_1899_, v___x_1905_);
v___x_1907_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(v___x_1903_, v_data_1899_, v___x_1906_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(lean_object* v_n_1908_, lean_object* v_m_1909_, lean_object* v_a_1910_){
_start:
{
lean_object* v_size_1911_; lean_object* v_buckets_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1960_; 
v_size_1911_ = lean_ctor_get(v_m_1909_, 0);
v_buckets_1912_ = lean_ctor_get(v_m_1909_, 1);
v_isSharedCheck_1960_ = !lean_is_exclusive(v_m_1909_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1914_ = v_m_1909_;
v_isShared_1915_ = v_isSharedCheck_1960_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_buckets_1912_);
lean_inc(v_size_1911_);
lean_dec(v_m_1909_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1960_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; uint64_t v___x_1917_; uint64_t v___x_1918_; uint64_t v___x_1919_; uint64_t v_fold_1920_; uint64_t v___x_1921_; uint64_t v___x_1922_; uint64_t v___x_1923_; size_t v___x_1924_; size_t v___x_1925_; size_t v___x_1926_; size_t v___x_1927_; size_t v___x_1928_; lean_object* v_bkt_1929_; uint8_t v___x_1930_; 
v___x_1916_ = lean_array_get_size(v_buckets_1912_);
v___x_1917_ = l_Lean_instHashableFVarId_hash(v_a_1910_);
v___x_1918_ = 32ULL;
v___x_1919_ = lean_uint64_shift_right(v___x_1917_, v___x_1918_);
v_fold_1920_ = lean_uint64_xor(v___x_1917_, v___x_1919_);
v___x_1921_ = 16ULL;
v___x_1922_ = lean_uint64_shift_right(v_fold_1920_, v___x_1921_);
v___x_1923_ = lean_uint64_xor(v_fold_1920_, v___x_1922_);
v___x_1924_ = lean_uint64_to_usize(v___x_1923_);
v___x_1925_ = lean_usize_of_nat(v___x_1916_);
v___x_1926_ = ((size_t)1ULL);
v___x_1927_ = lean_usize_sub(v___x_1925_, v___x_1926_);
v___x_1928_ = lean_usize_land(v___x_1924_, v___x_1927_);
v_bkt_1929_ = lean_array_uget_borrowed(v_buckets_1912_, v___x_1928_);
v___x_1930_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_1910_, v_bkt_1929_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; lean_object* v_size_x27_1932_; lean_object* v___x_1933_; lean_object* v_buckets_x27_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; uint8_t v___x_1940_; 
v___x_1931_ = lean_unsigned_to_nat(1u);
v_size_x27_1932_ = lean_nat_add(v_size_1911_, v___x_1931_);
lean_dec(v_size_1911_);
lean_inc(v_bkt_1929_);
v___x_1933_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1933_, 0, v_a_1910_);
lean_ctor_set(v___x_1933_, 1, v_n_1908_);
lean_ctor_set(v___x_1933_, 2, v_bkt_1929_);
v_buckets_x27_1934_ = lean_array_uset(v_buckets_1912_, v___x_1928_, v___x_1933_);
v___x_1935_ = lean_unsigned_to_nat(4u);
v___x_1936_ = lean_nat_mul(v_size_x27_1932_, v___x_1935_);
v___x_1937_ = lean_unsigned_to_nat(3u);
v___x_1938_ = lean_nat_div(v___x_1936_, v___x_1937_);
lean_dec(v___x_1936_);
v___x_1939_ = lean_array_get_size(v_buckets_x27_1934_);
v___x_1940_ = lean_nat_dec_le(v___x_1938_, v___x_1939_);
lean_dec(v___x_1938_);
if (v___x_1940_ == 0)
{
lean_object* v_val_1941_; lean_object* v___x_1943_; 
v_val_1941_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_buckets_x27_1934_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 1, v_val_1941_);
lean_ctor_set(v___x_1914_, 0, v_size_x27_1932_);
v___x_1943_ = v___x_1914_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_size_x27_1932_);
lean_ctor_set(v_reuseFailAlloc_1944_, 1, v_val_1941_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
else
{
lean_object* v___x_1946_; 
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 1, v_buckets_x27_1934_);
lean_ctor_set(v___x_1914_, 0, v_size_x27_1932_);
v___x_1946_ = v___x_1914_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v_size_x27_1932_);
lean_ctor_set(v_reuseFailAlloc_1947_, 1, v_buckets_x27_1934_);
v___x_1946_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
return v___x_1946_;
}
}
}
else
{
lean_object* v___x_1948_; lean_object* v_buckets_x27_1949_; lean_object* v_bkt_x27_1950_; lean_object* v___y_1952_; uint8_t v___x_1957_; 
lean_inc(v_bkt_1929_);
v___x_1948_ = lean_box(0);
v_buckets_x27_1949_ = lean_array_uset(v_buckets_1912_, v___x_1928_, v___x_1948_);
lean_inc(v_a_1910_);
v_bkt_x27_1950_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_1908_, v_a_1910_, v_bkt_1929_);
lean_dec(v_n_1908_);
v___x_1957_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_1910_, v_bkt_x27_1950_);
lean_dec(v_a_1910_);
if (v___x_1957_ == 0)
{
lean_object* v___x_1958_; lean_object* v___x_1959_; 
v___x_1958_ = lean_unsigned_to_nat(1u);
v___x_1959_ = lean_nat_sub(v_size_1911_, v___x_1958_);
lean_dec(v_size_1911_);
v___y_1952_ = v___x_1959_;
goto v___jp_1951_;
}
else
{
v___y_1952_ = v_size_1911_;
goto v___jp_1951_;
}
v___jp_1951_:
{
lean_object* v___x_1953_; lean_object* v___x_1955_; 
v___x_1953_ = lean_array_uset(v_buckets_x27_1949_, v___x_1928_, v_bkt_x27_1950_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 1, v___x_1953_);
lean_ctor_set(v___x_1914_, 0, v___y_1952_);
v___x_1955_ = v___x_1914_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___y_1952_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v___x_1953_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(lean_object* v_m_1961_, lean_object* v_a_1962_, lean_object* v_b_1963_){
_start:
{
lean_object* v_size_1964_; lean_object* v_buckets_1965_; lean_object* v___x_1966_; uint64_t v___x_1967_; uint64_t v___x_1968_; uint64_t v___x_1969_; uint64_t v_fold_1970_; uint64_t v___x_1971_; uint64_t v___x_1972_; uint64_t v___x_1973_; size_t v___x_1974_; size_t v___x_1975_; size_t v___x_1976_; size_t v___x_1977_; size_t v___x_1978_; lean_object* v_bkt_1979_; uint8_t v___x_1980_; 
v_size_1964_ = lean_ctor_get(v_m_1961_, 0);
v_buckets_1965_ = lean_ctor_get(v_m_1961_, 1);
v___x_1966_ = lean_array_get_size(v_buckets_1965_);
v___x_1967_ = l_Lean_instHashableFVarId_hash(v_a_1962_);
v___x_1968_ = 32ULL;
v___x_1969_ = lean_uint64_shift_right(v___x_1967_, v___x_1968_);
v_fold_1970_ = lean_uint64_xor(v___x_1967_, v___x_1969_);
v___x_1971_ = 16ULL;
v___x_1972_ = lean_uint64_shift_right(v_fold_1970_, v___x_1971_);
v___x_1973_ = lean_uint64_xor(v_fold_1970_, v___x_1972_);
v___x_1974_ = lean_uint64_to_usize(v___x_1973_);
v___x_1975_ = lean_usize_of_nat(v___x_1966_);
v___x_1976_ = ((size_t)1ULL);
v___x_1977_ = lean_usize_sub(v___x_1975_, v___x_1976_);
v___x_1978_ = lean_usize_land(v___x_1974_, v___x_1977_);
v_bkt_1979_ = lean_array_uget_borrowed(v_buckets_1965_, v___x_1978_);
v___x_1980_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_1962_, v_bkt_1979_);
if (v___x_1980_ == 0)
{
lean_object* v___x_1982_; uint8_t v_isShared_1983_; uint8_t v_isSharedCheck_2001_; 
lean_inc_ref(v_buckets_1965_);
lean_inc(v_size_1964_);
v_isSharedCheck_2001_ = !lean_is_exclusive(v_m_1961_);
if (v_isSharedCheck_2001_ == 0)
{
lean_object* v_unused_2002_; lean_object* v_unused_2003_; 
v_unused_2002_ = lean_ctor_get(v_m_1961_, 1);
lean_dec(v_unused_2002_);
v_unused_2003_ = lean_ctor_get(v_m_1961_, 0);
lean_dec(v_unused_2003_);
v___x_1982_ = v_m_1961_;
v_isShared_1983_ = v_isSharedCheck_2001_;
goto v_resetjp_1981_;
}
else
{
lean_dec(v_m_1961_);
v___x_1982_ = lean_box(0);
v_isShared_1983_ = v_isSharedCheck_2001_;
goto v_resetjp_1981_;
}
v_resetjp_1981_:
{
lean_object* v___x_1984_; lean_object* v_size_x27_1985_; lean_object* v___x_1986_; lean_object* v_buckets_x27_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1984_ = lean_unsigned_to_nat(1u);
v_size_x27_1985_ = lean_nat_add(v_size_1964_, v___x_1984_);
lean_dec(v_size_1964_);
lean_inc(v_bkt_1979_);
v___x_1986_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1986_, 0, v_a_1962_);
lean_ctor_set(v___x_1986_, 1, v_b_1963_);
lean_ctor_set(v___x_1986_, 2, v_bkt_1979_);
v_buckets_x27_1987_ = lean_array_uset(v_buckets_1965_, v___x_1978_, v___x_1986_);
v___x_1988_ = lean_unsigned_to_nat(4u);
v___x_1989_ = lean_nat_mul(v_size_x27_1985_, v___x_1988_);
v___x_1990_ = lean_unsigned_to_nat(3u);
v___x_1991_ = lean_nat_div(v___x_1989_, v___x_1990_);
lean_dec(v___x_1989_);
v___x_1992_ = lean_array_get_size(v_buckets_x27_1987_);
v___x_1993_ = lean_nat_dec_le(v___x_1991_, v___x_1992_);
lean_dec(v___x_1991_);
if (v___x_1993_ == 0)
{
lean_object* v_val_1994_; lean_object* v___x_1996_; 
v_val_1994_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_buckets_x27_1987_);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 1, v_val_1994_);
lean_ctor_set(v___x_1982_, 0, v_size_x27_1985_);
v___x_1996_ = v___x_1982_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_1997_; 
v_reuseFailAlloc_1997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1997_, 0, v_size_x27_1985_);
lean_ctor_set(v_reuseFailAlloc_1997_, 1, v_val_1994_);
v___x_1996_ = v_reuseFailAlloc_1997_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
return v___x_1996_;
}
}
else
{
lean_object* v___x_1999_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 1, v_buckets_x27_1987_);
lean_ctor_set(v___x_1982_, 0, v_size_x27_1985_);
v___x_1999_ = v___x_1982_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v_size_x27_1985_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v_buckets_x27_1987_);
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
else
{
lean_dec(v_b_1963_);
lean_dec(v_a_1962_);
return v_m_1961_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(lean_object* v_msg_2004_){
_start:
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
v___x_2005_ = lean_unsigned_to_nat(0u);
v___x_2006_ = lean_panic_fn_borrowed(v___x_2005_, v_msg_2004_);
return v___x_2006_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2010_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__2));
v___x_2011_ = lean_unsigned_to_nat(11u);
v___x_2012_ = lean_unsigned_to_nat(163u);
v___x_2013_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__1));
v___x_2014_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__0));
v___x_2015_ = l_mkPanicMessageWithDecl(v___x_2014_, v___x_2013_, v___x_2012_, v___x_2011_, v___x_2010_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(lean_object* v_a_2016_, lean_object* v_x_2017_){
_start:
{
if (!lean_is_scalar(v_x_2017_))
{
lean_object* v_key_2020_; lean_object* v_value_2021_; lean_object* v_tail_2022_; uint8_t v___x_2023_; 
v_key_2020_ = lean_ctor_get(v_x_2017_, 0);
v_value_2021_ = lean_ctor_get(v_x_2017_, 1);
v_tail_2022_ = lean_ctor_get(v_x_2017_, 2);
v___x_2023_ = l_Lean_instBEqFVarId_beq(v_key_2020_, v_a_2016_);
if (v___x_2023_ == 0)
{
v_x_2017_ = v_tail_2022_;
goto _start;
}
else
{
lean_inc(v_value_2021_);
return v_value_2021_;
}
}
else
{
lean_object* v___x_2018_; lean_object* v___x_2019_; 
v___x_2018_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3);
v___x_2019_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(v___x_2018_);
return v___x_2019_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___boxed(lean_object* v_a_2025_, lean_object* v_x_2026_){
_start:
{
lean_object* v_res_2027_; 
v_res_2027_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(v_a_2025_, v_x_2026_);
lean_dec(v_x_2026_);
lean_dec(v_a_2025_);
return v_res_2027_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(lean_object* v_m_2028_, lean_object* v_a_2029_){
_start:
{
lean_object* v_buckets_2030_; lean_object* v___x_2031_; uint64_t v___x_2032_; uint64_t v___x_2033_; uint64_t v___x_2034_; uint64_t v_fold_2035_; uint64_t v___x_2036_; uint64_t v___x_2037_; uint64_t v___x_2038_; size_t v___x_2039_; size_t v___x_2040_; size_t v___x_2041_; size_t v___x_2042_; size_t v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; 
v_buckets_2030_ = lean_ctor_get(v_m_2028_, 1);
v___x_2031_ = lean_array_get_size(v_buckets_2030_);
v___x_2032_ = l_Lean_instHashableFVarId_hash(v_a_2029_);
v___x_2033_ = 32ULL;
v___x_2034_ = lean_uint64_shift_right(v___x_2032_, v___x_2033_);
v_fold_2035_ = lean_uint64_xor(v___x_2032_, v___x_2034_);
v___x_2036_ = 16ULL;
v___x_2037_ = lean_uint64_shift_right(v_fold_2035_, v___x_2036_);
v___x_2038_ = lean_uint64_xor(v_fold_2035_, v___x_2037_);
v___x_2039_ = lean_uint64_to_usize(v___x_2038_);
v___x_2040_ = lean_usize_of_nat(v___x_2031_);
v___x_2041_ = ((size_t)1ULL);
v___x_2042_ = lean_usize_sub(v___x_2040_, v___x_2041_);
v___x_2043_ = lean_usize_land(v___x_2039_, v___x_2042_);
v___x_2044_ = lean_array_uget_borrowed(v_buckets_2030_, v___x_2043_);
v___x_2045_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(v_a_2029_, v___x_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3___boxed(lean_object* v_m_2046_, lean_object* v_a_2047_){
_start:
{
lean_object* v_res_2048_; 
v_res_2048_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_m_2046_, v_a_2047_);
lean_dec(v_a_2047_);
lean_dec_ref(v_m_2046_);
return v_res_2048_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(lean_object* v_alt_2049_, lean_object* v_f_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v___y_2058_; 
switch(lean_ptr_tag(v_alt_2049_))
{
case 0:
{
lean_object* v_code_2065_; 
v_code_2065_ = lean_ctor_get(v_alt_2049_, 2);
lean_inc_ref(v_code_2065_);
v___y_2058_ = v_code_2065_;
goto v___jp_2057_;
}
case 1:
{
lean_object* v_code_2066_; 
v_code_2066_ = lean_ctor_get(v_alt_2049_, 1);
lean_inc_ref(v_code_2066_);
v___y_2058_ = v_code_2066_;
goto v___jp_2057_;
}
case 2:
{
lean_object* v_code_2067_; 
v_code_2067_ = lean_ctor_get(v_alt_2049_, 0);
lean_inc_ref(v_code_2067_);
v___y_2058_ = v_code_2067_;
goto v___jp_2057_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2057_:
{
lean_object* v___x_2059_; 
lean_inc(v___y_2055_);
lean_inc_ref(v___y_2054_);
lean_inc(v___y_2053_);
lean_inc_ref(v___y_2052_);
lean_inc(v___y_2051_);
v___x_2059_ = lean_apply_7(v_f_2050_, v___y_2058_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_, lean_box(0));
if (lean_ptr_tag(v___x_2059_) == 0)
{
lean_object* v_a_2060_; lean_object* v___x_2061_; uint8_t v_tag_2062_; 
v_a_2060_ = lean_ctor_get(v___x_2059_, 0);
lean_inc(v_a_2060_);
lean_dec_ref_known(v___x_2059_, 1);
v___x_2061_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_2049_, v_a_2060_);
v_tag_2062_ = 0;
struct lean_results_1 _res = {v___x_2061_, v_tag_2062_};
return _res;
}
else
{
lean_object* v_a_2063_; uint8_t v_tag_2064_; 
lean_dec_ref(v_alt_2049_);
v_a_2063_ = lean_ctor_get(v___x_2059_, 0);
lean_inc(v_a_2063_);
lean_dec_ref_known(v___x_2059_, 1);
v_tag_2064_ = 1;
struct lean_results_1 _res = {v_a_2063_, v_tag_2064_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg___boxed(lean_object* v_alt_2068_, lean_object* v_f_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
lean_object* v_res_2076_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_alt_2068_, v_f_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_);
v_res_2076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2076_, 0, _res.v0);
}
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v___y_2070_);
return v_res_2076_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0(void){
_start:
{
lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; 
v___x_2077_ = lean_box(0);
v___x_2078_ = lean_unsigned_to_nat(16u);
v___x_2079_ = lean_mk_array(v___x_2078_, v___x_2077_);
return v___x_2079_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1(void){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
v___x_2080_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0);
v___x_2081_ = lean_unsigned_to_nat(0u);
v___x_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
lean_ctor_set(v___x_2082_, 1, v___x_2080_);
return v___x_2082_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2(void){
_start:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; 
v___x_2083_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1);
v___x_2084_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2083_);
lean_ctor_set(v___x_2084_, 1, v___x_2083_);
lean_ctor_set(v___x_2084_, 2, v___x_2083_);
lean_ctor_set(v___x_2084_, 3, v___x_2083_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed(lean_object* v_x_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_){
_start:
{
lean_object* v_res_2092_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(v_x_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_);
v_res_2092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2092_, 0, _res.v0);
}
lean_dec(v___y_2090_);
lean_dec_ref(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v___y_2087_);
lean_dec(v___y_2086_);
return v_res_2092_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(lean_object* v_i_2093_, lean_object* v_as_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v___x_2101_; uint8_t v___x_2102_; 
v___x_2101_ = lean_array_get_size(v_as_2094_);
v___x_2102_ = lean_nat_dec_lt(v_i_2093_, v___x_2101_);
if (v___x_2102_ == 0)
{
uint8_t v_tag_2103_; 
lean_dec(v_i_2093_);
v_tag_2103_ = 0;
struct lean_results_1 _res = {v_as_2094_, v_tag_2103_};
return _res;
}
else
{
lean_object* v___f_2104_; lean_object* v_a_2105_; lean_object* v___y_2106_; uint8_t v___y_2107_; 
v___f_2104_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed), 7, 0);
v_a_2105_ = lean_array_fget_borrowed(v_as_2094_, v_i_2093_);
lean_inc(v_a_2105_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_a_2105_, v___f_2104_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
v___y_2106_ = _res.v0;
v___y_2107_ = _res.v1;
}
if (v___y_2107_ == 0)
{
size_t v___x_2108_; size_t v___x_2109_; uint8_t v___x_2110_; 
v___x_2108_ = lean_ptr_addr(v_a_2105_);
v___x_2109_ = lean_ptr_addr(v___y_2106_);
v___x_2110_ = lean_usize_dec_eq(v___x_2108_, v___x_2109_);
if (v___x_2110_ == 0)
{
lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
v___x_2111_ = lean_unsigned_to_nat(1u);
v___x_2112_ = lean_nat_add(v_i_2093_, v___x_2111_);
v___x_2113_ = lean_array_fset(v_as_2094_, v_i_2093_, v___y_2106_);
lean_dec(v_i_2093_);
v_i_2093_ = v___x_2112_;
v_as_2094_ = v___x_2113_;
goto _start;
}
else
{
lean_object* v___x_2116_; lean_object* v___x_2117_; 
lean_dec(v___y_2106_);
v___x_2116_ = lean_unsigned_to_nat(1u);
v___x_2117_ = lean_nat_add(v_i_2093_, v___x_2116_);
lean_dec(v_i_2093_);
v_i_2093_ = v___x_2117_;
goto _start;
}
}
else
{
uint8_t v_tag_2120_; 
lean_dec_ref(v_as_2094_);
lean_dec(v_i_2093_);
v_tag_2120_ = 1;
struct lean_results_1 _res = {v___y_2106_, v_tag_2120_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(lean_object* v_code_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_){
_start:
{
switch(lean_ptr_tag(v_code_2121_))
{
case 0:
{
lean_object* v_decl_2128_; lean_object* v_k_2129_; lean_object* v___y_2131_; lean_object* v___y_2150_; lean_object* v___x_2158_; 
v_decl_2128_ = lean_ctor_get(v_code_2121_, 0);
v_k_2129_ = lean_ctor_get(v_code_2121_, 1);
lean_inc_ref(v_k_2129_);
v___x_2158_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowProjectionChain_x3f(v_decl_2128_, v_k_2129_);
if (!lean_is_scalar(v___x_2158_))
{
lean_object* v_val_2159_; 
v_val_2159_ = lean_ctor_get(v___x_2158_, 0);
lean_inc(v_val_2159_);
lean_dec_ref_known(v___x_2158_, 1);
v___y_2150_ = v_val_2159_;
goto v___jp_2149_;
}
else
{
lean_inc_ref(v_k_2129_);
v___y_2150_ = v_k_2129_;
goto v___jp_2149_;
}
v___jp_2130_:
{
lean_object* v___x_2132_; 
lean_inc_ref(v___y_2131_);
lean_inc_ref(v_decl_2128_);
v___x_2132_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f(v_decl_2128_, v___y_2131_);
if (lean_obj_tag(v___x_2132_) == 1)
{
lean_object* v_val_2133_; lean_object* v___x_2134_; 
lean_dec_ref(v___y_2131_);
lean_dec_ref_known(v_code_2121_, 2);
v_val_2133_ = lean_ctor_get(v___x_2132_, 0);
lean_inc(v_val_2133_);
lean_dec_ref_known(v___x_2132_, 1);
lean_inc(v_a_2126_);
lean_inc_ref(v_a_2125_);
lean_inc(v_a_2124_);
lean_inc_ref(v_a_2123_);
v___x_2134_ = lean_apply_5(v_val_2133_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2134_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2134_);
lean_dec_ref(v___x_2134_);
return _res;
}
else
{
size_t v___x_2135_; size_t v___x_2136_; uint8_t v___x_2137_; 
lean_dec(v___x_2132_);
v___x_2135_ = lean_ptr_addr(v_k_2129_);
v___x_2136_ = lean_ptr_addr(v___y_2131_);
v___x_2137_ = lean_usize_dec_eq(v___x_2135_, v___x_2136_);
if (v___x_2137_ == 0)
{
lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2145_; 
lean_inc_ref(v_decl_2128_);
v_isSharedCheck_2145_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2145_ == 0)
{
lean_object* v_unused_2146_; lean_object* v_unused_2147_; 
v_unused_2146_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2146_);
v_unused_2147_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2147_);
v___x_2139_ = v_code_2121_;
v_isShared_2140_ = v_isSharedCheck_2145_;
goto v_resetjp_2138_;
}
else
{
lean_dec(v_code_2121_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2145_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
lean_object* v___x_2142_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 1, v___y_2131_);
v___x_2142_ = v___x_2139_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v_decl_2128_);
lean_ctor_set(v_reuseFailAlloc_2144_, 1, v___y_2131_);
v___x_2142_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
uint8_t v_tag_2143_; 
v_tag_2143_ = 0;
struct lean_results_1 _res = {v___x_2142_, v_tag_2143_};
return _res;
}
}
}
else
{
uint8_t v_tag_2148_; 
lean_dec_ref(v___y_2131_);
v_tag_2148_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2148_};
return _res;
}
}
}
v___jp_2149_:
{
lean_object* v___y_2151_; uint8_t v___y_2152_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v___y_2150_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2151_ = _res.v0;
v___y_2152_ = _res.v1;
}
if (v___y_2152_ == 0)
{
lean_object* v___x_2153_; 
lean_inc(v___y_2151_);
lean_inc_ref(v_decl_2128_);
v___x_2153_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceRefField_x3f(v_decl_2128_, v___y_2151_);
if (lean_obj_tag(v___x_2153_) == 1)
{
lean_object* v_val_2154_; lean_object* v___x_2155_; 
lean_dec(v___y_2151_);
lean_dec_ref_known(v_code_2121_, 2);
v_val_2154_ = lean_ctor_get(v___x_2153_, 0);
lean_inc(v_val_2154_);
lean_dec_ref_known(v___x_2153_, 1);
lean_inc(v_a_2126_);
lean_inc_ref(v_a_2125_);
lean_inc(v_a_2124_);
lean_inc_ref(v_a_2123_);
v___x_2155_ = lean_apply_5(v_val_2154_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2155_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2155_);
lean_dec_ref(v___x_2155_);
return _res;
}
else
{
lean_object* v___x_2156_; 
lean_dec(v___x_2153_);
lean_inc(v___y_2151_);
v___x_2156_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_borrowDiscr_x3f(v_decl_2128_, v___y_2151_);
if (!lean_is_scalar(v___x_2156_))
{
lean_object* v_val_2157_; 
lean_dec(v___y_2151_);
v_val_2157_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_val_2157_);
lean_dec_ref_known(v___x_2156_, 1);
v___y_2131_ = v_val_2157_;
goto v___jp_2130_;
}
else
{
v___y_2131_ = v___y_2151_;
goto v___jp_2130_;
}
}
}
else
{
lean_dec_ref_known(v_code_2121_, 2);
struct lean_results_1 _res = {v___y_2151_, v___y_2152_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_2160_; lean_object* v_k_2161_; lean_object* v_params_2162_; lean_object* v_type_2163_; lean_object* v_value_2164_; uint8_t v___x_2165_; lean_object* v___y_2166_; uint8_t v___y_2167_; 
v_decl_2160_ = lean_ctor_get(v_code_2121_, 0);
v_k_2161_ = lean_ctor_get(v_code_2121_, 1);
v_params_2162_ = lean_ctor_get(v_decl_2160_, 2);
v_type_2163_ = lean_ctor_get(v_decl_2160_, 3);
v_value_2164_ = lean_ctor_get(v_decl_2160_, 4);
v___x_2165_ = 1;
lean_inc_ref(v_value_2164_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_value_2164_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2166_ = _res.v0;
v___y_2167_ = _res.v1;
}
if (v___y_2167_ == 0)
{
lean_object* v___y_2168_; uint8_t v___y_2169_; 
lean_inc_ref(v_params_2162_);
lean_inc_ref(v_type_2163_);
lean_inc_ref(v_decl_2160_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2165_, v_decl_2160_, v_type_2163_, v_params_2162_, v___y_2166_, v_a_2124_);
v___y_2168_ = _res.v0;
v___y_2169_ = _res.v1;
}
if (v___y_2169_ == 0)
{
lean_object* v___y_2170_; uint8_t v___y_2171_; 
lean_inc_ref(v_k_2161_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2161_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (v___y_2171_ == 0)
{
size_t v___x_2172_; size_t v___x_2173_; uint8_t v___x_2174_; 
v___x_2172_ = lean_ptr_addr(v_k_2161_);
v___x_2173_ = lean_ptr_addr(v___y_2170_);
v___x_2174_ = lean_usize_dec_eq(v___x_2172_, v___x_2173_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2182_; 
v_isSharedCheck_2182_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2182_ == 0)
{
lean_object* v_unused_2183_; lean_object* v_unused_2184_; 
v_unused_2183_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2183_);
v_unused_2184_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2184_);
v___x_2176_ = v_code_2121_;
v_isShared_2177_ = v_isSharedCheck_2182_;
goto v_resetjp_2175_;
}
else
{
lean_dec(v_code_2121_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2182_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2179_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 1, v___y_2170_);
lean_ctor_set(v___x_2176_, 0, v___y_2168_);
v___x_2179_ = v___x_2176_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2181_; 
v_reuseFailAlloc_2181_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2181_, 0, v___y_2168_);
lean_ctor_set(v_reuseFailAlloc_2181_, 1, v___y_2170_);
v___x_2179_ = v_reuseFailAlloc_2181_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
uint8_t v_tag_2180_; 
v_tag_2180_ = 0;
struct lean_results_1 _res = {v___x_2179_, v_tag_2180_};
return _res;
}
}
}
else
{
size_t v___x_2185_; size_t v___x_2186_; uint8_t v___x_2187_; 
v___x_2185_ = lean_ptr_addr(v_decl_2160_);
v___x_2186_ = lean_ptr_addr(v___y_2168_);
v___x_2187_ = lean_usize_dec_eq(v___x_2185_, v___x_2186_);
if (v___x_2187_ == 0)
{
lean_object* v___x_2189_; uint8_t v_isShared_2190_; uint8_t v_isSharedCheck_2195_; 
v_isSharedCheck_2195_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2195_ == 0)
{
lean_object* v_unused_2196_; lean_object* v_unused_2197_; 
v_unused_2196_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2196_);
v_unused_2197_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2197_);
v___x_2189_ = v_code_2121_;
v_isShared_2190_ = v_isSharedCheck_2195_;
goto v_resetjp_2188_;
}
else
{
lean_dec(v_code_2121_);
v___x_2189_ = lean_box(0);
v_isShared_2190_ = v_isSharedCheck_2195_;
goto v_resetjp_2188_;
}
v_resetjp_2188_:
{
lean_object* v___x_2192_; 
if (v_isShared_2190_ == 0)
{
lean_ctor_set(v___x_2189_, 1, v___y_2170_);
lean_ctor_set(v___x_2189_, 0, v___y_2168_);
v___x_2192_ = v___x_2189_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2194_; 
v_reuseFailAlloc_2194_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2194_, 0, v___y_2168_);
lean_ctor_set(v_reuseFailAlloc_2194_, 1, v___y_2170_);
v___x_2192_ = v_reuseFailAlloc_2194_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
uint8_t v_tag_2193_; 
v_tag_2193_ = 0;
struct lean_results_1 _res = {v___x_2192_, v_tag_2193_};
return _res;
}
}
}
else
{
uint8_t v_tag_2198_; 
lean_dec(v___y_2170_);
lean_dec(v___y_2168_);
v_tag_2198_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2198_};
return _res;
}
}
}
else
{
lean_dec(v___y_2168_);
lean_dec_ref_known(v_code_2121_, 2);
struct lean_results_1 _res = {v___y_2170_, v___y_2171_};
return _res;
}
}
else
{
uint8_t v_tag_2199_; 
lean_dec_ref_known(v_code_2121_, 2);
v_tag_2199_ = 1;
struct lean_results_1 _res = {v___y_2168_, v_tag_2199_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2121_, 2);
struct lean_results_1 _res = {v___y_2166_, v___y_2167_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2200_; lean_object* v_typeName_2201_; lean_object* v_resultType_2202_; lean_object* v_discr_2203_; lean_object* v_alts_2204_; lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2228_; 
v_cases_2200_ = lean_ctor_get(v_code_2121_, 0);
lean_inc_ref(v_cases_2200_);
v_typeName_2201_ = lean_ctor_get(v_cases_2200_, 0);
v_resultType_2202_ = lean_ctor_get(v_cases_2200_, 1);
v_discr_2203_ = lean_ctor_get(v_cases_2200_, 2);
v_alts_2204_ = lean_ctor_get(v_cases_2200_, 3);
v_isSharedCheck_2228_ = !lean_is_exclusive(v_cases_2200_);
if (v_isSharedCheck_2228_ == 0)
{
v___x_2206_ = v_cases_2200_;
v_isShared_2207_ = v_isSharedCheck_2228_;
goto v_resetjp_2205_;
}
else
{
lean_inc(v_alts_2204_);
lean_inc(v_discr_2203_);
lean_inc(v_resultType_2202_);
lean_inc(v_typeName_2201_);
lean_dec(v_cases_2200_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2228_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v___x_2208_; lean_object* v___y_2209_; uint8_t v___y_2210_; 
v___x_2208_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_2204_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(v___x_2208_, v_alts_2204_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2209_ = _res.v0;
v___y_2210_ = _res.v1;
}
if (v___y_2210_ == 0)
{
size_t v___x_2211_; size_t v___x_2212_; uint8_t v___x_2213_; 
v___x_2211_ = lean_ptr_addr(v_alts_2204_);
lean_dec_ref(v_alts_2204_);
v___x_2212_ = lean_ptr_addr(v___y_2209_);
v___x_2213_ = lean_usize_dec_eq(v___x_2211_, v___x_2212_);
if (v___x_2213_ == 0)
{
lean_object* v___x_2215_; uint8_t v_isShared_2216_; uint8_t v_isSharedCheck_2224_; 
v_isSharedCheck_2224_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2224_ == 0)
{
lean_object* v_unused_2225_; 
v_unused_2225_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2225_);
v___x_2215_ = v_code_2121_;
v_isShared_2216_ = v_isSharedCheck_2224_;
goto v_resetjp_2214_;
}
else
{
lean_dec(v_code_2121_);
v___x_2215_ = lean_box(0);
v_isShared_2216_ = v_isSharedCheck_2224_;
goto v_resetjp_2214_;
}
v_resetjp_2214_:
{
lean_object* v___x_2218_; 
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 3, v___y_2209_);
v___x_2218_ = v___x_2206_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v_typeName_2201_);
lean_ctor_set(v_reuseFailAlloc_2223_, 1, v_resultType_2202_);
lean_ctor_set(v_reuseFailAlloc_2223_, 2, v_discr_2203_);
lean_ctor_set(v_reuseFailAlloc_2223_, 3, v___y_2209_);
v___x_2218_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
lean_object* v___x_2220_; 
if (v_isShared_2216_ == 0)
{
lean_ctor_set(v___x_2215_, 0, v___x_2218_);
v___x_2220_ = v___x_2215_;
goto v_reusejp_2219_;
}
else
{
lean_object* v_reuseFailAlloc_2222_; 
v_reuseFailAlloc_2222_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2222_, 0, v___x_2218_);
v___x_2220_ = v_reuseFailAlloc_2222_;
goto v_reusejp_2219_;
}
v_reusejp_2219_:
{
uint8_t v_tag_2221_; 
v_tag_2221_ = 0;
struct lean_results_1 _res = {v___x_2220_, v_tag_2221_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2226_; 
lean_dec(v___y_2209_);
lean_del_object(v___x_2206_);
lean_dec(v_discr_2203_);
lean_dec_ref(v_resultType_2202_);
lean_dec(v_typeName_2201_);
v_tag_2226_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2226_};
return _res;
}
}
else
{
uint8_t v_tag_2227_; 
lean_del_object(v___x_2206_);
lean_dec_ref(v_alts_2204_);
lean_dec(v_discr_2203_);
lean_dec_ref(v_resultType_2202_);
lean_dec(v_typeName_2201_);
lean_dec_ref_known(v_code_2121_, 1);
v_tag_2227_ = 1;
struct lean_results_1 _res = {v___y_2209_, v_tag_2227_};
return _res;
}
}
}
case 7:
{
lean_object* v_fvarId_2229_; lean_object* v_i_2230_; lean_object* v_y_2231_; lean_object* v_k_2232_; lean_object* v___y_2233_; uint8_t v___y_2234_; 
v_fvarId_2229_ = lean_ctor_get(v_code_2121_, 0);
v_i_2230_ = lean_ctor_get(v_code_2121_, 1);
v_y_2231_ = lean_ctor_get(v_code_2121_, 2);
v_k_2232_ = lean_ctor_get(v_code_2121_, 3);
lean_inc_ref(v_k_2232_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2232_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2233_ = _res.v0;
v___y_2234_ = _res.v1;
}
if (v___y_2234_ == 0)
{
size_t v___x_2235_; size_t v___x_2236_; uint8_t v___x_2237_; 
v___x_2235_ = lean_ptr_addr(v_k_2232_);
v___x_2236_ = lean_ptr_addr(v___y_2233_);
v___x_2237_ = lean_usize_dec_eq(v___x_2235_, v___x_2236_);
if (v___x_2237_ == 0)
{
lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2245_; 
lean_inc(v_y_2231_);
lean_inc(v_i_2230_);
lean_inc(v_fvarId_2229_);
v_isSharedCheck_2245_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2245_ == 0)
{
lean_object* v_unused_2246_; lean_object* v_unused_2247_; lean_object* v_unused_2248_; lean_object* v_unused_2249_; 
v_unused_2246_ = lean_ctor_get(v_code_2121_, 3);
lean_dec(v_unused_2246_);
v_unused_2247_ = lean_ctor_get(v_code_2121_, 2);
lean_dec(v_unused_2247_);
v_unused_2248_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2248_);
v_unused_2249_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2249_);
v___x_2239_ = v_code_2121_;
v_isShared_2240_ = v_isSharedCheck_2245_;
goto v_resetjp_2238_;
}
else
{
lean_dec(v_code_2121_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2245_;
goto v_resetjp_2238_;
}
v_resetjp_2238_:
{
lean_object* v___x_2242_; 
if (v_isShared_2240_ == 0)
{
lean_ctor_set(v___x_2239_, 3, v___y_2233_);
v___x_2242_ = v___x_2239_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v_fvarId_2229_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_i_2230_);
lean_ctor_set(v_reuseFailAlloc_2244_, 2, v_y_2231_);
lean_ctor_set(v_reuseFailAlloc_2244_, 3, v___y_2233_);
v___x_2242_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
uint8_t v_tag_2243_; 
v_tag_2243_ = 0;
struct lean_results_1 _res = {v___x_2242_, v_tag_2243_};
return _res;
}
}
}
else
{
uint8_t v_tag_2250_; 
lean_dec(v___y_2233_);
v_tag_2250_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2250_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2121_, 4);
struct lean_results_1 _res = {v___y_2233_, v___y_2234_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_2251_; lean_object* v_i_2252_; lean_object* v_y_2253_; lean_object* v_k_2254_; lean_object* v___y_2255_; uint8_t v___y_2256_; 
v_fvarId_2251_ = lean_ctor_get(v_code_2121_, 0);
v_i_2252_ = lean_ctor_get(v_code_2121_, 1);
v_y_2253_ = lean_ctor_get(v_code_2121_, 2);
v_k_2254_ = lean_ctor_get(v_code_2121_, 3);
lean_inc_ref(v_k_2254_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2254_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2255_ = _res.v0;
v___y_2256_ = _res.v1;
}
if (v___y_2256_ == 0)
{
size_t v___x_2257_; size_t v___x_2258_; uint8_t v___x_2259_; 
v___x_2257_ = lean_ptr_addr(v_k_2254_);
v___x_2258_ = lean_ptr_addr(v___y_2255_);
v___x_2259_ = lean_usize_dec_eq(v___x_2257_, v___x_2258_);
if (v___x_2259_ == 0)
{
lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2267_; 
lean_inc(v_y_2253_);
lean_inc(v_i_2252_);
lean_inc(v_fvarId_2251_);
v_isSharedCheck_2267_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2267_ == 0)
{
lean_object* v_unused_2268_; lean_object* v_unused_2269_; lean_object* v_unused_2270_; lean_object* v_unused_2271_; 
v_unused_2268_ = lean_ctor_get(v_code_2121_, 3);
lean_dec(v_unused_2268_);
v_unused_2269_ = lean_ctor_get(v_code_2121_, 2);
lean_dec(v_unused_2269_);
v_unused_2270_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2270_);
v_unused_2271_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2271_);
v___x_2261_ = v_code_2121_;
v_isShared_2262_ = v_isSharedCheck_2267_;
goto v_resetjp_2260_;
}
else
{
lean_dec(v_code_2121_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2267_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
lean_object* v___x_2264_; 
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 3, v___y_2255_);
v___x_2264_ = v___x_2261_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v_fvarId_2251_);
lean_ctor_set(v_reuseFailAlloc_2266_, 1, v_i_2252_);
lean_ctor_set(v_reuseFailAlloc_2266_, 2, v_y_2253_);
lean_ctor_set(v_reuseFailAlloc_2266_, 3, v___y_2255_);
v___x_2264_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
uint8_t v_tag_2265_; 
v_tag_2265_ = 0;
struct lean_results_1 _res = {v___x_2264_, v_tag_2265_};
return _res;
}
}
}
else
{
uint8_t v_tag_2272_; 
lean_dec(v___y_2255_);
v_tag_2272_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2272_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2121_, 4);
struct lean_results_1 _res = {v___y_2255_, v___y_2256_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_2273_; lean_object* v_i_2274_; lean_object* v_offset_2275_; lean_object* v_y_2276_; lean_object* v_ty_2277_; lean_object* v_k_2278_; lean_object* v___y_2279_; uint8_t v___y_2280_; 
v_fvarId_2273_ = lean_ctor_get(v_code_2121_, 0);
v_i_2274_ = lean_ctor_get(v_code_2121_, 1);
v_offset_2275_ = lean_ctor_get(v_code_2121_, 2);
v_y_2276_ = lean_ctor_get(v_code_2121_, 3);
v_ty_2277_ = lean_ctor_get(v_code_2121_, 4);
v_k_2278_ = lean_ctor_get(v_code_2121_, 5);
lean_inc_ref(v_k_2278_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2278_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2279_ = _res.v0;
v___y_2280_ = _res.v1;
}
if (v___y_2280_ == 0)
{
size_t v___x_2281_; size_t v___x_2282_; uint8_t v___x_2283_; 
v___x_2281_ = lean_ptr_addr(v_k_2278_);
v___x_2282_ = lean_ptr_addr(v___y_2279_);
v___x_2283_ = lean_usize_dec_eq(v___x_2281_, v___x_2282_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2291_; 
lean_inc_ref(v_ty_2277_);
lean_inc(v_y_2276_);
lean_inc(v_offset_2275_);
lean_inc(v_i_2274_);
lean_inc(v_fvarId_2273_);
v_isSharedCheck_2291_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2291_ == 0)
{
lean_object* v_unused_2292_; lean_object* v_unused_2293_; lean_object* v_unused_2294_; lean_object* v_unused_2295_; lean_object* v_unused_2296_; lean_object* v_unused_2297_; 
v_unused_2292_ = lean_ctor_get(v_code_2121_, 5);
lean_dec(v_unused_2292_);
v_unused_2293_ = lean_ctor_get(v_code_2121_, 4);
lean_dec(v_unused_2293_);
v_unused_2294_ = lean_ctor_get(v_code_2121_, 3);
lean_dec(v_unused_2294_);
v_unused_2295_ = lean_ctor_get(v_code_2121_, 2);
lean_dec(v_unused_2295_);
v_unused_2296_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2296_);
v_unused_2297_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2297_);
v___x_2285_ = v_code_2121_;
v_isShared_2286_ = v_isSharedCheck_2291_;
goto v_resetjp_2284_;
}
else
{
lean_dec(v_code_2121_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2291_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v___x_2288_; 
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 5, v___y_2279_);
v___x_2288_ = v___x_2285_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_fvarId_2273_);
lean_ctor_set(v_reuseFailAlloc_2290_, 1, v_i_2274_);
lean_ctor_set(v_reuseFailAlloc_2290_, 2, v_offset_2275_);
lean_ctor_set(v_reuseFailAlloc_2290_, 3, v_y_2276_);
lean_ctor_set(v_reuseFailAlloc_2290_, 4, v_ty_2277_);
lean_ctor_set(v_reuseFailAlloc_2290_, 5, v___y_2279_);
v___x_2288_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
uint8_t v_tag_2289_; 
v_tag_2289_ = 0;
struct lean_results_1 _res = {v___x_2288_, v_tag_2289_};
return _res;
}
}
}
else
{
uint8_t v_tag_2298_; 
lean_dec(v___y_2279_);
v_tag_2298_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2298_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2121_, 6);
struct lean_results_1 _res = {v___y_2279_, v___y_2280_};
return _res;
}
}
case 10:
{
lean_object* v_fvarId_2299_; lean_object* v_cidx_2300_; lean_object* v_k_2301_; lean_object* v___y_2302_; uint8_t v___y_2303_; 
v_fvarId_2299_ = lean_ctor_get(v_code_2121_, 0);
v_cidx_2300_ = lean_ctor_get(v_code_2121_, 1);
v_k_2301_ = lean_ctor_get(v_code_2121_, 2);
lean_inc_ref(v_k_2301_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2301_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2302_ = _res.v0;
v___y_2303_ = _res.v1;
}
if (v___y_2303_ == 0)
{
size_t v___x_2304_; size_t v___x_2305_; uint8_t v___x_2306_; 
v___x_2304_ = lean_ptr_addr(v_k_2301_);
v___x_2305_ = lean_ptr_addr(v___y_2302_);
v___x_2306_ = lean_usize_dec_eq(v___x_2304_, v___x_2305_);
if (v___x_2306_ == 0)
{
lean_object* v___x_2308_; uint8_t v_isShared_2309_; uint8_t v_isSharedCheck_2314_; 
lean_inc(v_cidx_2300_);
lean_inc(v_fvarId_2299_);
v_isSharedCheck_2314_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2314_ == 0)
{
lean_object* v_unused_2315_; lean_object* v_unused_2316_; lean_object* v_unused_2317_; 
v_unused_2315_ = lean_ctor_get(v_code_2121_, 2);
lean_dec(v_unused_2315_);
v_unused_2316_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2316_);
v_unused_2317_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2317_);
v___x_2308_ = v_code_2121_;
v_isShared_2309_ = v_isSharedCheck_2314_;
goto v_resetjp_2307_;
}
else
{
lean_dec(v_code_2121_);
v___x_2308_ = lean_box(0);
v_isShared_2309_ = v_isSharedCheck_2314_;
goto v_resetjp_2307_;
}
v_resetjp_2307_:
{
lean_object* v___x_2311_; 
if (v_isShared_2309_ == 0)
{
lean_ctor_set(v___x_2308_, 2, v___y_2302_);
v___x_2311_ = v___x_2308_;
goto v_reusejp_2310_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2313_, 0, v_fvarId_2299_);
lean_ctor_set(v_reuseFailAlloc_2313_, 1, v_cidx_2300_);
lean_ctor_set(v_reuseFailAlloc_2313_, 2, v___y_2302_);
v___x_2311_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2310_;
}
v_reusejp_2310_:
{
uint8_t v_tag_2312_; 
v_tag_2312_ = 0;
struct lean_results_1 _res = {v___x_2311_, v_tag_2312_};
return _res;
}
}
}
else
{
uint8_t v_tag_2318_; 
lean_dec(v___y_2302_);
v_tag_2318_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2318_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2121_, 3);
struct lean_results_1 _res = {v___y_2302_, v___y_2303_};
return _res;
}
}
case 11:
{
lean_object* v_fvarId_2319_; lean_object* v_n_2320_; uint8_t v_check_2321_; uint8_t v_persistent_2322_; lean_object* v_k_2323_; lean_object* v___x_2325_; uint8_t v_isShared_2326_; uint8_t v_isSharedCheck_2368_; 
v_fvarId_2319_ = lean_ctor_get(v_code_2121_, 0);
v_n_2320_ = lean_ctor_get(v_code_2121_, 1);
v_check_2321_ = lean_ctor_get_uint8(v_code_2121_, sizeof(void*)*3);
v_persistent_2322_ = lean_ctor_get_uint8(v_code_2121_, sizeof(void*)*3 + 1);
v_k_2323_ = lean_ctor_get(v_code_2121_, 2);
v_isSharedCheck_2368_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2368_ == 0)
{
v___x_2325_ = v_code_2121_;
v_isShared_2326_ = v_isSharedCheck_2368_;
goto v_resetjp_2324_;
}
else
{
lean_inc(v_k_2323_);
lean_inc(v_n_2320_);
lean_inc(v_fvarId_2319_);
lean_dec(v_code_2121_);
v___x_2325_ = lean_box(0);
v_isShared_2326_ = v_isSharedCheck_2368_;
goto v_resetjp_2324_;
}
v_resetjp_2324_:
{
lean_object* v___x_2327_; lean_object* v_incTotal_2328_; lean_object* v_decTotal_2329_; lean_object* v_incAccum_2330_; lean_object* v_decPlaced_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2367_; 
v___x_2327_ = lean_st_ref_take(v_a_2122_);
v_incTotal_2328_ = lean_ctor_get(v___x_2327_, 0);
v_decTotal_2329_ = lean_ctor_get(v___x_2327_, 1);
v_incAccum_2330_ = lean_ctor_get(v___x_2327_, 2);
v_decPlaced_2331_ = lean_ctor_get(v___x_2327_, 3);
v_isSharedCheck_2367_ = !lean_is_exclusive(v___x_2327_);
if (v_isSharedCheck_2367_ == 0)
{
v___x_2333_ = v___x_2327_;
v_isShared_2334_ = v_isSharedCheck_2367_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_decPlaced_2331_);
lean_inc(v_incAccum_2330_);
lean_inc(v_decTotal_2329_);
lean_inc(v_incTotal_2328_);
lean_dec(v___x_2327_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2367_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v___x_2335_; lean_object* v___x_2337_; 
lean_inc(v_fvarId_2319_);
lean_inc(v_n_2320_);
v___x_2335_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_2320_, v_incTotal_2328_, v_fvarId_2319_);
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 0, v___x_2335_);
v___x_2337_ = v___x_2333_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2366_; 
v_reuseFailAlloc_2366_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2366_, 0, v___x_2335_);
lean_ctor_set(v_reuseFailAlloc_2366_, 1, v_decTotal_2329_);
lean_ctor_set(v_reuseFailAlloc_2366_, 2, v_incAccum_2330_);
lean_ctor_set(v_reuseFailAlloc_2366_, 3, v_decPlaced_2331_);
v___x_2337_ = v_reuseFailAlloc_2366_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
lean_object* v___x_2338_; lean_object* v___y_2339_; uint8_t v___y_2340_; 
v___x_2338_ = lean_st_ref_put(v_a_2122_, v___x_2337_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2323_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2339_ = _res.v0;
v___y_2340_ = _res.v1;
}
if (v___y_2340_ == 0)
{
lean_object* v___x_2341_; lean_object* v_incTotal_2342_; lean_object* v_decTotal_2343_; lean_object* v_incAccum_2344_; lean_object* v_decPlaced_2345_; lean_object* v___x_2347_; uint8_t v_isShared_2348_; uint8_t v_isSharedCheck_2365_; 
v___x_2341_ = lean_st_ref_take(v_a_2122_);
v_incTotal_2342_ = lean_ctor_get(v___x_2341_, 0);
v_decTotal_2343_ = lean_ctor_get(v___x_2341_, 1);
v_incAccum_2344_ = lean_ctor_get(v___x_2341_, 2);
v_decPlaced_2345_ = lean_ctor_get(v___x_2341_, 3);
v_isSharedCheck_2365_ = !lean_is_exclusive(v___x_2341_);
if (v_isSharedCheck_2365_ == 0)
{
v___x_2347_ = v___x_2341_;
v_isShared_2348_ = v_isSharedCheck_2365_;
goto v_resetjp_2346_;
}
else
{
lean_inc(v_decPlaced_2345_);
lean_inc(v_incAccum_2344_);
lean_inc(v_decTotal_2343_);
lean_inc(v_incTotal_2342_);
lean_dec(v___x_2341_);
v___x_2347_ = lean_box(0);
v_isShared_2348_ = v_isSharedCheck_2365_;
goto v_resetjp_2346_;
}
v_resetjp_2346_:
{
lean_object* v___x_2349_; lean_object* v___x_2351_; 
lean_inc(v_fvarId_2319_);
v___x_2349_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_2320_, v_incAccum_2344_, v_fvarId_2319_);
if (v_isShared_2348_ == 0)
{
lean_ctor_set(v___x_2347_, 2, v___x_2349_);
v___x_2351_ = v___x_2347_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v_incTotal_2342_);
lean_ctor_set(v_reuseFailAlloc_2364_, 1, v_decTotal_2343_);
lean_ctor_set(v_reuseFailAlloc_2364_, 2, v___x_2349_);
lean_ctor_set(v_reuseFailAlloc_2364_, 3, v_decPlaced_2345_);
v___x_2351_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v_incTotal_2354_; lean_object* v_incAccum_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; uint8_t v___x_2358_; 
v___x_2352_ = lean_st_ref_put(v_a_2122_, v___x_2351_);
v___x_2353_ = lean_st_ref_get(v_a_2122_);
v_incTotal_2354_ = lean_ctor_get(v___x_2353_, 0);
lean_inc_ref(v_incTotal_2354_);
v_incAccum_2355_ = lean_ctor_get(v___x_2353_, 2);
lean_inc_ref(v_incAccum_2355_);
lean_dec(v___x_2353_);
v___x_2356_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_incAccum_2355_, v_fvarId_2319_);
lean_dec_ref(v_incAccum_2355_);
v___x_2357_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_incTotal_2354_, v_fvarId_2319_);
lean_dec_ref(v_incTotal_2354_);
v___x_2358_ = lean_nat_dec_eq(v___x_2356_, v___x_2357_);
lean_dec(v___x_2356_);
if (v___x_2358_ == 0)
{
uint8_t v_tag_2359_; 
lean_dec(v___x_2357_);
lean_del_object(v___x_2325_);
lean_dec(v_fvarId_2319_);
v_tag_2359_ = 0;
struct lean_results_1 _res = {v___y_2339_, v_tag_2359_};
return _res;
}
else
{
lean_object* v___x_2361_; 
if (v_isShared_2326_ == 0)
{
lean_ctor_set(v___x_2325_, 2, v___y_2339_);
lean_ctor_set(v___x_2325_, 1, v___x_2357_);
v___x_2361_ = v___x_2325_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v_fvarId_2319_);
lean_ctor_set(v_reuseFailAlloc_2363_, 1, v___x_2357_);
lean_ctor_set(v_reuseFailAlloc_2363_, 2, v___y_2339_);
lean_ctor_set_uint8(v_reuseFailAlloc_2363_, sizeof(void*)*3, v_check_2321_);
lean_ctor_set_uint8(v_reuseFailAlloc_2363_, sizeof(void*)*3 + 1, v_persistent_2322_);
v___x_2361_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
uint8_t v_tag_2362_; 
v_tag_2362_ = 0;
struct lean_results_1 _res = {v___x_2361_, v_tag_2362_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_2325_);
lean_dec(v_n_2320_);
lean_dec(v_fvarId_2319_);
struct lean_results_1 _res = {v___y_2339_, v___y_2340_};
return _res;
}
}
}
}
}
case 12:
{
lean_object* v_fvarId_2369_; lean_object* v_n_2370_; uint8_t v_check_2371_; uint8_t v_persistent_2372_; lean_object* v_objs_x3f_2373_; lean_object* v_k_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2419_; 
v_fvarId_2369_ = lean_ctor_get(v_code_2121_, 0);
v_n_2370_ = lean_ctor_get(v_code_2121_, 1);
v_check_2371_ = lean_ctor_get_uint8(v_code_2121_, sizeof(void*)*4);
v_persistent_2372_ = lean_ctor_get_uint8(v_code_2121_, sizeof(void*)*4 + 1);
v_objs_x3f_2373_ = lean_ctor_get(v_code_2121_, 2);
v_k_2374_ = lean_ctor_get(v_code_2121_, 3);
v_isSharedCheck_2419_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2376_ = v_code_2121_;
v_isShared_2377_ = v_isSharedCheck_2419_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_k_2374_);
lean_inc(v_objs_x3f_2373_);
lean_inc(v_n_2370_);
lean_inc(v_fvarId_2369_);
lean_dec(v_code_2121_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2419_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v___x_2378_; lean_object* v_incTotal_2379_; lean_object* v_decTotal_2380_; lean_object* v_incAccum_2381_; lean_object* v_decPlaced_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2418_; 
v___x_2378_ = lean_st_ref_take(v_a_2122_);
v_incTotal_2379_ = lean_ctor_get(v___x_2378_, 0);
v_decTotal_2380_ = lean_ctor_get(v___x_2378_, 1);
v_incAccum_2381_ = lean_ctor_get(v___x_2378_, 2);
v_decPlaced_2382_ = lean_ctor_get(v___x_2378_, 3);
v_isSharedCheck_2418_ = !lean_is_exclusive(v___x_2378_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2384_ = v___x_2378_;
v_isShared_2385_ = v_isSharedCheck_2418_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_decPlaced_2382_);
lean_inc(v_incAccum_2381_);
lean_inc(v_decTotal_2380_);
lean_inc(v_incTotal_2379_);
lean_dec(v___x_2378_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2418_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v___x_2386_; lean_object* v___x_2388_; 
lean_inc(v_fvarId_2369_);
v___x_2386_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_2370_, v_decTotal_2380_, v_fvarId_2369_);
if (v_isShared_2385_ == 0)
{
lean_ctor_set(v___x_2384_, 1, v___x_2386_);
v___x_2388_ = v___x_2384_;
goto v_reusejp_2387_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v_incTotal_2379_);
lean_ctor_set(v_reuseFailAlloc_2417_, 1, v___x_2386_);
lean_ctor_set(v_reuseFailAlloc_2417_, 2, v_incAccum_2381_);
lean_ctor_set(v_reuseFailAlloc_2417_, 3, v_decPlaced_2382_);
v___x_2388_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2387_;
}
v_reusejp_2387_:
{
lean_object* v___x_2389_; lean_object* v___y_2390_; uint8_t v___y_2391_; 
v___x_2389_ = lean_st_ref_put(v_a_2122_, v___x_2388_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2374_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2390_ = _res.v0;
v___y_2391_ = _res.v1;
}
if (v___y_2391_ == 0)
{
lean_object* v___x_2392_; lean_object* v_decTotal_2393_; lean_object* v_decPlaced_2394_; uint8_t v___x_2395_; 
v___x_2392_ = lean_st_ref_get(v_a_2122_);
v_decTotal_2393_ = lean_ctor_get(v___x_2392_, 1);
lean_inc_ref(v_decTotal_2393_);
v_decPlaced_2394_ = lean_ctor_get(v___x_2392_, 3);
lean_inc_ref(v_decPlaced_2394_);
lean_dec(v___x_2392_);
v___x_2395_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_decPlaced_2394_, v_fvarId_2369_);
lean_dec_ref(v_decPlaced_2394_);
if (v___x_2395_ == 0)
{
lean_object* v___x_2396_; lean_object* v_incTotal_2397_; lean_object* v_decTotal_2398_; lean_object* v_incAccum_2399_; lean_object* v_decPlaced_2400_; lean_object* v___x_2402_; uint8_t v_isShared_2403_; uint8_t v_isSharedCheck_2415_; 
v___x_2396_ = lean_st_ref_take(v_a_2122_);
v_incTotal_2397_ = lean_ctor_get(v___x_2396_, 0);
v_decTotal_2398_ = lean_ctor_get(v___x_2396_, 1);
v_incAccum_2399_ = lean_ctor_get(v___x_2396_, 2);
v_decPlaced_2400_ = lean_ctor_get(v___x_2396_, 3);
v_isSharedCheck_2415_ = !lean_is_exclusive(v___x_2396_);
if (v_isSharedCheck_2415_ == 0)
{
v___x_2402_ = v___x_2396_;
v_isShared_2403_ = v_isSharedCheck_2415_;
goto v_resetjp_2401_;
}
else
{
lean_inc(v_decPlaced_2400_);
lean_inc(v_incAccum_2399_);
lean_inc(v_decTotal_2398_);
lean_inc(v_incTotal_2397_);
lean_dec(v___x_2396_);
v___x_2402_ = lean_box(0);
v_isShared_2403_ = v_isSharedCheck_2415_;
goto v_resetjp_2401_;
}
v_resetjp_2401_:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2407_; 
v___x_2404_ = lean_box(0);
lean_inc(v_fvarId_2369_);
v___x_2405_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(v_decPlaced_2400_, v_fvarId_2369_, v___x_2404_);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 3, v___x_2405_);
v___x_2407_ = v___x_2402_;
goto v_reusejp_2406_;
}
else
{
lean_object* v_reuseFailAlloc_2414_; 
v_reuseFailAlloc_2414_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2414_, 0, v_incTotal_2397_);
lean_ctor_set(v_reuseFailAlloc_2414_, 1, v_decTotal_2398_);
lean_ctor_set(v_reuseFailAlloc_2414_, 2, v_incAccum_2399_);
lean_ctor_set(v_reuseFailAlloc_2414_, 3, v___x_2405_);
v___x_2407_ = v_reuseFailAlloc_2414_;
goto v_reusejp_2406_;
}
v_reusejp_2406_:
{
lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2411_; 
v___x_2408_ = lean_st_ref_put(v_a_2122_, v___x_2407_);
v___x_2409_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_decTotal_2393_, v_fvarId_2369_);
lean_dec_ref(v_decTotal_2393_);
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 3, v___y_2390_);
lean_ctor_set(v___x_2376_, 1, v___x_2409_);
v___x_2411_ = v___x_2376_;
goto v_reusejp_2410_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v_fvarId_2369_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v___x_2409_);
lean_ctor_set(v_reuseFailAlloc_2413_, 2, v_objs_x3f_2373_);
lean_ctor_set(v_reuseFailAlloc_2413_, 3, v___y_2390_);
lean_ctor_set_uint8(v_reuseFailAlloc_2413_, sizeof(void*)*4, v_check_2371_);
lean_ctor_set_uint8(v_reuseFailAlloc_2413_, sizeof(void*)*4 + 1, v_persistent_2372_);
v___x_2411_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2410_;
}
v_reusejp_2410_:
{
uint8_t v_tag_2412_; 
v_tag_2412_ = 0;
struct lean_results_1 _res = {v___x_2411_, v_tag_2412_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2416_; 
lean_dec_ref(v_decTotal_2393_);
lean_del_object(v___x_2376_);
lean_dec(v_objs_x3f_2373_);
lean_dec(v_fvarId_2369_);
v_tag_2416_ = 0;
struct lean_results_1 _res = {v___y_2390_, v_tag_2416_};
return _res;
}
}
else
{
lean_del_object(v___x_2376_);
lean_dec(v_objs_x3f_2373_);
lean_dec(v_fvarId_2369_);
struct lean_results_1 _res = {v___y_2390_, v___y_2391_};
return _res;
}
}
}
}
}
case 13:
{
lean_object* v_fvarId_2420_; lean_object* v_k_2421_; lean_object* v___y_2422_; uint8_t v___y_2423_; 
v_fvarId_2420_ = lean_ctor_get(v_code_2121_, 0);
v_k_2421_ = lean_ctor_get(v_code_2121_, 1);
lean_inc_ref(v_k_2421_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2421_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2422_ = _res.v0;
v___y_2423_ = _res.v1;
}
if (v___y_2423_ == 0)
{
size_t v___x_2424_; size_t v___x_2425_; uint8_t v___x_2426_; 
v___x_2424_ = lean_ptr_addr(v_k_2421_);
v___x_2425_ = lean_ptr_addr(v___y_2422_);
v___x_2426_ = lean_usize_dec_eq(v___x_2424_, v___x_2425_);
if (v___x_2426_ == 0)
{
lean_object* v___x_2428_; uint8_t v_isShared_2429_; uint8_t v_isSharedCheck_2434_; 
lean_inc(v_fvarId_2420_);
v_isSharedCheck_2434_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2434_ == 0)
{
lean_object* v_unused_2435_; lean_object* v_unused_2436_; 
v_unused_2435_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2435_);
v_unused_2436_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2436_);
v___x_2428_ = v_code_2121_;
v_isShared_2429_ = v_isSharedCheck_2434_;
goto v_resetjp_2427_;
}
else
{
lean_dec(v_code_2121_);
v___x_2428_ = lean_box(0);
v_isShared_2429_ = v_isSharedCheck_2434_;
goto v_resetjp_2427_;
}
v_resetjp_2427_:
{
lean_object* v___x_2431_; 
if (v_isShared_2429_ == 0)
{
lean_ctor_set(v___x_2428_, 1, v___y_2422_);
v___x_2431_ = v___x_2428_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v_fvarId_2420_);
lean_ctor_set(v_reuseFailAlloc_2433_, 1, v___y_2422_);
v___x_2431_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
uint8_t v_tag_2432_; 
v_tag_2432_ = 0;
struct lean_results_1 _res = {v___x_2431_, v_tag_2432_};
return _res;
}
}
}
else
{
uint8_t v_tag_2437_; 
lean_dec(v___y_2422_);
v_tag_2437_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2437_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2121_, 2);
struct lean_results_1 _res = {v___y_2422_, v___y_2423_};
return _res;
}
}
case 14:
{
lean_object* v_results_2438_; lean_object* v_fn_2439_; lean_object* v_args_2440_; lean_object* v_k_2441_; lean_object* v___y_2442_; uint8_t v___y_2443_; 
v_results_2438_ = lean_ctor_get(v_code_2121_, 0);
v_fn_2439_ = lean_ctor_get(v_code_2121_, 1);
v_args_2440_ = lean_ctor_get(v_code_2121_, 2);
v_k_2441_ = lean_ctor_get(v_code_2121_, 3);
lean_inc_ref(v_k_2441_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_2441_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
v___y_2442_ = _res.v0;
v___y_2443_ = _res.v1;
}
if (v___y_2443_ == 0)
{
size_t v___x_2444_; size_t v___x_2445_; uint8_t v___x_2446_; 
v___x_2444_ = lean_ptr_addr(v_k_2441_);
v___x_2445_ = lean_ptr_addr(v___y_2442_);
v___x_2446_ = lean_usize_dec_eq(v___x_2444_, v___x_2445_);
if (v___x_2446_ == 0)
{
lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2454_; 
lean_inc_ref(v_args_2440_);
lean_inc(v_fn_2439_);
lean_inc_ref(v_results_2438_);
v_isSharedCheck_2454_ = !lean_is_exclusive(v_code_2121_);
if (v_isSharedCheck_2454_ == 0)
{
lean_object* v_unused_2455_; lean_object* v_unused_2456_; lean_object* v_unused_2457_; lean_object* v_unused_2458_; 
v_unused_2455_ = lean_ctor_get(v_code_2121_, 3);
lean_dec(v_unused_2455_);
v_unused_2456_ = lean_ctor_get(v_code_2121_, 2);
lean_dec(v_unused_2456_);
v_unused_2457_ = lean_ctor_get(v_code_2121_, 1);
lean_dec(v_unused_2457_);
v_unused_2458_ = lean_ctor_get(v_code_2121_, 0);
lean_dec(v_unused_2458_);
v___x_2448_ = v_code_2121_;
v_isShared_2449_ = v_isSharedCheck_2454_;
goto v_resetjp_2447_;
}
else
{
lean_dec(v_code_2121_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2454_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v___x_2451_; 
if (v_isShared_2449_ == 0)
{
lean_ctor_set(v___x_2448_, 3, v___y_2442_);
v___x_2451_ = v___x_2448_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v_results_2438_);
lean_ctor_set(v_reuseFailAlloc_2453_, 1, v_fn_2439_);
lean_ctor_set(v_reuseFailAlloc_2453_, 2, v_args_2440_);
lean_ctor_set(v_reuseFailAlloc_2453_, 3, v___y_2442_);
v___x_2451_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
uint8_t v_tag_2452_; 
v_tag_2452_ = 0;
struct lean_results_1 _res = {v___x_2451_, v_tag_2452_};
return _res;
}
}
}
else
{
uint8_t v_tag_2459_; 
lean_dec(v___y_2442_);
v_tag_2459_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2459_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2121_, 4);
struct lean_results_1 _res = {v___y_2442_, v___y_2443_};
return _res;
}
}
default: 
{
uint8_t v_tag_2460_; 
v_tag_2460_ = 0;
struct lean_results_1 _res = {v_code_2121_, v_tag_2460_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(lean_object* v_code_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_){
_start:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___y_2469_; uint8_t v___y_2470_; 
v___x_2467_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2);
v___x_2468_ = lean_st_mk_ref(v___x_2467_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_code_2461_, v___x_2468_, v_a_2462_, v_a_2463_, v_a_2464_, v_a_2465_);
v___y_2469_ = _res.v0;
v___y_2470_ = _res.v1;
}
if (v___y_2470_ == 0)
{
lean_object* v___x_2471_; uint8_t v_tag_2472_; 
v___x_2471_ = lean_st_ref_get(v___x_2468_);
lean_dec(v___x_2468_);
lean_dec(v___x_2471_);
v_tag_2472_ = 0;
struct lean_results_1 _res = {v___y_2469_, v_tag_2472_};
return _res;
}
else
{
lean_dec(v___x_2468_);
struct lean_results_1 _res = {v___y_2469_, v___y_2470_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(lean_object* v_x_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_){
_start:
{
return l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_x_2473_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___boxed(lean_object* v_code_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_){
_start:
{
lean_object* v_res_2488_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_code_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_);
v_res_2488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2488_, 0, _res.v0);
}
lean_dec(v_a_2486_);
lean_dec_ref(v_a_2485_);
lean_dec(v_a_2484_);
lean_dec_ref(v_a_2483_);
return v_res_2488_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___boxed(lean_object* v_i_2489_, lean_object* v_as_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_){
_start:
{
lean_object* v_res_2497_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(v_i_2489_, v_as_2490_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_);
v_res_2497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2497_, 0, _res.v0);
}
lean_dec(v___y_2495_);
lean_dec_ref(v___y_2494_);
lean_dec(v___y_2493_);
lean_dec_ref(v___y_2492_);
lean_dec(v___y_2491_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go___boxed(lean_object* v_code_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_, lean_object* v_a_2502_, lean_object* v_a_2503_, lean_object* v_a_2504_){
_start:
{
lean_object* v_res_2505_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_code_2498_, v_a_2499_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
v_res_2505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2505_, 0, _res.v0);
}
lean_dec(v_a_2503_);
lean_dec_ref(v_a_2502_);
lean_dec(v_a_2501_);
lean_dec_ref(v_a_2500_);
lean_dec(v_a_2499_);
return v_res_2505_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(uint8_t v_pu_2506_, lean_object* v_alt_2507_, lean_object* v_f_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_alt_2507_, v_f_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___boxed(lean_object* v_pu_2517_, lean_object* v_alt_2518_, lean_object* v_f_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_){
_start:
{
uint8_t v_pu_boxed_2526_; lean_object* v_res_2527_; 
v_pu_boxed_2526_ = lean_unbox(v_pu_2517_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(v_pu_boxed_2526_, v_alt_2518_, v_f_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_, v___y_2524_);
v_res_2527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2527_, 0, _res.v0);
}
lean_dec(v___y_2524_);
lean_dec_ref(v___y_2523_);
lean_dec(v___y_2522_);
lean_dec_ref(v___y_2521_);
lean_dec(v___y_2520_);
return v_res_2527_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(lean_object* v_00_u03b2_2528_, lean_object* v_m_2529_, lean_object* v_a_2530_){
_start:
{
uint8_t v___x_2531_; 
v___x_2531_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_m_2529_, v_a_2530_);
return v___x_2531_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___boxed(lean_object* v_00_u03b2_2532_, lean_object* v_m_2533_, lean_object* v_a_2534_){
_start:
{
uint8_t v_res_2535_; lean_object* v_r_2536_; 
v_res_2535_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(v_00_u03b2_2532_, v_m_2533_, v_a_2534_);
lean_dec(v_a_2534_);
lean_dec_ref(v_m_2533_);
v_r_2536_ = lean_box(v_res_2535_);
return v_r_2536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5(lean_object* v_00_u03b2_2537_, lean_object* v_m_2538_, lean_object* v_a_2539_, lean_object* v_b_2540_){
_start:
{
lean_object* v___x_2541_; 
v___x_2541_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(v_m_2538_, v_a_2539_, v_b_2540_);
return v___x_2541_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(lean_object* v_00_u03b2_2542_, lean_object* v_a_2543_, lean_object* v_x_2544_){
_start:
{
uint8_t v___x_2545_; 
v___x_2545_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_2543_, v_x_2544_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___boxed(lean_object* v_00_u03b2_2546_, lean_object* v_a_2547_, lean_object* v_x_2548_){
_start:
{
uint8_t v_res_2549_; lean_object* v_r_2550_; 
v_res_2549_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(v_00_u03b2_2546_, v_a_2547_, v_x_2548_);
lean_dec(v_x_2548_);
lean_dec(v_a_2547_);
v_r_2550_ = lean_box(v_res_2549_);
return v_r_2550_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4(lean_object* v_00_u03b2_2551_, lean_object* v_data_2552_){
_start:
{
lean_object* v___x_2553_; 
v___x_2553_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_data_2552_);
return v___x_2553_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_2554_, lean_object* v_i_2555_, lean_object* v_source_2556_, lean_object* v_target_2557_){
_start:
{
lean_object* v___x_2558_; 
v___x_2558_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(v_i_2555_, v_source_2556_, v_target_2557_);
return v___x_2558_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9(lean_object* v_00_u03b2_2559_, lean_object* v_x_2560_, lean_object* v_x_2561_){
_start:
{
lean_object* v___x_2562_; 
v___x_2562_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(v_x_2560_, v_x_2561_);
return v___x_2562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(lean_object* v_f_2563_, lean_object* v_v_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
if (lean_ptr_tag(v_v_2564_) == 0)
{
lean_object* v_code_2570_; lean_object* v___x_2572_; uint8_t v_isShared_2573_; uint8_t v_isSharedCheck_2582_; 
v_code_2570_ = lean_ctor_get(v_v_2564_, 0);
v_isSharedCheck_2582_ = !lean_is_exclusive(v_v_2564_);
if (v_isSharedCheck_2582_ == 0)
{
v___x_2572_ = v_v_2564_;
v_isShared_2573_ = v_isSharedCheck_2582_;
goto v_resetjp_2571_;
}
else
{
lean_inc(v_code_2570_);
lean_dec(v_v_2564_);
v___x_2572_ = lean_box(0);
v_isShared_2573_ = v_isSharedCheck_2582_;
goto v_resetjp_2571_;
}
v_resetjp_2571_:
{
lean_object* v___x_2574_; 
lean_inc(v___y_2568_);
lean_inc_ref(v___y_2567_);
lean_inc(v___y_2566_);
lean_inc_ref(v___y_2565_);
v___x_2574_ = lean_apply_6(v_f_2563_, v_code_2570_, v___y_2565_, v___y_2566_, v___y_2567_, v___y_2568_, lean_box(0));
if (lean_ptr_tag(v___x_2574_) == 0)
{
lean_object* v_a_2575_; lean_object* v___x_2577_; 
v_a_2575_ = lean_ctor_get(v___x_2574_, 0);
lean_inc(v_a_2575_);
lean_dec_ref_known(v___x_2574_, 1);
if (v_isShared_2573_ == 0)
{
lean_ctor_set(v___x_2572_, 0, v_a_2575_);
v___x_2577_ = v___x_2572_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v_a_2575_);
v___x_2577_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
uint8_t v_tag_2578_; 
v_tag_2578_ = 0;
struct lean_results_1 _res = {v___x_2577_, v_tag_2578_};
return _res;
}
}
else
{
lean_object* v_a_2580_; uint8_t v_tag_2581_; 
lean_del_object(v___x_2572_);
v_a_2580_ = lean_ctor_get(v___x_2574_, 0);
lean_inc(v_a_2580_);
lean_dec_ref_known(v___x_2574_, 1);
v_tag_2581_ = 1;
struct lean_results_1 _res = {v_a_2580_, v_tag_2581_};
return _res;
}
}
}
else
{
uint8_t v_tag_2583_; 
lean_dec_ref(v_f_2563_);
v_tag_2583_ = 0;
struct lean_results_1 _res = {v_v_2564_, v_tag_2583_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg___boxed(lean_object* v_f_2584_, lean_object* v_v_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_){
_start:
{
lean_object* v_res_2591_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v_f_2584_, v_v_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_);
v_res_2591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2591_, 0, _res.v0);
}
lean_dec(v___y_2589_);
lean_dec_ref(v___y_2588_);
lean_dec(v___y_2587_);
lean_dec_ref(v___y_2586_);
return v_res_2591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(uint8_t v_pu_2592_, lean_object* v_f_2593_, lean_object* v_v_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v_f_2593_, v_v_2594_, v___y_2595_, v___y_2596_, v___y_2597_, v___y_2598_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___boxed(lean_object* v_pu_2602_, lean_object* v_f_2603_, lean_object* v_v_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_){
_start:
{
uint8_t v_pu_boxed_2610_; lean_object* v_res_2611_; 
v_pu_boxed_2610_ = lean_unbox(v_pu_2602_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(v_pu_boxed_2610_, v_f_2603_, v_v_2604_, v___y_2605_, v___y_2606_, v___y_2607_, v___y_2608_);
v_res_2611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2611_, 0, _res.v0);
}
lean_dec(v___y_2608_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec_ref(v___y_2605_);
return v_res_2611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(lean_object* v_decl_2613_, lean_object* v_a_2614_, lean_object* v_a_2615_, lean_object* v_a_2616_, lean_object* v_a_2617_){
_start:
{
lean_object* v_toSignature_2619_; lean_object* v_value_2620_; uint8_t v_recursive_2621_; lean_object* v_inlineAttr_x3f_2622_; lean_object* v___x_2624_; uint8_t v_isShared_2625_; uint8_t v_isSharedCheck_2634_; 
v_toSignature_2619_ = lean_ctor_get(v_decl_2613_, 0);
v_value_2620_ = lean_ctor_get(v_decl_2613_, 1);
v_recursive_2621_ = lean_ctor_get_uint8(v_decl_2613_, sizeof(void*)*3);
v_inlineAttr_x3f_2622_ = lean_ctor_get(v_decl_2613_, 2);
v_isSharedCheck_2634_ = !lean_is_exclusive(v_decl_2613_);
if (v_isSharedCheck_2634_ == 0)
{
v___x_2624_ = v_decl_2613_;
v_isShared_2625_ = v_isSharedCheck_2634_;
goto v_resetjp_2623_;
}
else
{
lean_inc(v_inlineAttr_x3f_2622_);
lean_inc(v_value_2620_);
lean_inc(v_toSignature_2619_);
lean_dec(v_decl_2613_);
v___x_2624_ = lean_box(0);
v_isShared_2625_ = v_isSharedCheck_2634_;
goto v_resetjp_2623_;
}
v_resetjp_2623_:
{
lean_object* v___x_2626_; lean_object* v___y_2627_; uint8_t v___y_2628_; 
v___x_2626_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v___x_2626_, v_value_2620_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_);
v___y_2627_ = _res.v0;
v___y_2628_ = _res.v1;
}
if (v___y_2628_ == 0)
{
lean_object* v___x_2630_; 
if (v_isShared_2625_ == 0)
{
lean_ctor_set(v___x_2624_, 1, v___y_2627_);
v___x_2630_ = v___x_2624_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v_toSignature_2619_);
lean_ctor_set(v_reuseFailAlloc_2632_, 1, v___y_2627_);
lean_ctor_set(v_reuseFailAlloc_2632_, 2, v_inlineAttr_x3f_2622_);
lean_ctor_set_uint8(v_reuseFailAlloc_2632_, sizeof(void*)*3, v_recursive_2621_);
v___x_2630_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
uint8_t v_tag_2631_; 
v_tag_2631_ = 0;
struct lean_results_1 _res = {v___x_2630_, v_tag_2631_};
return _res;
}
}
else
{
uint8_t v_tag_2633_; 
lean_del_object(v___x_2624_);
lean_dec(v_inlineAttr_x3f_2622_);
lean_dec_ref(v_toSignature_2619_);
v_tag_2633_ = 1;
struct lean_results_1 _res = {v___y_2627_, v_tag_2633_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___boxed(lean_object* v_decl_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_){
_start:
{
lean_object* v_res_2641_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(v_decl_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_);
v_res_2641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2641_, 0, _res.v0);
}
lean_dec(v_a_2639_);
lean_dec_ref(v_a_2638_);
lean_dec(v_a_2637_);
lean_dec_ref(v_a_2636_);
return v_res_2641_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_coalesceRC___closed__3(void){
_start:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; uint8_t v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2646_ = lean_unsigned_to_nat(0u);
v___x_2647_ = ((lean_object*)(l_Lean_Compiler_LCNF_coalesceRC___closed__2));
v___x_2648_ = 2;
v___x_2649_ = ((lean_object*)(l_Lean_Compiler_LCNF_coalesceRC___closed__1));
v___x_2650_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_2649_, v___x_2648_, v___x_2647_, v___x_2646_);
return v___x_2650_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_coalesceRC(void){
_start:
{
lean_object* v___x_2651_; 
v___x_2651_ = lean_obj_once(&l_Lean_Compiler_LCNF_coalesceRC___closed__3, &l_Lean_Compiler_LCNF_coalesceRC___closed__3_once, _init_l_Lean_Compiler_LCNF_coalesceRC___closed__3);
return v___x_2651_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; 
v___x_2707_ = lean_unsigned_to_nat(3124848603u);
v___x_2708_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_2709_ = l_Lean_Name_num___override(v___x_2708_, v___x_2707_);
return v___x_2709_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; 
v___x_2711_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_2712_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_2713_ = l_Lean_Name_str___override(v___x_2712_, v___x_2711_);
return v___x_2713_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
v___x_2715_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_2716_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_2717_ = l_Lean_Name_str___override(v___x_2716_, v___x_2715_);
return v___x_2717_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; 
v___x_2718_ = lean_unsigned_to_nat(2u);
v___x_2719_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_2720_ = l_Lean_Name_num___override(v___x_2719_, v___x_2718_);
return v___x_2720_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2722_; uint8_t v___x_2723_; lean_object* v___x_2724_; 
v___x_2722_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_2723_ = 1;
v___x_2724_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_2722_, v___x_2723_, v___x_2724_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2____boxed(lean_object* v_a_2727_){
_start:
{
lean_object* v_res_2728_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_();
v_res_2728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2728_, 0, _res.v0);
}
return v_res_2728_;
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
