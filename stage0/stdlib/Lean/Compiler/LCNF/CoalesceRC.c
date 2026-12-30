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
lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Compiler_LCNF_CtorInfo_isScalar(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1(lean_object* v___x_13_, lean_object* v___x_14_, lean_object* v_fvarId_15_, lean_object* v___x_16_, lean_object* v_type_17_, lean_object* v_fvarId_18_, lean_object* v___x_19_, lean_object* v_read_20_, lean_object* v_fvarId_21_, lean_object* v___x_22_, lean_object* v_decl_23_, lean_object* v_k_24_, lean_object* v_fst_25_, uint8_t v_natIndex_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_13_, v___y_28_);
if (lean_ptr_tag(v___x_32_) == 0)
{
lean_object* v_a_33_; uint8_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v_a_33_ = lean_ctor_get(v___x_32_, 0);
lean_inc(v_a_33_);
lean_dec_ref_known(v___x_32_, 1);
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
v___x_43_ = l_Lean_Compiler_LCNF_mkLetDecl(v___x_34_, v_a_33_, v_type_17_, v___x_42_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
if (lean_ptr_tag(v___x_43_) == 0)
{
lean_object* v_a_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_109_; 
v_a_44_ = lean_ctor_get(v___x_43_, 0);
v_isSharedCheck_109_ = !lean_is_exclusive(v___x_43_);
if (v_isSharedCheck_109_ == 0)
{
v___x_46_ = v___x_43_;
v_isShared_47_ = v_isSharedCheck_109_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_a_44_);
lean_dec(v___x_43_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_109_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___y_49_; lean_object* v___y_50_; lean_object* v___y_57_; lean_object* v___y_58_; lean_object* v___y_100_; 
if (v_natIndex_26_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_105_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__3));
lean_inc_ref(v___x_14_);
v___x_106_ = l_Lean_Name_mkStr2(v___x_14_, v___x_105_);
v___y_100_ = v___x_106_;
goto v___jp_99_;
}
else
{
lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_107_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__4));
lean_inc_ref(v___x_14_);
v___x_108_ = l_Lean_Name_mkStr2(v___x_14_, v___x_107_);
v___y_100_ = v___x_108_;
goto v___jp_99_;
}
v___jp_48_:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_54_; 
v___x_51_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_51_, 0, v___y_49_);
lean_ctor_set(v___x_51_, 1, v___y_50_);
v___x_52_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_52_, 0, v_a_44_);
lean_ctor_set(v___x_52_, 1, v___x_51_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 0, v___x_52_);
v___x_54_ = v___x_46_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v___x_52_);
v___x_54_ = v_reuseFailAlloc_55_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
return v___x_54_;
}
}
v___jp_56_:
{
lean_object* v_fvarId_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v_fvarId_59_ = lean_ctor_get(v_a_44_, 0);
lean_inc(v_fvarId_59_);
v___x_60_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_60_, 0, v_fvarId_59_);
v___x_61_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_61_, 0, v_fvarId_18_);
v___x_62_ = lean_mk_empty_array_with_capacity(v___x_19_);
v___x_63_ = lean_array_push(v___x_62_, v___x_37_);
lean_inc_ref(v___x_60_);
v___x_64_ = lean_array_push(v___x_63_, v___x_60_);
lean_inc_ref(v___x_61_);
v___x_65_ = lean_array_push(v___x_64_, v___x_61_);
v___x_66_ = lean_array_push(v___x_65_, v___x_37_);
v___x_67_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_67_, 0, v___y_57_);
lean_ctor_set(v___x_67_, 1, v___x_66_);
v___x_68_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_34_, v_read_20_, v___x_67_, v___y_28_);
if (lean_ptr_tag(v___x_68_) == 0)
{
lean_object* v_a_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v_a_69_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_a_69_);
lean_dec_ref_known(v___x_68_, 1);
v___x_70_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_70_, 0, v_fvarId_21_);
v___x_71_ = lean_mk_empty_array_with_capacity(v___x_22_);
v___x_72_ = lean_array_push(v___x_71_, v___x_37_);
v___x_73_ = lean_array_push(v___x_72_, v___x_60_);
v___x_74_ = lean_array_push(v___x_73_, v___x_61_);
v___x_75_ = lean_array_push(v___x_74_, v___x_70_);
v___x_76_ = lean_array_push(v___x_75_, v___x_37_);
v___x_77_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_77_, 0, v___y_58_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_34_, v_decl_23_, v___x_77_, v___y_28_);
if (lean_ptr_tag(v___x_78_) == 0)
{
lean_object* v_a_79_; lean_object* v___x_80_; 
v_a_79_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_a_79_);
lean_dec_ref_known(v___x_78_, 1);
v___x_80_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_80_, 0, v_a_79_);
lean_ctor_set(v___x_80_, 1, v_k_24_);
if (lean_obj_tag(v_fst_25_) == 1)
{
lean_object* v_val_81_; lean_object* v___x_82_; 
v_val_81_ = lean_ctor_get(v_fst_25_, 0);
lean_inc(v_val_81_);
v___x_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_82_, 0, v_val_81_);
lean_ctor_set(v___x_82_, 1, v___x_80_);
v___y_49_ = v_a_69_;
v___y_50_ = v___x_82_;
goto v___jp_48_;
}
else
{
v___y_49_ = v_a_69_;
v___y_50_ = v___x_80_;
goto v___jp_48_;
}
}
else
{
lean_object* v_a_83_; lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_90_; 
lean_dec(v_a_69_);
lean_del_object(v___x_46_);
lean_dec(v_a_44_);
lean_dec_ref(v_k_24_);
v_a_83_ = lean_ctor_get(v___x_78_, 0);
v_isSharedCheck_90_ = !lean_is_exclusive(v___x_78_);
if (v_isSharedCheck_90_ == 0)
{
v___x_85_ = v___x_78_;
v_isShared_86_ = v_isSharedCheck_90_;
goto v_resetjp_84_;
}
else
{
lean_inc(v_a_83_);
lean_dec(v___x_78_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_90_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___x_88_; 
if (v_isShared_86_ == 0)
{
v___x_88_ = v___x_85_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v_a_83_);
v___x_88_ = v_reuseFailAlloc_89_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
return v___x_88_;
}
}
}
}
else
{
lean_object* v_a_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_98_; 
lean_dec_ref_known(v___x_61_, 1);
lean_dec_ref_known(v___x_60_, 1);
lean_dec(v___y_58_);
lean_del_object(v___x_46_);
lean_dec(v_a_44_);
lean_dec_ref(v_k_24_);
lean_dec_ref(v_decl_23_);
lean_dec(v_fvarId_21_);
v_a_91_ = lean_ctor_get(v___x_68_, 0);
v_isSharedCheck_98_ = !lean_is_exclusive(v___x_68_);
if (v_isSharedCheck_98_ == 0)
{
v___x_93_ = v___x_68_;
v_isShared_94_ = v_isSharedCheck_98_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_a_91_);
lean_dec(v___x_68_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_98_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_96_; 
if (v_isShared_94_ == 0)
{
v___x_96_ = v___x_93_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v_a_91_);
v___x_96_ = v_reuseFailAlloc_97_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
return v___x_96_;
}
}
}
}
v___jp_99_:
{
if (v_natIndex_26_ == 0)
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__1));
v___x_102_ = l_Lean_Name_mkStr2(v___x_14_, v___x_101_);
v___y_57_ = v___y_100_;
v___y_58_ = v___x_102_;
goto v___jp_56_;
}
else
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___closed__2));
v___x_104_ = l_Lean_Name_mkStr2(v___x_14_, v___x_103_);
v___y_57_ = v___y_100_;
v___y_58_ = v___x_104_;
goto v___jp_56_;
}
}
}
}
else
{
lean_object* v_a_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_117_; 
lean_dec_ref(v_k_24_);
lean_dec_ref(v_decl_23_);
lean_dec(v_fvarId_21_);
lean_dec_ref(v_read_20_);
lean_dec(v_fvarId_18_);
lean_dec_ref(v___x_14_);
v_a_110_ = lean_ctor_get(v___x_43_, 0);
v_isSharedCheck_117_ = !lean_is_exclusive(v___x_43_);
if (v_isSharedCheck_117_ == 0)
{
v___x_112_ = v___x_43_;
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_a_110_);
lean_dec(v___x_43_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_115_; 
if (v_isShared_113_ == 0)
{
v___x_115_ = v___x_112_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_a_110_);
v___x_115_ = v_reuseFailAlloc_116_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
return v___x_115_;
}
}
}
}
else
{
lean_object* v_a_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_125_; 
lean_dec_ref(v_k_24_);
lean_dec_ref(v_decl_23_);
lean_dec(v_fvarId_21_);
lean_dec_ref(v_read_20_);
lean_dec(v_fvarId_18_);
lean_dec_ref(v_type_17_);
lean_dec(v_fvarId_15_);
lean_dec_ref(v___x_14_);
v_a_118_ = lean_ctor_get(v___x_32_, 0);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_125_ == 0)
{
v___x_120_ = v___x_32_;
v_isShared_121_ = v_isSharedCheck_125_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_a_118_);
lean_dec(v___x_32_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_125_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___x_123_; 
if (v_isShared_121_ == 0)
{
v___x_123_ = v___x_120_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v_a_118_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
return v___x_123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___boxed(lean_object** _args){
lean_object* v___x_126_ = _args[0];
lean_object* v___x_127_ = _args[1];
lean_object* v_fvarId_128_ = _args[2];
lean_object* v___x_129_ = _args[3];
lean_object* v_type_130_ = _args[4];
lean_object* v_fvarId_131_ = _args[5];
lean_object* v___x_132_ = _args[6];
lean_object* v_read_133_ = _args[7];
lean_object* v_fvarId_134_ = _args[8];
lean_object* v___x_135_ = _args[9];
lean_object* v_decl_136_ = _args[10];
lean_object* v_k_137_ = _args[11];
lean_object* v_fst_138_ = _args[12];
lean_object* v_natIndex_139_ = _args[13];
lean_object* v___y_140_ = _args[14];
lean_object* v___y_141_ = _args[15];
lean_object* v___y_142_ = _args[16];
lean_object* v___y_143_ = _args[17];
lean_object* v___y_144_ = _args[18];
_start:
{
uint8_t v_natIndex_boxed_145_; lean_object* v_res_146_; 
v_natIndex_boxed_145_ = lean_unbox(v_natIndex_139_);
v_res_146_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1(v___x_126_, v___x_127_, v_fvarId_128_, v___x_129_, v_type_130_, v_fvarId_131_, v___x_132_, v_read_133_, v_fvarId_134_, v___x_135_, v_decl_136_, v_k_137_, v_fst_138_, v_natIndex_boxed_145_, v___y_140_, v___y_141_, v___y_142_, v___y_143_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
lean_dec(v_fst_138_);
lean_dec(v___x_135_);
lean_dec(v___x_132_);
lean_dec(v___x_129_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f(lean_object* v_read_167_, lean_object* v_k_168_){
_start:
{
lean_object* v_value_169_; 
v_value_169_ = lean_ctor_get(v_read_167_, 3);
if (lean_obj_tag(v_value_169_) == 9)
{
lean_object* v_fvarId_170_; lean_object* v_fn_171_; lean_object* v_args_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v_fvarId_170_ = lean_ctor_get(v_read_167_, 0);
v_fn_171_ = lean_ctor_get(v_value_169_, 0);
v_args_172_ = lean_ctor_get(v_value_169_, 1);
v___x_173_ = lean_array_get_size(v_args_172_);
v___x_174_ = lean_unsigned_to_nat(4u);
v___x_175_ = lean_nat_dec_eq(v___x_173_, v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; 
lean_dec_ref(v_k_168_);
lean_dec_ref(v_read_167_);
v___x_176_ = lean_box(0);
return v___x_176_;
}
else
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = lean_unsigned_to_nat(0u);
v___x_178_ = lean_array_fget_borrowed(v_args_172_, v___x_177_);
if (lean_obj_tag(v___x_178_) == 0)
{
lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_179_ = lean_unsigned_to_nat(1u);
v___x_180_ = lean_array_fget(v_args_172_, v___x_179_);
if (lean_obj_tag(v___x_180_) == 1)
{
lean_object* v_fvarId_181_; lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_282_; 
v_fvarId_181_ = lean_ctor_get(v___x_180_, 0);
v_isSharedCheck_282_ = !lean_is_exclusive(v___x_180_);
if (v_isSharedCheck_282_ == 0)
{
v___x_183_ = v___x_180_;
v_isShared_184_ = v_isSharedCheck_282_;
goto v_resetjp_182_;
}
else
{
lean_inc(v_fvarId_181_);
lean_dec(v___x_180_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_282_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_185_ = lean_unsigned_to_nat(2u);
v___x_186_ = lean_array_fget(v_args_172_, v___x_185_);
if (lean_obj_tag(v___x_186_) == 1)
{
lean_object* v_fvarId_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_280_; 
v_fvarId_187_ = lean_ctor_get(v___x_186_, 0);
v_isSharedCheck_280_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_280_ == 0)
{
v___x_189_ = v___x_186_;
v_isShared_190_ = v_isSharedCheck_280_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_fvarId_187_);
lean_dec(v___x_186_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_280_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = lean_unsigned_to_nat(3u);
v___x_192_ = lean_array_fget_borrowed(v_args_172_, v___x_191_);
if (lean_obj_tag(v___x_192_) == 0)
{
lean_object* v___x_193_; lean_object* v___x_194_; uint8_t v_natIndex_195_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_200_; lean_object* v___y_201_; lean_object* v___y_202_; lean_object* v___y_203_; lean_object* v___y_204_; lean_object* v_fst_214_; lean_object* v_snd_215_; lean_object* v___y_250_; 
v___x_193_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__0));
v___x_194_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__2));
v_natIndex_195_ = lean_name_eq(v_fn_171_, v___x_194_);
if (v_natIndex_195_ == 0)
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__10));
v___x_277_ = lean_name_eq(v_fn_171_, v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; 
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_del_object(v___x_183_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_k_168_);
lean_dec_ref(v_read_167_);
v___x_278_ = lean_box(0);
return v___x_278_;
}
else
{
goto v___jp_253_;
}
}
else
{
goto v___jp_253_;
}
v___jp_196_:
{
uint8_t v___x_205_; 
v___x_205_ = lean_name_eq(v___y_203_, v___y_204_);
lean_dec(v___y_203_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; 
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec_ref(v___y_200_);
lean_dec(v___y_199_);
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_206_ = lean_box(0);
return v___x_206_;
}
else
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___f_209_; lean_object* v___x_211_; 
v___x_207_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__4));
v___x_208_ = lean_box(v_natIndex_195_);
v___f_209_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__1___boxed), 19, 14);
lean_closure_set(v___f_209_, 0, v___x_207_);
lean_closure_set(v___f_209_, 1, v___x_193_);
lean_closure_set(v___f_209_, 2, v_fvarId_181_);
lean_closure_set(v___f_209_, 3, v___x_185_);
lean_closure_set(v___f_209_, 4, v___y_200_);
lean_closure_set(v___f_209_, 5, v_fvarId_187_);
lean_closure_set(v___f_209_, 6, v___x_174_);
lean_closure_set(v___f_209_, 7, v_read_167_);
lean_closure_set(v___f_209_, 8, v___y_202_);
lean_closure_set(v___f_209_, 9, v___y_198_);
lean_closure_set(v___f_209_, 10, v___y_197_);
lean_closure_set(v___f_209_, 11, v___y_201_);
lean_closure_set(v___f_209_, 12, v___y_199_);
lean_closure_set(v___f_209_, 13, v___x_208_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 0, v___f_209_);
v___x_211_ = v___x_189_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v___f_209_);
v___x_211_ = v_reuseFailAlloc_212_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
return v___x_211_;
}
}
}
v___jp_213_:
{
if (lean_ptr_tag(v_snd_215_) == 0)
{
lean_object* v_decl_216_; lean_object* v_value_217_; 
v_decl_216_ = lean_ctor_get(v_snd_215_, 0);
lean_inc_ref(v_decl_216_);
v_value_217_ = lean_ctor_get(v_decl_216_, 3);
if (lean_obj_tag(v_value_217_) == 9)
{
lean_object* v_k_218_; lean_object* v_type_219_; lean_object* v_fn_220_; lean_object* v_args_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v_k_218_ = lean_ctor_get(v_snd_215_, 1);
lean_inc_ref(v_k_218_);
lean_dec_ref_known(v_snd_215_, 2);
v_type_219_ = lean_ctor_get(v_decl_216_, 2);
lean_inc_ref(v_type_219_);
v_fn_220_ = lean_ctor_get(v_value_217_, 0);
lean_inc(v_fn_220_);
v_args_221_ = lean_ctor_get(v_value_217_, 1);
v___x_222_ = lean_array_get_size(v_args_221_);
v___x_223_ = lean_unsigned_to_nat(5u);
v___x_224_ = lean_nat_dec_eq(v___x_222_, v___x_223_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; 
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_225_ = lean_box(0);
return v___x_225_;
}
else
{
lean_object* v___x_226_; 
v___x_226_ = lean_array_fget_borrowed(v_args_221_, v___x_177_);
if (lean_obj_tag(v___x_226_) == 0)
{
lean_object* v___x_227_; 
v___x_227_ = lean_array_fget_borrowed(v_args_221_, v___x_179_);
if (lean_obj_tag(v___x_227_) == 1)
{
lean_object* v_fvarId_228_; lean_object* v___x_229_; 
v_fvarId_228_ = lean_ctor_get(v___x_227_, 0);
v___x_229_ = lean_array_fget_borrowed(v_args_221_, v___x_185_);
if (lean_obj_tag(v___x_229_) == 1)
{
lean_object* v_fvarId_230_; lean_object* v___x_231_; 
v_fvarId_230_ = lean_ctor_get(v___x_229_, 0);
v___x_231_ = lean_array_fget_borrowed(v_args_221_, v___x_191_);
if (lean_obj_tag(v___x_231_) == 1)
{
lean_object* v_fvarId_232_; lean_object* v___x_233_; 
v_fvarId_232_ = lean_ctor_get(v___x_231_, 0);
lean_inc(v_fvarId_232_);
v___x_233_ = lean_array_fget_borrowed(v_args_221_, v___x_174_);
if (lean_obj_tag(v___x_233_) == 0)
{
uint8_t v___x_234_; 
v___x_234_ = l_Lean_instBEqFVarId_beq(v_fvarId_181_, v_fvarId_228_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; 
lean_dec(v_fvarId_232_);
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_235_ = lean_box(0);
return v___x_235_;
}
else
{
uint8_t v___x_236_; 
v___x_236_ = l_Lean_instBEqFVarId_beq(v_fvarId_187_, v_fvarId_230_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; 
lean_dec(v_fvarId_232_);
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_237_ = lean_box(0);
return v___x_237_;
}
else
{
uint8_t v___x_238_; 
v___x_238_ = l_Lean_instBEqFVarId_beq(v_fvarId_232_, v_fvarId_170_);
if (v___x_238_ == 0)
{
if (v_natIndex_195_ == 0)
{
lean_object* v___x_239_; 
v___x_239_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__6));
v___y_197_ = v_decl_216_;
v___y_198_ = v___x_223_;
v___y_199_ = v_fst_214_;
v___y_200_ = v_type_219_;
v___y_201_ = v_k_218_;
v___y_202_ = v_fvarId_232_;
v___y_203_ = v_fn_220_;
v___y_204_ = v___x_239_;
goto v___jp_196_;
}
else
{
lean_object* v___x_240_; 
v___x_240_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__8));
v___y_197_ = v_decl_216_;
v___y_198_ = v___x_223_;
v___y_199_ = v_fst_214_;
v___y_200_ = v_type_219_;
v___y_201_ = v_k_218_;
v___y_202_ = v_fvarId_232_;
v___y_203_ = v_fn_220_;
v___y_204_ = v___x_240_;
goto v___jp_196_;
}
}
else
{
lean_object* v___x_241_; 
lean_dec(v_fvarId_232_);
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_241_ = lean_box(0);
return v___x_241_;
}
}
}
}
else
{
lean_object* v___x_242_; 
lean_dec(v_fvarId_232_);
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_242_ = lean_box(0);
return v___x_242_;
}
}
else
{
lean_object* v___x_243_; 
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_243_ = lean_box(0);
return v___x_243_;
}
}
else
{
lean_object* v___x_244_; 
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_244_ = lean_box(0);
return v___x_244_;
}
}
else
{
lean_object* v___x_245_; 
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_245_ = lean_box(0);
return v___x_245_;
}
}
else
{
lean_object* v___x_246_; 
lean_dec(v_fn_220_);
lean_dec_ref(v_type_219_);
lean_dec_ref(v_k_218_);
lean_dec_ref(v_decl_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_246_ = lean_box(0);
return v___x_246_;
}
}
}
else
{
lean_object* v___x_247_; 
lean_dec_ref(v_decl_216_);
lean_dec_ref_known(v_snd_215_, 2);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_247_ = lean_box(0);
return v___x_247_;
}
}
else
{
lean_object* v___x_248_; 
lean_dec_ref(v_snd_215_);
lean_dec(v_fst_214_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_248_ = lean_box(0);
return v___x_248_;
}
}
v___jp_249_:
{
lean_object* v_fst_251_; lean_object* v_snd_252_; 
v_fst_251_ = lean_ctor_get(v___y_250_, 0);
lean_inc(v_fst_251_);
v_snd_252_ = lean_ctor_get(v___y_250_, 1);
lean_inc(v_snd_252_);
lean_dec_ref(v___y_250_);
v_fst_214_ = v_fst_251_;
v_snd_215_ = v_snd_252_;
goto v___jp_213_;
}
v___jp_253_:
{
if (lean_ptr_tag(v_k_168_) == 0)
{
lean_object* v_decl_254_; lean_object* v_value_255_; 
v_decl_254_ = lean_ctor_get(v_k_168_, 0);
v_value_255_ = lean_ctor_get(v_decl_254_, 3);
lean_inc(v_value_255_);
if (lean_obj_tag(v_value_255_) == 5)
{
lean_object* v_k_256_; lean_object* v_i_257_; lean_object* v_args_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_273_; 
v_k_256_ = lean_ctor_get(v_k_168_, 1);
v_i_257_ = lean_ctor_get(v_value_255_, 0);
v_args_258_ = lean_ctor_get(v_value_255_, 1);
v_isSharedCheck_273_ = !lean_is_exclusive(v_value_255_);
if (v_isSharedCheck_273_ == 0)
{
v___x_260_ = v_value_255_;
v_isShared_261_ = v_isSharedCheck_273_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_args_258_);
lean_inc(v_i_257_);
lean_dec(v_value_255_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_273_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_262_ = lean_array_get_size(v_args_258_);
v___x_263_ = lean_nat_dec_eq(v___x_262_, v___x_177_);
if (v___x_263_ == 0)
{
lean_object* v___x_265_; 
lean_del_object(v___x_183_);
if (v_isShared_261_ == 0)
{
v___x_265_ = v___x_260_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_i_257_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_args_258_);
v___x_265_ = v_reuseFailAlloc_267_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_object* v___x_266_; 
v___x_266_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0(v_k_168_, v___x_265_);
lean_dec_ref(v___x_265_);
v___y_250_ = v___x_266_;
goto v___jp_249_;
}
}
else
{
uint8_t v___x_268_; 
lean_inc_ref(v_k_256_);
lean_inc_ref(v_decl_254_);
lean_del_object(v___x_260_);
lean_dec_ref(v_args_258_);
lean_dec_ref_known(v_k_168_, 2);
v___x_268_ = l_Lean_Compiler_LCNF_CtorInfo_isScalar(v_i_257_);
lean_dec_ref(v_i_257_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; 
lean_dec_ref(v_k_256_);
lean_dec_ref(v_decl_254_);
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_del_object(v___x_183_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_read_167_);
v___x_269_ = lean_box(0);
return v___x_269_;
}
else
{
lean_object* v___x_271_; 
if (v_isShared_184_ == 0)
{
lean_ctor_set(v___x_183_, 0, v_decl_254_);
v___x_271_ = v___x_183_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v_decl_254_);
v___x_271_ = v_reuseFailAlloc_272_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
v_fst_214_ = v___x_271_;
v_snd_215_ = v_k_256_;
goto v___jp_213_;
}
}
}
}
}
else
{
lean_object* v___x_274_; 
lean_del_object(v___x_183_);
v___x_274_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___lam__0(v_k_168_, v_value_255_);
lean_dec(v_value_255_);
v___y_250_ = v___x_274_;
goto v___jp_249_;
}
}
else
{
lean_object* v___x_275_; 
lean_del_object(v___x_183_);
v___x_275_ = lean_box(0);
v_fst_214_ = v___x_275_;
v_snd_215_ = v_k_168_;
goto v___jp_213_;
}
}
}
else
{
lean_object* v___x_279_; 
lean_del_object(v___x_189_);
lean_dec(v_fvarId_187_);
lean_del_object(v___x_183_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_k_168_);
lean_dec_ref(v_read_167_);
v___x_279_ = lean_box(0);
return v___x_279_;
}
}
}
else
{
lean_object* v___x_281_; 
lean_dec(v___x_186_);
lean_del_object(v___x_183_);
lean_dec(v_fvarId_181_);
lean_dec_ref(v_k_168_);
lean_dec_ref(v_read_167_);
v___x_281_ = lean_box(0);
return v___x_281_;
}
}
}
else
{
lean_object* v___x_283_; 
lean_dec(v___x_180_);
lean_dec_ref(v_k_168_);
lean_dec_ref(v_read_167_);
v___x_283_ = lean_box(0);
return v___x_283_;
}
}
else
{
lean_object* v___x_284_; 
lean_dec_ref(v_k_168_);
lean_dec_ref(v_read_167_);
v___x_284_ = lean_box(0);
return v___x_284_;
}
}
}
else
{
lean_object* v___x_285_; 
lean_dec_ref(v_k_168_);
lean_dec_ref(v_read_167_);
v___x_285_ = lean_box(0);
return v___x_285_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(lean_object* v_a_286_, lean_object* v_x_287_){
_start:
{
if (!lean_is_scalar(v_x_287_))
{
lean_object* v_key_289_; lean_object* v_tail_290_; uint8_t v___x_291_; 
v_key_289_ = lean_ctor_get(v_x_287_, 0);
v_tail_290_ = lean_ctor_get(v_x_287_, 2);
v___x_291_ = l_Lean_instBEqFVarId_beq(v_key_289_, v_a_286_);
if (v___x_291_ == 0)
{
v_x_287_ = v_tail_290_;
goto _start;
}
else
{
return v___x_291_;
}
}
else
{
uint8_t v___x_288_; 
v___x_288_ = 0;
return v___x_288_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg___boxed(lean_object* v_a_293_, lean_object* v_x_294_){
_start:
{
uint8_t v_res_295_; lean_object* v_r_296_; 
v_res_295_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_293_, v_x_294_);
lean_dec(v_x_294_);
lean_dec(v_a_293_);
v_r_296_ = lean_box(v_res_295_);
return v_r_296_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(lean_object* v_m_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_buckets_299_; lean_object* v___x_300_; uint64_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v_fold_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v___x_307_; size_t v___x_308_; size_t v___x_309_; size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; lean_object* v___x_313_; uint8_t v___x_314_; 
v_buckets_299_ = lean_ctor_get(v_m_297_, 1);
v___x_300_ = lean_array_get_size(v_buckets_299_);
v___x_301_ = l_Lean_instHashableFVarId_hash(v_a_298_);
v___x_302_ = 32ULL;
v___x_303_ = lean_uint64_shift_right(v___x_301_, v___x_302_);
v_fold_304_ = lean_uint64_xor(v___x_301_, v___x_303_);
v___x_305_ = 16ULL;
v___x_306_ = lean_uint64_shift_right(v_fold_304_, v___x_305_);
v___x_307_ = lean_uint64_xor(v_fold_304_, v___x_306_);
v___x_308_ = lean_uint64_to_usize(v___x_307_);
v___x_309_ = lean_usize_of_nat(v___x_300_);
v___x_310_ = ((size_t)1ULL);
v___x_311_ = lean_usize_sub(v___x_309_, v___x_310_);
v___x_312_ = lean_usize_land(v___x_308_, v___x_311_);
v___x_313_ = lean_array_uget_borrowed(v_buckets_299_, v___x_312_);
v___x_314_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_298_, v___x_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg___boxed(lean_object* v_m_315_, lean_object* v_a_316_){
_start:
{
uint8_t v_res_317_; lean_object* v_r_318_; 
v_res_317_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_m_315_, v_a_316_);
lean_dec(v_a_316_);
lean_dec_ref(v_m_315_);
v_r_318_ = lean_box(v_res_317_);
return v_r_318_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(lean_object* v_n_319_, lean_object* v_v_x3f_320_){
_start:
{
lean_object* v___y_322_; 
if (!lean_is_scalar(v_v_x3f_320_))
{
lean_object* v_val_326_; 
v_val_326_ = lean_ctor_get(v_v_x3f_320_, 0);
v___y_322_ = v_val_326_;
goto v___jp_321_;
}
else
{
lean_object* v___x_325_; 
v___x_325_ = lean_unsigned_to_nat(0u);
v___y_322_ = v___x_325_;
goto v___jp_321_;
}
v___jp_321_:
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = lean_nat_add(v___y_322_, v_n_319_);
v___x_324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
return v___x_324_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0___boxed(lean_object* v_n_327_, lean_object* v_v_x3f_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_327_, v_v_x3f_328_);
lean_dec(v_v_x3f_328_);
lean_dec(v_n_327_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(lean_object* v_n_330_, lean_object* v_a_331_, lean_object* v_x_332_){
_start:
{
if (!lean_is_scalar(v_x_332_))
{
lean_object* v_key_337_; lean_object* v_value_338_; lean_object* v_tail_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_354_; 
v_key_337_ = lean_ctor_get(v_x_332_, 0);
v_value_338_ = lean_ctor_get(v_x_332_, 1);
v_tail_339_ = lean_ctor_get(v_x_332_, 2);
v_isSharedCheck_354_ = !lean_is_exclusive(v_x_332_);
if (v_isSharedCheck_354_ == 0)
{
v___x_341_ = v_x_332_;
v_isShared_342_ = v_isSharedCheck_354_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_tail_339_);
lean_inc(v_value_338_);
lean_inc(v_key_337_);
lean_dec(v_x_332_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_354_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
uint8_t v___x_343_; 
v___x_343_ = l_Lean_instBEqFVarId_beq(v_key_337_, v_a_331_);
if (v___x_343_ == 0)
{
lean_object* v_tail_344_; lean_object* v___x_346_; 
v_tail_344_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_330_, v_a_331_, v_tail_339_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 2, v_tail_344_);
v___x_346_ = v___x_341_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_key_337_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_value_338_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v_tail_344_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
return v___x_346_;
}
}
else
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v_val_350_; lean_object* v___x_352_; 
lean_dec(v_key_337_);
v___x_348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_348_, 0, v_value_338_);
v___x_349_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_330_, v___x_348_);
lean_dec_ref_known(v___x_348_, 1);
v_val_350_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_val_350_);
lean_dec(v___x_349_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 1, v_val_350_);
lean_ctor_set(v___x_341_, 0, v_a_331_);
v___x_352_ = v___x_341_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_a_331_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_val_350_);
lean_ctor_set(v_reuseFailAlloc_353_, 2, v_tail_339_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
}
}
else
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v_val_335_; lean_object* v___x_336_; 
v___x_333_ = lean_box(0);
v___x_334_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___lam__0(v_n_330_, v___x_333_);
v_val_335_ = lean_ctor_get(v___x_334_, 0);
lean_inc(v_val_335_);
lean_dec(v___x_334_);
v___x_336_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_336_, 0, v_a_331_);
lean_ctor_set(v___x_336_, 1, v_val_335_);
lean_ctor_set(v___x_336_, 2, v_x_332_);
return v___x_336_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5___boxed(lean_object* v_n_355_, lean_object* v_a_356_, lean_object* v_x_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_355_, v_a_356_, v_x_357_);
lean_dec(v_n_355_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(lean_object* v_x_359_, lean_object* v_x_360_){
_start:
{
if (!lean_is_scalar(v_x_360_))
{
lean_object* v_key_361_; lean_object* v_value_362_; lean_object* v_tail_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_386_; 
v_key_361_ = lean_ctor_get(v_x_360_, 0);
v_value_362_ = lean_ctor_get(v_x_360_, 1);
v_tail_363_ = lean_ctor_get(v_x_360_, 2);
v_isSharedCheck_386_ = !lean_is_exclusive(v_x_360_);
if (v_isSharedCheck_386_ == 0)
{
v___x_365_ = v_x_360_;
v_isShared_366_ = v_isSharedCheck_386_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_tail_363_);
lean_inc(v_value_362_);
lean_inc(v_key_361_);
lean_dec(v_x_360_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_386_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_367_; uint64_t v___x_368_; uint64_t v___x_369_; uint64_t v___x_370_; uint64_t v_fold_371_; uint64_t v___x_372_; uint64_t v___x_373_; uint64_t v___x_374_; size_t v___x_375_; size_t v___x_376_; size_t v___x_377_; size_t v___x_378_; size_t v___x_379_; lean_object* v___x_380_; lean_object* v___x_382_; 
v___x_367_ = lean_array_get_size(v_x_359_);
v___x_368_ = l_Lean_instHashableFVarId_hash(v_key_361_);
v___x_369_ = 32ULL;
v___x_370_ = lean_uint64_shift_right(v___x_368_, v___x_369_);
v_fold_371_ = lean_uint64_xor(v___x_368_, v___x_370_);
v___x_372_ = 16ULL;
v___x_373_ = lean_uint64_shift_right(v_fold_371_, v___x_372_);
v___x_374_ = lean_uint64_xor(v_fold_371_, v___x_373_);
v___x_375_ = lean_uint64_to_usize(v___x_374_);
v___x_376_ = lean_usize_of_nat(v___x_367_);
v___x_377_ = ((size_t)1ULL);
v___x_378_ = lean_usize_sub(v___x_376_, v___x_377_);
v___x_379_ = lean_usize_land(v___x_375_, v___x_378_);
v___x_380_ = lean_array_uget_borrowed(v_x_359_, v___x_379_);
lean_inc(v___x_380_);
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 2, v___x_380_);
v___x_382_ = v___x_365_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v_key_361_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_value_362_);
lean_ctor_set(v_reuseFailAlloc_385_, 2, v___x_380_);
v___x_382_ = v_reuseFailAlloc_385_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
lean_object* v___x_383_; 
v___x_383_ = lean_array_uset(v_x_359_, v___x_379_, v___x_382_);
v_x_359_ = v___x_383_;
v_x_360_ = v_tail_363_;
goto _start;
}
}
}
else
{
return v_x_359_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(lean_object* v_i_387_, lean_object* v_source_388_, lean_object* v_target_389_){
_start:
{
lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_390_ = lean_array_get_size(v_source_388_);
v___x_391_ = lean_nat_dec_lt(v_i_387_, v___x_390_);
if (v___x_391_ == 0)
{
lean_dec_ref(v_source_388_);
lean_dec(v_i_387_);
return v_target_389_;
}
else
{
lean_object* v_xs_392_; lean_object* v_es_393_; lean_object* v___x_394_; lean_object* v_source_395_; lean_object* v_target_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v_xs_392_ = lean_ensure_exclusive_array(v_source_388_);
v_es_393_ = lean_array_fget_borrowed(v_xs_392_, v_i_387_);
v___x_394_ = lean_box(0);
v_source_395_ = lean_array_fset_exclusive_no_dec(v_xs_392_, v_i_387_, v___x_394_);
v_target_396_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(v_target_389_, v_es_393_);
v___x_397_ = lean_unsigned_to_nat(1u);
v___x_398_ = lean_nat_add(v_i_387_, v___x_397_);
lean_dec(v_i_387_);
v_i_387_ = v___x_398_;
v_source_388_ = v_source_395_;
v_target_389_ = v_target_396_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(lean_object* v_data_400_){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v_nbuckets_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_401_ = lean_array_get_size(v_data_400_);
v___x_402_ = lean_unsigned_to_nat(2u);
v_nbuckets_403_ = lean_nat_mul(v___x_401_, v___x_402_);
v___x_404_ = lean_unsigned_to_nat(0u);
v___x_405_ = lean_box(0);
v___x_406_ = lean_mk_array(v_nbuckets_403_, v___x_405_);
v___x_407_ = lean_array_propagate_mark(v_data_400_, v___x_406_);
v___x_408_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(v___x_404_, v_data_400_, v___x_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(lean_object* v_n_409_, lean_object* v_m_410_, lean_object* v_a_411_){
_start:
{
lean_object* v_size_412_; lean_object* v_buckets_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_461_; 
v_size_412_ = lean_ctor_get(v_m_410_, 0);
v_buckets_413_ = lean_ctor_get(v_m_410_, 1);
v_isSharedCheck_461_ = !lean_is_exclusive(v_m_410_);
if (v_isSharedCheck_461_ == 0)
{
v___x_415_ = v_m_410_;
v_isShared_416_ = v_isSharedCheck_461_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_buckets_413_);
lean_inc(v_size_412_);
lean_dec(v_m_410_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_461_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v_fold_421_; uint64_t v___x_422_; uint64_t v___x_423_; uint64_t v___x_424_; size_t v___x_425_; size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; size_t v___x_429_; lean_object* v_bkt_430_; uint8_t v___x_431_; 
v___x_417_ = lean_array_get_size(v_buckets_413_);
v___x_418_ = l_Lean_instHashableFVarId_hash(v_a_411_);
v___x_419_ = 32ULL;
v___x_420_ = lean_uint64_shift_right(v___x_418_, v___x_419_);
v_fold_421_ = lean_uint64_xor(v___x_418_, v___x_420_);
v___x_422_ = 16ULL;
v___x_423_ = lean_uint64_shift_right(v_fold_421_, v___x_422_);
v___x_424_ = lean_uint64_xor(v_fold_421_, v___x_423_);
v___x_425_ = lean_uint64_to_usize(v___x_424_);
v___x_426_ = lean_usize_of_nat(v___x_417_);
v___x_427_ = ((size_t)1ULL);
v___x_428_ = lean_usize_sub(v___x_426_, v___x_427_);
v___x_429_ = lean_usize_land(v___x_425_, v___x_428_);
v_bkt_430_ = lean_array_uget_borrowed(v_buckets_413_, v___x_429_);
v___x_431_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_411_, v_bkt_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; lean_object* v_size_x27_433_; lean_object* v___x_434_; lean_object* v_buckets_x27_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_432_ = lean_unsigned_to_nat(1u);
v_size_x27_433_ = lean_nat_add(v_size_412_, v___x_432_);
lean_dec(v_size_412_);
lean_inc(v_bkt_430_);
v___x_434_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_434_, 0, v_a_411_);
lean_ctor_set(v___x_434_, 1, v_n_409_);
lean_ctor_set(v___x_434_, 2, v_bkt_430_);
v_buckets_x27_435_ = lean_array_uset(v_buckets_413_, v___x_429_, v___x_434_);
v___x_436_ = lean_unsigned_to_nat(4u);
v___x_437_ = lean_nat_mul(v_size_x27_433_, v___x_436_);
v___x_438_ = lean_unsigned_to_nat(3u);
v___x_439_ = lean_nat_div(v___x_437_, v___x_438_);
lean_dec(v___x_437_);
v___x_440_ = lean_array_get_size(v_buckets_x27_435_);
v___x_441_ = lean_nat_dec_le(v___x_439_, v___x_440_);
lean_dec(v___x_439_);
if (v___x_441_ == 0)
{
lean_object* v_val_442_; lean_object* v___x_444_; 
v_val_442_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_buckets_x27_435_);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 1, v_val_442_);
lean_ctor_set(v___x_415_, 0, v_size_x27_433_);
v___x_444_ = v___x_415_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v_size_x27_433_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_val_442_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
return v___x_444_;
}
}
else
{
lean_object* v___x_447_; 
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 1, v_buckets_x27_435_);
lean_ctor_set(v___x_415_, 0, v_size_x27_433_);
v___x_447_ = v___x_415_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_size_x27_433_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_buckets_x27_435_);
v___x_447_ = v_reuseFailAlloc_448_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
return v___x_447_;
}
}
}
else
{
lean_object* v___x_449_; lean_object* v_buckets_x27_450_; lean_object* v_bkt_x27_451_; lean_object* v___y_453_; uint8_t v___x_458_; 
lean_inc(v_bkt_430_);
v___x_449_ = lean_box(0);
v_buckets_x27_450_ = lean_array_uset(v_buckets_413_, v___x_429_, v___x_449_);
lean_inc(v_a_411_);
v_bkt_x27_451_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_409_, v_a_411_, v_bkt_430_);
lean_dec(v_n_409_);
v___x_458_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_411_, v_bkt_x27_451_);
lean_dec(v_a_411_);
if (v___x_458_ == 0)
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = lean_unsigned_to_nat(1u);
v___x_460_ = lean_nat_sub(v_size_412_, v___x_459_);
lean_dec(v_size_412_);
v___y_453_ = v___x_460_;
goto v___jp_452_;
}
else
{
v___y_453_ = v_size_412_;
goto v___jp_452_;
}
v___jp_452_:
{
lean_object* v___x_454_; lean_object* v___x_456_; 
v___x_454_ = lean_array_uset(v_buckets_x27_450_, v___x_429_, v_bkt_x27_451_);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 1, v___x_454_);
lean_ctor_set(v___x_415_, 0, v___y_453_);
v___x_456_ = v___x_415_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___y_453_);
lean_ctor_set(v_reuseFailAlloc_457_, 1, v___x_454_);
v___x_456_ = v_reuseFailAlloc_457_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
return v___x_456_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(lean_object* v_m_462_, lean_object* v_a_463_, lean_object* v_b_464_){
_start:
{
lean_object* v_size_465_; lean_object* v_buckets_466_; lean_object* v___x_467_; uint64_t v___x_468_; uint64_t v___x_469_; uint64_t v___x_470_; uint64_t v_fold_471_; uint64_t v___x_472_; uint64_t v___x_473_; uint64_t v___x_474_; size_t v___x_475_; size_t v___x_476_; size_t v___x_477_; size_t v___x_478_; size_t v___x_479_; lean_object* v_bkt_480_; uint8_t v___x_481_; 
v_size_465_ = lean_ctor_get(v_m_462_, 0);
v_buckets_466_ = lean_ctor_get(v_m_462_, 1);
v___x_467_ = lean_array_get_size(v_buckets_466_);
v___x_468_ = l_Lean_instHashableFVarId_hash(v_a_463_);
v___x_469_ = 32ULL;
v___x_470_ = lean_uint64_shift_right(v___x_468_, v___x_469_);
v_fold_471_ = lean_uint64_xor(v___x_468_, v___x_470_);
v___x_472_ = 16ULL;
v___x_473_ = lean_uint64_shift_right(v_fold_471_, v___x_472_);
v___x_474_ = lean_uint64_xor(v_fold_471_, v___x_473_);
v___x_475_ = lean_uint64_to_usize(v___x_474_);
v___x_476_ = lean_usize_of_nat(v___x_467_);
v___x_477_ = ((size_t)1ULL);
v___x_478_ = lean_usize_sub(v___x_476_, v___x_477_);
v___x_479_ = lean_usize_land(v___x_475_, v___x_478_);
v_bkt_480_ = lean_array_uget_borrowed(v_buckets_466_, v___x_479_);
v___x_481_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_463_, v_bkt_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_502_; 
lean_inc_ref(v_buckets_466_);
lean_inc(v_size_465_);
v_isSharedCheck_502_ = !lean_is_exclusive(v_m_462_);
if (v_isSharedCheck_502_ == 0)
{
lean_object* v_unused_503_; lean_object* v_unused_504_; 
v_unused_503_ = lean_ctor_get(v_m_462_, 1);
lean_dec(v_unused_503_);
v_unused_504_ = lean_ctor_get(v_m_462_, 0);
lean_dec(v_unused_504_);
v___x_483_ = v_m_462_;
v_isShared_484_ = v_isSharedCheck_502_;
goto v_resetjp_482_;
}
else
{
lean_dec(v_m_462_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_502_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_485_; lean_object* v_size_x27_486_; lean_object* v___x_487_; lean_object* v_buckets_x27_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_485_ = lean_unsigned_to_nat(1u);
v_size_x27_486_ = lean_nat_add(v_size_465_, v___x_485_);
lean_dec(v_size_465_);
lean_inc(v_bkt_480_);
v___x_487_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_487_, 0, v_a_463_);
lean_ctor_set(v___x_487_, 1, v_b_464_);
lean_ctor_set(v___x_487_, 2, v_bkt_480_);
v_buckets_x27_488_ = lean_array_uset(v_buckets_466_, v___x_479_, v___x_487_);
v___x_489_ = lean_unsigned_to_nat(4u);
v___x_490_ = lean_nat_mul(v_size_x27_486_, v___x_489_);
v___x_491_ = lean_unsigned_to_nat(3u);
v___x_492_ = lean_nat_div(v___x_490_, v___x_491_);
lean_dec(v___x_490_);
v___x_493_ = lean_array_get_size(v_buckets_x27_488_);
v___x_494_ = lean_nat_dec_le(v___x_492_, v___x_493_);
lean_dec(v___x_492_);
if (v___x_494_ == 0)
{
lean_object* v_val_495_; lean_object* v___x_497_; 
v_val_495_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_buckets_x27_488_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 1, v_val_495_);
lean_ctor_set(v___x_483_, 0, v_size_x27_486_);
v___x_497_ = v___x_483_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_size_x27_486_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_val_495_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
else
{
lean_object* v___x_500_; 
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 1, v_buckets_x27_488_);
lean_ctor_set(v___x_483_, 0, v_size_x27_486_);
v___x_500_ = v___x_483_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_size_x27_486_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_buckets_x27_488_);
v___x_500_ = v_reuseFailAlloc_501_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
return v___x_500_;
}
}
}
}
else
{
lean_dec(v_b_464_);
lean_dec(v_a_463_);
return v_m_462_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(lean_object* v_msg_505_){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_unsigned_to_nat(0u);
v___x_507_ = lean_panic_fn_borrowed(v___x_506_, v_msg_505_);
return v___x_507_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3(void){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_511_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__2));
v___x_512_ = lean_unsigned_to_nat(11u);
v___x_513_ = lean_unsigned_to_nat(163u);
v___x_514_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__1));
v___x_515_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__0));
v___x_516_ = l_mkPanicMessageWithDecl(v___x_515_, v___x_514_, v___x_513_, v___x_512_, v___x_511_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(lean_object* v_a_517_, lean_object* v_x_518_){
_start:
{
if (!lean_is_scalar(v_x_518_))
{
lean_object* v_key_521_; lean_object* v_value_522_; lean_object* v_tail_523_; uint8_t v___x_524_; 
v_key_521_ = lean_ctor_get(v_x_518_, 0);
v_value_522_ = lean_ctor_get(v_x_518_, 1);
v_tail_523_ = lean_ctor_get(v_x_518_, 2);
v___x_524_ = l_Lean_instBEqFVarId_beq(v_key_521_, v_a_517_);
if (v___x_524_ == 0)
{
v_x_518_ = v_tail_523_;
goto _start;
}
else
{
lean_inc(v_value_522_);
return v_value_522_;
}
}
else
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3);
v___x_520_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(v___x_519_);
return v___x_520_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___boxed(lean_object* v_a_526_, lean_object* v_x_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(v_a_526_, v_x_527_);
lean_dec(v_x_527_);
lean_dec(v_a_526_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(lean_object* v_m_529_, lean_object* v_a_530_){
_start:
{
lean_object* v_buckets_531_; lean_object* v___x_532_; uint64_t v___x_533_; uint64_t v___x_534_; uint64_t v___x_535_; uint64_t v_fold_536_; uint64_t v___x_537_; uint64_t v___x_538_; uint64_t v___x_539_; size_t v___x_540_; size_t v___x_541_; size_t v___x_542_; size_t v___x_543_; size_t v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v_buckets_531_ = lean_ctor_get(v_m_529_, 1);
v___x_532_ = lean_array_get_size(v_buckets_531_);
v___x_533_ = l_Lean_instHashableFVarId_hash(v_a_530_);
v___x_534_ = 32ULL;
v___x_535_ = lean_uint64_shift_right(v___x_533_, v___x_534_);
v_fold_536_ = lean_uint64_xor(v___x_533_, v___x_535_);
v___x_537_ = 16ULL;
v___x_538_ = lean_uint64_shift_right(v_fold_536_, v___x_537_);
v___x_539_ = lean_uint64_xor(v_fold_536_, v___x_538_);
v___x_540_ = lean_uint64_to_usize(v___x_539_);
v___x_541_ = lean_usize_of_nat(v___x_532_);
v___x_542_ = ((size_t)1ULL);
v___x_543_ = lean_usize_sub(v___x_541_, v___x_542_);
v___x_544_ = lean_usize_land(v___x_540_, v___x_543_);
v___x_545_ = lean_array_uget_borrowed(v_buckets_531_, v___x_544_);
v___x_546_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(v_a_530_, v___x_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3___boxed(lean_object* v_m_547_, lean_object* v_a_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_m_547_, v_a_548_);
lean_dec(v_a_548_);
lean_dec_ref(v_m_547_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(lean_object* v_alt_550_, lean_object* v_f_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
lean_object* v___y_559_; 
switch(lean_ptr_tag(v_alt_550_))
{
case 0:
{
lean_object* v_code_578_; 
v_code_578_ = lean_ctor_get(v_alt_550_, 2);
lean_inc_ref(v_code_578_);
v___y_559_ = v_code_578_;
goto v___jp_558_;
}
case 1:
{
lean_object* v_code_579_; 
v_code_579_ = lean_ctor_get(v_alt_550_, 1);
lean_inc_ref(v_code_579_);
v___y_559_ = v_code_579_;
goto v___jp_558_;
}
case 2:
{
lean_object* v_code_580_; 
v_code_580_ = lean_ctor_get(v_alt_550_, 0);
lean_inc_ref(v_code_580_);
v___y_559_ = v_code_580_;
goto v___jp_558_;
}
default: LEAN_UNREACHABLE();
}
v___jp_558_:
{
lean_object* v___x_560_; 
lean_inc(v___y_556_);
lean_inc_ref(v___y_555_);
lean_inc(v___y_554_);
lean_inc_ref(v___y_553_);
lean_inc(v___y_552_);
v___x_560_ = lean_apply_7(v_f_551_, v___y_559_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, lean_box(0));
if (lean_ptr_tag(v___x_560_) == 0)
{
lean_object* v_a_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_569_; 
v_a_561_ = lean_ctor_get(v___x_560_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_560_);
if (v_isSharedCheck_569_ == 0)
{
v___x_563_ = v___x_560_;
v_isShared_564_ = v_isSharedCheck_569_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_a_561_);
lean_dec(v___x_560_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_569_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___x_565_; lean_object* v___x_567_; 
v___x_565_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_550_, v_a_561_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 0, v___x_565_);
v___x_567_ = v___x_563_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___x_565_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
return v___x_567_;
}
}
}
else
{
lean_object* v_a_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_577_; 
lean_dec_ref(v_alt_550_);
v_a_570_ = lean_ctor_get(v___x_560_, 0);
v_isSharedCheck_577_ = !lean_is_exclusive(v___x_560_);
if (v_isSharedCheck_577_ == 0)
{
v___x_572_ = v___x_560_;
v_isShared_573_ = v_isSharedCheck_577_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_a_570_);
lean_dec(v___x_560_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_577_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_575_; 
if (v_isShared_573_ == 0)
{
v___x_575_ = v___x_572_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_a_570_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg___boxed(lean_object* v_alt_581_, lean_object* v_f_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_alt_581_, v_f_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
return v_res_589_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_590_ = lean_box(0);
v___x_591_ = lean_unsigned_to_nat(16u);
v___x_592_ = lean_mk_array(v___x_591_, v___x_590_);
return v___x_592_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1(void){
_start:
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_593_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0);
v___x_594_ = lean_unsigned_to_nat(0u);
v___x_595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_594_);
lean_ctor_set(v___x_595_, 1, v___x_593_);
return v___x_595_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2(void){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1);
v___x_597_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_597_, 0, v___x_596_);
lean_ctor_set(v___x_597_, 1, v___x_596_);
lean_ctor_set(v___x_597_, 2, v___x_596_);
lean_ctor_set(v___x_597_, 3, v___x_596_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed(lean_object* v_x_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(v_x_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(lean_object* v_i_606_, lean_object* v_as_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = lean_array_get_size(v_as_607_);
v___x_615_ = lean_nat_dec_lt(v_i_606_, v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; 
lean_dec(v_i_606_);
v___x_616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_616_, 0, v_as_607_);
return v___x_616_;
}
else
{
lean_object* v___f_617_; lean_object* v_a_618_; lean_object* v___x_619_; 
v___f_617_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed), 7, 0);
v_a_618_ = lean_array_fget_borrowed(v_as_607_, v_i_606_);
lean_inc(v_a_618_);
v___x_619_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_a_618_, v___f_617_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_);
if (lean_ptr_tag(v___x_619_) == 0)
{
lean_object* v_a_620_; size_t v___x_621_; size_t v___x_622_; uint8_t v___x_623_; 
v_a_620_ = lean_ctor_get(v___x_619_, 0);
lean_inc(v_a_620_);
lean_dec_ref_known(v___x_619_, 1);
v___x_621_ = lean_ptr_addr(v_a_618_);
v___x_622_ = lean_ptr_addr(v_a_620_);
v___x_623_ = lean_usize_dec_eq(v___x_621_, v___x_622_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_624_ = lean_unsigned_to_nat(1u);
v___x_625_ = lean_nat_add(v_i_606_, v___x_624_);
v___x_626_ = lean_array_fset(v_as_607_, v_i_606_, v_a_620_);
lean_dec(v_i_606_);
v_i_606_ = v___x_625_;
v_as_607_ = v___x_626_;
goto _start;
}
else
{
lean_object* v___x_628_; lean_object* v___x_629_; 
lean_dec(v_a_620_);
v___x_628_ = lean_unsigned_to_nat(1u);
v___x_629_ = lean_nat_add(v_i_606_, v___x_628_);
lean_dec(v_i_606_);
v_i_606_ = v___x_629_;
goto _start;
}
}
else
{
lean_object* v_a_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_638_; 
lean_dec_ref(v_as_607_);
lean_dec(v_i_606_);
v_a_631_ = lean_ctor_get(v___x_619_, 0);
v_isSharedCheck_638_ = !lean_is_exclusive(v___x_619_);
if (v_isSharedCheck_638_ == 0)
{
v___x_633_ = v___x_619_;
v_isShared_634_ = v_isSharedCheck_638_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_a_631_);
lean_dec(v___x_619_);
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
v_reuseFailAlloc_637_ = lean_alloc_ctor(1, 1, 0);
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
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(lean_object* v_code_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_){
_start:
{
switch(lean_ptr_tag(v_code_639_))
{
case 0:
{
lean_object* v_decl_646_; lean_object* v_k_647_; lean_object* v___x_648_; 
v_decl_646_ = lean_ctor_get(v_code_639_, 0);
v_k_647_ = lean_ctor_get(v_code_639_, 1);
lean_inc_ref(v_k_647_);
v___x_648_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_647_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_648_) == 0)
{
lean_object* v_a_649_; lean_object* v___x_651_; uint8_t v_isShared_652_; uint8_t v_isSharedCheck_674_; 
v_a_649_ = lean_ctor_get(v___x_648_, 0);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_648_);
if (v_isSharedCheck_674_ == 0)
{
v___x_651_ = v___x_648_;
v_isShared_652_ = v_isSharedCheck_674_;
goto v_resetjp_650_;
}
else
{
lean_inc(v_a_649_);
lean_dec(v___x_648_);
v___x_651_ = lean_box(0);
v_isShared_652_ = v_isSharedCheck_674_;
goto v_resetjp_650_;
}
v_resetjp_650_:
{
lean_object* v___x_653_; 
lean_inc(v_a_649_);
lean_inc_ref(v_decl_646_);
v___x_653_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f(v_decl_646_, v_a_649_);
if (lean_obj_tag(v___x_653_) == 1)
{
lean_object* v_val_654_; lean_object* v___x_655_; 
lean_del_object(v___x_651_);
lean_dec(v_a_649_);
lean_dec_ref_known(v_code_639_, 2);
v_val_654_ = lean_ctor_get(v___x_653_, 0);
lean_inc(v_val_654_);
lean_dec_ref_known(v___x_653_, 1);
lean_inc(v_a_644_);
lean_inc_ref(v_a_643_);
lean_inc(v_a_642_);
lean_inc_ref(v_a_641_);
v___x_655_ = lean_apply_5(v_val_654_, v_a_641_, v_a_642_, v_a_643_, v_a_644_, lean_box(0));
return v___x_655_;
}
else
{
size_t v___x_656_; size_t v___x_657_; uint8_t v___x_658_; 
lean_dec(v___x_653_);
v___x_656_ = lean_ptr_addr(v_k_647_);
v___x_657_ = lean_ptr_addr(v_a_649_);
v___x_658_ = lean_usize_dec_eq(v___x_656_, v___x_657_);
if (v___x_658_ == 0)
{
lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_668_; 
lean_inc_ref(v_decl_646_);
v_isSharedCheck_668_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_668_ == 0)
{
lean_object* v_unused_669_; lean_object* v_unused_670_; 
v_unused_669_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_669_);
v_unused_670_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_670_);
v___x_660_ = v_code_639_;
v_isShared_661_ = v_isSharedCheck_668_;
goto v_resetjp_659_;
}
else
{
lean_dec(v_code_639_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_668_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_663_; 
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 1, v_a_649_);
v___x_663_ = v___x_660_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v_decl_646_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v_a_649_);
v___x_663_ = v_reuseFailAlloc_667_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
lean_object* v___x_665_; 
if (v_isShared_652_ == 0)
{
lean_ctor_set(v___x_651_, 0, v___x_663_);
v___x_665_ = v___x_651_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_663_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
}
else
{
lean_object* v___x_672_; 
lean_dec(v_a_649_);
if (v_isShared_652_ == 0)
{
lean_ctor_set(v___x_651_, 0, v_code_639_);
v___x_672_ = v___x_651_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_code_639_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_code_639_, 2);
return v___x_648_;
}
}
case 2:
{
lean_object* v_decl_675_; lean_object* v_k_676_; lean_object* v_params_677_; lean_object* v_type_678_; lean_object* v_value_679_; uint8_t v___x_680_; lean_object* v___x_681_; 
v_decl_675_ = lean_ctor_get(v_code_639_, 0);
v_k_676_ = lean_ctor_get(v_code_639_, 1);
v_params_677_ = lean_ctor_get(v_decl_675_, 2);
v_type_678_ = lean_ctor_get(v_decl_675_, 3);
v_value_679_ = lean_ctor_get(v_decl_675_, 4);
v___x_680_ = 1;
lean_inc_ref(v_value_679_);
v___x_681_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_value_679_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_681_) == 0)
{
lean_object* v_a_682_; lean_object* v___x_683_; 
v_a_682_ = lean_ctor_get(v___x_681_, 0);
lean_inc(v_a_682_);
lean_dec_ref_known(v___x_681_, 1);
lean_inc_ref(v_params_677_);
lean_inc_ref(v_type_678_);
lean_inc_ref(v_decl_675_);
v___x_683_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_680_, v_decl_675_, v_type_678_, v_params_677_, v_a_682_, v_a_642_);
if (lean_ptr_tag(v___x_683_) == 0)
{
lean_object* v_a_684_; lean_object* v___x_685_; 
v_a_684_ = lean_ctor_get(v___x_683_, 0);
lean_inc(v_a_684_);
lean_dec_ref_known(v___x_683_, 1);
lean_inc_ref(v_k_676_);
v___x_685_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_676_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_685_) == 0)
{
lean_object* v_a_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_723_; 
v_a_686_ = lean_ctor_get(v___x_685_, 0);
v_isSharedCheck_723_ = !lean_is_exclusive(v___x_685_);
if (v_isSharedCheck_723_ == 0)
{
v___x_688_ = v___x_685_;
v_isShared_689_ = v_isSharedCheck_723_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_a_686_);
lean_dec(v___x_685_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_723_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
size_t v___x_690_; size_t v___x_691_; uint8_t v___x_692_; 
v___x_690_ = lean_ptr_addr(v_k_676_);
v___x_691_ = lean_ptr_addr(v_a_686_);
v___x_692_ = lean_usize_dec_eq(v___x_690_, v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_702_; 
v_isSharedCheck_702_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_702_ == 0)
{
lean_object* v_unused_703_; lean_object* v_unused_704_; 
v_unused_703_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_703_);
v_unused_704_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_704_);
v___x_694_ = v_code_639_;
v_isShared_695_ = v_isSharedCheck_702_;
goto v_resetjp_693_;
}
else
{
lean_dec(v_code_639_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_702_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_697_; 
if (v_isShared_695_ == 0)
{
lean_ctor_set(v___x_694_, 1, v_a_686_);
lean_ctor_set(v___x_694_, 0, v_a_684_);
v___x_697_ = v___x_694_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_a_684_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v_a_686_);
v___x_697_ = v_reuseFailAlloc_701_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_699_; 
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 0, v___x_697_);
v___x_699_ = v___x_688_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 1, 0);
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
size_t v___x_705_; size_t v___x_706_; uint8_t v___x_707_; 
v___x_705_ = lean_ptr_addr(v_decl_675_);
v___x_706_ = lean_ptr_addr(v_a_684_);
v___x_707_ = lean_usize_dec_eq(v___x_705_, v___x_706_);
if (v___x_707_ == 0)
{
lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_717_; 
v_isSharedCheck_717_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_717_ == 0)
{
lean_object* v_unused_718_; lean_object* v_unused_719_; 
v_unused_718_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_718_);
v_unused_719_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_719_);
v___x_709_ = v_code_639_;
v_isShared_710_ = v_isSharedCheck_717_;
goto v_resetjp_708_;
}
else
{
lean_dec(v_code_639_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_717_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___x_712_; 
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 1, v_a_686_);
lean_ctor_set(v___x_709_, 0, v_a_684_);
v___x_712_ = v___x_709_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_a_684_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v_a_686_);
v___x_712_ = v_reuseFailAlloc_716_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
lean_object* v___x_714_; 
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 0, v___x_712_);
v___x_714_ = v___x_688_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v___x_712_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return v___x_714_;
}
}
}
}
else
{
lean_object* v___x_721_; 
lean_dec(v_a_686_);
lean_dec(v_a_684_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 0, v_code_639_);
v___x_721_ = v___x_688_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v_code_639_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
}
}
else
{
lean_dec(v_a_684_);
lean_dec_ref_known(v_code_639_, 2);
return v___x_685_;
}
}
else
{
lean_object* v_a_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_731_; 
lean_dec_ref_known(v_code_639_, 2);
v_a_724_ = lean_ctor_get(v___x_683_, 0);
v_isSharedCheck_731_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_731_ == 0)
{
v___x_726_ = v___x_683_;
v_isShared_727_ = v_isSharedCheck_731_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_a_724_);
lean_dec(v___x_683_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_731_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_729_; 
if (v_isShared_727_ == 0)
{
v___x_729_ = v___x_726_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_a_724_);
v___x_729_ = v_reuseFailAlloc_730_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
return v___x_729_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_639_, 2);
return v___x_681_;
}
}
case 4:
{
lean_object* v_cases_732_; lean_object* v_typeName_733_; lean_object* v_resultType_734_; lean_object* v_discr_735_; lean_object* v_alts_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_775_; 
v_cases_732_ = lean_ctor_get(v_code_639_, 0);
lean_inc_ref(v_cases_732_);
v_typeName_733_ = lean_ctor_get(v_cases_732_, 0);
v_resultType_734_ = lean_ctor_get(v_cases_732_, 1);
v_discr_735_ = lean_ctor_get(v_cases_732_, 2);
v_alts_736_ = lean_ctor_get(v_cases_732_, 3);
v_isSharedCheck_775_ = !lean_is_exclusive(v_cases_732_);
if (v_isSharedCheck_775_ == 0)
{
v___x_738_ = v_cases_732_;
v_isShared_739_ = v_isSharedCheck_775_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_alts_736_);
lean_inc(v_discr_735_);
lean_inc(v_resultType_734_);
lean_inc(v_typeName_733_);
lean_dec(v_cases_732_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_775_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_740_; lean_object* v___x_741_; 
v___x_740_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_736_);
v___x_741_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(v___x_740_, v_alts_736_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_741_) == 0)
{
lean_object* v_a_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_766_; 
v_a_742_ = lean_ctor_get(v___x_741_, 0);
v_isSharedCheck_766_ = !lean_is_exclusive(v___x_741_);
if (v_isSharedCheck_766_ == 0)
{
v___x_744_ = v___x_741_;
v_isShared_745_ = v_isSharedCheck_766_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_a_742_);
lean_dec(v___x_741_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_766_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
size_t v___x_746_; size_t v___x_747_; uint8_t v___x_748_; 
v___x_746_ = lean_ptr_addr(v_alts_736_);
lean_dec_ref(v_alts_736_);
v___x_747_ = lean_ptr_addr(v_a_742_);
v___x_748_ = lean_usize_dec_eq(v___x_746_, v___x_747_);
if (v___x_748_ == 0)
{
lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_761_; 
v_isSharedCheck_761_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_761_ == 0)
{
lean_object* v_unused_762_; 
v_unused_762_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_762_);
v___x_750_ = v_code_639_;
v_isShared_751_ = v_isSharedCheck_761_;
goto v_resetjp_749_;
}
else
{
lean_dec(v_code_639_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_761_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_753_; 
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 3, v_a_742_);
v___x_753_ = v___x_738_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_typeName_733_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_resultType_734_);
lean_ctor_set(v_reuseFailAlloc_760_, 2, v_discr_735_);
lean_ctor_set(v_reuseFailAlloc_760_, 3, v_a_742_);
v___x_753_ = v_reuseFailAlloc_760_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
lean_object* v___x_755_; 
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 0, v___x_753_);
v___x_755_ = v___x_750_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_753_);
v___x_755_ = v_reuseFailAlloc_759_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
lean_object* v___x_757_; 
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v___x_755_);
v___x_757_ = v___x_744_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v___x_755_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
}
}
}
else
{
lean_object* v___x_764_; 
lean_dec(v_a_742_);
lean_del_object(v___x_738_);
lean_dec(v_discr_735_);
lean_dec_ref(v_resultType_734_);
lean_dec(v_typeName_733_);
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v_code_639_);
v___x_764_ = v___x_744_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v_code_639_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
}
}
}
}
else
{
lean_object* v_a_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_774_; 
lean_del_object(v___x_738_);
lean_dec_ref(v_alts_736_);
lean_dec(v_discr_735_);
lean_dec_ref(v_resultType_734_);
lean_dec(v_typeName_733_);
lean_dec_ref_known(v_code_639_, 1);
v_a_767_ = lean_ctor_get(v___x_741_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_741_);
if (v_isSharedCheck_774_ == 0)
{
v___x_769_ = v___x_741_;
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_a_767_);
lean_dec(v___x_741_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_772_; 
if (v_isShared_770_ == 0)
{
v___x_772_ = v___x_769_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_a_767_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
}
}
case 7:
{
lean_object* v_fvarId_776_; lean_object* v_i_777_; lean_object* v_y_778_; lean_object* v_k_779_; lean_object* v___x_780_; 
v_fvarId_776_ = lean_ctor_get(v_code_639_, 0);
v_i_777_ = lean_ctor_get(v_code_639_, 1);
v_y_778_ = lean_ctor_get(v_code_639_, 2);
v_k_779_ = lean_ctor_get(v_code_639_, 3);
lean_inc_ref(v_k_779_);
v___x_780_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_779_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_780_) == 0)
{
lean_object* v_a_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_805_; 
v_a_781_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_805_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_805_ == 0)
{
v___x_783_ = v___x_780_;
v_isShared_784_ = v_isSharedCheck_805_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_a_781_);
lean_dec(v___x_780_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_805_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
size_t v___x_785_; size_t v___x_786_; uint8_t v___x_787_; 
v___x_785_ = lean_ptr_addr(v_k_779_);
v___x_786_ = lean_ptr_addr(v_a_781_);
v___x_787_ = lean_usize_dec_eq(v___x_785_, v___x_786_);
if (v___x_787_ == 0)
{
lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_797_; 
lean_inc(v_y_778_);
lean_inc(v_i_777_);
lean_inc(v_fvarId_776_);
v_isSharedCheck_797_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_797_ == 0)
{
lean_object* v_unused_798_; lean_object* v_unused_799_; lean_object* v_unused_800_; lean_object* v_unused_801_; 
v_unused_798_ = lean_ctor_get(v_code_639_, 3);
lean_dec(v_unused_798_);
v_unused_799_ = lean_ctor_get(v_code_639_, 2);
lean_dec(v_unused_799_);
v_unused_800_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_800_);
v_unused_801_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_801_);
v___x_789_ = v_code_639_;
v_isShared_790_ = v_isSharedCheck_797_;
goto v_resetjp_788_;
}
else
{
lean_dec(v_code_639_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_797_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
lean_ctor_set(v___x_789_, 3, v_a_781_);
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_fvarId_776_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_i_777_);
lean_ctor_set(v_reuseFailAlloc_796_, 2, v_y_778_);
lean_ctor_set(v_reuseFailAlloc_796_, 3, v_a_781_);
v___x_792_ = v_reuseFailAlloc_796_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
lean_object* v___x_794_; 
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v___x_792_);
v___x_794_ = v___x_783_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v___x_792_);
v___x_794_ = v_reuseFailAlloc_795_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
return v___x_794_;
}
}
}
}
else
{
lean_object* v___x_803_; 
lean_dec(v_a_781_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v_code_639_);
v___x_803_ = v___x_783_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_code_639_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
return v___x_803_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_639_, 4);
return v___x_780_;
}
}
case 8:
{
lean_object* v_fvarId_806_; lean_object* v_i_807_; lean_object* v_y_808_; lean_object* v_k_809_; lean_object* v___x_810_; 
v_fvarId_806_ = lean_ctor_get(v_code_639_, 0);
v_i_807_ = lean_ctor_get(v_code_639_, 1);
v_y_808_ = lean_ctor_get(v_code_639_, 2);
v_k_809_ = lean_ctor_get(v_code_639_, 3);
lean_inc_ref(v_k_809_);
v___x_810_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_809_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_810_) == 0)
{
lean_object* v_a_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_835_; 
v_a_811_ = lean_ctor_get(v___x_810_, 0);
v_isSharedCheck_835_ = !lean_is_exclusive(v___x_810_);
if (v_isSharedCheck_835_ == 0)
{
v___x_813_ = v___x_810_;
v_isShared_814_ = v_isSharedCheck_835_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_a_811_);
lean_dec(v___x_810_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_835_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
size_t v___x_815_; size_t v___x_816_; uint8_t v___x_817_; 
v___x_815_ = lean_ptr_addr(v_k_809_);
v___x_816_ = lean_ptr_addr(v_a_811_);
v___x_817_ = lean_usize_dec_eq(v___x_815_, v___x_816_);
if (v___x_817_ == 0)
{
lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_827_; 
lean_inc(v_y_808_);
lean_inc(v_i_807_);
lean_inc(v_fvarId_806_);
v_isSharedCheck_827_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_827_ == 0)
{
lean_object* v_unused_828_; lean_object* v_unused_829_; lean_object* v_unused_830_; lean_object* v_unused_831_; 
v_unused_828_ = lean_ctor_get(v_code_639_, 3);
lean_dec(v_unused_828_);
v_unused_829_ = lean_ctor_get(v_code_639_, 2);
lean_dec(v_unused_829_);
v_unused_830_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_830_);
v_unused_831_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_831_);
v___x_819_ = v_code_639_;
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
else
{
lean_dec(v_code_639_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_822_; 
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 3, v_a_811_);
v___x_822_ = v___x_819_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v_fvarId_806_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v_i_807_);
lean_ctor_set(v_reuseFailAlloc_826_, 2, v_y_808_);
lean_ctor_set(v_reuseFailAlloc_826_, 3, v_a_811_);
v___x_822_ = v_reuseFailAlloc_826_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
lean_object* v___x_824_; 
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 0, v___x_822_);
v___x_824_ = v___x_813_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_822_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
}
else
{
lean_object* v___x_833_; 
lean_dec(v_a_811_);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 0, v_code_639_);
v___x_833_ = v___x_813_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_code_639_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_639_, 4);
return v___x_810_;
}
}
case 9:
{
lean_object* v_fvarId_836_; lean_object* v_i_837_; lean_object* v_offset_838_; lean_object* v_y_839_; lean_object* v_ty_840_; lean_object* v_k_841_; lean_object* v___x_842_; 
v_fvarId_836_ = lean_ctor_get(v_code_639_, 0);
v_i_837_ = lean_ctor_get(v_code_639_, 1);
v_offset_838_ = lean_ctor_get(v_code_639_, 2);
v_y_839_ = lean_ctor_get(v_code_639_, 3);
v_ty_840_ = lean_ctor_get(v_code_639_, 4);
v_k_841_ = lean_ctor_get(v_code_639_, 5);
lean_inc_ref(v_k_841_);
v___x_842_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_841_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_842_) == 0)
{
lean_object* v_a_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_869_; 
v_a_843_ = lean_ctor_get(v___x_842_, 0);
v_isSharedCheck_869_ = !lean_is_exclusive(v___x_842_);
if (v_isSharedCheck_869_ == 0)
{
v___x_845_ = v___x_842_;
v_isShared_846_ = v_isSharedCheck_869_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_a_843_);
lean_dec(v___x_842_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_869_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
size_t v___x_847_; size_t v___x_848_; uint8_t v___x_849_; 
v___x_847_ = lean_ptr_addr(v_k_841_);
v___x_848_ = lean_ptr_addr(v_a_843_);
v___x_849_ = lean_usize_dec_eq(v___x_847_, v___x_848_);
if (v___x_849_ == 0)
{
lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_859_; 
lean_inc_ref(v_ty_840_);
lean_inc(v_y_839_);
lean_inc(v_offset_838_);
lean_inc(v_i_837_);
lean_inc(v_fvarId_836_);
v_isSharedCheck_859_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_859_ == 0)
{
lean_object* v_unused_860_; lean_object* v_unused_861_; lean_object* v_unused_862_; lean_object* v_unused_863_; lean_object* v_unused_864_; lean_object* v_unused_865_; 
v_unused_860_ = lean_ctor_get(v_code_639_, 5);
lean_dec(v_unused_860_);
v_unused_861_ = lean_ctor_get(v_code_639_, 4);
lean_dec(v_unused_861_);
v_unused_862_ = lean_ctor_get(v_code_639_, 3);
lean_dec(v_unused_862_);
v_unused_863_ = lean_ctor_get(v_code_639_, 2);
lean_dec(v_unused_863_);
v_unused_864_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_864_);
v_unused_865_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_865_);
v___x_851_ = v_code_639_;
v_isShared_852_ = v_isSharedCheck_859_;
goto v_resetjp_850_;
}
else
{
lean_dec(v_code_639_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_859_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_854_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 5, v_a_843_);
v___x_854_ = v___x_851_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v_fvarId_836_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v_i_837_);
lean_ctor_set(v_reuseFailAlloc_858_, 2, v_offset_838_);
lean_ctor_set(v_reuseFailAlloc_858_, 3, v_y_839_);
lean_ctor_set(v_reuseFailAlloc_858_, 4, v_ty_840_);
lean_ctor_set(v_reuseFailAlloc_858_, 5, v_a_843_);
v___x_854_ = v_reuseFailAlloc_858_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
lean_object* v___x_856_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v___x_854_);
v___x_856_ = v___x_845_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_854_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
}
else
{
lean_object* v___x_867_; 
lean_dec(v_a_843_);
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_code_639_);
v___x_867_ = v___x_845_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v_code_639_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_639_, 6);
return v___x_842_;
}
}
case 10:
{
lean_object* v_fvarId_870_; lean_object* v_cidx_871_; lean_object* v_k_872_; lean_object* v___x_873_; 
v_fvarId_870_ = lean_ctor_get(v_code_639_, 0);
v_cidx_871_ = lean_ctor_get(v_code_639_, 1);
v_k_872_ = lean_ctor_get(v_code_639_, 2);
lean_inc_ref(v_k_872_);
v___x_873_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_872_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_873_) == 0)
{
lean_object* v_a_874_; lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_897_; 
v_a_874_ = lean_ctor_get(v___x_873_, 0);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_873_);
if (v_isSharedCheck_897_ == 0)
{
v___x_876_ = v___x_873_;
v_isShared_877_ = v_isSharedCheck_897_;
goto v_resetjp_875_;
}
else
{
lean_inc(v_a_874_);
lean_dec(v___x_873_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_897_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
size_t v___x_878_; size_t v___x_879_; uint8_t v___x_880_; 
v___x_878_ = lean_ptr_addr(v_k_872_);
v___x_879_ = lean_ptr_addr(v_a_874_);
v___x_880_ = lean_usize_dec_eq(v___x_878_, v___x_879_);
if (v___x_880_ == 0)
{
lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_890_; 
lean_inc(v_cidx_871_);
lean_inc(v_fvarId_870_);
v_isSharedCheck_890_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_890_ == 0)
{
lean_object* v_unused_891_; lean_object* v_unused_892_; lean_object* v_unused_893_; 
v_unused_891_ = lean_ctor_get(v_code_639_, 2);
lean_dec(v_unused_891_);
v_unused_892_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_892_);
v_unused_893_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_893_);
v___x_882_ = v_code_639_;
v_isShared_883_ = v_isSharedCheck_890_;
goto v_resetjp_881_;
}
else
{
lean_dec(v_code_639_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_890_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_885_; 
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 2, v_a_874_);
v___x_885_ = v___x_882_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v_fvarId_870_);
lean_ctor_set(v_reuseFailAlloc_889_, 1, v_cidx_871_);
lean_ctor_set(v_reuseFailAlloc_889_, 2, v_a_874_);
v___x_885_ = v_reuseFailAlloc_889_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_887_; 
if (v_isShared_877_ == 0)
{
lean_ctor_set(v___x_876_, 0, v___x_885_);
v___x_887_ = v___x_876_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_885_);
v___x_887_ = v_reuseFailAlloc_888_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
return v___x_887_;
}
}
}
}
else
{
lean_object* v___x_895_; 
lean_dec(v_a_874_);
if (v_isShared_877_ == 0)
{
lean_ctor_set(v___x_876_, 0, v_code_639_);
v___x_895_ = v___x_876_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_code_639_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
return v___x_895_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_639_, 3);
return v___x_873_;
}
}
case 11:
{
lean_object* v_fvarId_898_; lean_object* v_n_899_; uint8_t v_check_900_; uint8_t v_persistent_901_; lean_object* v_k_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_955_; 
v_fvarId_898_ = lean_ctor_get(v_code_639_, 0);
v_n_899_ = lean_ctor_get(v_code_639_, 1);
v_check_900_ = lean_ctor_get_uint8(v_code_639_, sizeof(void*)*3);
v_persistent_901_ = lean_ctor_get_uint8(v_code_639_, sizeof(void*)*3 + 1);
v_k_902_ = lean_ctor_get(v_code_639_, 2);
v_isSharedCheck_955_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_955_ == 0)
{
v___x_904_ = v_code_639_;
v_isShared_905_ = v_isSharedCheck_955_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_k_902_);
lean_inc(v_n_899_);
lean_inc(v_fvarId_898_);
lean_dec(v_code_639_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_955_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_906_; lean_object* v_incTotal_907_; lean_object* v_decTotal_908_; lean_object* v_incAccum_909_; lean_object* v_decPlaced_910_; lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_954_; 
v___x_906_ = lean_st_ref_take(v_a_640_);
v_incTotal_907_ = lean_ctor_get(v___x_906_, 0);
v_decTotal_908_ = lean_ctor_get(v___x_906_, 1);
v_incAccum_909_ = lean_ctor_get(v___x_906_, 2);
v_decPlaced_910_ = lean_ctor_get(v___x_906_, 3);
v_isSharedCheck_954_ = !lean_is_exclusive(v___x_906_);
if (v_isSharedCheck_954_ == 0)
{
v___x_912_ = v___x_906_;
v_isShared_913_ = v_isSharedCheck_954_;
goto v_resetjp_911_;
}
else
{
lean_inc(v_decPlaced_910_);
lean_inc(v_incAccum_909_);
lean_inc(v_decTotal_908_);
lean_inc(v_incTotal_907_);
lean_dec(v___x_906_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_954_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
lean_object* v___x_914_; lean_object* v___x_916_; 
lean_inc(v_fvarId_898_);
lean_inc(v_n_899_);
v___x_914_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_899_, v_incTotal_907_, v_fvarId_898_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 0, v___x_914_);
v___x_916_ = v___x_912_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v___x_914_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_decTotal_908_);
lean_ctor_set(v_reuseFailAlloc_953_, 2, v_incAccum_909_);
lean_ctor_set(v_reuseFailAlloc_953_, 3, v_decPlaced_910_);
v___x_916_ = v_reuseFailAlloc_953_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_917_ = lean_st_ref_put(v_a_640_, v___x_916_);
v___x_918_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_902_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_918_) == 0)
{
lean_object* v_a_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_952_; 
v_a_919_ = lean_ctor_get(v___x_918_, 0);
v_isSharedCheck_952_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_952_ == 0)
{
v___x_921_ = v___x_918_;
v_isShared_922_ = v_isSharedCheck_952_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_a_919_);
lean_dec(v___x_918_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_952_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_923_; lean_object* v_incTotal_924_; lean_object* v_decTotal_925_; lean_object* v_incAccum_926_; lean_object* v_decPlaced_927_; lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_951_; 
v___x_923_ = lean_st_ref_take(v_a_640_);
v_incTotal_924_ = lean_ctor_get(v___x_923_, 0);
v_decTotal_925_ = lean_ctor_get(v___x_923_, 1);
v_incAccum_926_ = lean_ctor_get(v___x_923_, 2);
v_decPlaced_927_ = lean_ctor_get(v___x_923_, 3);
v_isSharedCheck_951_ = !lean_is_exclusive(v___x_923_);
if (v_isSharedCheck_951_ == 0)
{
v___x_929_ = v___x_923_;
v_isShared_930_ = v_isSharedCheck_951_;
goto v_resetjp_928_;
}
else
{
lean_inc(v_decPlaced_927_);
lean_inc(v_incAccum_926_);
lean_inc(v_decTotal_925_);
lean_inc(v_incTotal_924_);
lean_dec(v___x_923_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_951_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
lean_object* v___x_931_; lean_object* v___x_933_; 
lean_inc(v_fvarId_898_);
v___x_931_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_899_, v_incAccum_926_, v_fvarId_898_);
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 2, v___x_931_);
v___x_933_ = v___x_929_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v_incTotal_924_);
lean_ctor_set(v_reuseFailAlloc_950_, 1, v_decTotal_925_);
lean_ctor_set(v_reuseFailAlloc_950_, 2, v___x_931_);
lean_ctor_set(v_reuseFailAlloc_950_, 3, v_decPlaced_927_);
v___x_933_ = v_reuseFailAlloc_950_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v_incTotal_936_; lean_object* v_incAccum_937_; lean_object* v___x_938_; lean_object* v___x_939_; uint8_t v___x_940_; 
v___x_934_ = lean_st_ref_put(v_a_640_, v___x_933_);
v___x_935_ = lean_st_ref_get(v_a_640_);
v_incTotal_936_ = lean_ctor_get(v___x_935_, 0);
lean_inc_ref(v_incTotal_936_);
v_incAccum_937_ = lean_ctor_get(v___x_935_, 2);
lean_inc_ref(v_incAccum_937_);
lean_dec(v___x_935_);
v___x_938_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_incAccum_937_, v_fvarId_898_);
lean_dec_ref(v_incAccum_937_);
v___x_939_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_incTotal_936_, v_fvarId_898_);
lean_dec_ref(v_incTotal_936_);
v___x_940_ = lean_nat_dec_eq(v___x_938_, v___x_939_);
lean_dec(v___x_938_);
if (v___x_940_ == 0)
{
lean_object* v___x_942_; 
lean_dec(v___x_939_);
lean_del_object(v___x_904_);
lean_dec(v_fvarId_898_);
if (v_isShared_922_ == 0)
{
v___x_942_ = v___x_921_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_a_919_);
v___x_942_ = v_reuseFailAlloc_943_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
return v___x_942_;
}
}
else
{
lean_object* v___x_945_; 
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 2, v_a_919_);
lean_ctor_set(v___x_904_, 1, v___x_939_);
v___x_945_ = v___x_904_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_fvarId_898_);
lean_ctor_set(v_reuseFailAlloc_949_, 1, v___x_939_);
lean_ctor_set(v_reuseFailAlloc_949_, 2, v_a_919_);
lean_ctor_set_uint8(v_reuseFailAlloc_949_, sizeof(void*)*3, v_check_900_);
lean_ctor_set_uint8(v_reuseFailAlloc_949_, sizeof(void*)*3 + 1, v_persistent_901_);
v___x_945_ = v_reuseFailAlloc_949_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
lean_object* v___x_947_; 
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 0, v___x_945_);
v___x_947_ = v___x_921_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v___x_945_);
v___x_947_ = v_reuseFailAlloc_948_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
return v___x_947_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_904_);
lean_dec(v_n_899_);
lean_dec(v_fvarId_898_);
return v___x_918_;
}
}
}
}
}
case 12:
{
lean_object* v_fvarId_956_; lean_object* v_n_957_; uint8_t v_check_958_; uint8_t v_persistent_959_; lean_object* v_objs_x3f_960_; lean_object* v_k_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_1014_; 
v_fvarId_956_ = lean_ctor_get(v_code_639_, 0);
v_n_957_ = lean_ctor_get(v_code_639_, 1);
v_check_958_ = lean_ctor_get_uint8(v_code_639_, sizeof(void*)*4);
v_persistent_959_ = lean_ctor_get_uint8(v_code_639_, sizeof(void*)*4 + 1);
v_objs_x3f_960_ = lean_ctor_get(v_code_639_, 2);
v_k_961_ = lean_ctor_get(v_code_639_, 3);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_963_ = v_code_639_;
v_isShared_964_ = v_isSharedCheck_1014_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_k_961_);
lean_inc(v_objs_x3f_960_);
lean_inc(v_n_957_);
lean_inc(v_fvarId_956_);
lean_dec(v_code_639_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_1014_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_965_; lean_object* v_incTotal_966_; lean_object* v_decTotal_967_; lean_object* v_incAccum_968_; lean_object* v_decPlaced_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_1013_; 
v___x_965_ = lean_st_ref_take(v_a_640_);
v_incTotal_966_ = lean_ctor_get(v___x_965_, 0);
v_decTotal_967_ = lean_ctor_get(v___x_965_, 1);
v_incAccum_968_ = lean_ctor_get(v___x_965_, 2);
v_decPlaced_969_ = lean_ctor_get(v___x_965_, 3);
v_isSharedCheck_1013_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_1013_ == 0)
{
v___x_971_ = v___x_965_;
v_isShared_972_ = v_isSharedCheck_1013_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_decPlaced_969_);
lean_inc(v_incAccum_968_);
lean_inc(v_decTotal_967_);
lean_inc(v_incTotal_966_);
lean_dec(v___x_965_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_1013_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v___x_973_; lean_object* v___x_975_; 
lean_inc(v_fvarId_956_);
v___x_973_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_957_, v_decTotal_967_, v_fvarId_956_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 1, v___x_973_);
v___x_975_ = v___x_971_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_incTotal_966_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_1012_, 2, v_incAccum_968_);
lean_ctor_set(v_reuseFailAlloc_1012_, 3, v_decPlaced_969_);
v___x_975_ = v_reuseFailAlloc_1012_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_976_ = lean_st_ref_put(v_a_640_, v___x_975_);
v___x_977_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_961_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_977_) == 0)
{
lean_object* v_a_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_1011_; 
v_a_978_ = lean_ctor_get(v___x_977_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v___x_977_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_980_ = v___x_977_;
v_isShared_981_ = v_isSharedCheck_1011_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_a_978_);
lean_dec(v___x_977_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_1011_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_982_; lean_object* v_decTotal_983_; lean_object* v_decPlaced_984_; uint8_t v___x_985_; 
v___x_982_ = lean_st_ref_get(v_a_640_);
v_decTotal_983_ = lean_ctor_get(v___x_982_, 1);
lean_inc_ref(v_decTotal_983_);
v_decPlaced_984_ = lean_ctor_get(v___x_982_, 3);
lean_inc_ref(v_decPlaced_984_);
lean_dec(v___x_982_);
v___x_985_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_decPlaced_984_, v_fvarId_956_);
lean_dec_ref(v_decPlaced_984_);
if (v___x_985_ == 0)
{
lean_object* v___x_986_; lean_object* v_incTotal_987_; lean_object* v_decTotal_988_; lean_object* v_incAccum_989_; lean_object* v_decPlaced_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1007_; 
v___x_986_ = lean_st_ref_take(v_a_640_);
v_incTotal_987_ = lean_ctor_get(v___x_986_, 0);
v_decTotal_988_ = lean_ctor_get(v___x_986_, 1);
v_incAccum_989_ = lean_ctor_get(v___x_986_, 2);
v_decPlaced_990_ = lean_ctor_get(v___x_986_, 3);
v_isSharedCheck_1007_ = !lean_is_exclusive(v___x_986_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_992_ = v___x_986_;
v_isShared_993_ = v_isSharedCheck_1007_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_decPlaced_990_);
lean_inc(v_incAccum_989_);
lean_inc(v_decTotal_988_);
lean_inc(v_incTotal_987_);
lean_dec(v___x_986_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1007_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_997_; 
v___x_994_ = lean_box(0);
lean_inc(v_fvarId_956_);
v___x_995_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(v_decPlaced_990_, v_fvarId_956_, v___x_994_);
if (v_isShared_993_ == 0)
{
lean_ctor_set(v___x_992_, 3, v___x_995_);
v___x_997_ = v___x_992_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_incTotal_987_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_decTotal_988_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v_incAccum_989_);
lean_ctor_set(v_reuseFailAlloc_1006_, 3, v___x_995_);
v___x_997_ = v_reuseFailAlloc_1006_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1001_; 
v___x_998_ = lean_st_ref_put(v_a_640_, v___x_997_);
v___x_999_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_decTotal_983_, v_fvarId_956_);
lean_dec_ref(v_decTotal_983_);
if (v_isShared_964_ == 0)
{
lean_ctor_set(v___x_963_, 3, v_a_978_);
lean_ctor_set(v___x_963_, 1, v___x_999_);
v___x_1001_ = v___x_963_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_fvarId_956_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v___x_999_);
lean_ctor_set(v_reuseFailAlloc_1005_, 2, v_objs_x3f_960_);
lean_ctor_set(v_reuseFailAlloc_1005_, 3, v_a_978_);
lean_ctor_set_uint8(v_reuseFailAlloc_1005_, sizeof(void*)*4, v_check_958_);
lean_ctor_set_uint8(v_reuseFailAlloc_1005_, sizeof(void*)*4 + 1, v_persistent_959_);
v___x_1001_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
lean_object* v___x_1003_; 
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 0, v___x_1001_);
v___x_1003_ = v___x_980_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v___x_1001_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
}
}
}
else
{
lean_object* v___x_1009_; 
lean_dec_ref(v_decTotal_983_);
lean_del_object(v___x_963_);
lean_dec(v_objs_x3f_960_);
lean_dec(v_fvarId_956_);
if (v_isShared_981_ == 0)
{
v___x_1009_ = v___x_980_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_a_978_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
}
}
}
}
else
{
lean_del_object(v___x_963_);
lean_dec(v_objs_x3f_960_);
lean_dec(v_fvarId_956_);
return v___x_977_;
}
}
}
}
}
case 13:
{
lean_object* v_fvarId_1015_; lean_object* v_k_1016_; lean_object* v___x_1017_; 
v_fvarId_1015_ = lean_ctor_get(v_code_639_, 0);
v_k_1016_ = lean_ctor_get(v_code_639_, 1);
lean_inc_ref(v_k_1016_);
v___x_1017_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_1016_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_1017_) == 0)
{
lean_object* v_a_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1040_; 
v_a_1018_ = lean_ctor_get(v___x_1017_, 0);
v_isSharedCheck_1040_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1020_ = v___x_1017_;
v_isShared_1021_ = v_isSharedCheck_1040_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_a_1018_);
lean_dec(v___x_1017_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1040_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
size_t v___x_1022_; size_t v___x_1023_; uint8_t v___x_1024_; 
v___x_1022_ = lean_ptr_addr(v_k_1016_);
v___x_1023_ = lean_ptr_addr(v_a_1018_);
v___x_1024_ = lean_usize_dec_eq(v___x_1022_, v___x_1023_);
if (v___x_1024_ == 0)
{
lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1034_; 
lean_inc(v_fvarId_1015_);
v_isSharedCheck_1034_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_1034_ == 0)
{
lean_object* v_unused_1035_; lean_object* v_unused_1036_; 
v_unused_1035_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_1035_);
v_unused_1036_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_1036_);
v___x_1026_ = v_code_639_;
v_isShared_1027_ = v_isSharedCheck_1034_;
goto v_resetjp_1025_;
}
else
{
lean_dec(v_code_639_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1034_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v___x_1029_; 
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 1, v_a_1018_);
v___x_1029_ = v___x_1026_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_fvarId_1015_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_a_1018_);
v___x_1029_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
lean_object* v___x_1031_; 
if (v_isShared_1021_ == 0)
{
lean_ctor_set(v___x_1020_, 0, v___x_1029_);
v___x_1031_ = v___x_1020_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v___x_1029_);
v___x_1031_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
return v___x_1031_;
}
}
}
}
else
{
lean_object* v___x_1038_; 
lean_dec(v_a_1018_);
if (v_isShared_1021_ == 0)
{
lean_ctor_set(v___x_1020_, 0, v_code_639_);
v___x_1038_ = v___x_1020_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_code_639_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_639_, 2);
return v___x_1017_;
}
}
case 14:
{
lean_object* v_results_1041_; lean_object* v_fn_1042_; lean_object* v_args_1043_; lean_object* v_k_1044_; lean_object* v___x_1045_; 
v_results_1041_ = lean_ctor_get(v_code_639_, 0);
v_fn_1042_ = lean_ctor_get(v_code_639_, 1);
v_args_1043_ = lean_ctor_get(v_code_639_, 2);
v_k_1044_ = lean_ctor_get(v_code_639_, 3);
lean_inc_ref(v_k_1044_);
v___x_1045_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_1044_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
if (lean_ptr_tag(v___x_1045_) == 0)
{
lean_object* v_a_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1070_; 
v_a_1046_ = lean_ctor_get(v___x_1045_, 0);
v_isSharedCheck_1070_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1070_ == 0)
{
v___x_1048_ = v___x_1045_;
v_isShared_1049_ = v_isSharedCheck_1070_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_a_1046_);
lean_dec(v___x_1045_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1070_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
size_t v___x_1050_; size_t v___x_1051_; uint8_t v___x_1052_; 
v___x_1050_ = lean_ptr_addr(v_k_1044_);
v___x_1051_ = lean_ptr_addr(v_a_1046_);
v___x_1052_ = lean_usize_dec_eq(v___x_1050_, v___x_1051_);
if (v___x_1052_ == 0)
{
lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1062_; 
lean_inc_ref(v_args_1043_);
lean_inc(v_fn_1042_);
lean_inc_ref(v_results_1041_);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_code_639_);
if (v_isSharedCheck_1062_ == 0)
{
lean_object* v_unused_1063_; lean_object* v_unused_1064_; lean_object* v_unused_1065_; lean_object* v_unused_1066_; 
v_unused_1063_ = lean_ctor_get(v_code_639_, 3);
lean_dec(v_unused_1063_);
v_unused_1064_ = lean_ctor_get(v_code_639_, 2);
lean_dec(v_unused_1064_);
v_unused_1065_ = lean_ctor_get(v_code_639_, 1);
lean_dec(v_unused_1065_);
v_unused_1066_ = lean_ctor_get(v_code_639_, 0);
lean_dec(v_unused_1066_);
v___x_1054_ = v_code_639_;
v_isShared_1055_ = v_isSharedCheck_1062_;
goto v_resetjp_1053_;
}
else
{
lean_dec(v_code_639_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1062_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___x_1057_; 
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 3, v_a_1046_);
v___x_1057_ = v___x_1054_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_results_1041_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_fn_1042_);
lean_ctor_set(v_reuseFailAlloc_1061_, 2, v_args_1043_);
lean_ctor_set(v_reuseFailAlloc_1061_, 3, v_a_1046_);
v___x_1057_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
lean_object* v___x_1059_; 
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 0, v___x_1057_);
v___x_1059_ = v___x_1048_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1057_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
return v___x_1059_;
}
}
}
}
else
{
lean_object* v___x_1068_; 
lean_dec(v_a_1046_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 0, v_code_639_);
v___x_1068_ = v___x_1048_;
goto v_reusejp_1067_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v_code_639_);
v___x_1068_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1067_;
}
v_reusejp_1067_:
{
return v___x_1068_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_639_, 4);
return v___x_1045_;
}
}
default: 
{
lean_object* v___x_1071_; 
v___x_1071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1071_, 0, v_code_639_);
return v___x_1071_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(lean_object* v_code_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1078_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2);
v___x_1079_ = lean_st_mk_ref(v___x_1078_);
v___x_1080_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_code_1072_, v___x_1079_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_);
if (lean_ptr_tag(v___x_1080_) == 0)
{
lean_object* v_a_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1089_; 
v_a_1081_ = lean_ctor_get(v___x_1080_, 0);
v_isSharedCheck_1089_ = !lean_is_exclusive(v___x_1080_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_1083_ = v___x_1080_;
v_isShared_1084_ = v_isSharedCheck_1089_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_a_1081_);
lean_dec(v___x_1080_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1089_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1085_ = lean_st_ref_get(v___x_1079_);
lean_dec(v___x_1079_);
lean_dec(v___x_1085_);
if (v_isShared_1084_ == 0)
{
v___x_1087_ = v___x_1083_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_a_1081_);
v___x_1087_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
return v___x_1087_;
}
}
}
else
{
lean_dec(v___x_1079_);
return v___x_1080_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(lean_object* v_x_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v___x_1097_; 
v___x_1097_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_x_1090_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___boxed(lean_object* v_code_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_){
_start:
{
lean_object* v_res_1104_; 
v_res_1104_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_code_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_);
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
lean_dec(v_a_1100_);
lean_dec_ref(v_a_1099_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___boxed(lean_object* v_i_1105_, lean_object* v_as_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v_res_1113_; 
v_res_1113_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(v_i_1105_, v_as_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_);
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec(v___y_1107_);
return v_res_1113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go___boxed(lean_object* v_code_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_code_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_);
lean_dec(v_a_1119_);
lean_dec_ref(v_a_1118_);
lean_dec(v_a_1117_);
lean_dec_ref(v_a_1116_);
lean_dec(v_a_1115_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(uint8_t v_pu_1122_, lean_object* v_alt_1123_, lean_object* v_f_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v___x_1131_; 
v___x_1131_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_alt_1123_, v_f_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___boxed(lean_object* v_pu_1132_, lean_object* v_alt_1133_, lean_object* v_f_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
uint8_t v_pu_boxed_1141_; lean_object* v_res_1142_; 
v_pu_boxed_1141_ = lean_unbox(v_pu_1132_);
v_res_1142_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(v_pu_boxed_1141_, v_alt_1133_, v_f_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
return v_res_1142_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(lean_object* v_00_u03b2_1143_, lean_object* v_m_1144_, lean_object* v_a_1145_){
_start:
{
uint8_t v___x_1146_; 
v___x_1146_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_m_1144_, v_a_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___boxed(lean_object* v_00_u03b2_1147_, lean_object* v_m_1148_, lean_object* v_a_1149_){
_start:
{
uint8_t v_res_1150_; lean_object* v_r_1151_; 
v_res_1150_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(v_00_u03b2_1147_, v_m_1148_, v_a_1149_);
lean_dec(v_a_1149_);
lean_dec_ref(v_m_1148_);
v_r_1151_ = lean_box(v_res_1150_);
return v_r_1151_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5(lean_object* v_00_u03b2_1152_, lean_object* v_m_1153_, lean_object* v_a_1154_, lean_object* v_b_1155_){
_start:
{
lean_object* v___x_1156_; 
v___x_1156_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(v_m_1153_, v_a_1154_, v_b_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(lean_object* v_00_u03b2_1157_, lean_object* v_a_1158_, lean_object* v_x_1159_){
_start:
{
uint8_t v___x_1160_; 
v___x_1160_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_1158_, v_x_1159_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___boxed(lean_object* v_00_u03b2_1161_, lean_object* v_a_1162_, lean_object* v_x_1163_){
_start:
{
uint8_t v_res_1164_; lean_object* v_r_1165_; 
v_res_1164_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(v_00_u03b2_1161_, v_a_1162_, v_x_1163_);
lean_dec(v_x_1163_);
lean_dec(v_a_1162_);
v_r_1165_ = lean_box(v_res_1164_);
return v_r_1165_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4(lean_object* v_00_u03b2_1166_, lean_object* v_data_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_data_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1169_, lean_object* v_i_1170_, lean_object* v_source_1171_, lean_object* v_target_1172_){
_start:
{
lean_object* v___x_1173_; 
v___x_1173_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(v_i_1170_, v_source_1171_, v_target_1172_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9(lean_object* v_00_u03b2_1174_, lean_object* v_x_1175_, lean_object* v_x_1176_){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(v_x_1175_, v_x_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(lean_object* v_f_1178_, lean_object* v_v_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
if (lean_ptr_tag(v_v_1179_) == 0)
{
lean_object* v_code_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1209_; 
v_code_1185_ = lean_ctor_get(v_v_1179_, 0);
v_isSharedCheck_1209_ = !lean_is_exclusive(v_v_1179_);
if (v_isSharedCheck_1209_ == 0)
{
v___x_1187_ = v_v_1179_;
v_isShared_1188_ = v_isSharedCheck_1209_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_code_1185_);
lean_dec(v_v_1179_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1209_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1189_; 
lean_inc(v___y_1183_);
lean_inc_ref(v___y_1182_);
lean_inc(v___y_1181_);
lean_inc_ref(v___y_1180_);
v___x_1189_ = lean_apply_6(v_f_1178_, v_code_1185_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, lean_box(0));
if (lean_ptr_tag(v___x_1189_) == 0)
{
lean_object* v_a_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1200_; 
v_a_1190_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1192_ = v___x_1189_;
v_isShared_1193_ = v_isSharedCheck_1200_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_a_1190_);
lean_dec(v___x_1189_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1200_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1195_; 
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 0, v_a_1190_);
v___x_1195_ = v___x_1187_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1190_);
v___x_1195_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
lean_object* v___x_1197_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 0, v___x_1195_);
v___x_1197_ = v___x_1192_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v___x_1195_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
}
else
{
lean_object* v_a_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1208_; 
lean_del_object(v___x_1187_);
v_a_1201_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1203_ = v___x_1189_;
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_a_1201_);
lean_dec(v___x_1189_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1206_; 
if (v_isShared_1204_ == 0)
{
v___x_1206_ = v___x_1203_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_a_1201_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
return v___x_1206_;
}
}
}
}
}
else
{
lean_object* v___x_1210_; 
lean_dec_ref(v_f_1178_);
v___x_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1210_, 0, v_v_1179_);
return v___x_1210_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg___boxed(lean_object* v_f_1211_, lean_object* v_v_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v_res_1218_; 
v_res_1218_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v_f_1211_, v_v_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
lean_dec(v___y_1216_);
lean_dec_ref(v___y_1215_);
lean_dec(v___y_1214_);
lean_dec_ref(v___y_1213_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(uint8_t v_pu_1219_, lean_object* v_f_1220_, lean_object* v_v_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v___x_1227_; 
v___x_1227_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v_f_1220_, v_v_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___boxed(lean_object* v_pu_1228_, lean_object* v_f_1229_, lean_object* v_v_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
uint8_t v_pu_boxed_1236_; lean_object* v_res_1237_; 
v_pu_boxed_1236_ = lean_unbox(v_pu_1228_);
v_res_1237_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(v_pu_boxed_1236_, v_f_1229_, v_v_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(lean_object* v_decl_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_){
_start:
{
lean_object* v_toSignature_1245_; lean_object* v_value_1246_; uint8_t v_recursive_1247_; lean_object* v_inlineAttr_x3f_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1273_; 
v_toSignature_1245_ = lean_ctor_get(v_decl_1239_, 0);
v_value_1246_ = lean_ctor_get(v_decl_1239_, 1);
v_recursive_1247_ = lean_ctor_get_uint8(v_decl_1239_, sizeof(void*)*3);
v_inlineAttr_x3f_1248_ = lean_ctor_get(v_decl_1239_, 2);
v_isSharedCheck_1273_ = !lean_is_exclusive(v_decl_1239_);
if (v_isSharedCheck_1273_ == 0)
{
v___x_1250_ = v_decl_1239_;
v_isShared_1251_ = v_isSharedCheck_1273_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_inlineAttr_x3f_1248_);
lean_inc(v_value_1246_);
lean_inc(v_toSignature_1245_);
lean_dec(v_decl_1239_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1273_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1252_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0));
v___x_1253_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v___x_1252_, v_value_1246_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_);
if (lean_ptr_tag(v___x_1253_) == 0)
{
lean_object* v_a_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1264_; 
v_a_1254_ = lean_ctor_get(v___x_1253_, 0);
v_isSharedCheck_1264_ = !lean_is_exclusive(v___x_1253_);
if (v_isSharedCheck_1264_ == 0)
{
v___x_1256_ = v___x_1253_;
v_isShared_1257_ = v_isSharedCheck_1264_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_a_1254_);
lean_dec(v___x_1253_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1264_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1259_; 
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 1, v_a_1254_);
v___x_1259_ = v___x_1250_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_toSignature_1245_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v_a_1254_);
lean_ctor_set(v_reuseFailAlloc_1263_, 2, v_inlineAttr_x3f_1248_);
lean_ctor_set_uint8(v_reuseFailAlloc_1263_, sizeof(void*)*3, v_recursive_1247_);
v___x_1259_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
lean_object* v___x_1261_; 
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 0, v___x_1259_);
v___x_1261_ = v___x_1256_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v___x_1259_);
v___x_1261_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
return v___x_1261_;
}
}
}
}
else
{
lean_object* v_a_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1272_; 
lean_del_object(v___x_1250_);
lean_dec(v_inlineAttr_x3f_1248_);
lean_dec_ref(v_toSignature_1245_);
v_a_1265_ = lean_ctor_get(v___x_1253_, 0);
v_isSharedCheck_1272_ = !lean_is_exclusive(v___x_1253_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1267_ = v___x_1253_;
v_isShared_1268_ = v_isSharedCheck_1272_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_a_1265_);
lean_dec(v___x_1253_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1272_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1270_; 
if (v_isShared_1268_ == 0)
{
v___x_1270_ = v___x_1267_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_a_1265_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___boxed(lean_object* v_decl_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(v_decl_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_);
lean_dec(v_a_1278_);
lean_dec_ref(v_a_1277_);
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
return v_res_1280_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_coalesceRC___closed__3(void){
_start:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; uint8_t v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1285_ = lean_unsigned_to_nat(0u);
v___x_1286_ = ((lean_object*)(l_Lean_Compiler_LCNF_coalesceRC___closed__2));
v___x_1287_ = 2;
v___x_1288_ = ((lean_object*)(l_Lean_Compiler_LCNF_coalesceRC___closed__1));
v___x_1289_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_1288_, v___x_1287_, v___x_1286_, v___x_1285_);
return v___x_1289_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_coalesceRC(void){
_start:
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_obj_once(&l_Lean_Compiler_LCNF_coalesceRC___closed__3, &l_Lean_Compiler_LCNF_coalesceRC___closed__3_once, _init_l_Lean_Compiler_LCNF_coalesceRC___closed__3);
return v___x_1290_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1346_ = lean_unsigned_to_nat(3124848603u);
v___x_1347_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1348_ = l_Lean_Name_num___override(v___x_1347_, v___x_1346_);
return v___x_1348_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1350_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1351_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1352_ = l_Lean_Name_str___override(v___x_1351_, v___x_1350_);
return v___x_1352_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1354_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1355_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1356_ = l_Lean_Name_str___override(v___x_1355_, v___x_1354_);
return v___x_1356_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1357_ = lean_unsigned_to_nat(2u);
v___x_1358_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1359_ = l_Lean_Name_num___override(v___x_1358_, v___x_1357_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1361_; uint8_t v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1361_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1362_ = 1;
v___x_1363_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1364_ = l_Lean_registerTraceClass(v___x_1361_, v___x_1362_, v___x_1363_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2____boxed(lean_object* v_a_1365_){
_start:
{
lean_object* v_res_1366_; 
v_res_1366_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_();
return v_res_1366_;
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
res = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_();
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
