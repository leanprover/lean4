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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_32_) == 0)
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
if (lean_obj_tag(v___x_43_) == 0)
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
if (lean_obj_tag(v___x_68_) == 0)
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
if (lean_obj_tag(v___x_78_) == 0)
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
lean_dec_ref(v___y_202_);
lean_dec(v___y_201_);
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
lean_closure_set(v___f_209_, 4, v___y_202_);
lean_closure_set(v___f_209_, 5, v_fvarId_187_);
lean_closure_set(v___f_209_, 6, v___x_174_);
lean_closure_set(v___f_209_, 7, v_read_167_);
lean_closure_set(v___f_209_, 8, v___y_201_);
lean_closure_set(v___f_209_, 9, v___y_199_);
lean_closure_set(v___f_209_, 10, v___y_200_);
lean_closure_set(v___f_209_, 11, v___y_197_);
lean_closure_set(v___f_209_, 12, v___y_198_);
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
if (lean_obj_tag(v_snd_215_) == 0)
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
v___y_197_ = v_k_218_;
v___y_198_ = v_fst_214_;
v___y_199_ = v___x_223_;
v___y_200_ = v_decl_216_;
v___y_201_ = v_fvarId_232_;
v___y_202_ = v_type_219_;
v___y_203_ = v_fn_220_;
v___y_204_ = v___x_239_;
goto v___jp_196_;
}
else
{
lean_object* v___x_240_; 
v___x_240_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f___closed__8));
v___y_197_ = v_k_218_;
v___y_198_ = v_fst_214_;
v___y_199_ = v___x_223_;
v___y_200_ = v_decl_216_;
v___y_201_ = v_fvarId_232_;
v___y_202_ = v_type_219_;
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
lean_dec_ref_known(v_snd_215_, 2);
lean_dec_ref(v_decl_216_);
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
if (lean_obj_tag(v_k_168_) == 0)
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
if (lean_obj_tag(v_x_287_) == 0)
{
uint8_t v___x_288_; 
v___x_288_ = 0;
return v___x_288_;
}
else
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
if (lean_obj_tag(v_v_x3f_320_) == 0)
{
lean_object* v___x_325_; 
v___x_325_ = lean_unsigned_to_nat(0u);
v___y_322_ = v___x_325_;
goto v___jp_321_;
}
else
{
lean_object* v_val_326_; 
v_val_326_ = lean_ctor_get(v_v_x3f_320_, 0);
v___y_322_ = v_val_326_;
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
if (lean_obj_tag(v_x_332_) == 0)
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
else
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
if (lean_obj_tag(v_x_360_) == 0)
{
return v_x_359_;
}
else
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
lean_object* v_es_392_; lean_object* v___x_393_; lean_object* v_source_394_; lean_object* v_target_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v_es_392_ = lean_array_fget(v_source_388_, v_i_387_);
v___x_393_ = lean_box(0);
v_source_394_ = lean_array_fset(v_source_388_, v_i_387_, v___x_393_);
v_target_395_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(v_target_389_, v_es_392_);
v___x_396_ = lean_unsigned_to_nat(1u);
v___x_397_ = lean_nat_add(v_i_387_, v___x_396_);
lean_dec(v_i_387_);
v_i_387_ = v___x_397_;
v_source_388_ = v_source_394_;
v_target_389_ = v_target_395_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(lean_object* v_data_399_){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v_nbuckets_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_400_ = lean_array_get_size(v_data_399_);
v___x_401_ = lean_unsigned_to_nat(2u);
v_nbuckets_402_ = lean_nat_mul(v___x_400_, v___x_401_);
v___x_403_ = lean_unsigned_to_nat(0u);
v___x_404_ = lean_box(0);
v___x_405_ = lean_mk_array(v_nbuckets_402_, v___x_404_);
v___x_406_ = lean_array_propagate_mark(v_data_399_, v___x_405_);
v___x_407_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(v___x_403_, v_data_399_, v___x_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(lean_object* v_n_408_, lean_object* v_m_409_, lean_object* v_a_410_){
_start:
{
lean_object* v_size_411_; lean_object* v_buckets_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_460_; 
v_size_411_ = lean_ctor_get(v_m_409_, 0);
v_buckets_412_ = lean_ctor_get(v_m_409_, 1);
v_isSharedCheck_460_ = !lean_is_exclusive(v_m_409_);
if (v_isSharedCheck_460_ == 0)
{
v___x_414_ = v_m_409_;
v_isShared_415_ = v_isSharedCheck_460_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_buckets_412_);
lean_inc(v_size_411_);
lean_dec(v_m_409_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_460_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_416_; uint64_t v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v_fold_420_; uint64_t v___x_421_; uint64_t v___x_422_; uint64_t v___x_423_; size_t v___x_424_; size_t v___x_425_; size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; lean_object* v_bkt_429_; uint8_t v___x_430_; 
v___x_416_ = lean_array_get_size(v_buckets_412_);
v___x_417_ = l_Lean_instHashableFVarId_hash(v_a_410_);
v___x_418_ = 32ULL;
v___x_419_ = lean_uint64_shift_right(v___x_417_, v___x_418_);
v_fold_420_ = lean_uint64_xor(v___x_417_, v___x_419_);
v___x_421_ = 16ULL;
v___x_422_ = lean_uint64_shift_right(v_fold_420_, v___x_421_);
v___x_423_ = lean_uint64_xor(v_fold_420_, v___x_422_);
v___x_424_ = lean_uint64_to_usize(v___x_423_);
v___x_425_ = lean_usize_of_nat(v___x_416_);
v___x_426_ = ((size_t)1ULL);
v___x_427_ = lean_usize_sub(v___x_425_, v___x_426_);
v___x_428_ = lean_usize_land(v___x_424_, v___x_427_);
v_bkt_429_ = lean_array_uget_borrowed(v_buckets_412_, v___x_428_);
v___x_430_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_410_, v_bkt_429_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; lean_object* v_size_x27_432_; lean_object* v___x_433_; lean_object* v_buckets_x27_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v___x_440_; 
v___x_431_ = lean_unsigned_to_nat(1u);
v_size_x27_432_ = lean_nat_add(v_size_411_, v___x_431_);
lean_dec(v_size_411_);
lean_inc(v_bkt_429_);
v___x_433_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_433_, 0, v_a_410_);
lean_ctor_set(v___x_433_, 1, v_n_408_);
lean_ctor_set(v___x_433_, 2, v_bkt_429_);
v_buckets_x27_434_ = lean_array_uset(v_buckets_412_, v___x_428_, v___x_433_);
v___x_435_ = lean_unsigned_to_nat(4u);
v___x_436_ = lean_nat_mul(v_size_x27_432_, v___x_435_);
v___x_437_ = lean_unsigned_to_nat(3u);
v___x_438_ = lean_nat_div(v___x_436_, v___x_437_);
lean_dec(v___x_436_);
v___x_439_ = lean_array_get_size(v_buckets_x27_434_);
v___x_440_ = lean_nat_dec_le(v___x_438_, v___x_439_);
lean_dec(v___x_438_);
if (v___x_440_ == 0)
{
lean_object* v_val_441_; lean_object* v___x_443_; 
v_val_441_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_buckets_x27_434_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 1, v_val_441_);
lean_ctor_set(v___x_414_, 0, v_size_x27_432_);
v___x_443_ = v___x_414_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_size_x27_432_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v_val_441_);
v___x_443_ = v_reuseFailAlloc_444_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
return v___x_443_;
}
}
else
{
lean_object* v___x_446_; 
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 1, v_buckets_x27_434_);
lean_ctor_set(v___x_414_, 0, v_size_x27_432_);
v___x_446_ = v___x_414_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_size_x27_432_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_buckets_x27_434_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
else
{
lean_object* v___x_448_; lean_object* v_buckets_x27_449_; lean_object* v_bkt_x27_450_; lean_object* v___y_452_; uint8_t v___x_457_; 
lean_inc(v_bkt_429_);
v___x_448_ = lean_box(0);
v_buckets_x27_449_ = lean_array_uset(v_buckets_412_, v___x_428_, v___x_448_);
lean_inc(v_a_410_);
v_bkt_x27_450_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__5(v_n_408_, v_a_410_, v_bkt_429_);
lean_dec(v_n_408_);
v___x_457_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_410_, v_bkt_x27_450_);
lean_dec(v_a_410_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_458_ = lean_unsigned_to_nat(1u);
v___x_459_ = lean_nat_sub(v_size_411_, v___x_458_);
lean_dec(v_size_411_);
v___y_452_ = v___x_459_;
goto v___jp_451_;
}
else
{
v___y_452_ = v_size_411_;
goto v___jp_451_;
}
v___jp_451_:
{
lean_object* v___x_453_; lean_object* v___x_455_; 
v___x_453_ = lean_array_uset(v_buckets_x27_449_, v___x_428_, v_bkt_x27_450_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 1, v___x_453_);
lean_ctor_set(v___x_414_, 0, v___y_452_);
v___x_455_ = v___x_414_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v___y_452_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v___x_453_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(lean_object* v_m_461_, lean_object* v_a_462_, lean_object* v_b_463_){
_start:
{
lean_object* v_size_464_; lean_object* v_buckets_465_; lean_object* v___x_466_; uint64_t v___x_467_; uint64_t v___x_468_; uint64_t v___x_469_; uint64_t v_fold_470_; uint64_t v___x_471_; uint64_t v___x_472_; uint64_t v___x_473_; size_t v___x_474_; size_t v___x_475_; size_t v___x_476_; size_t v___x_477_; size_t v___x_478_; lean_object* v_bkt_479_; uint8_t v___x_480_; 
v_size_464_ = lean_ctor_get(v_m_461_, 0);
v_buckets_465_ = lean_ctor_get(v_m_461_, 1);
v___x_466_ = lean_array_get_size(v_buckets_465_);
v___x_467_ = l_Lean_instHashableFVarId_hash(v_a_462_);
v___x_468_ = 32ULL;
v___x_469_ = lean_uint64_shift_right(v___x_467_, v___x_468_);
v_fold_470_ = lean_uint64_xor(v___x_467_, v___x_469_);
v___x_471_ = 16ULL;
v___x_472_ = lean_uint64_shift_right(v_fold_470_, v___x_471_);
v___x_473_ = lean_uint64_xor(v_fold_470_, v___x_472_);
v___x_474_ = lean_uint64_to_usize(v___x_473_);
v___x_475_ = lean_usize_of_nat(v___x_466_);
v___x_476_ = ((size_t)1ULL);
v___x_477_ = lean_usize_sub(v___x_475_, v___x_476_);
v___x_478_ = lean_usize_land(v___x_474_, v___x_477_);
v_bkt_479_ = lean_array_uget_borrowed(v_buckets_465_, v___x_478_);
v___x_480_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_462_, v_bkt_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_501_; 
lean_inc_ref(v_buckets_465_);
lean_inc(v_size_464_);
v_isSharedCheck_501_ = !lean_is_exclusive(v_m_461_);
if (v_isSharedCheck_501_ == 0)
{
lean_object* v_unused_502_; lean_object* v_unused_503_; 
v_unused_502_ = lean_ctor_get(v_m_461_, 1);
lean_dec(v_unused_502_);
v_unused_503_ = lean_ctor_get(v_m_461_, 0);
lean_dec(v_unused_503_);
v___x_482_ = v_m_461_;
v_isShared_483_ = v_isSharedCheck_501_;
goto v_resetjp_481_;
}
else
{
lean_dec(v_m_461_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_501_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v_size_x27_485_; lean_object* v___x_486_; lean_object* v_buckets_x27_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_484_ = lean_unsigned_to_nat(1u);
v_size_x27_485_ = lean_nat_add(v_size_464_, v___x_484_);
lean_dec(v_size_464_);
lean_inc(v_bkt_479_);
v___x_486_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_486_, 0, v_a_462_);
lean_ctor_set(v___x_486_, 1, v_b_463_);
lean_ctor_set(v___x_486_, 2, v_bkt_479_);
v_buckets_x27_487_ = lean_array_uset(v_buckets_465_, v___x_478_, v___x_486_);
v___x_488_ = lean_unsigned_to_nat(4u);
v___x_489_ = lean_nat_mul(v_size_x27_485_, v___x_488_);
v___x_490_ = lean_unsigned_to_nat(3u);
v___x_491_ = lean_nat_div(v___x_489_, v___x_490_);
lean_dec(v___x_489_);
v___x_492_ = lean_array_get_size(v_buckets_x27_487_);
v___x_493_ = lean_nat_dec_le(v___x_491_, v___x_492_);
lean_dec(v___x_491_);
if (v___x_493_ == 0)
{
lean_object* v_val_494_; lean_object* v___x_496_; 
v_val_494_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_buckets_x27_487_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 1, v_val_494_);
lean_ctor_set(v___x_482_, 0, v_size_x27_485_);
v___x_496_ = v___x_482_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_size_x27_485_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_val_494_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
else
{
lean_object* v___x_499_; 
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 1, v_buckets_x27_487_);
lean_ctor_set(v___x_482_, 0, v_size_x27_485_);
v___x_499_ = v___x_482_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v_size_x27_485_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v_buckets_x27_487_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
}
}
else
{
lean_dec(v_b_463_);
lean_dec(v_a_462_);
return v_m_461_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(lean_object* v_msg_504_){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = lean_panic_fn_borrowed(v___x_505_, v_msg_504_);
return v___x_506_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3(void){
_start:
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_510_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__2));
v___x_511_ = lean_unsigned_to_nat(11u);
v___x_512_ = lean_unsigned_to_nat(163u);
v___x_513_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__1));
v___x_514_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__0));
v___x_515_ = l_mkPanicMessageWithDecl(v___x_514_, v___x_513_, v___x_512_, v___x_511_, v___x_510_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(lean_object* v_a_516_, lean_object* v_x_517_){
_start:
{
if (lean_obj_tag(v_x_517_) == 0)
{
lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_518_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___closed__3);
v___x_519_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7_spec__9(v___x_518_);
return v___x_519_;
}
else
{
lean_object* v_key_520_; lean_object* v_value_521_; lean_object* v_tail_522_; uint8_t v___x_523_; 
v_key_520_ = lean_ctor_get(v_x_517_, 0);
v_value_521_ = lean_ctor_get(v_x_517_, 1);
v_tail_522_ = lean_ctor_get(v_x_517_, 2);
v___x_523_ = l_Lean_instBEqFVarId_beq(v_key_520_, v_a_516_);
if (v___x_523_ == 0)
{
v_x_517_ = v_tail_522_;
goto _start;
}
else
{
lean_inc(v_value_521_);
return v_value_521_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7___boxed(lean_object* v_a_525_, lean_object* v_x_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(v_a_525_, v_x_526_);
lean_dec(v_x_526_);
lean_dec(v_a_525_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(lean_object* v_m_528_, lean_object* v_a_529_){
_start:
{
lean_object* v_buckets_530_; lean_object* v___x_531_; uint64_t v___x_532_; uint64_t v___x_533_; uint64_t v___x_534_; uint64_t v_fold_535_; uint64_t v___x_536_; uint64_t v___x_537_; uint64_t v___x_538_; size_t v___x_539_; size_t v___x_540_; size_t v___x_541_; size_t v___x_542_; size_t v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v_buckets_530_ = lean_ctor_get(v_m_528_, 1);
v___x_531_ = lean_array_get_size(v_buckets_530_);
v___x_532_ = l_Lean_instHashableFVarId_hash(v_a_529_);
v___x_533_ = 32ULL;
v___x_534_ = lean_uint64_shift_right(v___x_532_, v___x_533_);
v_fold_535_ = lean_uint64_xor(v___x_532_, v___x_534_);
v___x_536_ = 16ULL;
v___x_537_ = lean_uint64_shift_right(v_fold_535_, v___x_536_);
v___x_538_ = lean_uint64_xor(v_fold_535_, v___x_537_);
v___x_539_ = lean_uint64_to_usize(v___x_538_);
v___x_540_ = lean_usize_of_nat(v___x_531_);
v___x_541_ = ((size_t)1ULL);
v___x_542_ = lean_usize_sub(v___x_540_, v___x_541_);
v___x_543_ = lean_usize_land(v___x_539_, v___x_542_);
v___x_544_ = lean_array_uget_borrowed(v_buckets_530_, v___x_543_);
v___x_545_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3_spec__7(v_a_529_, v___x_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3___boxed(lean_object* v_m_546_, lean_object* v_a_547_){
_start:
{
lean_object* v_res_548_; 
v_res_548_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_m_546_, v_a_547_);
lean_dec(v_a_547_);
lean_dec_ref(v_m_546_);
return v_res_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(lean_object* v_alt_549_, lean_object* v_f_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
lean_object* v___y_558_; 
switch(lean_obj_tag(v_alt_549_))
{
case 0:
{
lean_object* v_code_577_; 
v_code_577_ = lean_ctor_get(v_alt_549_, 2);
lean_inc_ref(v_code_577_);
v___y_558_ = v_code_577_;
goto v___jp_557_;
}
case 1:
{
lean_object* v_code_578_; 
v_code_578_ = lean_ctor_get(v_alt_549_, 1);
lean_inc_ref(v_code_578_);
v___y_558_ = v_code_578_;
goto v___jp_557_;
}
default: 
{
lean_object* v_code_579_; 
v_code_579_ = lean_ctor_get(v_alt_549_, 0);
lean_inc_ref(v_code_579_);
v___y_558_ = v_code_579_;
goto v___jp_557_;
}
}
v___jp_557_:
{
lean_object* v___x_559_; 
lean_inc(v___y_555_);
lean_inc_ref(v___y_554_);
lean_inc(v___y_553_);
lean_inc_ref(v___y_552_);
lean_inc(v___y_551_);
v___x_559_ = lean_apply_7(v_f_550_, v___y_558_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, lean_box(0));
if (lean_obj_tag(v___x_559_) == 0)
{
lean_object* v_a_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_568_; 
v_a_560_ = lean_ctor_get(v___x_559_, 0);
v_isSharedCheck_568_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_568_ == 0)
{
v___x_562_ = v___x_559_;
v_isShared_563_ = v_isSharedCheck_568_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_a_560_);
lean_dec(v___x_559_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_568_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v___x_564_; lean_object* v___x_566_; 
v___x_564_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_549_, v_a_560_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 0, v___x_564_);
v___x_566_ = v___x_562_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v___x_564_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
return v___x_566_;
}
}
}
else
{
lean_object* v_a_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_576_; 
lean_dec_ref(v_alt_549_);
v_a_569_ = lean_ctor_get(v___x_559_, 0);
v_isSharedCheck_576_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_576_ == 0)
{
v___x_571_ = v___x_559_;
v_isShared_572_ = v_isSharedCheck_576_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_a_569_);
lean_dec(v___x_559_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_576_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v___x_574_; 
if (v_isShared_572_ == 0)
{
v___x_574_ = v___x_571_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v_a_569_);
v___x_574_ = v_reuseFailAlloc_575_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
return v___x_574_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg___boxed(lean_object* v_alt_580_, lean_object* v_f_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_alt_580_, v_f_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
return v_res_588_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = lean_box(0);
v___x_590_ = lean_unsigned_to_nat(16u);
v___x_591_ = lean_mk_array(v___x_590_, v___x_589_);
return v___x_591_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_592_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__0);
v___x_593_ = lean_unsigned_to_nat(0u);
v___x_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
lean_ctor_set(v___x_594_, 1, v___x_592_);
return v___x_594_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2(void){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_595_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__1);
v___x_596_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_596_, 0, v___x_595_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
lean_ctor_set(v___x_596_, 2, v___x_595_);
lean_ctor_set(v___x_596_, 3, v___x_595_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed(lean_object* v_x_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(v_x_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
lean_dec(v___y_598_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(lean_object* v_i_605_, lean_object* v_as_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_){
_start:
{
lean_object* v___x_613_; uint8_t v___x_614_; 
v___x_613_ = lean_array_get_size(v_as_606_);
v___x_614_ = lean_nat_dec_lt(v_i_605_, v___x_613_);
if (v___x_614_ == 0)
{
lean_object* v___x_615_; 
lean_dec(v_i_605_);
v___x_615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_615_, 0, v_as_606_);
return v___x_615_;
}
else
{
lean_object* v___f_616_; lean_object* v_a_617_; lean_object* v___x_618_; 
v___f_616_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0___boxed), 7, 0);
v_a_617_ = lean_array_fget_borrowed(v_as_606_, v_i_605_);
lean_inc(v_a_617_);
v___x_618_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_a_617_, v___f_616_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
if (lean_obj_tag(v___x_618_) == 0)
{
lean_object* v_a_619_; size_t v___x_620_; size_t v___x_621_; uint8_t v___x_622_; 
v_a_619_ = lean_ctor_get(v___x_618_, 0);
lean_inc(v_a_619_);
lean_dec_ref_known(v___x_618_, 1);
v___x_620_ = lean_ptr_addr(v_a_617_);
v___x_621_ = lean_ptr_addr(v_a_619_);
v___x_622_ = lean_usize_dec_eq(v___x_620_, v___x_621_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_623_ = lean_unsigned_to_nat(1u);
v___x_624_ = lean_nat_add(v_i_605_, v___x_623_);
v___x_625_ = lean_array_fset(v_as_606_, v_i_605_, v_a_619_);
lean_dec(v_i_605_);
v_i_605_ = v___x_624_;
v_as_606_ = v___x_625_;
goto _start;
}
else
{
lean_object* v___x_627_; lean_object* v___x_628_; 
lean_dec(v_a_619_);
v___x_627_ = lean_unsigned_to_nat(1u);
v___x_628_ = lean_nat_add(v_i_605_, v___x_627_);
lean_dec(v_i_605_);
v_i_605_ = v___x_628_;
goto _start;
}
}
else
{
lean_object* v_a_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_637_; 
lean_dec_ref(v_as_606_);
lean_dec(v_i_605_);
v_a_630_ = lean_ctor_get(v___x_618_, 0);
v_isSharedCheck_637_ = !lean_is_exclusive(v___x_618_);
if (v_isSharedCheck_637_ == 0)
{
v___x_632_ = v___x_618_;
v_isShared_633_ = v_isSharedCheck_637_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_a_630_);
lean_dec(v___x_618_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_637_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_635_; 
if (v_isShared_633_ == 0)
{
v___x_635_ = v___x_632_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_636_; 
v_reuseFailAlloc_636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_636_, 0, v_a_630_);
v___x_635_ = v_reuseFailAlloc_636_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
return v___x_635_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(lean_object* v_code_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_){
_start:
{
switch(lean_obj_tag(v_code_638_))
{
case 0:
{
lean_object* v_decl_645_; lean_object* v_k_646_; lean_object* v___x_647_; 
v_decl_645_ = lean_ctor_get(v_code_638_, 0);
v_k_646_ = lean_ctor_get(v_code_638_, 1);
lean_inc_ref(v_k_646_);
v___x_647_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_646_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_647_) == 0)
{
lean_object* v_a_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_673_; 
v_a_648_ = lean_ctor_get(v___x_647_, 0);
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_647_);
if (v_isSharedCheck_673_ == 0)
{
v___x_650_ = v___x_647_;
v_isShared_651_ = v_isSharedCheck_673_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_a_648_);
lean_dec(v___x_647_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_673_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_652_; 
lean_inc(v_a_648_);
lean_inc_ref(v_decl_645_);
v___x_652_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_coalesceArrayExchange_x3f(v_decl_645_, v_a_648_);
if (lean_obj_tag(v___x_652_) == 1)
{
lean_object* v_val_653_; lean_object* v___x_654_; 
lean_del_object(v___x_650_);
lean_dec(v_a_648_);
lean_dec_ref_known(v_code_638_, 2);
v_val_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc(v_val_653_);
lean_dec_ref_known(v___x_652_, 1);
lean_inc(v_a_643_);
lean_inc_ref(v_a_642_);
lean_inc(v_a_641_);
lean_inc_ref(v_a_640_);
v___x_654_ = lean_apply_5(v_val_653_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, lean_box(0));
return v___x_654_;
}
else
{
size_t v___x_655_; size_t v___x_656_; uint8_t v___x_657_; 
lean_dec(v___x_652_);
v___x_655_ = lean_ptr_addr(v_k_646_);
v___x_656_ = lean_ptr_addr(v_a_648_);
v___x_657_ = lean_usize_dec_eq(v___x_655_, v___x_656_);
if (v___x_657_ == 0)
{
lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_667_; 
lean_inc_ref(v_decl_645_);
v_isSharedCheck_667_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_667_ == 0)
{
lean_object* v_unused_668_; lean_object* v_unused_669_; 
v_unused_668_ = lean_ctor_get(v_code_638_, 1);
lean_dec(v_unused_668_);
v_unused_669_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_669_);
v___x_659_ = v_code_638_;
v_isShared_660_ = v_isSharedCheck_667_;
goto v_resetjp_658_;
}
else
{
lean_dec(v_code_638_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_667_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_662_; 
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v_a_648_);
v___x_662_ = v___x_659_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_decl_645_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v_a_648_);
v___x_662_ = v_reuseFailAlloc_666_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_664_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 0, v___x_662_);
v___x_664_ = v___x_650_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_662_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
}
}
else
{
lean_object* v___x_671_; 
lean_dec(v_a_648_);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 0, v_code_638_);
v___x_671_ = v___x_650_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_code_638_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_code_638_, 2);
return v___x_647_;
}
}
case 2:
{
lean_object* v_decl_674_; lean_object* v_k_675_; lean_object* v_params_676_; lean_object* v_type_677_; lean_object* v_value_678_; uint8_t v___x_679_; lean_object* v___x_680_; 
v_decl_674_ = lean_ctor_get(v_code_638_, 0);
v_k_675_ = lean_ctor_get(v_code_638_, 1);
v_params_676_ = lean_ctor_get(v_decl_674_, 2);
v_type_677_ = lean_ctor_get(v_decl_674_, 3);
v_value_678_ = lean_ctor_get(v_decl_674_, 4);
v___x_679_ = 1;
lean_inc_ref(v_value_678_);
v___x_680_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_value_678_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_680_) == 0)
{
lean_object* v_a_681_; lean_object* v___x_682_; 
v_a_681_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_a_681_);
lean_dec_ref_known(v___x_680_, 1);
lean_inc_ref(v_params_676_);
lean_inc_ref(v_type_677_);
lean_inc_ref(v_decl_674_);
v___x_682_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_679_, v_decl_674_, v_type_677_, v_params_676_, v_a_681_, v_a_641_);
if (lean_obj_tag(v___x_682_) == 0)
{
lean_object* v_a_683_; lean_object* v___x_684_; 
v_a_683_ = lean_ctor_get(v___x_682_, 0);
lean_inc(v_a_683_);
lean_dec_ref_known(v___x_682_, 1);
lean_inc_ref(v_k_675_);
v___x_684_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_675_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_684_) == 0)
{
lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_722_; 
v_a_685_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_722_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_722_ == 0)
{
v___x_687_ = v___x_684_;
v_isShared_688_ = v_isSharedCheck_722_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_dec(v___x_684_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_722_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
size_t v___x_689_; size_t v___x_690_; uint8_t v___x_691_; 
v___x_689_ = lean_ptr_addr(v_k_675_);
v___x_690_ = lean_ptr_addr(v_a_685_);
v___x_691_ = lean_usize_dec_eq(v___x_689_, v___x_690_);
if (v___x_691_ == 0)
{
lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_701_; 
v_isSharedCheck_701_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_701_ == 0)
{
lean_object* v_unused_702_; lean_object* v_unused_703_; 
v_unused_702_ = lean_ctor_get(v_code_638_, 1);
lean_dec(v_unused_702_);
v_unused_703_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_703_);
v___x_693_ = v_code_638_;
v_isShared_694_ = v_isSharedCheck_701_;
goto v_resetjp_692_;
}
else
{
lean_dec(v_code_638_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_701_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_696_; 
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 1, v_a_685_);
lean_ctor_set(v___x_693_, 0, v_a_683_);
v___x_696_ = v___x_693_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v_a_683_);
lean_ctor_set(v_reuseFailAlloc_700_, 1, v_a_685_);
v___x_696_ = v_reuseFailAlloc_700_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
lean_object* v___x_698_; 
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_696_);
v___x_698_ = v___x_687_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_696_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
}
else
{
size_t v___x_704_; size_t v___x_705_; uint8_t v___x_706_; 
v___x_704_ = lean_ptr_addr(v_decl_674_);
v___x_705_ = lean_ptr_addr(v_a_683_);
v___x_706_ = lean_usize_dec_eq(v___x_704_, v___x_705_);
if (v___x_706_ == 0)
{
lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_716_; 
v_isSharedCheck_716_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_716_ == 0)
{
lean_object* v_unused_717_; lean_object* v_unused_718_; 
v_unused_717_ = lean_ctor_get(v_code_638_, 1);
lean_dec(v_unused_717_);
v_unused_718_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_718_);
v___x_708_ = v_code_638_;
v_isShared_709_ = v_isSharedCheck_716_;
goto v_resetjp_707_;
}
else
{
lean_dec(v_code_638_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_716_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_711_; 
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 1, v_a_685_);
lean_ctor_set(v___x_708_, 0, v_a_683_);
v___x_711_ = v___x_708_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_a_683_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_a_685_);
v___x_711_ = v_reuseFailAlloc_715_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
lean_object* v___x_713_; 
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_711_);
v___x_713_ = v___x_687_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v___x_711_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
}
else
{
lean_object* v___x_720_; 
lean_dec(v_a_685_);
lean_dec(v_a_683_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v_code_638_);
v___x_720_ = v___x_687_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_code_638_);
v___x_720_ = v_reuseFailAlloc_721_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
return v___x_720_;
}
}
}
}
}
else
{
lean_dec(v_a_683_);
lean_dec_ref_known(v_code_638_, 2);
return v___x_684_;
}
}
else
{
lean_object* v_a_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_730_; 
lean_dec_ref_known(v_code_638_, 2);
v_a_723_ = lean_ctor_get(v___x_682_, 0);
v_isSharedCheck_730_ = !lean_is_exclusive(v___x_682_);
if (v_isSharedCheck_730_ == 0)
{
v___x_725_ = v___x_682_;
v_isShared_726_ = v_isSharedCheck_730_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_a_723_);
lean_dec(v___x_682_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_730_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v___x_728_; 
if (v_isShared_726_ == 0)
{
v___x_728_ = v___x_725_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v_a_723_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
return v___x_728_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_638_, 2);
return v___x_680_;
}
}
case 4:
{
lean_object* v_cases_731_; lean_object* v_typeName_732_; lean_object* v_resultType_733_; lean_object* v_discr_734_; lean_object* v_alts_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_774_; 
v_cases_731_ = lean_ctor_get(v_code_638_, 0);
lean_inc_ref(v_cases_731_);
v_typeName_732_ = lean_ctor_get(v_cases_731_, 0);
v_resultType_733_ = lean_ctor_get(v_cases_731_, 1);
v_discr_734_ = lean_ctor_get(v_cases_731_, 2);
v_alts_735_ = lean_ctor_get(v_cases_731_, 3);
v_isSharedCheck_774_ = !lean_is_exclusive(v_cases_731_);
if (v_isSharedCheck_774_ == 0)
{
v___x_737_ = v_cases_731_;
v_isShared_738_ = v_isSharedCheck_774_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_alts_735_);
lean_inc(v_discr_734_);
lean_inc(v_resultType_733_);
lean_inc(v_typeName_732_);
lean_dec(v_cases_731_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_774_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_739_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_735_);
v___x_740_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(v___x_739_, v_alts_735_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_740_) == 0)
{
lean_object* v_a_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_765_; 
v_a_741_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_765_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_765_ == 0)
{
v___x_743_ = v___x_740_;
v_isShared_744_ = v_isSharedCheck_765_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_a_741_);
lean_dec(v___x_740_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_765_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
size_t v___x_745_; size_t v___x_746_; uint8_t v___x_747_; 
v___x_745_ = lean_ptr_addr(v_alts_735_);
lean_dec_ref(v_alts_735_);
v___x_746_ = lean_ptr_addr(v_a_741_);
v___x_747_ = lean_usize_dec_eq(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_760_; 
v_isSharedCheck_760_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_760_ == 0)
{
lean_object* v_unused_761_; 
v_unused_761_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_761_);
v___x_749_ = v_code_638_;
v_isShared_750_ = v_isSharedCheck_760_;
goto v_resetjp_748_;
}
else
{
lean_dec(v_code_638_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_760_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_752_; 
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 3, v_a_741_);
v___x_752_ = v___x_737_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_typeName_732_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_resultType_733_);
lean_ctor_set(v_reuseFailAlloc_759_, 2, v_discr_734_);
lean_ctor_set(v_reuseFailAlloc_759_, 3, v_a_741_);
v___x_752_ = v_reuseFailAlloc_759_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
lean_object* v___x_754_; 
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 0, v___x_752_);
v___x_754_ = v___x_749_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v___x_752_);
v___x_754_ = v_reuseFailAlloc_758_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
lean_object* v___x_756_; 
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___x_754_);
v___x_756_ = v___x_743_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_754_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
}
}
else
{
lean_object* v___x_763_; 
lean_dec(v_a_741_);
lean_del_object(v___x_737_);
lean_dec(v_discr_734_);
lean_dec_ref(v_resultType_733_);
lean_dec(v_typeName_732_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v_code_638_);
v___x_763_ = v___x_743_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_code_638_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
}
}
else
{
lean_object* v_a_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_773_; 
lean_del_object(v___x_737_);
lean_dec_ref(v_alts_735_);
lean_dec(v_discr_734_);
lean_dec_ref(v_resultType_733_);
lean_dec(v_typeName_732_);
lean_dec_ref_known(v_code_638_, 1);
v_a_766_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_773_ == 0)
{
v___x_768_ = v___x_740_;
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_a_766_);
lean_dec(v___x_740_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___x_771_; 
if (v_isShared_769_ == 0)
{
v___x_771_ = v___x_768_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_a_766_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
return v___x_771_;
}
}
}
}
}
case 7:
{
lean_object* v_fvarId_775_; lean_object* v_i_776_; lean_object* v_y_777_; lean_object* v_k_778_; lean_object* v___x_779_; 
v_fvarId_775_ = lean_ctor_get(v_code_638_, 0);
v_i_776_ = lean_ctor_get(v_code_638_, 1);
v_y_777_ = lean_ctor_get(v_code_638_, 2);
v_k_778_ = lean_ctor_get(v_code_638_, 3);
lean_inc_ref(v_k_778_);
v___x_779_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_778_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_779_) == 0)
{
lean_object* v_a_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_804_; 
v_a_780_ = lean_ctor_get(v___x_779_, 0);
v_isSharedCheck_804_ = !lean_is_exclusive(v___x_779_);
if (v_isSharedCheck_804_ == 0)
{
v___x_782_ = v___x_779_;
v_isShared_783_ = v_isSharedCheck_804_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_a_780_);
lean_dec(v___x_779_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_804_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
size_t v___x_784_; size_t v___x_785_; uint8_t v___x_786_; 
v___x_784_ = lean_ptr_addr(v_k_778_);
v___x_785_ = lean_ptr_addr(v_a_780_);
v___x_786_ = lean_usize_dec_eq(v___x_784_, v___x_785_);
if (v___x_786_ == 0)
{
lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_796_; 
lean_inc(v_y_777_);
lean_inc(v_i_776_);
lean_inc(v_fvarId_775_);
v_isSharedCheck_796_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_796_ == 0)
{
lean_object* v_unused_797_; lean_object* v_unused_798_; lean_object* v_unused_799_; lean_object* v_unused_800_; 
v_unused_797_ = lean_ctor_get(v_code_638_, 3);
lean_dec(v_unused_797_);
v_unused_798_ = lean_ctor_get(v_code_638_, 2);
lean_dec(v_unused_798_);
v_unused_799_ = lean_ctor_get(v_code_638_, 1);
lean_dec(v_unused_799_);
v_unused_800_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_800_);
v___x_788_ = v_code_638_;
v_isShared_789_ = v_isSharedCheck_796_;
goto v_resetjp_787_;
}
else
{
lean_dec(v_code_638_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_796_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_791_; 
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 3, v_a_780_);
v___x_791_ = v___x_788_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v_fvarId_775_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_i_776_);
lean_ctor_set(v_reuseFailAlloc_795_, 2, v_y_777_);
lean_ctor_set(v_reuseFailAlloc_795_, 3, v_a_780_);
v___x_791_ = v_reuseFailAlloc_795_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
lean_object* v___x_793_; 
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 0, v___x_791_);
v___x_793_ = v___x_782_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v___x_791_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
}
else
{
lean_object* v___x_802_; 
lean_dec(v_a_780_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 0, v_code_638_);
v___x_802_ = v___x_782_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v_code_638_);
v___x_802_ = v_reuseFailAlloc_803_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
return v___x_802_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_638_, 4);
return v___x_779_;
}
}
case 8:
{
lean_object* v_fvarId_805_; lean_object* v_i_806_; lean_object* v_y_807_; lean_object* v_k_808_; lean_object* v___x_809_; 
v_fvarId_805_ = lean_ctor_get(v_code_638_, 0);
v_i_806_ = lean_ctor_get(v_code_638_, 1);
v_y_807_ = lean_ctor_get(v_code_638_, 2);
v_k_808_ = lean_ctor_get(v_code_638_, 3);
lean_inc_ref(v_k_808_);
v___x_809_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_808_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_809_) == 0)
{
lean_object* v_a_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_834_; 
v_a_810_ = lean_ctor_get(v___x_809_, 0);
v_isSharedCheck_834_ = !lean_is_exclusive(v___x_809_);
if (v_isSharedCheck_834_ == 0)
{
v___x_812_ = v___x_809_;
v_isShared_813_ = v_isSharedCheck_834_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_a_810_);
lean_dec(v___x_809_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_834_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
size_t v___x_814_; size_t v___x_815_; uint8_t v___x_816_; 
v___x_814_ = lean_ptr_addr(v_k_808_);
v___x_815_ = lean_ptr_addr(v_a_810_);
v___x_816_ = lean_usize_dec_eq(v___x_814_, v___x_815_);
if (v___x_816_ == 0)
{
lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_826_; 
lean_inc(v_y_807_);
lean_inc(v_i_806_);
lean_inc(v_fvarId_805_);
v_isSharedCheck_826_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_826_ == 0)
{
lean_object* v_unused_827_; lean_object* v_unused_828_; lean_object* v_unused_829_; lean_object* v_unused_830_; 
v_unused_827_ = lean_ctor_get(v_code_638_, 3);
lean_dec(v_unused_827_);
v_unused_828_ = lean_ctor_get(v_code_638_, 2);
lean_dec(v_unused_828_);
v_unused_829_ = lean_ctor_get(v_code_638_, 1);
lean_dec(v_unused_829_);
v_unused_830_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_830_);
v___x_818_ = v_code_638_;
v_isShared_819_ = v_isSharedCheck_826_;
goto v_resetjp_817_;
}
else
{
lean_dec(v_code_638_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_826_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_821_; 
if (v_isShared_819_ == 0)
{
lean_ctor_set(v___x_818_, 3, v_a_810_);
v___x_821_ = v___x_818_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v_fvarId_805_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v_i_806_);
lean_ctor_set(v_reuseFailAlloc_825_, 2, v_y_807_);
lean_ctor_set(v_reuseFailAlloc_825_, 3, v_a_810_);
v___x_821_ = v_reuseFailAlloc_825_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
lean_object* v___x_823_; 
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 0, v___x_821_);
v___x_823_ = v___x_812_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v___x_821_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
}
}
else
{
lean_object* v___x_832_; 
lean_dec(v_a_810_);
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 0, v_code_638_);
v___x_832_ = v___x_812_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v_code_638_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_638_, 4);
return v___x_809_;
}
}
case 9:
{
lean_object* v_fvarId_835_; lean_object* v_i_836_; lean_object* v_offset_837_; lean_object* v_y_838_; lean_object* v_ty_839_; lean_object* v_k_840_; lean_object* v___x_841_; 
v_fvarId_835_ = lean_ctor_get(v_code_638_, 0);
v_i_836_ = lean_ctor_get(v_code_638_, 1);
v_offset_837_ = lean_ctor_get(v_code_638_, 2);
v_y_838_ = lean_ctor_get(v_code_638_, 3);
v_ty_839_ = lean_ctor_get(v_code_638_, 4);
v_k_840_ = lean_ctor_get(v_code_638_, 5);
lean_inc_ref(v_k_840_);
v___x_841_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_840_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_841_) == 0)
{
lean_object* v_a_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_868_; 
v_a_842_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_868_ == 0)
{
v___x_844_ = v___x_841_;
v_isShared_845_ = v_isSharedCheck_868_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_a_842_);
lean_dec(v___x_841_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_868_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
size_t v___x_846_; size_t v___x_847_; uint8_t v___x_848_; 
v___x_846_ = lean_ptr_addr(v_k_840_);
v___x_847_ = lean_ptr_addr(v_a_842_);
v___x_848_ = lean_usize_dec_eq(v___x_846_, v___x_847_);
if (v___x_848_ == 0)
{
lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_858_; 
lean_inc_ref(v_ty_839_);
lean_inc(v_y_838_);
lean_inc(v_offset_837_);
lean_inc(v_i_836_);
lean_inc(v_fvarId_835_);
v_isSharedCheck_858_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; lean_object* v_unused_860_; lean_object* v_unused_861_; lean_object* v_unused_862_; lean_object* v_unused_863_; lean_object* v_unused_864_; 
v_unused_859_ = lean_ctor_get(v_code_638_, 5);
lean_dec(v_unused_859_);
v_unused_860_ = lean_ctor_get(v_code_638_, 4);
lean_dec(v_unused_860_);
v_unused_861_ = lean_ctor_get(v_code_638_, 3);
lean_dec(v_unused_861_);
v_unused_862_ = lean_ctor_get(v_code_638_, 2);
lean_dec(v_unused_862_);
v_unused_863_ = lean_ctor_get(v_code_638_, 1);
lean_dec(v_unused_863_);
v_unused_864_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_864_);
v___x_850_ = v_code_638_;
v_isShared_851_ = v_isSharedCheck_858_;
goto v_resetjp_849_;
}
else
{
lean_dec(v_code_638_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_858_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 5, v_a_842_);
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_fvarId_835_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_i_836_);
lean_ctor_set(v_reuseFailAlloc_857_, 2, v_offset_837_);
lean_ctor_set(v_reuseFailAlloc_857_, 3, v_y_838_);
lean_ctor_set(v_reuseFailAlloc_857_, 4, v_ty_839_);
lean_ctor_set(v_reuseFailAlloc_857_, 5, v_a_842_);
v___x_853_ = v_reuseFailAlloc_857_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
lean_object* v___x_855_; 
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 0, v___x_853_);
v___x_855_ = v___x_844_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_853_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
}
else
{
lean_object* v___x_866_; 
lean_dec(v_a_842_);
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 0, v_code_638_);
v___x_866_ = v___x_844_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_code_638_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_638_, 6);
return v___x_841_;
}
}
case 10:
{
lean_object* v_fvarId_869_; lean_object* v_cidx_870_; lean_object* v_k_871_; lean_object* v___x_872_; 
v_fvarId_869_ = lean_ctor_get(v_code_638_, 0);
v_cidx_870_ = lean_ctor_get(v_code_638_, 1);
v_k_871_ = lean_ctor_get(v_code_638_, 2);
lean_inc_ref(v_k_871_);
v___x_872_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_871_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_872_) == 0)
{
lean_object* v_a_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_896_; 
v_a_873_ = lean_ctor_get(v___x_872_, 0);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_896_ == 0)
{
v___x_875_ = v___x_872_;
v_isShared_876_ = v_isSharedCheck_896_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_a_873_);
lean_dec(v___x_872_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_896_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
size_t v___x_877_; size_t v___x_878_; uint8_t v___x_879_; 
v___x_877_ = lean_ptr_addr(v_k_871_);
v___x_878_ = lean_ptr_addr(v_a_873_);
v___x_879_ = lean_usize_dec_eq(v___x_877_, v___x_878_);
if (v___x_879_ == 0)
{
lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_889_; 
lean_inc(v_cidx_870_);
lean_inc(v_fvarId_869_);
v_isSharedCheck_889_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_889_ == 0)
{
lean_object* v_unused_890_; lean_object* v_unused_891_; lean_object* v_unused_892_; 
v_unused_890_ = lean_ctor_get(v_code_638_, 2);
lean_dec(v_unused_890_);
v_unused_891_ = lean_ctor_get(v_code_638_, 1);
lean_dec(v_unused_891_);
v_unused_892_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_892_);
v___x_881_ = v_code_638_;
v_isShared_882_ = v_isSharedCheck_889_;
goto v_resetjp_880_;
}
else
{
lean_dec(v_code_638_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_889_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v___x_884_; 
if (v_isShared_882_ == 0)
{
lean_ctor_set(v___x_881_, 2, v_a_873_);
v___x_884_ = v___x_881_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v_fvarId_869_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v_cidx_870_);
lean_ctor_set(v_reuseFailAlloc_888_, 2, v_a_873_);
v___x_884_ = v_reuseFailAlloc_888_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
lean_object* v___x_886_; 
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 0, v___x_884_);
v___x_886_ = v___x_875_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v___x_884_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
}
else
{
lean_object* v___x_894_; 
lean_dec(v_a_873_);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 0, v_code_638_);
v___x_894_ = v___x_875_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_code_638_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_638_, 3);
return v___x_872_;
}
}
case 11:
{
lean_object* v_fvarId_897_; lean_object* v_n_898_; uint8_t v_check_899_; uint8_t v_persistent_900_; lean_object* v_k_901_; lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_954_; 
v_fvarId_897_ = lean_ctor_get(v_code_638_, 0);
v_n_898_ = lean_ctor_get(v_code_638_, 1);
v_check_899_ = lean_ctor_get_uint8(v_code_638_, sizeof(void*)*3);
v_persistent_900_ = lean_ctor_get_uint8(v_code_638_, sizeof(void*)*3 + 1);
v_k_901_ = lean_ctor_get(v_code_638_, 2);
v_isSharedCheck_954_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_954_ == 0)
{
v___x_903_ = v_code_638_;
v_isShared_904_ = v_isSharedCheck_954_;
goto v_resetjp_902_;
}
else
{
lean_inc(v_k_901_);
lean_inc(v_n_898_);
lean_inc(v_fvarId_897_);
lean_dec(v_code_638_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_954_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
lean_object* v___x_905_; lean_object* v_incTotal_906_; lean_object* v_decTotal_907_; lean_object* v_incAccum_908_; lean_object* v_decPlaced_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_953_; 
v___x_905_ = lean_st_ref_take(v_a_639_);
v_incTotal_906_ = lean_ctor_get(v___x_905_, 0);
v_decTotal_907_ = lean_ctor_get(v___x_905_, 1);
v_incAccum_908_ = lean_ctor_get(v___x_905_, 2);
v_decPlaced_909_ = lean_ctor_get(v___x_905_, 3);
v_isSharedCheck_953_ = !lean_is_exclusive(v___x_905_);
if (v_isSharedCheck_953_ == 0)
{
v___x_911_ = v___x_905_;
v_isShared_912_ = v_isSharedCheck_953_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_decPlaced_909_);
lean_inc(v_incAccum_908_);
lean_inc(v_decTotal_907_);
lean_inc(v_incTotal_906_);
lean_dec(v___x_905_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_953_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; lean_object* v___x_915_; 
lean_inc(v_fvarId_897_);
lean_inc(v_n_898_);
v___x_913_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_898_, v_incTotal_906_, v_fvarId_897_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 0, v___x_913_);
v___x_915_ = v___x_911_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v___x_913_);
lean_ctor_set(v_reuseFailAlloc_952_, 1, v_decTotal_907_);
lean_ctor_set(v_reuseFailAlloc_952_, 2, v_incAccum_908_);
lean_ctor_set(v_reuseFailAlloc_952_, 3, v_decPlaced_909_);
v___x_915_ = v_reuseFailAlloc_952_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_916_ = lean_st_ref_put(v_a_639_, v___x_915_);
v___x_917_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_901_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_917_) == 0)
{
lean_object* v_a_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_951_; 
v_a_918_ = lean_ctor_get(v___x_917_, 0);
v_isSharedCheck_951_ = !lean_is_exclusive(v___x_917_);
if (v_isSharedCheck_951_ == 0)
{
v___x_920_ = v___x_917_;
v_isShared_921_ = v_isSharedCheck_951_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_a_918_);
lean_dec(v___x_917_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_951_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_922_; lean_object* v_incTotal_923_; lean_object* v_decTotal_924_; lean_object* v_incAccum_925_; lean_object* v_decPlaced_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_950_; 
v___x_922_ = lean_st_ref_take(v_a_639_);
v_incTotal_923_ = lean_ctor_get(v___x_922_, 0);
v_decTotal_924_ = lean_ctor_get(v___x_922_, 1);
v_incAccum_925_ = lean_ctor_get(v___x_922_, 2);
v_decPlaced_926_ = lean_ctor_get(v___x_922_, 3);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_922_);
if (v_isSharedCheck_950_ == 0)
{
v___x_928_ = v___x_922_;
v_isShared_929_ = v_isSharedCheck_950_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_decPlaced_926_);
lean_inc(v_incAccum_925_);
lean_inc(v_decTotal_924_);
lean_inc(v_incTotal_923_);
lean_dec(v___x_922_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_950_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_930_; lean_object* v___x_932_; 
lean_inc(v_fvarId_897_);
v___x_930_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_898_, v_incAccum_925_, v_fvarId_897_);
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 2, v___x_930_);
v___x_932_ = v___x_928_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_incTotal_923_);
lean_ctor_set(v_reuseFailAlloc_949_, 1, v_decTotal_924_);
lean_ctor_set(v_reuseFailAlloc_949_, 2, v___x_930_);
lean_ctor_set(v_reuseFailAlloc_949_, 3, v_decPlaced_926_);
v___x_932_ = v_reuseFailAlloc_949_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v_incTotal_935_; lean_object* v_incAccum_936_; lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v___x_939_; 
v___x_933_ = lean_st_ref_put(v_a_639_, v___x_932_);
v___x_934_ = lean_st_ref_get(v_a_639_);
v_incTotal_935_ = lean_ctor_get(v___x_934_, 0);
lean_inc_ref(v_incTotal_935_);
v_incAccum_936_ = lean_ctor_get(v___x_934_, 2);
lean_inc_ref(v_incAccum_936_);
lean_dec(v___x_934_);
v___x_937_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_incAccum_936_, v_fvarId_897_);
lean_dec_ref(v_incAccum_936_);
v___x_938_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_incTotal_935_, v_fvarId_897_);
lean_dec_ref(v_incTotal_935_);
v___x_939_ = lean_nat_dec_eq(v___x_937_, v___x_938_);
lean_dec(v___x_937_);
if (v___x_939_ == 0)
{
lean_object* v___x_941_; 
lean_dec(v___x_938_);
lean_del_object(v___x_903_);
lean_dec(v_fvarId_897_);
if (v_isShared_921_ == 0)
{
v___x_941_ = v___x_920_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v_a_918_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
return v___x_941_;
}
}
else
{
lean_object* v___x_944_; 
if (v_isShared_904_ == 0)
{
lean_ctor_set(v___x_903_, 2, v_a_918_);
lean_ctor_set(v___x_903_, 1, v___x_938_);
v___x_944_ = v___x_903_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_fvarId_897_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v___x_938_);
lean_ctor_set(v_reuseFailAlloc_948_, 2, v_a_918_);
lean_ctor_set_uint8(v_reuseFailAlloc_948_, sizeof(void*)*3, v_check_899_);
lean_ctor_set_uint8(v_reuseFailAlloc_948_, sizeof(void*)*3 + 1, v_persistent_900_);
v___x_944_ = v_reuseFailAlloc_948_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
lean_object* v___x_946_; 
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 0, v___x_944_);
v___x_946_ = v___x_920_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v___x_944_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_903_);
lean_dec(v_n_898_);
lean_dec(v_fvarId_897_);
return v___x_917_;
}
}
}
}
}
case 12:
{
lean_object* v_fvarId_955_; lean_object* v_n_956_; uint8_t v_check_957_; uint8_t v_persistent_958_; lean_object* v_objs_x3f_959_; lean_object* v_k_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_1013_; 
v_fvarId_955_ = lean_ctor_get(v_code_638_, 0);
v_n_956_ = lean_ctor_get(v_code_638_, 1);
v_check_957_ = lean_ctor_get_uint8(v_code_638_, sizeof(void*)*4);
v_persistent_958_ = lean_ctor_get_uint8(v_code_638_, sizeof(void*)*4 + 1);
v_objs_x3f_959_ = lean_ctor_get(v_code_638_, 2);
v_k_960_ = lean_ctor_get(v_code_638_, 3);
v_isSharedCheck_1013_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_1013_ == 0)
{
v___x_962_ = v_code_638_;
v_isShared_963_ = v_isSharedCheck_1013_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_k_960_);
lean_inc(v_objs_x3f_959_);
lean_inc(v_n_956_);
lean_inc(v_fvarId_955_);
lean_dec(v_code_638_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_1013_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; lean_object* v_incTotal_965_; lean_object* v_decTotal_966_; lean_object* v_incAccum_967_; lean_object* v_decPlaced_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_1012_; 
v___x_964_ = lean_st_ref_take(v_a_639_);
v_incTotal_965_ = lean_ctor_get(v___x_964_, 0);
v_decTotal_966_ = lean_ctor_get(v___x_964_, 1);
v_incAccum_967_ = lean_ctor_get(v___x_964_, 2);
v_decPlaced_968_ = lean_ctor_get(v___x_964_, 3);
v_isSharedCheck_1012_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_1012_ == 0)
{
v___x_970_ = v___x_964_;
v_isShared_971_ = v_isSharedCheck_1012_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_decPlaced_968_);
lean_inc(v_incAccum_967_);
lean_inc(v_decTotal_966_);
lean_inc(v_incTotal_965_);
lean_dec(v___x_964_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_1012_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___x_972_; lean_object* v___x_974_; 
lean_inc(v_fvarId_955_);
v___x_972_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2(v_n_956_, v_decTotal_966_, v_fvarId_955_);
if (v_isShared_971_ == 0)
{
lean_ctor_set(v___x_970_, 1, v___x_972_);
v___x_974_ = v___x_970_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_incTotal_965_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v___x_972_);
lean_ctor_set(v_reuseFailAlloc_1011_, 2, v_incAccum_967_);
lean_ctor_set(v_reuseFailAlloc_1011_, 3, v_decPlaced_968_);
v___x_974_ = v_reuseFailAlloc_1011_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_975_ = lean_st_ref_put(v_a_639_, v___x_974_);
v___x_976_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_960_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_976_) == 0)
{
lean_object* v_a_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_1010_; 
v_a_977_ = lean_ctor_get(v___x_976_, 0);
v_isSharedCheck_1010_ = !lean_is_exclusive(v___x_976_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_979_ = v___x_976_;
v_isShared_980_ = v_isSharedCheck_1010_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_a_977_);
lean_dec(v___x_976_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_1010_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_981_; lean_object* v_decTotal_982_; lean_object* v_decPlaced_983_; uint8_t v___x_984_; 
v___x_981_ = lean_st_ref_get(v_a_639_);
v_decTotal_982_ = lean_ctor_get(v___x_981_, 1);
lean_inc_ref(v_decTotal_982_);
v_decPlaced_983_ = lean_ctor_get(v___x_981_, 3);
lean_inc_ref(v_decPlaced_983_);
lean_dec(v___x_981_);
v___x_984_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_decPlaced_983_, v_fvarId_955_);
lean_dec_ref(v_decPlaced_983_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; lean_object* v_incTotal_986_; lean_object* v_decTotal_987_; lean_object* v_incAccum_988_; lean_object* v_decPlaced_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1006_; 
v___x_985_ = lean_st_ref_take(v_a_639_);
v_incTotal_986_ = lean_ctor_get(v___x_985_, 0);
v_decTotal_987_ = lean_ctor_get(v___x_985_, 1);
v_incAccum_988_ = lean_ctor_get(v___x_985_, 2);
v_decPlaced_989_ = lean_ctor_get(v___x_985_, 3);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_985_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_991_ = v___x_985_;
v_isShared_992_ = v_isSharedCheck_1006_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_decPlaced_989_);
lean_inc(v_incAccum_988_);
lean_inc(v_decTotal_987_);
lean_inc(v_incTotal_986_);
lean_dec(v___x_985_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1006_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_996_; 
v___x_993_ = lean_box(0);
lean_inc(v_fvarId_955_);
v___x_994_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(v_decPlaced_989_, v_fvarId_955_, v___x_993_);
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 3, v___x_994_);
v___x_996_ = v___x_991_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_incTotal_986_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v_decTotal_987_);
lean_ctor_set(v_reuseFailAlloc_1005_, 2, v_incAccum_988_);
lean_ctor_set(v_reuseFailAlloc_1005_, 3, v___x_994_);
v___x_996_ = v_reuseFailAlloc_1005_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_1000_; 
v___x_997_ = lean_st_ref_put(v_a_639_, v___x_996_);
v___x_998_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__3(v_decTotal_982_, v_fvarId_955_);
lean_dec_ref(v_decTotal_982_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 3, v_a_977_);
lean_ctor_set(v___x_962_, 1, v___x_998_);
v___x_1000_ = v___x_962_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_fvarId_955_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v___x_998_);
lean_ctor_set(v_reuseFailAlloc_1004_, 2, v_objs_x3f_959_);
lean_ctor_set(v_reuseFailAlloc_1004_, 3, v_a_977_);
lean_ctor_set_uint8(v_reuseFailAlloc_1004_, sizeof(void*)*4, v_check_957_);
lean_ctor_set_uint8(v_reuseFailAlloc_1004_, sizeof(void*)*4 + 1, v_persistent_958_);
v___x_1000_ = v_reuseFailAlloc_1004_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
lean_object* v___x_1002_; 
if (v_isShared_980_ == 0)
{
lean_ctor_set(v___x_979_, 0, v___x_1000_);
v___x_1002_ = v___x_979_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_1000_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
}
}
}
else
{
lean_object* v___x_1008_; 
lean_dec_ref(v_decTotal_982_);
lean_del_object(v___x_962_);
lean_dec(v_objs_x3f_959_);
lean_dec(v_fvarId_955_);
if (v_isShared_980_ == 0)
{
v___x_1008_ = v___x_979_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_a_977_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
}
}
else
{
lean_del_object(v___x_962_);
lean_dec(v_objs_x3f_959_);
lean_dec(v_fvarId_955_);
return v___x_976_;
}
}
}
}
}
case 13:
{
lean_object* v_fvarId_1014_; lean_object* v_k_1015_; lean_object* v___x_1016_; 
v_fvarId_1014_ = lean_ctor_get(v_code_638_, 0);
v_k_1015_ = lean_ctor_get(v_code_638_, 1);
lean_inc_ref(v_k_1015_);
v___x_1016_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_k_1015_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
if (lean_obj_tag(v___x_1016_) == 0)
{
lean_object* v_a_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1039_; 
v_a_1017_ = lean_ctor_get(v___x_1016_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_1016_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1019_ = v___x_1016_;
v_isShared_1020_ = v_isSharedCheck_1039_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_a_1017_);
lean_dec(v___x_1016_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1039_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
size_t v___x_1021_; size_t v___x_1022_; uint8_t v___x_1023_; 
v___x_1021_ = lean_ptr_addr(v_k_1015_);
v___x_1022_ = lean_ptr_addr(v_a_1017_);
v___x_1023_ = lean_usize_dec_eq(v___x_1021_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1033_; 
lean_inc(v_fvarId_1014_);
v_isSharedCheck_1033_ = !lean_is_exclusive(v_code_638_);
if (v_isSharedCheck_1033_ == 0)
{
lean_object* v_unused_1034_; lean_object* v_unused_1035_; 
v_unused_1034_ = lean_ctor_get(v_code_638_, 1);
lean_dec(v_unused_1034_);
v_unused_1035_ = lean_ctor_get(v_code_638_, 0);
lean_dec(v_unused_1035_);
v___x_1025_ = v_code_638_;
v_isShared_1026_ = v_isSharedCheck_1033_;
goto v_resetjp_1024_;
}
else
{
lean_dec(v_code_638_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1033_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1028_; 
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 1, v_a_1017_);
v___x_1028_ = v___x_1025_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v_fvarId_1014_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v_a_1017_);
v___x_1028_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
lean_object* v___x_1030_; 
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 0, v___x_1028_);
v___x_1030_ = v___x_1019_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1028_);
v___x_1030_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
return v___x_1030_;
}
}
}
}
else
{
lean_object* v___x_1037_; 
lean_dec(v_a_1017_);
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 0, v_code_638_);
v___x_1037_ = v___x_1019_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v_code_638_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_638_, 2);
return v___x_1016_;
}
}
default: 
{
lean_object* v___x_1040_; 
v___x_1040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1040_, 0, v_code_638_);
return v___x_1040_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(lean_object* v_code_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1047_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2_once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___closed__2);
v___x_1048_ = lean_st_mk_ref(v___x_1047_);
v___x_1049_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_code_1041_, v___x_1048_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
if (lean_obj_tag(v___x_1049_) == 0)
{
lean_object* v_a_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1058_; 
v_a_1050_ = lean_ctor_get(v___x_1049_, 0);
v_isSharedCheck_1058_ = !lean_is_exclusive(v___x_1049_);
if (v_isSharedCheck_1058_ == 0)
{
v___x_1052_ = v___x_1049_;
v_isShared_1053_ = v_isSharedCheck_1058_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_a_1050_);
lean_dec(v___x_1049_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1058_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v___x_1054_; lean_object* v___x_1056_; 
v___x_1054_ = lean_st_ref_get(v___x_1048_);
lean_dec(v___x_1048_);
lean_dec(v___x_1054_);
if (v_isShared_1053_ == 0)
{
v___x_1056_ = v___x_1052_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_a_1050_);
v___x_1056_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
return v___x_1056_;
}
}
}
else
{
lean_dec(v___x_1048_);
return v___x_1049_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___lam__0(lean_object* v_x_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_){
_start:
{
lean_object* v___x_1066_; 
v___x_1066_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_x_1059_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC___boxed(lean_object* v_code_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_){
_start:
{
lean_object* v_res_1073_; 
v_res_1073_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC(v_code_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_);
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
lean_dec(v_a_1069_);
lean_dec_ref(v_a_1068_);
return v_res_1073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1___boxed(lean_object* v_i_1074_, lean_object* v_as_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__1(v_i_1074_, v_as_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go___boxed(lean_object* v_code_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go(v_code_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_);
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(uint8_t v_pu_1091_, lean_object* v_alt_1092_, lean_object* v_f_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v___x_1100_; 
v___x_1100_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___redArg(v_alt_1092_, v_f_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0___boxed(lean_object* v_pu_1101_, lean_object* v_alt_1102_, lean_object* v_f_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_){
_start:
{
uint8_t v_pu_boxed_1110_; lean_object* v_res_1111_; 
v_pu_boxed_1110_ = lean_unbox(v_pu_1101_);
v_res_1111_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__0(v_pu_boxed_1110_, v_alt_1102_, v_f_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
return v_res_1111_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(lean_object* v_00_u03b2_1112_, lean_object* v_m_1113_, lean_object* v_a_1114_){
_start:
{
uint8_t v___x_1115_; 
v___x_1115_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___redArg(v_m_1113_, v_a_1114_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4___boxed(lean_object* v_00_u03b2_1116_, lean_object* v_m_1117_, lean_object* v_a_1118_){
_start:
{
uint8_t v_res_1119_; lean_object* v_r_1120_; 
v_res_1119_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__4(v_00_u03b2_1116_, v_m_1117_, v_a_1118_);
lean_dec(v_a_1118_);
lean_dec_ref(v_m_1117_);
v_r_1120_ = lean_box(v_res_1119_);
return v_r_1120_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5(lean_object* v_00_u03b2_1121_, lean_object* v_m_1122_, lean_object* v_a_1123_, lean_object* v_b_1124_){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__5___redArg(v_m_1122_, v_a_1123_, v_b_1124_);
return v___x_1125_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(lean_object* v_00_u03b2_1126_, lean_object* v_a_1127_, lean_object* v_x_1128_){
_start:
{
uint8_t v___x_1129_; 
v___x_1129_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___redArg(v_a_1127_, v_x_1128_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3___boxed(lean_object* v_00_u03b2_1130_, lean_object* v_a_1131_, lean_object* v_x_1132_){
_start:
{
uint8_t v_res_1133_; lean_object* v_r_1134_; 
v_res_1133_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__3(v_00_u03b2_1130_, v_a_1131_, v_x_1132_);
lean_dec(v_x_1132_);
lean_dec(v_a_1131_);
v_r_1134_ = lean_box(v_res_1133_);
return v_r_1134_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4(lean_object* v_00_u03b2_1135_, lean_object* v_data_1136_){
_start:
{
lean_object* v___x_1137_; 
v___x_1137_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4___redArg(v_data_1136_);
return v___x_1137_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1138_, lean_object* v_i_1139_, lean_object* v_source_1140_, lean_object* v_target_1141_){
_start:
{
lean_object* v___x_1142_; 
v___x_1142_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5___redArg(v_i_1139_, v_source_1140_, v_target_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9(lean_object* v_00_u03b2_1143_, lean_object* v_x_1144_, lean_object* v_x_1145_){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Code_coalesceRC_go_spec__2_spec__4_spec__5_spec__9___redArg(v_x_1144_, v_x_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(lean_object* v_f_1147_, lean_object* v_v_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
if (lean_obj_tag(v_v_1148_) == 0)
{
lean_object* v_code_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1178_; 
v_code_1154_ = lean_ctor_get(v_v_1148_, 0);
v_isSharedCheck_1178_ = !lean_is_exclusive(v_v_1148_);
if (v_isSharedCheck_1178_ == 0)
{
v___x_1156_ = v_v_1148_;
v_isShared_1157_ = v_isSharedCheck_1178_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_code_1154_);
lean_dec(v_v_1148_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1178_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1158_; 
lean_inc(v___y_1152_);
lean_inc_ref(v___y_1151_);
lean_inc(v___y_1150_);
lean_inc_ref(v___y_1149_);
v___x_1158_ = lean_apply_6(v_f_1147_, v_code_1154_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, lean_box(0));
if (lean_obj_tag(v___x_1158_) == 0)
{
lean_object* v_a_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1169_; 
v_a_1159_ = lean_ctor_get(v___x_1158_, 0);
v_isSharedCheck_1169_ = !lean_is_exclusive(v___x_1158_);
if (v_isSharedCheck_1169_ == 0)
{
v___x_1161_ = v___x_1158_;
v_isShared_1162_ = v_isSharedCheck_1169_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_a_1159_);
lean_dec(v___x_1158_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1169_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1164_; 
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 0, v_a_1159_);
v___x_1164_ = v___x_1156_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v_a_1159_);
v___x_1164_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; 
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 0, v___x_1164_);
v___x_1166_ = v___x_1161_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v___x_1164_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
else
{
lean_object* v_a_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1177_; 
lean_del_object(v___x_1156_);
v_a_1170_ = lean_ctor_get(v___x_1158_, 0);
v_isSharedCheck_1177_ = !lean_is_exclusive(v___x_1158_);
if (v_isSharedCheck_1177_ == 0)
{
v___x_1172_ = v___x_1158_;
v_isShared_1173_ = v_isSharedCheck_1177_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_a_1170_);
lean_dec(v___x_1158_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1177_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v___x_1175_; 
if (v_isShared_1173_ == 0)
{
v___x_1175_ = v___x_1172_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v_a_1170_);
v___x_1175_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
return v___x_1175_;
}
}
}
}
}
else
{
lean_object* v___x_1179_; 
lean_dec_ref(v_f_1147_);
v___x_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1179_, 0, v_v_1148_);
return v___x_1179_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg___boxed(lean_object* v_f_1180_, lean_object* v_v_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v_f_1180_, v_v_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(uint8_t v_pu_1188_, lean_object* v_f_1189_, lean_object* v_v_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_){
_start:
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v_f_1189_, v_v_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___boxed(lean_object* v_pu_1197_, lean_object* v_f_1198_, lean_object* v_v_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
uint8_t v_pu_boxed_1205_; lean_object* v_res_1206_; 
v_pu_boxed_1205_ = lean_unbox(v_pu_1197_);
v_res_1206_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0(v_pu_boxed_1205_, v_f_1198_, v_v_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(lean_object* v_decl_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_){
_start:
{
lean_object* v_toSignature_1214_; lean_object* v_value_1215_; uint8_t v_recursive_1216_; lean_object* v_inlineAttr_x3f_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1242_; 
v_toSignature_1214_ = lean_ctor_get(v_decl_1208_, 0);
v_value_1215_ = lean_ctor_get(v_decl_1208_, 1);
v_recursive_1216_ = lean_ctor_get_uint8(v_decl_1208_, sizeof(void*)*3);
v_inlineAttr_x3f_1217_ = lean_ctor_get(v_decl_1208_, 2);
v_isSharedCheck_1242_ = !lean_is_exclusive(v_decl_1208_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1219_ = v_decl_1208_;
v_isShared_1220_ = v_isSharedCheck_1242_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_inlineAttr_x3f_1217_);
lean_inc(v_value_1215_);
lean_inc(v_toSignature_1214_);
lean_dec(v_decl_1208_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1242_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___closed__0));
v___x_1222_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC_spec__0___redArg(v___x_1221_, v_value_1215_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_);
if (lean_obj_tag(v___x_1222_) == 0)
{
lean_object* v_a_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1233_; 
v_a_1223_ = lean_ctor_get(v___x_1222_, 0);
v_isSharedCheck_1233_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1225_ = v___x_1222_;
v_isShared_1226_ = v_isSharedCheck_1233_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_a_1223_);
lean_dec(v___x_1222_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1233_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v___x_1228_; 
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 1, v_a_1223_);
v___x_1228_ = v___x_1219_;
goto v_reusejp_1227_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_toSignature_1214_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_a_1223_);
lean_ctor_set(v_reuseFailAlloc_1232_, 2, v_inlineAttr_x3f_1217_);
lean_ctor_set_uint8(v_reuseFailAlloc_1232_, sizeof(void*)*3, v_recursive_1216_);
v___x_1228_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1227_;
}
v_reusejp_1227_:
{
lean_object* v___x_1230_; 
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 0, v___x_1228_);
v___x_1230_ = v___x_1225_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v___x_1228_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
}
}
else
{
lean_object* v_a_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1241_; 
lean_del_object(v___x_1219_);
lean_dec(v_inlineAttr_x3f_1217_);
lean_dec_ref(v_toSignature_1214_);
v_a_1234_ = lean_ctor_get(v___x_1222_, 0);
v_isSharedCheck_1241_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1241_ == 0)
{
v___x_1236_ = v___x_1222_;
v_isShared_1237_ = v_isSharedCheck_1241_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_a_1234_);
lean_dec(v___x_1222_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1241_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1239_; 
if (v_isShared_1237_ == 0)
{
v___x_1239_ = v___x_1236_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v_a_1234_);
v___x_1239_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
return v___x_1239_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___boxed(lean_object* v_decl_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC(v_decl_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_);
lean_dec(v_a_1247_);
lean_dec_ref(v_a_1246_);
lean_dec(v_a_1245_);
lean_dec_ref(v_a_1244_);
return v_res_1249_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_coalesceRC___closed__3(void){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; uint8_t v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1254_ = lean_unsigned_to_nat(0u);
v___x_1255_ = ((lean_object*)(l_Lean_Compiler_LCNF_coalesceRC___closed__2));
v___x_1256_ = 2;
v___x_1257_ = ((lean_object*)(l_Lean_Compiler_LCNF_coalesceRC___closed__1));
v___x_1258_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_1257_, v___x_1256_, v___x_1255_, v___x_1254_);
return v___x_1258_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_coalesceRC(void){
_start:
{
lean_object* v___x_1259_; 
v___x_1259_ = lean_obj_once(&l_Lean_Compiler_LCNF_coalesceRC___closed__3, &l_Lean_Compiler_LCNF_coalesceRC___closed__3_once, _init_l_Lean_Compiler_LCNF_coalesceRC___closed__3);
return v___x_1259_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; 
v___x_1315_ = lean_unsigned_to_nat(3124848603u);
v___x_1316_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1317_ = l_Lean_Name_num___override(v___x_1316_, v___x_1315_);
return v___x_1317_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1320_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1321_ = l_Lean_Name_str___override(v___x_1320_, v___x_1319_);
return v___x_1321_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1323_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1324_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1325_ = l_Lean_Name_str___override(v___x_1324_, v___x_1323_);
return v___x_1325_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1326_ = lean_unsigned_to_nat(2u);
v___x_1327_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1328_ = l_Lean_Name_num___override(v___x_1327_, v___x_1326_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1330_; uint8_t v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1330_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_));
v___x_1331_ = 1;
v___x_1332_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_);
v___x_1333_ = l_Lean_registerTraceClass(v___x_1330_, v___x_1331_, v___x_1332_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2____boxed(lean_object* v_a_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CoalesceRC_3124848603____hygCtx___hyg_2_();
return v_res_1335_;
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
