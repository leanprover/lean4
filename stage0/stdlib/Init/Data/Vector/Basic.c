// Lean compiler output
// Module: Init.Data.Vector.Basic
// Imports: import Init.Data.Array.Nat public import Init.Data.Array.DecidableEq import Init.Data.Array.InsertIdx import Init.Data.Array.MapIdx import Init.Omega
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
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Array_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Array_isPrefixOf___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Array_instDecidableEqImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Syntax_mkNumLit(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
uint8_t l_Array_isEqvAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_mark_linear(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Array_append___redArg___boxed(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* l_repr(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Format_joinSep___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_replace___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_Array_finIdxOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zipIdx___redArg(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_swap(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zipWithMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Array_range_x27(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_ofFn___redArg(lean_object*, lean_object*);
lean_object* l_Array_range(lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqVector_decEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableEqVector_decEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqVector_decEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableEqVector_decEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqVector___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableEqVector___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqVector(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableEqVector___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_toVector___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_toVector___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_toVector(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_toVector___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_size(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_size___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Vector"};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__0 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__0_value;
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term#v[_,]"};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__1 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__1_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__2_value_aux_0),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__1_value),LEAN_SCALAR_PTR_LITERAL(222, 133, 146, 175, 235, 143, 200, 186)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__2 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__2_value;
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__3 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__3_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__4 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__4_value;
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#v["};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__5 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__5_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__5_value)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__6 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__6_value;
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "withoutPosition"};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__7 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__7_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__7_value),LEAN_SCALAR_PTR_LITERAL(69, 6, 27, 142, 141, 165, 41, 16)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__8 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__8_value;
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__9 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__9_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__9_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__10 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__10_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__11 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__11_value;
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__12 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__12_value;
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__13 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__13_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__13_value)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__14 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__14_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 10}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__11_value),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__12_value),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__14_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__15 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__15_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__8_value),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__15_value)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__16 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__16_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__4_value),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__6_value),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__16_value)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__17 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__17_value;
static const lean_string_object l_Vector_term_x23v_x5b___x2c_x5d___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__18 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__18_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__18_value)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__19 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__19_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__4_value),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__17_value),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__19_value)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__20 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__20_value;
static const lean_ctor_object l_Vector_term_x23v_x5b___x2c_x5d___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__2_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__20_value)}};
static const lean_object* l_Vector_term_x23v_x5b___x2c_x5d___closed__21 = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__21_value;
LEAN_EXPORT const lean_object* l_Vector_term_x23v_x5b___x2c_x5d = (const lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__21_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__2 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__2_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__3 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__3_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4_value_aux_1),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4_value_aux_2),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Vector.mk"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__5 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__5_value;
static lean_once_cell_t l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__6;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__7 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__7_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__8_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(253, 158, 113, 206, 216, 2, 54, 152)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__8 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__8_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__9 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__9_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__8_value)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__10 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__10_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__11 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__11_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__9_value),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__11_value)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__12 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__12_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__13 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__13_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__14 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__14_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "namedArgument"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__15 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__15_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16_value_aux_1),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16_value_aux_2),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(226, 89, 129, 113, 173, 121, 169, 188)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__17 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__17_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "n"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__18 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__18_value;
static lean_once_cell_t l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__19;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__18_value),LEAN_SCALAR_PTR_LITERAL(85, 67, 188, 79, 172, 243, 130, 138)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__20 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__20_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__21 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__21_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__22 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__22_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term#[_,]"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__23 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__23_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__23_value),LEAN_SCALAR_PTR_LITERAL(69, 119, 178, 128, 145, 112, 206, 247)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__24 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__24_value;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__25 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__25_value;
static lean_once_cell_t l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26;
static const lean_string_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__27 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__27_value;
static lean_once_cell_t l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__28;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__27_value),LEAN_SCALAR_PTR_LITERAL(77, 42, 253, 71, 61, 132, 173, 240)}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__29 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__29_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__29_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__30 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__30_value;
static const lean_ctor_object l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__30_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__31 = (const lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__31_value;
LEAN_EXPORT lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_unexpandMk(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_unexpandMk___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Vector_Vector_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__12_value)}};
static const lean_object* l_Vector_Vector_repr___redArg___closed__0 = (const lean_object*)&l_Vector_Vector_repr___redArg___closed__0_value;
static const lean_ctor_object l_Vector_Vector_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Vector_Vector_repr___redArg___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Vector_Vector_repr___redArg___closed__1 = (const lean_object*)&l_Vector_Vector_repr___redArg___closed__1_value;
static lean_once_cell_t l_Vector_Vector_repr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_Vector_repr___redArg___closed__2;
static lean_once_cell_t l_Vector_Vector_repr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_Vector_repr___redArg___closed__3;
static const lean_ctor_object l_Vector_Vector_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__5_value)}};
static const lean_object* l_Vector_Vector_repr___redArg___closed__4 = (const lean_object*)&l_Vector_Vector_repr___redArg___closed__4_value;
static const lean_ctor_object l_Vector_Vector_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Vector_term_x23v_x5b___x2c_x5d___closed__18_value)}};
static const lean_object* l_Vector_Vector_repr___redArg___closed__5 = (const lean_object*)&l_Vector_Vector_repr___redArg___closed__5_value;
static const lean_string_object l_Vector_Vector_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "#v[]"};
static const lean_object* l_Vector_Vector_repr___redArg___closed__6 = (const lean_object*)&l_Vector_Vector_repr___redArg___closed__6_value;
static const lean_ctor_object l_Vector_Vector_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Vector_Vector_repr___redArg___closed__6_value)}};
static const lean_object* l_Vector_Vector_repr___redArg___closed__7 = (const lean_object*)&l_Vector_Vector_repr___redArg___closed__7_value;
LEAN_EXPORT lean_object* l_Vector_Vector_repr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_Vector_repr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_Vector_repr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_Vector_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_Vector_instRepr___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_Vector_instRepr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_Vector_instRepr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_Vector_instRepr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_toList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_toList___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_elimAsArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_elimAsArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_elimAsArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_elimAsList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_elimAsList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_elimAsList___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_emptyWithCapacity___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_emptyWithCapacity___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_emptyWithCapacity(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_emptyWithCapacity___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_replicate___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_replicate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_singleton___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_singleton(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instInhabited___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instInhabited(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_get___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_get___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_get(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_uget___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Vector_uget___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_uget(lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Vector_uget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Vector_instGetElemNatLt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Vector_instGetElemNatLt___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_instGetElemNatLt___redArg___closed__0 = (const lean_object*)&l_Vector_instGetElemNatLt___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___redArg();
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instMembership___redArg();
LEAN_EXPORT lean_object* l_Vector_instMembership___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_instMembership(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instMembership___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_getD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_getD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_back_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_back_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_back___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_head___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_head___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_head(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_head___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_push___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_push(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_pop___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_pop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_pop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_markLinear___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_markLinear(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_markLinear___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_propagateMark___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_propagateMark___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_propagateMark(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_propagateMark___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Vector_set___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Vector_set___auto__1___closed__0 = (const lean_object*)&l_Vector_set___auto__1___closed__0_value;
static const lean_string_object l_Vector_set___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Vector_set___auto__1___closed__1 = (const lean_object*)&l_Vector_set___auto__1___closed__1_value;
static const lean_ctor_object l_Vector_set___auto__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Vector_set___auto__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_set___auto__1___closed__2_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Vector_set___auto__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_set___auto__1___closed__2_value_aux_1),((lean_object*)&l_Vector_set___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Vector_set___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_set___auto__1___closed__2_value_aux_2),((lean_object*)&l_Vector_set___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Vector_set___auto__1___closed__2 = (const lean_object*)&l_Vector_set___auto__1___closed__2_value;
static const lean_array_object l_Vector_set___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Vector_set___auto__1___closed__3 = (const lean_object*)&l_Vector_set___auto__1___closed__3_value;
static const lean_string_object l_Vector_set___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Vector_set___auto__1___closed__4 = (const lean_object*)&l_Vector_set___auto__1___closed__4_value;
static const lean_ctor_object l_Vector_set___auto__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Vector_set___auto__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_set___auto__1___closed__5_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Vector_set___auto__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_set___auto__1___closed__5_value_aux_1),((lean_object*)&l_Vector_set___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Vector_set___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_set___auto__1___closed__5_value_aux_2),((lean_object*)&l_Vector_set___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Vector_set___auto__1___closed__5 = (const lean_object*)&l_Vector_set___auto__1___closed__5_value;
static const lean_string_object l_Vector_set___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tacticGet_elem_tactic"};
static const lean_object* l_Vector_set___auto__1___closed__6 = (const lean_object*)&l_Vector_set___auto__1___closed__6_value;
static const lean_ctor_object l_Vector_set___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector_set___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(141, 31, 109, 153, 11, 229, 201, 51)}};
static const lean_object* l_Vector_set___auto__1___closed__7 = (const lean_object*)&l_Vector_set___auto__1___closed__7_value;
static const lean_string_object l_Vector_set___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "get_elem_tactic"};
static const lean_object* l_Vector_set___auto__1___closed__8 = (const lean_object*)&l_Vector_set___auto__1___closed__8_value;
static lean_once_cell_t l_Vector_set___auto__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__9;
static lean_once_cell_t l_Vector_set___auto__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__10;
static lean_once_cell_t l_Vector_set___auto__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__11;
static lean_once_cell_t l_Vector_set___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__12;
static lean_once_cell_t l_Vector_set___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__13;
static lean_once_cell_t l_Vector_set___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__14;
static lean_once_cell_t l_Vector_set___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__15;
static lean_once_cell_t l_Vector_set___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__16;
static lean_once_cell_t l_Vector_set___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_set___auto__1___closed__17;
LEAN_EXPORT lean_object* l_Vector_set___auto__1;
LEAN_EXPORT lean_object* l_Vector_set___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_set___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_set(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_set___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_modify___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_modify___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_modify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_modify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_setIfInBounds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_set_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_set_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_set_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_set_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldlM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldrM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldrM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Vector_foldl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_foldl___redArg___closed__0 = (const lean_object*)&l_Vector_foldl___redArg___closed__0_value;
static const lean_closure_object l_Vector_foldl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_foldl___redArg___closed__1 = (const lean_object*)&l_Vector_foldl___redArg___closed__1_value;
static const lean_closure_object l_Vector_foldl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_foldl___redArg___closed__2 = (const lean_object*)&l_Vector_foldl___redArg___closed__2_value;
static const lean_closure_object l_Vector_foldl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_foldl___redArg___closed__3 = (const lean_object*)&l_Vector_foldl___redArg___closed__3_value;
static const lean_closure_object l_Vector_foldl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_foldl___redArg___closed__4 = (const lean_object*)&l_Vector_foldl___redArg___closed__4_value;
static const lean_closure_object l_Vector_foldl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_foldl___redArg___closed__5 = (const lean_object*)&l_Vector_foldl___redArg___closed__5_value;
static const lean_closure_object l_Vector_foldl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_foldl___redArg___closed__6 = (const lean_object*)&l_Vector_foldl___redArg___closed__6_value;
static const lean_ctor_object l_Vector_foldl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Vector_foldl___redArg___closed__0_value),((lean_object*)&l_Vector_foldl___redArg___closed__1_value)}};
static const lean_object* l_Vector_foldl___redArg___closed__7 = (const lean_object*)&l_Vector_foldl___redArg___closed__7_value;
static const lean_ctor_object l_Vector_foldl___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Vector_foldl___redArg___closed__7_value),((lean_object*)&l_Vector_foldl___redArg___closed__2_value),((lean_object*)&l_Vector_foldl___redArg___closed__3_value),((lean_object*)&l_Vector_foldl___redArg___closed__4_value),((lean_object*)&l_Vector_foldl___redArg___closed__5_value)}};
static const lean_object* l_Vector_foldl___redArg___closed__8 = (const lean_object*)&l_Vector_foldl___redArg___closed__8_value;
static const lean_ctor_object l_Vector_foldl___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Vector_foldl___redArg___closed__8_value),((lean_object*)&l_Vector_foldl___redArg___closed__6_value)}};
static const lean_object* l_Vector_foldl___redArg___closed__9 = (const lean_object*)&l_Vector_foldl___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Vector_foldl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_foldr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_append___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_append___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_append(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_append___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instHAppendHAddNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instHAppendHAddNat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_cast___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_cast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_extract___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_extract___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_extract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_extract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_take___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_take___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_take(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_take___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_drop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_drop___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_drop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_drop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_shrink___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_shrink___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_shrink(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_shrink___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_map___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapIdx___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Vector_mapM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Vector_mapM___redArg___closed__0 = (const lean_object*)&l_Vector_mapM___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Vector_mapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatMapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatMapM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatMapM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapIdxM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapIdxM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapIdxM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_mapIdxM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_firstM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_firstM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_firstM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatten___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatten___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Vector_flatten___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Vector_flatten___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_flatten___redArg___closed__0 = (const lean_object*)&l_Vector_flatten___redArg___closed__0_value;
static const lean_array_object l_Vector_flatten___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Vector_flatten___redArg___closed__1 = (const lean_object*)&l_Vector_flatten___redArg___closed__1_value;
static const lean_closure_object l_Vector_flatten___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_append___redArg___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Vector_flatten___redArg___closed__2 = (const lean_object*)&l_Vector_flatten___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Vector_flatten___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatten(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatten___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatMap___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatMap___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_flatMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zipIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zipIdx___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zipIdx(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zipIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zip___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zip___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zip(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zip___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zipWith___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zipWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_zipWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_unzip___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_unzip___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_unzip(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_unzip___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_ofFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_ofFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swap___auto__1;
LEAN_EXPORT lean_object* l_Vector_swap___auto__3;
LEAN_EXPORT lean_object* l_Vector_swap___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swap___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapAt___auto__1;
LEAN_EXPORT lean_object* l_Vector_swapAt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapAt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Vector_swapAt_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Init.Data.Array.Basic"};
static const lean_object* l_Vector_swapAt_x21___redArg___closed__0 = (const lean_object*)&l_Vector_swapAt_x21___redArg___closed__0_value;
static const lean_string_object l_Vector_swapAt_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Array.swapAt!"};
static const lean_object* l_Vector_swapAt_x21___redArg___closed__1 = (const lean_object*)&l_Vector_swapAt_x21___redArg___closed__1_value;
static const lean_string_object l_Vector_swapAt_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "index "};
static const lean_object* l_Vector_swapAt_x21___redArg___closed__2 = (const lean_object*)&l_Vector_swapAt_x21___redArg___closed__2_value;
static const lean_string_object l_Vector_swapAt_x21___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = " out of bounds"};
static const lean_object* l_Vector_swapAt_x21___redArg___closed__3 = (const lean_object*)&l_Vector_swapAt_x21___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapAt_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_range(lean_object*);
LEAN_EXPORT lean_object* l_Vector_range_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_isEqv___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_isEqv___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_isEqv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_isEqv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instBEq___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instBEq___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instBEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_reverse___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_reverse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_reverse___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_eraseIdx___auto__1;
LEAN_EXPORT lean_object* l_Vector_eraseIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_eraseIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_eraseIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Vector_eraseIdx_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Init.Data.Vector.Basic"};
static const lean_object* l_Vector_eraseIdx_x21___redArg___closed__0 = (const lean_object*)&l_Vector_eraseIdx_x21___redArg___closed__0_value;
static const lean_string_object l_Vector_eraseIdx_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Vector.eraseIdx!"};
static const lean_object* l_Vector_eraseIdx_x21___redArg___closed__1 = (const lean_object*)&l_Vector_eraseIdx_x21___redArg___closed__1_value;
static const lean_string_object l_Vector_eraseIdx_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "index out of bounds"};
static const lean_object* l_Vector_eraseIdx_x21___redArg___closed__2 = (const lean_object*)&l_Vector_eraseIdx_x21___redArg___closed__2_value;
static lean_once_cell_t l_Vector_eraseIdx_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_eraseIdx_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_insertIdx___auto__1;
LEAN_EXPORT lean_object* l_Vector_insertIdx___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_insertIdx___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_insertIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_insertIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Vector_insertIdx_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Vector.insertIdx!"};
static const lean_object* l_Vector_insertIdx_x21___redArg___closed__0 = (const lean_object*)&l_Vector_insertIdx_x21___redArg___closed__0_value;
static lean_once_cell_t l_Vector_insertIdx_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_insertIdx_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_tail___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_tail___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_tail(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_tail___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Vector_findM_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Vector_findM_x3f___redArg___closed__0 = (const lean_object*)&l_Vector_findM_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRev_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSome_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_isPrefixOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_isPrefixOf___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_isPrefixOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_isPrefixOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_anyM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_anyM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_anyM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__1(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_allM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_allM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_allM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_any___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_any___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_any(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_all___redArg___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Vector_all___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_all(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_countP___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_countP___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_countP___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_countP(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_countP___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_count___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_count___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_count___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_count(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_count___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_replace___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_replace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_replace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_sum___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_sum___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_sum(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_sum___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_prod___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_prod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_prod___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_leftpad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_leftpad___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_leftpad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_leftpad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_rightpad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_rightpad___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_rightpad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_rightpad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instForMOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instForMOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instLT___redArg();
LEAN_EXPORT lean_object* l_Vector_instLT___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_instLT(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instLT___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instLE___redArg();
LEAN_EXPORT lean_object* l_Vector_instLE___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Vector_instLE(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instLE___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Vector_lex___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Vector_lex___auto__1___closed__0 = (const lean_object*)&l_Vector_lex___auto__1___closed__0_value;
static const lean_ctor_object l_Vector_lex___auto__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__1_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__1_value_aux_1),((lean_object*)&l_Vector_set___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__1_value_aux_2),((lean_object*)&l_Vector_lex___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Vector_lex___auto__1___closed__1 = (const lean_object*)&l_Vector_lex___auto__1___closed__1_value;
static lean_once_cell_t l_Vector_lex___auto__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__2;
static lean_once_cell_t l_Vector_lex___auto__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__3;
static const lean_string_object l_Vector_lex___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Vector_lex___auto__1___closed__4 = (const lean_object*)&l_Vector_lex___auto__1___closed__4_value;
static const lean_ctor_object l_Vector_lex___auto__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__5_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__5_value_aux_1),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__5_value_aux_2),((lean_object*)&l_Vector_lex___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l_Vector_lex___auto__1___closed__5 = (const lean_object*)&l_Vector_lex___auto__1___closed__5_value;
static const lean_string_object l_Vector_lex___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l_Vector_lex___auto__1___closed__6 = (const lean_object*)&l_Vector_lex___auto__1___closed__6_value;
static const lean_ctor_object l_Vector_lex___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__7_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__7_value_aux_1),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__7_value_aux_2),((lean_object*)&l_Vector_lex___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l_Vector_lex___auto__1___closed__7 = (const lean_object*)&l_Vector_lex___auto__1___closed__7_value;
static lean_once_cell_t l_Vector_lex___auto__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__8;
static lean_once_cell_t l_Vector_lex___auto__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__9;
static const lean_string_object l_Vector_lex___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_Vector_lex___auto__1___closed__10 = (const lean_object*)&l_Vector_lex___auto__1___closed__10_value;
static const lean_ctor_object l_Vector_lex___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector_lex___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_Vector_lex___auto__1___closed__11 = (const lean_object*)&l_Vector_lex___auto__1___closed__11_value;
static const lean_string_object l_Vector_lex___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Vector_lex___auto__1___closed__12 = (const lean_object*)&l_Vector_lex___auto__1___closed__12_value;
static const lean_ctor_object l_Vector_lex___auto__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__12_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(11) << 1) | 1))}};
static const lean_object* l_Vector_lex___auto__1___closed__13 = (const lean_object*)&l_Vector_lex___auto__1___closed__13_value;
static const lean_ctor_object l_Vector_lex___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Vector_lex___auto__1___closed__13_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Vector_lex___auto__1___closed__14 = (const lean_object*)&l_Vector_lex___auto__1___closed__14_value;
static lean_once_cell_t l_Vector_lex___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__15;
static lean_once_cell_t l_Vector_lex___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__16;
static lean_once_cell_t l_Vector_lex___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__17;
static lean_once_cell_t l_Vector_lex___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__18;
static lean_once_cell_t l_Vector_lex___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__19;
static const lean_string_object l_Vector_lex___auto__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term_<_"};
static const lean_object* l_Vector_lex___auto__1___closed__20 = (const lean_object*)&l_Vector_lex___auto__1___closed__20_value;
static const lean_ctor_object l_Vector_lex___auto__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector_lex___auto__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(192, 242, 106, 74, 199, 131, 133, 95)}};
static const lean_object* l_Vector_lex___auto__1___closed__21 = (const lean_object*)&l_Vector_lex___auto__1___closed__21_value;
static const lean_string_object l_Vector_lex___auto__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cdot"};
static const lean_object* l_Vector_lex___auto__1___closed__22 = (const lean_object*)&l_Vector_lex___auto__1___closed__22_value;
static const lean_ctor_object l_Vector_lex___auto__1___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__23_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__23_value_aux_0),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__23_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__23_value_aux_1),((lean_object*)&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Vector_lex___auto__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Vector_lex___auto__1___closed__23_value_aux_2),((lean_object*)&l_Vector_lex___auto__1___closed__22_value),LEAN_SCALAR_PTR_LITERAL(215, 94, 65, 66, 49, 100, 151, 85)}};
static const lean_object* l_Vector_lex___auto__1___closed__23 = (const lean_object*)&l_Vector_lex___auto__1___closed__23_value;
static const lean_string_object l_Vector_lex___auto__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "·"};
static const lean_object* l_Vector_lex___auto__1___closed__24 = (const lean_object*)&l_Vector_lex___auto__1___closed__24_value;
static lean_once_cell_t l_Vector_lex___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__25;
static lean_once_cell_t l_Vector_lex___auto__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__26;
static lean_once_cell_t l_Vector_lex___auto__1___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__27;
static lean_once_cell_t l_Vector_lex___auto__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__28;
static lean_once_cell_t l_Vector_lex___auto__1___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__29;
static const lean_string_object l_Vector_lex___auto__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "<"};
static const lean_object* l_Vector_lex___auto__1___closed__30 = (const lean_object*)&l_Vector_lex___auto__1___closed__30_value;
static lean_once_cell_t l_Vector_lex___auto__1___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__31;
static lean_once_cell_t l_Vector_lex___auto__1___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__32;
static lean_once_cell_t l_Vector_lex___auto__1___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__33;
static lean_once_cell_t l_Vector_lex___auto__1___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__34;
static lean_once_cell_t l_Vector_lex___auto__1___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__35;
static lean_once_cell_t l_Vector_lex___auto__1___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__36;
static lean_once_cell_t l_Vector_lex___auto__1___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__37;
static lean_once_cell_t l_Vector_lex___auto__1___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__38;
static lean_once_cell_t l_Vector_lex___auto__1___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__39;
static lean_once_cell_t l_Vector_lex___auto__1___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__40;
static lean_once_cell_t l_Vector_lex___auto__1___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__41;
static lean_once_cell_t l_Vector_lex___auto__1___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__42;
static lean_once_cell_t l_Vector_lex___auto__1___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__43;
static lean_once_cell_t l_Vector_lex___auto__1___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__44;
static lean_once_cell_t l_Vector_lex___auto__1___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__45;
static lean_once_cell_t l_Vector_lex___auto__1___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Vector_lex___auto__1___closed__46;
LEAN_EXPORT lean_object* l_Vector_lex___auto__1;
LEAN_EXPORT uint8_t l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Vector_Basic_0__Vector_lex_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_lex_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_lex___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_lex___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_lex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_lex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqVector_decEq___redArg(lean_object* v_inst_1_, lean_object* v_x_2_, lean_object* v_x_3_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Array_instDecidableEqImpl___redArg(v_inst_1_, v_x_2_, v_x_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqVector_decEq___redArg___boxed(lean_object* v_inst_5_, lean_object* v_x_6_, lean_object* v_x_7_){
_start:
{
uint8_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l_instDecidableEqVector_decEq___redArg(v_inst_5_, v_x_6_, v_x_7_);
lean_dec_ref(v_x_7_);
lean_dec_ref(v_x_6_);
v_r_9_ = lean_box(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqVector_decEq(lean_object* v_00_u03b1_10_, lean_object* v_n_11_, lean_object* v_inst_12_, lean_object* v_x_13_, lean_object* v_x_14_){
_start:
{
uint8_t v___x_15_; 
v___x_15_ = l_Array_instDecidableEqImpl___redArg(v_inst_12_, v_x_13_, v_x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqVector_decEq___boxed(lean_object* v_00_u03b1_16_, lean_object* v_n_17_, lean_object* v_inst_18_, lean_object* v_x_19_, lean_object* v_x_20_){
_start:
{
uint8_t v_res_21_; lean_object* v_r_22_; 
v_res_21_ = l_instDecidableEqVector_decEq(v_00_u03b1_16_, v_n_17_, v_inst_18_, v_x_19_, v_x_20_);
lean_dec_ref(v_x_20_);
lean_dec_ref(v_x_19_);
lean_dec(v_n_17_);
v_r_22_ = lean_box(v_res_21_);
return v_r_22_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqVector___redArg(lean_object* v_inst_23_, lean_object* v_x_24_, lean_object* v_x_25_){
_start:
{
uint8_t v___x_26_; 
v___x_26_ = l_Array_instDecidableEqImpl___redArg(v_inst_23_, v_x_24_, v_x_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqVector___redArg___boxed(lean_object* v_inst_27_, lean_object* v_x_28_, lean_object* v_x_29_){
_start:
{
uint8_t v_res_30_; lean_object* v_r_31_; 
v_res_30_ = l_instDecidableEqVector___redArg(v_inst_27_, v_x_28_, v_x_29_);
lean_dec_ref(v_x_29_);
lean_dec_ref(v_x_28_);
v_r_31_ = lean_box(v_res_30_);
return v_r_31_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqVector(lean_object* v_00_u03b1_32_, lean_object* v_n_33_, lean_object* v_inst_34_, lean_object* v_x_35_, lean_object* v_x_36_){
_start:
{
uint8_t v___x_37_; 
v___x_37_ = l_Array_instDecidableEqImpl___redArg(v_inst_34_, v_x_35_, v_x_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqVector___boxed(lean_object* v_00_u03b1_38_, lean_object* v_n_39_, lean_object* v_inst_40_, lean_object* v_x_41_, lean_object* v_x_42_){
_start:
{
uint8_t v_res_43_; lean_object* v_r_44_; 
v_res_43_ = l_instDecidableEqVector(v_00_u03b1_38_, v_n_39_, v_inst_40_, v_x_41_, v_x_42_);
lean_dec_ref(v_x_42_);
lean_dec_ref(v_x_41_);
lean_dec(v_n_39_);
v_r_44_ = lean_box(v_res_43_);
return v_r_44_;
}
}
LEAN_EXPORT lean_object* l_Array_toVector___redArg(lean_object* v_xs_45_){
_start:
{
lean_inc_ref(v_xs_45_);
return v_xs_45_;
}
}
LEAN_EXPORT lean_object* l_Array_toVector___redArg___boxed(lean_object* v_xs_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l_Array_toVector___redArg(v_xs_46_);
lean_dec_ref(v_xs_46_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Array_toVector(lean_object* v_00_u03b1_48_, lean_object* v_xs_49_){
_start:
{
lean_inc_ref(v_xs_49_);
return v_xs_49_;
}
}
LEAN_EXPORT lean_object* l_Array_toVector___boxed(lean_object* v_00_u03b1_50_, lean_object* v_xs_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_Array_toVector(v_00_u03b1_50_, v_xs_51_);
lean_dec_ref(v_xs_51_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Vector_size___redArg(lean_object* v_n_53_){
_start:
{
lean_inc(v_n_53_);
return v_n_53_;
}
}
LEAN_EXPORT lean_object* l_Vector_size___redArg___boxed(lean_object* v_n_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_Vector_size___redArg(v_n_54_);
lean_dec(v_n_54_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Vector_size(lean_object* v_00_u03b1_56_, lean_object* v_n_57_, lean_object* v_x_58_){
_start:
{
lean_inc(v_n_57_);
return v_n_57_;
}
}
LEAN_EXPORT lean_object* l_Vector_size___boxed(lean_object* v_00_u03b1_59_, lean_object* v_n_60_, lean_object* v_x_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Vector_size(v_00_u03b1_59_, v_n_60_, v_x_61_);
lean_dec_ref(v_x_61_);
lean_dec(v_n_60_);
return v_res_62_;
}
}
static lean_object* _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__6(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__5));
v___x_122_ = l_String_toRawSubstring_x27(v___x_121_);
return v___x_122_;
}
}
static lean_object* _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__19(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__18));
v___x_150_ = l_String_toRawSubstring_x27(v___x_149_);
return v___x_150_;
}
}
static lean_object* _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26(void){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Array_mkArray0___redArg();
return v___x_159_;
}
}
static lean_object* _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__28(void){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_161_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__27));
v___x_162_ = l_String_toRawSubstring_x27(v___x_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1(lean_object* v_x_171_, lean_object* v_a_172_, lean_object* v_a_173_){
_start:
{
lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_174_ = ((lean_object*)(l_Vector_term_x23v_x5b___x2c_x5d___closed__2));
lean_inc(v_x_171_);
v___x_175_ = l_Lean_Syntax_isOfKind(v_x_171_, v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; lean_object* v___x_177_; 
lean_dec(v_x_171_);
v___x_176_ = lean_box(1);
v___x_177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
lean_ctor_set(v___x_177_, 1, v_a_173_);
return v___x_177_;
}
else
{
lean_object* v_quotContext_178_; lean_object* v_currMacroScope_179_; lean_object* v_ref_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v_elems_183_; uint8_t v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; 
v_quotContext_178_ = lean_ctor_get(v_a_172_, 1);
v_currMacroScope_179_ = lean_ctor_get(v_a_172_, 2);
v_ref_180_ = lean_ctor_get(v_a_172_, 5);
v___x_181_ = lean_unsigned_to_nat(1u);
v___x_182_ = l_Lean_Syntax_getArg(v_x_171_, v___x_181_);
lean_dec(v_x_171_);
v_elems_183_ = l_Lean_Syntax_getArgs(v___x_182_);
lean_dec(v___x_182_);
v___x_184_ = 0;
v___x_185_ = l_Lean_SourceInfo_fromRef(v_ref_180_, v___x_184_);
v___x_186_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4));
v___x_187_ = lean_obj_once(&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__6, &l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__6_once, _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__6);
v___x_188_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__8));
lean_inc_n(v_currMacroScope_179_, 3);
lean_inc_n(v_quotContext_178_, 3);
v___x_189_ = l_Lean_addMacroScope(v_quotContext_178_, v___x_188_, v_currMacroScope_179_);
v___x_190_ = lean_box(0);
v___x_191_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__12));
lean_inc_n(v___x_185_, 12);
v___x_192_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_192_, 0, v___x_185_);
lean_ctor_set(v___x_192_, 1, v___x_187_);
lean_ctor_set(v___x_192_, 2, v___x_189_);
lean_ctor_set(v___x_192_, 3, v___x_191_);
v___x_193_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__14));
v___x_194_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__16));
v___x_195_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__17));
v___x_196_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_196_, 0, v___x_185_);
lean_ctor_set(v___x_196_, 1, v___x_195_);
v___x_197_ = lean_obj_once(&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__19, &l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__19_once, _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__19);
v___x_198_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__20));
v___x_199_ = l_Lean_addMacroScope(v_quotContext_178_, v___x_198_, v_currMacroScope_179_);
v___x_200_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_200_, 0, v___x_185_);
lean_ctor_set(v___x_200_, 1, v___x_197_);
lean_ctor_set(v___x_200_, 2, v___x_199_);
lean_ctor_set(v___x_200_, 3, v___x_190_);
v___x_201_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__21));
v___x_202_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_185_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
v___x_203_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_elems_183_);
v___x_204_ = lean_array_get_size(v___x_203_);
lean_dec_ref(v___x_203_);
v___x_205_ = l_Nat_reprFast(v___x_204_);
v___x_206_ = lean_box(2);
v___x_207_ = l_Lean_Syntax_mkNumLit(v___x_205_, v___x_206_);
v___x_208_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__22));
v___x_209_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_209_, 0, v___x_185_);
lean_ctor_set(v___x_209_, 1, v___x_208_);
v___x_210_ = l_Lean_Syntax_node5(v___x_185_, v___x_194_, v___x_196_, v___x_200_, v___x_202_, v___x_207_, v___x_209_);
v___x_211_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__24));
v___x_212_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__25));
v___x_213_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_185_);
lean_ctor_set(v___x_213_, 1, v___x_212_);
v___x_214_ = lean_obj_once(&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26, &l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26_once, _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26);
v___x_215_ = l_Array_append___redArg(v___x_214_, v_elems_183_);
lean_dec_ref(v_elems_183_);
v___x_216_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_216_, 0, v___x_185_);
lean_ctor_set(v___x_216_, 1, v___x_193_);
lean_ctor_set(v___x_216_, 2, v___x_215_);
v___x_217_ = ((lean_object*)(l_Vector_term_x23v_x5b___x2c_x5d___closed__18));
v___x_218_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_218_, 0, v___x_185_);
lean_ctor_set(v___x_218_, 1, v___x_217_);
v___x_219_ = l_Lean_Syntax_node3(v___x_185_, v___x_211_, v___x_213_, v___x_216_, v___x_218_);
v___x_220_ = lean_obj_once(&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__28, &l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__28_once, _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__28);
v___x_221_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__29));
v___x_222_ = l_Lean_addMacroScope(v_quotContext_178_, v___x_221_, v_currMacroScope_179_);
v___x_223_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__31));
v___x_224_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_224_, 0, v___x_185_);
lean_ctor_set(v___x_224_, 1, v___x_220_);
lean_ctor_set(v___x_224_, 2, v___x_222_);
lean_ctor_set(v___x_224_, 3, v___x_223_);
v___x_225_ = l_Lean_Syntax_node3(v___x_185_, v___x_193_, v___x_210_, v___x_219_, v___x_224_);
v___x_226_ = l_Lean_Syntax_node2(v___x_185_, v___x_186_, v___x_192_, v___x_225_);
v___x_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
lean_ctor_set(v___x_227_, 1, v_a_173_);
return v___x_227_;
}
}
}
LEAN_EXPORT lean_object* l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___boxed(lean_object* v_x_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1(v_x_228_, v_a_229_, v_a_230_);
lean_dec_ref(v_a_229_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Vector_unexpandMk(lean_object* v_x_232_, lean_object* v_a_233_, lean_object* v_a_234_){
_start:
{
lean_object* v___x_235_; uint8_t v___x_236_; 
v___x_235_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__4));
lean_inc(v_x_232_);
v___x_236_ = l_Lean_Syntax_isOfKind(v_x_232_, v___x_235_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; lean_object* v___x_238_; 
lean_dec(v_x_232_);
v___x_237_ = lean_box(0);
v___x_238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
lean_ctor_set(v___x_238_, 1, v_a_234_);
return v___x_238_;
}
else
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_239_ = lean_unsigned_to_nat(1u);
v___x_240_ = l_Lean_Syntax_getArg(v_x_232_, v___x_239_);
lean_dec(v_x_232_);
v___x_241_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_240_);
v___x_242_ = l_Lean_Syntax_matchesNull(v___x_240_, v___x_241_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_244_; 
lean_dec(v___x_240_);
v___x_243_ = lean_box(0);
v___x_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_244_, 0, v___x_243_);
lean_ctor_set(v___x_244_, 1, v_a_234_);
return v___x_244_;
}
else
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_245_ = lean_unsigned_to_nat(0u);
v___x_246_ = l_Lean_Syntax_getArg(v___x_240_, v___x_245_);
lean_dec(v___x_240_);
v___x_247_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__24));
lean_inc(v___x_246_);
v___x_248_ = l_Lean_Syntax_isOfKind(v___x_246_, v___x_247_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; lean_object* v___x_250_; 
lean_dec(v___x_246_);
v___x_249_ = lean_box(0);
v___x_250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_250_, 0, v___x_249_);
lean_ctor_set(v___x_250_, 1, v_a_234_);
return v___x_250_;
}
else
{
lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_251_ = l_Lean_Syntax_getArg(v___x_246_, v___x_239_);
lean_dec(v___x_246_);
v___x_252_ = l_Lean_Syntax_getArgs(v___x_251_);
lean_dec(v___x_251_);
v___x_253_ = 0;
v___x_254_ = l_Lean_SourceInfo_fromRef(v_a_233_, v___x_253_);
v___x_255_ = ((lean_object*)(l_Vector_term_x23v_x5b___x2c_x5d___closed__2));
v___x_256_ = ((lean_object*)(l_Vector_term_x23v_x5b___x2c_x5d___closed__5));
lean_inc_n(v___x_254_, 3);
v___x_257_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_254_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
v___x_258_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__14));
v___x_259_ = lean_obj_once(&l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26, &l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26_once, _init_l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__26);
v___x_260_ = l_Array_append___redArg(v___x_259_, v___x_252_);
lean_dec_ref(v___x_252_);
v___x_261_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_261_, 0, v___x_254_);
lean_ctor_set(v___x_261_, 1, v___x_258_);
lean_ctor_set(v___x_261_, 2, v___x_260_);
v___x_262_ = ((lean_object*)(l_Vector_term_x23v_x5b___x2c_x5d___closed__18));
v___x_263_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_263_, 0, v___x_254_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
v___x_264_ = l_Lean_Syntax_node3(v___x_254_, v___x_255_, v___x_257_, v___x_261_, v___x_263_);
v___x_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
lean_ctor_set(v___x_265_, 1, v_a_234_);
return v___x_265_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_unexpandMk___boxed(lean_object* v_x_266_, lean_object* v_a_267_, lean_object* v_a_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Vector_unexpandMk(v_x_266_, v_a_267_, v_a_268_);
lean_dec(v_a_267_);
return v_res_269_;
}
}
static lean_object* _init_l_Vector_Vector_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_275_ = ((lean_object*)(l_Vector_term_x23v_x5b___x2c_x5d___closed__5));
v___x_276_ = lean_string_length(v___x_275_);
return v___x_276_;
}
}
static lean_object* _init_l_Vector_Vector_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_277_ = lean_obj_once(&l_Vector_Vector_repr___redArg___closed__2, &l_Vector_Vector_repr___redArg___closed__2_once, _init_l_Vector_Vector_repr___redArg___closed__2);
v___x_278_ = lean_nat_to_int(v___x_277_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_Vector_Vector_repr___redArg(lean_object* v_inst_286_, lean_object* v_n_287_, lean_object* v_xs_288_){
_start:
{
lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_289_ = lean_unsigned_to_nat(0u);
v___x_290_ = lean_nat_dec_eq(v_n_287_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v_x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; 
v_x_291_ = lean_alloc_closure((void*)(l_repr), 3, 2);
lean_closure_set(v_x_291_, 0, lean_box(0));
lean_closure_set(v_x_291_, 1, v_inst_286_);
v___x_292_ = lean_array_to_list(v_xs_288_);
v___x_293_ = ((lean_object*)(l_Vector_Vector_repr___redArg___closed__1));
v___x_294_ = l_Std_Format_joinSep___redArg(v_x_291_, v___x_292_, v___x_293_);
v___x_295_ = lean_obj_once(&l_Vector_Vector_repr___redArg___closed__3, &l_Vector_Vector_repr___redArg___closed__3_once, _init_l_Vector_Vector_repr___redArg___closed__3);
v___x_296_ = ((lean_object*)(l_Vector_Vector_repr___redArg___closed__4));
v___x_297_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
lean_ctor_set(v___x_297_, 1, v___x_294_);
v___x_298_ = ((lean_object*)(l_Vector_Vector_repr___redArg___closed__5));
v___x_299_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_297_);
lean_ctor_set(v___x_299_, 1, v___x_298_);
v___x_300_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_300_, 0, v___x_295_);
lean_ctor_set(v___x_300_, 1, v___x_299_);
v___x_301_ = l_Std_Format_fill(v___x_300_);
return v___x_301_;
}
else
{
lean_object* v___x_302_; 
lean_dec_ref(v_xs_288_);
lean_dec_ref(v_inst_286_);
v___x_302_ = ((lean_object*)(l_Vector_Vector_repr___redArg___closed__7));
return v___x_302_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_Vector_repr___redArg___boxed(lean_object* v_inst_303_, lean_object* v_n_304_, lean_object* v_xs_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Vector_Vector_repr___redArg(v_inst_303_, v_n_304_, v_xs_305_);
lean_dec(v_n_304_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_Vector_Vector_repr(lean_object* v_00_u03b1_307_, lean_object* v_inst_308_, lean_object* v_n_309_, lean_object* v_xs_310_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l_Vector_Vector_repr___redArg(v_inst_308_, v_n_309_, v_xs_310_);
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l_Vector_Vector_repr___boxed(lean_object* v_00_u03b1_312_, lean_object* v_inst_313_, lean_object* v_n_314_, lean_object* v_xs_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l_Vector_Vector_repr(v_00_u03b1_312_, v_inst_313_, v_n_314_, v_xs_315_);
lean_dec(v_n_314_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Vector_Vector_instRepr___redArg___lam__0(lean_object* v_inst_317_, lean_object* v_n_318_, lean_object* v_xs_319_, lean_object* v_x_320_){
_start:
{
lean_object* v___x_321_; 
v___x_321_ = l_Vector_Vector_repr___redArg(v_inst_317_, v_n_318_, v_xs_319_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Vector_Vector_instRepr___redArg___lam__0___boxed(lean_object* v_inst_322_, lean_object* v_n_323_, lean_object* v_xs_324_, lean_object* v_x_325_){
_start:
{
lean_object* v_res_326_; 
v_res_326_ = l_Vector_Vector_instRepr___redArg___lam__0(v_inst_322_, v_n_323_, v_xs_324_, v_x_325_);
lean_dec(v_x_325_);
lean_dec(v_n_323_);
return v_res_326_;
}
}
LEAN_EXPORT lean_object* l_Vector_Vector_instRepr___redArg(lean_object* v_inst_327_, lean_object* v_n_328_){
_start:
{
lean_object* v___f_329_; 
v___f_329_ = lean_alloc_closure((void*)(l_Vector_Vector_instRepr___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_329_, 0, v_inst_327_);
lean_closure_set(v___f_329_, 1, v_n_328_);
return v___f_329_;
}
}
LEAN_EXPORT lean_object* l_Vector_Vector_instRepr(lean_object* v_00_u03b1_330_, lean_object* v_inst_331_, lean_object* v_n_332_){
_start:
{
lean_object* v___f_333_; 
v___f_333_ = lean_alloc_closure((void*)(l_Vector_Vector_instRepr___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_333_, 0, v_inst_331_);
lean_closure_set(v___f_333_, 1, v_n_332_);
return v___f_333_;
}
}
LEAN_EXPORT lean_object* l_Vector_toList___redArg(lean_object* v_xs_334_){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = lean_array_to_list(v_xs_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Vector_toList(lean_object* v_00_u03b1_336_, lean_object* v_n_337_, lean_object* v_xs_338_){
_start:
{
lean_object* v___x_339_; 
v___x_339_ = lean_array_to_list(v_xs_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Vector_toList___boxed(lean_object* v_00_u03b1_340_, lean_object* v_n_341_, lean_object* v_xs_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_Vector_toList(v_00_u03b1_340_, v_n_341_, v_xs_342_);
lean_dec(v_n_341_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_Vector_elimAsArray___redArg(lean_object* v_mk_344_, lean_object* v_x_345_){
_start:
{
lean_object* v___x_346_; 
v___x_346_ = lean_apply_2(v_mk_344_, v_x_345_, lean_box(0));
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l_Vector_elimAsArray(lean_object* v_00_u03b1_347_, lean_object* v_n_348_, lean_object* v_motive_349_, lean_object* v_mk_350_, lean_object* v_x_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = lean_apply_2(v_mk_350_, v_x_351_, lean_box(0));
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Vector_elimAsArray___boxed(lean_object* v_00_u03b1_353_, lean_object* v_n_354_, lean_object* v_motive_355_, lean_object* v_mk_356_, lean_object* v_x_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Vector_elimAsArray(v_00_u03b1_353_, v_n_354_, v_motive_355_, v_mk_356_, v_x_357_);
lean_dec(v_n_354_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Vector_elimAsList___redArg(lean_object* v_mk_359_, lean_object* v_x_360_){
_start:
{
lean_object* v_toList_361_; lean_object* v___x_362_; 
v_toList_361_ = lean_array_to_list(v_x_360_);
v___x_362_ = lean_apply_2(v_mk_359_, v_toList_361_, lean_box(0));
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Vector_elimAsList(lean_object* v_00_u03b1_363_, lean_object* v_n_364_, lean_object* v_motive_365_, lean_object* v_mk_366_, lean_object* v_x_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l_Vector_elimAsList___redArg(v_mk_366_, v_x_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Vector_elimAsList___boxed(lean_object* v_00_u03b1_369_, lean_object* v_n_370_, lean_object* v_motive_371_, lean_object* v_mk_372_, lean_object* v_x_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Vector_elimAsList(v_00_u03b1_369_, v_n_370_, v_motive_371_, v_mk_372_, v_x_373_);
lean_dec(v_n_370_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Vector_emptyWithCapacity___redArg(lean_object* v_capacity_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = lean_mk_empty_array_with_capacity(v_capacity_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Vector_emptyWithCapacity___redArg___boxed(lean_object* v_capacity_377_){
_start:
{
lean_object* v_res_378_; 
v_res_378_ = l_Vector_emptyWithCapacity___redArg(v_capacity_377_);
lean_dec(v_capacity_377_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Vector_emptyWithCapacity(lean_object* v_00_u03b1_379_, lean_object* v_capacity_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = lean_mk_empty_array_with_capacity(v_capacity_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Vector_emptyWithCapacity___boxed(lean_object* v_00_u03b1_382_, lean_object* v_capacity_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l_Vector_emptyWithCapacity(v_00_u03b1_382_, v_capacity_383_);
lean_dec(v_capacity_383_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Vector_replicate___redArg(lean_object* v_n_385_, lean_object* v_v_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = lean_mk_array(v_n_385_, v_v_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Vector_replicate(lean_object* v_00_u03b1_388_, lean_object* v_n_389_, lean_object* v_v_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = lean_mk_array(v_n_389_, v_v_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Vector_singleton___redArg(lean_object* v_v_392_){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_393_ = lean_unsigned_to_nat(1u);
v___x_394_ = lean_mk_empty_array_with_capacity(v___x_393_);
v___x_395_ = lean_array_push(v___x_394_, v_v_392_);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l_Vector_singleton(lean_object* v_00_u03b1_396_, lean_object* v_v_397_){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = lean_unsigned_to_nat(1u);
v___x_399_ = lean_mk_empty_array_with_capacity(v___x_398_);
v___x_400_ = lean_array_push(v___x_399_, v_v_397_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Vector_instInhabited___redArg(lean_object* v_n_401_, lean_object* v_inst_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = lean_mk_array(v_n_401_, v_inst_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_Vector_instInhabited(lean_object* v_00_u03b1_404_, lean_object* v_n_405_, lean_object* v_inst_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = lean_mk_array(v_n_405_, v_inst_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Vector_get___redArg(lean_object* v_xs_408_, lean_object* v_i_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = lean_array_fget_borrowed(v_xs_408_, v_i_409_);
lean_inc(v___x_410_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Vector_get___redArg___boxed(lean_object* v_xs_411_, lean_object* v_i_412_){
_start:
{
lean_object* v_res_413_; 
v_res_413_ = l_Vector_get___redArg(v_xs_411_, v_i_412_);
lean_dec(v_i_412_);
lean_dec_ref(v_xs_411_);
return v_res_413_;
}
}
LEAN_EXPORT lean_object* l_Vector_get(lean_object* v_00_u03b1_414_, lean_object* v_n_415_, lean_object* v_xs_416_, lean_object* v_i_417_){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = lean_array_fget_borrowed(v_xs_416_, v_i_417_);
lean_inc(v___x_418_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Vector_get___boxed(lean_object* v_00_u03b1_419_, lean_object* v_n_420_, lean_object* v_xs_421_, lean_object* v_i_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l_Vector_get(v_00_u03b1_419_, v_n_420_, v_xs_421_, v_i_422_);
lean_dec(v_i_422_);
lean_dec_ref(v_xs_421_);
lean_dec(v_n_420_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l_Vector_uget___redArg(lean_object* v_xs_424_, size_t v_i_425_){
_start:
{
lean_object* v___x_426_; 
v___x_426_ = lean_array_uget_borrowed(v_xs_424_, v_i_425_);
lean_inc(v___x_426_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Vector_uget___redArg___boxed(lean_object* v_xs_427_, lean_object* v_i_428_){
_start:
{
size_t v_i_boxed_429_; lean_object* v_res_430_; 
v_i_boxed_429_ = lean_unbox_usize(v_i_428_);
lean_dec(v_i_428_);
v_res_430_ = l_Vector_uget___redArg(v_xs_427_, v_i_boxed_429_);
lean_dec_ref(v_xs_427_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l_Vector_uget(lean_object* v_00_u03b1_431_, lean_object* v_n_432_, lean_object* v_xs_433_, size_t v_i_434_, lean_object* v_h_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = lean_array_uget_borrowed(v_xs_433_, v_i_434_);
lean_inc(v___x_436_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Vector_uget___boxed(lean_object* v_00_u03b1_437_, lean_object* v_n_438_, lean_object* v_xs_439_, lean_object* v_i_440_, lean_object* v_h_441_){
_start:
{
size_t v_i_boxed_442_; lean_object* v_res_443_; 
v_i_boxed_442_ = lean_unbox_usize(v_i_440_);
lean_dec(v_i_440_);
v_res_443_ = l_Vector_uget(v_00_u03b1_437_, v_n_438_, v_xs_439_, v_i_boxed_442_, v_h_441_);
lean_dec_ref(v_xs_439_);
lean_dec(v_n_438_);
return v_res_443_;
}
}
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___redArg___lam__0(lean_object* v_xs_444_, lean_object* v_i_445_, lean_object* v_h_446_){
_start:
{
lean_object* v___x_447_; 
v___x_447_ = lean_array_fget_borrowed(v_xs_444_, v_i_445_);
lean_inc(v___x_447_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___redArg___lam__0___boxed(lean_object* v_xs_448_, lean_object* v_i_449_, lean_object* v_h_450_){
_start:
{
lean_object* v_res_451_; 
v_res_451_ = l_Vector_instGetElemNatLt___redArg___lam__0(v_xs_448_, v_i_449_, v_h_450_);
lean_dec(v_i_449_);
lean_dec_ref(v_xs_448_);
return v_res_451_;
}
}
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___redArg(){
_start:
{
lean_object* v___f_454_; 
v___f_454_ = ((lean_object*)(l_Vector_instGetElemNatLt___redArg___closed__0));
return v___f_454_;
}
}
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___redArg___boxed(lean_object* v___dummy_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Vector_instGetElemNatLt___redArg();
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt(lean_object* v_00_u03b1_457_, lean_object* v_n_458_){
_start:
{
lean_object* v___f_459_; 
v___f_459_ = ((lean_object*)(l_Vector_instGetElemNatLt___redArg___closed__0));
return v___f_459_;
}
}
LEAN_EXPORT lean_object* l_Vector_instGetElemNatLt___boxed(lean_object* v_00_u03b1_460_, lean_object* v_n_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l_Vector_instGetElemNatLt(v_00_u03b1_460_, v_n_461_);
lean_dec(v_n_461_);
return v_res_462_;
}
}
LEAN_EXPORT uint8_t l_Vector_contains___redArg(lean_object* v_inst_463_, lean_object* v_xs_464_, lean_object* v_a_465_){
_start:
{
uint8_t v___x_466_; 
v___x_466_ = l_Array_contains___redArg(v_inst_463_, v_xs_464_, v_a_465_);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l_Vector_contains___redArg___boxed(lean_object* v_inst_467_, lean_object* v_xs_468_, lean_object* v_a_469_){
_start:
{
uint8_t v_res_470_; lean_object* v_r_471_; 
v_res_470_ = l_Vector_contains___redArg(v_inst_467_, v_xs_468_, v_a_469_);
v_r_471_ = lean_box(v_res_470_);
return v_r_471_;
}
}
LEAN_EXPORT uint8_t l_Vector_contains(lean_object* v_00_u03b1_472_, lean_object* v_n_473_, lean_object* v_inst_474_, lean_object* v_xs_475_, lean_object* v_a_476_){
_start:
{
uint8_t v___x_477_; 
v___x_477_ = l_Array_contains___redArg(v_inst_474_, v_xs_475_, v_a_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Vector_contains___boxed(lean_object* v_00_u03b1_478_, lean_object* v_n_479_, lean_object* v_inst_480_, lean_object* v_xs_481_, lean_object* v_a_482_){
_start:
{
uint8_t v_res_483_; lean_object* v_r_484_; 
v_res_483_ = l_Vector_contains(v_00_u03b1_478_, v_n_479_, v_inst_480_, v_xs_481_, v_a_482_);
lean_dec(v_n_479_);
v_r_484_ = lean_box(v_res_483_);
return v_r_484_;
}
}
LEAN_EXPORT lean_object* l_Vector_instMembership___redArg(){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = lean_box(0);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Vector_instMembership___redArg___boxed(lean_object* v___dummy_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_Vector_instMembership___redArg();
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Vector_instMembership(lean_object* v_00_u03b1_489_, lean_object* v_n_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = lean_box(0);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_Vector_instMembership___boxed(lean_object* v_00_u03b1_492_, lean_object* v_n_493_){
_start:
{
lean_object* v_res_494_; 
v_res_494_ = l_Vector_instMembership(v_00_u03b1_492_, v_n_493_);
lean_dec(v_n_493_);
return v_res_494_;
}
}
LEAN_EXPORT lean_object* l_Vector_getD___redArg(lean_object* v_xs_495_, lean_object* v_i_496_, lean_object* v_default_497_){
_start:
{
lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_498_ = lean_array_get_size(v_xs_495_);
v___x_499_ = lean_nat_dec_lt(v_i_496_, v___x_498_);
if (v___x_499_ == 0)
{
lean_inc(v_default_497_);
return v_default_497_;
}
else
{
lean_object* v___x_500_; 
v___x_500_ = lean_array_fget_borrowed(v_xs_495_, v_i_496_);
lean_inc(v___x_500_);
return v___x_500_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_getD___redArg___boxed(lean_object* v_xs_501_, lean_object* v_i_502_, lean_object* v_default_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l_Vector_getD___redArg(v_xs_501_, v_i_502_, v_default_503_);
lean_dec(v_default_503_);
lean_dec(v_i_502_);
lean_dec_ref(v_xs_501_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Vector_getD(lean_object* v_00_u03b1_505_, lean_object* v_n_506_, lean_object* v_xs_507_, lean_object* v_i_508_, lean_object* v_default_509_){
_start:
{
lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_510_ = lean_array_get_size(v_xs_507_);
v___x_511_ = lean_nat_dec_lt(v_i_508_, v___x_510_);
if (v___x_511_ == 0)
{
lean_inc(v_default_509_);
return v_default_509_;
}
else
{
lean_object* v___x_512_; 
v___x_512_ = lean_array_fget_borrowed(v_xs_507_, v_i_508_);
lean_inc(v___x_512_);
return v___x_512_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_getD___boxed(lean_object* v_00_u03b1_513_, lean_object* v_n_514_, lean_object* v_xs_515_, lean_object* v_i_516_, lean_object* v_default_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_Vector_getD(v_00_u03b1_513_, v_n_514_, v_xs_515_, v_i_516_, v_default_517_);
lean_dec(v_default_517_);
lean_dec(v_i_516_);
lean_dec_ref(v_xs_515_);
lean_dec(v_n_514_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_Vector_back_x21___redArg(lean_object* v_inst_519_, lean_object* v_xs_520_){
_start:
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_521_ = lean_array_get_size(v_xs_520_);
v___x_522_ = lean_unsigned_to_nat(1u);
v___x_523_ = lean_nat_sub(v___x_521_, v___x_522_);
v___x_524_ = lean_array_get_borrowed(v_inst_519_, v_xs_520_, v___x_523_);
lean_dec(v___x_523_);
lean_inc(v___x_524_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Vector_back_x21___redArg___boxed(lean_object* v_inst_525_, lean_object* v_xs_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_Vector_back_x21___redArg(v_inst_525_, v_xs_526_);
lean_dec_ref(v_xs_526_);
lean_dec(v_inst_525_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Vector_back_x21(lean_object* v_00_u03b1_528_, lean_object* v_n_529_, lean_object* v_inst_530_, lean_object* v_xs_531_){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_532_ = lean_array_get_size(v_xs_531_);
v___x_533_ = lean_unsigned_to_nat(1u);
v___x_534_ = lean_nat_sub(v___x_532_, v___x_533_);
v___x_535_ = lean_array_get_borrowed(v_inst_530_, v_xs_531_, v___x_534_);
lean_dec(v___x_534_);
lean_inc(v___x_535_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Vector_back_x21___boxed(lean_object* v_00_u03b1_536_, lean_object* v_n_537_, lean_object* v_inst_538_, lean_object* v_xs_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Vector_back_x21(v_00_u03b1_536_, v_n_537_, v_inst_538_, v_xs_539_);
lean_dec_ref(v_xs_539_);
lean_dec(v_inst_538_);
lean_dec(v_n_537_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Vector_back_x3f___redArg(lean_object* v_xs_541_){
_start:
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; uint8_t v___x_545_; 
v___x_542_ = lean_array_get_size(v_xs_541_);
v___x_543_ = lean_unsigned_to_nat(1u);
v___x_544_ = lean_nat_sub(v___x_542_, v___x_543_);
v___x_545_ = lean_nat_dec_lt(v___x_544_, v___x_542_);
if (v___x_545_ == 0)
{
lean_object* v___x_546_; 
lean_dec(v___x_544_);
v___x_546_ = lean_box(0);
return v___x_546_;
}
else
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = lean_array_fget_borrowed(v_xs_541_, v___x_544_);
lean_dec(v___x_544_);
lean_inc(v___x_547_);
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
return v___x_548_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_back_x3f___redArg___boxed(lean_object* v_xs_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l_Vector_back_x3f___redArg(v_xs_549_);
lean_dec_ref(v_xs_549_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l_Vector_back_x3f(lean_object* v_00_u03b1_551_, lean_object* v_n_552_, lean_object* v_xs_553_){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_554_ = lean_array_get_size(v_xs_553_);
v___x_555_ = lean_unsigned_to_nat(1u);
v___x_556_ = lean_nat_sub(v___x_554_, v___x_555_);
v___x_557_ = lean_nat_dec_lt(v___x_556_, v___x_554_);
if (v___x_557_ == 0)
{
lean_object* v___x_558_; 
lean_dec(v___x_556_);
v___x_558_ = lean_box(0);
return v___x_558_;
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_array_fget_borrowed(v_xs_553_, v___x_556_);
lean_dec(v___x_556_);
lean_inc(v___x_559_);
v___x_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
return v___x_560_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_back_x3f___boxed(lean_object* v_00_u03b1_561_, lean_object* v_n_562_, lean_object* v_xs_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_Vector_back_x3f(v_00_u03b1_561_, v_n_562_, v_xs_563_);
lean_dec_ref(v_xs_563_);
lean_dec(v_n_562_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_Vector_back___redArg(lean_object* v_n_565_, lean_object* v_xs_566_){
_start:
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_567_ = lean_unsigned_to_nat(1u);
v___x_568_ = lean_nat_sub(v_n_565_, v___x_567_);
v___x_569_ = lean_array_fget_borrowed(v_xs_566_, v___x_568_);
lean_dec(v___x_568_);
lean_inc(v___x_569_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_Vector_back___redArg___boxed(lean_object* v_n_570_, lean_object* v_xs_571_){
_start:
{
lean_object* v_res_572_; 
v_res_572_ = l_Vector_back___redArg(v_n_570_, v_xs_571_);
lean_dec_ref(v_xs_571_);
lean_dec(v_n_570_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l_Vector_back(lean_object* v_n_573_, lean_object* v_00_u03b1_574_, lean_object* v_inst_575_, lean_object* v_xs_576_){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_577_ = lean_unsigned_to_nat(1u);
v___x_578_ = lean_nat_sub(v_n_573_, v___x_577_);
v___x_579_ = lean_array_fget_borrowed(v_xs_576_, v___x_578_);
lean_dec(v___x_578_);
lean_inc(v___x_579_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_Vector_back___boxed(lean_object* v_n_580_, lean_object* v_00_u03b1_581_, lean_object* v_inst_582_, lean_object* v_xs_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_Vector_back(v_n_580_, v_00_u03b1_581_, v_inst_582_, v_xs_583_);
lean_dec_ref(v_xs_583_);
lean_dec(v_n_580_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l_Vector_head___redArg(lean_object* v_xs_585_){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_586_ = lean_unsigned_to_nat(0u);
v___x_587_ = lean_array_fget_borrowed(v_xs_585_, v___x_586_);
lean_inc(v___x_587_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Vector_head___redArg___boxed(lean_object* v_xs_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_Vector_head___redArg(v_xs_588_);
lean_dec_ref(v_xs_588_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_Vector_head(lean_object* v_n_590_, lean_object* v_00_u03b1_591_, lean_object* v_inst_592_, lean_object* v_xs_593_){
_start:
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = lean_unsigned_to_nat(0u);
v___x_595_ = lean_array_fget_borrowed(v_xs_593_, v___x_594_);
lean_inc(v___x_595_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Vector_head___boxed(lean_object* v_n_596_, lean_object* v_00_u03b1_597_, lean_object* v_inst_598_, lean_object* v_xs_599_){
_start:
{
lean_object* v_res_600_; 
v_res_600_ = l_Vector_head(v_n_596_, v_00_u03b1_597_, v_inst_598_, v_xs_599_);
lean_dec_ref(v_xs_599_);
lean_dec(v_n_596_);
return v_res_600_;
}
}
LEAN_EXPORT lean_object* l_Vector_push___redArg(lean_object* v_xs_601_, lean_object* v_x_602_){
_start:
{
lean_object* v___x_603_; 
v___x_603_ = lean_array_push(v_xs_601_, v_x_602_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_Vector_push(lean_object* v_00_u03b1_604_, lean_object* v_n_605_, lean_object* v_xs_606_, lean_object* v_x_607_){
_start:
{
lean_object* v___x_608_; 
v___x_608_ = lean_array_push(v_xs_606_, v_x_607_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Vector_push___boxed(lean_object* v_00_u03b1_609_, lean_object* v_n_610_, lean_object* v_xs_611_, lean_object* v_x_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l_Vector_push(v_00_u03b1_609_, v_n_610_, v_xs_611_, v_x_612_);
lean_dec(v_n_610_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_Vector_pop___redArg(lean_object* v_xs_614_){
_start:
{
lean_object* v___x_615_; 
v___x_615_ = lean_array_pop(v_xs_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Vector_pop(lean_object* v_00_u03b1_616_, lean_object* v_n_617_, lean_object* v_xs_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = lean_array_pop(v_xs_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Vector_pop___boxed(lean_object* v_00_u03b1_620_, lean_object* v_n_621_, lean_object* v_xs_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Vector_pop(v_00_u03b1_620_, v_n_621_, v_xs_622_);
lean_dec(v_n_621_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Vector_markLinear___redArg(lean_object* v_xs_624_){
_start:
{
lean_object* v___x_625_; 
v___x_625_ = lean_array_mark_linear(v_xs_624_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Vector_markLinear(lean_object* v_00_u03b1_626_, lean_object* v_n_627_, lean_object* v_xs_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = lean_array_mark_linear(v_xs_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Vector_markLinear___boxed(lean_object* v_00_u03b1_630_, lean_object* v_n_631_, lean_object* v_xs_632_){
_start:
{
lean_object* v_res_633_; 
v_res_633_ = l_Vector_markLinear(v_00_u03b1_630_, v_n_631_, v_xs_632_);
lean_dec(v_n_631_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l_Vector_propagateMark___redArg(lean_object* v_xs_634_, lean_object* v_ys_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = lean_array_propagate_mark(v_xs_634_, v_ys_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Vector_propagateMark___redArg___boxed(lean_object* v_xs_637_, lean_object* v_ys_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l_Vector_propagateMark___redArg(v_xs_637_, v_ys_638_);
lean_dec_ref(v_xs_637_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_Vector_propagateMark(lean_object* v_n_640_, lean_object* v_m_641_, lean_object* v_00_u03b1_642_, lean_object* v_00_u03b2_643_, lean_object* v_xs_644_, lean_object* v_ys_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = lean_array_propagate_mark(v_xs_644_, v_ys_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Vector_propagateMark___boxed(lean_object* v_n_647_, lean_object* v_m_648_, lean_object* v_00_u03b1_649_, lean_object* v_00_u03b2_650_, lean_object* v_xs_651_, lean_object* v_ys_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_Vector_propagateMark(v_n_647_, v_m_648_, v_00_u03b1_649_, v_00_u03b2_650_, v_xs_651_, v_ys_652_);
lean_dec_ref(v_xs_651_);
lean_dec(v_m_648_);
lean_dec(v_n_647_);
return v_res_653_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__9(void){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = ((lean_object*)(l_Vector_set___auto__1___closed__8));
v___x_674_ = l_Lean_mkAtom(v___x_673_);
return v___x_674_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__10(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v___x_675_ = lean_obj_once(&l_Vector_set___auto__1___closed__9, &l_Vector_set___auto__1___closed__9_once, _init_l_Vector_set___auto__1___closed__9);
v___x_676_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_677_ = lean_array_push(v___x_676_, v___x_675_);
return v___x_677_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__11(void){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_678_ = lean_obj_once(&l_Vector_set___auto__1___closed__10, &l_Vector_set___auto__1___closed__10_once, _init_l_Vector_set___auto__1___closed__10);
v___x_679_ = ((lean_object*)(l_Vector_set___auto__1___closed__7));
v___x_680_ = lean_box(2);
v___x_681_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
lean_ctor_set(v___x_681_, 1, v___x_679_);
lean_ctor_set(v___x_681_, 2, v___x_678_);
return v___x_681_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__12(void){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_682_ = lean_obj_once(&l_Vector_set___auto__1___closed__11, &l_Vector_set___auto__1___closed__11_once, _init_l_Vector_set___auto__1___closed__11);
v___x_683_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_684_ = lean_array_push(v___x_683_, v___x_682_);
return v___x_684_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__13(void){
_start:
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; 
v___x_685_ = lean_obj_once(&l_Vector_set___auto__1___closed__12, &l_Vector_set___auto__1___closed__12_once, _init_l_Vector_set___auto__1___closed__12);
v___x_686_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__14));
v___x_687_ = lean_box(2);
v___x_688_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_688_, 0, v___x_687_);
lean_ctor_set(v___x_688_, 1, v___x_686_);
lean_ctor_set(v___x_688_, 2, v___x_685_);
return v___x_688_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__14(void){
_start:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_689_ = lean_obj_once(&l_Vector_set___auto__1___closed__13, &l_Vector_set___auto__1___closed__13_once, _init_l_Vector_set___auto__1___closed__13);
v___x_690_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_691_ = lean_array_push(v___x_690_, v___x_689_);
return v___x_691_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__15(void){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v___x_692_ = lean_obj_once(&l_Vector_set___auto__1___closed__14, &l_Vector_set___auto__1___closed__14_once, _init_l_Vector_set___auto__1___closed__14);
v___x_693_ = ((lean_object*)(l_Vector_set___auto__1___closed__5));
v___x_694_ = lean_box(2);
v___x_695_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_695_, 0, v___x_694_);
lean_ctor_set(v___x_695_, 1, v___x_693_);
lean_ctor_set(v___x_695_, 2, v___x_692_);
return v___x_695_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__16(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_696_ = lean_obj_once(&l_Vector_set___auto__1___closed__15, &l_Vector_set___auto__1___closed__15_once, _init_l_Vector_set___auto__1___closed__15);
v___x_697_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_698_ = lean_array_push(v___x_697_, v___x_696_);
return v___x_698_;
}
}
static lean_object* _init_l_Vector_set___auto__1___closed__17(void){
_start:
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_699_ = lean_obj_once(&l_Vector_set___auto__1___closed__16, &l_Vector_set___auto__1___closed__16_once, _init_l_Vector_set___auto__1___closed__16);
v___x_700_ = ((lean_object*)(l_Vector_set___auto__1___closed__2));
v___x_701_ = lean_box(2);
v___x_702_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_702_, 0, v___x_701_);
lean_ctor_set(v___x_702_, 1, v___x_700_);
lean_ctor_set(v___x_702_, 2, v___x_699_);
return v___x_702_;
}
}
static lean_object* _init_l_Vector_set___auto__1(void){
_start:
{
lean_object* v___x_703_; 
v___x_703_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Vector_set___redArg(lean_object* v_xs_704_, lean_object* v_i_705_, lean_object* v_x_706_){
_start:
{
lean_object* v___x_707_; 
v___x_707_ = lean_array_fset(v_xs_704_, v_i_705_, v_x_706_);
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l_Vector_set___redArg___boxed(lean_object* v_xs_708_, lean_object* v_i_709_, lean_object* v_x_710_){
_start:
{
lean_object* v_res_711_; 
v_res_711_ = l_Vector_set___redArg(v_xs_708_, v_i_709_, v_x_710_);
lean_dec(v_i_709_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l_Vector_set(lean_object* v_00_u03b1_712_, lean_object* v_n_713_, lean_object* v_xs_714_, lean_object* v_i_715_, lean_object* v_x_716_, lean_object* v_h_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = lean_array_fset(v_xs_714_, v_i_715_, v_x_716_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Vector_set___boxed(lean_object* v_00_u03b1_719_, lean_object* v_n_720_, lean_object* v_xs_721_, lean_object* v_i_722_, lean_object* v_x_723_, lean_object* v_h_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l_Vector_set(v_00_u03b1_719_, v_n_720_, v_xs_721_, v_i_722_, v_x_723_, v_h_724_);
lean_dec(v_i_722_);
lean_dec(v_n_720_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_Vector_modify___redArg(lean_object* v_xs_726_, lean_object* v_i_727_, lean_object* v_f_728_){
_start:
{
lean_object* v___x_729_; uint8_t v___x_730_; 
v___x_729_ = lean_array_get_size(v_xs_726_);
v___x_730_ = lean_nat_dec_lt(v_i_727_, v___x_729_);
if (v___x_730_ == 0)
{
lean_dec(v_f_728_);
return v_xs_726_;
}
else
{
lean_object* v_xs_731_; lean_object* v_v_732_; lean_object* v___x_733_; lean_object* v_xs_x27_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v_xs_731_ = lean_ensure_exclusive_array(v_xs_726_);
v_v_732_ = lean_array_fget_borrowed(v_xs_731_, v_i_727_);
v___x_733_ = lean_box(0);
v_xs_x27_734_ = lean_array_fset_exclusive_no_dec(v_xs_731_, v_i_727_, v___x_733_);
v___x_735_ = lean_apply_1(v_f_728_, v_v_732_);
v___x_736_ = lean_array_fset(v_xs_x27_734_, v_i_727_, v___x_735_);
return v___x_736_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_modify___redArg___boxed(lean_object* v_xs_737_, lean_object* v_i_738_, lean_object* v_f_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_Vector_modify___redArg(v_xs_737_, v_i_738_, v_f_739_);
lean_dec(v_i_738_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Vector_modify(lean_object* v_00_u03b1_741_, lean_object* v_n_742_, lean_object* v_xs_743_, lean_object* v_i_744_, lean_object* v_f_745_){
_start:
{
lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_746_ = lean_array_get_size(v_xs_743_);
v___x_747_ = lean_nat_dec_lt(v_i_744_, v___x_746_);
if (v___x_747_ == 0)
{
lean_dec(v_f_745_);
return v_xs_743_;
}
else
{
lean_object* v_xs_748_; lean_object* v_v_749_; lean_object* v___x_750_; lean_object* v_xs_x27_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v_xs_748_ = lean_ensure_exclusive_array(v_xs_743_);
v_v_749_ = lean_array_fget_borrowed(v_xs_748_, v_i_744_);
v___x_750_ = lean_box(0);
v_xs_x27_751_ = lean_array_fset_exclusive_no_dec(v_xs_748_, v_i_744_, v___x_750_);
v___x_752_ = lean_apply_1(v_f_745_, v_v_749_);
v___x_753_ = lean_array_fset(v_xs_x27_751_, v_i_744_, v___x_752_);
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_modify___boxed(lean_object* v_00_u03b1_754_, lean_object* v_n_755_, lean_object* v_xs_756_, lean_object* v_i_757_, lean_object* v_f_758_){
_start:
{
lean_object* v_res_759_; 
v_res_759_ = l_Vector_modify(v_00_u03b1_754_, v_n_755_, v_xs_756_, v_i_757_, v_f_758_);
lean_dec(v_i_757_);
lean_dec(v_n_755_);
return v_res_759_;
}
}
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___redArg(lean_object* v_xs_760_, lean_object* v_i_761_, lean_object* v_x_762_){
_start:
{
lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_763_ = lean_array_get_size(v_xs_760_);
v___x_764_ = lean_nat_dec_lt(v_i_761_, v___x_763_);
if (v___x_764_ == 0)
{
lean_dec(v_x_762_);
return v_xs_760_;
}
else
{
lean_object* v___x_765_; 
v___x_765_ = lean_array_fset(v_xs_760_, v_i_761_, v_x_762_);
return v___x_765_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___redArg___boxed(lean_object* v_xs_766_, lean_object* v_i_767_, lean_object* v_x_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_Vector_setIfInBounds___redArg(v_xs_766_, v_i_767_, v_x_768_);
lean_dec(v_i_767_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Vector_setIfInBounds(lean_object* v_00_u03b1_770_, lean_object* v_n_771_, lean_object* v_xs_772_, lean_object* v_i_773_, lean_object* v_x_774_){
_start:
{
lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_775_ = lean_array_get_size(v_xs_772_);
v___x_776_ = lean_nat_dec_lt(v_i_773_, v___x_775_);
if (v___x_776_ == 0)
{
lean_dec(v_x_774_);
return v_xs_772_;
}
else
{
lean_object* v___x_777_; 
v___x_777_ = lean_array_fset(v_xs_772_, v_i_773_, v_x_774_);
return v___x_777_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___boxed(lean_object* v_00_u03b1_778_, lean_object* v_n_779_, lean_object* v_xs_780_, lean_object* v_i_781_, lean_object* v_x_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l_Vector_setIfInBounds(v_00_u03b1_778_, v_n_779_, v_xs_780_, v_i_781_, v_x_782_);
lean_dec(v_i_781_);
lean_dec(v_n_779_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Vector_set_x21___redArg(lean_object* v_xs_784_, lean_object* v_i_785_, lean_object* v_x_786_){
_start:
{
lean_object* v___x_787_; 
v___x_787_ = lean_array_set(v_xs_784_, v_i_785_, v_x_786_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Vector_set_x21___redArg___boxed(lean_object* v_xs_788_, lean_object* v_i_789_, lean_object* v_x_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_Vector_set_x21___redArg(v_xs_788_, v_i_789_, v_x_790_);
lean_dec(v_i_789_);
return v_res_791_;
}
}
LEAN_EXPORT lean_object* l_Vector_set_x21(lean_object* v_00_u03b1_792_, lean_object* v_n_793_, lean_object* v_xs_794_, lean_object* v_i_795_, lean_object* v_x_796_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = lean_array_set(v_xs_794_, v_i_795_, v_x_796_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Vector_set_x21___boxed(lean_object* v_00_u03b1_798_, lean_object* v_n_799_, lean_object* v_xs_800_, lean_object* v_i_801_, lean_object* v_x_802_){
_start:
{
lean_object* v_res_803_; 
v_res_803_ = l_Vector_set_x21(v_00_u03b1_798_, v_n_799_, v_xs_800_, v_i_801_, v_x_802_);
lean_dec(v_i_801_);
lean_dec(v_n_799_);
return v_res_803_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldlM___redArg(lean_object* v_inst_804_, lean_object* v_f_805_, lean_object* v_b_806_, lean_object* v_xs_807_){
_start:
{
lean_object* v_toApplicative_808_; lean_object* v_toPure_809_; lean_object* v___x_810_; lean_object* v___x_811_; uint8_t v___x_812_; 
v_toApplicative_808_ = lean_ctor_get(v_inst_804_, 0);
v_toPure_809_ = lean_ctor_get(v_toApplicative_808_, 1);
v___x_810_ = lean_unsigned_to_nat(0u);
v___x_811_ = lean_array_get_size(v_xs_807_);
v___x_812_ = lean_nat_dec_lt(v___x_810_, v___x_811_);
if (v___x_812_ == 0)
{
lean_object* v___x_813_; 
lean_inc(v_toPure_809_);
lean_dec_ref(v_xs_807_);
lean_dec(v_f_805_);
lean_dec_ref(v_inst_804_);
v___x_813_ = lean_apply_2(v_toPure_809_, lean_box(0), v_b_806_);
return v___x_813_;
}
else
{
size_t v___x_814_; size_t v___x_815_; lean_object* v___x_816_; 
v___x_814_ = ((size_t)0ULL);
v___x_815_ = lean_usize_of_nat(v___x_811_);
v___x_816_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_804_, v_f_805_, v_xs_807_, v___x_814_, v___x_815_, v_b_806_);
return v___x_816_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldlM(lean_object* v_m_817_, lean_object* v_00_u03b2_818_, lean_object* v_00_u03b1_819_, lean_object* v_n_820_, lean_object* v_inst_821_, lean_object* v_f_822_, lean_object* v_b_823_, lean_object* v_xs_824_){
_start:
{
lean_object* v_toApplicative_825_; lean_object* v_toPure_826_; lean_object* v___x_827_; lean_object* v___x_828_; uint8_t v___x_829_; 
v_toApplicative_825_ = lean_ctor_get(v_inst_821_, 0);
v_toPure_826_ = lean_ctor_get(v_toApplicative_825_, 1);
v___x_827_ = lean_unsigned_to_nat(0u);
v___x_828_ = lean_array_get_size(v_xs_824_);
v___x_829_ = lean_nat_dec_lt(v___x_827_, v___x_828_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
lean_inc(v_toPure_826_);
lean_dec_ref(v_xs_824_);
lean_dec(v_f_822_);
lean_dec_ref(v_inst_821_);
v___x_830_ = lean_apply_2(v_toPure_826_, lean_box(0), v_b_823_);
return v___x_830_;
}
else
{
size_t v___x_831_; size_t v___x_832_; lean_object* v___x_833_; 
v___x_831_ = ((size_t)0ULL);
v___x_832_ = lean_usize_of_nat(v___x_828_);
v___x_833_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_821_, v_f_822_, v_xs_824_, v___x_831_, v___x_832_, v_b_823_);
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldlM___boxed(lean_object* v_m_834_, lean_object* v_00_u03b2_835_, lean_object* v_00_u03b1_836_, lean_object* v_n_837_, lean_object* v_inst_838_, lean_object* v_f_839_, lean_object* v_b_840_, lean_object* v_xs_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l_Vector_foldlM(v_m_834_, v_00_u03b2_835_, v_00_u03b1_836_, v_n_837_, v_inst_838_, v_f_839_, v_b_840_, v_xs_841_);
lean_dec(v_n_837_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldrM___redArg(lean_object* v_inst_843_, lean_object* v_f_844_, lean_object* v_b_845_, lean_object* v_xs_846_){
_start:
{
lean_object* v_toApplicative_847_; lean_object* v_toPure_848_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; 
v_toApplicative_847_ = lean_ctor_get(v_inst_843_, 0);
v_toPure_848_ = lean_ctor_get(v_toApplicative_847_, 1);
v___x_849_ = lean_array_get_size(v_xs_846_);
v___x_850_ = lean_unsigned_to_nat(0u);
v___x_851_ = lean_nat_dec_lt(v___x_850_, v___x_849_);
if (v___x_851_ == 0)
{
lean_object* v___x_852_; 
lean_inc(v_toPure_848_);
lean_dec_ref(v_xs_846_);
lean_dec(v_f_844_);
lean_dec_ref(v_inst_843_);
v___x_852_ = lean_apply_2(v_toPure_848_, lean_box(0), v_b_845_);
return v___x_852_;
}
else
{
size_t v___x_853_; size_t v___x_854_; lean_object* v___x_855_; 
v___x_853_ = lean_usize_of_nat(v___x_849_);
v___x_854_ = ((size_t)0ULL);
v___x_855_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_843_, v_f_844_, v_xs_846_, v___x_853_, v___x_854_, v_b_845_);
return v___x_855_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldrM(lean_object* v_m_856_, lean_object* v_00_u03b1_857_, lean_object* v_00_u03b2_858_, lean_object* v_n_859_, lean_object* v_inst_860_, lean_object* v_f_861_, lean_object* v_b_862_, lean_object* v_xs_863_){
_start:
{
lean_object* v_toApplicative_864_; lean_object* v_toPure_865_; lean_object* v___x_866_; lean_object* v___x_867_; uint8_t v___x_868_; 
v_toApplicative_864_ = lean_ctor_get(v_inst_860_, 0);
v_toPure_865_ = lean_ctor_get(v_toApplicative_864_, 1);
v___x_866_ = lean_array_get_size(v_xs_863_);
v___x_867_ = lean_unsigned_to_nat(0u);
v___x_868_ = lean_nat_dec_lt(v___x_867_, v___x_866_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; 
lean_inc(v_toPure_865_);
lean_dec_ref(v_xs_863_);
lean_dec(v_f_861_);
lean_dec_ref(v_inst_860_);
v___x_869_ = lean_apply_2(v_toPure_865_, lean_box(0), v_b_862_);
return v___x_869_;
}
else
{
size_t v___x_870_; size_t v___x_871_; lean_object* v___x_872_; 
v___x_870_ = lean_usize_of_nat(v___x_866_);
v___x_871_ = ((size_t)0ULL);
v___x_872_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_860_, v_f_861_, v_xs_863_, v___x_870_, v___x_871_, v_b_862_);
return v___x_872_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldrM___boxed(lean_object* v_m_873_, lean_object* v_00_u03b1_874_, lean_object* v_00_u03b2_875_, lean_object* v_n_876_, lean_object* v_inst_877_, lean_object* v_f_878_, lean_object* v_b_879_, lean_object* v_xs_880_){
_start:
{
lean_object* v_res_881_; 
v_res_881_ = l_Vector_foldrM(v_m_873_, v_00_u03b1_874_, v_00_u03b2_875_, v_n_876_, v_inst_877_, v_f_878_, v_b_879_, v_xs_880_);
lean_dec(v_n_876_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldl___redArg___lam__0(lean_object* v_f_882_, lean_object* v_x1_883_, lean_object* v_x2_884_){
_start:
{
lean_object* v___x_885_; 
v___x_885_ = lean_apply_2(v_f_882_, v_x1_883_, v_x2_884_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldl___redArg(lean_object* v_f_905_, lean_object* v_b_906_, lean_object* v_xs_907_){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v___x_911_; 
v___x_908_ = lean_unsigned_to_nat(0u);
v___x_909_ = lean_array_get_size(v_xs_907_);
v___x_910_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_911_ = lean_nat_dec_lt(v___x_908_, v___x_909_);
if (v___x_911_ == 0)
{
lean_dec_ref(v_xs_907_);
lean_dec(v_f_905_);
return v_b_906_;
}
else
{
lean_object* v___f_912_; size_t v___x_913_; size_t v___x_914_; lean_object* v___x_915_; 
v___f_912_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_912_, 0, v_f_905_);
v___x_913_ = ((size_t)0ULL);
v___x_914_ = lean_usize_of_nat(v___x_909_);
v___x_915_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_910_, v___f_912_, v_xs_907_, v___x_913_, v___x_914_, v_b_906_);
return v___x_915_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldl(lean_object* v_00_u03b2_916_, lean_object* v_00_u03b1_917_, lean_object* v_n_918_, lean_object* v_f_919_, lean_object* v_b_920_, lean_object* v_xs_921_){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_922_ = lean_unsigned_to_nat(0u);
v___x_923_ = lean_array_get_size(v_xs_921_);
v___x_924_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_925_ = lean_nat_dec_lt(v___x_922_, v___x_923_);
if (v___x_925_ == 0)
{
lean_dec_ref(v_xs_921_);
lean_dec(v_f_919_);
return v_b_920_;
}
else
{
lean_object* v___f_926_; size_t v___x_927_; size_t v___x_928_; lean_object* v___x_929_; 
v___f_926_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_926_, 0, v_f_919_);
v___x_927_ = ((size_t)0ULL);
v___x_928_ = lean_usize_of_nat(v___x_923_);
v___x_929_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_924_, v___f_926_, v_xs_921_, v___x_927_, v___x_928_, v_b_920_);
return v___x_929_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldl___boxed(lean_object* v_00_u03b2_930_, lean_object* v_00_u03b1_931_, lean_object* v_n_932_, lean_object* v_f_933_, lean_object* v_b_934_, lean_object* v_xs_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l_Vector_foldl(v_00_u03b2_930_, v_00_u03b1_931_, v_n_932_, v_f_933_, v_b_934_, v_xs_935_);
lean_dec(v_n_932_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldr___redArg(lean_object* v_f_937_, lean_object* v_b_938_, lean_object* v_xs_939_){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v___x_940_ = lean_array_get_size(v_xs_939_);
v___x_941_ = lean_unsigned_to_nat(0u);
v___x_942_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_943_ = lean_nat_dec_lt(v___x_941_, v___x_940_);
if (v___x_943_ == 0)
{
lean_dec_ref(v_xs_939_);
lean_dec(v_f_937_);
return v_b_938_;
}
else
{
lean_object* v___f_944_; size_t v___x_945_; size_t v___x_946_; lean_object* v___x_947_; 
v___f_944_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_944_, 0, v_f_937_);
v___x_945_ = lean_usize_of_nat(v___x_940_);
v___x_946_ = ((size_t)0ULL);
v___x_947_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_942_, v___f_944_, v_xs_939_, v___x_945_, v___x_946_, v_b_938_);
return v___x_947_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldr(lean_object* v_00_u03b1_948_, lean_object* v_00_u03b2_949_, lean_object* v_n_950_, lean_object* v_f_951_, lean_object* v_b_952_, lean_object* v_xs_953_){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; uint8_t v___x_957_; 
v___x_954_ = lean_array_get_size(v_xs_953_);
v___x_955_ = lean_unsigned_to_nat(0u);
v___x_956_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_957_ = lean_nat_dec_lt(v___x_955_, v___x_954_);
if (v___x_957_ == 0)
{
lean_dec_ref(v_xs_953_);
lean_dec(v_f_951_);
return v_b_952_;
}
else
{
lean_object* v___f_958_; size_t v___x_959_; size_t v___x_960_; lean_object* v___x_961_; 
v___f_958_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_958_, 0, v_f_951_);
v___x_959_ = lean_usize_of_nat(v___x_954_);
v___x_960_ = ((size_t)0ULL);
v___x_961_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_956_, v___f_958_, v_xs_953_, v___x_959_, v___x_960_, v_b_952_);
return v___x_961_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldr___boxed(lean_object* v_00_u03b1_962_, lean_object* v_00_u03b2_963_, lean_object* v_n_964_, lean_object* v_f_965_, lean_object* v_b_966_, lean_object* v_xs_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Vector_foldr(v_00_u03b1_962_, v_00_u03b2_963_, v_n_964_, v_f_965_, v_b_966_, v_xs_967_);
lean_dec(v_n_964_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Vector_append___redArg(lean_object* v_xs_969_, lean_object* v_ys_970_){
_start:
{
lean_object* v___x_971_; 
v___x_971_ = l_Array_append___redArg(v_xs_969_, v_ys_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Vector_append___redArg___boxed(lean_object* v_xs_972_, lean_object* v_ys_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_Vector_append___redArg(v_xs_972_, v_ys_973_);
lean_dec_ref(v_ys_973_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_Vector_append(lean_object* v_00_u03b1_975_, lean_object* v_n_976_, lean_object* v_m_977_, lean_object* v_xs_978_, lean_object* v_ys_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Array_append___redArg(v_xs_978_, v_ys_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Vector_append___boxed(lean_object* v_00_u03b1_981_, lean_object* v_n_982_, lean_object* v_m_983_, lean_object* v_xs_984_, lean_object* v_ys_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l_Vector_append(v_00_u03b1_981_, v_n_982_, v_m_983_, v_xs_984_, v_ys_985_);
lean_dec_ref(v_ys_985_);
lean_dec(v_m_983_);
lean_dec(v_n_982_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l_Vector_instHAppendHAddNat___redArg(lean_object* v_n_987_, lean_object* v_m_988_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = lean_alloc_closure((void*)(l_Vector_append___boxed), 5, 3);
lean_closure_set(v___x_989_, 0, lean_box(0));
lean_closure_set(v___x_989_, 1, v_n_987_);
lean_closure_set(v___x_989_, 2, v_m_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Vector_instHAppendHAddNat(lean_object* v_00_u03b1_990_, lean_object* v_n_991_, lean_object* v_m_992_){
_start:
{
lean_object* v___x_993_; 
v___x_993_ = lean_alloc_closure((void*)(l_Vector_append___boxed), 5, 3);
lean_closure_set(v___x_993_, 0, lean_box(0));
lean_closure_set(v___x_993_, 1, v_n_991_);
lean_closure_set(v___x_993_, 2, v_m_992_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l_Vector_cast___redArg(lean_object* v_xs_994_){
_start:
{
lean_inc_ref(v_xs_994_);
return v_xs_994_;
}
}
LEAN_EXPORT lean_object* l_Vector_cast___redArg___boxed(lean_object* v_xs_995_){
_start:
{
lean_object* v_res_996_; 
v_res_996_ = l_Vector_cast___redArg(v_xs_995_);
lean_dec_ref(v_xs_995_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l_Vector_cast(lean_object* v_n_997_, lean_object* v_m_998_, lean_object* v_00_u03b1_999_, lean_object* v_h_1000_, lean_object* v_xs_1001_){
_start:
{
lean_inc_ref(v_xs_1001_);
return v_xs_1001_;
}
}
LEAN_EXPORT lean_object* l_Vector_cast___boxed(lean_object* v_n_1002_, lean_object* v_m_1003_, lean_object* v_00_u03b1_1004_, lean_object* v_h_1005_, lean_object* v_xs_1006_){
_start:
{
lean_object* v_res_1007_; 
v_res_1007_ = l_Vector_cast(v_n_1002_, v_m_1003_, v_00_u03b1_1004_, v_h_1005_, v_xs_1006_);
lean_dec_ref(v_xs_1006_);
lean_dec(v_m_1003_);
lean_dec(v_n_1002_);
return v_res_1007_;
}
}
LEAN_EXPORT lean_object* l_Vector_extract___redArg(lean_object* v_xs_1008_, lean_object* v_start_1009_, lean_object* v_stop_1010_){
_start:
{
lean_object* v___x_1011_; 
v___x_1011_ = l_Array_extract___redArg(v_xs_1008_, v_start_1009_, v_stop_1010_);
return v___x_1011_;
}
}
LEAN_EXPORT lean_object* l_Vector_extract___redArg___boxed(lean_object* v_xs_1012_, lean_object* v_start_1013_, lean_object* v_stop_1014_){
_start:
{
lean_object* v_res_1015_; 
v_res_1015_ = l_Vector_extract___redArg(v_xs_1012_, v_start_1013_, v_stop_1014_);
lean_dec_ref(v_xs_1012_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l_Vector_extract(lean_object* v_00_u03b1_1016_, lean_object* v_n_1017_, lean_object* v_xs_1018_, lean_object* v_start_1019_, lean_object* v_stop_1020_){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = l_Array_extract___redArg(v_xs_1018_, v_start_1019_, v_stop_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Vector_extract___boxed(lean_object* v_00_u03b1_1022_, lean_object* v_n_1023_, lean_object* v_xs_1024_, lean_object* v_start_1025_, lean_object* v_stop_1026_){
_start:
{
lean_object* v_res_1027_; 
v_res_1027_ = l_Vector_extract(v_00_u03b1_1022_, v_n_1023_, v_xs_1024_, v_start_1025_, v_stop_1026_);
lean_dec_ref(v_xs_1024_);
lean_dec(v_n_1023_);
return v_res_1027_;
}
}
LEAN_EXPORT lean_object* l_Vector_take___redArg(lean_object* v_n_1028_, lean_object* v_xs_1029_, lean_object* v_i_1030_){
_start:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1031_ = lean_unsigned_to_nat(0u);
v___x_1032_ = l_Array_extract___redArg(v_xs_1029_, v___x_1031_, v_i_1030_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Vector_take___redArg___boxed(lean_object* v_n_1033_, lean_object* v_xs_1034_, lean_object* v_i_1035_){
_start:
{
lean_object* v_res_1036_; 
v_res_1036_ = l_Vector_take___redArg(v_n_1033_, v_xs_1034_, v_i_1035_);
lean_dec_ref(v_xs_1034_);
lean_dec(v_n_1033_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l_Vector_take(lean_object* v_00_u03b1_1037_, lean_object* v_n_1038_, lean_object* v_xs_1039_, lean_object* v_i_1040_){
_start:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = l_Array_extract___redArg(v_xs_1039_, v___x_1041_, v_i_1040_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Vector_take___boxed(lean_object* v_00_u03b1_1043_, lean_object* v_n_1044_, lean_object* v_xs_1045_, lean_object* v_i_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l_Vector_take(v_00_u03b1_1043_, v_n_1044_, v_xs_1045_, v_i_1046_);
lean_dec_ref(v_xs_1045_);
lean_dec(v_n_1044_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Vector_drop___redArg(lean_object* v_xs_1048_, lean_object* v_i_1049_){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1050_ = lean_array_get_size(v_xs_1048_);
v___x_1051_ = l_Array_extract___redArg(v_xs_1048_, v_i_1049_, v___x_1050_);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l_Vector_drop___redArg___boxed(lean_object* v_xs_1052_, lean_object* v_i_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l_Vector_drop___redArg(v_xs_1052_, v_i_1053_);
lean_dec_ref(v_xs_1052_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_Vector_drop(lean_object* v_00_u03b1_1055_, lean_object* v_n_1056_, lean_object* v_xs_1057_, lean_object* v_i_1058_){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = lean_array_get_size(v_xs_1057_);
v___x_1060_ = l_Array_extract___redArg(v_xs_1057_, v_i_1058_, v___x_1059_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l_Vector_drop___boxed(lean_object* v_00_u03b1_1061_, lean_object* v_n_1062_, lean_object* v_xs_1063_, lean_object* v_i_1064_){
_start:
{
lean_object* v_res_1065_; 
v_res_1065_ = l_Vector_drop(v_00_u03b1_1061_, v_n_1062_, v_xs_1063_, v_i_1064_);
lean_dec_ref(v_xs_1063_);
lean_dec(v_n_1062_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l_Vector_shrink___redArg(lean_object* v_xs_1066_, lean_object* v_i_1067_){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = l_Array_shrink___redArg(v_xs_1066_, v_i_1067_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Vector_shrink___redArg___boxed(lean_object* v_xs_1069_, lean_object* v_i_1070_){
_start:
{
lean_object* v_res_1071_; 
v_res_1071_ = l_Vector_shrink___redArg(v_xs_1069_, v_i_1070_);
lean_dec(v_i_1070_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l_Vector_shrink(lean_object* v_00_u03b1_1072_, lean_object* v_n_1073_, lean_object* v_xs_1074_, lean_object* v_i_1075_){
_start:
{
lean_object* v___x_1076_; 
v___x_1076_ = l_Array_shrink___redArg(v_xs_1074_, v_i_1075_);
return v___x_1076_;
}
}
LEAN_EXPORT lean_object* l_Vector_shrink___boxed(lean_object* v_00_u03b1_1077_, lean_object* v_n_1078_, lean_object* v_xs_1079_, lean_object* v_i_1080_){
_start:
{
lean_object* v_res_1081_; 
v_res_1081_ = l_Vector_shrink(v_00_u03b1_1077_, v_n_1078_, v_xs_1079_, v_i_1080_);
lean_dec(v_i_1080_);
lean_dec(v_n_1078_);
return v_res_1081_;
}
}
LEAN_EXPORT lean_object* l_Vector_map___redArg___lam__0(lean_object* v_f_1082_, lean_object* v_x_1083_){
_start:
{
lean_object* v___x_1084_; 
v___x_1084_ = lean_apply_1(v_f_1082_, v_x_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l_Vector_map___redArg(lean_object* v_f_1085_, lean_object* v_xs_1086_){
_start:
{
lean_object* v___f_1087_; lean_object* v___x_1088_; size_t v_sz_1089_; size_t v___x_1090_; lean_object* v___x_1091_; 
v___f_1087_ = lean_alloc_closure((void*)(l_Vector_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1087_, 0, v_f_1085_);
v___x_1088_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1089_ = lean_array_size(v_xs_1086_);
v___x_1090_ = ((size_t)0ULL);
v___x_1091_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1088_, v___f_1087_, v_sz_1089_, v___x_1090_, v_xs_1086_);
return v___x_1091_;
}
}
LEAN_EXPORT lean_object* l_Vector_map(lean_object* v_00_u03b1_1092_, lean_object* v_00_u03b2_1093_, lean_object* v_n_1094_, lean_object* v_f_1095_, lean_object* v_xs_1096_){
_start:
{
lean_object* v___f_1097_; lean_object* v___x_1098_; size_t v_sz_1099_; size_t v___x_1100_; lean_object* v___x_1101_; 
v___f_1097_ = lean_alloc_closure((void*)(l_Vector_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1097_, 0, v_f_1095_);
v___x_1098_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1099_ = lean_array_size(v_xs_1096_);
v___x_1100_ = ((size_t)0ULL);
v___x_1101_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1098_, v___f_1097_, v_sz_1099_, v___x_1100_, v_xs_1096_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_Vector_map___boxed(lean_object* v_00_u03b1_1102_, lean_object* v_00_u03b2_1103_, lean_object* v_n_1104_, lean_object* v_f_1105_, lean_object* v_xs_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l_Vector_map(v_00_u03b1_1102_, v_00_u03b2_1103_, v_n_1104_, v_f_1105_, v_xs_1106_);
lean_dec(v_n_1104_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdx___redArg___lam__0(lean_object* v_f_1108_, lean_object* v_i_1109_, lean_object* v_a_1110_, lean_object* v_x_1111_){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = lean_apply_2(v_f_1108_, v_i_1109_, v_a_1110_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdx___redArg(lean_object* v_f_1113_, lean_object* v_xs_1114_){
_start:
{
lean_object* v___f_1115_; lean_object* v___x_1116_; size_t v_sz_1117_; size_t v___x_1118_; lean_object* v___x_1119_; 
v___f_1115_ = lean_alloc_closure((void*)(l_Vector_mapIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1115_, 0, v_f_1113_);
v___x_1116_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1117_ = lean_array_size(v_xs_1114_);
v___x_1118_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1114_);
v___x_1119_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1116_, v_xs_1114_, v___f_1115_, v_sz_1117_, v___x_1118_, v_xs_1114_);
lean_dec_ref(v_xs_1114_);
return v___x_1119_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdx(lean_object* v_00_u03b1_1120_, lean_object* v_00_u03b2_1121_, lean_object* v_n_1122_, lean_object* v_f_1123_, lean_object* v_xs_1124_){
_start:
{
lean_object* v___f_1125_; lean_object* v___x_1126_; size_t v_sz_1127_; size_t v___x_1128_; lean_object* v___x_1129_; 
v___f_1125_ = lean_alloc_closure((void*)(l_Vector_mapIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1125_, 0, v_f_1123_);
v___x_1126_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1127_ = lean_array_size(v_xs_1124_);
v___x_1128_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1124_);
v___x_1129_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1126_, v_xs_1124_, v___f_1125_, v_sz_1127_, v___x_1128_, v_xs_1124_);
lean_dec_ref(v_xs_1124_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdx___boxed(lean_object* v_00_u03b1_1130_, lean_object* v_00_u03b2_1131_, lean_object* v_n_1132_, lean_object* v_f_1133_, lean_object* v_xs_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Vector_mapIdx(v_00_u03b1_1130_, v_00_u03b2_1131_, v_n_1132_, v_f_1133_, v_xs_1134_);
lean_dec(v_n_1132_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___redArg___lam__0(lean_object* v_f_1136_, lean_object* v_x1_1137_, lean_object* v_x2_1138_, lean_object* v_x3_1139_){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = lean_apply_3(v_f_1136_, v_x1_1137_, v_x2_1138_, lean_box(0));
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___redArg(lean_object* v_xs_1141_, lean_object* v_f_1142_){
_start:
{
lean_object* v___f_1143_; lean_object* v___x_1144_; size_t v_sz_1145_; size_t v___x_1146_; lean_object* v___x_1147_; 
v___f_1143_ = lean_alloc_closure((void*)(l_Vector_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1143_, 0, v_f_1142_);
v___x_1144_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1145_ = lean_array_size(v_xs_1141_);
v___x_1146_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1141_);
v___x_1147_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1144_, v_xs_1141_, v___f_1143_, v_sz_1145_, v___x_1146_, v_xs_1141_);
lean_dec_ref(v_xs_1141_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdx(lean_object* v_00_u03b1_1148_, lean_object* v_n_1149_, lean_object* v_00_u03b2_1150_, lean_object* v_xs_1151_, lean_object* v_f_1152_){
_start:
{
lean_object* v___f_1153_; lean_object* v___x_1154_; size_t v_sz_1155_; size_t v___x_1156_; lean_object* v___x_1157_; 
v___f_1153_ = lean_alloc_closure((void*)(l_Vector_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1153_, 0, v_f_1152_);
v___x_1154_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1155_ = lean_array_size(v_xs_1151_);
v___x_1156_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1151_);
v___x_1157_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1154_, v_xs_1151_, v___f_1153_, v_sz_1155_, v___x_1156_, v_xs_1151_);
lean_dec_ref(v_xs_1151_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___boxed(lean_object* v_00_u03b1_1158_, lean_object* v_n_1159_, lean_object* v_00_u03b2_1160_, lean_object* v_xs_1161_, lean_object* v_f_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Vector_mapFinIdx(v_00_u03b1_1158_, v_n_1159_, v_00_u03b2_1160_, v_xs_1161_, v_f_1162_);
lean_dec(v_n_1159_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0___boxed(lean_object* v_k_1164_, lean_object* v_acc_1165_, lean_object* v_n_1166_, lean_object* v_inst_1167_, lean_object* v_f_1168_, lean_object* v_xs_1169_, lean_object* v_____do__lift_1170_){
_start:
{
lean_object* v_res_1171_; 
v_res_1171_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0(v_k_1164_, v_acc_1165_, v_n_1166_, v_inst_1167_, v_f_1168_, v_xs_1169_, v_____do__lift_1170_);
lean_dec(v_k_1164_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(lean_object* v_n_1172_, lean_object* v_inst_1173_, lean_object* v_f_1174_, lean_object* v_xs_1175_, lean_object* v_k_1176_, lean_object* v_acc_1177_){
_start:
{
lean_object* v_toApplicative_1178_; lean_object* v_toBind_1179_; lean_object* v_toPure_1180_; uint8_t v___x_1181_; 
v_toApplicative_1178_ = lean_ctor_get(v_inst_1173_, 0);
v_toBind_1179_ = lean_ctor_get(v_inst_1173_, 1);
lean_inc(v_toBind_1179_);
v_toPure_1180_ = lean_ctor_get(v_toApplicative_1178_, 1);
v___x_1181_ = lean_nat_dec_lt(v_k_1176_, v_n_1172_);
if (v___x_1181_ == 0)
{
lean_object* v___x_1182_; 
lean_inc(v_toPure_1180_);
lean_dec(v_toBind_1179_);
lean_dec(v_k_1176_);
lean_dec_ref(v_xs_1175_);
lean_dec(v_f_1174_);
lean_dec_ref(v_inst_1173_);
lean_dec(v_n_1172_);
v___x_1182_ = lean_apply_2(v_toPure_1180_, lean_box(0), v_acc_1177_);
return v___x_1182_;
}
else
{
lean_object* v___f_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; 
lean_inc_ref(v_xs_1175_);
lean_inc(v_f_1174_);
lean_inc(v_k_1176_);
v___f_1183_ = lean_alloc_closure((void*)(l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1183_, 0, v_k_1176_);
lean_closure_set(v___f_1183_, 1, v_acc_1177_);
lean_closure_set(v___f_1183_, 2, v_n_1172_);
lean_closure_set(v___f_1183_, 3, v_inst_1173_);
lean_closure_set(v___f_1183_, 4, v_f_1174_);
lean_closure_set(v___f_1183_, 5, v_xs_1175_);
v___x_1184_ = lean_array_fget(v_xs_1175_, v_k_1176_);
lean_dec(v_k_1176_);
lean_dec_ref(v_xs_1175_);
v___x_1185_ = lean_apply_1(v_f_1174_, v___x_1184_);
v___x_1186_ = lean_apply_4(v_toBind_1179_, lean_box(0), lean_box(0), v___x_1185_, v___f_1183_);
return v___x_1186_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0(lean_object* v_k_1187_, lean_object* v_acc_1188_, lean_object* v_n_1189_, lean_object* v_inst_1190_, lean_object* v_f_1191_, lean_object* v_xs_1192_, lean_object* v_____do__lift_1193_){
_start:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1194_ = lean_unsigned_to_nat(1u);
v___x_1195_ = lean_nat_add(v_k_1187_, v___x_1194_);
v___x_1196_ = lean_array_push(v_acc_1188_, v_____do__lift_1193_);
v___x_1197_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(v_n_1189_, v_inst_1190_, v_f_1191_, v_xs_1192_, v___x_1195_, v___x_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go(lean_object* v_m_1198_, lean_object* v_00_u03b1_1199_, lean_object* v_00_u03b2_1200_, lean_object* v_n_1201_, lean_object* v_inst_1202_, lean_object* v_f_1203_, lean_object* v_xs_1204_, lean_object* v_k_1205_, lean_object* v_h_1206_, lean_object* v_acc_1207_){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(v_n_1201_, v_inst_1202_, v_f_1203_, v_xs_1204_, v_k_1205_, v_acc_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapM___redArg(lean_object* v_n_1211_, lean_object* v_inst_1212_, lean_object* v_f_1213_, lean_object* v_xs_1214_){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___x_1215_ = lean_unsigned_to_nat(0u);
v___x_1216_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1217_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(v_n_1211_, v_inst_1212_, v_f_1213_, v_xs_1214_, v___x_1215_, v___x_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapM(lean_object* v_m_1218_, lean_object* v_00_u03b1_1219_, lean_object* v_00_u03b2_1220_, lean_object* v_n_1221_, lean_object* v_inst_1222_, lean_object* v_f_1223_, lean_object* v_xs_1224_){
_start:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1225_ = lean_unsigned_to_nat(0u);
v___x_1226_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1227_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(v_n_1221_, v_inst_1222_, v_f_1223_, v_xs_1224_, v___x_1225_, v___x_1226_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_Vector_forM___redArg___lam__0(lean_object* v_f_1228_, lean_object* v_x_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = lean_apply_1(v_f_1228_, v___y_1230_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Vector_forM___redArg(lean_object* v_inst_1232_, lean_object* v_xs_1233_, lean_object* v_f_1234_){
_start:
{
lean_object* v_toApplicative_1235_; lean_object* v_toPure_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; uint8_t v___x_1240_; 
v_toApplicative_1235_ = lean_ctor_get(v_inst_1232_, 0);
v_toPure_1236_ = lean_ctor_get(v_toApplicative_1235_, 1);
v___x_1237_ = lean_unsigned_to_nat(0u);
v___x_1238_ = lean_array_get_size(v_xs_1233_);
v___x_1239_ = lean_box(0);
v___x_1240_ = lean_nat_dec_lt(v___x_1237_, v___x_1238_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; 
lean_inc(v_toPure_1236_);
lean_dec(v_f_1234_);
lean_dec_ref(v_xs_1233_);
lean_dec_ref(v_inst_1232_);
v___x_1241_ = lean_apply_2(v_toPure_1236_, lean_box(0), v___x_1239_);
return v___x_1241_;
}
else
{
lean_object* v___f_1242_; size_t v___x_1243_; size_t v___x_1244_; lean_object* v___x_1245_; 
v___f_1242_ = lean_alloc_closure((void*)(l_Vector_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1242_, 0, v_f_1234_);
v___x_1243_ = ((size_t)0ULL);
v___x_1244_ = lean_usize_of_nat(v___x_1238_);
v___x_1245_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1232_, v___f_1242_, v_xs_1233_, v___x_1243_, v___x_1244_, v___x_1239_);
return v___x_1245_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_forM(lean_object* v_m_1246_, lean_object* v_00_u03b1_1247_, lean_object* v_n_1248_, lean_object* v_inst_1249_, lean_object* v_xs_1250_, lean_object* v_f_1251_){
_start:
{
lean_object* v_toApplicative_1252_; lean_object* v_toPure_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
v_toApplicative_1252_ = lean_ctor_get(v_inst_1249_, 0);
v_toPure_1253_ = lean_ctor_get(v_toApplicative_1252_, 1);
v___x_1254_ = lean_unsigned_to_nat(0u);
v___x_1255_ = lean_array_get_size(v_xs_1250_);
v___x_1256_ = lean_box(0);
v___x_1257_ = lean_nat_dec_lt(v___x_1254_, v___x_1255_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; 
lean_inc(v_toPure_1253_);
lean_dec(v_f_1251_);
lean_dec_ref(v_xs_1250_);
lean_dec_ref(v_inst_1249_);
v___x_1258_ = lean_apply_2(v_toPure_1253_, lean_box(0), v___x_1256_);
return v___x_1258_;
}
else
{
lean_object* v___f_1259_; size_t v___x_1260_; size_t v___x_1261_; lean_object* v___x_1262_; 
v___f_1259_ = lean_alloc_closure((void*)(l_Vector_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1259_, 0, v_f_1251_);
v___x_1260_ = ((size_t)0ULL);
v___x_1261_ = lean_usize_of_nat(v___x_1255_);
v___x_1262_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1249_, v___f_1259_, v_xs_1250_, v___x_1260_, v___x_1261_, v___x_1256_);
return v___x_1262_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_forM___boxed(lean_object* v_m_1263_, lean_object* v_00_u03b1_1264_, lean_object* v_n_1265_, lean_object* v_inst_1266_, lean_object* v_xs_1267_, lean_object* v_f_1268_){
_start:
{
lean_object* v_res_1269_; 
v_res_1269_ = l_Vector_forM(v_m_1263_, v_00_u03b1_1264_, v_n_1265_, v_inst_1266_, v_xs_1267_, v_f_1268_);
lean_dec(v_n_1265_);
return v_res_1269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0___boxed(lean_object* v_i_1270_, lean_object* v_acc_1271_, lean_object* v_n_1272_, lean_object* v_inst_1273_, lean_object* v_xs_1274_, lean_object* v_f_1275_, lean_object* v_____do__lift_1276_){
_start:
{
lean_object* v_res_1277_; 
v_res_1277_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0(v_i_1270_, v_acc_1271_, v_n_1272_, v_inst_1273_, v_xs_1274_, v_f_1275_, v_____do__lift_1276_);
lean_dec_ref(v_____do__lift_1276_);
lean_dec(v_i_1270_);
return v_res_1277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(lean_object* v_n_1278_, lean_object* v_inst_1279_, lean_object* v_xs_1280_, lean_object* v_f_1281_, lean_object* v_i_1282_, lean_object* v_acc_1283_){
_start:
{
lean_object* v_toApplicative_1284_; lean_object* v_toBind_1285_; lean_object* v_toPure_1286_; uint8_t v___x_1287_; 
v_toApplicative_1284_ = lean_ctor_get(v_inst_1279_, 0);
v_toBind_1285_ = lean_ctor_get(v_inst_1279_, 1);
lean_inc(v_toBind_1285_);
v_toPure_1286_ = lean_ctor_get(v_toApplicative_1284_, 1);
v___x_1287_ = lean_nat_dec_lt(v_i_1282_, v_n_1278_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1288_; 
lean_inc(v_toPure_1286_);
lean_dec(v_toBind_1285_);
lean_dec(v_i_1282_);
lean_dec(v_f_1281_);
lean_dec_ref(v_xs_1280_);
lean_dec_ref(v_inst_1279_);
lean_dec(v_n_1278_);
v___x_1288_ = lean_apply_2(v_toPure_1286_, lean_box(0), v_acc_1283_);
return v___x_1288_;
}
else
{
lean_object* v___f_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
lean_inc(v_f_1281_);
lean_inc_ref(v_xs_1280_);
lean_inc(v_i_1282_);
v___f_1289_ = lean_alloc_closure((void*)(l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1289_, 0, v_i_1282_);
lean_closure_set(v___f_1289_, 1, v_acc_1283_);
lean_closure_set(v___f_1289_, 2, v_n_1278_);
lean_closure_set(v___f_1289_, 3, v_inst_1279_);
lean_closure_set(v___f_1289_, 4, v_xs_1280_);
lean_closure_set(v___f_1289_, 5, v_f_1281_);
v___x_1290_ = lean_array_fget(v_xs_1280_, v_i_1282_);
lean_dec(v_i_1282_);
lean_dec_ref(v_xs_1280_);
v___x_1291_ = lean_apply_1(v_f_1281_, v___x_1290_);
v___x_1292_ = lean_apply_4(v_toBind_1285_, lean_box(0), lean_box(0), v___x_1291_, v___f_1289_);
return v___x_1292_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0(lean_object* v_i_1293_, lean_object* v_acc_1294_, lean_object* v_n_1295_, lean_object* v_inst_1296_, lean_object* v_xs_1297_, lean_object* v_f_1298_, lean_object* v_____do__lift_1299_){
_start:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1300_ = lean_unsigned_to_nat(1u);
v___x_1301_ = lean_nat_add(v_i_1293_, v___x_1300_);
v___x_1302_ = l_Array_append___redArg(v_acc_1294_, v_____do__lift_1299_);
v___x_1303_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(v_n_1295_, v_inst_1296_, v_xs_1297_, v_f_1298_, v___x_1301_, v___x_1302_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go(lean_object* v_m_1304_, lean_object* v_00_u03b1_1305_, lean_object* v_n_1306_, lean_object* v_00_u03b2_1307_, lean_object* v_k_1308_, lean_object* v_inst_1309_, lean_object* v_xs_1310_, lean_object* v_f_1311_, lean_object* v_i_1312_, lean_object* v_h_1313_, lean_object* v_acc_1314_){
_start:
{
lean_object* v___x_1315_; 
v___x_1315_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(v_n_1306_, v_inst_1309_, v_xs_1310_, v_f_1311_, v_i_1312_, v_acc_1314_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___boxed(lean_object* v_m_1316_, lean_object* v_00_u03b1_1317_, lean_object* v_n_1318_, lean_object* v_00_u03b2_1319_, lean_object* v_k_1320_, lean_object* v_inst_1321_, lean_object* v_xs_1322_, lean_object* v_f_1323_, lean_object* v_i_1324_, lean_object* v_h_1325_, lean_object* v_acc_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go(v_m_1316_, v_00_u03b1_1317_, v_n_1318_, v_00_u03b2_1319_, v_k_1320_, v_inst_1321_, v_xs_1322_, v_f_1323_, v_i_1324_, v_h_1325_, v_acc_1326_);
lean_dec(v_k_1320_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMapM___redArg(lean_object* v_n_1328_, lean_object* v_inst_1329_, lean_object* v_xs_1330_, lean_object* v_f_1331_){
_start:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1332_ = lean_unsigned_to_nat(0u);
v___x_1333_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1334_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(v_n_1328_, v_inst_1329_, v_xs_1330_, v_f_1331_, v___x_1332_, v___x_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMapM(lean_object* v_m_1335_, lean_object* v_00_u03b1_1336_, lean_object* v_n_1337_, lean_object* v_00_u03b2_1338_, lean_object* v_k_1339_, lean_object* v_inst_1340_, lean_object* v_xs_1341_, lean_object* v_f_1342_){
_start:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1343_ = lean_unsigned_to_nat(0u);
v___x_1344_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1345_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(v_n_1337_, v_inst_1340_, v_xs_1341_, v_f_1342_, v___x_1343_, v___x_1344_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMapM___boxed(lean_object* v_m_1346_, lean_object* v_00_u03b1_1347_, lean_object* v_n_1348_, lean_object* v_00_u03b2_1349_, lean_object* v_k_1350_, lean_object* v_inst_1351_, lean_object* v_xs_1352_, lean_object* v_f_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l_Vector_flatMapM(v_m_1346_, v_00_u03b1_1347_, v_n_1348_, v_00_u03b2_1349_, v_k_1350_, v_inst_1351_, v_xs_1352_, v_f_1353_);
lean_dec(v_k_1350_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___lam__0___boxed(lean_object* v_j_1355_, lean_object* v_ys_1356_, lean_object* v_inst_1357_, lean_object* v_xs_1358_, lean_object* v_f_1359_, lean_object* v_n_1360_, lean_object* v_____do__lift_1361_){
_start:
{
lean_object* v_res_1362_; 
v_res_1362_ = l_Vector_mapFinIdxM_map___redArg___lam__0(v_j_1355_, v_ys_1356_, v_inst_1357_, v_xs_1358_, v_f_1359_, v_n_1360_, v_____do__lift_1361_);
lean_dec(v_n_1360_);
lean_dec(v_j_1355_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg(lean_object* v_inst_1363_, lean_object* v_xs_1364_, lean_object* v_f_1365_, lean_object* v_i_1366_, lean_object* v_j_1367_, lean_object* v_ys_1368_){
_start:
{
lean_object* v_toApplicative_1369_; lean_object* v_toBind_1370_; lean_object* v_toPure_1371_; lean_object* v_zero_1372_; uint8_t v_isZero_1373_; 
v_toApplicative_1369_ = lean_ctor_get(v_inst_1363_, 0);
v_toBind_1370_ = lean_ctor_get(v_inst_1363_, 1);
lean_inc(v_toBind_1370_);
v_toPure_1371_ = lean_ctor_get(v_toApplicative_1369_, 1);
v_zero_1372_ = lean_unsigned_to_nat(0u);
v_isZero_1373_ = lean_nat_dec_eq(v_i_1366_, v_zero_1372_);
if (v_isZero_1373_ == 1)
{
lean_object* v___x_1374_; 
lean_inc(v_toPure_1371_);
lean_dec(v_toBind_1370_);
lean_dec(v_j_1367_);
lean_dec(v_f_1365_);
lean_dec_ref(v_xs_1364_);
lean_dec_ref(v_inst_1363_);
v___x_1374_ = lean_apply_2(v_toPure_1371_, lean_box(0), v_ys_1368_);
return v___x_1374_;
}
else
{
lean_object* v_one_1375_; lean_object* v_n_1376_; lean_object* v___f_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v_one_1375_ = lean_unsigned_to_nat(1u);
v_n_1376_ = lean_nat_sub(v_i_1366_, v_one_1375_);
lean_inc(v_f_1365_);
lean_inc_ref(v_xs_1364_);
lean_inc(v_j_1367_);
v___f_1377_ = lean_alloc_closure((void*)(l_Vector_mapFinIdxM_map___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1377_, 0, v_j_1367_);
lean_closure_set(v___f_1377_, 1, v_ys_1368_);
lean_closure_set(v___f_1377_, 2, v_inst_1363_);
lean_closure_set(v___f_1377_, 3, v_xs_1364_);
lean_closure_set(v___f_1377_, 4, v_f_1365_);
lean_closure_set(v___f_1377_, 5, v_n_1376_);
v___x_1378_ = lean_array_fget(v_xs_1364_, v_j_1367_);
lean_dec_ref(v_xs_1364_);
v___x_1379_ = lean_apply_3(v_f_1365_, v_j_1367_, v___x_1378_, lean_box(0));
v___x_1380_ = lean_apply_4(v_toBind_1370_, lean_box(0), lean_box(0), v___x_1379_, v___f_1377_);
return v___x_1380_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___lam__0(lean_object* v_j_1381_, lean_object* v_ys_1382_, lean_object* v_inst_1383_, lean_object* v_xs_1384_, lean_object* v_f_1385_, lean_object* v_n_1386_, lean_object* v_____do__lift_1387_){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1388_ = lean_unsigned_to_nat(1u);
v___x_1389_ = lean_nat_add(v_j_1381_, v___x_1388_);
v___x_1390_ = lean_array_push(v_ys_1382_, v_____do__lift_1387_);
v___x_1391_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1383_, v_xs_1384_, v_f_1385_, v_n_1386_, v___x_1389_, v___x_1390_);
return v___x_1391_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___boxed(lean_object* v_inst_1392_, lean_object* v_xs_1393_, lean_object* v_f_1394_, lean_object* v_i_1395_, lean_object* v_j_1396_, lean_object* v_ys_1397_){
_start:
{
lean_object* v_res_1398_; 
v_res_1398_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1392_, v_xs_1393_, v_f_1394_, v_i_1395_, v_j_1396_, v_ys_1397_);
lean_dec(v_i_1395_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map(lean_object* v_n_1399_, lean_object* v_00_u03b1_1400_, lean_object* v_00_u03b2_1401_, lean_object* v_m_1402_, lean_object* v_inst_1403_, lean_object* v_xs_1404_, lean_object* v_f_1405_, lean_object* v_i_1406_, lean_object* v_j_1407_, lean_object* v_inv_1408_, lean_object* v_ys_1409_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1403_, v_xs_1404_, v_f_1405_, v_i_1406_, v_j_1407_, v_ys_1409_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___boxed(lean_object* v_n_1411_, lean_object* v_00_u03b1_1412_, lean_object* v_00_u03b2_1413_, lean_object* v_m_1414_, lean_object* v_inst_1415_, lean_object* v_xs_1416_, lean_object* v_f_1417_, lean_object* v_i_1418_, lean_object* v_j_1419_, lean_object* v_inv_1420_, lean_object* v_ys_1421_){
_start:
{
lean_object* v_res_1422_; 
v_res_1422_ = l_Vector_mapFinIdxM_map(v_n_1411_, v_00_u03b1_1412_, v_00_u03b2_1413_, v_m_1414_, v_inst_1415_, v_xs_1416_, v_f_1417_, v_i_1418_, v_j_1419_, v_inv_1420_, v_ys_1421_);
lean_dec(v_i_1418_);
lean_dec(v_n_1411_);
return v_res_1422_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___redArg(lean_object* v_n_1423_, lean_object* v_inst_1424_, lean_object* v_xs_1425_, lean_object* v_f_1426_){
_start:
{
lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1427_ = lean_unsigned_to_nat(0u);
v___x_1428_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1429_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1424_, v_xs_1425_, v_f_1426_, v_n_1423_, v___x_1427_, v___x_1428_);
return v___x_1429_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___redArg___boxed(lean_object* v_n_1430_, lean_object* v_inst_1431_, lean_object* v_xs_1432_, lean_object* v_f_1433_){
_start:
{
lean_object* v_res_1434_; 
v_res_1434_ = l_Vector_mapFinIdxM___redArg(v_n_1430_, v_inst_1431_, v_xs_1432_, v_f_1433_);
lean_dec(v_n_1430_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM(lean_object* v_n_1435_, lean_object* v_00_u03b1_1436_, lean_object* v_00_u03b2_1437_, lean_object* v_m_1438_, lean_object* v_inst_1439_, lean_object* v_xs_1440_, lean_object* v_f_1441_){
_start:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; 
v___x_1442_ = lean_unsigned_to_nat(0u);
v___x_1443_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1444_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1439_, v_xs_1440_, v_f_1441_, v_n_1435_, v___x_1442_, v___x_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___boxed(lean_object* v_n_1445_, lean_object* v_00_u03b1_1446_, lean_object* v_00_u03b2_1447_, lean_object* v_m_1448_, lean_object* v_inst_1449_, lean_object* v_xs_1450_, lean_object* v_f_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_Vector_mapFinIdxM(v_n_1445_, v_00_u03b1_1446_, v_00_u03b2_1447_, v_m_1448_, v_inst_1449_, v_xs_1450_, v_f_1451_);
lean_dec(v_n_1445_);
return v_res_1452_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdxM___redArg(lean_object* v_n_1453_, lean_object* v_inst_1454_, lean_object* v_f_1455_, lean_object* v_xs_1456_){
_start:
{
lean_object* v___f_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___f_1457_ = lean_alloc_closure((void*)(l_Vector_mapIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1457_, 0, v_f_1455_);
v___x_1458_ = lean_unsigned_to_nat(0u);
v___x_1459_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1460_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1454_, v_xs_1456_, v___f_1457_, v_n_1453_, v___x_1458_, v___x_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdxM___redArg___boxed(lean_object* v_n_1461_, lean_object* v_inst_1462_, lean_object* v_f_1463_, lean_object* v_xs_1464_){
_start:
{
lean_object* v_res_1465_; 
v_res_1465_ = l_Vector_mapIdxM___redArg(v_n_1461_, v_inst_1462_, v_f_1463_, v_xs_1464_);
lean_dec(v_n_1461_);
return v_res_1465_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdxM(lean_object* v_n_1466_, lean_object* v_00_u03b1_1467_, lean_object* v_00_u03b2_1468_, lean_object* v_m_1469_, lean_object* v_inst_1470_, lean_object* v_f_1471_, lean_object* v_xs_1472_){
_start:
{
lean_object* v___f_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___f_1473_ = lean_alloc_closure((void*)(l_Vector_mapIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1473_, 0, v_f_1471_);
v___x_1474_ = lean_unsigned_to_nat(0u);
v___x_1475_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1476_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1470_, v_xs_1472_, v___f_1473_, v_n_1466_, v___x_1474_, v___x_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdxM___boxed(lean_object* v_n_1477_, lean_object* v_00_u03b1_1478_, lean_object* v_00_u03b2_1479_, lean_object* v_m_1480_, lean_object* v_inst_1481_, lean_object* v_f_1482_, lean_object* v_xs_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_Vector_mapIdxM(v_n_1477_, v_00_u03b1_1478_, v_00_u03b2_1479_, v_m_1480_, v_inst_1481_, v_f_1482_, v_xs_1483_);
lean_dec(v_n_1477_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Vector_firstM___redArg(lean_object* v_inst_1485_, lean_object* v_f_1486_, lean_object* v_xs_1487_){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1488_ = lean_unsigned_to_nat(0u);
v___x_1489_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_box(0), lean_box(0), lean_box(0), v_inst_1485_, v_f_1486_, v_xs_1487_, v___x_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Vector_firstM(lean_object* v_00_u03b2_1490_, lean_object* v_n_1491_, lean_object* v_00_u03b1_1492_, lean_object* v_m_1493_, lean_object* v_inst_1494_, lean_object* v_f_1495_, lean_object* v_xs_1496_){
_start:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1497_ = lean_unsigned_to_nat(0u);
v___x_1498_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_box(0), lean_box(0), lean_box(0), v_inst_1494_, v_f_1495_, v_xs_1496_, v___x_1497_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l_Vector_firstM___boxed(lean_object* v_00_u03b2_1499_, lean_object* v_n_1500_, lean_object* v_00_u03b1_1501_, lean_object* v_m_1502_, lean_object* v_inst_1503_, lean_object* v_f_1504_, lean_object* v_xs_1505_){
_start:
{
lean_object* v_res_1506_; 
v_res_1506_ = l_Vector_firstM(v_00_u03b2_1499_, v_n_1500_, v_00_u03b1_1501_, v_m_1502_, v_inst_1503_, v_f_1504_, v_xs_1505_);
lean_dec(v_n_1500_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatten___redArg___lam__0(lean_object* v_x_1507_){
_start:
{
lean_inc_ref(v_x_1507_);
return v_x_1507_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatten___redArg___lam__0___boxed(lean_object* v_x_1508_){
_start:
{
lean_object* v_res_1509_; 
v_res_1509_ = l_Vector_flatten___redArg___lam__0(v_x_1508_);
lean_dec_ref(v_x_1508_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatten___redArg(lean_object* v_xs_1514_){
_start:
{
lean_object* v___f_1515_; lean_object* v___x_1516_; size_t v_sz_1517_; size_t v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; uint8_t v___x_1523_; 
v___f_1515_ = ((lean_object*)(l_Vector_flatten___redArg___closed__0));
v___x_1516_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1517_ = lean_array_size(v_xs_1514_);
v___x_1518_ = ((size_t)0ULL);
v___x_1519_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1516_, v___f_1515_, v_sz_1517_, v___x_1518_, v_xs_1514_);
v___x_1520_ = lean_unsigned_to_nat(0u);
v___x_1521_ = ((lean_object*)(l_Vector_flatten___redArg___closed__1));
v___x_1522_ = lean_array_get_size(v___x_1519_);
v___x_1523_ = lean_nat_dec_lt(v___x_1520_, v___x_1522_);
if (v___x_1523_ == 0)
{
lean_dec(v___x_1519_);
return v___x_1521_;
}
else
{
lean_object* v___f_1524_; size_t v___x_1525_; lean_object* v___x_1526_; 
v___f_1524_ = ((lean_object*)(l_Vector_flatten___redArg___closed__2));
v___x_1525_ = lean_usize_of_nat(v___x_1522_);
v___x_1526_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1516_, v___f_1524_, v___x_1519_, v___x_1518_, v___x_1525_, v___x_1521_);
return v___x_1526_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_flatten(lean_object* v_00_u03b1_1527_, lean_object* v_n_1528_, lean_object* v_m_1529_, lean_object* v_xs_1530_){
_start:
{
lean_object* v___f_1531_; lean_object* v___x_1532_; size_t v_sz_1533_; size_t v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; 
v___f_1531_ = ((lean_object*)(l_Vector_flatten___redArg___closed__0));
v___x_1532_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1533_ = lean_array_size(v_xs_1530_);
v___x_1534_ = ((size_t)0ULL);
v___x_1535_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1532_, v___f_1531_, v_sz_1533_, v___x_1534_, v_xs_1530_);
v___x_1536_ = lean_unsigned_to_nat(0u);
v___x_1537_ = ((lean_object*)(l_Vector_flatten___redArg___closed__1));
v___x_1538_ = lean_array_get_size(v___x_1535_);
v___x_1539_ = lean_nat_dec_lt(v___x_1536_, v___x_1538_);
if (v___x_1539_ == 0)
{
lean_dec(v___x_1535_);
return v___x_1537_;
}
else
{
lean_object* v___f_1540_; size_t v___x_1541_; lean_object* v___x_1542_; 
v___f_1540_ = ((lean_object*)(l_Vector_flatten___redArg___closed__2));
v___x_1541_ = lean_usize_of_nat(v___x_1538_);
v___x_1542_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1532_, v___f_1540_, v___x_1535_, v___x_1534_, v___x_1541_, v___x_1537_);
return v___x_1542_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_flatten___boxed(lean_object* v_00_u03b1_1543_, lean_object* v_n_1544_, lean_object* v_m_1545_, lean_object* v_xs_1546_){
_start:
{
lean_object* v_res_1547_; 
v_res_1547_ = l_Vector_flatten(v_00_u03b1_1543_, v_n_1544_, v_m_1545_, v_xs_1546_);
lean_dec(v_m_1545_);
lean_dec(v_n_1544_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMap___redArg___lam__0(lean_object* v_f_1548_, lean_object* v_x1_1549_, lean_object* v_x2_1550_){
_start:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; 
v___x_1551_ = lean_apply_1(v_f_1548_, v_x2_1550_);
v___x_1552_ = l_Array_append___redArg(v_x1_1549_, v___x_1551_);
lean_dec_ref(v___x_1551_);
return v___x_1552_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMap___redArg(lean_object* v_xs_1553_, lean_object* v_f_1554_){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; 
v___x_1555_ = lean_unsigned_to_nat(0u);
v___x_1556_ = ((lean_object*)(l_Vector_flatten___redArg___closed__1));
v___x_1557_ = lean_array_get_size(v_xs_1553_);
v___x_1558_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_1559_ = lean_nat_dec_lt(v___x_1555_, v___x_1557_);
if (v___x_1559_ == 0)
{
lean_dec_ref(v_f_1554_);
lean_dec_ref(v_xs_1553_);
return v___x_1556_;
}
else
{
lean_object* v___f_1560_; size_t v___x_1561_; size_t v___x_1562_; lean_object* v___x_1563_; 
v___f_1560_ = lean_alloc_closure((void*)(l_Vector_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1560_, 0, v_f_1554_);
v___x_1561_ = ((size_t)0ULL);
v___x_1562_ = lean_usize_of_nat(v___x_1557_);
v___x_1563_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1558_, v___f_1560_, v_xs_1553_, v___x_1561_, v___x_1562_, v___x_1556_);
return v___x_1563_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_flatMap(lean_object* v_00_u03b1_1564_, lean_object* v_n_1565_, lean_object* v_00_u03b2_1566_, lean_object* v_m_1567_, lean_object* v_xs_1568_, lean_object* v_f_1569_){
_start:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; uint8_t v___x_1574_; 
v___x_1570_ = lean_unsigned_to_nat(0u);
v___x_1571_ = ((lean_object*)(l_Vector_flatten___redArg___closed__1));
v___x_1572_ = lean_array_get_size(v_xs_1568_);
v___x_1573_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_1574_ = lean_nat_dec_lt(v___x_1570_, v___x_1572_);
if (v___x_1574_ == 0)
{
lean_dec_ref(v_f_1569_);
lean_dec_ref(v_xs_1568_);
return v___x_1571_;
}
else
{
lean_object* v___f_1575_; size_t v___x_1576_; size_t v___x_1577_; lean_object* v___x_1578_; 
v___f_1575_ = lean_alloc_closure((void*)(l_Vector_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1575_, 0, v_f_1569_);
v___x_1576_ = ((size_t)0ULL);
v___x_1577_ = lean_usize_of_nat(v___x_1572_);
v___x_1578_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1573_, v___f_1575_, v_xs_1568_, v___x_1576_, v___x_1577_, v___x_1571_);
return v___x_1578_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_flatMap___boxed(lean_object* v_00_u03b1_1579_, lean_object* v_n_1580_, lean_object* v_00_u03b2_1581_, lean_object* v_m_1582_, lean_object* v_xs_1583_, lean_object* v_f_1584_){
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = l_Vector_flatMap(v_00_u03b1_1579_, v_n_1580_, v_00_u03b2_1581_, v_m_1582_, v_xs_1583_, v_f_1584_);
lean_dec(v_m_1582_);
lean_dec(v_n_1580_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipIdx___redArg(lean_object* v_xs_1586_, lean_object* v_k_1587_){
_start:
{
lean_object* v___x_1588_; 
v___x_1588_ = l_Array_zipIdx___redArg(v_xs_1586_, v_k_1587_);
return v___x_1588_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipIdx___redArg___boxed(lean_object* v_xs_1589_, lean_object* v_k_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_Vector_zipIdx___redArg(v_xs_1589_, v_k_1590_);
lean_dec(v_k_1590_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipIdx(lean_object* v_00_u03b1_1592_, lean_object* v_n_1593_, lean_object* v_xs_1594_, lean_object* v_k_1595_){
_start:
{
lean_object* v___x_1596_; 
v___x_1596_ = l_Array_zipIdx___redArg(v_xs_1594_, v_k_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipIdx___boxed(lean_object* v_00_u03b1_1597_, lean_object* v_n_1598_, lean_object* v_xs_1599_, lean_object* v_k_1600_){
_start:
{
lean_object* v_res_1601_; 
v_res_1601_ = l_Vector_zipIdx(v_00_u03b1_1597_, v_n_1598_, v_xs_1599_, v_k_1600_);
lean_dec(v_k_1600_);
lean_dec(v_n_1598_);
return v_res_1601_;
}
}
LEAN_EXPORT lean_object* l_Vector_zip___redArg(lean_object* v_as_1602_, lean_object* v_bs_1603_){
_start:
{
lean_object* v___x_1604_; 
v___x_1604_ = l_Array_zip___redArg(v_as_1602_, v_bs_1603_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Vector_zip___redArg___boxed(lean_object* v_as_1605_, lean_object* v_bs_1606_){
_start:
{
lean_object* v_res_1607_; 
v_res_1607_ = l_Vector_zip___redArg(v_as_1605_, v_bs_1606_);
lean_dec_ref(v_bs_1606_);
lean_dec_ref(v_as_1605_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l_Vector_zip(lean_object* v_00_u03b1_1608_, lean_object* v_n_1609_, lean_object* v_00_u03b2_1610_, lean_object* v_as_1611_, lean_object* v_bs_1612_){
_start:
{
lean_object* v___x_1613_; 
v___x_1613_ = l_Array_zip___redArg(v_as_1611_, v_bs_1612_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Vector_zip___boxed(lean_object* v_00_u03b1_1614_, lean_object* v_n_1615_, lean_object* v_00_u03b2_1616_, lean_object* v_as_1617_, lean_object* v_bs_1618_){
_start:
{
lean_object* v_res_1619_; 
v_res_1619_ = l_Vector_zip(v_00_u03b1_1614_, v_n_1615_, v_00_u03b2_1616_, v_as_1617_, v_bs_1618_);
lean_dec_ref(v_bs_1618_);
lean_dec_ref(v_as_1617_);
lean_dec(v_n_1615_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipWith___redArg(lean_object* v_f_1620_, lean_object* v_as_1621_, lean_object* v_bs_1622_){
_start:
{
lean_object* v___f_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___f_1623_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1623_, 0, v_f_1620_);
v___x_1624_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_1625_ = lean_unsigned_to_nat(0u);
v___x_1626_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1627_ = l_Array_zipWithMAux___redArg(v___x_1624_, v_as_1621_, v_bs_1622_, v___f_1623_, v___x_1625_, v___x_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipWith(lean_object* v_00_u03b1_1628_, lean_object* v_00_u03b2_1629_, lean_object* v_00_u03c6_1630_, lean_object* v_n_1631_, lean_object* v_f_1632_, lean_object* v_as_1633_, lean_object* v_bs_1634_){
_start:
{
lean_object* v___f_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; 
v___f_1635_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1635_, 0, v_f_1632_);
v___x_1636_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_1637_ = lean_unsigned_to_nat(0u);
v___x_1638_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1639_ = l_Array_zipWithMAux___redArg(v___x_1636_, v_as_1633_, v_bs_1634_, v___f_1635_, v___x_1637_, v___x_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipWith___boxed(lean_object* v_00_u03b1_1640_, lean_object* v_00_u03b2_1641_, lean_object* v_00_u03c6_1642_, lean_object* v_n_1643_, lean_object* v_f_1644_, lean_object* v_as_1645_, lean_object* v_bs_1646_){
_start:
{
lean_object* v_res_1647_; 
v_res_1647_ = l_Vector_zipWith(v_00_u03b1_1640_, v_00_u03b2_1641_, v_00_u03c6_1642_, v_n_1643_, v_f_1644_, v_as_1645_, v_bs_1646_);
lean_dec(v_n_1643_);
return v_res_1647_;
}
}
LEAN_EXPORT lean_object* l_Vector_unzip___redArg(lean_object* v_xs_1648_){
_start:
{
lean_object* v___x_1649_; lean_object* v_fst_1650_; lean_object* v_snd_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1658_; 
v___x_1649_ = l_Array_unzip___redArg(v_xs_1648_);
v_fst_1650_ = lean_ctor_get(v___x_1649_, 0);
v_snd_1651_ = lean_ctor_get(v___x_1649_, 1);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1649_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1653_ = v___x_1649_;
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_snd_1651_);
lean_inc(v_fst_1650_);
lean_dec(v___x_1649_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1656_; 
if (v_isShared_1654_ == 0)
{
v___x_1656_ = v___x_1653_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_fst_1650_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v_snd_1651_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
return v___x_1656_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_unzip___redArg___boxed(lean_object* v_xs_1659_){
_start:
{
lean_object* v_res_1660_; 
v_res_1660_ = l_Vector_unzip___redArg(v_xs_1659_);
lean_dec_ref(v_xs_1659_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_Vector_unzip(lean_object* v_00_u03b1_1661_, lean_object* v_00_u03b2_1662_, lean_object* v_n_1663_, lean_object* v_xs_1664_){
_start:
{
lean_object* v___x_1665_; lean_object* v_fst_1666_; lean_object* v_snd_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1674_; 
v___x_1665_ = l_Array_unzip___redArg(v_xs_1664_);
v_fst_1666_ = lean_ctor_get(v___x_1665_, 0);
v_snd_1667_ = lean_ctor_get(v___x_1665_, 1);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1665_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1669_ = v___x_1665_;
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_snd_1667_);
lean_inc(v_fst_1666_);
lean_dec(v___x_1665_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1672_; 
if (v_isShared_1670_ == 0)
{
v___x_1672_ = v___x_1669_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_fst_1666_);
lean_ctor_set(v_reuseFailAlloc_1673_, 1, v_snd_1667_);
v___x_1672_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
return v___x_1672_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_unzip___boxed(lean_object* v_00_u03b1_1675_, lean_object* v_00_u03b2_1676_, lean_object* v_n_1677_, lean_object* v_xs_1678_){
_start:
{
lean_object* v_res_1679_; 
v_res_1679_ = l_Vector_unzip(v_00_u03b1_1675_, v_00_u03b2_1676_, v_n_1677_, v_xs_1678_);
lean_dec_ref(v_xs_1678_);
lean_dec(v_n_1677_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l_Vector_ofFn___redArg(lean_object* v_n_1680_, lean_object* v_f_1681_){
_start:
{
lean_object* v___x_1682_; 
v___x_1682_ = l_Array_ofFn___redArg(v_n_1680_, v_f_1681_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* l_Vector_ofFn(lean_object* v_n_1683_, lean_object* v_00_u03b1_1684_, lean_object* v_f_1685_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Array_ofFn___redArg(v_n_1683_, v_f_1685_);
return v___x_1686_;
}
}
static lean_object* _init_l_Vector_swap___auto__1(void){
_start:
{
lean_object* v___x_1687_; 
v___x_1687_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1687_;
}
}
static lean_object* _init_l_Vector_swap___auto__3(void){
_start:
{
lean_object* v___x_1688_; 
v___x_1688_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_Vector_swap___redArg(lean_object* v_xs_1689_, lean_object* v_i_1690_, lean_object* v_j_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = lean_array_fswap(v_xs_1689_, v_i_1690_, v_j_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Vector_swap___redArg___boxed(lean_object* v_xs_1693_, lean_object* v_i_1694_, lean_object* v_j_1695_){
_start:
{
lean_object* v_res_1696_; 
v_res_1696_ = l_Vector_swap___redArg(v_xs_1693_, v_i_1694_, v_j_1695_);
lean_dec(v_j_1695_);
lean_dec(v_i_1694_);
return v_res_1696_;
}
}
LEAN_EXPORT lean_object* l_Vector_swap(lean_object* v_00_u03b1_1697_, lean_object* v_n_1698_, lean_object* v_xs_1699_, lean_object* v_i_1700_, lean_object* v_j_1701_, lean_object* v_hi_1702_, lean_object* v_hj_1703_){
_start:
{
lean_object* v___x_1704_; 
v___x_1704_ = lean_array_fswap(v_xs_1699_, v_i_1700_, v_j_1701_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l_Vector_swap___boxed(lean_object* v_00_u03b1_1705_, lean_object* v_n_1706_, lean_object* v_xs_1707_, lean_object* v_i_1708_, lean_object* v_j_1709_, lean_object* v_hi_1710_, lean_object* v_hj_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l_Vector_swap(v_00_u03b1_1705_, v_n_1706_, v_xs_1707_, v_i_1708_, v_j_1709_, v_hi_1710_, v_hj_1711_);
lean_dec(v_j_1709_);
lean_dec(v_i_1708_);
lean_dec(v_n_1706_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___redArg(lean_object* v_xs_1713_, lean_object* v_i_1714_, lean_object* v_j_1715_){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = lean_array_swap(v_xs_1713_, v_i_1714_, v_j_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___redArg___boxed(lean_object* v_xs_1717_, lean_object* v_i_1718_, lean_object* v_j_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l_Vector_swapIfInBounds___redArg(v_xs_1717_, v_i_1718_, v_j_1719_);
lean_dec(v_j_1719_);
lean_dec(v_i_1718_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds(lean_object* v_00_u03b1_1721_, lean_object* v_n_1722_, lean_object* v_xs_1723_, lean_object* v_i_1724_, lean_object* v_j_1725_){
_start:
{
lean_object* v___x_1726_; 
v___x_1726_ = lean_array_swap(v_xs_1723_, v_i_1724_, v_j_1725_);
return v___x_1726_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___boxed(lean_object* v_00_u03b1_1727_, lean_object* v_n_1728_, lean_object* v_xs_1729_, lean_object* v_i_1730_, lean_object* v_j_1731_){
_start:
{
lean_object* v_res_1732_; 
v_res_1732_ = l_Vector_swapIfInBounds(v_00_u03b1_1727_, v_n_1728_, v_xs_1729_, v_i_1730_, v_j_1731_);
lean_dec(v_j_1731_);
lean_dec(v_i_1730_);
lean_dec(v_n_1728_);
return v_res_1732_;
}
}
static lean_object* _init_l_Vector_swapAt___auto__1(void){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt___redArg(lean_object* v_xs_1734_, lean_object* v_i_1735_, lean_object* v_x_1736_){
_start:
{
lean_object* v_xs_1737_; lean_object* v_e_1738_; lean_object* v_xs_x27_1739_; lean_object* v___x_1740_; 
v_xs_1737_ = lean_ensure_exclusive_array(v_xs_1734_);
v_e_1738_ = lean_array_fget_borrowed(v_xs_1737_, v_i_1735_);
v_xs_x27_1739_ = lean_array_fset_exclusive_no_dec(v_xs_1737_, v_i_1735_, v_x_1736_);
v___x_1740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1740_, 0, v_e_1738_);
lean_ctor_set(v___x_1740_, 1, v_xs_x27_1739_);
return v___x_1740_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt___redArg___boxed(lean_object* v_xs_1741_, lean_object* v_i_1742_, lean_object* v_x_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l_Vector_swapAt___redArg(v_xs_1741_, v_i_1742_, v_x_1743_);
lean_dec(v_i_1742_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt(lean_object* v_00_u03b1_1745_, lean_object* v_n_1746_, lean_object* v_xs_1747_, lean_object* v_i_1748_, lean_object* v_x_1749_, lean_object* v_hi_1750_){
_start:
{
lean_object* v_xs_1751_; lean_object* v_e_1752_; lean_object* v_xs_x27_1753_; lean_object* v___x_1754_; 
v_xs_1751_ = lean_ensure_exclusive_array(v_xs_1747_);
v_e_1752_ = lean_array_fget_borrowed(v_xs_1751_, v_i_1748_);
v_xs_x27_1753_ = lean_array_fset_exclusive_no_dec(v_xs_1751_, v_i_1748_, v_x_1749_);
v___x_1754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1754_, 0, v_e_1752_);
lean_ctor_set(v___x_1754_, 1, v_xs_x27_1753_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt___boxed(lean_object* v_00_u03b1_1755_, lean_object* v_n_1756_, lean_object* v_xs_1757_, lean_object* v_i_1758_, lean_object* v_x_1759_, lean_object* v_hi_1760_){
_start:
{
lean_object* v_res_1761_; 
v_res_1761_ = l_Vector_swapAt(v_00_u03b1_1755_, v_n_1756_, v_xs_1757_, v_i_1758_, v_x_1759_, v_hi_1760_);
lean_dec(v_i_1758_);
lean_dec(v_n_1756_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___redArg(lean_object* v_xs_1766_, lean_object* v_i_1767_, lean_object* v_x_1768_){
_start:
{
lean_object* v___x_1769_; uint8_t v___x_1770_; 
v___x_1769_ = lean_array_get_size(v_xs_1766_);
v___x_1770_ = lean_nat_dec_lt(v_i_1767_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_object* v_this_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v_fst_1783_; lean_object* v_snd_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1791_; 
v_this_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_1771_, 0, v_x_1768_);
lean_ctor_set(v_this_1771_, 1, v_xs_1766_);
v___x_1772_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__0));
v___x_1773_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__1));
v___x_1774_ = lean_unsigned_to_nat(468u);
v___x_1775_ = lean_unsigned_to_nat(4u);
v___x_1776_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__2));
v___x_1777_ = l_Nat_reprFast(v_i_1767_);
v___x_1778_ = lean_string_append(v___x_1776_, v___x_1777_);
lean_dec_ref(v___x_1777_);
v___x_1779_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__3));
v___x_1780_ = lean_string_append(v___x_1778_, v___x_1779_);
v___x_1781_ = l_mkPanicMessageWithDecl(v___x_1772_, v___x_1773_, v___x_1774_, v___x_1775_, v___x_1780_);
lean_dec_ref(v___x_1780_);
v___x_1782_ = l_panic___redArg(v_this_1771_, v___x_1781_);
lean_dec_ref_known(v_this_1771_, 2);
v_fst_1783_ = lean_ctor_get(v___x_1782_, 0);
v_snd_1784_ = lean_ctor_get(v___x_1782_, 1);
v_isSharedCheck_1791_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1791_ == 0)
{
v___x_1786_ = v___x_1782_;
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_snd_1784_);
lean_inc(v_fst_1783_);
lean_dec(v___x_1782_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v___x_1789_; 
if (v_isShared_1787_ == 0)
{
v___x_1789_ = v___x_1786_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1790_; 
v_reuseFailAlloc_1790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1790_, 0, v_fst_1783_);
lean_ctor_set(v_reuseFailAlloc_1790_, 1, v_snd_1784_);
v___x_1789_ = v_reuseFailAlloc_1790_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
return v___x_1789_;
}
}
}
else
{
lean_object* v_xs_1792_; lean_object* v_e_1793_; lean_object* v_xs_x27_1794_; lean_object* v___x_1795_; 
v_xs_1792_ = lean_ensure_exclusive_array(v_xs_1766_);
v_e_1793_ = lean_array_fget_borrowed(v_xs_1792_, v_i_1767_);
v_xs_x27_1794_ = lean_array_fset_exclusive_no_dec(v_xs_1792_, v_i_1767_, v_x_1768_);
v___x_1795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1795_, 0, v_e_1793_);
lean_ctor_set(v___x_1795_, 1, v_xs_x27_1794_);
return v___x_1795_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___redArg___boxed(lean_object* v_xs_1796_, lean_object* v_i_1797_, lean_object* v_x_1798_){
_start:
{
lean_object* v_res_1799_; 
v_res_1799_ = l_Vector_swapAt_x21___redArg(v_xs_1796_, v_i_1797_, v_x_1798_);
lean_dec(v_i_1797_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt_x21(lean_object* v_00_u03b1_1800_, lean_object* v_n_1801_, lean_object* v_xs_1802_, lean_object* v_i_1803_, lean_object* v_x_1804_){
_start:
{
lean_object* v___x_1805_; uint8_t v___x_1806_; 
v___x_1805_ = lean_array_get_size(v_xs_1802_);
v___x_1806_ = lean_nat_dec_lt(v_i_1803_, v___x_1805_);
if (v___x_1806_ == 0)
{
lean_object* v_this_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v_fst_1819_; lean_object* v_snd_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1827_; 
v_this_1807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_1807_, 0, v_x_1804_);
lean_ctor_set(v_this_1807_, 1, v_xs_1802_);
v___x_1808_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__0));
v___x_1809_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__1));
v___x_1810_ = lean_unsigned_to_nat(468u);
v___x_1811_ = lean_unsigned_to_nat(4u);
v___x_1812_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__2));
v___x_1813_ = l_Nat_reprFast(v_i_1803_);
v___x_1814_ = lean_string_append(v___x_1812_, v___x_1813_);
lean_dec_ref(v___x_1813_);
v___x_1815_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__3));
v___x_1816_ = lean_string_append(v___x_1814_, v___x_1815_);
v___x_1817_ = l_mkPanicMessageWithDecl(v___x_1808_, v___x_1809_, v___x_1810_, v___x_1811_, v___x_1816_);
lean_dec_ref(v___x_1816_);
v___x_1818_ = l_panic___redArg(v_this_1807_, v___x_1817_);
lean_dec_ref_known(v_this_1807_, 2);
v_fst_1819_ = lean_ctor_get(v___x_1818_, 0);
v_snd_1820_ = lean_ctor_get(v___x_1818_, 1);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___x_1818_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1822_ = v___x_1818_;
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_snd_1820_);
lean_inc(v_fst_1819_);
lean_dec(v___x_1818_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1825_; 
if (v_isShared_1823_ == 0)
{
v___x_1825_ = v___x_1822_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_fst_1819_);
lean_ctor_set(v_reuseFailAlloc_1826_, 1, v_snd_1820_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
}
}
}
else
{
lean_object* v_xs_1828_; lean_object* v_e_1829_; lean_object* v_xs_x27_1830_; lean_object* v___x_1831_; 
v_xs_1828_ = lean_ensure_exclusive_array(v_xs_1802_);
v_e_1829_ = lean_array_fget_borrowed(v_xs_1828_, v_i_1803_);
v_xs_x27_1830_ = lean_array_fset_exclusive_no_dec(v_xs_1828_, v_i_1803_, v_x_1804_);
v___x_1831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1831_, 0, v_e_1829_);
lean_ctor_set(v___x_1831_, 1, v_xs_x27_1830_);
return v___x_1831_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___boxed(lean_object* v_00_u03b1_1832_, lean_object* v_n_1833_, lean_object* v_xs_1834_, lean_object* v_i_1835_, lean_object* v_x_1836_){
_start:
{
lean_object* v_res_1837_; 
v_res_1837_ = l_Vector_swapAt_x21(v_00_u03b1_1832_, v_n_1833_, v_xs_1834_, v_i_1835_, v_x_1836_);
lean_dec(v_i_1835_);
lean_dec(v_n_1833_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l_Vector_range(lean_object* v_n_1838_){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = l_Array_range(v_n_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l_Vector_range_x27(lean_object* v_start_1840_, lean_object* v_size_1841_, lean_object* v_step_1842_){
_start:
{
lean_object* v___x_1843_; 
v___x_1843_ = l_Array_range_x27(v_start_1840_, v_size_1841_, v_step_1842_);
return v___x_1843_;
}
}
LEAN_EXPORT uint8_t l_Vector_isEqv___redArg(lean_object* v_n_1844_, lean_object* v_xs_1845_, lean_object* v_ys_1846_, lean_object* v_r_1847_){
_start:
{
uint8_t v___x_1848_; 
v___x_1848_ = l_Array_isEqvAux___redArg(v_xs_1845_, v_ys_1846_, v_r_1847_, v_n_1844_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l_Vector_isEqv___redArg___boxed(lean_object* v_n_1849_, lean_object* v_xs_1850_, lean_object* v_ys_1851_, lean_object* v_r_1852_){
_start:
{
uint8_t v_res_1853_; lean_object* v_r_1854_; 
v_res_1853_ = l_Vector_isEqv___redArg(v_n_1849_, v_xs_1850_, v_ys_1851_, v_r_1852_);
lean_dec_ref(v_ys_1851_);
lean_dec_ref(v_xs_1850_);
v_r_1854_ = lean_box(v_res_1853_);
return v_r_1854_;
}
}
LEAN_EXPORT uint8_t l_Vector_isEqv(lean_object* v_00_u03b1_1855_, lean_object* v_n_1856_, lean_object* v_xs_1857_, lean_object* v_ys_1858_, lean_object* v_r_1859_){
_start:
{
uint8_t v___x_1860_; 
v___x_1860_ = l_Array_isEqvAux___redArg(v_xs_1857_, v_ys_1858_, v_r_1859_, v_n_1856_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l_Vector_isEqv___boxed(lean_object* v_00_u03b1_1861_, lean_object* v_n_1862_, lean_object* v_xs_1863_, lean_object* v_ys_1864_, lean_object* v_r_1865_){
_start:
{
uint8_t v_res_1866_; lean_object* v_r_1867_; 
v_res_1866_ = l_Vector_isEqv(v_00_u03b1_1861_, v_n_1862_, v_xs_1863_, v_ys_1864_, v_r_1865_);
lean_dec_ref(v_ys_1864_);
lean_dec_ref(v_xs_1863_);
v_r_1867_ = lean_box(v_res_1866_);
return v_r_1867_;
}
}
LEAN_EXPORT uint8_t l_Vector_instBEq___redArg___lam__0(lean_object* v_inst_1868_, lean_object* v_x1_1869_, lean_object* v_x2_1870_){
_start:
{
lean_object* v___x_1871_; uint8_t v___x_1872_; 
v___x_1871_ = lean_apply_2(v_inst_1868_, v_x1_1869_, v_x2_1870_);
v___x_1872_ = lean_unbox(v___x_1871_);
return v___x_1872_;
}
}
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg___lam__0___boxed(lean_object* v_inst_1873_, lean_object* v_x1_1874_, lean_object* v_x2_1875_){
_start:
{
uint8_t v_res_1876_; lean_object* v_r_1877_; 
v_res_1876_ = l_Vector_instBEq___redArg___lam__0(v_inst_1873_, v_x1_1874_, v_x2_1875_);
v_r_1877_ = lean_box(v_res_1876_);
return v_r_1877_;
}
}
LEAN_EXPORT uint8_t l_Vector_instBEq___redArg___lam__1(lean_object* v___f_1878_, lean_object* v_n_1879_, lean_object* v_xs_1880_, lean_object* v_ys_1881_){
_start:
{
uint8_t v___x_1882_; 
v___x_1882_ = l_Array_isEqvAux___redArg(v_xs_1880_, v_ys_1881_, v___f_1878_, v_n_1879_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg___lam__1___boxed(lean_object* v___f_1883_, lean_object* v_n_1884_, lean_object* v_xs_1885_, lean_object* v_ys_1886_){
_start:
{
uint8_t v_res_1887_; lean_object* v_r_1888_; 
v_res_1887_ = l_Vector_instBEq___redArg___lam__1(v___f_1883_, v_n_1884_, v_xs_1885_, v_ys_1886_);
lean_dec_ref(v_ys_1886_);
lean_dec_ref(v_xs_1885_);
v_r_1888_ = lean_box(v_res_1887_);
return v_r_1888_;
}
}
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg(lean_object* v_n_1889_, lean_object* v_inst_1890_){
_start:
{
lean_object* v___f_1891_; lean_object* v___f_1892_; 
v___f_1891_ = lean_alloc_closure((void*)(l_Vector_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1891_, 0, v_inst_1890_);
v___f_1892_ = lean_alloc_closure((void*)(l_Vector_instBEq___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1892_, 0, v___f_1891_);
lean_closure_set(v___f_1892_, 1, v_n_1889_);
return v___f_1892_;
}
}
LEAN_EXPORT lean_object* l_Vector_instBEq(lean_object* v_00_u03b1_1893_, lean_object* v_n_1894_, lean_object* v_inst_1895_){
_start:
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Vector_instBEq___redArg(v_n_1894_, v_inst_1895_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_Vector_reverse___redArg(lean_object* v_xs_1897_){
_start:
{
lean_object* v___x_1898_; 
v___x_1898_ = l_Array_reverse___redArg(v_xs_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l_Vector_reverse(lean_object* v_00_u03b1_1899_, lean_object* v_n_1900_, lean_object* v_xs_1901_){
_start:
{
lean_object* v___x_1902_; 
v___x_1902_ = l_Array_reverse___redArg(v_xs_1901_);
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l_Vector_reverse___boxed(lean_object* v_00_u03b1_1903_, lean_object* v_n_1904_, lean_object* v_xs_1905_){
_start:
{
lean_object* v_res_1906_; 
v_res_1906_ = l_Vector_reverse(v_00_u03b1_1903_, v_n_1904_, v_xs_1905_);
lean_dec(v_n_1904_);
return v_res_1906_;
}
}
static lean_object* _init_l_Vector_eraseIdx___auto__1(void){
_start:
{
lean_object* v___x_1907_; 
v___x_1907_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx___redArg(lean_object* v_xs_1908_, lean_object* v_i_1909_){
_start:
{
lean_object* v___x_1910_; 
v___x_1910_ = l_Array_eraseIdx___redArg(v_xs_1908_, v_i_1909_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx(lean_object* v_00_u03b1_1911_, lean_object* v_n_1912_, lean_object* v_xs_1913_, lean_object* v_i_1914_, lean_object* v_h_1915_){
_start:
{
lean_object* v___x_1916_; 
v___x_1916_ = l_Array_eraseIdx___redArg(v_xs_1913_, v_i_1914_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx___boxed(lean_object* v_00_u03b1_1917_, lean_object* v_n_1918_, lean_object* v_xs_1919_, lean_object* v_i_1920_, lean_object* v_h_1921_){
_start:
{
lean_object* v_res_1922_; 
v_res_1922_ = l_Vector_eraseIdx(v_00_u03b1_1917_, v_n_1918_, v_xs_1919_, v_i_1920_, v_h_1921_);
lean_dec(v_n_1918_);
return v_res_1922_;
}
}
static lean_object* _init_l_Vector_eraseIdx_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v___x_1926_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__2));
v___x_1927_ = lean_unsigned_to_nat(4u);
v___x_1928_ = lean_unsigned_to_nat(444u);
v___x_1929_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__1));
v___x_1930_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__0));
v___x_1931_ = l_mkPanicMessageWithDecl(v___x_1930_, v___x_1929_, v___x_1928_, v___x_1927_, v___x_1926_);
return v___x_1931_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___redArg(lean_object* v_n_1932_, lean_object* v_xs_1933_, lean_object* v_i_1934_){
_start:
{
uint8_t v___x_1935_; 
v___x_1935_ = lean_nat_dec_lt(v_i_1934_, v_n_1932_);
if (v___x_1935_ == 0)
{
lean_object* v_this_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
lean_dec(v_i_1934_);
v_this_1936_ = lean_array_pop(v_xs_1933_);
v___x_1937_ = lean_obj_once(&l_Vector_eraseIdx_x21___redArg___closed__3, &l_Vector_eraseIdx_x21___redArg___closed__3_once, _init_l_Vector_eraseIdx_x21___redArg___closed__3);
v___x_1938_ = l_panic___redArg(v_this_1936_, v___x_1937_);
lean_dec_ref(v_this_1936_);
return v___x_1938_;
}
else
{
lean_object* v___x_1939_; 
v___x_1939_ = l_Array_eraseIdx___redArg(v_xs_1933_, v_i_1934_);
return v___x_1939_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___redArg___boxed(lean_object* v_n_1940_, lean_object* v_xs_1941_, lean_object* v_i_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l_Vector_eraseIdx_x21___redArg(v_n_1940_, v_xs_1941_, v_i_1942_);
lean_dec(v_n_1940_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21(lean_object* v_00_u03b1_1944_, lean_object* v_n_1945_, lean_object* v_xs_1946_, lean_object* v_i_1947_){
_start:
{
uint8_t v___x_1948_; 
v___x_1948_ = lean_nat_dec_lt(v_i_1947_, v_n_1945_);
if (v___x_1948_ == 0)
{
lean_object* v_this_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
lean_dec(v_i_1947_);
v_this_1949_ = lean_array_pop(v_xs_1946_);
v___x_1950_ = lean_obj_once(&l_Vector_eraseIdx_x21___redArg___closed__3, &l_Vector_eraseIdx_x21___redArg___closed__3_once, _init_l_Vector_eraseIdx_x21___redArg___closed__3);
v___x_1951_ = l_panic___redArg(v_this_1949_, v___x_1950_);
lean_dec_ref(v_this_1949_);
return v___x_1951_;
}
else
{
lean_object* v___x_1952_; 
v___x_1952_ = l_Array_eraseIdx___redArg(v_xs_1946_, v_i_1947_);
return v___x_1952_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___boxed(lean_object* v_00_u03b1_1953_, lean_object* v_n_1954_, lean_object* v_xs_1955_, lean_object* v_i_1956_){
_start:
{
lean_object* v_res_1957_; 
v_res_1957_ = l_Vector_eraseIdx_x21(v_00_u03b1_1953_, v_n_1954_, v_xs_1955_, v_i_1956_);
lean_dec(v_n_1954_);
return v_res_1957_;
}
}
static lean_object* _init_l_Vector_insertIdx___auto__1(void){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx___redArg(lean_object* v_xs_1959_, lean_object* v_i_1960_, lean_object* v_x_1961_){
_start:
{
lean_object* v_j_1962_; lean_object* v_as_1963_; lean_object* v___x_1964_; 
v_j_1962_ = lean_array_get_size(v_xs_1959_);
v_as_1963_ = lean_array_push(v_xs_1959_, v_x_1961_);
v___x_1964_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v_i_1960_, v_as_1963_, v_j_1962_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx___redArg___boxed(lean_object* v_xs_1965_, lean_object* v_i_1966_, lean_object* v_x_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_Vector_insertIdx___redArg(v_xs_1965_, v_i_1966_, v_x_1967_);
lean_dec(v_i_1966_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx(lean_object* v_00_u03b1_1969_, lean_object* v_n_1970_, lean_object* v_xs_1971_, lean_object* v_i_1972_, lean_object* v_x_1973_, lean_object* v_h_1974_){
_start:
{
lean_object* v_j_1975_; lean_object* v_as_1976_; lean_object* v___x_1977_; 
v_j_1975_ = lean_array_get_size(v_xs_1971_);
v_as_1976_ = lean_array_push(v_xs_1971_, v_x_1973_);
v___x_1977_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v_i_1972_, v_as_1976_, v_j_1975_);
return v___x_1977_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx___boxed(lean_object* v_00_u03b1_1978_, lean_object* v_n_1979_, lean_object* v_xs_1980_, lean_object* v_i_1981_, lean_object* v_x_1982_, lean_object* v_h_1983_){
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l_Vector_insertIdx(v_00_u03b1_1978_, v_n_1979_, v_xs_1980_, v_i_1981_, v_x_1982_, v_h_1983_);
lean_dec(v_i_1981_);
lean_dec(v_n_1979_);
return v_res_1984_;
}
}
static lean_object* _init_l_Vector_insertIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1986_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__2));
v___x_1987_ = lean_unsigned_to_nat(4u);
v___x_1988_ = lean_unsigned_to_nat(457u);
v___x_1989_ = ((lean_object*)(l_Vector_insertIdx_x21___redArg___closed__0));
v___x_1990_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__0));
v___x_1991_ = l_mkPanicMessageWithDecl(v___x_1990_, v___x_1989_, v___x_1988_, v___x_1987_, v___x_1986_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___redArg(lean_object* v_n_1992_, lean_object* v_xs_1993_, lean_object* v_i_1994_, lean_object* v_x_1995_){
_start:
{
uint8_t v___x_1996_; 
v___x_1996_ = lean_nat_dec_le(v_i_1994_, v_n_1992_);
if (v___x_1996_ == 0)
{
lean_object* v_this_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; 
v_this_1997_ = lean_array_push(v_xs_1993_, v_x_1995_);
v___x_1998_ = lean_obj_once(&l_Vector_insertIdx_x21___redArg___closed__1, &l_Vector_insertIdx_x21___redArg___closed__1_once, _init_l_Vector_insertIdx_x21___redArg___closed__1);
v___x_1999_ = l_panic___redArg(v_this_1997_, v___x_1998_);
lean_dec_ref(v_this_1997_);
return v___x_1999_;
}
else
{
lean_object* v_j_2000_; lean_object* v_as_2001_; lean_object* v___x_2002_; 
v_j_2000_ = lean_array_get_size(v_xs_1993_);
v_as_2001_ = lean_array_push(v_xs_1993_, v_x_1995_);
v___x_2002_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v_i_1994_, v_as_2001_, v_j_2000_);
return v___x_2002_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___redArg___boxed(lean_object* v_n_2003_, lean_object* v_xs_2004_, lean_object* v_i_2005_, lean_object* v_x_2006_){
_start:
{
lean_object* v_res_2007_; 
v_res_2007_ = l_Vector_insertIdx_x21___redArg(v_n_2003_, v_xs_2004_, v_i_2005_, v_x_2006_);
lean_dec(v_i_2005_);
lean_dec(v_n_2003_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21(lean_object* v_00_u03b1_2008_, lean_object* v_n_2009_, lean_object* v_xs_2010_, lean_object* v_i_2011_, lean_object* v_x_2012_){
_start:
{
uint8_t v___x_2013_; 
v___x_2013_ = lean_nat_dec_le(v_i_2011_, v_n_2009_);
if (v___x_2013_ == 0)
{
lean_object* v_this_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; 
v_this_2014_ = lean_array_push(v_xs_2010_, v_x_2012_);
v___x_2015_ = lean_obj_once(&l_Vector_insertIdx_x21___redArg___closed__1, &l_Vector_insertIdx_x21___redArg___closed__1_once, _init_l_Vector_insertIdx_x21___redArg___closed__1);
v___x_2016_ = l_panic___redArg(v_this_2014_, v___x_2015_);
lean_dec_ref(v_this_2014_);
return v___x_2016_;
}
else
{
lean_object* v_j_2017_; lean_object* v_as_2018_; lean_object* v___x_2019_; 
v_j_2017_ = lean_array_get_size(v_xs_2010_);
v_as_2018_ = lean_array_push(v_xs_2010_, v_x_2012_);
v___x_2019_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v_i_2011_, v_as_2018_, v_j_2017_);
return v___x_2019_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___boxed(lean_object* v_00_u03b1_2020_, lean_object* v_n_2021_, lean_object* v_xs_2022_, lean_object* v_i_2023_, lean_object* v_x_2024_){
_start:
{
lean_object* v_res_2025_; 
v_res_2025_ = l_Vector_insertIdx_x21(v_00_u03b1_2020_, v_n_2021_, v_xs_2022_, v_i_2023_, v_x_2024_);
lean_dec(v_i_2023_);
lean_dec(v_n_2021_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l_Vector_tail___redArg(lean_object* v_n_2026_, lean_object* v_xs_2027_){
_start:
{
lean_object* v___x_2028_; lean_object* v___x_2029_; 
v___x_2028_ = lean_unsigned_to_nat(1u);
v___x_2029_ = l_Array_extract___redArg(v_xs_2027_, v___x_2028_, v_n_2026_);
return v___x_2029_;
}
}
LEAN_EXPORT lean_object* l_Vector_tail___redArg___boxed(lean_object* v_n_2030_, lean_object* v_xs_2031_){
_start:
{
lean_object* v_res_2032_; 
v_res_2032_ = l_Vector_tail___redArg(v_n_2030_, v_xs_2031_);
lean_dec_ref(v_xs_2031_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l_Vector_tail(lean_object* v_00_u03b1_2033_, lean_object* v_n_2034_, lean_object* v_xs_2035_){
_start:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2036_ = lean_unsigned_to_nat(1u);
v___x_2037_ = l_Array_extract___redArg(v_xs_2035_, v___x_2036_, v_n_2034_);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l_Vector_tail___boxed(lean_object* v_00_u03b1_2038_, lean_object* v_n_2039_, lean_object* v_xs_2040_){
_start:
{
lean_object* v_res_2041_; 
v_res_2041_ = l_Vector_tail(v_00_u03b1_2038_, v_n_2039_, v_xs_2040_);
lean_dec_ref(v_xs_2040_);
return v_res_2041_;
}
}
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___redArg(lean_object* v_inst_2042_, lean_object* v_xs_2043_, lean_object* v_x_2044_){
_start:
{
lean_object* v___x_2045_; 
v___x_2045_ = l_Array_finIdxOf_x3f___redArg(v_inst_2042_, v_xs_2043_, v_x_2044_);
if (!lean_is_scalar(v___x_2045_))
{
lean_object* v_val_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2053_; 
v_val_2046_ = lean_ctor_get(v___x_2045_, 0);
v_isSharedCheck_2053_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_2048_ = v___x_2045_;
v_isShared_2049_ = v_isSharedCheck_2053_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_val_2046_);
lean_dec(v___x_2045_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2053_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___x_2051_; 
if (v_isShared_2049_ == 0)
{
v___x_2051_ = v___x_2048_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v_val_2046_);
v___x_2051_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
return v___x_2051_;
}
}
}
else
{
return v___x_2045_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___redArg___boxed(lean_object* v_inst_2054_, lean_object* v_xs_2055_, lean_object* v_x_2056_){
_start:
{
lean_object* v_res_2057_; 
v_res_2057_ = l_Vector_finIdxOf_x3f___redArg(v_inst_2054_, v_xs_2055_, v_x_2056_);
lean_dec_ref(v_xs_2055_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f(lean_object* v_00_u03b1_2058_, lean_object* v_n_2059_, lean_object* v_inst_2060_, lean_object* v_xs_2061_, lean_object* v_x_2062_){
_start:
{
lean_object* v___x_2063_; 
v___x_2063_ = l_Array_finIdxOf_x3f___redArg(v_inst_2060_, v_xs_2061_, v_x_2062_);
if (!lean_is_scalar(v___x_2063_))
{
lean_object* v_val_2064_; lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2071_; 
v_val_2064_ = lean_ctor_get(v___x_2063_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2063_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2066_ = v___x_2063_;
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
else
{
lean_inc(v_val_2064_);
lean_dec(v___x_2063_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___x_2069_; 
if (v_isShared_2067_ == 0)
{
v___x_2069_ = v___x_2066_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_val_2064_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
else
{
return v___x_2063_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___boxed(lean_object* v_00_u03b1_2072_, lean_object* v_n_2073_, lean_object* v_inst_2074_, lean_object* v_xs_2075_, lean_object* v_x_2076_){
_start:
{
lean_object* v_res_2077_; 
v_res_2077_ = l_Vector_finIdxOf_x3f(v_00_u03b1_2072_, v_n_2073_, v_inst_2074_, v_xs_2075_, v_x_2076_);
lean_dec_ref(v_xs_2075_);
lean_dec(v_n_2073_);
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___redArg(lean_object* v_p_2078_, lean_object* v_xs_2079_){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2080_ = lean_unsigned_to_nat(0u);
v___x_2081_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v_p_2078_, v_xs_2079_, v___x_2080_);
if (!lean_is_scalar(v___x_2081_))
{
lean_object* v_val_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2089_; 
v_val_2082_ = lean_ctor_get(v___x_2081_, 0);
v_isSharedCheck_2089_ = !lean_is_exclusive(v___x_2081_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2084_ = v___x_2081_;
v_isShared_2085_ = v_isSharedCheck_2089_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_val_2082_);
lean_dec(v___x_2081_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2089_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
lean_object* v___x_2087_; 
if (v_isShared_2085_ == 0)
{
v___x_2087_ = v___x_2084_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v_val_2082_);
v___x_2087_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
return v___x_2087_;
}
}
}
else
{
return v___x_2081_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___redArg___boxed(lean_object* v_p_2090_, lean_object* v_xs_2091_){
_start:
{
lean_object* v_res_2092_; 
v_res_2092_ = l_Vector_findFinIdx_x3f___redArg(v_p_2090_, v_xs_2091_);
lean_dec_ref(v_xs_2091_);
return v_res_2092_;
}
}
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f(lean_object* v_00_u03b1_2093_, lean_object* v_n_2094_, lean_object* v_p_2095_, lean_object* v_xs_2096_){
_start:
{
lean_object* v___x_2097_; lean_object* v___x_2098_; 
v___x_2097_ = lean_unsigned_to_nat(0u);
v___x_2098_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v_p_2095_, v_xs_2096_, v___x_2097_);
if (!lean_is_scalar(v___x_2098_))
{
lean_object* v_val_2099_; lean_object* v___x_2101_; uint8_t v_isShared_2102_; uint8_t v_isSharedCheck_2106_; 
v_val_2099_ = lean_ctor_get(v___x_2098_, 0);
v_isSharedCheck_2106_ = !lean_is_exclusive(v___x_2098_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2101_ = v___x_2098_;
v_isShared_2102_ = v_isSharedCheck_2106_;
goto v_resetjp_2100_;
}
else
{
lean_inc(v_val_2099_);
lean_dec(v___x_2098_);
v___x_2101_ = lean_box(0);
v_isShared_2102_ = v_isSharedCheck_2106_;
goto v_resetjp_2100_;
}
v_resetjp_2100_:
{
lean_object* v___x_2104_; 
if (v_isShared_2102_ == 0)
{
v___x_2104_ = v___x_2101_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_val_2099_);
v___x_2104_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
return v___x_2104_;
}
}
}
else
{
return v___x_2098_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___boxed(lean_object* v_00_u03b1_2107_, lean_object* v_n_2108_, lean_object* v_p_2109_, lean_object* v_xs_2110_){
_start:
{
lean_object* v_res_2111_; 
v_res_2111_ = l_Vector_findFinIdx_x3f(v_00_u03b1_2107_, v_n_2108_, v_p_2109_, v_xs_2110_);
lean_dec_ref(v_xs_2110_);
lean_dec(v_n_2108_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__0(lean_object* v_toPure_2112_, lean_object* v_____s_2113_){
_start:
{
lean_object* v_fst_2114_; 
v_fst_2114_ = lean_ctor_get(v_____s_2113_, 0);
lean_inc(v_fst_2114_);
lean_dec_ref(v_____s_2113_);
if (!lean_is_scalar(v_fst_2114_))
{
lean_object* v_val_2117_; lean_object* v___x_2118_; 
v_val_2117_ = lean_ctor_get(v_fst_2114_, 0);
lean_inc(v_val_2117_);
lean_dec_ref_known(v_fst_2114_, 1);
v___x_2118_ = lean_apply_2(v_toPure_2112_, lean_box(0), v_val_2117_);
return v___x_2118_;
}
else
{
lean_object* v___x_2115_; lean_object* v___x_2116_; 
v___x_2115_ = lean_box(0);
v___x_2116_ = lean_apply_2(v_toPure_2112_, lean_box(0), v___x_2115_);
return v___x_2116_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__1(lean_object* v___x_2119_, lean_object* v_toPure_2120_, lean_object* v_a_2121_, lean_object* v___x_2122_, uint8_t v_____do__lift_2123_){
_start:
{
if (v_____do__lift_2123_ == 0)
{
lean_object* v___x_2124_; lean_object* v___x_2125_; 
lean_dec(v_a_2121_);
v___x_2124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2124_, 0, v___x_2119_);
v___x_2125_ = lean_apply_2(v_toPure_2120_, lean_box(0), v___x_2124_);
return v___x_2125_;
}
else
{
lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; 
lean_dec_ref(v___x_2119_);
v___x_2126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2126_, 0, v_a_2121_);
v___x_2127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2126_);
v___x_2128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2128_, 0, v___x_2127_);
lean_ctor_set(v___x_2128_, 1, v___x_2122_);
v___x_2129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2128_);
v___x_2130_ = lean_apply_2(v_toPure_2120_, lean_box(0), v___x_2129_);
return v___x_2130_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__1___boxed(lean_object* v___x_2131_, lean_object* v_toPure_2132_, lean_object* v_a_2133_, lean_object* v___x_2134_, lean_object* v_____do__lift_2135_){
_start:
{
uint8_t v_____do__lift_124__boxed_2136_; lean_object* v_res_2137_; 
v_____do__lift_124__boxed_2136_ = lean_unbox(v_____do__lift_2135_);
v_res_2137_ = l_Vector_findM_x3f___redArg___lam__1(v___x_2131_, v_toPure_2132_, v_a_2133_, v___x_2134_, v_____do__lift_124__boxed_2136_);
return v_res_2137_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__2(lean_object* v___x_2138_, lean_object* v_toPure_2139_, lean_object* v___x_2140_, lean_object* v_f_2141_, lean_object* v_toBind_2142_, lean_object* v_a_2143_, lean_object* v_x_2144_, lean_object* v___y_2145_){
_start:
{
lean_object* v___f_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
lean_inc(v_a_2143_);
v___f_2146_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2146_, 0, v___x_2138_);
lean_closure_set(v___f_2146_, 1, v_toPure_2139_);
lean_closure_set(v___f_2146_, 2, v_a_2143_);
lean_closure_set(v___f_2146_, 3, v___x_2140_);
v___x_2147_ = lean_apply_1(v_f_2141_, v_a_2143_);
v___x_2148_ = lean_apply_4(v_toBind_2142_, lean_box(0), lean_box(0), v___x_2147_, v___f_2146_);
return v___x_2148_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__2___boxed(lean_object* v___x_2149_, lean_object* v_toPure_2150_, lean_object* v___x_2151_, lean_object* v_f_2152_, lean_object* v_toBind_2153_, lean_object* v_a_2154_, lean_object* v_x_2155_, lean_object* v___y_2156_){
_start:
{
lean_object* v_res_2157_; 
v_res_2157_ = l_Vector_findM_x3f___redArg___lam__2(v___x_2149_, v_toPure_2150_, v___x_2151_, v_f_2152_, v_toBind_2153_, v_a_2154_, v_x_2155_, v___y_2156_);
lean_dec_ref(v___y_2156_);
return v_res_2157_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg(lean_object* v_inst_2161_, lean_object* v_f_2162_, lean_object* v_as_2163_){
_start:
{
lean_object* v_toApplicative_2164_; lean_object* v_toBind_2165_; lean_object* v_toPure_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___f_2169_; lean_object* v___f_2170_; size_t v_sz_2171_; size_t v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; 
v_toApplicative_2164_ = lean_ctor_get(v_inst_2161_, 0);
v_toBind_2165_ = lean_ctor_get(v_inst_2161_, 1);
lean_inc_n(v_toBind_2165_, 2);
v_toPure_2166_ = lean_ctor_get(v_toApplicative_2164_, 1);
v___x_2167_ = lean_box(0);
v___x_2168_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_2166_, 2);
v___f_2169_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2169_, 0, v_toPure_2166_);
v___f_2170_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_2170_, 0, v___x_2168_);
lean_closure_set(v___f_2170_, 1, v_toPure_2166_);
lean_closure_set(v___f_2170_, 2, v___x_2167_);
lean_closure_set(v___f_2170_, 3, v_f_2162_);
lean_closure_set(v___f_2170_, 4, v_toBind_2165_);
v_sz_2171_ = lean_array_size(v_as_2163_);
v___x_2172_ = ((size_t)0ULL);
v___x_2173_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2161_, v_as_2163_, v___f_2170_, v_sz_2171_, v___x_2172_, v___x_2168_);
v___x_2174_ = lean_apply_4(v_toBind_2165_, lean_box(0), lean_box(0), v___x_2173_, v___f_2169_);
return v___x_2174_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f(lean_object* v_n_2175_, lean_object* v_00_u03b1_2176_, lean_object* v_m_2177_, lean_object* v_inst_2178_, lean_object* v_f_2179_, lean_object* v_as_2180_){
_start:
{
lean_object* v_toApplicative_2181_; lean_object* v_toBind_2182_; lean_object* v_toPure_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___f_2186_; lean_object* v___f_2187_; size_t v_sz_2188_; size_t v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; 
v_toApplicative_2181_ = lean_ctor_get(v_inst_2178_, 0);
v_toBind_2182_ = lean_ctor_get(v_inst_2178_, 1);
lean_inc_n(v_toBind_2182_, 2);
v_toPure_2183_ = lean_ctor_get(v_toApplicative_2181_, 1);
v___x_2184_ = lean_box(0);
v___x_2185_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_2183_, 2);
v___f_2186_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2186_, 0, v_toPure_2183_);
v___f_2187_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_2187_, 0, v___x_2185_);
lean_closure_set(v___f_2187_, 1, v_toPure_2183_);
lean_closure_set(v___f_2187_, 2, v___x_2184_);
lean_closure_set(v___f_2187_, 3, v_f_2179_);
lean_closure_set(v___f_2187_, 4, v_toBind_2182_);
v_sz_2188_ = lean_array_size(v_as_2180_);
v___x_2189_ = ((size_t)0ULL);
v___x_2190_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2178_, v_as_2180_, v___f_2187_, v_sz_2188_, v___x_2189_, v___x_2185_);
v___x_2191_ = lean_apply_4(v_toBind_2182_, lean_box(0), lean_box(0), v___x_2190_, v___f_2186_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___boxed(lean_object* v_n_2192_, lean_object* v_00_u03b1_2193_, lean_object* v_m_2194_, lean_object* v_inst_2195_, lean_object* v_f_2196_, lean_object* v_as_2197_){
_start:
{
lean_object* v_res_2198_; 
v_res_2198_ = l_Vector_findM_x3f(v_n_2192_, v_00_u03b1_2193_, v_m_2194_, v_inst_2195_, v_f_2196_, v_as_2197_);
lean_dec(v_n_2192_);
return v_res_2198_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__1(lean_object* v___x_2199_, lean_object* v_toPure_2200_, lean_object* v___x_2201_, lean_object* v_____do__lift_2202_){
_start:
{
if (!lean_is_scalar(v_____do__lift_2202_))
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
lean_dec_ref(v___x_2199_);
v___x_2205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2205_, 0, v_____do__lift_2202_);
v___x_2206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2206_, 0, v___x_2205_);
lean_ctor_set(v___x_2206_, 1, v___x_2201_);
v___x_2207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2206_);
v___x_2208_ = lean_apply_2(v_toPure_2200_, lean_box(0), v___x_2207_);
return v___x_2208_;
}
else
{
lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2199_);
v___x_2204_ = lean_apply_2(v_toPure_2200_, lean_box(0), v___x_2203_);
return v___x_2204_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__0(lean_object* v_f_2209_, lean_object* v_toBind_2210_, lean_object* v___f_2211_, lean_object* v_a_2212_, lean_object* v_x_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = lean_apply_1(v_f_2209_, v_a_2212_);
v___x_2216_ = lean_apply_4(v_toBind_2210_, lean_box(0), lean_box(0), v___x_2215_, v___f_2211_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__0___boxed(lean_object* v_f_2217_, lean_object* v_toBind_2218_, lean_object* v___f_2219_, lean_object* v_a_2220_, lean_object* v_x_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l_Vector_findSomeM_x3f___redArg___lam__0(v_f_2217_, v_toBind_2218_, v___f_2219_, v_a_2220_, v_x_2221_, v___y_2222_);
lean_dec_ref(v___y_2222_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg(lean_object* v_inst_2224_, lean_object* v_f_2225_, lean_object* v_as_2226_){
_start:
{
lean_object* v_toApplicative_2227_; lean_object* v_toBind_2228_; lean_object* v_toPure_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___f_2232_; lean_object* v___f_2233_; lean_object* v___f_2234_; size_t v_sz_2235_; size_t v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; 
v_toApplicative_2227_ = lean_ctor_get(v_inst_2224_, 0);
v_toBind_2228_ = lean_ctor_get(v_inst_2224_, 1);
lean_inc_n(v_toBind_2228_, 2);
v_toPure_2229_ = lean_ctor_get(v_toApplicative_2227_, 1);
v___x_2230_ = lean_box(0);
v___x_2231_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_2229_, 2);
v___f_2232_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2232_, 0, v_toPure_2229_);
v___f_2233_ = lean_alloc_closure((void*)(l_Vector_findSomeM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2233_, 0, v___x_2231_);
lean_closure_set(v___f_2233_, 1, v_toPure_2229_);
lean_closure_set(v___f_2233_, 2, v___x_2230_);
v___f_2234_ = lean_alloc_closure((void*)(l_Vector_findSomeM_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2234_, 0, v_f_2225_);
lean_closure_set(v___f_2234_, 1, v_toBind_2228_);
lean_closure_set(v___f_2234_, 2, v___f_2233_);
v_sz_2235_ = lean_array_size(v_as_2226_);
v___x_2236_ = ((size_t)0ULL);
v___x_2237_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2224_, v_as_2226_, v___f_2234_, v_sz_2235_, v___x_2236_, v___x_2231_);
v___x_2238_ = lean_apply_4(v_toBind_2228_, lean_box(0), lean_box(0), v___x_2237_, v___f_2232_);
return v___x_2238_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f(lean_object* v_m_2239_, lean_object* v_00_u03b1_2240_, lean_object* v_00_u03b2_2241_, lean_object* v_n_2242_, lean_object* v_inst_2243_, lean_object* v_f_2244_, lean_object* v_as_2245_){
_start:
{
lean_object* v_toApplicative_2246_; lean_object* v_toBind_2247_; lean_object* v_toPure_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___f_2251_; lean_object* v___f_2252_; lean_object* v___f_2253_; size_t v_sz_2254_; size_t v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; 
v_toApplicative_2246_ = lean_ctor_get(v_inst_2243_, 0);
v_toBind_2247_ = lean_ctor_get(v_inst_2243_, 1);
lean_inc_n(v_toBind_2247_, 2);
v_toPure_2248_ = lean_ctor_get(v_toApplicative_2246_, 1);
v___x_2249_ = lean_box(0);
v___x_2250_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_2248_, 2);
v___f_2251_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2251_, 0, v_toPure_2248_);
v___f_2252_ = lean_alloc_closure((void*)(l_Vector_findSomeM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2252_, 0, v___x_2250_);
lean_closure_set(v___f_2252_, 1, v_toPure_2248_);
lean_closure_set(v___f_2252_, 2, v___x_2249_);
v___f_2253_ = lean_alloc_closure((void*)(l_Vector_findSomeM_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2253_, 0, v_f_2244_);
lean_closure_set(v___f_2253_, 1, v_toBind_2247_);
lean_closure_set(v___f_2253_, 2, v___f_2252_);
v_sz_2254_ = lean_array_size(v_as_2245_);
v___x_2255_ = ((size_t)0ULL);
v___x_2256_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2243_, v_as_2245_, v___f_2253_, v_sz_2254_, v___x_2255_, v___x_2250_);
v___x_2257_ = lean_apply_4(v_toBind_2247_, lean_box(0), lean_box(0), v___x_2256_, v___f_2251_);
return v___x_2257_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___boxed(lean_object* v_m_2258_, lean_object* v_00_u03b1_2259_, lean_object* v_00_u03b2_2260_, lean_object* v_n_2261_, lean_object* v_inst_2262_, lean_object* v_f_2263_, lean_object* v_as_2264_){
_start:
{
lean_object* v_res_2265_; 
v_res_2265_ = l_Vector_findSomeM_x3f(v_m_2258_, v_00_u03b1_2259_, v_00_u03b2_2260_, v_n_2261_, v_inst_2262_, v_f_2263_, v_as_2264_);
lean_dec(v_n_2261_);
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__0(lean_object* v_toPure_2266_, lean_object* v_a_2267_, uint8_t v_____do__lift_2268_){
_start:
{
if (v_____do__lift_2268_ == 0)
{
lean_object* v___x_2269_; lean_object* v___x_2270_; 
lean_dec(v_a_2267_);
v___x_2269_ = lean_box(0);
v___x_2270_ = lean_apply_2(v_toPure_2266_, lean_box(0), v___x_2269_);
return v___x_2270_;
}
else
{
lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2271_, 0, v_a_2267_);
v___x_2272_ = lean_apply_2(v_toPure_2266_, lean_box(0), v___x_2271_);
return v___x_2272_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_2273_, lean_object* v_a_2274_, lean_object* v_____do__lift_2275_){
_start:
{
uint8_t v_____do__lift_50__boxed_2276_; lean_object* v_res_2277_; 
v_____do__lift_50__boxed_2276_ = lean_unbox(v_____do__lift_2275_);
v_res_2277_ = l_Vector_findRevM_x3f___redArg___lam__0(v_toPure_2273_, v_a_2274_, v_____do__lift_50__boxed_2276_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__1(lean_object* v_toPure_2278_, lean_object* v_f_2279_, lean_object* v_toBind_2280_, lean_object* v_a_2281_){
_start:
{
lean_object* v___f_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
lean_inc(v_a_2281_);
v___f_2282_ = lean_alloc_closure((void*)(l_Vector_findRevM_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2282_, 0, v_toPure_2278_);
lean_closure_set(v___f_2282_, 1, v_a_2281_);
v___x_2283_ = lean_apply_1(v_f_2279_, v_a_2281_);
v___x_2284_ = lean_apply_4(v_toBind_2280_, lean_box(0), lean_box(0), v___x_2283_, v___f_2282_);
return v___x_2284_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg(lean_object* v_inst_2285_, lean_object* v_f_2286_, lean_object* v_as_2287_){
_start:
{
lean_object* v_toApplicative_2288_; lean_object* v_toBind_2289_; lean_object* v_toPure_2290_; lean_object* v___f_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; 
v_toApplicative_2288_ = lean_ctor_get(v_inst_2285_, 0);
v_toBind_2289_ = lean_ctor_get(v_inst_2285_, 1);
v_toPure_2290_ = lean_ctor_get(v_toApplicative_2288_, 1);
lean_inc(v_toBind_2289_);
lean_inc(v_toPure_2290_);
v___f_2291_ = lean_alloc_closure((void*)(l_Vector_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2291_, 0, v_toPure_2290_);
lean_closure_set(v___f_2291_, 1, v_f_2286_);
lean_closure_set(v___f_2291_, 2, v_toBind_2289_);
v___x_2292_ = lean_array_get_size(v_as_2287_);
v___x_2293_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_2285_, v___f_2291_, v_as_2287_, v___x_2292_, lean_box(0));
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f(lean_object* v_n_2294_, lean_object* v_00_u03b1_2295_, lean_object* v_m_2296_, lean_object* v_inst_2297_, lean_object* v_f_2298_, lean_object* v_as_2299_){
_start:
{
lean_object* v_toApplicative_2300_; lean_object* v_toBind_2301_; lean_object* v_toPure_2302_; lean_object* v___f_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; 
v_toApplicative_2300_ = lean_ctor_get(v_inst_2297_, 0);
v_toBind_2301_ = lean_ctor_get(v_inst_2297_, 1);
v_toPure_2302_ = lean_ctor_get(v_toApplicative_2300_, 1);
lean_inc(v_toBind_2301_);
lean_inc(v_toPure_2302_);
v___f_2303_ = lean_alloc_closure((void*)(l_Vector_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2303_, 0, v_toPure_2302_);
lean_closure_set(v___f_2303_, 1, v_f_2298_);
lean_closure_set(v___f_2303_, 2, v_toBind_2301_);
v___x_2304_ = lean_array_get_size(v_as_2299_);
v___x_2305_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_2297_, v___f_2303_, v_as_2299_, v___x_2304_, lean_box(0));
return v___x_2305_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___boxed(lean_object* v_n_2306_, lean_object* v_00_u03b1_2307_, lean_object* v_m_2308_, lean_object* v_inst_2309_, lean_object* v_f_2310_, lean_object* v_as_2311_){
_start:
{
lean_object* v_res_2312_; 
v_res_2312_ = l_Vector_findRevM_x3f(v_n_2306_, v_00_u03b1_2307_, v_m_2308_, v_inst_2309_, v_f_2310_, v_as_2311_);
lean_dec(v_n_2306_);
return v_res_2312_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f___redArg(lean_object* v_inst_2313_, lean_object* v_f_2314_, lean_object* v_as_2315_){
_start:
{
lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2316_ = lean_array_get_size(v_as_2315_);
v___x_2317_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_2313_, v_f_2314_, v_as_2315_, v___x_2316_, lean_box(0));
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f(lean_object* v_m_2318_, lean_object* v_00_u03b1_2319_, lean_object* v_00_u03b2_2320_, lean_object* v_n_2321_, lean_object* v_inst_2322_, lean_object* v_f_2323_, lean_object* v_as_2324_){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; 
v___x_2325_ = lean_array_get_size(v_as_2324_);
v___x_2326_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_2322_, v_f_2323_, v_as_2324_, v___x_2325_, lean_box(0));
return v___x_2326_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f___boxed(lean_object* v_m_2327_, lean_object* v_00_u03b1_2328_, lean_object* v_00_u03b2_2329_, lean_object* v_n_2330_, lean_object* v_inst_2331_, lean_object* v_f_2332_, lean_object* v_as_2333_){
_start:
{
lean_object* v_res_2334_; 
v_res_2334_ = l_Vector_findSomeRevM_x3f(v_m_2327_, v_00_u03b1_2328_, v_00_u03b2_2329_, v_n_2330_, v_inst_2331_, v_f_2332_, v_as_2333_);
lean_dec(v_n_2330_);
return v_res_2334_;
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg___lam__0(lean_object* v_f_2335_, lean_object* v___x_2336_, lean_object* v___x_2337_, lean_object* v_a_2338_, lean_object* v_x_2339_, lean_object* v___y_2340_){
_start:
{
lean_object* v___x_2341_; uint8_t v___x_2342_; 
lean_inc(v_a_2338_);
v___x_2341_ = lean_apply_1(v_f_2335_, v_a_2338_);
v___x_2342_ = lean_unbox(v___x_2341_);
if (v___x_2342_ == 0)
{
lean_object* v___x_2343_; 
lean_dec(v_a_2338_);
v___x_2343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2336_);
return v___x_2343_;
}
else
{
lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
lean_dec_ref(v___x_2336_);
v___x_2344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2344_, 0, v_a_2338_);
v___x_2345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2345_, 0, v___x_2344_);
v___x_2346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2346_, 0, v___x_2345_);
lean_ctor_set(v___x_2346_, 1, v___x_2337_);
v___x_2347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
return v___x_2347_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg___lam__0___boxed(lean_object* v_f_2348_, lean_object* v___x_2349_, lean_object* v___x_2350_, lean_object* v_a_2351_, lean_object* v_x_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l_Vector_find_x3f___redArg___lam__0(v_f_2348_, v___x_2349_, v___x_2350_, v_a_2351_, v_x_2352_, v___y_2353_);
lean_dec_ref(v___y_2353_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg(lean_object* v_f_2355_, lean_object* v_as_2356_){
_start:
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___f_2361_; size_t v_sz_2362_; size_t v___x_2363_; lean_object* v___x_2364_; lean_object* v_fst_2365_; 
v___x_2357_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2358_ = lean_box(0);
v___x_2359_ = lean_box(0);
v___x_2360_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
v___f_2361_ = lean_alloc_closure((void*)(l_Vector_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2361_, 0, v_f_2355_);
lean_closure_set(v___f_2361_, 1, v___x_2360_);
lean_closure_set(v___f_2361_, 2, v___x_2359_);
v_sz_2362_ = lean_array_size(v_as_2356_);
v___x_2363_ = ((size_t)0ULL);
v___x_2364_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2357_, v_as_2356_, v___f_2361_, v_sz_2362_, v___x_2363_, v___x_2360_);
v_fst_2365_ = lean_ctor_get(v___x_2364_, 0);
lean_inc(v_fst_2365_);
lean_dec(v___x_2364_);
if (!lean_is_scalar(v_fst_2365_))
{
lean_object* v_val_2366_; 
v_val_2366_ = lean_ctor_get(v_fst_2365_, 0);
lean_inc(v_val_2366_);
lean_dec_ref_known(v_fst_2365_, 1);
return v_val_2366_;
}
else
{
return v___x_2358_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f(lean_object* v_n_2367_, lean_object* v_00_u03b1_2368_, lean_object* v_f_2369_, lean_object* v_as_2370_){
_start:
{
lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___f_2375_; size_t v_sz_2376_; size_t v___x_2377_; lean_object* v___x_2378_; lean_object* v_fst_2379_; 
v___x_2371_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2372_ = lean_box(0);
v___x_2373_ = lean_box(0);
v___x_2374_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
v___f_2375_ = lean_alloc_closure((void*)(l_Vector_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2375_, 0, v_f_2369_);
lean_closure_set(v___f_2375_, 1, v___x_2374_);
lean_closure_set(v___f_2375_, 2, v___x_2373_);
v_sz_2376_ = lean_array_size(v_as_2370_);
v___x_2377_ = ((size_t)0ULL);
v___x_2378_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2371_, v_as_2370_, v___f_2375_, v_sz_2376_, v___x_2377_, v___x_2374_);
v_fst_2379_ = lean_ctor_get(v___x_2378_, 0);
lean_inc(v_fst_2379_);
lean_dec(v___x_2378_);
if (!lean_is_scalar(v_fst_2379_))
{
lean_object* v_val_2380_; 
v_val_2380_ = lean_ctor_get(v_fst_2379_, 0);
lean_inc(v_val_2380_);
lean_dec_ref_known(v_fst_2379_, 1);
return v_val_2380_;
}
else
{
return v___x_2372_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f___boxed(lean_object* v_n_2381_, lean_object* v_00_u03b1_2382_, lean_object* v_f_2383_, lean_object* v_as_2384_){
_start:
{
lean_object* v_res_2385_; 
v_res_2385_ = l_Vector_find_x3f(v_n_2381_, v_00_u03b1_2382_, v_f_2383_, v_as_2384_);
lean_dec(v_n_2381_);
return v_res_2385_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___redArg___lam__0(lean_object* v_f_2386_, lean_object* v_a_2387_){
_start:
{
lean_object* v___x_2388_; uint8_t v___x_2389_; 
lean_inc(v_a_2387_);
v___x_2388_ = lean_apply_1(v_f_2386_, v_a_2387_);
v___x_2389_ = lean_unbox(v___x_2388_);
if (v___x_2389_ == 0)
{
lean_object* v___x_2390_; 
lean_dec(v_a_2387_);
v___x_2390_ = lean_box(0);
return v___x_2390_;
}
else
{
lean_object* v___x_2391_; 
v___x_2391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2391_, 0, v_a_2387_);
return v___x_2391_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___redArg(lean_object* v_f_2392_, lean_object* v_as_2393_){
_start:
{
lean_object* v___f_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; 
v___f_2394_ = lean_alloc_closure((void*)(l_Vector_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2394_, 0, v_f_2392_);
v___x_2395_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2396_ = lean_array_get_size(v_as_2393_);
v___x_2397_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v___x_2395_, v___f_2394_, v_as_2393_, v___x_2396_, lean_box(0));
return v___x_2397_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRev_x3f(lean_object* v_n_2398_, lean_object* v_00_u03b1_2399_, lean_object* v_f_2400_, lean_object* v_as_2401_){
_start:
{
lean_object* v___f_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___f_2402_ = lean_alloc_closure((void*)(l_Vector_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2402_, 0, v_f_2400_);
v___x_2403_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2404_ = lean_array_get_size(v_as_2401_);
v___x_2405_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v___x_2403_, v___f_2402_, v_as_2401_, v___x_2404_, lean_box(0));
return v___x_2405_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___boxed(lean_object* v_n_2406_, lean_object* v_00_u03b1_2407_, lean_object* v_f_2408_, lean_object* v_as_2409_){
_start:
{
lean_object* v_res_2410_; 
v_res_2410_ = l_Vector_findRev_x3f(v_n_2406_, v_00_u03b1_2407_, v_f_2408_, v_as_2409_);
lean_dec(v_n_2406_);
return v_res_2410_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg___lam__0(lean_object* v_f_2411_, lean_object* v___x_2412_, lean_object* v___x_2413_, lean_object* v_a_2414_, lean_object* v_x_2415_, lean_object* v___y_2416_){
_start:
{
lean_object* v___x_2417_; 
v___x_2417_ = lean_apply_1(v_f_2411_, v_a_2414_);
if (!lean_is_scalar(v___x_2417_))
{
lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; 
lean_dec_ref(v___x_2412_);
v___x_2419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2417_);
v___x_2420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
lean_ctor_set(v___x_2420_, 1, v___x_2413_);
v___x_2421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2421_, 0, v___x_2420_);
return v___x_2421_;
}
else
{
lean_object* v___x_2418_; 
v___x_2418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2412_);
return v___x_2418_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg___lam__0___boxed(lean_object* v_f_2422_, lean_object* v___x_2423_, lean_object* v___x_2424_, lean_object* v_a_2425_, lean_object* v_x_2426_, lean_object* v___y_2427_){
_start:
{
lean_object* v_res_2428_; 
v_res_2428_ = l_Vector_findSome_x3f___redArg___lam__0(v_f_2422_, v___x_2423_, v___x_2424_, v_a_2425_, v_x_2426_, v___y_2427_);
lean_dec_ref(v___y_2427_);
return v_res_2428_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg(lean_object* v_f_2429_, lean_object* v_as_2430_){
_start:
{
lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___f_2435_; size_t v_sz_2436_; size_t v___x_2437_; lean_object* v___x_2438_; lean_object* v_fst_2439_; 
v___x_2431_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2432_ = lean_box(0);
v___x_2433_ = lean_box(0);
v___x_2434_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
v___f_2435_ = lean_alloc_closure((void*)(l_Vector_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2435_, 0, v_f_2429_);
lean_closure_set(v___f_2435_, 1, v___x_2434_);
lean_closure_set(v___f_2435_, 2, v___x_2433_);
v_sz_2436_ = lean_array_size(v_as_2430_);
v___x_2437_ = ((size_t)0ULL);
v___x_2438_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2431_, v_as_2430_, v___f_2435_, v_sz_2436_, v___x_2437_, v___x_2434_);
v_fst_2439_ = lean_ctor_get(v___x_2438_, 0);
lean_inc(v_fst_2439_);
lean_dec(v___x_2438_);
if (!lean_is_scalar(v_fst_2439_))
{
lean_object* v_val_2440_; 
v_val_2440_ = lean_ctor_get(v_fst_2439_, 0);
lean_inc(v_val_2440_);
lean_dec_ref_known(v_fst_2439_, 1);
return v_val_2440_;
}
else
{
return v___x_2432_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f(lean_object* v_00_u03b1_2441_, lean_object* v_00_u03b2_2442_, lean_object* v_n_2443_, lean_object* v_f_2444_, lean_object* v_as_2445_){
_start:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___f_2450_; size_t v_sz_2451_; size_t v___x_2452_; lean_object* v___x_2453_; lean_object* v_fst_2454_; 
v___x_2446_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2447_ = lean_box(0);
v___x_2448_ = lean_box(0);
v___x_2449_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
v___f_2450_ = lean_alloc_closure((void*)(l_Vector_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2450_, 0, v_f_2444_);
lean_closure_set(v___f_2450_, 1, v___x_2449_);
lean_closure_set(v___f_2450_, 2, v___x_2448_);
v_sz_2451_ = lean_array_size(v_as_2445_);
v___x_2452_ = ((size_t)0ULL);
v___x_2453_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2446_, v_as_2445_, v___f_2450_, v_sz_2451_, v___x_2452_, v___x_2449_);
v_fst_2454_ = lean_ctor_get(v___x_2453_, 0);
lean_inc(v_fst_2454_);
lean_dec(v___x_2453_);
if (!lean_is_scalar(v_fst_2454_))
{
lean_object* v_val_2455_; 
v_val_2455_ = lean_ctor_get(v_fst_2454_, 0);
lean_inc(v_val_2455_);
lean_dec_ref_known(v_fst_2454_, 1);
return v_val_2455_;
}
else
{
return v___x_2447_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___boxed(lean_object* v_00_u03b1_2456_, lean_object* v_00_u03b2_2457_, lean_object* v_n_2458_, lean_object* v_f_2459_, lean_object* v_as_2460_){
_start:
{
lean_object* v_res_2461_; 
v_res_2461_ = l_Vector_findSome_x3f(v_00_u03b1_2456_, v_00_u03b2_2457_, v_n_2458_, v_f_2459_, v_as_2460_);
lean_dec(v_n_2458_);
return v_res_2461_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___redArg___lam__0(lean_object* v_f_2462_, lean_object* v_x_2463_){
_start:
{
lean_object* v___x_2464_; 
v___x_2464_ = lean_apply_1(v_f_2462_, v_x_2463_);
return v___x_2464_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___redArg(lean_object* v_f_2465_, lean_object* v_as_2466_){
_start:
{
lean_object* v___f_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; 
v___f_2467_ = lean_alloc_closure((void*)(l_Vector_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2467_, 0, v_f_2465_);
v___x_2468_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2469_ = lean_array_get_size(v_as_2466_);
v___x_2470_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v___x_2468_, v___f_2467_, v_as_2466_, v___x_2469_, lean_box(0));
return v___x_2470_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f(lean_object* v_00_u03b1_2471_, lean_object* v_00_u03b2_2472_, lean_object* v_n_2473_, lean_object* v_f_2474_, lean_object* v_as_2475_){
_start:
{
lean_object* v___f_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___f_2476_ = lean_alloc_closure((void*)(l_Vector_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2476_, 0, v_f_2474_);
v___x_2477_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2478_ = lean_array_get_size(v_as_2475_);
v___x_2479_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v___x_2477_, v___f_2476_, v_as_2475_, v___x_2478_, lean_box(0));
return v___x_2479_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___boxed(lean_object* v_00_u03b1_2480_, lean_object* v_00_u03b2_2481_, lean_object* v_n_2482_, lean_object* v_f_2483_, lean_object* v_as_2484_){
_start:
{
lean_object* v_res_2485_; 
v_res_2485_ = l_Vector_findSomeRev_x3f(v_00_u03b1_2480_, v_00_u03b2_2481_, v_n_2482_, v_f_2483_, v_as_2484_);
lean_dec(v_n_2482_);
return v_res_2485_;
}
}
LEAN_EXPORT uint8_t l_Vector_isPrefixOf___redArg(lean_object* v_inst_2486_, lean_object* v_xs_2487_, lean_object* v_ys_2488_){
_start:
{
uint8_t v___x_2489_; 
v___x_2489_ = l_Array_isPrefixOf___redArg(v_inst_2486_, v_xs_2487_, v_ys_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Vector_isPrefixOf___redArg___boxed(lean_object* v_inst_2490_, lean_object* v_xs_2491_, lean_object* v_ys_2492_){
_start:
{
uint8_t v_res_2493_; lean_object* v_r_2494_; 
v_res_2493_ = l_Vector_isPrefixOf___redArg(v_inst_2490_, v_xs_2491_, v_ys_2492_);
lean_dec_ref(v_ys_2492_);
lean_dec_ref(v_xs_2491_);
v_r_2494_ = lean_box(v_res_2493_);
return v_r_2494_;
}
}
LEAN_EXPORT uint8_t l_Vector_isPrefixOf(lean_object* v_00_u03b1_2495_, lean_object* v_m_2496_, lean_object* v_n_2497_, lean_object* v_inst_2498_, lean_object* v_xs_2499_, lean_object* v_ys_2500_){
_start:
{
uint8_t v___x_2501_; 
v___x_2501_ = l_Array_isPrefixOf___redArg(v_inst_2498_, v_xs_2499_, v_ys_2500_);
return v___x_2501_;
}
}
LEAN_EXPORT lean_object* l_Vector_isPrefixOf___boxed(lean_object* v_00_u03b1_2502_, lean_object* v_m_2503_, lean_object* v_n_2504_, lean_object* v_inst_2505_, lean_object* v_xs_2506_, lean_object* v_ys_2507_){
_start:
{
uint8_t v_res_2508_; lean_object* v_r_2509_; 
v_res_2508_ = l_Vector_isPrefixOf(v_00_u03b1_2502_, v_m_2503_, v_n_2504_, v_inst_2505_, v_xs_2506_, v_ys_2507_);
lean_dec_ref(v_ys_2507_);
lean_dec_ref(v_xs_2506_);
lean_dec(v_n_2504_);
lean_dec(v_m_2503_);
v_r_2509_ = lean_box(v_res_2508_);
return v_r_2509_;
}
}
LEAN_EXPORT lean_object* l_Vector_anyM___redArg(lean_object* v_inst_2510_, lean_object* v_p_2511_, lean_object* v_xs_2512_){
_start:
{
lean_object* v_toApplicative_2513_; lean_object* v_toPure_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; uint8_t v___x_2517_; 
v_toApplicative_2513_ = lean_ctor_get(v_inst_2510_, 0);
v_toPure_2514_ = lean_ctor_get(v_toApplicative_2513_, 1);
v___x_2515_ = lean_unsigned_to_nat(0u);
v___x_2516_ = lean_array_get_size(v_xs_2512_);
v___x_2517_ = lean_nat_dec_lt(v___x_2515_, v___x_2516_);
if (v___x_2517_ == 0)
{
lean_object* v___x_2518_; lean_object* v___x_2519_; 
lean_inc(v_toPure_2514_);
lean_dec_ref(v_xs_2512_);
lean_dec(v_p_2511_);
lean_dec_ref(v_inst_2510_);
v___x_2518_ = lean_box(v___x_2517_);
v___x_2519_ = lean_apply_2(v_toPure_2514_, lean_box(0), v___x_2518_);
return v___x_2519_;
}
else
{
if (v___x_2517_ == 0)
{
lean_object* v___x_2520_; lean_object* v___x_2521_; 
lean_inc(v_toPure_2514_);
lean_dec_ref(v_xs_2512_);
lean_dec(v_p_2511_);
lean_dec_ref(v_inst_2510_);
v___x_2520_ = lean_box(v___x_2517_);
v___x_2521_ = lean_apply_2(v_toPure_2514_, lean_box(0), v___x_2520_);
return v___x_2521_;
}
else
{
size_t v___x_2522_; size_t v___x_2523_; lean_object* v___x_2524_; 
v___x_2522_ = ((size_t)0ULL);
v___x_2523_ = lean_usize_of_nat(v___x_2516_);
v___x_2524_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2510_, v_p_2511_, v_xs_2512_, v___x_2522_, v___x_2523_);
return v___x_2524_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_anyM(lean_object* v_m_2525_, lean_object* v_00_u03b1_2526_, lean_object* v_n_2527_, lean_object* v_inst_2528_, lean_object* v_p_2529_, lean_object* v_xs_2530_){
_start:
{
lean_object* v_toApplicative_2531_; lean_object* v_toPure_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; uint8_t v___x_2535_; 
v_toApplicative_2531_ = lean_ctor_get(v_inst_2528_, 0);
v_toPure_2532_ = lean_ctor_get(v_toApplicative_2531_, 1);
v___x_2533_ = lean_unsigned_to_nat(0u);
v___x_2534_ = lean_array_get_size(v_xs_2530_);
v___x_2535_ = lean_nat_dec_lt(v___x_2533_, v___x_2534_);
if (v___x_2535_ == 0)
{
lean_object* v___x_2536_; lean_object* v___x_2537_; 
lean_inc(v_toPure_2532_);
lean_dec_ref(v_xs_2530_);
lean_dec(v_p_2529_);
lean_dec_ref(v_inst_2528_);
v___x_2536_ = lean_box(v___x_2535_);
v___x_2537_ = lean_apply_2(v_toPure_2532_, lean_box(0), v___x_2536_);
return v___x_2537_;
}
else
{
if (v___x_2535_ == 0)
{
lean_object* v___x_2538_; lean_object* v___x_2539_; 
lean_inc(v_toPure_2532_);
lean_dec_ref(v_xs_2530_);
lean_dec(v_p_2529_);
lean_dec_ref(v_inst_2528_);
v___x_2538_ = lean_box(v___x_2535_);
v___x_2539_ = lean_apply_2(v_toPure_2532_, lean_box(0), v___x_2538_);
return v___x_2539_;
}
else
{
size_t v___x_2540_; size_t v___x_2541_; lean_object* v___x_2542_; 
v___x_2540_ = ((size_t)0ULL);
v___x_2541_ = lean_usize_of_nat(v___x_2534_);
v___x_2542_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2528_, v_p_2529_, v_xs_2530_, v___x_2540_, v___x_2541_);
return v___x_2542_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_anyM___boxed(lean_object* v_m_2543_, lean_object* v_00_u03b1_2544_, lean_object* v_n_2545_, lean_object* v_inst_2546_, lean_object* v_p_2547_, lean_object* v_xs_2548_){
_start:
{
lean_object* v_res_2549_; 
v_res_2549_ = l_Vector_anyM(v_m_2543_, v_00_u03b1_2544_, v_n_2545_, v_inst_2546_, v_p_2547_, v_xs_2548_);
lean_dec(v_n_2545_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__0(lean_object* v_toPure_2550_, uint8_t v_____do__lift_2551_){
_start:
{
if (v_____do__lift_2551_ == 0)
{
uint8_t v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; 
v___x_2552_ = 1;
v___x_2553_ = lean_box(v___x_2552_);
v___x_2554_ = lean_apply_2(v_toPure_2550_, lean_box(0), v___x_2553_);
return v___x_2554_;
}
else
{
uint8_t v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2555_ = 0;
v___x_2556_ = lean_box(v___x_2555_);
v___x_2557_ = lean_apply_2(v_toPure_2550_, lean_box(0), v___x_2556_);
return v___x_2557_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__0___boxed(lean_object* v_toPure_2558_, lean_object* v_____do__lift_2559_){
_start:
{
uint8_t v_____do__lift_112__boxed_2560_; lean_object* v_res_2561_; 
v_____do__lift_112__boxed_2560_ = lean_unbox(v_____do__lift_2559_);
v_res_2561_ = l_Vector_allM___redArg___lam__0(v_toPure_2558_, v_____do__lift_112__boxed_2560_);
return v_res_2561_;
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__1(lean_object* v_toPure_2562_, uint8_t v___x_2563_, uint8_t v_____do__lift_2564_){
_start:
{
if (v_____do__lift_2564_ == 0)
{
lean_object* v___x_2565_; lean_object* v___x_2566_; 
v___x_2565_ = lean_box(v___x_2563_);
v___x_2566_ = lean_apply_2(v_toPure_2562_, lean_box(0), v___x_2565_);
return v___x_2566_;
}
else
{
uint8_t v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; 
v___x_2567_ = 0;
v___x_2568_ = lean_box(v___x_2567_);
v___x_2569_ = lean_apply_2(v_toPure_2562_, lean_box(0), v___x_2568_);
return v___x_2569_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__1___boxed(lean_object* v_toPure_2570_, lean_object* v___x_2571_, lean_object* v_____do__lift_2572_){
_start:
{
uint8_t v___x_127__boxed_2573_; uint8_t v_____do__lift_128__boxed_2574_; lean_object* v_res_2575_; 
v___x_127__boxed_2573_ = lean_unbox(v___x_2571_);
v_____do__lift_128__boxed_2574_ = lean_unbox(v_____do__lift_2572_);
v_res_2575_ = l_Vector_allM___redArg___lam__1(v_toPure_2570_, v___x_127__boxed_2573_, v_____do__lift_128__boxed_2574_);
return v_res_2575_;
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__2(lean_object* v_p_2576_, lean_object* v_toBind_2577_, lean_object* v___f_2578_, lean_object* v_v_2579_){
_start:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; 
v___x_2580_ = lean_apply_1(v_p_2576_, v_v_2579_);
v___x_2581_ = lean_apply_4(v_toBind_2577_, lean_box(0), lean_box(0), v___x_2580_, v___f_2578_);
return v___x_2581_;
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg(lean_object* v_inst_2582_, lean_object* v_p_2583_, lean_object* v_xs_2584_){
_start:
{
lean_object* v_toApplicative_2585_; lean_object* v_toBind_2586_; lean_object* v_toPure_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___f_2590_; uint8_t v___x_2591_; 
v_toApplicative_2585_ = lean_ctor_get(v_inst_2582_, 0);
v_toBind_2586_ = lean_ctor_get(v_inst_2582_, 1);
lean_inc(v_toBind_2586_);
v_toPure_2587_ = lean_ctor_get(v_toApplicative_2585_, 1);
v___x_2588_ = lean_unsigned_to_nat(0u);
v___x_2589_ = lean_array_get_size(v_xs_2584_);
lean_inc(v_toPure_2587_);
v___f_2590_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2590_, 0, v_toPure_2587_);
v___x_2591_ = lean_nat_dec_lt(v___x_2588_, v___x_2589_);
if (v___x_2591_ == 0)
{
lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; 
lean_inc(v_toPure_2587_);
lean_dec_ref(v_xs_2584_);
lean_dec(v_p_2583_);
lean_dec_ref(v_inst_2582_);
v___x_2592_ = lean_box(v___x_2591_);
v___x_2593_ = lean_apply_2(v_toPure_2587_, lean_box(0), v___x_2592_);
v___x_2594_ = lean_apply_4(v_toBind_2586_, lean_box(0), lean_box(0), v___x_2593_, v___f_2590_);
return v___x_2594_;
}
else
{
if (v___x_2591_ == 0)
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; 
lean_inc(v_toPure_2587_);
lean_dec_ref(v_xs_2584_);
lean_dec(v_p_2583_);
lean_dec_ref(v_inst_2582_);
v___x_2595_ = lean_box(v___x_2591_);
v___x_2596_ = lean_apply_2(v_toPure_2587_, lean_box(0), v___x_2595_);
v___x_2597_ = lean_apply_4(v_toBind_2586_, lean_box(0), lean_box(0), v___x_2596_, v___f_2590_);
return v___x_2597_;
}
else
{
lean_object* v___x_2598_; lean_object* v___f_2599_; lean_object* v___f_2600_; size_t v___x_2601_; size_t v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; 
v___x_2598_ = lean_box(v___x_2591_);
lean_inc(v_toPure_2587_);
v___f_2599_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2599_, 0, v_toPure_2587_);
lean_closure_set(v___f_2599_, 1, v___x_2598_);
lean_inc(v_toBind_2586_);
v___f_2600_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2600_, 0, v_p_2583_);
lean_closure_set(v___f_2600_, 1, v_toBind_2586_);
lean_closure_set(v___f_2600_, 2, v___f_2599_);
v___x_2601_ = ((size_t)0ULL);
v___x_2602_ = lean_usize_of_nat(v___x_2589_);
v___x_2603_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2582_, v___f_2600_, v_xs_2584_, v___x_2601_, v___x_2602_);
v___x_2604_ = lean_apply_4(v_toBind_2586_, lean_box(0), lean_box(0), v___x_2603_, v___f_2590_);
return v___x_2604_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_allM(lean_object* v_m_2605_, lean_object* v_00_u03b1_2606_, lean_object* v_n_2607_, lean_object* v_inst_2608_, lean_object* v_p_2609_, lean_object* v_xs_2610_){
_start:
{
lean_object* v_toApplicative_2611_; lean_object* v_toBind_2612_; lean_object* v_toPure_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___f_2616_; uint8_t v___x_2617_; 
v_toApplicative_2611_ = lean_ctor_get(v_inst_2608_, 0);
v_toBind_2612_ = lean_ctor_get(v_inst_2608_, 1);
lean_inc(v_toBind_2612_);
v_toPure_2613_ = lean_ctor_get(v_toApplicative_2611_, 1);
v___x_2614_ = lean_unsigned_to_nat(0u);
v___x_2615_ = lean_array_get_size(v_xs_2610_);
lean_inc(v_toPure_2613_);
v___f_2616_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2616_, 0, v_toPure_2613_);
v___x_2617_ = lean_nat_dec_lt(v___x_2614_, v___x_2615_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; 
lean_inc(v_toPure_2613_);
lean_dec_ref(v_xs_2610_);
lean_dec(v_p_2609_);
lean_dec_ref(v_inst_2608_);
v___x_2618_ = lean_box(v___x_2617_);
v___x_2619_ = lean_apply_2(v_toPure_2613_, lean_box(0), v___x_2618_);
v___x_2620_ = lean_apply_4(v_toBind_2612_, lean_box(0), lean_box(0), v___x_2619_, v___f_2616_);
return v___x_2620_;
}
else
{
if (v___x_2617_ == 0)
{
lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; 
lean_inc(v_toPure_2613_);
lean_dec_ref(v_xs_2610_);
lean_dec(v_p_2609_);
lean_dec_ref(v_inst_2608_);
v___x_2621_ = lean_box(v___x_2617_);
v___x_2622_ = lean_apply_2(v_toPure_2613_, lean_box(0), v___x_2621_);
v___x_2623_ = lean_apply_4(v_toBind_2612_, lean_box(0), lean_box(0), v___x_2622_, v___f_2616_);
return v___x_2623_;
}
else
{
lean_object* v___x_2624_; lean_object* v___f_2625_; lean_object* v___f_2626_; size_t v___x_2627_; size_t v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2624_ = lean_box(v___x_2617_);
lean_inc(v_toPure_2613_);
v___f_2625_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2625_, 0, v_toPure_2613_);
lean_closure_set(v___f_2625_, 1, v___x_2624_);
lean_inc(v_toBind_2612_);
v___f_2626_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2626_, 0, v_p_2609_);
lean_closure_set(v___f_2626_, 1, v_toBind_2612_);
lean_closure_set(v___f_2626_, 2, v___f_2625_);
v___x_2627_ = ((size_t)0ULL);
v___x_2628_ = lean_usize_of_nat(v___x_2615_);
v___x_2629_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2608_, v___f_2626_, v_xs_2610_, v___x_2627_, v___x_2628_);
v___x_2630_ = lean_apply_4(v_toBind_2612_, lean_box(0), lean_box(0), v___x_2629_, v___f_2616_);
return v___x_2630_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_allM___boxed(lean_object* v_m_2631_, lean_object* v_00_u03b1_2632_, lean_object* v_n_2633_, lean_object* v_inst_2634_, lean_object* v_p_2635_, lean_object* v_xs_2636_){
_start:
{
lean_object* v_res_2637_; 
v_res_2637_ = l_Vector_allM(v_m_2631_, v_00_u03b1_2632_, v_n_2633_, v_inst_2634_, v_p_2635_, v_xs_2636_);
lean_dec(v_n_2633_);
return v_res_2637_;
}
}
LEAN_EXPORT uint8_t l_Vector_any___redArg___lam__0(lean_object* v_p_2638_, lean_object* v_x_2639_){
_start:
{
lean_object* v___x_2640_; uint8_t v___x_2641_; 
v___x_2640_ = lean_apply_1(v_p_2638_, v_x_2639_);
v___x_2641_ = lean_unbox(v___x_2640_);
return v___x_2641_;
}
}
LEAN_EXPORT lean_object* l_Vector_any___redArg___lam__0___boxed(lean_object* v_p_2642_, lean_object* v_x_2643_){
_start:
{
uint8_t v_res_2644_; lean_object* v_r_2645_; 
v_res_2644_ = l_Vector_any___redArg___lam__0(v_p_2642_, v_x_2643_);
v_r_2645_ = lean_box(v_res_2644_);
return v_r_2645_;
}
}
LEAN_EXPORT uint8_t l_Vector_any___redArg(lean_object* v_xs_2646_, lean_object* v_p_2647_){
_start:
{
lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2648_ = lean_unsigned_to_nat(0u);
v___x_2649_ = lean_array_get_size(v_xs_2646_);
v___x_2650_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2651_ = lean_nat_dec_lt(v___x_2648_, v___x_2649_);
if (v___x_2651_ == 0)
{
lean_dec_ref(v_p_2647_);
lean_dec_ref(v_xs_2646_);
return v___x_2651_;
}
else
{
if (v___x_2651_ == 0)
{
lean_dec_ref(v_p_2647_);
lean_dec_ref(v_xs_2646_);
return v___x_2651_;
}
else
{
lean_object* v___f_2652_; size_t v___x_2653_; size_t v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v___f_2652_ = lean_alloc_closure((void*)(l_Vector_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2652_, 0, v_p_2647_);
v___x_2653_ = ((size_t)0ULL);
v___x_2654_ = lean_usize_of_nat(v___x_2649_);
v___x_2655_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2650_, v___f_2652_, v_xs_2646_, v___x_2653_, v___x_2654_);
v___x_2656_ = lean_unbox(v___x_2655_);
lean_dec(v___x_2655_);
return v___x_2656_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_any___redArg___boxed(lean_object* v_xs_2657_, lean_object* v_p_2658_){
_start:
{
uint8_t v_res_2659_; lean_object* v_r_2660_; 
v_res_2659_ = l_Vector_any___redArg(v_xs_2657_, v_p_2658_);
v_r_2660_ = lean_box(v_res_2659_);
return v_r_2660_;
}
}
LEAN_EXPORT uint8_t l_Vector_any(lean_object* v_00_u03b1_2661_, lean_object* v_n_2662_, lean_object* v_xs_2663_, lean_object* v_p_2664_){
_start:
{
lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; uint8_t v___x_2668_; 
v___x_2665_ = lean_unsigned_to_nat(0u);
v___x_2666_ = lean_array_get_size(v_xs_2663_);
v___x_2667_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2668_ = lean_nat_dec_lt(v___x_2665_, v___x_2666_);
if (v___x_2668_ == 0)
{
lean_dec_ref(v_p_2664_);
lean_dec_ref(v_xs_2663_);
return v___x_2668_;
}
else
{
if (v___x_2668_ == 0)
{
lean_dec_ref(v_p_2664_);
lean_dec_ref(v_xs_2663_);
return v___x_2668_;
}
else
{
lean_object* v___f_2669_; size_t v___x_2670_; size_t v___x_2671_; lean_object* v___x_2672_; uint8_t v___x_2673_; 
v___f_2669_ = lean_alloc_closure((void*)(l_Vector_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2669_, 0, v_p_2664_);
v___x_2670_ = ((size_t)0ULL);
v___x_2671_ = lean_usize_of_nat(v___x_2666_);
v___x_2672_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2667_, v___f_2669_, v_xs_2663_, v___x_2670_, v___x_2671_);
v___x_2673_ = lean_unbox(v___x_2672_);
lean_dec(v___x_2672_);
return v___x_2673_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_any___boxed(lean_object* v_00_u03b1_2674_, lean_object* v_n_2675_, lean_object* v_xs_2676_, lean_object* v_p_2677_){
_start:
{
uint8_t v_res_2678_; lean_object* v_r_2679_; 
v_res_2678_ = l_Vector_any(v_00_u03b1_2674_, v_n_2675_, v_xs_2676_, v_p_2677_);
lean_dec(v_n_2675_);
v_r_2679_ = lean_box(v_res_2678_);
return v_r_2679_;
}
}
LEAN_EXPORT uint8_t l_Vector_all___redArg___lam__0(lean_object* v_p_2680_, uint8_t v___x_2681_, lean_object* v_v_2682_){
_start:
{
lean_object* v___x_2683_; uint8_t v___x_2684_; 
v___x_2683_ = lean_apply_1(v_p_2680_, v_v_2682_);
v___x_2684_ = lean_unbox(v___x_2683_);
if (v___x_2684_ == 0)
{
return v___x_2681_;
}
else
{
uint8_t v___x_2685_; 
v___x_2685_ = 0;
return v___x_2685_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_all___redArg___lam__0___boxed(lean_object* v_p_2686_, lean_object* v___x_2687_, lean_object* v_v_2688_){
_start:
{
uint8_t v___x_75__boxed_2689_; uint8_t v_res_2690_; lean_object* v_r_2691_; 
v___x_75__boxed_2689_ = lean_unbox(v___x_2687_);
v_res_2690_ = l_Vector_all___redArg___lam__0(v_p_2686_, v___x_75__boxed_2689_, v_v_2688_);
v_r_2691_ = lean_box(v_res_2690_);
return v_r_2691_;
}
}
LEAN_EXPORT uint8_t l_Vector_all___redArg(lean_object* v_xs_2692_, lean_object* v_p_2693_){
_start:
{
lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; uint8_t v___x_2697_; 
v___x_2694_ = lean_unsigned_to_nat(0u);
v___x_2695_ = lean_array_get_size(v_xs_2692_);
v___x_2696_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2697_ = lean_nat_dec_lt(v___x_2694_, v___x_2695_);
if (v___x_2697_ == 0)
{
uint8_t v___x_2698_; 
lean_dec_ref(v_p_2693_);
lean_dec_ref(v_xs_2692_);
v___x_2698_ = 1;
return v___x_2698_;
}
else
{
if (v___x_2697_ == 0)
{
lean_dec_ref(v_p_2693_);
lean_dec_ref(v_xs_2692_);
return v___x_2697_;
}
else
{
lean_object* v___x_2699_; lean_object* v___f_2700_; size_t v___x_2701_; size_t v___x_2702_; lean_object* v___x_2703_; uint8_t v___x_2704_; 
v___x_2699_ = lean_box(v___x_2697_);
v___f_2700_ = lean_alloc_closure((void*)(l_Vector_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2700_, 0, v_p_2693_);
lean_closure_set(v___f_2700_, 1, v___x_2699_);
v___x_2701_ = ((size_t)0ULL);
v___x_2702_ = lean_usize_of_nat(v___x_2695_);
v___x_2703_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2696_, v___f_2700_, v_xs_2692_, v___x_2701_, v___x_2702_);
v___x_2704_ = lean_unbox(v___x_2703_);
lean_dec(v___x_2703_);
if (v___x_2704_ == 0)
{
return v___x_2697_;
}
else
{
uint8_t v___x_2705_; 
v___x_2705_ = 0;
return v___x_2705_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_all___redArg___boxed(lean_object* v_xs_2706_, lean_object* v_p_2707_){
_start:
{
uint8_t v_res_2708_; lean_object* v_r_2709_; 
v_res_2708_ = l_Vector_all___redArg(v_xs_2706_, v_p_2707_);
v_r_2709_ = lean_box(v_res_2708_);
return v_r_2709_;
}
}
LEAN_EXPORT uint8_t l_Vector_all(lean_object* v_00_u03b1_2710_, lean_object* v_n_2711_, lean_object* v_xs_2712_, lean_object* v_p_2713_){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; uint8_t v___x_2717_; 
v___x_2714_ = lean_unsigned_to_nat(0u);
v___x_2715_ = lean_array_get_size(v_xs_2712_);
v___x_2716_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2717_ = lean_nat_dec_lt(v___x_2714_, v___x_2715_);
if (v___x_2717_ == 0)
{
uint8_t v___x_2718_; 
lean_dec_ref(v_p_2713_);
lean_dec_ref(v_xs_2712_);
v___x_2718_ = 1;
return v___x_2718_;
}
else
{
if (v___x_2717_ == 0)
{
lean_dec_ref(v_p_2713_);
lean_dec_ref(v_xs_2712_);
return v___x_2717_;
}
else
{
lean_object* v___x_2719_; lean_object* v___f_2720_; size_t v___x_2721_; size_t v___x_2722_; lean_object* v___x_2723_; uint8_t v___x_2724_; 
v___x_2719_ = lean_box(v___x_2717_);
v___f_2720_ = lean_alloc_closure((void*)(l_Vector_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2720_, 0, v_p_2713_);
lean_closure_set(v___f_2720_, 1, v___x_2719_);
v___x_2721_ = ((size_t)0ULL);
v___x_2722_ = lean_usize_of_nat(v___x_2715_);
v___x_2723_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2716_, v___f_2720_, v_xs_2712_, v___x_2721_, v___x_2722_);
v___x_2724_ = lean_unbox(v___x_2723_);
lean_dec(v___x_2723_);
if (v___x_2724_ == 0)
{
return v___x_2717_;
}
else
{
uint8_t v___x_2725_; 
v___x_2725_ = 0;
return v___x_2725_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_all___boxed(lean_object* v_00_u03b1_2726_, lean_object* v_n_2727_, lean_object* v_xs_2728_, lean_object* v_p_2729_){
_start:
{
uint8_t v_res_2730_; lean_object* v_r_2731_; 
v_res_2730_ = l_Vector_all(v_00_u03b1_2726_, v_n_2727_, v_xs_2728_, v_p_2729_);
lean_dec(v_n_2727_);
v_r_2731_ = lean_box(v_res_2730_);
return v_r_2731_;
}
}
LEAN_EXPORT lean_object* l_Vector_countP___redArg___lam__0(lean_object* v_p_2732_, lean_object* v_x1_2733_, lean_object* v_x2_2734_){
_start:
{
lean_object* v___x_2735_; uint8_t v___x_2736_; 
v___x_2735_ = lean_apply_1(v_p_2732_, v_x1_2733_);
v___x_2736_ = lean_unbox(v___x_2735_);
if (v___x_2736_ == 0)
{
lean_inc(v_x2_2734_);
return v_x2_2734_;
}
else
{
lean_object* v___x_2737_; lean_object* v___x_2738_; 
v___x_2737_ = lean_unsigned_to_nat(1u);
v___x_2738_ = lean_nat_add(v_x2_2734_, v___x_2737_);
return v___x_2738_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_countP___redArg___lam__0___boxed(lean_object* v_p_2739_, lean_object* v_x1_2740_, lean_object* v_x2_2741_){
_start:
{
lean_object* v_res_2742_; 
v_res_2742_ = l_Vector_countP___redArg___lam__0(v_p_2739_, v_x1_2740_, v_x2_2741_);
lean_dec(v_x2_2741_);
return v_res_2742_;
}
}
LEAN_EXPORT lean_object* l_Vector_countP___redArg(lean_object* v_p_2743_, lean_object* v_xs_2744_){
_start:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; uint8_t v___x_2748_; 
v___x_2745_ = lean_unsigned_to_nat(0u);
v___x_2746_ = lean_array_get_size(v_xs_2744_);
v___x_2747_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2748_ = lean_nat_dec_lt(v___x_2745_, v___x_2746_);
if (v___x_2748_ == 0)
{
lean_dec_ref(v_xs_2744_);
lean_dec_ref(v_p_2743_);
return v___x_2745_;
}
else
{
lean_object* v___f_2749_; size_t v___x_2750_; size_t v___x_2751_; lean_object* v___x_2752_; 
v___f_2749_ = lean_alloc_closure((void*)(l_Vector_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2749_, 0, v_p_2743_);
v___x_2750_ = lean_usize_of_nat(v___x_2746_);
v___x_2751_ = ((size_t)0ULL);
v___x_2752_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2747_, v___f_2749_, v_xs_2744_, v___x_2750_, v___x_2751_, v___x_2745_);
return v___x_2752_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_countP(lean_object* v_00_u03b1_2753_, lean_object* v_n_2754_, lean_object* v_p_2755_, lean_object* v_xs_2756_){
_start:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2757_ = lean_unsigned_to_nat(0u);
v___x_2758_ = lean_array_get_size(v_xs_2756_);
v___x_2759_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2760_ = lean_nat_dec_lt(v___x_2757_, v___x_2758_);
if (v___x_2760_ == 0)
{
lean_dec_ref(v_xs_2756_);
lean_dec_ref(v_p_2755_);
return v___x_2757_;
}
else
{
lean_object* v___f_2761_; size_t v___x_2762_; size_t v___x_2763_; lean_object* v___x_2764_; 
v___f_2761_ = lean_alloc_closure((void*)(l_Vector_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2761_, 0, v_p_2755_);
v___x_2762_ = lean_usize_of_nat(v___x_2758_);
v___x_2763_ = ((size_t)0ULL);
v___x_2764_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2759_, v___f_2761_, v_xs_2756_, v___x_2762_, v___x_2763_, v___x_2757_);
return v___x_2764_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_countP___boxed(lean_object* v_00_u03b1_2765_, lean_object* v_n_2766_, lean_object* v_p_2767_, lean_object* v_xs_2768_){
_start:
{
lean_object* v_res_2769_; 
v_res_2769_ = l_Vector_countP(v_00_u03b1_2765_, v_n_2766_, v_p_2767_, v_xs_2768_);
lean_dec(v_n_2766_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l_Vector_count___redArg___lam__0(lean_object* v_inst_2770_, lean_object* v_a_2771_, lean_object* v_x1_2772_, lean_object* v_x2_2773_){
_start:
{
lean_object* v___x_2774_; uint8_t v___x_2775_; 
v___x_2774_ = lean_apply_2(v_inst_2770_, v_x1_2772_, v_a_2771_);
v___x_2775_ = lean_unbox(v___x_2774_);
if (v___x_2775_ == 0)
{
lean_inc(v_x2_2773_);
return v_x2_2773_;
}
else
{
lean_object* v___x_2776_; lean_object* v___x_2777_; 
v___x_2776_ = lean_unsigned_to_nat(1u);
v___x_2777_ = lean_nat_add(v_x2_2773_, v___x_2776_);
return v___x_2777_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_count___redArg___lam__0___boxed(lean_object* v_inst_2778_, lean_object* v_a_2779_, lean_object* v_x1_2780_, lean_object* v_x2_2781_){
_start:
{
lean_object* v_res_2782_; 
v_res_2782_ = l_Vector_count___redArg___lam__0(v_inst_2778_, v_a_2779_, v_x1_2780_, v_x2_2781_);
lean_dec(v_x2_2781_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l_Vector_count___redArg(lean_object* v_inst_2783_, lean_object* v_a_2784_, lean_object* v_xs_2785_){
_start:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; uint8_t v___x_2789_; 
v___x_2786_ = lean_unsigned_to_nat(0u);
v___x_2787_ = lean_array_get_size(v_xs_2785_);
v___x_2788_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2789_ = lean_nat_dec_lt(v___x_2786_, v___x_2787_);
if (v___x_2789_ == 0)
{
lean_dec_ref(v_xs_2785_);
lean_dec(v_a_2784_);
lean_dec_ref(v_inst_2783_);
return v___x_2786_;
}
else
{
lean_object* v___f_2790_; size_t v___x_2791_; size_t v___x_2792_; lean_object* v___x_2793_; 
v___f_2790_ = lean_alloc_closure((void*)(l_Vector_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2790_, 0, v_inst_2783_);
lean_closure_set(v___f_2790_, 1, v_a_2784_);
v___x_2791_ = lean_usize_of_nat(v___x_2787_);
v___x_2792_ = ((size_t)0ULL);
v___x_2793_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2788_, v___f_2790_, v_xs_2785_, v___x_2791_, v___x_2792_, v___x_2786_);
return v___x_2793_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_count(lean_object* v_00_u03b1_2794_, lean_object* v_n_2795_, lean_object* v_inst_2796_, lean_object* v_a_2797_, lean_object* v_xs_2798_){
_start:
{
lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; uint8_t v___x_2802_; 
v___x_2799_ = lean_unsigned_to_nat(0u);
v___x_2800_ = lean_array_get_size(v_xs_2798_);
v___x_2801_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2802_ = lean_nat_dec_lt(v___x_2799_, v___x_2800_);
if (v___x_2802_ == 0)
{
lean_dec_ref(v_xs_2798_);
lean_dec(v_a_2797_);
lean_dec_ref(v_inst_2796_);
return v___x_2799_;
}
else
{
lean_object* v___f_2803_; size_t v___x_2804_; size_t v___x_2805_; lean_object* v___x_2806_; 
v___f_2803_ = lean_alloc_closure((void*)(l_Vector_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2803_, 0, v_inst_2796_);
lean_closure_set(v___f_2803_, 1, v_a_2797_);
v___x_2804_ = lean_usize_of_nat(v___x_2800_);
v___x_2805_ = ((size_t)0ULL);
v___x_2806_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2801_, v___f_2803_, v_xs_2798_, v___x_2804_, v___x_2805_, v___x_2799_);
return v___x_2806_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_count___boxed(lean_object* v_00_u03b1_2807_, lean_object* v_n_2808_, lean_object* v_inst_2809_, lean_object* v_a_2810_, lean_object* v_xs_2811_){
_start:
{
lean_object* v_res_2812_; 
v_res_2812_ = l_Vector_count(v_00_u03b1_2807_, v_n_2808_, v_inst_2809_, v_a_2810_, v_xs_2811_);
lean_dec(v_n_2808_);
return v_res_2812_;
}
}
LEAN_EXPORT lean_object* l_Vector_replace___redArg(lean_object* v_inst_2813_, lean_object* v_xs_2814_, lean_object* v_a_2815_, lean_object* v_b_2816_){
_start:
{
lean_object* v___x_2817_; 
v___x_2817_ = l_Array_replace___redArg(v_inst_2813_, v_xs_2814_, v_a_2815_, v_b_2816_);
return v___x_2817_;
}
}
LEAN_EXPORT lean_object* l_Vector_replace(lean_object* v_00_u03b1_2818_, lean_object* v_n_2819_, lean_object* v_inst_2820_, lean_object* v_xs_2821_, lean_object* v_a_2822_, lean_object* v_b_2823_){
_start:
{
lean_object* v___x_2824_; 
v___x_2824_ = l_Array_replace___redArg(v_inst_2820_, v_xs_2821_, v_a_2822_, v_b_2823_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Vector_replace___boxed(lean_object* v_00_u03b1_2825_, lean_object* v_n_2826_, lean_object* v_inst_2827_, lean_object* v_xs_2828_, lean_object* v_a_2829_, lean_object* v_b_2830_){
_start:
{
lean_object* v_res_2831_; 
v_res_2831_ = l_Vector_replace(v_00_u03b1_2825_, v_n_2826_, v_inst_2827_, v_xs_2828_, v_a_2829_, v_b_2830_);
lean_dec(v_n_2826_);
return v_res_2831_;
}
}
LEAN_EXPORT lean_object* l_Vector_sum___redArg___lam__0(lean_object* v_inst_2832_, lean_object* v_x1_2833_, lean_object* v_x2_2834_){
_start:
{
lean_object* v___x_2835_; 
v___x_2835_ = lean_apply_2(v_inst_2832_, v_x1_2833_, v_x2_2834_);
return v___x_2835_;
}
}
LEAN_EXPORT lean_object* l_Vector_sum___redArg(lean_object* v_inst_2836_, lean_object* v_inst_2837_, lean_object* v_xs_2838_){
_start:
{
lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; uint8_t v___x_2842_; 
v___x_2839_ = lean_array_get_size(v_xs_2838_);
v___x_2840_ = lean_unsigned_to_nat(0u);
v___x_2841_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2842_ = lean_nat_dec_lt(v___x_2840_, v___x_2839_);
if (v___x_2842_ == 0)
{
lean_dec_ref(v_xs_2838_);
lean_dec(v_inst_2836_);
return v_inst_2837_;
}
else
{
lean_object* v___f_2843_; size_t v___x_2844_; size_t v___x_2845_; lean_object* v___x_2846_; 
v___f_2843_ = lean_alloc_closure((void*)(l_Vector_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2843_, 0, v_inst_2836_);
v___x_2844_ = lean_usize_of_nat(v___x_2839_);
v___x_2845_ = ((size_t)0ULL);
v___x_2846_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2841_, v___f_2843_, v_xs_2838_, v___x_2844_, v___x_2845_, v_inst_2837_);
return v___x_2846_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_sum(lean_object* v_00_u03b1_2847_, lean_object* v_n_2848_, lean_object* v_inst_2849_, lean_object* v_inst_2850_, lean_object* v_xs_2851_){
_start:
{
lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; uint8_t v___x_2855_; 
v___x_2852_ = lean_array_get_size(v_xs_2851_);
v___x_2853_ = lean_unsigned_to_nat(0u);
v___x_2854_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2855_ = lean_nat_dec_lt(v___x_2853_, v___x_2852_);
if (v___x_2855_ == 0)
{
lean_dec_ref(v_xs_2851_);
lean_dec(v_inst_2849_);
return v_inst_2850_;
}
else
{
lean_object* v___f_2856_; size_t v___x_2857_; size_t v___x_2858_; lean_object* v___x_2859_; 
v___f_2856_ = lean_alloc_closure((void*)(l_Vector_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2856_, 0, v_inst_2849_);
v___x_2857_ = lean_usize_of_nat(v___x_2852_);
v___x_2858_ = ((size_t)0ULL);
v___x_2859_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2854_, v___f_2856_, v_xs_2851_, v___x_2857_, v___x_2858_, v_inst_2850_);
return v___x_2859_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_sum___boxed(lean_object* v_00_u03b1_2860_, lean_object* v_n_2861_, lean_object* v_inst_2862_, lean_object* v_inst_2863_, lean_object* v_xs_2864_){
_start:
{
lean_object* v_res_2865_; 
v_res_2865_ = l_Vector_sum(v_00_u03b1_2860_, v_n_2861_, v_inst_2862_, v_inst_2863_, v_xs_2864_);
lean_dec(v_n_2861_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l_Vector_prod___redArg(lean_object* v_inst_2866_, lean_object* v_inst_2867_, lean_object* v_xs_2868_){
_start:
{
lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; uint8_t v___x_2872_; 
v___x_2869_ = lean_array_get_size(v_xs_2868_);
v___x_2870_ = lean_unsigned_to_nat(0u);
v___x_2871_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2872_ = lean_nat_dec_lt(v___x_2870_, v___x_2869_);
if (v___x_2872_ == 0)
{
lean_dec_ref(v_xs_2868_);
lean_dec(v_inst_2866_);
return v_inst_2867_;
}
else
{
lean_object* v___f_2873_; size_t v___x_2874_; size_t v___x_2875_; lean_object* v___x_2876_; 
v___f_2873_ = lean_alloc_closure((void*)(l_Vector_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2873_, 0, v_inst_2866_);
v___x_2874_ = lean_usize_of_nat(v___x_2869_);
v___x_2875_ = ((size_t)0ULL);
v___x_2876_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2871_, v___f_2873_, v_xs_2868_, v___x_2874_, v___x_2875_, v_inst_2867_);
return v___x_2876_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_prod(lean_object* v_00_u03b1_2877_, lean_object* v_n_2878_, lean_object* v_inst_2879_, lean_object* v_inst_2880_, lean_object* v_xs_2881_){
_start:
{
lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; uint8_t v___x_2885_; 
v___x_2882_ = lean_array_get_size(v_xs_2881_);
v___x_2883_ = lean_unsigned_to_nat(0u);
v___x_2884_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2885_ = lean_nat_dec_lt(v___x_2883_, v___x_2882_);
if (v___x_2885_ == 0)
{
lean_dec_ref(v_xs_2881_);
lean_dec(v_inst_2879_);
return v_inst_2880_;
}
else
{
lean_object* v___f_2886_; size_t v___x_2887_; size_t v___x_2888_; lean_object* v___x_2889_; 
v___f_2886_ = lean_alloc_closure((void*)(l_Vector_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2886_, 0, v_inst_2879_);
v___x_2887_ = lean_usize_of_nat(v___x_2882_);
v___x_2888_ = ((size_t)0ULL);
v___x_2889_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2884_, v___f_2886_, v_xs_2881_, v___x_2887_, v___x_2888_, v_inst_2880_);
return v___x_2889_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_prod___boxed(lean_object* v_00_u03b1_2890_, lean_object* v_n_2891_, lean_object* v_inst_2892_, lean_object* v_inst_2893_, lean_object* v_xs_2894_){
_start:
{
lean_object* v_res_2895_; 
v_res_2895_ = l_Vector_prod(v_00_u03b1_2890_, v_n_2891_, v_inst_2892_, v_inst_2893_, v_xs_2894_);
lean_dec(v_n_2891_);
return v_res_2895_;
}
}
LEAN_EXPORT lean_object* l_Vector_leftpad___redArg(lean_object* v_m_2896_, lean_object* v_n_2897_, lean_object* v_a_2898_, lean_object* v_xs_2899_){
_start:
{
lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2900_ = lean_nat_sub(v_n_2897_, v_m_2896_);
v___x_2901_ = lean_mk_array(v___x_2900_, v_a_2898_);
v___x_2902_ = l_Array_append___redArg(v___x_2901_, v_xs_2899_);
return v___x_2902_;
}
}
LEAN_EXPORT lean_object* l_Vector_leftpad___redArg___boxed(lean_object* v_m_2903_, lean_object* v_n_2904_, lean_object* v_a_2905_, lean_object* v_xs_2906_){
_start:
{
lean_object* v_res_2907_; 
v_res_2907_ = l_Vector_leftpad___redArg(v_m_2903_, v_n_2904_, v_a_2905_, v_xs_2906_);
lean_dec_ref(v_xs_2906_);
lean_dec(v_n_2904_);
lean_dec(v_m_2903_);
return v_res_2907_;
}
}
LEAN_EXPORT lean_object* l_Vector_leftpad(lean_object* v_00_u03b1_2908_, lean_object* v_m_2909_, lean_object* v_n_2910_, lean_object* v_a_2911_, lean_object* v_xs_2912_){
_start:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
v___x_2913_ = lean_nat_sub(v_n_2910_, v_m_2909_);
v___x_2914_ = lean_mk_array(v___x_2913_, v_a_2911_);
v___x_2915_ = l_Array_append___redArg(v___x_2914_, v_xs_2912_);
return v___x_2915_;
}
}
LEAN_EXPORT lean_object* l_Vector_leftpad___boxed(lean_object* v_00_u03b1_2916_, lean_object* v_m_2917_, lean_object* v_n_2918_, lean_object* v_a_2919_, lean_object* v_xs_2920_){
_start:
{
lean_object* v_res_2921_; 
v_res_2921_ = l_Vector_leftpad(v_00_u03b1_2916_, v_m_2917_, v_n_2918_, v_a_2919_, v_xs_2920_);
lean_dec_ref(v_xs_2920_);
lean_dec(v_n_2918_);
lean_dec(v_m_2917_);
return v_res_2921_;
}
}
LEAN_EXPORT lean_object* l_Vector_rightpad___redArg(lean_object* v_m_2922_, lean_object* v_n_2923_, lean_object* v_a_2924_, lean_object* v_xs_2925_){
_start:
{
lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; 
v___x_2926_ = lean_nat_sub(v_n_2923_, v_m_2922_);
v___x_2927_ = lean_mk_array(v___x_2926_, v_a_2924_);
v___x_2928_ = l_Array_append___redArg(v_xs_2925_, v___x_2927_);
lean_dec_ref(v___x_2927_);
return v___x_2928_;
}
}
LEAN_EXPORT lean_object* l_Vector_rightpad___redArg___boxed(lean_object* v_m_2929_, lean_object* v_n_2930_, lean_object* v_a_2931_, lean_object* v_xs_2932_){
_start:
{
lean_object* v_res_2933_; 
v_res_2933_ = l_Vector_rightpad___redArg(v_m_2929_, v_n_2930_, v_a_2931_, v_xs_2932_);
lean_dec(v_n_2930_);
lean_dec(v_m_2929_);
return v_res_2933_;
}
}
LEAN_EXPORT lean_object* l_Vector_rightpad(lean_object* v_00_u03b1_2934_, lean_object* v_m_2935_, lean_object* v_n_2936_, lean_object* v_a_2937_, lean_object* v_xs_2938_){
_start:
{
lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; 
v___x_2939_ = lean_nat_sub(v_n_2936_, v_m_2935_);
v___x_2940_ = lean_mk_array(v___x_2939_, v_a_2937_);
v___x_2941_ = l_Array_append___redArg(v_xs_2938_, v___x_2940_);
lean_dec_ref(v___x_2940_);
return v___x_2941_;
}
}
LEAN_EXPORT lean_object* l_Vector_rightpad___boxed(lean_object* v_00_u03b1_2942_, lean_object* v_m_2943_, lean_object* v_n_2944_, lean_object* v_a_2945_, lean_object* v_xs_2946_){
_start:
{
lean_object* v_res_2947_; 
v_res_2947_ = l_Vector_rightpad(v_00_u03b1_2942_, v_m_2943_, v_n_2944_, v_a_2945_, v_xs_2946_);
lean_dec(v_n_2944_);
lean_dec(v_m_2943_);
return v_res_2947_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object* v_f_2948_, lean_object* v_a_2949_, lean_object* v_h_2950_, lean_object* v_b_2951_){
_start:
{
lean_object* v___x_2952_; 
v___x_2952_ = lean_apply_3(v_f_2948_, v_a_2949_, lean_box(0), v_b_2951_);
return v___x_2952_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__1(lean_object* v_inst_2953_, lean_object* v_00_u03b2_2954_, lean_object* v_xs_2955_, lean_object* v_b_2956_, lean_object* v_f_2957_){
_start:
{
lean_object* v___f_2958_; size_t v_sz_2959_; size_t v___x_2960_; lean_object* v___x_2961_; 
v___f_2958_ = lean_alloc_closure((void*)(l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2958_, 0, v_f_2957_);
v_sz_2959_ = lean_array_size(v_xs_2955_);
v___x_2960_ = ((size_t)0ULL);
v___x_2961_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2953_, v_xs_2955_, v___f_2958_, v_sz_2959_, v___x_2960_, v_b_2956_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object* v_inst_2962_){
_start:
{
lean_object* v___f_2963_; 
v___f_2963_ = lean_alloc_closure((void*)(l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_2963_, 0, v_inst_2962_);
return v___f_2963_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad(lean_object* v_m_2964_, lean_object* v_00_u03b1_2965_, lean_object* v_n_2966_, lean_object* v_inst_2967_){
_start:
{
lean_object* v___f_2968_; 
v___f_2968_ = lean_alloc_closure((void*)(l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_2968_, 0, v_inst_2967_);
return v___f_2968_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___boxed(lean_object* v_m_2969_, lean_object* v_00_u03b1_2970_, lean_object* v_n_2971_, lean_object* v_inst_2972_){
_start:
{
lean_object* v_res_2973_; 
v_res_2973_ = l_Vector_instForIn_x27InferInstanceMembershipOfMonad(v_m_2969_, v_00_u03b1_2970_, v_n_2971_, v_inst_2972_);
lean_dec(v_n_2971_);
return v_res_2973_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForMOfMonad___redArg(lean_object* v_n_2974_, lean_object* v_inst_2975_){
_start:
{
lean_object* v___x_2976_; 
v___x_2976_ = lean_alloc_closure((void*)(l_Vector_forM___boxed), 6, 4);
lean_closure_set(v___x_2976_, 0, lean_box(0));
lean_closure_set(v___x_2976_, 1, lean_box(0));
lean_closure_set(v___x_2976_, 2, v_n_2974_);
lean_closure_set(v___x_2976_, 3, v_inst_2975_);
return v___x_2976_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForMOfMonad(lean_object* v_m_2977_, lean_object* v_00_u03b1_2978_, lean_object* v_n_2979_, lean_object* v_inst_2980_){
_start:
{
lean_object* v___x_2981_; 
v___x_2981_ = lean_alloc_closure((void*)(l_Vector_forM___boxed), 6, 4);
lean_closure_set(v___x_2981_, 0, lean_box(0));
lean_closure_set(v___x_2981_, 1, lean_box(0));
lean_closure_set(v___x_2981_, 2, v_n_2979_);
lean_closure_set(v___x_2981_, 3, v_inst_2980_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLT___redArg(){
_start:
{
lean_object* v___x_2983_; 
v___x_2983_ = lean_box(0);
return v___x_2983_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLT___redArg___boxed(lean_object* v___dummy_2984_){
_start:
{
lean_object* v_res_2985_; 
v_res_2985_ = l_Vector_instLT___redArg();
return v_res_2985_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLT(lean_object* v_00_u03b1_2986_, lean_object* v_n_2987_, lean_object* v_inst_2988_){
_start:
{
lean_object* v___x_2989_; 
v___x_2989_ = lean_box(0);
return v___x_2989_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLT___boxed(lean_object* v_00_u03b1_2990_, lean_object* v_n_2991_, lean_object* v_inst_2992_){
_start:
{
lean_object* v_res_2993_; 
v_res_2993_ = l_Vector_instLT(v_00_u03b1_2990_, v_n_2991_, v_inst_2992_);
lean_dec(v_n_2991_);
return v_res_2993_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLE___redArg(){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = lean_box(0);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLE___redArg___boxed(lean_object* v___dummy_2996_){
_start:
{
lean_object* v_res_2997_; 
v_res_2997_ = l_Vector_instLE___redArg();
return v_res_2997_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLE(lean_object* v_00_u03b1_2998_, lean_object* v_n_2999_, lean_object* v_inst_3000_){
_start:
{
lean_object* v___x_3001_; 
v___x_3001_ = lean_box(0);
return v___x_3001_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLE___boxed(lean_object* v_00_u03b1_3002_, lean_object* v_n_3003_, lean_object* v_inst_3004_){
_start:
{
lean_object* v_res_3005_; 
v_res_3005_ = l_Vector_instLE(v_00_u03b1_3002_, v_n_3003_, v_inst_3004_);
lean_dec(v_n_3003_);
return v_res_3005_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__2(void){
_start:
{
lean_object* v___x_3012_; lean_object* v___x_3013_; 
v___x_3012_ = ((lean_object*)(l_Vector_lex___auto__1___closed__0));
v___x_3013_ = l_Lean_mkAtom(v___x_3012_);
return v___x_3013_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__3(void){
_start:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3014_ = lean_obj_once(&l_Vector_lex___auto__1___closed__2, &l_Vector_lex___auto__1___closed__2_once, _init_l_Vector_lex___auto__1___closed__2);
v___x_3015_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3016_ = lean_array_push(v___x_3015_, v___x_3014_);
return v___x_3016_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__8(void){
_start:
{
lean_object* v___x_3029_; lean_object* v___x_3030_; 
v___x_3029_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__17));
v___x_3030_ = l_Lean_mkAtom(v___x_3029_);
return v___x_3030_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__9(void){
_start:
{
lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; 
v___x_3031_ = lean_obj_once(&l_Vector_lex___auto__1___closed__8, &l_Vector_lex___auto__1___closed__8_once, _init_l_Vector_lex___auto__1___closed__8);
v___x_3032_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3033_ = lean_array_push(v___x_3032_, v___x_3031_);
return v___x_3033_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__15(void){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3047_ = ((lean_object*)(l_Vector_lex___auto__1___closed__14));
v___x_3048_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3049_ = lean_array_push(v___x_3048_, v___x_3047_);
return v___x_3049_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__16(void){
_start:
{
lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; 
v___x_3050_ = lean_obj_once(&l_Vector_lex___auto__1___closed__15, &l_Vector_lex___auto__1___closed__15_once, _init_l_Vector_lex___auto__1___closed__15);
v___x_3051_ = ((lean_object*)(l_Vector_lex___auto__1___closed__11));
v___x_3052_ = lean_box(2);
v___x_3053_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3053_, 0, v___x_3052_);
lean_ctor_set(v___x_3053_, 1, v___x_3051_);
lean_ctor_set(v___x_3053_, 2, v___x_3050_);
return v___x_3053_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__17(void){
_start:
{
lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; 
v___x_3054_ = lean_obj_once(&l_Vector_lex___auto__1___closed__16, &l_Vector_lex___auto__1___closed__16_once, _init_l_Vector_lex___auto__1___closed__16);
v___x_3055_ = lean_obj_once(&l_Vector_lex___auto__1___closed__9, &l_Vector_lex___auto__1___closed__9_once, _init_l_Vector_lex___auto__1___closed__9);
v___x_3056_ = lean_array_push(v___x_3055_, v___x_3054_);
return v___x_3056_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__18(void){
_start:
{
lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; 
v___x_3057_ = lean_obj_once(&l_Vector_lex___auto__1___closed__17, &l_Vector_lex___auto__1___closed__17_once, _init_l_Vector_lex___auto__1___closed__17);
v___x_3058_ = ((lean_object*)(l_Vector_lex___auto__1___closed__7));
v___x_3059_ = lean_box(2);
v___x_3060_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3060_, 0, v___x_3059_);
lean_ctor_set(v___x_3060_, 1, v___x_3058_);
lean_ctor_set(v___x_3060_, 2, v___x_3057_);
return v___x_3060_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__19(void){
_start:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; 
v___x_3061_ = lean_obj_once(&l_Vector_lex___auto__1___closed__18, &l_Vector_lex___auto__1___closed__18_once, _init_l_Vector_lex___auto__1___closed__18);
v___x_3062_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3063_ = lean_array_push(v___x_3062_, v___x_3061_);
return v___x_3063_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__25(void){
_start:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; 
v___x_3074_ = ((lean_object*)(l_Vector_lex___auto__1___closed__24));
v___x_3075_ = l_Lean_mkAtom(v___x_3074_);
return v___x_3075_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__26(void){
_start:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; 
v___x_3076_ = lean_obj_once(&l_Vector_lex___auto__1___closed__25, &l_Vector_lex___auto__1___closed__25_once, _init_l_Vector_lex___auto__1___closed__25);
v___x_3077_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3078_ = lean_array_push(v___x_3077_, v___x_3076_);
return v___x_3078_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__27(void){
_start:
{
lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
v___x_3079_ = lean_obj_once(&l_Vector_lex___auto__1___closed__16, &l_Vector_lex___auto__1___closed__16_once, _init_l_Vector_lex___auto__1___closed__16);
v___x_3080_ = lean_obj_once(&l_Vector_lex___auto__1___closed__26, &l_Vector_lex___auto__1___closed__26_once, _init_l_Vector_lex___auto__1___closed__26);
v___x_3081_ = lean_array_push(v___x_3080_, v___x_3079_);
return v___x_3081_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__28(void){
_start:
{
lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; 
v___x_3082_ = lean_obj_once(&l_Vector_lex___auto__1___closed__27, &l_Vector_lex___auto__1___closed__27_once, _init_l_Vector_lex___auto__1___closed__27);
v___x_3083_ = ((lean_object*)(l_Vector_lex___auto__1___closed__23));
v___x_3084_ = lean_box(2);
v___x_3085_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3085_, 0, v___x_3084_);
lean_ctor_set(v___x_3085_, 1, v___x_3083_);
lean_ctor_set(v___x_3085_, 2, v___x_3082_);
return v___x_3085_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__29(void){
_start:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3086_ = lean_obj_once(&l_Vector_lex___auto__1___closed__28, &l_Vector_lex___auto__1___closed__28_once, _init_l_Vector_lex___auto__1___closed__28);
v___x_3087_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3088_ = lean_array_push(v___x_3087_, v___x_3086_);
return v___x_3088_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__31(void){
_start:
{
lean_object* v___x_3090_; lean_object* v___x_3091_; 
v___x_3090_ = ((lean_object*)(l_Vector_lex___auto__1___closed__30));
v___x_3091_ = l_Lean_mkAtom(v___x_3090_);
return v___x_3091_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__32(void){
_start:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3092_ = lean_obj_once(&l_Vector_lex___auto__1___closed__31, &l_Vector_lex___auto__1___closed__31_once, _init_l_Vector_lex___auto__1___closed__31);
v___x_3093_ = lean_obj_once(&l_Vector_lex___auto__1___closed__29, &l_Vector_lex___auto__1___closed__29_once, _init_l_Vector_lex___auto__1___closed__29);
v___x_3094_ = lean_array_push(v___x_3093_, v___x_3092_);
return v___x_3094_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__33(void){
_start:
{
lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3095_ = lean_obj_once(&l_Vector_lex___auto__1___closed__28, &l_Vector_lex___auto__1___closed__28_once, _init_l_Vector_lex___auto__1___closed__28);
v___x_3096_ = lean_obj_once(&l_Vector_lex___auto__1___closed__32, &l_Vector_lex___auto__1___closed__32_once, _init_l_Vector_lex___auto__1___closed__32);
v___x_3097_ = lean_array_push(v___x_3096_, v___x_3095_);
return v___x_3097_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__34(void){
_start:
{
lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; 
v___x_3098_ = lean_obj_once(&l_Vector_lex___auto__1___closed__33, &l_Vector_lex___auto__1___closed__33_once, _init_l_Vector_lex___auto__1___closed__33);
v___x_3099_ = ((lean_object*)(l_Vector_lex___auto__1___closed__21));
v___x_3100_ = lean_box(2);
v___x_3101_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3101_, 0, v___x_3100_);
lean_ctor_set(v___x_3101_, 1, v___x_3099_);
lean_ctor_set(v___x_3101_, 2, v___x_3098_);
return v___x_3101_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__35(void){
_start:
{
lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3102_ = lean_obj_once(&l_Vector_lex___auto__1___closed__34, &l_Vector_lex___auto__1___closed__34_once, _init_l_Vector_lex___auto__1___closed__34);
v___x_3103_ = lean_obj_once(&l_Vector_lex___auto__1___closed__19, &l_Vector_lex___auto__1___closed__19_once, _init_l_Vector_lex___auto__1___closed__19);
v___x_3104_ = lean_array_push(v___x_3103_, v___x_3102_);
return v___x_3104_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__36(void){
_start:
{
lean_object* v___x_3105_; lean_object* v___x_3106_; 
v___x_3105_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__22));
v___x_3106_ = l_Lean_mkAtom(v___x_3105_);
return v___x_3106_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__37(void){
_start:
{
lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; 
v___x_3107_ = lean_obj_once(&l_Vector_lex___auto__1___closed__36, &l_Vector_lex___auto__1___closed__36_once, _init_l_Vector_lex___auto__1___closed__36);
v___x_3108_ = lean_obj_once(&l_Vector_lex___auto__1___closed__35, &l_Vector_lex___auto__1___closed__35_once, _init_l_Vector_lex___auto__1___closed__35);
v___x_3109_ = lean_array_push(v___x_3108_, v___x_3107_);
return v___x_3109_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__38(void){
_start:
{
lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; 
v___x_3110_ = lean_obj_once(&l_Vector_lex___auto__1___closed__37, &l_Vector_lex___auto__1___closed__37_once, _init_l_Vector_lex___auto__1___closed__37);
v___x_3111_ = ((lean_object*)(l_Vector_lex___auto__1___closed__5));
v___x_3112_ = lean_box(2);
v___x_3113_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3113_, 0, v___x_3112_);
lean_ctor_set(v___x_3113_, 1, v___x_3111_);
lean_ctor_set(v___x_3113_, 2, v___x_3110_);
return v___x_3113_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__39(void){
_start:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; 
v___x_3114_ = lean_obj_once(&l_Vector_lex___auto__1___closed__38, &l_Vector_lex___auto__1___closed__38_once, _init_l_Vector_lex___auto__1___closed__38);
v___x_3115_ = lean_obj_once(&l_Vector_lex___auto__1___closed__3, &l_Vector_lex___auto__1___closed__3_once, _init_l_Vector_lex___auto__1___closed__3);
v___x_3116_ = lean_array_push(v___x_3115_, v___x_3114_);
return v___x_3116_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__40(void){
_start:
{
lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; 
v___x_3117_ = lean_obj_once(&l_Vector_lex___auto__1___closed__39, &l_Vector_lex___auto__1___closed__39_once, _init_l_Vector_lex___auto__1___closed__39);
v___x_3118_ = ((lean_object*)(l_Vector_lex___auto__1___closed__1));
v___x_3119_ = lean_box(2);
v___x_3120_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3120_, 0, v___x_3119_);
lean_ctor_set(v___x_3120_, 1, v___x_3118_);
lean_ctor_set(v___x_3120_, 2, v___x_3117_);
return v___x_3120_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__41(void){
_start:
{
lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v___x_3121_ = lean_obj_once(&l_Vector_lex___auto__1___closed__40, &l_Vector_lex___auto__1___closed__40_once, _init_l_Vector_lex___auto__1___closed__40);
v___x_3122_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3123_ = lean_array_push(v___x_3122_, v___x_3121_);
return v___x_3123_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__42(void){
_start:
{
lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
v___x_3124_ = lean_obj_once(&l_Vector_lex___auto__1___closed__41, &l_Vector_lex___auto__1___closed__41_once, _init_l_Vector_lex___auto__1___closed__41);
v___x_3125_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__14));
v___x_3126_ = lean_box(2);
v___x_3127_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3127_, 0, v___x_3126_);
lean_ctor_set(v___x_3127_, 1, v___x_3125_);
lean_ctor_set(v___x_3127_, 2, v___x_3124_);
return v___x_3127_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__43(void){
_start:
{
lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v___x_3128_ = lean_obj_once(&l_Vector_lex___auto__1___closed__42, &l_Vector_lex___auto__1___closed__42_once, _init_l_Vector_lex___auto__1___closed__42);
v___x_3129_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3130_ = lean_array_push(v___x_3129_, v___x_3128_);
return v___x_3130_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__44(void){
_start:
{
lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
v___x_3131_ = lean_obj_once(&l_Vector_lex___auto__1___closed__43, &l_Vector_lex___auto__1___closed__43_once, _init_l_Vector_lex___auto__1___closed__43);
v___x_3132_ = ((lean_object*)(l_Vector_set___auto__1___closed__5));
v___x_3133_ = lean_box(2);
v___x_3134_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3134_, 0, v___x_3133_);
lean_ctor_set(v___x_3134_, 1, v___x_3132_);
lean_ctor_set(v___x_3134_, 2, v___x_3131_);
return v___x_3134_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__45(void){
_start:
{
lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; 
v___x_3135_ = lean_obj_once(&l_Vector_lex___auto__1___closed__44, &l_Vector_lex___auto__1___closed__44_once, _init_l_Vector_lex___auto__1___closed__44);
v___x_3136_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3137_ = lean_array_push(v___x_3136_, v___x_3135_);
return v___x_3137_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__46(void){
_start:
{
lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3138_ = lean_obj_once(&l_Vector_lex___auto__1___closed__45, &l_Vector_lex___auto__1___closed__45_once, _init_l_Vector_lex___auto__1___closed__45);
v___x_3139_ = ((lean_object*)(l_Vector_set___auto__1___closed__2));
v___x_3140_ = lean_box(2);
v___x_3141_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3140_);
lean_ctor_set(v___x_3141_, 1, v___x_3139_);
lean_ctor_set(v___x_3141_, 2, v___x_3138_);
return v___x_3141_;
}
}
static lean_object* _init_l_Vector_lex___auto__1(void){
_start:
{
lean_object* v___x_3142_; 
v___x_3142_ = lean_obj_once(&l_Vector_lex___auto__1___closed__46, &l_Vector_lex___auto__1___closed__46_once, _init_l_Vector_lex___auto__1___closed__46);
return v___x_3142_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(lean_object* v_n_3143_, lean_object* v_inst_3144_, lean_object* v_xs_3145_, lean_object* v_ys_3146_, lean_object* v_lt_3147_, lean_object* v_i_3148_){
_start:
{
uint8_t v___x_3149_; 
v___x_3149_ = lean_nat_dec_le(v_n_3143_, v_i_3148_);
if (v___x_3149_ == 0)
{
lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; uint8_t v___x_3153_; 
v___x_3150_ = lean_array_fget_borrowed(v_xs_3145_, v_i_3148_);
v___x_3151_ = lean_array_fget_borrowed(v_ys_3146_, v_i_3148_);
lean_inc_ref(v_lt_3147_);
lean_inc(v___x_3151_);
lean_inc(v___x_3150_);
v___x_3152_ = lean_apply_2(v_lt_3147_, v___x_3150_, v___x_3151_);
v___x_3153_ = lean_unbox(v___x_3152_);
if (v___x_3153_ == 0)
{
lean_object* v___x_3154_; uint8_t v___x_3155_; 
lean_inc_ref(v_inst_3144_);
lean_inc(v___x_3151_);
lean_inc(v___x_3150_);
v___x_3154_ = lean_apply_2(v_inst_3144_, v___x_3150_, v___x_3151_);
v___x_3155_ = lean_unbox(v___x_3154_);
if (v___x_3155_ == 0)
{
uint8_t v___x_3156_; 
lean_dec(v_i_3148_);
lean_dec_ref(v_lt_3147_);
lean_dec_ref(v_inst_3144_);
v___x_3156_ = lean_unbox(v___x_3154_);
return v___x_3156_;
}
else
{
lean_object* v___x_3157_; lean_object* v___x_3158_; 
v___x_3157_ = lean_unsigned_to_nat(1u);
v___x_3158_ = lean_nat_add(v_i_3148_, v___x_3157_);
lean_dec(v_i_3148_);
v_i_3148_ = v___x_3158_;
goto _start;
}
}
else
{
uint8_t v___x_3160_; 
lean_dec(v_i_3148_);
lean_dec_ref(v_lt_3147_);
lean_dec_ref(v_inst_3144_);
v___x_3160_ = lean_unbox(v___x_3152_);
return v___x_3160_;
}
}
else
{
uint8_t v___x_3161_; 
lean_dec(v_i_3148_);
lean_dec_ref(v_lt_3147_);
lean_dec_ref(v_inst_3144_);
v___x_3161_ = 0;
return v___x_3161_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg___boxed(lean_object* v_n_3162_, lean_object* v_inst_3163_, lean_object* v_xs_3164_, lean_object* v_ys_3165_, lean_object* v_lt_3166_, lean_object* v_i_3167_){
_start:
{
uint8_t v_res_3168_; lean_object* v_r_3169_; 
v_res_3168_ = l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(v_n_3162_, v_inst_3163_, v_xs_3164_, v_ys_3165_, v_lt_3166_, v_i_3167_);
lean_dec_ref(v_ys_3165_);
lean_dec_ref(v_xs_3164_);
lean_dec(v_n_3162_);
v_r_3169_ = lean_box(v_res_3168_);
return v_r_3169_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Vector_Basic_0__Vector_lex_go(lean_object* v_00_u03b1_3170_, lean_object* v_n_3171_, lean_object* v_inst_3172_, lean_object* v_xs_3173_, lean_object* v_ys_3174_, lean_object* v_lt_3175_, lean_object* v_i_3176_){
_start:
{
uint8_t v___x_3177_; 
v___x_3177_ = l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(v_n_3171_, v_inst_3172_, v_xs_3173_, v_ys_3174_, v_lt_3175_, v_i_3176_);
return v___x_3177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_lex_go___boxed(lean_object* v_00_u03b1_3178_, lean_object* v_n_3179_, lean_object* v_inst_3180_, lean_object* v_xs_3181_, lean_object* v_ys_3182_, lean_object* v_lt_3183_, lean_object* v_i_3184_){
_start:
{
uint8_t v_res_3185_; lean_object* v_r_3186_; 
v_res_3185_ = l___private_Init_Data_Vector_Basic_0__Vector_lex_go(v_00_u03b1_3178_, v_n_3179_, v_inst_3180_, v_xs_3181_, v_ys_3182_, v_lt_3183_, v_i_3184_);
lean_dec_ref(v_ys_3182_);
lean_dec_ref(v_xs_3181_);
lean_dec(v_n_3179_);
v_r_3186_ = lean_box(v_res_3185_);
return v_r_3186_;
}
}
LEAN_EXPORT uint8_t l_Vector_lex___redArg(lean_object* v_n_3187_, lean_object* v_inst_3188_, lean_object* v_xs_3189_, lean_object* v_ys_3190_, lean_object* v_lt_3191_){
_start:
{
lean_object* v___x_3192_; uint8_t v___x_3193_; 
v___x_3192_ = lean_unsigned_to_nat(0u);
v___x_3193_ = l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(v_n_3187_, v_inst_3188_, v_xs_3189_, v_ys_3190_, v_lt_3191_, v___x_3192_);
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l_Vector_lex___redArg___boxed(lean_object* v_n_3194_, lean_object* v_inst_3195_, lean_object* v_xs_3196_, lean_object* v_ys_3197_, lean_object* v_lt_3198_){
_start:
{
uint8_t v_res_3199_; lean_object* v_r_3200_; 
v_res_3199_ = l_Vector_lex___redArg(v_n_3194_, v_inst_3195_, v_xs_3196_, v_ys_3197_, v_lt_3198_);
lean_dec_ref(v_ys_3197_);
lean_dec_ref(v_xs_3196_);
lean_dec(v_n_3194_);
v_r_3200_ = lean_box(v_res_3199_);
return v_r_3200_;
}
}
LEAN_EXPORT uint8_t l_Vector_lex(lean_object* v_00_u03b1_3201_, lean_object* v_n_3202_, lean_object* v_inst_3203_, lean_object* v_xs_3204_, lean_object* v_ys_3205_, lean_object* v_lt_3206_){
_start:
{
uint8_t v___x_3207_; 
v___x_3207_ = l_Vector_lex___redArg(v_n_3202_, v_inst_3203_, v_xs_3204_, v_ys_3205_, v_lt_3206_);
return v___x_3207_;
}
}
LEAN_EXPORT lean_object* l_Vector_lex___boxed(lean_object* v_00_u03b1_3208_, lean_object* v_n_3209_, lean_object* v_inst_3210_, lean_object* v_xs_3211_, lean_object* v_ys_3212_, lean_object* v_lt_3213_){
_start:
{
uint8_t v_res_3214_; lean_object* v_r_3215_; 
v_res_3214_ = l_Vector_lex(v_00_u03b1_3208_, v_n_3209_, v_inst_3210_, v_xs_3211_, v_ys_3212_, v_lt_3213_);
lean_dec_ref(v_ys_3212_);
lean_dec_ref(v_xs_3211_);
lean_dec(v_n_3209_);
v_r_3215_ = lean_box(v_res_3214_);
return v_r_3215_;
}
}
lean_object* runtime_initialize_Init_Data_Array_Nat(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_DecidableEq(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_InsertIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_MapIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Vector_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_DecidableEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_InsertIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Vector_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Vector_set___auto__1 = _init_l_Vector_set___auto__1();
lean_mark_persistent(l_Vector_set___auto__1);
l_Vector_swap___auto__1 = _init_l_Vector_swap___auto__1();
lean_mark_persistent(l_Vector_swap___auto__1);
l_Vector_swap___auto__3 = _init_l_Vector_swap___auto__3();
lean_mark_persistent(l_Vector_swap___auto__3);
l_Vector_swapAt___auto__1 = _init_l_Vector_swapAt___auto__1();
lean_mark_persistent(l_Vector_swapAt___auto__1);
l_Vector_eraseIdx___auto__1 = _init_l_Vector_eraseIdx___auto__1();
lean_mark_persistent(l_Vector_eraseIdx___auto__1);
l_Vector_insertIdx___auto__1 = _init_l_Vector_insertIdx___auto__1();
lean_mark_persistent(l_Vector_insertIdx___auto__1);
l_Vector_lex___auto__1 = _init_l_Vector_lex___auto__1();
lean_mark_persistent(l_Vector_lex___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array_Nat(uint8_t builtin);
lean_object* initialize_Init_Data_Array_DecidableEq(uint8_t builtin);
lean_object* initialize_Init_Data_Array_InsertIdx(uint8_t builtin);
lean_object* initialize_Init_Data_Array_MapIdx(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Vector_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_DecidableEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_InsertIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Vector_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
