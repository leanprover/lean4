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
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zipIdx___redArg(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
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
lean_object* v_v_731_; lean_object* v___x_732_; lean_object* v_xs_x27_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v_v_731_ = lean_array_fget(v_xs_726_, v_i_727_);
v___x_732_ = lean_box(0);
v_xs_x27_733_ = lean_array_fset(v_xs_726_, v_i_727_, v___x_732_);
v___x_734_ = lean_apply_1(v_f_728_, v_v_731_);
v___x_735_ = lean_array_fset(v_xs_x27_733_, v_i_727_, v___x_734_);
return v___x_735_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_modify___redArg___boxed(lean_object* v_xs_736_, lean_object* v_i_737_, lean_object* v_f_738_){
_start:
{
lean_object* v_res_739_; 
v_res_739_ = l_Vector_modify___redArg(v_xs_736_, v_i_737_, v_f_738_);
lean_dec(v_i_737_);
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l_Vector_modify(lean_object* v_00_u03b1_740_, lean_object* v_n_741_, lean_object* v_xs_742_, lean_object* v_i_743_, lean_object* v_f_744_){
_start:
{
lean_object* v___x_745_; uint8_t v___x_746_; 
v___x_745_ = lean_array_get_size(v_xs_742_);
v___x_746_ = lean_nat_dec_lt(v_i_743_, v___x_745_);
if (v___x_746_ == 0)
{
lean_dec(v_f_744_);
return v_xs_742_;
}
else
{
lean_object* v_v_747_; lean_object* v___x_748_; lean_object* v_xs_x27_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v_v_747_ = lean_array_fget(v_xs_742_, v_i_743_);
v___x_748_ = lean_box(0);
v_xs_x27_749_ = lean_array_fset(v_xs_742_, v_i_743_, v___x_748_);
v___x_750_ = lean_apply_1(v_f_744_, v_v_747_);
v___x_751_ = lean_array_fset(v_xs_x27_749_, v_i_743_, v___x_750_);
return v___x_751_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_modify___boxed(lean_object* v_00_u03b1_752_, lean_object* v_n_753_, lean_object* v_xs_754_, lean_object* v_i_755_, lean_object* v_f_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_Vector_modify(v_00_u03b1_752_, v_n_753_, v_xs_754_, v_i_755_, v_f_756_);
lean_dec(v_i_755_);
lean_dec(v_n_753_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___redArg(lean_object* v_xs_758_, lean_object* v_i_759_, lean_object* v_x_760_){
_start:
{
lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_761_ = lean_array_get_size(v_xs_758_);
v___x_762_ = lean_nat_dec_lt(v_i_759_, v___x_761_);
if (v___x_762_ == 0)
{
lean_dec(v_x_760_);
return v_xs_758_;
}
else
{
lean_object* v___x_763_; 
v___x_763_ = lean_array_fset(v_xs_758_, v_i_759_, v_x_760_);
return v___x_763_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___redArg___boxed(lean_object* v_xs_764_, lean_object* v_i_765_, lean_object* v_x_766_){
_start:
{
lean_object* v_res_767_; 
v_res_767_ = l_Vector_setIfInBounds___redArg(v_xs_764_, v_i_765_, v_x_766_);
lean_dec(v_i_765_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l_Vector_setIfInBounds(lean_object* v_00_u03b1_768_, lean_object* v_n_769_, lean_object* v_xs_770_, lean_object* v_i_771_, lean_object* v_x_772_){
_start:
{
lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_773_ = lean_array_get_size(v_xs_770_);
v___x_774_ = lean_nat_dec_lt(v_i_771_, v___x_773_);
if (v___x_774_ == 0)
{
lean_dec(v_x_772_);
return v_xs_770_;
}
else
{
lean_object* v___x_775_; 
v___x_775_ = lean_array_fset(v_xs_770_, v_i_771_, v_x_772_);
return v___x_775_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_setIfInBounds___boxed(lean_object* v_00_u03b1_776_, lean_object* v_n_777_, lean_object* v_xs_778_, lean_object* v_i_779_, lean_object* v_x_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Vector_setIfInBounds(v_00_u03b1_776_, v_n_777_, v_xs_778_, v_i_779_, v_x_780_);
lean_dec(v_i_779_);
lean_dec(v_n_777_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l_Vector_set_x21___redArg(lean_object* v_xs_782_, lean_object* v_i_783_, lean_object* v_x_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = lean_array_set(v_xs_782_, v_i_783_, v_x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Vector_set_x21___redArg___boxed(lean_object* v_xs_786_, lean_object* v_i_787_, lean_object* v_x_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l_Vector_set_x21___redArg(v_xs_786_, v_i_787_, v_x_788_);
lean_dec(v_i_787_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Vector_set_x21(lean_object* v_00_u03b1_790_, lean_object* v_n_791_, lean_object* v_xs_792_, lean_object* v_i_793_, lean_object* v_x_794_){
_start:
{
lean_object* v___x_795_; 
v___x_795_ = lean_array_set(v_xs_792_, v_i_793_, v_x_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l_Vector_set_x21___boxed(lean_object* v_00_u03b1_796_, lean_object* v_n_797_, lean_object* v_xs_798_, lean_object* v_i_799_, lean_object* v_x_800_){
_start:
{
lean_object* v_res_801_; 
v_res_801_ = l_Vector_set_x21(v_00_u03b1_796_, v_n_797_, v_xs_798_, v_i_799_, v_x_800_);
lean_dec(v_i_799_);
lean_dec(v_n_797_);
return v_res_801_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldlM___redArg(lean_object* v_inst_802_, lean_object* v_f_803_, lean_object* v_b_804_, lean_object* v_xs_805_){
_start:
{
lean_object* v_toApplicative_806_; lean_object* v_toPure_807_; lean_object* v___x_808_; lean_object* v___x_809_; uint8_t v___x_810_; 
v_toApplicative_806_ = lean_ctor_get(v_inst_802_, 0);
v_toPure_807_ = lean_ctor_get(v_toApplicative_806_, 1);
v___x_808_ = lean_unsigned_to_nat(0u);
v___x_809_ = lean_array_get_size(v_xs_805_);
v___x_810_ = lean_nat_dec_lt(v___x_808_, v___x_809_);
if (v___x_810_ == 0)
{
lean_object* v___x_811_; 
lean_inc(v_toPure_807_);
lean_dec_ref(v_xs_805_);
lean_dec(v_f_803_);
lean_dec_ref(v_inst_802_);
v___x_811_ = lean_apply_2(v_toPure_807_, lean_box(0), v_b_804_);
return v___x_811_;
}
else
{
size_t v___x_812_; size_t v___x_813_; lean_object* v___x_814_; 
v___x_812_ = ((size_t)0ULL);
v___x_813_ = lean_usize_of_nat(v___x_809_);
v___x_814_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_802_, v_f_803_, v_xs_805_, v___x_812_, v___x_813_, v_b_804_);
return v___x_814_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldlM(lean_object* v_m_815_, lean_object* v_00_u03b2_816_, lean_object* v_00_u03b1_817_, lean_object* v_n_818_, lean_object* v_inst_819_, lean_object* v_f_820_, lean_object* v_b_821_, lean_object* v_xs_822_){
_start:
{
lean_object* v_toApplicative_823_; lean_object* v_toPure_824_; lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v_toApplicative_823_ = lean_ctor_get(v_inst_819_, 0);
v_toPure_824_ = lean_ctor_get(v_toApplicative_823_, 1);
v___x_825_ = lean_unsigned_to_nat(0u);
v___x_826_ = lean_array_get_size(v_xs_822_);
v___x_827_ = lean_nat_dec_lt(v___x_825_, v___x_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; 
lean_inc(v_toPure_824_);
lean_dec_ref(v_xs_822_);
lean_dec(v_f_820_);
lean_dec_ref(v_inst_819_);
v___x_828_ = lean_apply_2(v_toPure_824_, lean_box(0), v_b_821_);
return v___x_828_;
}
else
{
size_t v___x_829_; size_t v___x_830_; lean_object* v___x_831_; 
v___x_829_ = ((size_t)0ULL);
v___x_830_ = lean_usize_of_nat(v___x_826_);
v___x_831_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_819_, v_f_820_, v_xs_822_, v___x_829_, v___x_830_, v_b_821_);
return v___x_831_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldlM___boxed(lean_object* v_m_832_, lean_object* v_00_u03b2_833_, lean_object* v_00_u03b1_834_, lean_object* v_n_835_, lean_object* v_inst_836_, lean_object* v_f_837_, lean_object* v_b_838_, lean_object* v_xs_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_Vector_foldlM(v_m_832_, v_00_u03b2_833_, v_00_u03b1_834_, v_n_835_, v_inst_836_, v_f_837_, v_b_838_, v_xs_839_);
lean_dec(v_n_835_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldrM___redArg(lean_object* v_inst_841_, lean_object* v_f_842_, lean_object* v_b_843_, lean_object* v_xs_844_){
_start:
{
lean_object* v_toApplicative_845_; lean_object* v_toPure_846_; lean_object* v___x_847_; lean_object* v___x_848_; uint8_t v___x_849_; 
v_toApplicative_845_ = lean_ctor_get(v_inst_841_, 0);
v_toPure_846_ = lean_ctor_get(v_toApplicative_845_, 1);
v___x_847_ = lean_array_get_size(v_xs_844_);
v___x_848_ = lean_unsigned_to_nat(0u);
v___x_849_ = lean_nat_dec_lt(v___x_848_, v___x_847_);
if (v___x_849_ == 0)
{
lean_object* v___x_850_; 
lean_inc(v_toPure_846_);
lean_dec_ref(v_xs_844_);
lean_dec(v_f_842_);
lean_dec_ref(v_inst_841_);
v___x_850_ = lean_apply_2(v_toPure_846_, lean_box(0), v_b_843_);
return v___x_850_;
}
else
{
size_t v___x_851_; size_t v___x_852_; lean_object* v___x_853_; 
v___x_851_ = lean_usize_of_nat(v___x_847_);
v___x_852_ = ((size_t)0ULL);
v___x_853_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_841_, v_f_842_, v_xs_844_, v___x_851_, v___x_852_, v_b_843_);
return v___x_853_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldrM(lean_object* v_m_854_, lean_object* v_00_u03b1_855_, lean_object* v_00_u03b2_856_, lean_object* v_n_857_, lean_object* v_inst_858_, lean_object* v_f_859_, lean_object* v_b_860_, lean_object* v_xs_861_){
_start:
{
lean_object* v_toApplicative_862_; lean_object* v_toPure_863_; lean_object* v___x_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v_toApplicative_862_ = lean_ctor_get(v_inst_858_, 0);
v_toPure_863_ = lean_ctor_get(v_toApplicative_862_, 1);
v___x_864_ = lean_array_get_size(v_xs_861_);
v___x_865_ = lean_unsigned_to_nat(0u);
v___x_866_ = lean_nat_dec_lt(v___x_865_, v___x_864_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; 
lean_inc(v_toPure_863_);
lean_dec_ref(v_xs_861_);
lean_dec(v_f_859_);
lean_dec_ref(v_inst_858_);
v___x_867_ = lean_apply_2(v_toPure_863_, lean_box(0), v_b_860_);
return v___x_867_;
}
else
{
size_t v___x_868_; size_t v___x_869_; lean_object* v___x_870_; 
v___x_868_ = lean_usize_of_nat(v___x_864_);
v___x_869_ = ((size_t)0ULL);
v___x_870_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_858_, v_f_859_, v_xs_861_, v___x_868_, v___x_869_, v_b_860_);
return v___x_870_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldrM___boxed(lean_object* v_m_871_, lean_object* v_00_u03b1_872_, lean_object* v_00_u03b2_873_, lean_object* v_n_874_, lean_object* v_inst_875_, lean_object* v_f_876_, lean_object* v_b_877_, lean_object* v_xs_878_){
_start:
{
lean_object* v_res_879_; 
v_res_879_ = l_Vector_foldrM(v_m_871_, v_00_u03b1_872_, v_00_u03b2_873_, v_n_874_, v_inst_875_, v_f_876_, v_b_877_, v_xs_878_);
lean_dec(v_n_874_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldl___redArg___lam__0(lean_object* v_f_880_, lean_object* v_x1_881_, lean_object* v_x2_882_){
_start:
{
lean_object* v___x_883_; 
v___x_883_ = lean_apply_2(v_f_880_, v_x1_881_, v_x2_882_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldl___redArg(lean_object* v_f_903_, lean_object* v_b_904_, lean_object* v_xs_905_){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
v___x_906_ = lean_unsigned_to_nat(0u);
v___x_907_ = lean_array_get_size(v_xs_905_);
v___x_908_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_909_ = lean_nat_dec_lt(v___x_906_, v___x_907_);
if (v___x_909_ == 0)
{
lean_dec_ref(v_xs_905_);
lean_dec(v_f_903_);
return v_b_904_;
}
else
{
lean_object* v___f_910_; size_t v___x_911_; size_t v___x_912_; lean_object* v___x_913_; 
v___f_910_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_910_, 0, v_f_903_);
v___x_911_ = ((size_t)0ULL);
v___x_912_ = lean_usize_of_nat(v___x_907_);
v___x_913_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_908_, v___f_910_, v_xs_905_, v___x_911_, v___x_912_, v_b_904_);
return v___x_913_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldl(lean_object* v_00_u03b2_914_, lean_object* v_00_u03b1_915_, lean_object* v_n_916_, lean_object* v_f_917_, lean_object* v_b_918_, lean_object* v_xs_919_){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; uint8_t v___x_923_; 
v___x_920_ = lean_unsigned_to_nat(0u);
v___x_921_ = lean_array_get_size(v_xs_919_);
v___x_922_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_923_ = lean_nat_dec_lt(v___x_920_, v___x_921_);
if (v___x_923_ == 0)
{
lean_dec_ref(v_xs_919_);
lean_dec(v_f_917_);
return v_b_918_;
}
else
{
lean_object* v___f_924_; size_t v___x_925_; size_t v___x_926_; lean_object* v___x_927_; 
v___f_924_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_924_, 0, v_f_917_);
v___x_925_ = ((size_t)0ULL);
v___x_926_ = lean_usize_of_nat(v___x_921_);
v___x_927_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_922_, v___f_924_, v_xs_919_, v___x_925_, v___x_926_, v_b_918_);
return v___x_927_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldl___boxed(lean_object* v_00_u03b2_928_, lean_object* v_00_u03b1_929_, lean_object* v_n_930_, lean_object* v_f_931_, lean_object* v_b_932_, lean_object* v_xs_933_){
_start:
{
lean_object* v_res_934_; 
v_res_934_ = l_Vector_foldl(v_00_u03b2_928_, v_00_u03b1_929_, v_n_930_, v_f_931_, v_b_932_, v_xs_933_);
lean_dec(v_n_930_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l_Vector_foldr___redArg(lean_object* v_f_935_, lean_object* v_b_936_, lean_object* v_xs_937_){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_938_ = lean_array_get_size(v_xs_937_);
v___x_939_ = lean_unsigned_to_nat(0u);
v___x_940_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_941_ = lean_nat_dec_lt(v___x_939_, v___x_938_);
if (v___x_941_ == 0)
{
lean_dec_ref(v_xs_937_);
lean_dec(v_f_935_);
return v_b_936_;
}
else
{
lean_object* v___f_942_; size_t v___x_943_; size_t v___x_944_; lean_object* v___x_945_; 
v___f_942_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_942_, 0, v_f_935_);
v___x_943_ = lean_usize_of_nat(v___x_938_);
v___x_944_ = ((size_t)0ULL);
v___x_945_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_940_, v___f_942_, v_xs_937_, v___x_943_, v___x_944_, v_b_936_);
return v___x_945_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldr(lean_object* v_00_u03b1_946_, lean_object* v_00_u03b2_947_, lean_object* v_n_948_, lean_object* v_f_949_, lean_object* v_b_950_, lean_object* v_xs_951_){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_952_ = lean_array_get_size(v_xs_951_);
v___x_953_ = lean_unsigned_to_nat(0u);
v___x_954_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_955_ = lean_nat_dec_lt(v___x_953_, v___x_952_);
if (v___x_955_ == 0)
{
lean_dec_ref(v_xs_951_);
lean_dec(v_f_949_);
return v_b_950_;
}
else
{
lean_object* v___f_956_; size_t v___x_957_; size_t v___x_958_; lean_object* v___x_959_; 
v___f_956_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_956_, 0, v_f_949_);
v___x_957_ = lean_usize_of_nat(v___x_952_);
v___x_958_ = ((size_t)0ULL);
v___x_959_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_954_, v___f_956_, v_xs_951_, v___x_957_, v___x_958_, v_b_950_);
return v___x_959_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_foldr___boxed(lean_object* v_00_u03b1_960_, lean_object* v_00_u03b2_961_, lean_object* v_n_962_, lean_object* v_f_963_, lean_object* v_b_964_, lean_object* v_xs_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l_Vector_foldr(v_00_u03b1_960_, v_00_u03b2_961_, v_n_962_, v_f_963_, v_b_964_, v_xs_965_);
lean_dec(v_n_962_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Vector_append___redArg(lean_object* v_xs_967_, lean_object* v_ys_968_){
_start:
{
lean_object* v___x_969_; 
v___x_969_ = l_Array_append___redArg(v_xs_967_, v_ys_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_Vector_append___redArg___boxed(lean_object* v_xs_970_, lean_object* v_ys_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_Vector_append___redArg(v_xs_970_, v_ys_971_);
lean_dec_ref(v_ys_971_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Vector_append(lean_object* v_00_u03b1_973_, lean_object* v_n_974_, lean_object* v_m_975_, lean_object* v_xs_976_, lean_object* v_ys_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l_Array_append___redArg(v_xs_976_, v_ys_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Vector_append___boxed(lean_object* v_00_u03b1_979_, lean_object* v_n_980_, lean_object* v_m_981_, lean_object* v_xs_982_, lean_object* v_ys_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Vector_append(v_00_u03b1_979_, v_n_980_, v_m_981_, v_xs_982_, v_ys_983_);
lean_dec_ref(v_ys_983_);
lean_dec(v_m_981_);
lean_dec(v_n_980_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Vector_instHAppendHAddNat___redArg(lean_object* v_n_985_, lean_object* v_m_986_){
_start:
{
lean_object* v___x_987_; 
v___x_987_ = lean_alloc_closure((void*)(l_Vector_append___boxed), 5, 3);
lean_closure_set(v___x_987_, 0, lean_box(0));
lean_closure_set(v___x_987_, 1, v_n_985_);
lean_closure_set(v___x_987_, 2, v_m_986_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Vector_instHAppendHAddNat(lean_object* v_00_u03b1_988_, lean_object* v_n_989_, lean_object* v_m_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = lean_alloc_closure((void*)(l_Vector_append___boxed), 5, 3);
lean_closure_set(v___x_991_, 0, lean_box(0));
lean_closure_set(v___x_991_, 1, v_n_989_);
lean_closure_set(v___x_991_, 2, v_m_990_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Vector_cast___redArg(lean_object* v_xs_992_){
_start:
{
lean_inc_ref(v_xs_992_);
return v_xs_992_;
}
}
LEAN_EXPORT lean_object* l_Vector_cast___redArg___boxed(lean_object* v_xs_993_){
_start:
{
lean_object* v_res_994_; 
v_res_994_ = l_Vector_cast___redArg(v_xs_993_);
lean_dec_ref(v_xs_993_);
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l_Vector_cast(lean_object* v_n_995_, lean_object* v_m_996_, lean_object* v_00_u03b1_997_, lean_object* v_h_998_, lean_object* v_xs_999_){
_start:
{
lean_inc_ref(v_xs_999_);
return v_xs_999_;
}
}
LEAN_EXPORT lean_object* l_Vector_cast___boxed(lean_object* v_n_1000_, lean_object* v_m_1001_, lean_object* v_00_u03b1_1002_, lean_object* v_h_1003_, lean_object* v_xs_1004_){
_start:
{
lean_object* v_res_1005_; 
v_res_1005_ = l_Vector_cast(v_n_1000_, v_m_1001_, v_00_u03b1_1002_, v_h_1003_, v_xs_1004_);
lean_dec_ref(v_xs_1004_);
lean_dec(v_m_1001_);
lean_dec(v_n_1000_);
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l_Vector_extract___redArg(lean_object* v_xs_1006_, lean_object* v_start_1007_, lean_object* v_stop_1008_){
_start:
{
lean_object* v___x_1009_; 
v___x_1009_ = l_Array_extract___redArg(v_xs_1006_, v_start_1007_, v_stop_1008_);
return v___x_1009_;
}
}
LEAN_EXPORT lean_object* l_Vector_extract___redArg___boxed(lean_object* v_xs_1010_, lean_object* v_start_1011_, lean_object* v_stop_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = l_Vector_extract___redArg(v_xs_1010_, v_start_1011_, v_stop_1012_);
lean_dec_ref(v_xs_1010_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_Vector_extract(lean_object* v_00_u03b1_1014_, lean_object* v_n_1015_, lean_object* v_xs_1016_, lean_object* v_start_1017_, lean_object* v_stop_1018_){
_start:
{
lean_object* v___x_1019_; 
v___x_1019_ = l_Array_extract___redArg(v_xs_1016_, v_start_1017_, v_stop_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Vector_extract___boxed(lean_object* v_00_u03b1_1020_, lean_object* v_n_1021_, lean_object* v_xs_1022_, lean_object* v_start_1023_, lean_object* v_stop_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_Vector_extract(v_00_u03b1_1020_, v_n_1021_, v_xs_1022_, v_start_1023_, v_stop_1024_);
lean_dec_ref(v_xs_1022_);
lean_dec(v_n_1021_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_Vector_take___redArg(lean_object* v_n_1026_, lean_object* v_xs_1027_, lean_object* v_i_1028_){
_start:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = lean_unsigned_to_nat(0u);
v___x_1030_ = l_Array_extract___redArg(v_xs_1027_, v___x_1029_, v_i_1028_);
return v___x_1030_;
}
}
LEAN_EXPORT lean_object* l_Vector_take___redArg___boxed(lean_object* v_n_1031_, lean_object* v_xs_1032_, lean_object* v_i_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l_Vector_take___redArg(v_n_1031_, v_xs_1032_, v_i_1033_);
lean_dec_ref(v_xs_1032_);
lean_dec(v_n_1031_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_Vector_take(lean_object* v_00_u03b1_1035_, lean_object* v_n_1036_, lean_object* v_xs_1037_, lean_object* v_i_1038_){
_start:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; 
v___x_1039_ = lean_unsigned_to_nat(0u);
v___x_1040_ = l_Array_extract___redArg(v_xs_1037_, v___x_1039_, v_i_1038_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l_Vector_take___boxed(lean_object* v_00_u03b1_1041_, lean_object* v_n_1042_, lean_object* v_xs_1043_, lean_object* v_i_1044_){
_start:
{
lean_object* v_res_1045_; 
v_res_1045_ = l_Vector_take(v_00_u03b1_1041_, v_n_1042_, v_xs_1043_, v_i_1044_);
lean_dec_ref(v_xs_1043_);
lean_dec(v_n_1042_);
return v_res_1045_;
}
}
LEAN_EXPORT lean_object* l_Vector_drop___redArg(lean_object* v_xs_1046_, lean_object* v_i_1047_){
_start:
{
lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1048_ = lean_array_get_size(v_xs_1046_);
v___x_1049_ = l_Array_extract___redArg(v_xs_1046_, v_i_1047_, v___x_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Vector_drop___redArg___boxed(lean_object* v_xs_1050_, lean_object* v_i_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_Vector_drop___redArg(v_xs_1050_, v_i_1051_);
lean_dec_ref(v_xs_1050_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_Vector_drop(lean_object* v_00_u03b1_1053_, lean_object* v_n_1054_, lean_object* v_xs_1055_, lean_object* v_i_1056_){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = lean_array_get_size(v_xs_1055_);
v___x_1058_ = l_Array_extract___redArg(v_xs_1055_, v_i_1056_, v___x_1057_);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_Vector_drop___boxed(lean_object* v_00_u03b1_1059_, lean_object* v_n_1060_, lean_object* v_xs_1061_, lean_object* v_i_1062_){
_start:
{
lean_object* v_res_1063_; 
v_res_1063_ = l_Vector_drop(v_00_u03b1_1059_, v_n_1060_, v_xs_1061_, v_i_1062_);
lean_dec_ref(v_xs_1061_);
lean_dec(v_n_1060_);
return v_res_1063_;
}
}
LEAN_EXPORT lean_object* l_Vector_shrink___redArg(lean_object* v_xs_1064_, lean_object* v_i_1065_){
_start:
{
lean_object* v___x_1066_; 
v___x_1066_ = l_Array_shrink___redArg(v_xs_1064_, v_i_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Vector_shrink___redArg___boxed(lean_object* v_xs_1067_, lean_object* v_i_1068_){
_start:
{
lean_object* v_res_1069_; 
v_res_1069_ = l_Vector_shrink___redArg(v_xs_1067_, v_i_1068_);
lean_dec(v_i_1068_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l_Vector_shrink(lean_object* v_00_u03b1_1070_, lean_object* v_n_1071_, lean_object* v_xs_1072_, lean_object* v_i_1073_){
_start:
{
lean_object* v___x_1074_; 
v___x_1074_ = l_Array_shrink___redArg(v_xs_1072_, v_i_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Vector_shrink___boxed(lean_object* v_00_u03b1_1075_, lean_object* v_n_1076_, lean_object* v_xs_1077_, lean_object* v_i_1078_){
_start:
{
lean_object* v_res_1079_; 
v_res_1079_ = l_Vector_shrink(v_00_u03b1_1075_, v_n_1076_, v_xs_1077_, v_i_1078_);
lean_dec(v_i_1078_);
lean_dec(v_n_1076_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Vector_map___redArg___lam__0(lean_object* v_f_1080_, lean_object* v_x_1081_){
_start:
{
lean_object* v___x_1082_; 
v___x_1082_ = lean_apply_1(v_f_1080_, v_x_1081_);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l_Vector_map___redArg(lean_object* v_f_1083_, lean_object* v_xs_1084_){
_start:
{
lean_object* v___f_1085_; lean_object* v___x_1086_; size_t v_sz_1087_; size_t v___x_1088_; lean_object* v___x_1089_; 
v___f_1085_ = lean_alloc_closure((void*)(l_Vector_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1085_, 0, v_f_1083_);
v___x_1086_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1087_ = lean_array_size(v_xs_1084_);
v___x_1088_ = ((size_t)0ULL);
v___x_1089_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1086_, v___f_1085_, v_sz_1087_, v___x_1088_, v_xs_1084_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l_Vector_map(lean_object* v_00_u03b1_1090_, lean_object* v_00_u03b2_1091_, lean_object* v_n_1092_, lean_object* v_f_1093_, lean_object* v_xs_1094_){
_start:
{
lean_object* v___f_1095_; lean_object* v___x_1096_; size_t v_sz_1097_; size_t v___x_1098_; lean_object* v___x_1099_; 
v___f_1095_ = lean_alloc_closure((void*)(l_Vector_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1095_, 0, v_f_1093_);
v___x_1096_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1097_ = lean_array_size(v_xs_1094_);
v___x_1098_ = ((size_t)0ULL);
v___x_1099_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1096_, v___f_1095_, v_sz_1097_, v___x_1098_, v_xs_1094_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Vector_map___boxed(lean_object* v_00_u03b1_1100_, lean_object* v_00_u03b2_1101_, lean_object* v_n_1102_, lean_object* v_f_1103_, lean_object* v_xs_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Vector_map(v_00_u03b1_1100_, v_00_u03b2_1101_, v_n_1102_, v_f_1103_, v_xs_1104_);
lean_dec(v_n_1102_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdx___redArg___lam__0(lean_object* v_f_1106_, lean_object* v_i_1107_, lean_object* v_a_1108_, lean_object* v_x_1109_){
_start:
{
lean_object* v___x_1110_; 
v___x_1110_ = lean_apply_2(v_f_1106_, v_i_1107_, v_a_1108_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdx___redArg(lean_object* v_f_1111_, lean_object* v_xs_1112_){
_start:
{
lean_object* v___f_1113_; lean_object* v___x_1114_; size_t v_sz_1115_; size_t v___x_1116_; lean_object* v___x_1117_; 
v___f_1113_ = lean_alloc_closure((void*)(l_Vector_mapIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1113_, 0, v_f_1111_);
v___x_1114_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1115_ = lean_array_size(v_xs_1112_);
v___x_1116_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1112_);
v___x_1117_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1114_, v_xs_1112_, v___f_1113_, v_sz_1115_, v___x_1116_, v_xs_1112_);
lean_dec_ref(v_xs_1112_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdx(lean_object* v_00_u03b1_1118_, lean_object* v_00_u03b2_1119_, lean_object* v_n_1120_, lean_object* v_f_1121_, lean_object* v_xs_1122_){
_start:
{
lean_object* v___f_1123_; lean_object* v___x_1124_; size_t v_sz_1125_; size_t v___x_1126_; lean_object* v___x_1127_; 
v___f_1123_ = lean_alloc_closure((void*)(l_Vector_mapIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1123_, 0, v_f_1121_);
v___x_1124_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1125_ = lean_array_size(v_xs_1122_);
v___x_1126_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1122_);
v___x_1127_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1124_, v_xs_1122_, v___f_1123_, v_sz_1125_, v___x_1126_, v_xs_1122_);
lean_dec_ref(v_xs_1122_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdx___boxed(lean_object* v_00_u03b1_1128_, lean_object* v_00_u03b2_1129_, lean_object* v_n_1130_, lean_object* v_f_1131_, lean_object* v_xs_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Vector_mapIdx(v_00_u03b1_1128_, v_00_u03b2_1129_, v_n_1130_, v_f_1131_, v_xs_1132_);
lean_dec(v_n_1130_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___redArg___lam__0(lean_object* v_f_1134_, lean_object* v_x1_1135_, lean_object* v_x2_1136_, lean_object* v_x3_1137_){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = lean_apply_3(v_f_1134_, v_x1_1135_, v_x2_1136_, lean_box(0));
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___redArg(lean_object* v_xs_1139_, lean_object* v_f_1140_){
_start:
{
lean_object* v___f_1141_; lean_object* v___x_1142_; size_t v_sz_1143_; size_t v___x_1144_; lean_object* v___x_1145_; 
v___f_1141_ = lean_alloc_closure((void*)(l_Vector_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1141_, 0, v_f_1140_);
v___x_1142_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1143_ = lean_array_size(v_xs_1139_);
v___x_1144_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1139_);
v___x_1145_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1142_, v_xs_1139_, v___f_1141_, v_sz_1143_, v___x_1144_, v_xs_1139_);
lean_dec_ref(v_xs_1139_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdx(lean_object* v_00_u03b1_1146_, lean_object* v_n_1147_, lean_object* v_00_u03b2_1148_, lean_object* v_xs_1149_, lean_object* v_f_1150_){
_start:
{
lean_object* v___f_1151_; lean_object* v___x_1152_; size_t v_sz_1153_; size_t v___x_1154_; lean_object* v___x_1155_; 
v___f_1151_ = lean_alloc_closure((void*)(l_Vector_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1151_, 0, v_f_1150_);
v___x_1152_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1153_ = lean_array_size(v_xs_1149_);
v___x_1154_ = ((size_t)0ULL);
lean_inc_ref(v_xs_1149_);
v___x_1155_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1152_, v_xs_1149_, v___f_1151_, v_sz_1153_, v___x_1154_, v_xs_1149_);
lean_dec_ref(v_xs_1149_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdx___boxed(lean_object* v_00_u03b1_1156_, lean_object* v_n_1157_, lean_object* v_00_u03b2_1158_, lean_object* v_xs_1159_, lean_object* v_f_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Vector_mapFinIdx(v_00_u03b1_1156_, v_n_1157_, v_00_u03b2_1158_, v_xs_1159_, v_f_1160_);
lean_dec(v_n_1157_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0___boxed(lean_object* v_k_1162_, lean_object* v_acc_1163_, lean_object* v_n_1164_, lean_object* v_inst_1165_, lean_object* v_f_1166_, lean_object* v_xs_1167_, lean_object* v_____do__lift_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0(v_k_1162_, v_acc_1163_, v_n_1164_, v_inst_1165_, v_f_1166_, v_xs_1167_, v_____do__lift_1168_);
lean_dec(v_k_1162_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(lean_object* v_n_1170_, lean_object* v_inst_1171_, lean_object* v_f_1172_, lean_object* v_xs_1173_, lean_object* v_k_1174_, lean_object* v_acc_1175_){
_start:
{
lean_object* v_toApplicative_1176_; lean_object* v_toBind_1177_; lean_object* v_toPure_1178_; uint8_t v___x_1179_; 
v_toApplicative_1176_ = lean_ctor_get(v_inst_1171_, 0);
v_toBind_1177_ = lean_ctor_get(v_inst_1171_, 1);
lean_inc(v_toBind_1177_);
v_toPure_1178_ = lean_ctor_get(v_toApplicative_1176_, 1);
v___x_1179_ = lean_nat_dec_lt(v_k_1174_, v_n_1170_);
if (v___x_1179_ == 0)
{
lean_object* v___x_1180_; 
lean_inc(v_toPure_1178_);
lean_dec(v_toBind_1177_);
lean_dec(v_k_1174_);
lean_dec_ref(v_xs_1173_);
lean_dec(v_f_1172_);
lean_dec_ref(v_inst_1171_);
lean_dec(v_n_1170_);
v___x_1180_ = lean_apply_2(v_toPure_1178_, lean_box(0), v_acc_1175_);
return v___x_1180_;
}
else
{
lean_object* v___f_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
lean_inc_ref(v_xs_1173_);
lean_inc(v_f_1172_);
lean_inc(v_k_1174_);
v___f_1181_ = lean_alloc_closure((void*)(l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1181_, 0, v_k_1174_);
lean_closure_set(v___f_1181_, 1, v_acc_1175_);
lean_closure_set(v___f_1181_, 2, v_n_1170_);
lean_closure_set(v___f_1181_, 3, v_inst_1171_);
lean_closure_set(v___f_1181_, 4, v_f_1172_);
lean_closure_set(v___f_1181_, 5, v_xs_1173_);
v___x_1182_ = lean_array_fget(v_xs_1173_, v_k_1174_);
lean_dec(v_k_1174_);
lean_dec_ref(v_xs_1173_);
v___x_1183_ = lean_apply_1(v_f_1172_, v___x_1182_);
v___x_1184_ = lean_apply_4(v_toBind_1177_, lean_box(0), lean_box(0), v___x_1183_, v___f_1181_);
return v___x_1184_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg___lam__0(lean_object* v_k_1185_, lean_object* v_acc_1186_, lean_object* v_n_1187_, lean_object* v_inst_1188_, lean_object* v_f_1189_, lean_object* v_xs_1190_, lean_object* v_____do__lift_1191_){
_start:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1192_ = lean_unsigned_to_nat(1u);
v___x_1193_ = lean_nat_add(v_k_1185_, v___x_1192_);
v___x_1194_ = lean_array_push(v_acc_1186_, v_____do__lift_1191_);
v___x_1195_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(v_n_1187_, v_inst_1188_, v_f_1189_, v_xs_1190_, v___x_1193_, v___x_1194_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go(lean_object* v_m_1196_, lean_object* v_00_u03b1_1197_, lean_object* v_00_u03b2_1198_, lean_object* v_n_1199_, lean_object* v_inst_1200_, lean_object* v_f_1201_, lean_object* v_xs_1202_, lean_object* v_k_1203_, lean_object* v_h_1204_, lean_object* v_acc_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(v_n_1199_, v_inst_1200_, v_f_1201_, v_xs_1202_, v_k_1203_, v_acc_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapM___redArg(lean_object* v_n_1209_, lean_object* v_inst_1210_, lean_object* v_f_1211_, lean_object* v_xs_1212_){
_start:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1213_ = lean_unsigned_to_nat(0u);
v___x_1214_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1215_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(v_n_1209_, v_inst_1210_, v_f_1211_, v_xs_1212_, v___x_1213_, v___x_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapM(lean_object* v_m_1216_, lean_object* v_00_u03b1_1217_, lean_object* v_00_u03b2_1218_, lean_object* v_n_1219_, lean_object* v_inst_1220_, lean_object* v_f_1221_, lean_object* v_xs_1222_){
_start:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1223_ = lean_unsigned_to_nat(0u);
v___x_1224_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1225_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___redArg(v_n_1219_, v_inst_1220_, v_f_1221_, v_xs_1222_, v___x_1223_, v___x_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Vector_forM___redArg___lam__0(lean_object* v_f_1226_, lean_object* v_x_1227_, lean_object* v___y_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = lean_apply_1(v_f_1226_, v___y_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Vector_forM___redArg(lean_object* v_inst_1230_, lean_object* v_xs_1231_, lean_object* v_f_1232_){
_start:
{
lean_object* v_toApplicative_1233_; lean_object* v_toPure_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; uint8_t v___x_1238_; 
v_toApplicative_1233_ = lean_ctor_get(v_inst_1230_, 0);
v_toPure_1234_ = lean_ctor_get(v_toApplicative_1233_, 1);
v___x_1235_ = lean_unsigned_to_nat(0u);
v___x_1236_ = lean_array_get_size(v_xs_1231_);
v___x_1237_ = lean_box(0);
v___x_1238_ = lean_nat_dec_lt(v___x_1235_, v___x_1236_);
if (v___x_1238_ == 0)
{
lean_object* v___x_1239_; 
lean_inc(v_toPure_1234_);
lean_dec(v_f_1232_);
lean_dec_ref(v_xs_1231_);
lean_dec_ref(v_inst_1230_);
v___x_1239_ = lean_apply_2(v_toPure_1234_, lean_box(0), v___x_1237_);
return v___x_1239_;
}
else
{
lean_object* v___f_1240_; size_t v___x_1241_; size_t v___x_1242_; lean_object* v___x_1243_; 
v___f_1240_ = lean_alloc_closure((void*)(l_Vector_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1240_, 0, v_f_1232_);
v___x_1241_ = ((size_t)0ULL);
v___x_1242_ = lean_usize_of_nat(v___x_1236_);
v___x_1243_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1230_, v___f_1240_, v_xs_1231_, v___x_1241_, v___x_1242_, v___x_1237_);
return v___x_1243_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_forM(lean_object* v_m_1244_, lean_object* v_00_u03b1_1245_, lean_object* v_n_1246_, lean_object* v_inst_1247_, lean_object* v_xs_1248_, lean_object* v_f_1249_){
_start:
{
lean_object* v_toApplicative_1250_; lean_object* v_toPure_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; uint8_t v___x_1255_; 
v_toApplicative_1250_ = lean_ctor_get(v_inst_1247_, 0);
v_toPure_1251_ = lean_ctor_get(v_toApplicative_1250_, 1);
v___x_1252_ = lean_unsigned_to_nat(0u);
v___x_1253_ = lean_array_get_size(v_xs_1248_);
v___x_1254_ = lean_box(0);
v___x_1255_ = lean_nat_dec_lt(v___x_1252_, v___x_1253_);
if (v___x_1255_ == 0)
{
lean_object* v___x_1256_; 
lean_inc(v_toPure_1251_);
lean_dec(v_f_1249_);
lean_dec_ref(v_xs_1248_);
lean_dec_ref(v_inst_1247_);
v___x_1256_ = lean_apply_2(v_toPure_1251_, lean_box(0), v___x_1254_);
return v___x_1256_;
}
else
{
lean_object* v___f_1257_; size_t v___x_1258_; size_t v___x_1259_; lean_object* v___x_1260_; 
v___f_1257_ = lean_alloc_closure((void*)(l_Vector_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1257_, 0, v_f_1249_);
v___x_1258_ = ((size_t)0ULL);
v___x_1259_ = lean_usize_of_nat(v___x_1253_);
v___x_1260_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1247_, v___f_1257_, v_xs_1248_, v___x_1258_, v___x_1259_, v___x_1254_);
return v___x_1260_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_forM___boxed(lean_object* v_m_1261_, lean_object* v_00_u03b1_1262_, lean_object* v_n_1263_, lean_object* v_inst_1264_, lean_object* v_xs_1265_, lean_object* v_f_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Vector_forM(v_m_1261_, v_00_u03b1_1262_, v_n_1263_, v_inst_1264_, v_xs_1265_, v_f_1266_);
lean_dec(v_n_1263_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0___boxed(lean_object* v_i_1268_, lean_object* v_acc_1269_, lean_object* v_n_1270_, lean_object* v_inst_1271_, lean_object* v_xs_1272_, lean_object* v_f_1273_, lean_object* v_____do__lift_1274_){
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0(v_i_1268_, v_acc_1269_, v_n_1270_, v_inst_1271_, v_xs_1272_, v_f_1273_, v_____do__lift_1274_);
lean_dec_ref(v_____do__lift_1274_);
lean_dec(v_i_1268_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(lean_object* v_n_1276_, lean_object* v_inst_1277_, lean_object* v_xs_1278_, lean_object* v_f_1279_, lean_object* v_i_1280_, lean_object* v_acc_1281_){
_start:
{
lean_object* v_toApplicative_1282_; lean_object* v_toBind_1283_; lean_object* v_toPure_1284_; uint8_t v___x_1285_; 
v_toApplicative_1282_ = lean_ctor_get(v_inst_1277_, 0);
v_toBind_1283_ = lean_ctor_get(v_inst_1277_, 1);
lean_inc(v_toBind_1283_);
v_toPure_1284_ = lean_ctor_get(v_toApplicative_1282_, 1);
v___x_1285_ = lean_nat_dec_lt(v_i_1280_, v_n_1276_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1286_; 
lean_inc(v_toPure_1284_);
lean_dec(v_toBind_1283_);
lean_dec(v_i_1280_);
lean_dec(v_f_1279_);
lean_dec_ref(v_xs_1278_);
lean_dec_ref(v_inst_1277_);
lean_dec(v_n_1276_);
v___x_1286_ = lean_apply_2(v_toPure_1284_, lean_box(0), v_acc_1281_);
return v___x_1286_;
}
else
{
lean_object* v___f_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
lean_inc(v_f_1279_);
lean_inc_ref(v_xs_1278_);
lean_inc(v_i_1280_);
v___f_1287_ = lean_alloc_closure((void*)(l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1287_, 0, v_i_1280_);
lean_closure_set(v___f_1287_, 1, v_acc_1281_);
lean_closure_set(v___f_1287_, 2, v_n_1276_);
lean_closure_set(v___f_1287_, 3, v_inst_1277_);
lean_closure_set(v___f_1287_, 4, v_xs_1278_);
lean_closure_set(v___f_1287_, 5, v_f_1279_);
v___x_1288_ = lean_array_fget(v_xs_1278_, v_i_1280_);
lean_dec(v_i_1280_);
lean_dec_ref(v_xs_1278_);
v___x_1289_ = lean_apply_1(v_f_1279_, v___x_1288_);
v___x_1290_ = lean_apply_4(v_toBind_1283_, lean_box(0), lean_box(0), v___x_1289_, v___f_1287_);
return v___x_1290_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg___lam__0(lean_object* v_i_1291_, lean_object* v_acc_1292_, lean_object* v_n_1293_, lean_object* v_inst_1294_, lean_object* v_xs_1295_, lean_object* v_f_1296_, lean_object* v_____do__lift_1297_){
_start:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1298_ = lean_unsigned_to_nat(1u);
v___x_1299_ = lean_nat_add(v_i_1291_, v___x_1298_);
v___x_1300_ = l_Array_append___redArg(v_acc_1292_, v_____do__lift_1297_);
v___x_1301_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(v_n_1293_, v_inst_1294_, v_xs_1295_, v_f_1296_, v___x_1299_, v___x_1300_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go(lean_object* v_m_1302_, lean_object* v_00_u03b1_1303_, lean_object* v_n_1304_, lean_object* v_00_u03b2_1305_, lean_object* v_k_1306_, lean_object* v_inst_1307_, lean_object* v_xs_1308_, lean_object* v_f_1309_, lean_object* v_i_1310_, lean_object* v_h_1311_, lean_object* v_acc_1312_){
_start:
{
lean_object* v___x_1313_; 
v___x_1313_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(v_n_1304_, v_inst_1307_, v_xs_1308_, v_f_1309_, v_i_1310_, v_acc_1312_);
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___boxed(lean_object* v_m_1314_, lean_object* v_00_u03b1_1315_, lean_object* v_n_1316_, lean_object* v_00_u03b2_1317_, lean_object* v_k_1318_, lean_object* v_inst_1319_, lean_object* v_xs_1320_, lean_object* v_f_1321_, lean_object* v_i_1322_, lean_object* v_h_1323_, lean_object* v_acc_1324_){
_start:
{
lean_object* v_res_1325_; 
v_res_1325_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go(v_m_1314_, v_00_u03b1_1315_, v_n_1316_, v_00_u03b2_1317_, v_k_1318_, v_inst_1319_, v_xs_1320_, v_f_1321_, v_i_1322_, v_h_1323_, v_acc_1324_);
lean_dec(v_k_1318_);
return v_res_1325_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMapM___redArg(lean_object* v_n_1326_, lean_object* v_inst_1327_, lean_object* v_xs_1328_, lean_object* v_f_1329_){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1330_ = lean_unsigned_to_nat(0u);
v___x_1331_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1332_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(v_n_1326_, v_inst_1327_, v_xs_1328_, v_f_1329_, v___x_1330_, v___x_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMapM(lean_object* v_m_1333_, lean_object* v_00_u03b1_1334_, lean_object* v_n_1335_, lean_object* v_00_u03b2_1336_, lean_object* v_k_1337_, lean_object* v_inst_1338_, lean_object* v_xs_1339_, lean_object* v_f_1340_){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1341_ = lean_unsigned_to_nat(0u);
v___x_1342_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1343_ = l___private_Init_Data_Vector_Basic_0__Vector_flatMapM_go___redArg(v_n_1335_, v_inst_1338_, v_xs_1339_, v_f_1340_, v___x_1341_, v___x_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMapM___boxed(lean_object* v_m_1344_, lean_object* v_00_u03b1_1345_, lean_object* v_n_1346_, lean_object* v_00_u03b2_1347_, lean_object* v_k_1348_, lean_object* v_inst_1349_, lean_object* v_xs_1350_, lean_object* v_f_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l_Vector_flatMapM(v_m_1344_, v_00_u03b1_1345_, v_n_1346_, v_00_u03b2_1347_, v_k_1348_, v_inst_1349_, v_xs_1350_, v_f_1351_);
lean_dec(v_k_1348_);
return v_res_1352_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___lam__0___boxed(lean_object* v_j_1353_, lean_object* v_ys_1354_, lean_object* v_inst_1355_, lean_object* v_xs_1356_, lean_object* v_f_1357_, lean_object* v_n_1358_, lean_object* v_____do__lift_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_Vector_mapFinIdxM_map___redArg___lam__0(v_j_1353_, v_ys_1354_, v_inst_1355_, v_xs_1356_, v_f_1357_, v_n_1358_, v_____do__lift_1359_);
lean_dec(v_n_1358_);
lean_dec(v_j_1353_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg(lean_object* v_inst_1361_, lean_object* v_xs_1362_, lean_object* v_f_1363_, lean_object* v_i_1364_, lean_object* v_j_1365_, lean_object* v_ys_1366_){
_start:
{
lean_object* v_toApplicative_1367_; lean_object* v_toBind_1368_; lean_object* v_toPure_1369_; lean_object* v_zero_1370_; uint8_t v_isZero_1371_; 
v_toApplicative_1367_ = lean_ctor_get(v_inst_1361_, 0);
v_toBind_1368_ = lean_ctor_get(v_inst_1361_, 1);
lean_inc(v_toBind_1368_);
v_toPure_1369_ = lean_ctor_get(v_toApplicative_1367_, 1);
v_zero_1370_ = lean_unsigned_to_nat(0u);
v_isZero_1371_ = lean_nat_dec_eq(v_i_1364_, v_zero_1370_);
if (v_isZero_1371_ == 1)
{
lean_object* v___x_1372_; 
lean_inc(v_toPure_1369_);
lean_dec(v_toBind_1368_);
lean_dec(v_j_1365_);
lean_dec(v_f_1363_);
lean_dec_ref(v_xs_1362_);
lean_dec_ref(v_inst_1361_);
v___x_1372_ = lean_apply_2(v_toPure_1369_, lean_box(0), v_ys_1366_);
return v___x_1372_;
}
else
{
lean_object* v_one_1373_; lean_object* v_n_1374_; lean_object* v___f_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; 
v_one_1373_ = lean_unsigned_to_nat(1u);
v_n_1374_ = lean_nat_sub(v_i_1364_, v_one_1373_);
lean_inc(v_f_1363_);
lean_inc_ref(v_xs_1362_);
lean_inc(v_j_1365_);
v___f_1375_ = lean_alloc_closure((void*)(l_Vector_mapFinIdxM_map___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1375_, 0, v_j_1365_);
lean_closure_set(v___f_1375_, 1, v_ys_1366_);
lean_closure_set(v___f_1375_, 2, v_inst_1361_);
lean_closure_set(v___f_1375_, 3, v_xs_1362_);
lean_closure_set(v___f_1375_, 4, v_f_1363_);
lean_closure_set(v___f_1375_, 5, v_n_1374_);
v___x_1376_ = lean_array_fget(v_xs_1362_, v_j_1365_);
lean_dec_ref(v_xs_1362_);
v___x_1377_ = lean_apply_3(v_f_1363_, v_j_1365_, v___x_1376_, lean_box(0));
v___x_1378_ = lean_apply_4(v_toBind_1368_, lean_box(0), lean_box(0), v___x_1377_, v___f_1375_);
return v___x_1378_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___lam__0(lean_object* v_j_1379_, lean_object* v_ys_1380_, lean_object* v_inst_1381_, lean_object* v_xs_1382_, lean_object* v_f_1383_, lean_object* v_n_1384_, lean_object* v_____do__lift_1385_){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v___x_1386_ = lean_unsigned_to_nat(1u);
v___x_1387_ = lean_nat_add(v_j_1379_, v___x_1386_);
v___x_1388_ = lean_array_push(v_ys_1380_, v_____do__lift_1385_);
v___x_1389_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1381_, v_xs_1382_, v_f_1383_, v_n_1384_, v___x_1387_, v___x_1388_);
return v___x_1389_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___redArg___boxed(lean_object* v_inst_1390_, lean_object* v_xs_1391_, lean_object* v_f_1392_, lean_object* v_i_1393_, lean_object* v_j_1394_, lean_object* v_ys_1395_){
_start:
{
lean_object* v_res_1396_; 
v_res_1396_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1390_, v_xs_1391_, v_f_1392_, v_i_1393_, v_j_1394_, v_ys_1395_);
lean_dec(v_i_1393_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map(lean_object* v_n_1397_, lean_object* v_00_u03b1_1398_, lean_object* v_00_u03b2_1399_, lean_object* v_m_1400_, lean_object* v_inst_1401_, lean_object* v_xs_1402_, lean_object* v_f_1403_, lean_object* v_i_1404_, lean_object* v_j_1405_, lean_object* v_inv_1406_, lean_object* v_ys_1407_){
_start:
{
lean_object* v___x_1408_; 
v___x_1408_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1401_, v_xs_1402_, v_f_1403_, v_i_1404_, v_j_1405_, v_ys_1407_);
return v___x_1408_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM_map___boxed(lean_object* v_n_1409_, lean_object* v_00_u03b1_1410_, lean_object* v_00_u03b2_1411_, lean_object* v_m_1412_, lean_object* v_inst_1413_, lean_object* v_xs_1414_, lean_object* v_f_1415_, lean_object* v_i_1416_, lean_object* v_j_1417_, lean_object* v_inv_1418_, lean_object* v_ys_1419_){
_start:
{
lean_object* v_res_1420_; 
v_res_1420_ = l_Vector_mapFinIdxM_map(v_n_1409_, v_00_u03b1_1410_, v_00_u03b2_1411_, v_m_1412_, v_inst_1413_, v_xs_1414_, v_f_1415_, v_i_1416_, v_j_1417_, v_inv_1418_, v_ys_1419_);
lean_dec(v_i_1416_);
lean_dec(v_n_1409_);
return v_res_1420_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___redArg(lean_object* v_n_1421_, lean_object* v_inst_1422_, lean_object* v_xs_1423_, lean_object* v_f_1424_){
_start:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1425_ = lean_unsigned_to_nat(0u);
v___x_1426_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1427_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1422_, v_xs_1423_, v_f_1424_, v_n_1421_, v___x_1425_, v___x_1426_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___redArg___boxed(lean_object* v_n_1428_, lean_object* v_inst_1429_, lean_object* v_xs_1430_, lean_object* v_f_1431_){
_start:
{
lean_object* v_res_1432_; 
v_res_1432_ = l_Vector_mapFinIdxM___redArg(v_n_1428_, v_inst_1429_, v_xs_1430_, v_f_1431_);
lean_dec(v_n_1428_);
return v_res_1432_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM(lean_object* v_n_1433_, lean_object* v_00_u03b1_1434_, lean_object* v_00_u03b2_1435_, lean_object* v_m_1436_, lean_object* v_inst_1437_, lean_object* v_xs_1438_, lean_object* v_f_1439_){
_start:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1440_ = lean_unsigned_to_nat(0u);
v___x_1441_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1442_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1437_, v_xs_1438_, v_f_1439_, v_n_1433_, v___x_1440_, v___x_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapFinIdxM___boxed(lean_object* v_n_1443_, lean_object* v_00_u03b1_1444_, lean_object* v_00_u03b2_1445_, lean_object* v_m_1446_, lean_object* v_inst_1447_, lean_object* v_xs_1448_, lean_object* v_f_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l_Vector_mapFinIdxM(v_n_1443_, v_00_u03b1_1444_, v_00_u03b2_1445_, v_m_1446_, v_inst_1447_, v_xs_1448_, v_f_1449_);
lean_dec(v_n_1443_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdxM___redArg(lean_object* v_n_1451_, lean_object* v_inst_1452_, lean_object* v_f_1453_, lean_object* v_xs_1454_){
_start:
{
lean_object* v___f_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___f_1455_ = lean_alloc_closure((void*)(l_Vector_mapIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1455_, 0, v_f_1453_);
v___x_1456_ = lean_unsigned_to_nat(0u);
v___x_1457_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1458_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1452_, v_xs_1454_, v___f_1455_, v_n_1451_, v___x_1456_, v___x_1457_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdxM___redArg___boxed(lean_object* v_n_1459_, lean_object* v_inst_1460_, lean_object* v_f_1461_, lean_object* v_xs_1462_){
_start:
{
lean_object* v_res_1463_; 
v_res_1463_ = l_Vector_mapIdxM___redArg(v_n_1459_, v_inst_1460_, v_f_1461_, v_xs_1462_);
lean_dec(v_n_1459_);
return v_res_1463_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdxM(lean_object* v_n_1464_, lean_object* v_00_u03b1_1465_, lean_object* v_00_u03b2_1466_, lean_object* v_m_1467_, lean_object* v_inst_1468_, lean_object* v_f_1469_, lean_object* v_xs_1470_){
_start:
{
lean_object* v___f_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___f_1471_ = lean_alloc_closure((void*)(l_Vector_mapIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1471_, 0, v_f_1469_);
v___x_1472_ = lean_unsigned_to_nat(0u);
v___x_1473_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1474_ = l_Vector_mapFinIdxM_map___redArg(v_inst_1468_, v_xs_1470_, v___f_1471_, v_n_1464_, v___x_1472_, v___x_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT lean_object* l_Vector_mapIdxM___boxed(lean_object* v_n_1475_, lean_object* v_00_u03b1_1476_, lean_object* v_00_u03b2_1477_, lean_object* v_m_1478_, lean_object* v_inst_1479_, lean_object* v_f_1480_, lean_object* v_xs_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l_Vector_mapIdxM(v_n_1475_, v_00_u03b1_1476_, v_00_u03b2_1477_, v_m_1478_, v_inst_1479_, v_f_1480_, v_xs_1481_);
lean_dec(v_n_1475_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l_Vector_firstM___redArg(lean_object* v_inst_1483_, lean_object* v_f_1484_, lean_object* v_xs_1485_){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1486_ = lean_unsigned_to_nat(0u);
v___x_1487_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_box(0), lean_box(0), lean_box(0), v_inst_1483_, v_f_1484_, v_xs_1485_, v___x_1486_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_Vector_firstM(lean_object* v_00_u03b2_1488_, lean_object* v_n_1489_, lean_object* v_00_u03b1_1490_, lean_object* v_m_1491_, lean_object* v_inst_1492_, lean_object* v_f_1493_, lean_object* v_xs_1494_){
_start:
{
lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1495_ = lean_unsigned_to_nat(0u);
v___x_1496_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_box(0), lean_box(0), lean_box(0), v_inst_1492_, v_f_1493_, v_xs_1494_, v___x_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Vector_firstM___boxed(lean_object* v_00_u03b2_1497_, lean_object* v_n_1498_, lean_object* v_00_u03b1_1499_, lean_object* v_m_1500_, lean_object* v_inst_1501_, lean_object* v_f_1502_, lean_object* v_xs_1503_){
_start:
{
lean_object* v_res_1504_; 
v_res_1504_ = l_Vector_firstM(v_00_u03b2_1497_, v_n_1498_, v_00_u03b1_1499_, v_m_1500_, v_inst_1501_, v_f_1502_, v_xs_1503_);
lean_dec(v_n_1498_);
return v_res_1504_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatten___redArg___lam__0(lean_object* v_x_1505_){
_start:
{
lean_inc_ref(v_x_1505_);
return v_x_1505_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatten___redArg___lam__0___boxed(lean_object* v_x_1506_){
_start:
{
lean_object* v_res_1507_; 
v_res_1507_ = l_Vector_flatten___redArg___lam__0(v_x_1506_);
lean_dec_ref(v_x_1506_);
return v_res_1507_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatten___redArg(lean_object* v_xs_1512_){
_start:
{
lean_object* v___f_1513_; lean_object* v___x_1514_; size_t v_sz_1515_; size_t v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; uint8_t v___x_1521_; 
v___f_1513_ = ((lean_object*)(l_Vector_flatten___redArg___closed__0));
v___x_1514_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1515_ = lean_array_size(v_xs_1512_);
v___x_1516_ = ((size_t)0ULL);
v___x_1517_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1514_, v___f_1513_, v_sz_1515_, v___x_1516_, v_xs_1512_);
v___x_1518_ = lean_unsigned_to_nat(0u);
v___x_1519_ = ((lean_object*)(l_Vector_flatten___redArg___closed__1));
v___x_1520_ = lean_array_get_size(v___x_1517_);
v___x_1521_ = lean_nat_dec_lt(v___x_1518_, v___x_1520_);
if (v___x_1521_ == 0)
{
lean_dec(v___x_1517_);
return v___x_1519_;
}
else
{
lean_object* v___f_1522_; size_t v___x_1523_; lean_object* v___x_1524_; 
v___f_1522_ = ((lean_object*)(l_Vector_flatten___redArg___closed__2));
v___x_1523_ = lean_usize_of_nat(v___x_1520_);
v___x_1524_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1514_, v___f_1522_, v___x_1517_, v___x_1516_, v___x_1523_, v___x_1519_);
return v___x_1524_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_flatten(lean_object* v_00_u03b1_1525_, lean_object* v_n_1526_, lean_object* v_m_1527_, lean_object* v_xs_1528_){
_start:
{
lean_object* v___f_1529_; lean_object* v___x_1530_; size_t v_sz_1531_; size_t v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; uint8_t v___x_1537_; 
v___f_1529_ = ((lean_object*)(l_Vector_flatten___redArg___closed__0));
v___x_1530_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v_sz_1531_ = lean_array_size(v_xs_1528_);
v___x_1532_ = ((size_t)0ULL);
v___x_1533_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1530_, v___f_1529_, v_sz_1531_, v___x_1532_, v_xs_1528_);
v___x_1534_ = lean_unsigned_to_nat(0u);
v___x_1535_ = ((lean_object*)(l_Vector_flatten___redArg___closed__1));
v___x_1536_ = lean_array_get_size(v___x_1533_);
v___x_1537_ = lean_nat_dec_lt(v___x_1534_, v___x_1536_);
if (v___x_1537_ == 0)
{
lean_dec(v___x_1533_);
return v___x_1535_;
}
else
{
lean_object* v___f_1538_; size_t v___x_1539_; lean_object* v___x_1540_; 
v___f_1538_ = ((lean_object*)(l_Vector_flatten___redArg___closed__2));
v___x_1539_ = lean_usize_of_nat(v___x_1536_);
v___x_1540_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1530_, v___f_1538_, v___x_1533_, v___x_1532_, v___x_1539_, v___x_1535_);
return v___x_1540_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_flatten___boxed(lean_object* v_00_u03b1_1541_, lean_object* v_n_1542_, lean_object* v_m_1543_, lean_object* v_xs_1544_){
_start:
{
lean_object* v_res_1545_; 
v_res_1545_ = l_Vector_flatten(v_00_u03b1_1541_, v_n_1542_, v_m_1543_, v_xs_1544_);
lean_dec(v_m_1543_);
lean_dec(v_n_1542_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMap___redArg___lam__0(lean_object* v_f_1546_, lean_object* v_x1_1547_, lean_object* v_x2_1548_){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; 
v___x_1549_ = lean_apply_1(v_f_1546_, v_x2_1548_);
v___x_1550_ = l_Array_append___redArg(v_x1_1547_, v___x_1549_);
lean_dec_ref(v___x_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Vector_flatMap___redArg(lean_object* v_xs_1551_, lean_object* v_f_1552_){
_start:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; uint8_t v___x_1557_; 
v___x_1553_ = lean_unsigned_to_nat(0u);
v___x_1554_ = ((lean_object*)(l_Vector_flatten___redArg___closed__1));
v___x_1555_ = lean_array_get_size(v_xs_1551_);
v___x_1556_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_1557_ = lean_nat_dec_lt(v___x_1553_, v___x_1555_);
if (v___x_1557_ == 0)
{
lean_dec_ref(v_f_1552_);
lean_dec_ref(v_xs_1551_);
return v___x_1554_;
}
else
{
lean_object* v___f_1558_; size_t v___x_1559_; size_t v___x_1560_; lean_object* v___x_1561_; 
v___f_1558_ = lean_alloc_closure((void*)(l_Vector_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1558_, 0, v_f_1552_);
v___x_1559_ = ((size_t)0ULL);
v___x_1560_ = lean_usize_of_nat(v___x_1555_);
v___x_1561_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1556_, v___f_1558_, v_xs_1551_, v___x_1559_, v___x_1560_, v___x_1554_);
return v___x_1561_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_flatMap(lean_object* v_00_u03b1_1562_, lean_object* v_n_1563_, lean_object* v_00_u03b2_1564_, lean_object* v_m_1565_, lean_object* v_xs_1566_, lean_object* v_f_1567_){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1568_ = lean_unsigned_to_nat(0u);
v___x_1569_ = ((lean_object*)(l_Vector_flatten___redArg___closed__1));
v___x_1570_ = lean_array_get_size(v_xs_1566_);
v___x_1571_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_1572_ = lean_nat_dec_lt(v___x_1568_, v___x_1570_);
if (v___x_1572_ == 0)
{
lean_dec_ref(v_f_1567_);
lean_dec_ref(v_xs_1566_);
return v___x_1569_;
}
else
{
lean_object* v___f_1573_; size_t v___x_1574_; size_t v___x_1575_; lean_object* v___x_1576_; 
v___f_1573_ = lean_alloc_closure((void*)(l_Vector_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1573_, 0, v_f_1567_);
v___x_1574_ = ((size_t)0ULL);
v___x_1575_ = lean_usize_of_nat(v___x_1570_);
v___x_1576_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1571_, v___f_1573_, v_xs_1566_, v___x_1574_, v___x_1575_, v___x_1569_);
return v___x_1576_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_flatMap___boxed(lean_object* v_00_u03b1_1577_, lean_object* v_n_1578_, lean_object* v_00_u03b2_1579_, lean_object* v_m_1580_, lean_object* v_xs_1581_, lean_object* v_f_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_Vector_flatMap(v_00_u03b1_1577_, v_n_1578_, v_00_u03b2_1579_, v_m_1580_, v_xs_1581_, v_f_1582_);
lean_dec(v_m_1580_);
lean_dec(v_n_1578_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipIdx___redArg(lean_object* v_xs_1584_, lean_object* v_k_1585_){
_start:
{
lean_object* v___x_1586_; 
v___x_1586_ = l_Array_zipIdx___redArg(v_xs_1584_, v_k_1585_);
return v___x_1586_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipIdx___redArg___boxed(lean_object* v_xs_1587_, lean_object* v_k_1588_){
_start:
{
lean_object* v_res_1589_; 
v_res_1589_ = l_Vector_zipIdx___redArg(v_xs_1587_, v_k_1588_);
lean_dec(v_k_1588_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipIdx(lean_object* v_00_u03b1_1590_, lean_object* v_n_1591_, lean_object* v_xs_1592_, lean_object* v_k_1593_){
_start:
{
lean_object* v___x_1594_; 
v___x_1594_ = l_Array_zipIdx___redArg(v_xs_1592_, v_k_1593_);
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipIdx___boxed(lean_object* v_00_u03b1_1595_, lean_object* v_n_1596_, lean_object* v_xs_1597_, lean_object* v_k_1598_){
_start:
{
lean_object* v_res_1599_; 
v_res_1599_ = l_Vector_zipIdx(v_00_u03b1_1595_, v_n_1596_, v_xs_1597_, v_k_1598_);
lean_dec(v_k_1598_);
lean_dec(v_n_1596_);
return v_res_1599_;
}
}
LEAN_EXPORT lean_object* l_Vector_zip___redArg(lean_object* v_as_1600_, lean_object* v_bs_1601_){
_start:
{
lean_object* v___x_1602_; 
v___x_1602_ = l_Array_zip___redArg(v_as_1600_, v_bs_1601_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l_Vector_zip___redArg___boxed(lean_object* v_as_1603_, lean_object* v_bs_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Vector_zip___redArg(v_as_1603_, v_bs_1604_);
lean_dec_ref(v_bs_1604_);
lean_dec_ref(v_as_1603_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Vector_zip(lean_object* v_00_u03b1_1606_, lean_object* v_n_1607_, lean_object* v_00_u03b2_1608_, lean_object* v_as_1609_, lean_object* v_bs_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Array_zip___redArg(v_as_1609_, v_bs_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Vector_zip___boxed(lean_object* v_00_u03b1_1612_, lean_object* v_n_1613_, lean_object* v_00_u03b2_1614_, lean_object* v_as_1615_, lean_object* v_bs_1616_){
_start:
{
lean_object* v_res_1617_; 
v_res_1617_ = l_Vector_zip(v_00_u03b1_1612_, v_n_1613_, v_00_u03b2_1614_, v_as_1615_, v_bs_1616_);
lean_dec_ref(v_bs_1616_);
lean_dec_ref(v_as_1615_);
lean_dec(v_n_1613_);
return v_res_1617_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipWith___redArg(lean_object* v_f_1618_, lean_object* v_as_1619_, lean_object* v_bs_1620_){
_start:
{
lean_object* v___f_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___f_1621_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1621_, 0, v_f_1618_);
v___x_1622_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_1623_ = lean_unsigned_to_nat(0u);
v___x_1624_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1625_ = l_Array_zipWithMAux___redArg(v___x_1622_, v_as_1619_, v_bs_1620_, v___f_1621_, v___x_1623_, v___x_1624_);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipWith(lean_object* v_00_u03b1_1626_, lean_object* v_00_u03b2_1627_, lean_object* v_00_u03c6_1628_, lean_object* v_n_1629_, lean_object* v_f_1630_, lean_object* v_as_1631_, lean_object* v_bs_1632_){
_start:
{
lean_object* v___f_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; 
v___f_1633_ = lean_alloc_closure((void*)(l_Vector_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1633_, 0, v_f_1630_);
v___x_1634_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_1635_ = lean_unsigned_to_nat(0u);
v___x_1636_ = ((lean_object*)(l_Vector_mapM___redArg___closed__0));
v___x_1637_ = l_Array_zipWithMAux___redArg(v___x_1634_, v_as_1631_, v_bs_1632_, v___f_1633_, v___x_1635_, v___x_1636_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l_Vector_zipWith___boxed(lean_object* v_00_u03b1_1638_, lean_object* v_00_u03b2_1639_, lean_object* v_00_u03c6_1640_, lean_object* v_n_1641_, lean_object* v_f_1642_, lean_object* v_as_1643_, lean_object* v_bs_1644_){
_start:
{
lean_object* v_res_1645_; 
v_res_1645_ = l_Vector_zipWith(v_00_u03b1_1638_, v_00_u03b2_1639_, v_00_u03c6_1640_, v_n_1641_, v_f_1642_, v_as_1643_, v_bs_1644_);
lean_dec(v_n_1641_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l_Vector_unzip___redArg(lean_object* v_xs_1646_){
_start:
{
lean_object* v___x_1647_; lean_object* v_fst_1648_; lean_object* v_snd_1649_; lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1656_; 
v___x_1647_ = l_Array_unzip___redArg(v_xs_1646_);
v_fst_1648_ = lean_ctor_get(v___x_1647_, 0);
v_snd_1649_ = lean_ctor_get(v___x_1647_, 1);
v_isSharedCheck_1656_ = !lean_is_exclusive(v___x_1647_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1651_ = v___x_1647_;
v_isShared_1652_ = v_isSharedCheck_1656_;
goto v_resetjp_1650_;
}
else
{
lean_inc(v_snd_1649_);
lean_inc(v_fst_1648_);
lean_dec(v___x_1647_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1656_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
lean_object* v___x_1654_; 
if (v_isShared_1652_ == 0)
{
v___x_1654_ = v___x_1651_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_fst_1648_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v_snd_1649_);
v___x_1654_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
return v___x_1654_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_unzip___redArg___boxed(lean_object* v_xs_1657_){
_start:
{
lean_object* v_res_1658_; 
v_res_1658_ = l_Vector_unzip___redArg(v_xs_1657_);
lean_dec_ref(v_xs_1657_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l_Vector_unzip(lean_object* v_00_u03b1_1659_, lean_object* v_00_u03b2_1660_, lean_object* v_n_1661_, lean_object* v_xs_1662_){
_start:
{
lean_object* v___x_1663_; lean_object* v_fst_1664_; lean_object* v_snd_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1672_; 
v___x_1663_ = l_Array_unzip___redArg(v_xs_1662_);
v_fst_1664_ = lean_ctor_get(v___x_1663_, 0);
v_snd_1665_ = lean_ctor_get(v___x_1663_, 1);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1663_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1667_ = v___x_1663_;
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_snd_1665_);
lean_inc(v_fst_1664_);
lean_dec(v___x_1663_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1670_; 
if (v_isShared_1668_ == 0)
{
v___x_1670_ = v___x_1667_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v_fst_1664_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_snd_1665_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_unzip___boxed(lean_object* v_00_u03b1_1673_, lean_object* v_00_u03b2_1674_, lean_object* v_n_1675_, lean_object* v_xs_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l_Vector_unzip(v_00_u03b1_1673_, v_00_u03b2_1674_, v_n_1675_, v_xs_1676_);
lean_dec_ref(v_xs_1676_);
lean_dec(v_n_1675_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Vector_ofFn___redArg(lean_object* v_n_1678_, lean_object* v_f_1679_){
_start:
{
lean_object* v___x_1680_; 
v___x_1680_ = l_Array_ofFn___redArg(v_n_1678_, v_f_1679_);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* l_Vector_ofFn(lean_object* v_n_1681_, lean_object* v_00_u03b1_1682_, lean_object* v_f_1683_){
_start:
{
lean_object* v___x_1684_; 
v___x_1684_ = l_Array_ofFn___redArg(v_n_1681_, v_f_1683_);
return v___x_1684_;
}
}
static lean_object* _init_l_Vector_swap___auto__1(void){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1685_;
}
}
static lean_object* _init_l_Vector_swap___auto__3(void){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Vector_swap___redArg(lean_object* v_xs_1687_, lean_object* v_i_1688_, lean_object* v_j_1689_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = lean_array_fswap(v_xs_1687_, v_i_1688_, v_j_1689_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Vector_swap___redArg___boxed(lean_object* v_xs_1691_, lean_object* v_i_1692_, lean_object* v_j_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l_Vector_swap___redArg(v_xs_1691_, v_i_1692_, v_j_1693_);
lean_dec(v_j_1693_);
lean_dec(v_i_1692_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l_Vector_swap(lean_object* v_00_u03b1_1695_, lean_object* v_n_1696_, lean_object* v_xs_1697_, lean_object* v_i_1698_, lean_object* v_j_1699_, lean_object* v_hi_1700_, lean_object* v_hj_1701_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = lean_array_fswap(v_xs_1697_, v_i_1698_, v_j_1699_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Vector_swap___boxed(lean_object* v_00_u03b1_1703_, lean_object* v_n_1704_, lean_object* v_xs_1705_, lean_object* v_i_1706_, lean_object* v_j_1707_, lean_object* v_hi_1708_, lean_object* v_hj_1709_){
_start:
{
lean_object* v_res_1710_; 
v_res_1710_ = l_Vector_swap(v_00_u03b1_1703_, v_n_1704_, v_xs_1705_, v_i_1706_, v_j_1707_, v_hi_1708_, v_hj_1709_);
lean_dec(v_j_1707_);
lean_dec(v_i_1706_);
lean_dec(v_n_1704_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___redArg(lean_object* v_xs_1711_, lean_object* v_i_1712_, lean_object* v_j_1713_){
_start:
{
lean_object* v___x_1714_; 
v___x_1714_ = lean_array_swap(v_xs_1711_, v_i_1712_, v_j_1713_);
return v___x_1714_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___redArg___boxed(lean_object* v_xs_1715_, lean_object* v_i_1716_, lean_object* v_j_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l_Vector_swapIfInBounds___redArg(v_xs_1715_, v_i_1716_, v_j_1717_);
lean_dec(v_j_1717_);
lean_dec(v_i_1716_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds(lean_object* v_00_u03b1_1719_, lean_object* v_n_1720_, lean_object* v_xs_1721_, lean_object* v_i_1722_, lean_object* v_j_1723_){
_start:
{
lean_object* v___x_1724_; 
v___x_1724_ = lean_array_swap(v_xs_1721_, v_i_1722_, v_j_1723_);
return v___x_1724_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapIfInBounds___boxed(lean_object* v_00_u03b1_1725_, lean_object* v_n_1726_, lean_object* v_xs_1727_, lean_object* v_i_1728_, lean_object* v_j_1729_){
_start:
{
lean_object* v_res_1730_; 
v_res_1730_ = l_Vector_swapIfInBounds(v_00_u03b1_1725_, v_n_1726_, v_xs_1727_, v_i_1728_, v_j_1729_);
lean_dec(v_j_1729_);
lean_dec(v_i_1728_);
lean_dec(v_n_1726_);
return v_res_1730_;
}
}
static lean_object* _init_l_Vector_swapAt___auto__1(void){
_start:
{
lean_object* v___x_1731_; 
v___x_1731_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1731_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt___redArg(lean_object* v_xs_1732_, lean_object* v_i_1733_, lean_object* v_x_1734_){
_start:
{
lean_object* v_e_1735_; lean_object* v_xs_x27_1736_; lean_object* v___x_1737_; 
v_e_1735_ = lean_array_fget(v_xs_1732_, v_i_1733_);
v_xs_x27_1736_ = lean_array_fset(v_xs_1732_, v_i_1733_, v_x_1734_);
v___x_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1737_, 0, v_e_1735_);
lean_ctor_set(v___x_1737_, 1, v_xs_x27_1736_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt___redArg___boxed(lean_object* v_xs_1738_, lean_object* v_i_1739_, lean_object* v_x_1740_){
_start:
{
lean_object* v_res_1741_; 
v_res_1741_ = l_Vector_swapAt___redArg(v_xs_1738_, v_i_1739_, v_x_1740_);
lean_dec(v_i_1739_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt(lean_object* v_00_u03b1_1742_, lean_object* v_n_1743_, lean_object* v_xs_1744_, lean_object* v_i_1745_, lean_object* v_x_1746_, lean_object* v_hi_1747_){
_start:
{
lean_object* v_e_1748_; lean_object* v_xs_x27_1749_; lean_object* v___x_1750_; 
v_e_1748_ = lean_array_fget(v_xs_1744_, v_i_1745_);
v_xs_x27_1749_ = lean_array_fset(v_xs_1744_, v_i_1745_, v_x_1746_);
v___x_1750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1750_, 0, v_e_1748_);
lean_ctor_set(v___x_1750_, 1, v_xs_x27_1749_);
return v___x_1750_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt___boxed(lean_object* v_00_u03b1_1751_, lean_object* v_n_1752_, lean_object* v_xs_1753_, lean_object* v_i_1754_, lean_object* v_x_1755_, lean_object* v_hi_1756_){
_start:
{
lean_object* v_res_1757_; 
v_res_1757_ = l_Vector_swapAt(v_00_u03b1_1751_, v_n_1752_, v_xs_1753_, v_i_1754_, v_x_1755_, v_hi_1756_);
lean_dec(v_i_1754_);
lean_dec(v_n_1752_);
return v_res_1757_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___redArg(lean_object* v_xs_1762_, lean_object* v_i_1763_, lean_object* v_x_1764_){
_start:
{
lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1765_ = lean_array_get_size(v_xs_1762_);
v___x_1766_ = lean_nat_dec_lt(v_i_1763_, v___x_1765_);
if (v___x_1766_ == 0)
{
lean_object* v_this_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v_fst_1779_; lean_object* v_snd_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1787_; 
v_this_1767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_1767_, 0, v_x_1764_);
lean_ctor_set(v_this_1767_, 1, v_xs_1762_);
v___x_1768_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__0));
v___x_1769_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__1));
v___x_1770_ = lean_unsigned_to_nat(463u);
v___x_1771_ = lean_unsigned_to_nat(4u);
v___x_1772_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__2));
v___x_1773_ = l_Nat_reprFast(v_i_1763_);
v___x_1774_ = lean_string_append(v___x_1772_, v___x_1773_);
lean_dec_ref(v___x_1773_);
v___x_1775_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__3));
v___x_1776_ = lean_string_append(v___x_1774_, v___x_1775_);
v___x_1777_ = l_mkPanicMessageWithDecl(v___x_1768_, v___x_1769_, v___x_1770_, v___x_1771_, v___x_1776_);
lean_dec_ref(v___x_1776_);
v___x_1778_ = l_panic___redArg(v_this_1767_, v___x_1777_);
lean_dec_ref_known(v_this_1767_, 2);
v_fst_1779_ = lean_ctor_get(v___x_1778_, 0);
v_snd_1780_ = lean_ctor_get(v___x_1778_, 1);
v_isSharedCheck_1787_ = !lean_is_exclusive(v___x_1778_);
if (v_isSharedCheck_1787_ == 0)
{
v___x_1782_ = v___x_1778_;
v_isShared_1783_ = v_isSharedCheck_1787_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_snd_1780_);
lean_inc(v_fst_1779_);
lean_dec(v___x_1778_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1787_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1785_; 
if (v_isShared_1783_ == 0)
{
v___x_1785_ = v___x_1782_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v_fst_1779_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_snd_1780_);
v___x_1785_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
return v___x_1785_;
}
}
}
else
{
lean_object* v_e_1788_; lean_object* v_xs_x27_1789_; lean_object* v___x_1790_; 
v_e_1788_ = lean_array_fget(v_xs_1762_, v_i_1763_);
v_xs_x27_1789_ = lean_array_fset(v_xs_1762_, v_i_1763_, v_x_1764_);
v___x_1790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1790_, 0, v_e_1788_);
lean_ctor_set(v___x_1790_, 1, v_xs_x27_1789_);
return v___x_1790_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___redArg___boxed(lean_object* v_xs_1791_, lean_object* v_i_1792_, lean_object* v_x_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_Vector_swapAt_x21___redArg(v_xs_1791_, v_i_1792_, v_x_1793_);
lean_dec(v_i_1792_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt_x21(lean_object* v_00_u03b1_1795_, lean_object* v_n_1796_, lean_object* v_xs_1797_, lean_object* v_i_1798_, lean_object* v_x_1799_){
_start:
{
lean_object* v___x_1800_; uint8_t v___x_1801_; 
v___x_1800_ = lean_array_get_size(v_xs_1797_);
v___x_1801_ = lean_nat_dec_lt(v_i_1798_, v___x_1800_);
if (v___x_1801_ == 0)
{
lean_object* v_this_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v_fst_1814_; lean_object* v_snd_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1822_; 
v_this_1802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_1802_, 0, v_x_1799_);
lean_ctor_set(v_this_1802_, 1, v_xs_1797_);
v___x_1803_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__0));
v___x_1804_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__1));
v___x_1805_ = lean_unsigned_to_nat(463u);
v___x_1806_ = lean_unsigned_to_nat(4u);
v___x_1807_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__2));
v___x_1808_ = l_Nat_reprFast(v_i_1798_);
v___x_1809_ = lean_string_append(v___x_1807_, v___x_1808_);
lean_dec_ref(v___x_1808_);
v___x_1810_ = ((lean_object*)(l_Vector_swapAt_x21___redArg___closed__3));
v___x_1811_ = lean_string_append(v___x_1809_, v___x_1810_);
v___x_1812_ = l_mkPanicMessageWithDecl(v___x_1803_, v___x_1804_, v___x_1805_, v___x_1806_, v___x_1811_);
lean_dec_ref(v___x_1811_);
v___x_1813_ = l_panic___redArg(v_this_1802_, v___x_1812_);
lean_dec_ref_known(v_this_1802_, 2);
v_fst_1814_ = lean_ctor_get(v___x_1813_, 0);
v_snd_1815_ = lean_ctor_get(v___x_1813_, 1);
v_isSharedCheck_1822_ = !lean_is_exclusive(v___x_1813_);
if (v_isSharedCheck_1822_ == 0)
{
v___x_1817_ = v___x_1813_;
v_isShared_1818_ = v_isSharedCheck_1822_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_snd_1815_);
lean_inc(v_fst_1814_);
lean_dec(v___x_1813_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1822_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1820_; 
if (v_isShared_1818_ == 0)
{
v___x_1820_ = v___x_1817_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1821_; 
v_reuseFailAlloc_1821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1821_, 0, v_fst_1814_);
lean_ctor_set(v_reuseFailAlloc_1821_, 1, v_snd_1815_);
v___x_1820_ = v_reuseFailAlloc_1821_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
return v___x_1820_;
}
}
}
else
{
lean_object* v_e_1823_; lean_object* v_xs_x27_1824_; lean_object* v___x_1825_; 
v_e_1823_ = lean_array_fget(v_xs_1797_, v_i_1798_);
v_xs_x27_1824_ = lean_array_fset(v_xs_1797_, v_i_1798_, v_x_1799_);
v___x_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1825_, 0, v_e_1823_);
lean_ctor_set(v___x_1825_, 1, v_xs_x27_1824_);
return v___x_1825_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_swapAt_x21___boxed(lean_object* v_00_u03b1_1826_, lean_object* v_n_1827_, lean_object* v_xs_1828_, lean_object* v_i_1829_, lean_object* v_x_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l_Vector_swapAt_x21(v_00_u03b1_1826_, v_n_1827_, v_xs_1828_, v_i_1829_, v_x_1830_);
lean_dec(v_i_1829_);
lean_dec(v_n_1827_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l_Vector_range(lean_object* v_n_1832_){
_start:
{
lean_object* v___x_1833_; 
v___x_1833_ = l_Array_range(v_n_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Vector_range_x27(lean_object* v_start_1834_, lean_object* v_size_1835_, lean_object* v_step_1836_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l_Array_range_x27(v_start_1834_, v_size_1835_, v_step_1836_);
return v___x_1837_;
}
}
LEAN_EXPORT uint8_t l_Vector_isEqv___redArg(lean_object* v_n_1838_, lean_object* v_xs_1839_, lean_object* v_ys_1840_, lean_object* v_r_1841_){
_start:
{
uint8_t v___x_1842_; 
v___x_1842_ = l_Array_isEqvAux___redArg(v_xs_1839_, v_ys_1840_, v_r_1841_, v_n_1838_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Vector_isEqv___redArg___boxed(lean_object* v_n_1843_, lean_object* v_xs_1844_, lean_object* v_ys_1845_, lean_object* v_r_1846_){
_start:
{
uint8_t v_res_1847_; lean_object* v_r_1848_; 
v_res_1847_ = l_Vector_isEqv___redArg(v_n_1843_, v_xs_1844_, v_ys_1845_, v_r_1846_);
lean_dec_ref(v_ys_1845_);
lean_dec_ref(v_xs_1844_);
v_r_1848_ = lean_box(v_res_1847_);
return v_r_1848_;
}
}
LEAN_EXPORT uint8_t l_Vector_isEqv(lean_object* v_00_u03b1_1849_, lean_object* v_n_1850_, lean_object* v_xs_1851_, lean_object* v_ys_1852_, lean_object* v_r_1853_){
_start:
{
uint8_t v___x_1854_; 
v___x_1854_ = l_Array_isEqvAux___redArg(v_xs_1851_, v_ys_1852_, v_r_1853_, v_n_1850_);
return v___x_1854_;
}
}
LEAN_EXPORT lean_object* l_Vector_isEqv___boxed(lean_object* v_00_u03b1_1855_, lean_object* v_n_1856_, lean_object* v_xs_1857_, lean_object* v_ys_1858_, lean_object* v_r_1859_){
_start:
{
uint8_t v_res_1860_; lean_object* v_r_1861_; 
v_res_1860_ = l_Vector_isEqv(v_00_u03b1_1855_, v_n_1856_, v_xs_1857_, v_ys_1858_, v_r_1859_);
lean_dec_ref(v_ys_1858_);
lean_dec_ref(v_xs_1857_);
v_r_1861_ = lean_box(v_res_1860_);
return v_r_1861_;
}
}
LEAN_EXPORT uint8_t l_Vector_instBEq___redArg___lam__0(lean_object* v_inst_1862_, lean_object* v_x1_1863_, lean_object* v_x2_1864_){
_start:
{
lean_object* v___x_1865_; uint8_t v___x_1866_; 
v___x_1865_ = lean_apply_2(v_inst_1862_, v_x1_1863_, v_x2_1864_);
v___x_1866_ = lean_unbox(v___x_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg___lam__0___boxed(lean_object* v_inst_1867_, lean_object* v_x1_1868_, lean_object* v_x2_1869_){
_start:
{
uint8_t v_res_1870_; lean_object* v_r_1871_; 
v_res_1870_ = l_Vector_instBEq___redArg___lam__0(v_inst_1867_, v_x1_1868_, v_x2_1869_);
v_r_1871_ = lean_box(v_res_1870_);
return v_r_1871_;
}
}
LEAN_EXPORT uint8_t l_Vector_instBEq___redArg___lam__1(lean_object* v___f_1872_, lean_object* v_n_1873_, lean_object* v_xs_1874_, lean_object* v_ys_1875_){
_start:
{
uint8_t v___x_1876_; 
v___x_1876_ = l_Array_isEqvAux___redArg(v_xs_1874_, v_ys_1875_, v___f_1872_, v_n_1873_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg___lam__1___boxed(lean_object* v___f_1877_, lean_object* v_n_1878_, lean_object* v_xs_1879_, lean_object* v_ys_1880_){
_start:
{
uint8_t v_res_1881_; lean_object* v_r_1882_; 
v_res_1881_ = l_Vector_instBEq___redArg___lam__1(v___f_1877_, v_n_1878_, v_xs_1879_, v_ys_1880_);
lean_dec_ref(v_ys_1880_);
lean_dec_ref(v_xs_1879_);
v_r_1882_ = lean_box(v_res_1881_);
return v_r_1882_;
}
}
LEAN_EXPORT lean_object* l_Vector_instBEq___redArg(lean_object* v_n_1883_, lean_object* v_inst_1884_){
_start:
{
lean_object* v___f_1885_; lean_object* v___f_1886_; 
v___f_1885_ = lean_alloc_closure((void*)(l_Vector_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1885_, 0, v_inst_1884_);
v___f_1886_ = lean_alloc_closure((void*)(l_Vector_instBEq___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1886_, 0, v___f_1885_);
lean_closure_set(v___f_1886_, 1, v_n_1883_);
return v___f_1886_;
}
}
LEAN_EXPORT lean_object* l_Vector_instBEq(lean_object* v_00_u03b1_1887_, lean_object* v_n_1888_, lean_object* v_inst_1889_){
_start:
{
lean_object* v___x_1890_; 
v___x_1890_ = l_Vector_instBEq___redArg(v_n_1888_, v_inst_1889_);
return v___x_1890_;
}
}
LEAN_EXPORT lean_object* l_Vector_reverse___redArg(lean_object* v_xs_1891_){
_start:
{
lean_object* v___x_1892_; 
v___x_1892_ = l_Array_reverse___redArg(v_xs_1891_);
return v___x_1892_;
}
}
LEAN_EXPORT lean_object* l_Vector_reverse(lean_object* v_00_u03b1_1893_, lean_object* v_n_1894_, lean_object* v_xs_1895_){
_start:
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Array_reverse___redArg(v_xs_1895_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_Vector_reverse___boxed(lean_object* v_00_u03b1_1897_, lean_object* v_n_1898_, lean_object* v_xs_1899_){
_start:
{
lean_object* v_res_1900_; 
v_res_1900_ = l_Vector_reverse(v_00_u03b1_1897_, v_n_1898_, v_xs_1899_);
lean_dec(v_n_1898_);
return v_res_1900_;
}
}
static lean_object* _init_l_Vector_eraseIdx___auto__1(void){
_start:
{
lean_object* v___x_1901_; 
v___x_1901_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1901_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx___redArg(lean_object* v_xs_1902_, lean_object* v_i_1903_){
_start:
{
lean_object* v___x_1904_; 
v___x_1904_ = l_Array_eraseIdx___redArg(v_xs_1902_, v_i_1903_);
return v___x_1904_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx(lean_object* v_00_u03b1_1905_, lean_object* v_n_1906_, lean_object* v_xs_1907_, lean_object* v_i_1908_, lean_object* v_h_1909_){
_start:
{
lean_object* v___x_1910_; 
v___x_1910_ = l_Array_eraseIdx___redArg(v_xs_1907_, v_i_1908_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx___boxed(lean_object* v_00_u03b1_1911_, lean_object* v_n_1912_, lean_object* v_xs_1913_, lean_object* v_i_1914_, lean_object* v_h_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l_Vector_eraseIdx(v_00_u03b1_1911_, v_n_1912_, v_xs_1913_, v_i_1914_, v_h_1915_);
lean_dec(v_n_1912_);
return v_res_1916_;
}
}
static lean_object* _init_l_Vector_eraseIdx_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; 
v___x_1920_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__2));
v___x_1921_ = lean_unsigned_to_nat(4u);
v___x_1922_ = lean_unsigned_to_nat(444u);
v___x_1923_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__1));
v___x_1924_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__0));
v___x_1925_ = l_mkPanicMessageWithDecl(v___x_1924_, v___x_1923_, v___x_1922_, v___x_1921_, v___x_1920_);
return v___x_1925_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___redArg(lean_object* v_n_1926_, lean_object* v_xs_1927_, lean_object* v_i_1928_){
_start:
{
uint8_t v___x_1929_; 
v___x_1929_ = lean_nat_dec_lt(v_i_1928_, v_n_1926_);
if (v___x_1929_ == 0)
{
lean_object* v_this_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; 
lean_dec(v_i_1928_);
v_this_1930_ = lean_array_pop(v_xs_1927_);
v___x_1931_ = lean_obj_once(&l_Vector_eraseIdx_x21___redArg___closed__3, &l_Vector_eraseIdx_x21___redArg___closed__3_once, _init_l_Vector_eraseIdx_x21___redArg___closed__3);
v___x_1932_ = l_panic___redArg(v_this_1930_, v___x_1931_);
lean_dec_ref(v_this_1930_);
return v___x_1932_;
}
else
{
lean_object* v___x_1933_; 
v___x_1933_ = l_Array_eraseIdx___redArg(v_xs_1927_, v_i_1928_);
return v___x_1933_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___redArg___boxed(lean_object* v_n_1934_, lean_object* v_xs_1935_, lean_object* v_i_1936_){
_start:
{
lean_object* v_res_1937_; 
v_res_1937_ = l_Vector_eraseIdx_x21___redArg(v_n_1934_, v_xs_1935_, v_i_1936_);
lean_dec(v_n_1934_);
return v_res_1937_;
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21(lean_object* v_00_u03b1_1938_, lean_object* v_n_1939_, lean_object* v_xs_1940_, lean_object* v_i_1941_){
_start:
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_nat_dec_lt(v_i_1941_, v_n_1939_);
if (v___x_1942_ == 0)
{
lean_object* v_this_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
lean_dec(v_i_1941_);
v_this_1943_ = lean_array_pop(v_xs_1940_);
v___x_1944_ = lean_obj_once(&l_Vector_eraseIdx_x21___redArg___closed__3, &l_Vector_eraseIdx_x21___redArg___closed__3_once, _init_l_Vector_eraseIdx_x21___redArg___closed__3);
v___x_1945_ = l_panic___redArg(v_this_1943_, v___x_1944_);
lean_dec_ref(v_this_1943_);
return v___x_1945_;
}
else
{
lean_object* v___x_1946_; 
v___x_1946_ = l_Array_eraseIdx___redArg(v_xs_1940_, v_i_1941_);
return v___x_1946_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_eraseIdx_x21___boxed(lean_object* v_00_u03b1_1947_, lean_object* v_n_1948_, lean_object* v_xs_1949_, lean_object* v_i_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l_Vector_eraseIdx_x21(v_00_u03b1_1947_, v_n_1948_, v_xs_1949_, v_i_1950_);
lean_dec(v_n_1948_);
return v_res_1951_;
}
}
static lean_object* _init_l_Vector_insertIdx___auto__1(void){
_start:
{
lean_object* v___x_1952_; 
v___x_1952_ = lean_obj_once(&l_Vector_set___auto__1___closed__17, &l_Vector_set___auto__1___closed__17_once, _init_l_Vector_set___auto__1___closed__17);
return v___x_1952_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx___redArg(lean_object* v_xs_1953_, lean_object* v_i_1954_, lean_object* v_x_1955_){
_start:
{
lean_object* v_j_1956_; lean_object* v_as_1957_; lean_object* v___x_1958_; 
v_j_1956_ = lean_array_get_size(v_xs_1953_);
v_as_1957_ = lean_array_push(v_xs_1953_, v_x_1955_);
v___x_1958_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v_i_1954_, v_as_1957_, v_j_1956_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx___redArg___boxed(lean_object* v_xs_1959_, lean_object* v_i_1960_, lean_object* v_x_1961_){
_start:
{
lean_object* v_res_1962_; 
v_res_1962_ = l_Vector_insertIdx___redArg(v_xs_1959_, v_i_1960_, v_x_1961_);
lean_dec(v_i_1960_);
return v_res_1962_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx(lean_object* v_00_u03b1_1963_, lean_object* v_n_1964_, lean_object* v_xs_1965_, lean_object* v_i_1966_, lean_object* v_x_1967_, lean_object* v_h_1968_){
_start:
{
lean_object* v_j_1969_; lean_object* v_as_1970_; lean_object* v___x_1971_; 
v_j_1969_ = lean_array_get_size(v_xs_1965_);
v_as_1970_ = lean_array_push(v_xs_1965_, v_x_1967_);
v___x_1971_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v_i_1966_, v_as_1970_, v_j_1969_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx___boxed(lean_object* v_00_u03b1_1972_, lean_object* v_n_1973_, lean_object* v_xs_1974_, lean_object* v_i_1975_, lean_object* v_x_1976_, lean_object* v_h_1977_){
_start:
{
lean_object* v_res_1978_; 
v_res_1978_ = l_Vector_insertIdx(v_00_u03b1_1972_, v_n_1973_, v_xs_1974_, v_i_1975_, v_x_1976_, v_h_1977_);
lean_dec(v_i_1975_);
lean_dec(v_n_1973_);
return v_res_1978_;
}
}
static lean_object* _init_l_Vector_insertIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1980_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__2));
v___x_1981_ = lean_unsigned_to_nat(4u);
v___x_1982_ = lean_unsigned_to_nat(457u);
v___x_1983_ = ((lean_object*)(l_Vector_insertIdx_x21___redArg___closed__0));
v___x_1984_ = ((lean_object*)(l_Vector_eraseIdx_x21___redArg___closed__0));
v___x_1985_ = l_mkPanicMessageWithDecl(v___x_1984_, v___x_1983_, v___x_1982_, v___x_1981_, v___x_1980_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___redArg(lean_object* v_n_1986_, lean_object* v_xs_1987_, lean_object* v_i_1988_, lean_object* v_x_1989_){
_start:
{
uint8_t v___x_1990_; 
v___x_1990_ = lean_nat_dec_le(v_i_1988_, v_n_1986_);
if (v___x_1990_ == 0)
{
lean_object* v_this_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v_this_1991_ = lean_array_push(v_xs_1987_, v_x_1989_);
v___x_1992_ = lean_obj_once(&l_Vector_insertIdx_x21___redArg___closed__1, &l_Vector_insertIdx_x21___redArg___closed__1_once, _init_l_Vector_insertIdx_x21___redArg___closed__1);
v___x_1993_ = l_panic___redArg(v_this_1991_, v___x_1992_);
lean_dec_ref(v_this_1991_);
return v___x_1993_;
}
else
{
lean_object* v_j_1994_; lean_object* v_as_1995_; lean_object* v___x_1996_; 
v_j_1994_ = lean_array_get_size(v_xs_1987_);
v_as_1995_ = lean_array_push(v_xs_1987_, v_x_1989_);
v___x_1996_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v_i_1988_, v_as_1995_, v_j_1994_);
return v___x_1996_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___redArg___boxed(lean_object* v_n_1997_, lean_object* v_xs_1998_, lean_object* v_i_1999_, lean_object* v_x_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l_Vector_insertIdx_x21___redArg(v_n_1997_, v_xs_1998_, v_i_1999_, v_x_2000_);
lean_dec(v_i_1999_);
lean_dec(v_n_1997_);
return v_res_2001_;
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21(lean_object* v_00_u03b1_2002_, lean_object* v_n_2003_, lean_object* v_xs_2004_, lean_object* v_i_2005_, lean_object* v_x_2006_){
_start:
{
uint8_t v___x_2007_; 
v___x_2007_ = lean_nat_dec_le(v_i_2005_, v_n_2003_);
if (v___x_2007_ == 0)
{
lean_object* v_this_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
v_this_2008_ = lean_array_push(v_xs_2004_, v_x_2006_);
v___x_2009_ = lean_obj_once(&l_Vector_insertIdx_x21___redArg___closed__1, &l_Vector_insertIdx_x21___redArg___closed__1_once, _init_l_Vector_insertIdx_x21___redArg___closed__1);
v___x_2010_ = l_panic___redArg(v_this_2008_, v___x_2009_);
lean_dec_ref(v_this_2008_);
return v___x_2010_;
}
else
{
lean_object* v_j_2011_; lean_object* v_as_2012_; lean_object* v___x_2013_; 
v_j_2011_ = lean_array_get_size(v_xs_2004_);
v_as_2012_ = lean_array_push(v_xs_2004_, v_x_2006_);
v___x_2013_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v_i_2005_, v_as_2012_, v_j_2011_);
return v___x_2013_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_insertIdx_x21___boxed(lean_object* v_00_u03b1_2014_, lean_object* v_n_2015_, lean_object* v_xs_2016_, lean_object* v_i_2017_, lean_object* v_x_2018_){
_start:
{
lean_object* v_res_2019_; 
v_res_2019_ = l_Vector_insertIdx_x21(v_00_u03b1_2014_, v_n_2015_, v_xs_2016_, v_i_2017_, v_x_2018_);
lean_dec(v_i_2017_);
lean_dec(v_n_2015_);
return v_res_2019_;
}
}
LEAN_EXPORT lean_object* l_Vector_tail___redArg(lean_object* v_n_2020_, lean_object* v_xs_2021_){
_start:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; 
v___x_2022_ = lean_unsigned_to_nat(1u);
v___x_2023_ = l_Array_extract___redArg(v_xs_2021_, v___x_2022_, v_n_2020_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l_Vector_tail___redArg___boxed(lean_object* v_n_2024_, lean_object* v_xs_2025_){
_start:
{
lean_object* v_res_2026_; 
v_res_2026_ = l_Vector_tail___redArg(v_n_2024_, v_xs_2025_);
lean_dec_ref(v_xs_2025_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l_Vector_tail(lean_object* v_00_u03b1_2027_, lean_object* v_n_2028_, lean_object* v_xs_2029_){
_start:
{
lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2030_ = lean_unsigned_to_nat(1u);
v___x_2031_ = l_Array_extract___redArg(v_xs_2029_, v___x_2030_, v_n_2028_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l_Vector_tail___boxed(lean_object* v_00_u03b1_2032_, lean_object* v_n_2033_, lean_object* v_xs_2034_){
_start:
{
lean_object* v_res_2035_; 
v_res_2035_ = l_Vector_tail(v_00_u03b1_2032_, v_n_2033_, v_xs_2034_);
lean_dec_ref(v_xs_2034_);
return v_res_2035_;
}
}
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___redArg(lean_object* v_inst_2036_, lean_object* v_xs_2037_, lean_object* v_x_2038_){
_start:
{
lean_object* v___x_2039_; 
v___x_2039_ = l_Array_finIdxOf_x3f___redArg(v_inst_2036_, v_xs_2037_, v_x_2038_);
if (lean_obj_tag(v___x_2039_) == 0)
{
return v___x_2039_;
}
else
{
lean_object* v_val_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2047_; 
v_val_2040_ = lean_ctor_get(v___x_2039_, 0);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2042_ = v___x_2039_;
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_val_2040_);
lean_dec(v___x_2039_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v___x_2045_; 
if (v_isShared_2043_ == 0)
{
v___x_2045_ = v___x_2042_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_val_2040_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___redArg___boxed(lean_object* v_inst_2048_, lean_object* v_xs_2049_, lean_object* v_x_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l_Vector_finIdxOf_x3f___redArg(v_inst_2048_, v_xs_2049_, v_x_2050_);
lean_dec_ref(v_xs_2049_);
return v_res_2051_;
}
}
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f(lean_object* v_00_u03b1_2052_, lean_object* v_n_2053_, lean_object* v_inst_2054_, lean_object* v_xs_2055_, lean_object* v_x_2056_){
_start:
{
lean_object* v___x_2057_; 
v___x_2057_ = l_Array_finIdxOf_x3f___redArg(v_inst_2054_, v_xs_2055_, v_x_2056_);
if (lean_obj_tag(v___x_2057_) == 0)
{
return v___x_2057_;
}
else
{
lean_object* v_val_2058_; lean_object* v___x_2060_; uint8_t v_isShared_2061_; uint8_t v_isSharedCheck_2065_; 
v_val_2058_ = lean_ctor_get(v___x_2057_, 0);
v_isSharedCheck_2065_ = !lean_is_exclusive(v___x_2057_);
if (v_isSharedCheck_2065_ == 0)
{
v___x_2060_ = v___x_2057_;
v_isShared_2061_ = v_isSharedCheck_2065_;
goto v_resetjp_2059_;
}
else
{
lean_inc(v_val_2058_);
lean_dec(v___x_2057_);
v___x_2060_ = lean_box(0);
v_isShared_2061_ = v_isSharedCheck_2065_;
goto v_resetjp_2059_;
}
v_resetjp_2059_:
{
lean_object* v___x_2063_; 
if (v_isShared_2061_ == 0)
{
v___x_2063_ = v___x_2060_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2064_; 
v_reuseFailAlloc_2064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2064_, 0, v_val_2058_);
v___x_2063_ = v_reuseFailAlloc_2064_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
return v___x_2063_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_finIdxOf_x3f___boxed(lean_object* v_00_u03b1_2066_, lean_object* v_n_2067_, lean_object* v_inst_2068_, lean_object* v_xs_2069_, lean_object* v_x_2070_){
_start:
{
lean_object* v_res_2071_; 
v_res_2071_ = l_Vector_finIdxOf_x3f(v_00_u03b1_2066_, v_n_2067_, v_inst_2068_, v_xs_2069_, v_x_2070_);
lean_dec_ref(v_xs_2069_);
lean_dec(v_n_2067_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___redArg(lean_object* v_p_2072_, lean_object* v_xs_2073_){
_start:
{
lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2074_ = lean_unsigned_to_nat(0u);
v___x_2075_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v_p_2072_, v_xs_2073_, v___x_2074_);
if (lean_obj_tag(v___x_2075_) == 0)
{
return v___x_2075_;
}
else
{
lean_object* v_val_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2083_; 
v_val_2076_ = lean_ctor_get(v___x_2075_, 0);
v_isSharedCheck_2083_ = !lean_is_exclusive(v___x_2075_);
if (v_isSharedCheck_2083_ == 0)
{
v___x_2078_ = v___x_2075_;
v_isShared_2079_ = v_isSharedCheck_2083_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_val_2076_);
lean_dec(v___x_2075_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2083_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2081_; 
if (v_isShared_2079_ == 0)
{
v___x_2081_ = v___x_2078_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_val_2076_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
return v___x_2081_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___redArg___boxed(lean_object* v_p_2084_, lean_object* v_xs_2085_){
_start:
{
lean_object* v_res_2086_; 
v_res_2086_ = l_Vector_findFinIdx_x3f___redArg(v_p_2084_, v_xs_2085_);
lean_dec_ref(v_xs_2085_);
return v_res_2086_;
}
}
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f(lean_object* v_00_u03b1_2087_, lean_object* v_n_2088_, lean_object* v_p_2089_, lean_object* v_xs_2090_){
_start:
{
lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2091_ = lean_unsigned_to_nat(0u);
v___x_2092_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v_p_2089_, v_xs_2090_, v___x_2091_);
if (lean_obj_tag(v___x_2092_) == 0)
{
return v___x_2092_;
}
else
{
lean_object* v_val_2093_; lean_object* v___x_2095_; uint8_t v_isShared_2096_; uint8_t v_isSharedCheck_2100_; 
v_val_2093_ = lean_ctor_get(v___x_2092_, 0);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___x_2092_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2095_ = v___x_2092_;
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
else
{
lean_inc(v_val_2093_);
lean_dec(v___x_2092_);
v___x_2095_ = lean_box(0);
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
v_resetjp_2094_:
{
lean_object* v___x_2098_; 
if (v_isShared_2096_ == 0)
{
v___x_2098_ = v___x_2095_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v_val_2093_);
v___x_2098_ = v_reuseFailAlloc_2099_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
return v___x_2098_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_findFinIdx_x3f___boxed(lean_object* v_00_u03b1_2101_, lean_object* v_n_2102_, lean_object* v_p_2103_, lean_object* v_xs_2104_){
_start:
{
lean_object* v_res_2105_; 
v_res_2105_ = l_Vector_findFinIdx_x3f(v_00_u03b1_2101_, v_n_2102_, v_p_2103_, v_xs_2104_);
lean_dec_ref(v_xs_2104_);
lean_dec(v_n_2102_);
return v_res_2105_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__0(lean_object* v_toPure_2106_, lean_object* v_____s_2107_){
_start:
{
lean_object* v_fst_2108_; 
v_fst_2108_ = lean_ctor_get(v_____s_2107_, 0);
lean_inc(v_fst_2108_);
lean_dec_ref(v_____s_2107_);
if (lean_obj_tag(v_fst_2108_) == 0)
{
lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2109_ = lean_box(0);
v___x_2110_ = lean_apply_2(v_toPure_2106_, lean_box(0), v___x_2109_);
return v___x_2110_;
}
else
{
lean_object* v_val_2111_; lean_object* v___x_2112_; 
v_val_2111_ = lean_ctor_get(v_fst_2108_, 0);
lean_inc(v_val_2111_);
lean_dec_ref_known(v_fst_2108_, 1);
v___x_2112_ = lean_apply_2(v_toPure_2106_, lean_box(0), v_val_2111_);
return v___x_2112_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__1(lean_object* v___x_2113_, lean_object* v_toPure_2114_, lean_object* v_a_2115_, lean_object* v___x_2116_, uint8_t v_____do__lift_2117_){
_start:
{
if (v_____do__lift_2117_ == 0)
{
lean_object* v___x_2118_; lean_object* v___x_2119_; 
lean_dec(v_a_2115_);
v___x_2118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2113_);
v___x_2119_ = lean_apply_2(v_toPure_2114_, lean_box(0), v___x_2118_);
return v___x_2119_;
}
else
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; 
lean_dec_ref(v___x_2113_);
v___x_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2120_, 0, v_a_2115_);
v___x_2121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2120_);
v___x_2122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2122_, 0, v___x_2121_);
lean_ctor_set(v___x_2122_, 1, v___x_2116_);
v___x_2123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2122_);
v___x_2124_ = lean_apply_2(v_toPure_2114_, lean_box(0), v___x_2123_);
return v___x_2124_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__1___boxed(lean_object* v___x_2125_, lean_object* v_toPure_2126_, lean_object* v_a_2127_, lean_object* v___x_2128_, lean_object* v_____do__lift_2129_){
_start:
{
uint8_t v_____do__lift_124__boxed_2130_; lean_object* v_res_2131_; 
v_____do__lift_124__boxed_2130_ = lean_unbox(v_____do__lift_2129_);
v_res_2131_ = l_Vector_findM_x3f___redArg___lam__1(v___x_2125_, v_toPure_2126_, v_a_2127_, v___x_2128_, v_____do__lift_124__boxed_2130_);
return v_res_2131_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__2(lean_object* v___x_2132_, lean_object* v_toPure_2133_, lean_object* v___x_2134_, lean_object* v_f_2135_, lean_object* v_toBind_2136_, lean_object* v_a_2137_, lean_object* v_x_2138_, lean_object* v___y_2139_){
_start:
{
lean_object* v___f_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; 
lean_inc(v_a_2137_);
v___f_2140_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2140_, 0, v___x_2132_);
lean_closure_set(v___f_2140_, 1, v_toPure_2133_);
lean_closure_set(v___f_2140_, 2, v_a_2137_);
lean_closure_set(v___f_2140_, 3, v___x_2134_);
v___x_2141_ = lean_apply_1(v_f_2135_, v_a_2137_);
v___x_2142_ = lean_apply_4(v_toBind_2136_, lean_box(0), lean_box(0), v___x_2141_, v___f_2140_);
return v___x_2142_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg___lam__2___boxed(lean_object* v___x_2143_, lean_object* v_toPure_2144_, lean_object* v___x_2145_, lean_object* v_f_2146_, lean_object* v_toBind_2147_, lean_object* v_a_2148_, lean_object* v_x_2149_, lean_object* v___y_2150_){
_start:
{
lean_object* v_res_2151_; 
v_res_2151_ = l_Vector_findM_x3f___redArg___lam__2(v___x_2143_, v_toPure_2144_, v___x_2145_, v_f_2146_, v_toBind_2147_, v_a_2148_, v_x_2149_, v___y_2150_);
lean_dec_ref(v___y_2150_);
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___redArg(lean_object* v_inst_2155_, lean_object* v_f_2156_, lean_object* v_as_2157_){
_start:
{
lean_object* v_toApplicative_2158_; lean_object* v_toBind_2159_; lean_object* v_toPure_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___f_2163_; lean_object* v___f_2164_; size_t v_sz_2165_; size_t v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; 
v_toApplicative_2158_ = lean_ctor_get(v_inst_2155_, 0);
v_toBind_2159_ = lean_ctor_get(v_inst_2155_, 1);
lean_inc_n(v_toBind_2159_, 2);
v_toPure_2160_ = lean_ctor_get(v_toApplicative_2158_, 1);
v___x_2161_ = lean_box(0);
v___x_2162_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_2160_, 2);
v___f_2163_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2163_, 0, v_toPure_2160_);
v___f_2164_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_2164_, 0, v___x_2162_);
lean_closure_set(v___f_2164_, 1, v_toPure_2160_);
lean_closure_set(v___f_2164_, 2, v___x_2161_);
lean_closure_set(v___f_2164_, 3, v_f_2156_);
lean_closure_set(v___f_2164_, 4, v_toBind_2159_);
v_sz_2165_ = lean_array_size(v_as_2157_);
v___x_2166_ = ((size_t)0ULL);
v___x_2167_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2155_, v_as_2157_, v___f_2164_, v_sz_2165_, v___x_2166_, v___x_2162_);
v___x_2168_ = lean_apply_4(v_toBind_2159_, lean_box(0), lean_box(0), v___x_2167_, v___f_2163_);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f(lean_object* v_n_2169_, lean_object* v_00_u03b1_2170_, lean_object* v_m_2171_, lean_object* v_inst_2172_, lean_object* v_f_2173_, lean_object* v_as_2174_){
_start:
{
lean_object* v_toApplicative_2175_; lean_object* v_toBind_2176_; lean_object* v_toPure_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___f_2180_; lean_object* v___f_2181_; size_t v_sz_2182_; size_t v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v_toApplicative_2175_ = lean_ctor_get(v_inst_2172_, 0);
v_toBind_2176_ = lean_ctor_get(v_inst_2172_, 1);
lean_inc_n(v_toBind_2176_, 2);
v_toPure_2177_ = lean_ctor_get(v_toApplicative_2175_, 1);
v___x_2178_ = lean_box(0);
v___x_2179_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_2177_, 2);
v___f_2180_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2180_, 0, v_toPure_2177_);
v___f_2181_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_2181_, 0, v___x_2179_);
lean_closure_set(v___f_2181_, 1, v_toPure_2177_);
lean_closure_set(v___f_2181_, 2, v___x_2178_);
lean_closure_set(v___f_2181_, 3, v_f_2173_);
lean_closure_set(v___f_2181_, 4, v_toBind_2176_);
v_sz_2182_ = lean_array_size(v_as_2174_);
v___x_2183_ = ((size_t)0ULL);
v___x_2184_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2172_, v_as_2174_, v___f_2181_, v_sz_2182_, v___x_2183_, v___x_2179_);
v___x_2185_ = lean_apply_4(v_toBind_2176_, lean_box(0), lean_box(0), v___x_2184_, v___f_2180_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l_Vector_findM_x3f___boxed(lean_object* v_n_2186_, lean_object* v_00_u03b1_2187_, lean_object* v_m_2188_, lean_object* v_inst_2189_, lean_object* v_f_2190_, lean_object* v_as_2191_){
_start:
{
lean_object* v_res_2192_; 
v_res_2192_ = l_Vector_findM_x3f(v_n_2186_, v_00_u03b1_2187_, v_m_2188_, v_inst_2189_, v_f_2190_, v_as_2191_);
lean_dec(v_n_2186_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__1(lean_object* v___x_2193_, lean_object* v_toPure_2194_, lean_object* v___x_2195_, lean_object* v_____do__lift_2196_){
_start:
{
if (lean_obj_tag(v_____do__lift_2196_) == 1)
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
lean_dec_ref(v___x_2195_);
v___x_2197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2197_, 0, v_____do__lift_2196_);
v___x_2198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2197_);
lean_ctor_set(v___x_2198_, 1, v___x_2193_);
v___x_2199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2199_, 0, v___x_2198_);
v___x_2200_ = lean_apply_2(v_toPure_2194_, lean_box(0), v___x_2199_);
return v___x_2200_;
}
else
{
lean_object* v___x_2201_; lean_object* v___x_2202_; 
lean_dec(v_____do__lift_2196_);
v___x_2201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2201_, 0, v___x_2195_);
v___x_2202_ = lean_apply_2(v_toPure_2194_, lean_box(0), v___x_2201_);
return v___x_2202_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__0(lean_object* v_f_2203_, lean_object* v_toBind_2204_, lean_object* v___f_2205_, lean_object* v_a_2206_, lean_object* v_x_2207_, lean_object* v___y_2208_){
_start:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2209_ = lean_apply_1(v_f_2203_, v_a_2206_);
v___x_2210_ = lean_apply_4(v_toBind_2204_, lean_box(0), lean_box(0), v___x_2209_, v___f_2205_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg___lam__0___boxed(lean_object* v_f_2211_, lean_object* v_toBind_2212_, lean_object* v___f_2213_, lean_object* v_a_2214_, lean_object* v_x_2215_, lean_object* v___y_2216_){
_start:
{
lean_object* v_res_2217_; 
v_res_2217_ = l_Vector_findSomeM_x3f___redArg___lam__0(v_f_2211_, v_toBind_2212_, v___f_2213_, v_a_2214_, v_x_2215_, v___y_2216_);
lean_dec_ref(v___y_2216_);
return v_res_2217_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___redArg(lean_object* v_inst_2218_, lean_object* v_f_2219_, lean_object* v_as_2220_){
_start:
{
lean_object* v_toApplicative_2221_; lean_object* v_toBind_2222_; lean_object* v_toPure_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___f_2226_; lean_object* v___f_2227_; lean_object* v___f_2228_; size_t v_sz_2229_; size_t v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; 
v_toApplicative_2221_ = lean_ctor_get(v_inst_2218_, 0);
v_toBind_2222_ = lean_ctor_get(v_inst_2218_, 1);
lean_inc_n(v_toBind_2222_, 2);
v_toPure_2223_ = lean_ctor_get(v_toApplicative_2221_, 1);
v___x_2224_ = lean_box(0);
v___x_2225_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_2223_, 2);
v___f_2226_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2226_, 0, v_toPure_2223_);
v___f_2227_ = lean_alloc_closure((void*)(l_Vector_findSomeM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2227_, 0, v___x_2224_);
lean_closure_set(v___f_2227_, 1, v_toPure_2223_);
lean_closure_set(v___f_2227_, 2, v___x_2225_);
v___f_2228_ = lean_alloc_closure((void*)(l_Vector_findSomeM_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2228_, 0, v_f_2219_);
lean_closure_set(v___f_2228_, 1, v_toBind_2222_);
lean_closure_set(v___f_2228_, 2, v___f_2227_);
v_sz_2229_ = lean_array_size(v_as_2220_);
v___x_2230_ = ((size_t)0ULL);
v___x_2231_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2218_, v_as_2220_, v___f_2228_, v_sz_2229_, v___x_2230_, v___x_2225_);
v___x_2232_ = lean_apply_4(v_toBind_2222_, lean_box(0), lean_box(0), v___x_2231_, v___f_2226_);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f(lean_object* v_m_2233_, lean_object* v_00_u03b1_2234_, lean_object* v_00_u03b2_2235_, lean_object* v_n_2236_, lean_object* v_inst_2237_, lean_object* v_f_2238_, lean_object* v_as_2239_){
_start:
{
lean_object* v_toApplicative_2240_; lean_object* v_toBind_2241_; lean_object* v_toPure_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___f_2245_; lean_object* v___f_2246_; lean_object* v___f_2247_; size_t v_sz_2248_; size_t v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
v_toApplicative_2240_ = lean_ctor_get(v_inst_2237_, 0);
v_toBind_2241_ = lean_ctor_get(v_inst_2237_, 1);
lean_inc_n(v_toBind_2241_, 2);
v_toPure_2242_ = lean_ctor_get(v_toApplicative_2240_, 1);
v___x_2243_ = lean_box(0);
v___x_2244_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_2242_, 2);
v___f_2245_ = lean_alloc_closure((void*)(l_Vector_findM_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2245_, 0, v_toPure_2242_);
v___f_2246_ = lean_alloc_closure((void*)(l_Vector_findSomeM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2246_, 0, v___x_2243_);
lean_closure_set(v___f_2246_, 1, v_toPure_2242_);
lean_closure_set(v___f_2246_, 2, v___x_2244_);
v___f_2247_ = lean_alloc_closure((void*)(l_Vector_findSomeM_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2247_, 0, v_f_2238_);
lean_closure_set(v___f_2247_, 1, v_toBind_2241_);
lean_closure_set(v___f_2247_, 2, v___f_2246_);
v_sz_2248_ = lean_array_size(v_as_2239_);
v___x_2249_ = ((size_t)0ULL);
v___x_2250_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2237_, v_as_2239_, v___f_2247_, v_sz_2248_, v___x_2249_, v___x_2244_);
v___x_2251_ = lean_apply_4(v_toBind_2241_, lean_box(0), lean_box(0), v___x_2250_, v___f_2245_);
return v___x_2251_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeM_x3f___boxed(lean_object* v_m_2252_, lean_object* v_00_u03b1_2253_, lean_object* v_00_u03b2_2254_, lean_object* v_n_2255_, lean_object* v_inst_2256_, lean_object* v_f_2257_, lean_object* v_as_2258_){
_start:
{
lean_object* v_res_2259_; 
v_res_2259_ = l_Vector_findSomeM_x3f(v_m_2252_, v_00_u03b1_2253_, v_00_u03b2_2254_, v_n_2255_, v_inst_2256_, v_f_2257_, v_as_2258_);
lean_dec(v_n_2255_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__0(lean_object* v_toPure_2260_, lean_object* v_a_2261_, uint8_t v_____do__lift_2262_){
_start:
{
if (v_____do__lift_2262_ == 0)
{
lean_object* v___x_2263_; lean_object* v___x_2264_; 
lean_dec(v_a_2261_);
v___x_2263_ = lean_box(0);
v___x_2264_ = lean_apply_2(v_toPure_2260_, lean_box(0), v___x_2263_);
return v___x_2264_;
}
else
{
lean_object* v___x_2265_; lean_object* v___x_2266_; 
v___x_2265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2265_, 0, v_a_2261_);
v___x_2266_ = lean_apply_2(v_toPure_2260_, lean_box(0), v___x_2265_);
return v___x_2266_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_2267_, lean_object* v_a_2268_, lean_object* v_____do__lift_2269_){
_start:
{
uint8_t v_____do__lift_50__boxed_2270_; lean_object* v_res_2271_; 
v_____do__lift_50__boxed_2270_ = lean_unbox(v_____do__lift_2269_);
v_res_2271_ = l_Vector_findRevM_x3f___redArg___lam__0(v_toPure_2267_, v_a_2268_, v_____do__lift_50__boxed_2270_);
return v_res_2271_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg___lam__1(lean_object* v_toPure_2272_, lean_object* v_f_2273_, lean_object* v_toBind_2274_, lean_object* v_a_2275_){
_start:
{
lean_object* v___f_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
lean_inc(v_a_2275_);
v___f_2276_ = lean_alloc_closure((void*)(l_Vector_findRevM_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2276_, 0, v_toPure_2272_);
lean_closure_set(v___f_2276_, 1, v_a_2275_);
v___x_2277_ = lean_apply_1(v_f_2273_, v_a_2275_);
v___x_2278_ = lean_apply_4(v_toBind_2274_, lean_box(0), lean_box(0), v___x_2277_, v___f_2276_);
return v___x_2278_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___redArg(lean_object* v_inst_2279_, lean_object* v_f_2280_, lean_object* v_as_2281_){
_start:
{
lean_object* v_toApplicative_2282_; lean_object* v_toBind_2283_; lean_object* v_toPure_2284_; lean_object* v___f_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; 
v_toApplicative_2282_ = lean_ctor_get(v_inst_2279_, 0);
v_toBind_2283_ = lean_ctor_get(v_inst_2279_, 1);
v_toPure_2284_ = lean_ctor_get(v_toApplicative_2282_, 1);
lean_inc(v_toBind_2283_);
lean_inc(v_toPure_2284_);
v___f_2285_ = lean_alloc_closure((void*)(l_Vector_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2285_, 0, v_toPure_2284_);
lean_closure_set(v___f_2285_, 1, v_f_2280_);
lean_closure_set(v___f_2285_, 2, v_toBind_2283_);
v___x_2286_ = lean_array_get_size(v_as_2281_);
v___x_2287_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_2279_, v___f_2285_, v_as_2281_, v___x_2286_, lean_box(0));
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f(lean_object* v_n_2288_, lean_object* v_00_u03b1_2289_, lean_object* v_m_2290_, lean_object* v_inst_2291_, lean_object* v_f_2292_, lean_object* v_as_2293_){
_start:
{
lean_object* v_toApplicative_2294_; lean_object* v_toBind_2295_; lean_object* v_toPure_2296_; lean_object* v___f_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; 
v_toApplicative_2294_ = lean_ctor_get(v_inst_2291_, 0);
v_toBind_2295_ = lean_ctor_get(v_inst_2291_, 1);
v_toPure_2296_ = lean_ctor_get(v_toApplicative_2294_, 1);
lean_inc(v_toBind_2295_);
lean_inc(v_toPure_2296_);
v___f_2297_ = lean_alloc_closure((void*)(l_Vector_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2297_, 0, v_toPure_2296_);
lean_closure_set(v___f_2297_, 1, v_f_2292_);
lean_closure_set(v___f_2297_, 2, v_toBind_2295_);
v___x_2298_ = lean_array_get_size(v_as_2293_);
v___x_2299_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_2291_, v___f_2297_, v_as_2293_, v___x_2298_, lean_box(0));
return v___x_2299_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRevM_x3f___boxed(lean_object* v_n_2300_, lean_object* v_00_u03b1_2301_, lean_object* v_m_2302_, lean_object* v_inst_2303_, lean_object* v_f_2304_, lean_object* v_as_2305_){
_start:
{
lean_object* v_res_2306_; 
v_res_2306_ = l_Vector_findRevM_x3f(v_n_2300_, v_00_u03b1_2301_, v_m_2302_, v_inst_2303_, v_f_2304_, v_as_2305_);
lean_dec(v_n_2300_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f___redArg(lean_object* v_inst_2307_, lean_object* v_f_2308_, lean_object* v_as_2309_){
_start:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2310_ = lean_array_get_size(v_as_2309_);
v___x_2311_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_2307_, v_f_2308_, v_as_2309_, v___x_2310_, lean_box(0));
return v___x_2311_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f(lean_object* v_m_2312_, lean_object* v_00_u03b1_2313_, lean_object* v_00_u03b2_2314_, lean_object* v_n_2315_, lean_object* v_inst_2316_, lean_object* v_f_2317_, lean_object* v_as_2318_){
_start:
{
lean_object* v___x_2319_; lean_object* v___x_2320_; 
v___x_2319_ = lean_array_get_size(v_as_2318_);
v___x_2320_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_2316_, v_f_2317_, v_as_2318_, v___x_2319_, lean_box(0));
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRevM_x3f___boxed(lean_object* v_m_2321_, lean_object* v_00_u03b1_2322_, lean_object* v_00_u03b2_2323_, lean_object* v_n_2324_, lean_object* v_inst_2325_, lean_object* v_f_2326_, lean_object* v_as_2327_){
_start:
{
lean_object* v_res_2328_; 
v_res_2328_ = l_Vector_findSomeRevM_x3f(v_m_2321_, v_00_u03b1_2322_, v_00_u03b2_2323_, v_n_2324_, v_inst_2325_, v_f_2326_, v_as_2327_);
lean_dec(v_n_2324_);
return v_res_2328_;
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg___lam__0(lean_object* v_f_2329_, lean_object* v___x_2330_, lean_object* v___x_2331_, lean_object* v_a_2332_, lean_object* v_x_2333_, lean_object* v___y_2334_){
_start:
{
lean_object* v___x_2335_; uint8_t v___x_2336_; 
lean_inc(v_a_2332_);
v___x_2335_ = lean_apply_1(v_f_2329_, v_a_2332_);
v___x_2336_ = lean_unbox(v___x_2335_);
if (v___x_2336_ == 0)
{
lean_object* v___x_2337_; 
lean_dec(v_a_2332_);
v___x_2337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2330_);
return v___x_2337_;
}
else
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; 
lean_dec_ref(v___x_2330_);
v___x_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2338_, 0, v_a_2332_);
v___x_2339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2339_, 0, v___x_2338_);
v___x_2340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2339_);
lean_ctor_set(v___x_2340_, 1, v___x_2331_);
v___x_2341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2341_, 0, v___x_2340_);
return v___x_2341_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg___lam__0___boxed(lean_object* v_f_2342_, lean_object* v___x_2343_, lean_object* v___x_2344_, lean_object* v_a_2345_, lean_object* v_x_2346_, lean_object* v___y_2347_){
_start:
{
lean_object* v_res_2348_; 
v_res_2348_ = l_Vector_find_x3f___redArg___lam__0(v_f_2342_, v___x_2343_, v___x_2344_, v_a_2345_, v_x_2346_, v___y_2347_);
lean_dec_ref(v___y_2347_);
return v_res_2348_;
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f___redArg(lean_object* v_f_2349_, lean_object* v_as_2350_){
_start:
{
lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___f_2355_; size_t v_sz_2356_; size_t v___x_2357_; lean_object* v___x_2358_; lean_object* v_fst_2359_; 
v___x_2351_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2352_ = lean_box(0);
v___x_2353_ = lean_box(0);
v___x_2354_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
v___f_2355_ = lean_alloc_closure((void*)(l_Vector_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2355_, 0, v_f_2349_);
lean_closure_set(v___f_2355_, 1, v___x_2354_);
lean_closure_set(v___f_2355_, 2, v___x_2353_);
v_sz_2356_ = lean_array_size(v_as_2350_);
v___x_2357_ = ((size_t)0ULL);
v___x_2358_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2351_, v_as_2350_, v___f_2355_, v_sz_2356_, v___x_2357_, v___x_2354_);
v_fst_2359_ = lean_ctor_get(v___x_2358_, 0);
lean_inc(v_fst_2359_);
lean_dec(v___x_2358_);
if (lean_obj_tag(v_fst_2359_) == 0)
{
return v___x_2352_;
}
else
{
lean_object* v_val_2360_; 
v_val_2360_ = lean_ctor_get(v_fst_2359_, 0);
lean_inc(v_val_2360_);
lean_dec_ref_known(v_fst_2359_, 1);
return v_val_2360_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f(lean_object* v_n_2361_, lean_object* v_00_u03b1_2362_, lean_object* v_f_2363_, lean_object* v_as_2364_){
_start:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___f_2369_; size_t v_sz_2370_; size_t v___x_2371_; lean_object* v___x_2372_; lean_object* v_fst_2373_; 
v___x_2365_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2366_ = lean_box(0);
v___x_2367_ = lean_box(0);
v___x_2368_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
v___f_2369_ = lean_alloc_closure((void*)(l_Vector_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2369_, 0, v_f_2363_);
lean_closure_set(v___f_2369_, 1, v___x_2368_);
lean_closure_set(v___f_2369_, 2, v___x_2367_);
v_sz_2370_ = lean_array_size(v_as_2364_);
v___x_2371_ = ((size_t)0ULL);
v___x_2372_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2365_, v_as_2364_, v___f_2369_, v_sz_2370_, v___x_2371_, v___x_2368_);
v_fst_2373_ = lean_ctor_get(v___x_2372_, 0);
lean_inc(v_fst_2373_);
lean_dec(v___x_2372_);
if (lean_obj_tag(v_fst_2373_) == 0)
{
return v___x_2366_;
}
else
{
lean_object* v_val_2374_; 
v_val_2374_ = lean_ctor_get(v_fst_2373_, 0);
lean_inc(v_val_2374_);
lean_dec_ref_known(v_fst_2373_, 1);
return v_val_2374_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_find_x3f___boxed(lean_object* v_n_2375_, lean_object* v_00_u03b1_2376_, lean_object* v_f_2377_, lean_object* v_as_2378_){
_start:
{
lean_object* v_res_2379_; 
v_res_2379_ = l_Vector_find_x3f(v_n_2375_, v_00_u03b1_2376_, v_f_2377_, v_as_2378_);
lean_dec(v_n_2375_);
return v_res_2379_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___redArg___lam__0(lean_object* v_f_2380_, lean_object* v_a_2381_){
_start:
{
lean_object* v___x_2382_; uint8_t v___x_2383_; 
lean_inc(v_a_2381_);
v___x_2382_ = lean_apply_1(v_f_2380_, v_a_2381_);
v___x_2383_ = lean_unbox(v___x_2382_);
if (v___x_2383_ == 0)
{
lean_object* v___x_2384_; 
lean_dec(v_a_2381_);
v___x_2384_ = lean_box(0);
return v___x_2384_;
}
else
{
lean_object* v___x_2385_; 
v___x_2385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2385_, 0, v_a_2381_);
return v___x_2385_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___redArg(lean_object* v_f_2386_, lean_object* v_as_2387_){
_start:
{
lean_object* v___f_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___f_2388_ = lean_alloc_closure((void*)(l_Vector_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2388_, 0, v_f_2386_);
v___x_2389_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2390_ = lean_array_get_size(v_as_2387_);
v___x_2391_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v___x_2389_, v___f_2388_, v_as_2387_, v___x_2390_, lean_box(0));
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRev_x3f(lean_object* v_n_2392_, lean_object* v_00_u03b1_2393_, lean_object* v_f_2394_, lean_object* v_as_2395_){
_start:
{
lean_object* v___f_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___f_2396_ = lean_alloc_closure((void*)(l_Vector_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2396_, 0, v_f_2394_);
v___x_2397_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2398_ = lean_array_get_size(v_as_2395_);
v___x_2399_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v___x_2397_, v___f_2396_, v_as_2395_, v___x_2398_, lean_box(0));
return v___x_2399_;
}
}
LEAN_EXPORT lean_object* l_Vector_findRev_x3f___boxed(lean_object* v_n_2400_, lean_object* v_00_u03b1_2401_, lean_object* v_f_2402_, lean_object* v_as_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l_Vector_findRev_x3f(v_n_2400_, v_00_u03b1_2401_, v_f_2402_, v_as_2403_);
lean_dec(v_n_2400_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg___lam__0(lean_object* v_f_2405_, lean_object* v___x_2406_, lean_object* v___x_2407_, lean_object* v_a_2408_, lean_object* v_x_2409_, lean_object* v___y_2410_){
_start:
{
lean_object* v___x_2411_; 
v___x_2411_ = lean_apply_1(v_f_2405_, v_a_2408_);
if (lean_obj_tag(v___x_2411_) == 1)
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
lean_dec_ref(v___x_2407_);
v___x_2412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2411_);
v___x_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2412_);
lean_ctor_set(v___x_2413_, 1, v___x_2406_);
v___x_2414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2413_);
return v___x_2414_;
}
else
{
lean_object* v___x_2415_; 
lean_dec(v___x_2411_);
v___x_2415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2407_);
return v___x_2415_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg___lam__0___boxed(lean_object* v_f_2416_, lean_object* v___x_2417_, lean_object* v___x_2418_, lean_object* v_a_2419_, lean_object* v_x_2420_, lean_object* v___y_2421_){
_start:
{
lean_object* v_res_2422_; 
v_res_2422_ = l_Vector_findSome_x3f___redArg___lam__0(v_f_2416_, v___x_2417_, v___x_2418_, v_a_2419_, v_x_2420_, v___y_2421_);
lean_dec_ref(v___y_2421_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___redArg(lean_object* v_f_2423_, lean_object* v_as_2424_){
_start:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___f_2429_; size_t v_sz_2430_; size_t v___x_2431_; lean_object* v___x_2432_; lean_object* v_fst_2433_; 
v___x_2425_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2426_ = lean_box(0);
v___x_2427_ = lean_box(0);
v___x_2428_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
v___f_2429_ = lean_alloc_closure((void*)(l_Vector_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2429_, 0, v_f_2423_);
lean_closure_set(v___f_2429_, 1, v___x_2427_);
lean_closure_set(v___f_2429_, 2, v___x_2428_);
v_sz_2430_ = lean_array_size(v_as_2424_);
v___x_2431_ = ((size_t)0ULL);
v___x_2432_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2425_, v_as_2424_, v___f_2429_, v_sz_2430_, v___x_2431_, v___x_2428_);
v_fst_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_fst_2433_);
lean_dec(v___x_2432_);
if (lean_obj_tag(v_fst_2433_) == 0)
{
return v___x_2426_;
}
else
{
lean_object* v_val_2434_; 
v_val_2434_ = lean_ctor_get(v_fst_2433_, 0);
lean_inc(v_val_2434_);
lean_dec_ref_known(v_fst_2433_, 1);
return v_val_2434_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f(lean_object* v_00_u03b1_2435_, lean_object* v_00_u03b2_2436_, lean_object* v_n_2437_, lean_object* v_f_2438_, lean_object* v_as_2439_){
_start:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___f_2444_; size_t v_sz_2445_; size_t v___x_2446_; lean_object* v___x_2447_; lean_object* v_fst_2448_; 
v___x_2440_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2441_ = lean_box(0);
v___x_2442_ = lean_box(0);
v___x_2443_ = ((lean_object*)(l_Vector_findM_x3f___redArg___closed__0));
v___f_2444_ = lean_alloc_closure((void*)(l_Vector_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2444_, 0, v_f_2438_);
lean_closure_set(v___f_2444_, 1, v___x_2442_);
lean_closure_set(v___f_2444_, 2, v___x_2443_);
v_sz_2445_ = lean_array_size(v_as_2439_);
v___x_2446_ = ((size_t)0ULL);
v___x_2447_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2440_, v_as_2439_, v___f_2444_, v_sz_2445_, v___x_2446_, v___x_2443_);
v_fst_2448_ = lean_ctor_get(v___x_2447_, 0);
lean_inc(v_fst_2448_);
lean_dec(v___x_2447_);
if (lean_obj_tag(v_fst_2448_) == 0)
{
return v___x_2441_;
}
else
{
lean_object* v_val_2449_; 
v_val_2449_ = lean_ctor_get(v_fst_2448_, 0);
lean_inc(v_val_2449_);
lean_dec_ref_known(v_fst_2448_, 1);
return v_val_2449_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_findSome_x3f___boxed(lean_object* v_00_u03b1_2450_, lean_object* v_00_u03b2_2451_, lean_object* v_n_2452_, lean_object* v_f_2453_, lean_object* v_as_2454_){
_start:
{
lean_object* v_res_2455_; 
v_res_2455_ = l_Vector_findSome_x3f(v_00_u03b1_2450_, v_00_u03b2_2451_, v_n_2452_, v_f_2453_, v_as_2454_);
lean_dec(v_n_2452_);
return v_res_2455_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___redArg___lam__0(lean_object* v_f_2456_, lean_object* v_x_2457_){
_start:
{
lean_object* v___x_2458_; 
v___x_2458_ = lean_apply_1(v_f_2456_, v_x_2457_);
return v___x_2458_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___redArg(lean_object* v_f_2459_, lean_object* v_as_2460_){
_start:
{
lean_object* v___f_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; 
v___f_2461_ = lean_alloc_closure((void*)(l_Vector_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2461_, 0, v_f_2459_);
v___x_2462_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2463_ = lean_array_get_size(v_as_2460_);
v___x_2464_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v___x_2462_, v___f_2461_, v_as_2460_, v___x_2463_, lean_box(0));
return v___x_2464_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f(lean_object* v_00_u03b1_2465_, lean_object* v_00_u03b2_2466_, lean_object* v_n_2467_, lean_object* v_f_2468_, lean_object* v_as_2469_){
_start:
{
lean_object* v___f_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; 
v___f_2470_ = lean_alloc_closure((void*)(l_Vector_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2470_, 0, v_f_2468_);
v___x_2471_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2472_ = lean_array_get_size(v_as_2469_);
v___x_2473_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v___x_2471_, v___f_2470_, v_as_2469_, v___x_2472_, lean_box(0));
return v___x_2473_;
}
}
LEAN_EXPORT lean_object* l_Vector_findSomeRev_x3f___boxed(lean_object* v_00_u03b1_2474_, lean_object* v_00_u03b2_2475_, lean_object* v_n_2476_, lean_object* v_f_2477_, lean_object* v_as_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l_Vector_findSomeRev_x3f(v_00_u03b1_2474_, v_00_u03b2_2475_, v_n_2476_, v_f_2477_, v_as_2478_);
lean_dec(v_n_2476_);
return v_res_2479_;
}
}
LEAN_EXPORT uint8_t l_Vector_isPrefixOf___redArg(lean_object* v_inst_2480_, lean_object* v_xs_2481_, lean_object* v_ys_2482_){
_start:
{
uint8_t v___x_2483_; 
v___x_2483_ = l_Array_isPrefixOf___redArg(v_inst_2480_, v_xs_2481_, v_ys_2482_);
return v___x_2483_;
}
}
LEAN_EXPORT lean_object* l_Vector_isPrefixOf___redArg___boxed(lean_object* v_inst_2484_, lean_object* v_xs_2485_, lean_object* v_ys_2486_){
_start:
{
uint8_t v_res_2487_; lean_object* v_r_2488_; 
v_res_2487_ = l_Vector_isPrefixOf___redArg(v_inst_2484_, v_xs_2485_, v_ys_2486_);
lean_dec_ref(v_ys_2486_);
lean_dec_ref(v_xs_2485_);
v_r_2488_ = lean_box(v_res_2487_);
return v_r_2488_;
}
}
LEAN_EXPORT uint8_t l_Vector_isPrefixOf(lean_object* v_00_u03b1_2489_, lean_object* v_m_2490_, lean_object* v_n_2491_, lean_object* v_inst_2492_, lean_object* v_xs_2493_, lean_object* v_ys_2494_){
_start:
{
uint8_t v___x_2495_; 
v___x_2495_ = l_Array_isPrefixOf___redArg(v_inst_2492_, v_xs_2493_, v_ys_2494_);
return v___x_2495_;
}
}
LEAN_EXPORT lean_object* l_Vector_isPrefixOf___boxed(lean_object* v_00_u03b1_2496_, lean_object* v_m_2497_, lean_object* v_n_2498_, lean_object* v_inst_2499_, lean_object* v_xs_2500_, lean_object* v_ys_2501_){
_start:
{
uint8_t v_res_2502_; lean_object* v_r_2503_; 
v_res_2502_ = l_Vector_isPrefixOf(v_00_u03b1_2496_, v_m_2497_, v_n_2498_, v_inst_2499_, v_xs_2500_, v_ys_2501_);
lean_dec_ref(v_ys_2501_);
lean_dec_ref(v_xs_2500_);
lean_dec(v_n_2498_);
lean_dec(v_m_2497_);
v_r_2503_ = lean_box(v_res_2502_);
return v_r_2503_;
}
}
LEAN_EXPORT lean_object* l_Vector_anyM___redArg(lean_object* v_inst_2504_, lean_object* v_p_2505_, lean_object* v_xs_2506_){
_start:
{
lean_object* v_toApplicative_2507_; lean_object* v_toPure_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; uint8_t v___x_2511_; 
v_toApplicative_2507_ = lean_ctor_get(v_inst_2504_, 0);
v_toPure_2508_ = lean_ctor_get(v_toApplicative_2507_, 1);
v___x_2509_ = lean_unsigned_to_nat(0u);
v___x_2510_ = lean_array_get_size(v_xs_2506_);
v___x_2511_ = lean_nat_dec_lt(v___x_2509_, v___x_2510_);
if (v___x_2511_ == 0)
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
lean_inc(v_toPure_2508_);
lean_dec_ref(v_xs_2506_);
lean_dec(v_p_2505_);
lean_dec_ref(v_inst_2504_);
v___x_2512_ = lean_box(v___x_2511_);
v___x_2513_ = lean_apply_2(v_toPure_2508_, lean_box(0), v___x_2512_);
return v___x_2513_;
}
else
{
if (v___x_2511_ == 0)
{
lean_object* v___x_2514_; lean_object* v___x_2515_; 
lean_inc(v_toPure_2508_);
lean_dec_ref(v_xs_2506_);
lean_dec(v_p_2505_);
lean_dec_ref(v_inst_2504_);
v___x_2514_ = lean_box(v___x_2511_);
v___x_2515_ = lean_apply_2(v_toPure_2508_, lean_box(0), v___x_2514_);
return v___x_2515_;
}
else
{
size_t v___x_2516_; size_t v___x_2517_; lean_object* v___x_2518_; 
v___x_2516_ = ((size_t)0ULL);
v___x_2517_ = lean_usize_of_nat(v___x_2510_);
v___x_2518_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2504_, v_p_2505_, v_xs_2506_, v___x_2516_, v___x_2517_);
return v___x_2518_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_anyM(lean_object* v_m_2519_, lean_object* v_00_u03b1_2520_, lean_object* v_n_2521_, lean_object* v_inst_2522_, lean_object* v_p_2523_, lean_object* v_xs_2524_){
_start:
{
lean_object* v_toApplicative_2525_; lean_object* v_toPure_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; uint8_t v___x_2529_; 
v_toApplicative_2525_ = lean_ctor_get(v_inst_2522_, 0);
v_toPure_2526_ = lean_ctor_get(v_toApplicative_2525_, 1);
v___x_2527_ = lean_unsigned_to_nat(0u);
v___x_2528_ = lean_array_get_size(v_xs_2524_);
v___x_2529_ = lean_nat_dec_lt(v___x_2527_, v___x_2528_);
if (v___x_2529_ == 0)
{
lean_object* v___x_2530_; lean_object* v___x_2531_; 
lean_inc(v_toPure_2526_);
lean_dec_ref(v_xs_2524_);
lean_dec(v_p_2523_);
lean_dec_ref(v_inst_2522_);
v___x_2530_ = lean_box(v___x_2529_);
v___x_2531_ = lean_apply_2(v_toPure_2526_, lean_box(0), v___x_2530_);
return v___x_2531_;
}
else
{
if (v___x_2529_ == 0)
{
lean_object* v___x_2532_; lean_object* v___x_2533_; 
lean_inc(v_toPure_2526_);
lean_dec_ref(v_xs_2524_);
lean_dec(v_p_2523_);
lean_dec_ref(v_inst_2522_);
v___x_2532_ = lean_box(v___x_2529_);
v___x_2533_ = lean_apply_2(v_toPure_2526_, lean_box(0), v___x_2532_);
return v___x_2533_;
}
else
{
size_t v___x_2534_; size_t v___x_2535_; lean_object* v___x_2536_; 
v___x_2534_ = ((size_t)0ULL);
v___x_2535_ = lean_usize_of_nat(v___x_2528_);
v___x_2536_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2522_, v_p_2523_, v_xs_2524_, v___x_2534_, v___x_2535_);
return v___x_2536_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_anyM___boxed(lean_object* v_m_2537_, lean_object* v_00_u03b1_2538_, lean_object* v_n_2539_, lean_object* v_inst_2540_, lean_object* v_p_2541_, lean_object* v_xs_2542_){
_start:
{
lean_object* v_res_2543_; 
v_res_2543_ = l_Vector_anyM(v_m_2537_, v_00_u03b1_2538_, v_n_2539_, v_inst_2540_, v_p_2541_, v_xs_2542_);
lean_dec(v_n_2539_);
return v_res_2543_;
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__0(lean_object* v_toPure_2544_, uint8_t v_____do__lift_2545_){
_start:
{
if (v_____do__lift_2545_ == 0)
{
uint8_t v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2546_ = 1;
v___x_2547_ = lean_box(v___x_2546_);
v___x_2548_ = lean_apply_2(v_toPure_2544_, lean_box(0), v___x_2547_);
return v___x_2548_;
}
else
{
uint8_t v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2549_ = 0;
v___x_2550_ = lean_box(v___x_2549_);
v___x_2551_ = lean_apply_2(v_toPure_2544_, lean_box(0), v___x_2550_);
return v___x_2551_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__0___boxed(lean_object* v_toPure_2552_, lean_object* v_____do__lift_2553_){
_start:
{
uint8_t v_____do__lift_112__boxed_2554_; lean_object* v_res_2555_; 
v_____do__lift_112__boxed_2554_ = lean_unbox(v_____do__lift_2553_);
v_res_2555_ = l_Vector_allM___redArg___lam__0(v_toPure_2552_, v_____do__lift_112__boxed_2554_);
return v_res_2555_;
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__1(lean_object* v_toPure_2556_, uint8_t v___x_2557_, uint8_t v_____do__lift_2558_){
_start:
{
if (v_____do__lift_2558_ == 0)
{
lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2559_ = lean_box(v___x_2557_);
v___x_2560_ = lean_apply_2(v_toPure_2556_, lean_box(0), v___x_2559_);
return v___x_2560_;
}
else
{
uint8_t v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___x_2561_ = 0;
v___x_2562_ = lean_box(v___x_2561_);
v___x_2563_ = lean_apply_2(v_toPure_2556_, lean_box(0), v___x_2562_);
return v___x_2563_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__1___boxed(lean_object* v_toPure_2564_, lean_object* v___x_2565_, lean_object* v_____do__lift_2566_){
_start:
{
uint8_t v___x_127__boxed_2567_; uint8_t v_____do__lift_128__boxed_2568_; lean_object* v_res_2569_; 
v___x_127__boxed_2567_ = lean_unbox(v___x_2565_);
v_____do__lift_128__boxed_2568_ = lean_unbox(v_____do__lift_2566_);
v_res_2569_ = l_Vector_allM___redArg___lam__1(v_toPure_2564_, v___x_127__boxed_2567_, v_____do__lift_128__boxed_2568_);
return v_res_2569_;
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg___lam__2(lean_object* v_p_2570_, lean_object* v_toBind_2571_, lean_object* v___f_2572_, lean_object* v_v_2573_){
_start:
{
lean_object* v___x_2574_; lean_object* v___x_2575_; 
v___x_2574_ = lean_apply_1(v_p_2570_, v_v_2573_);
v___x_2575_ = lean_apply_4(v_toBind_2571_, lean_box(0), lean_box(0), v___x_2574_, v___f_2572_);
return v___x_2575_;
}
}
LEAN_EXPORT lean_object* l_Vector_allM___redArg(lean_object* v_inst_2576_, lean_object* v_p_2577_, lean_object* v_xs_2578_){
_start:
{
lean_object* v_toApplicative_2579_; lean_object* v_toBind_2580_; lean_object* v_toPure_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___f_2584_; uint8_t v___x_2585_; 
v_toApplicative_2579_ = lean_ctor_get(v_inst_2576_, 0);
v_toBind_2580_ = lean_ctor_get(v_inst_2576_, 1);
lean_inc(v_toBind_2580_);
v_toPure_2581_ = lean_ctor_get(v_toApplicative_2579_, 1);
v___x_2582_ = lean_unsigned_to_nat(0u);
v___x_2583_ = lean_array_get_size(v_xs_2578_);
lean_inc(v_toPure_2581_);
v___f_2584_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2584_, 0, v_toPure_2581_);
v___x_2585_ = lean_nat_dec_lt(v___x_2582_, v___x_2583_);
if (v___x_2585_ == 0)
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; 
lean_inc(v_toPure_2581_);
lean_dec_ref(v_xs_2578_);
lean_dec(v_p_2577_);
lean_dec_ref(v_inst_2576_);
v___x_2586_ = lean_box(v___x_2585_);
v___x_2587_ = lean_apply_2(v_toPure_2581_, lean_box(0), v___x_2586_);
v___x_2588_ = lean_apply_4(v_toBind_2580_, lean_box(0), lean_box(0), v___x_2587_, v___f_2584_);
return v___x_2588_;
}
else
{
if (v___x_2585_ == 0)
{
lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
lean_inc(v_toPure_2581_);
lean_dec_ref(v_xs_2578_);
lean_dec(v_p_2577_);
lean_dec_ref(v_inst_2576_);
v___x_2589_ = lean_box(v___x_2585_);
v___x_2590_ = lean_apply_2(v_toPure_2581_, lean_box(0), v___x_2589_);
v___x_2591_ = lean_apply_4(v_toBind_2580_, lean_box(0), lean_box(0), v___x_2590_, v___f_2584_);
return v___x_2591_;
}
else
{
lean_object* v___x_2592_; lean_object* v___f_2593_; lean_object* v___f_2594_; size_t v___x_2595_; size_t v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; 
v___x_2592_ = lean_box(v___x_2585_);
lean_inc(v_toPure_2581_);
v___f_2593_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2593_, 0, v_toPure_2581_);
lean_closure_set(v___f_2593_, 1, v___x_2592_);
lean_inc(v_toBind_2580_);
v___f_2594_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2594_, 0, v_p_2577_);
lean_closure_set(v___f_2594_, 1, v_toBind_2580_);
lean_closure_set(v___f_2594_, 2, v___f_2593_);
v___x_2595_ = ((size_t)0ULL);
v___x_2596_ = lean_usize_of_nat(v___x_2583_);
v___x_2597_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2576_, v___f_2594_, v_xs_2578_, v___x_2595_, v___x_2596_);
v___x_2598_ = lean_apply_4(v_toBind_2580_, lean_box(0), lean_box(0), v___x_2597_, v___f_2584_);
return v___x_2598_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_allM(lean_object* v_m_2599_, lean_object* v_00_u03b1_2600_, lean_object* v_n_2601_, lean_object* v_inst_2602_, lean_object* v_p_2603_, lean_object* v_xs_2604_){
_start:
{
lean_object* v_toApplicative_2605_; lean_object* v_toBind_2606_; lean_object* v_toPure_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___f_2610_; uint8_t v___x_2611_; 
v_toApplicative_2605_ = lean_ctor_get(v_inst_2602_, 0);
v_toBind_2606_ = lean_ctor_get(v_inst_2602_, 1);
lean_inc(v_toBind_2606_);
v_toPure_2607_ = lean_ctor_get(v_toApplicative_2605_, 1);
v___x_2608_ = lean_unsigned_to_nat(0u);
v___x_2609_ = lean_array_get_size(v_xs_2604_);
lean_inc(v_toPure_2607_);
v___f_2610_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2610_, 0, v_toPure_2607_);
v___x_2611_ = lean_nat_dec_lt(v___x_2608_, v___x_2609_);
if (v___x_2611_ == 0)
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; 
lean_inc(v_toPure_2607_);
lean_dec_ref(v_xs_2604_);
lean_dec(v_p_2603_);
lean_dec_ref(v_inst_2602_);
v___x_2612_ = lean_box(v___x_2611_);
v___x_2613_ = lean_apply_2(v_toPure_2607_, lean_box(0), v___x_2612_);
v___x_2614_ = lean_apply_4(v_toBind_2606_, lean_box(0), lean_box(0), v___x_2613_, v___f_2610_);
return v___x_2614_;
}
else
{
if (v___x_2611_ == 0)
{
lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; 
lean_inc(v_toPure_2607_);
lean_dec_ref(v_xs_2604_);
lean_dec(v_p_2603_);
lean_dec_ref(v_inst_2602_);
v___x_2615_ = lean_box(v___x_2611_);
v___x_2616_ = lean_apply_2(v_toPure_2607_, lean_box(0), v___x_2615_);
v___x_2617_ = lean_apply_4(v_toBind_2606_, lean_box(0), lean_box(0), v___x_2616_, v___f_2610_);
return v___x_2617_;
}
else
{
lean_object* v___x_2618_; lean_object* v___f_2619_; lean_object* v___f_2620_; size_t v___x_2621_; size_t v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v___x_2618_ = lean_box(v___x_2611_);
lean_inc(v_toPure_2607_);
v___f_2619_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2619_, 0, v_toPure_2607_);
lean_closure_set(v___f_2619_, 1, v___x_2618_);
lean_inc(v_toBind_2606_);
v___f_2620_ = lean_alloc_closure((void*)(l_Vector_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2620_, 0, v_p_2603_);
lean_closure_set(v___f_2620_, 1, v_toBind_2606_);
lean_closure_set(v___f_2620_, 2, v___f_2619_);
v___x_2621_ = ((size_t)0ULL);
v___x_2622_ = lean_usize_of_nat(v___x_2609_);
v___x_2623_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2602_, v___f_2620_, v_xs_2604_, v___x_2621_, v___x_2622_);
v___x_2624_ = lean_apply_4(v_toBind_2606_, lean_box(0), lean_box(0), v___x_2623_, v___f_2610_);
return v___x_2624_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_allM___boxed(lean_object* v_m_2625_, lean_object* v_00_u03b1_2626_, lean_object* v_n_2627_, lean_object* v_inst_2628_, lean_object* v_p_2629_, lean_object* v_xs_2630_){
_start:
{
lean_object* v_res_2631_; 
v_res_2631_ = l_Vector_allM(v_m_2625_, v_00_u03b1_2626_, v_n_2627_, v_inst_2628_, v_p_2629_, v_xs_2630_);
lean_dec(v_n_2627_);
return v_res_2631_;
}
}
LEAN_EXPORT uint8_t l_Vector_any___redArg___lam__0(lean_object* v_p_2632_, lean_object* v_x_2633_){
_start:
{
lean_object* v___x_2634_; uint8_t v___x_2635_; 
v___x_2634_ = lean_apply_1(v_p_2632_, v_x_2633_);
v___x_2635_ = lean_unbox(v___x_2634_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l_Vector_any___redArg___lam__0___boxed(lean_object* v_p_2636_, lean_object* v_x_2637_){
_start:
{
uint8_t v_res_2638_; lean_object* v_r_2639_; 
v_res_2638_ = l_Vector_any___redArg___lam__0(v_p_2636_, v_x_2637_);
v_r_2639_ = lean_box(v_res_2638_);
return v_r_2639_;
}
}
LEAN_EXPORT uint8_t l_Vector_any___redArg(lean_object* v_xs_2640_, lean_object* v_p_2641_){
_start:
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; uint8_t v___x_2645_; 
v___x_2642_ = lean_unsigned_to_nat(0u);
v___x_2643_ = lean_array_get_size(v_xs_2640_);
v___x_2644_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2645_ = lean_nat_dec_lt(v___x_2642_, v___x_2643_);
if (v___x_2645_ == 0)
{
lean_dec_ref(v_p_2641_);
lean_dec_ref(v_xs_2640_);
return v___x_2645_;
}
else
{
if (v___x_2645_ == 0)
{
lean_dec_ref(v_p_2641_);
lean_dec_ref(v_xs_2640_);
return v___x_2645_;
}
else
{
lean_object* v___f_2646_; size_t v___x_2647_; size_t v___x_2648_; lean_object* v___x_2649_; uint8_t v___x_2650_; 
v___f_2646_ = lean_alloc_closure((void*)(l_Vector_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2646_, 0, v_p_2641_);
v___x_2647_ = ((size_t)0ULL);
v___x_2648_ = lean_usize_of_nat(v___x_2643_);
v___x_2649_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2644_, v___f_2646_, v_xs_2640_, v___x_2647_, v___x_2648_);
v___x_2650_ = lean_unbox(v___x_2649_);
lean_dec(v___x_2649_);
return v___x_2650_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_any___redArg___boxed(lean_object* v_xs_2651_, lean_object* v_p_2652_){
_start:
{
uint8_t v_res_2653_; lean_object* v_r_2654_; 
v_res_2653_ = l_Vector_any___redArg(v_xs_2651_, v_p_2652_);
v_r_2654_ = lean_box(v_res_2653_);
return v_r_2654_;
}
}
LEAN_EXPORT uint8_t l_Vector_any(lean_object* v_00_u03b1_2655_, lean_object* v_n_2656_, lean_object* v_xs_2657_, lean_object* v_p_2658_){
_start:
{
lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; uint8_t v___x_2662_; 
v___x_2659_ = lean_unsigned_to_nat(0u);
v___x_2660_ = lean_array_get_size(v_xs_2657_);
v___x_2661_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2662_ = lean_nat_dec_lt(v___x_2659_, v___x_2660_);
if (v___x_2662_ == 0)
{
lean_dec_ref(v_p_2658_);
lean_dec_ref(v_xs_2657_);
return v___x_2662_;
}
else
{
if (v___x_2662_ == 0)
{
lean_dec_ref(v_p_2658_);
lean_dec_ref(v_xs_2657_);
return v___x_2662_;
}
else
{
lean_object* v___f_2663_; size_t v___x_2664_; size_t v___x_2665_; lean_object* v___x_2666_; uint8_t v___x_2667_; 
v___f_2663_ = lean_alloc_closure((void*)(l_Vector_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2663_, 0, v_p_2658_);
v___x_2664_ = ((size_t)0ULL);
v___x_2665_ = lean_usize_of_nat(v___x_2660_);
v___x_2666_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2661_, v___f_2663_, v_xs_2657_, v___x_2664_, v___x_2665_);
v___x_2667_ = lean_unbox(v___x_2666_);
lean_dec(v___x_2666_);
return v___x_2667_;
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_any___boxed(lean_object* v_00_u03b1_2668_, lean_object* v_n_2669_, lean_object* v_xs_2670_, lean_object* v_p_2671_){
_start:
{
uint8_t v_res_2672_; lean_object* v_r_2673_; 
v_res_2672_ = l_Vector_any(v_00_u03b1_2668_, v_n_2669_, v_xs_2670_, v_p_2671_);
lean_dec(v_n_2669_);
v_r_2673_ = lean_box(v_res_2672_);
return v_r_2673_;
}
}
LEAN_EXPORT uint8_t l_Vector_all___redArg___lam__0(lean_object* v_p_2674_, uint8_t v___x_2675_, lean_object* v_v_2676_){
_start:
{
lean_object* v___x_2677_; uint8_t v___x_2678_; 
v___x_2677_ = lean_apply_1(v_p_2674_, v_v_2676_);
v___x_2678_ = lean_unbox(v___x_2677_);
if (v___x_2678_ == 0)
{
return v___x_2675_;
}
else
{
uint8_t v___x_2679_; 
v___x_2679_ = 0;
return v___x_2679_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_all___redArg___lam__0___boxed(lean_object* v_p_2680_, lean_object* v___x_2681_, lean_object* v_v_2682_){
_start:
{
uint8_t v___x_75__boxed_2683_; uint8_t v_res_2684_; lean_object* v_r_2685_; 
v___x_75__boxed_2683_ = lean_unbox(v___x_2681_);
v_res_2684_ = l_Vector_all___redArg___lam__0(v_p_2680_, v___x_75__boxed_2683_, v_v_2682_);
v_r_2685_ = lean_box(v_res_2684_);
return v_r_2685_;
}
}
LEAN_EXPORT uint8_t l_Vector_all___redArg(lean_object* v_xs_2686_, lean_object* v_p_2687_){
_start:
{
lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; uint8_t v___x_2691_; 
v___x_2688_ = lean_unsigned_to_nat(0u);
v___x_2689_ = lean_array_get_size(v_xs_2686_);
v___x_2690_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2691_ = lean_nat_dec_lt(v___x_2688_, v___x_2689_);
if (v___x_2691_ == 0)
{
uint8_t v___x_2692_; 
lean_dec_ref(v_p_2687_);
lean_dec_ref(v_xs_2686_);
v___x_2692_ = 1;
return v___x_2692_;
}
else
{
if (v___x_2691_ == 0)
{
lean_dec_ref(v_p_2687_);
lean_dec_ref(v_xs_2686_);
return v___x_2691_;
}
else
{
lean_object* v___x_2693_; lean_object* v___f_2694_; size_t v___x_2695_; size_t v___x_2696_; lean_object* v___x_2697_; uint8_t v___x_2698_; 
v___x_2693_ = lean_box(v___x_2691_);
v___f_2694_ = lean_alloc_closure((void*)(l_Vector_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2694_, 0, v_p_2687_);
lean_closure_set(v___f_2694_, 1, v___x_2693_);
v___x_2695_ = ((size_t)0ULL);
v___x_2696_ = lean_usize_of_nat(v___x_2689_);
v___x_2697_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2690_, v___f_2694_, v_xs_2686_, v___x_2695_, v___x_2696_);
v___x_2698_ = lean_unbox(v___x_2697_);
lean_dec(v___x_2697_);
if (v___x_2698_ == 0)
{
return v___x_2691_;
}
else
{
uint8_t v___x_2699_; 
v___x_2699_ = 0;
return v___x_2699_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_all___redArg___boxed(lean_object* v_xs_2700_, lean_object* v_p_2701_){
_start:
{
uint8_t v_res_2702_; lean_object* v_r_2703_; 
v_res_2702_ = l_Vector_all___redArg(v_xs_2700_, v_p_2701_);
v_r_2703_ = lean_box(v_res_2702_);
return v_r_2703_;
}
}
LEAN_EXPORT uint8_t l_Vector_all(lean_object* v_00_u03b1_2704_, lean_object* v_n_2705_, lean_object* v_xs_2706_, lean_object* v_p_2707_){
_start:
{
lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; uint8_t v___x_2711_; 
v___x_2708_ = lean_unsigned_to_nat(0u);
v___x_2709_ = lean_array_get_size(v_xs_2706_);
v___x_2710_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2711_ = lean_nat_dec_lt(v___x_2708_, v___x_2709_);
if (v___x_2711_ == 0)
{
uint8_t v___x_2712_; 
lean_dec_ref(v_p_2707_);
lean_dec_ref(v_xs_2706_);
v___x_2712_ = 1;
return v___x_2712_;
}
else
{
if (v___x_2711_ == 0)
{
lean_dec_ref(v_p_2707_);
lean_dec_ref(v_xs_2706_);
return v___x_2711_;
}
else
{
lean_object* v___x_2713_; lean_object* v___f_2714_; size_t v___x_2715_; size_t v___x_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; 
v___x_2713_ = lean_box(v___x_2711_);
v___f_2714_ = lean_alloc_closure((void*)(l_Vector_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2714_, 0, v_p_2707_);
lean_closure_set(v___f_2714_, 1, v___x_2713_);
v___x_2715_ = ((size_t)0ULL);
v___x_2716_ = lean_usize_of_nat(v___x_2709_);
v___x_2717_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2710_, v___f_2714_, v_xs_2706_, v___x_2715_, v___x_2716_);
v___x_2718_ = lean_unbox(v___x_2717_);
lean_dec(v___x_2717_);
if (v___x_2718_ == 0)
{
return v___x_2711_;
}
else
{
uint8_t v___x_2719_; 
v___x_2719_ = 0;
return v___x_2719_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Vector_all___boxed(lean_object* v_00_u03b1_2720_, lean_object* v_n_2721_, lean_object* v_xs_2722_, lean_object* v_p_2723_){
_start:
{
uint8_t v_res_2724_; lean_object* v_r_2725_; 
v_res_2724_ = l_Vector_all(v_00_u03b1_2720_, v_n_2721_, v_xs_2722_, v_p_2723_);
lean_dec(v_n_2721_);
v_r_2725_ = lean_box(v_res_2724_);
return v_r_2725_;
}
}
LEAN_EXPORT lean_object* l_Vector_countP___redArg___lam__0(lean_object* v_p_2726_, lean_object* v_x1_2727_, lean_object* v_x2_2728_){
_start:
{
lean_object* v___x_2729_; uint8_t v___x_2730_; 
v___x_2729_ = lean_apply_1(v_p_2726_, v_x1_2727_);
v___x_2730_ = lean_unbox(v___x_2729_);
if (v___x_2730_ == 0)
{
lean_inc(v_x2_2728_);
return v_x2_2728_;
}
else
{
lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2731_ = lean_unsigned_to_nat(1u);
v___x_2732_ = lean_nat_add(v_x2_2728_, v___x_2731_);
return v___x_2732_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_countP___redArg___lam__0___boxed(lean_object* v_p_2733_, lean_object* v_x1_2734_, lean_object* v_x2_2735_){
_start:
{
lean_object* v_res_2736_; 
v_res_2736_ = l_Vector_countP___redArg___lam__0(v_p_2733_, v_x1_2734_, v_x2_2735_);
lean_dec(v_x2_2735_);
return v_res_2736_;
}
}
LEAN_EXPORT lean_object* l_Vector_countP___redArg(lean_object* v_p_2737_, lean_object* v_xs_2738_){
_start:
{
lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; uint8_t v___x_2742_; 
v___x_2739_ = lean_unsigned_to_nat(0u);
v___x_2740_ = lean_array_get_size(v_xs_2738_);
v___x_2741_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2742_ = lean_nat_dec_lt(v___x_2739_, v___x_2740_);
if (v___x_2742_ == 0)
{
lean_dec_ref(v_xs_2738_);
lean_dec_ref(v_p_2737_);
return v___x_2739_;
}
else
{
lean_object* v___f_2743_; size_t v___x_2744_; size_t v___x_2745_; lean_object* v___x_2746_; 
v___f_2743_ = lean_alloc_closure((void*)(l_Vector_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2743_, 0, v_p_2737_);
v___x_2744_ = lean_usize_of_nat(v___x_2740_);
v___x_2745_ = ((size_t)0ULL);
v___x_2746_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2741_, v___f_2743_, v_xs_2738_, v___x_2744_, v___x_2745_, v___x_2739_);
return v___x_2746_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_countP(lean_object* v_00_u03b1_2747_, lean_object* v_n_2748_, lean_object* v_p_2749_, lean_object* v_xs_2750_){
_start:
{
lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; uint8_t v___x_2754_; 
v___x_2751_ = lean_unsigned_to_nat(0u);
v___x_2752_ = lean_array_get_size(v_xs_2750_);
v___x_2753_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2754_ = lean_nat_dec_lt(v___x_2751_, v___x_2752_);
if (v___x_2754_ == 0)
{
lean_dec_ref(v_xs_2750_);
lean_dec_ref(v_p_2749_);
return v___x_2751_;
}
else
{
lean_object* v___f_2755_; size_t v___x_2756_; size_t v___x_2757_; lean_object* v___x_2758_; 
v___f_2755_ = lean_alloc_closure((void*)(l_Vector_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2755_, 0, v_p_2749_);
v___x_2756_ = lean_usize_of_nat(v___x_2752_);
v___x_2757_ = ((size_t)0ULL);
v___x_2758_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2753_, v___f_2755_, v_xs_2750_, v___x_2756_, v___x_2757_, v___x_2751_);
return v___x_2758_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_countP___boxed(lean_object* v_00_u03b1_2759_, lean_object* v_n_2760_, lean_object* v_p_2761_, lean_object* v_xs_2762_){
_start:
{
lean_object* v_res_2763_; 
v_res_2763_ = l_Vector_countP(v_00_u03b1_2759_, v_n_2760_, v_p_2761_, v_xs_2762_);
lean_dec(v_n_2760_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l_Vector_count___redArg___lam__0(lean_object* v_inst_2764_, lean_object* v_a_2765_, lean_object* v_x1_2766_, lean_object* v_x2_2767_){
_start:
{
lean_object* v___x_2768_; uint8_t v___x_2769_; 
v___x_2768_ = lean_apply_2(v_inst_2764_, v_x1_2766_, v_a_2765_);
v___x_2769_ = lean_unbox(v___x_2768_);
if (v___x_2769_ == 0)
{
lean_inc(v_x2_2767_);
return v_x2_2767_;
}
else
{
lean_object* v___x_2770_; lean_object* v___x_2771_; 
v___x_2770_ = lean_unsigned_to_nat(1u);
v___x_2771_ = lean_nat_add(v_x2_2767_, v___x_2770_);
return v___x_2771_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_count___redArg___lam__0___boxed(lean_object* v_inst_2772_, lean_object* v_a_2773_, lean_object* v_x1_2774_, lean_object* v_x2_2775_){
_start:
{
lean_object* v_res_2776_; 
v_res_2776_ = l_Vector_count___redArg___lam__0(v_inst_2772_, v_a_2773_, v_x1_2774_, v_x2_2775_);
lean_dec(v_x2_2775_);
return v_res_2776_;
}
}
LEAN_EXPORT lean_object* l_Vector_count___redArg(lean_object* v_inst_2777_, lean_object* v_a_2778_, lean_object* v_xs_2779_){
_start:
{
lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; uint8_t v___x_2783_; 
v___x_2780_ = lean_unsigned_to_nat(0u);
v___x_2781_ = lean_array_get_size(v_xs_2779_);
v___x_2782_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2783_ = lean_nat_dec_lt(v___x_2780_, v___x_2781_);
if (v___x_2783_ == 0)
{
lean_dec_ref(v_xs_2779_);
lean_dec(v_a_2778_);
lean_dec_ref(v_inst_2777_);
return v___x_2780_;
}
else
{
lean_object* v___f_2784_; size_t v___x_2785_; size_t v___x_2786_; lean_object* v___x_2787_; 
v___f_2784_ = lean_alloc_closure((void*)(l_Vector_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2784_, 0, v_inst_2777_);
lean_closure_set(v___f_2784_, 1, v_a_2778_);
v___x_2785_ = lean_usize_of_nat(v___x_2781_);
v___x_2786_ = ((size_t)0ULL);
v___x_2787_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2782_, v___f_2784_, v_xs_2779_, v___x_2785_, v___x_2786_, v___x_2780_);
return v___x_2787_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_count(lean_object* v_00_u03b1_2788_, lean_object* v_n_2789_, lean_object* v_inst_2790_, lean_object* v_a_2791_, lean_object* v_xs_2792_){
_start:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; uint8_t v___x_2796_; 
v___x_2793_ = lean_unsigned_to_nat(0u);
v___x_2794_ = lean_array_get_size(v_xs_2792_);
v___x_2795_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2796_ = lean_nat_dec_lt(v___x_2793_, v___x_2794_);
if (v___x_2796_ == 0)
{
lean_dec_ref(v_xs_2792_);
lean_dec(v_a_2791_);
lean_dec_ref(v_inst_2790_);
return v___x_2793_;
}
else
{
lean_object* v___f_2797_; size_t v___x_2798_; size_t v___x_2799_; lean_object* v___x_2800_; 
v___f_2797_ = lean_alloc_closure((void*)(l_Vector_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2797_, 0, v_inst_2790_);
lean_closure_set(v___f_2797_, 1, v_a_2791_);
v___x_2798_ = lean_usize_of_nat(v___x_2794_);
v___x_2799_ = ((size_t)0ULL);
v___x_2800_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2795_, v___f_2797_, v_xs_2792_, v___x_2798_, v___x_2799_, v___x_2793_);
return v___x_2800_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_count___boxed(lean_object* v_00_u03b1_2801_, lean_object* v_n_2802_, lean_object* v_inst_2803_, lean_object* v_a_2804_, lean_object* v_xs_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_Vector_count(v_00_u03b1_2801_, v_n_2802_, v_inst_2803_, v_a_2804_, v_xs_2805_);
lean_dec(v_n_2802_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l_Vector_replace___redArg(lean_object* v_inst_2807_, lean_object* v_xs_2808_, lean_object* v_a_2809_, lean_object* v_b_2810_){
_start:
{
lean_object* v___x_2811_; 
v___x_2811_ = l_Array_replace___redArg(v_inst_2807_, v_xs_2808_, v_a_2809_, v_b_2810_);
return v___x_2811_;
}
}
LEAN_EXPORT lean_object* l_Vector_replace(lean_object* v_00_u03b1_2812_, lean_object* v_n_2813_, lean_object* v_inst_2814_, lean_object* v_xs_2815_, lean_object* v_a_2816_, lean_object* v_b_2817_){
_start:
{
lean_object* v___x_2818_; 
v___x_2818_ = l_Array_replace___redArg(v_inst_2814_, v_xs_2815_, v_a_2816_, v_b_2817_);
return v___x_2818_;
}
}
LEAN_EXPORT lean_object* l_Vector_replace___boxed(lean_object* v_00_u03b1_2819_, lean_object* v_n_2820_, lean_object* v_inst_2821_, lean_object* v_xs_2822_, lean_object* v_a_2823_, lean_object* v_b_2824_){
_start:
{
lean_object* v_res_2825_; 
v_res_2825_ = l_Vector_replace(v_00_u03b1_2819_, v_n_2820_, v_inst_2821_, v_xs_2822_, v_a_2823_, v_b_2824_);
lean_dec(v_n_2820_);
return v_res_2825_;
}
}
LEAN_EXPORT lean_object* l_Vector_sum___redArg___lam__0(lean_object* v_inst_2826_, lean_object* v_x1_2827_, lean_object* v_x2_2828_){
_start:
{
lean_object* v___x_2829_; 
v___x_2829_ = lean_apply_2(v_inst_2826_, v_x1_2827_, v_x2_2828_);
return v___x_2829_;
}
}
LEAN_EXPORT lean_object* l_Vector_sum___redArg(lean_object* v_inst_2830_, lean_object* v_inst_2831_, lean_object* v_xs_2832_){
_start:
{
lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; uint8_t v___x_2836_; 
v___x_2833_ = lean_array_get_size(v_xs_2832_);
v___x_2834_ = lean_unsigned_to_nat(0u);
v___x_2835_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2836_ = lean_nat_dec_lt(v___x_2834_, v___x_2833_);
if (v___x_2836_ == 0)
{
lean_dec_ref(v_xs_2832_);
lean_dec(v_inst_2830_);
return v_inst_2831_;
}
else
{
lean_object* v___f_2837_; size_t v___x_2838_; size_t v___x_2839_; lean_object* v___x_2840_; 
v___f_2837_ = lean_alloc_closure((void*)(l_Vector_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2837_, 0, v_inst_2830_);
v___x_2838_ = lean_usize_of_nat(v___x_2833_);
v___x_2839_ = ((size_t)0ULL);
v___x_2840_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2835_, v___f_2837_, v_xs_2832_, v___x_2838_, v___x_2839_, v_inst_2831_);
return v___x_2840_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_sum(lean_object* v_00_u03b1_2841_, lean_object* v_n_2842_, lean_object* v_inst_2843_, lean_object* v_inst_2844_, lean_object* v_xs_2845_){
_start:
{
lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; uint8_t v___x_2849_; 
v___x_2846_ = lean_array_get_size(v_xs_2845_);
v___x_2847_ = lean_unsigned_to_nat(0u);
v___x_2848_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2849_ = lean_nat_dec_lt(v___x_2847_, v___x_2846_);
if (v___x_2849_ == 0)
{
lean_dec_ref(v_xs_2845_);
lean_dec(v_inst_2843_);
return v_inst_2844_;
}
else
{
lean_object* v___f_2850_; size_t v___x_2851_; size_t v___x_2852_; lean_object* v___x_2853_; 
v___f_2850_ = lean_alloc_closure((void*)(l_Vector_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2850_, 0, v_inst_2843_);
v___x_2851_ = lean_usize_of_nat(v___x_2846_);
v___x_2852_ = ((size_t)0ULL);
v___x_2853_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2848_, v___f_2850_, v_xs_2845_, v___x_2851_, v___x_2852_, v_inst_2844_);
return v___x_2853_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_sum___boxed(lean_object* v_00_u03b1_2854_, lean_object* v_n_2855_, lean_object* v_inst_2856_, lean_object* v_inst_2857_, lean_object* v_xs_2858_){
_start:
{
lean_object* v_res_2859_; 
v_res_2859_ = l_Vector_sum(v_00_u03b1_2854_, v_n_2855_, v_inst_2856_, v_inst_2857_, v_xs_2858_);
lean_dec(v_n_2855_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l_Vector_prod___redArg(lean_object* v_inst_2860_, lean_object* v_inst_2861_, lean_object* v_xs_2862_){
_start:
{
lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; uint8_t v___x_2866_; 
v___x_2863_ = lean_array_get_size(v_xs_2862_);
v___x_2864_ = lean_unsigned_to_nat(0u);
v___x_2865_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2866_ = lean_nat_dec_lt(v___x_2864_, v___x_2863_);
if (v___x_2866_ == 0)
{
lean_dec_ref(v_xs_2862_);
lean_dec(v_inst_2860_);
return v_inst_2861_;
}
else
{
lean_object* v___f_2867_; size_t v___x_2868_; size_t v___x_2869_; lean_object* v___x_2870_; 
v___f_2867_ = lean_alloc_closure((void*)(l_Vector_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2867_, 0, v_inst_2860_);
v___x_2868_ = lean_usize_of_nat(v___x_2863_);
v___x_2869_ = ((size_t)0ULL);
v___x_2870_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2865_, v___f_2867_, v_xs_2862_, v___x_2868_, v___x_2869_, v_inst_2861_);
return v___x_2870_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_prod(lean_object* v_00_u03b1_2871_, lean_object* v_n_2872_, lean_object* v_inst_2873_, lean_object* v_inst_2874_, lean_object* v_xs_2875_){
_start:
{
lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; uint8_t v___x_2879_; 
v___x_2876_ = lean_array_get_size(v_xs_2875_);
v___x_2877_ = lean_unsigned_to_nat(0u);
v___x_2878_ = ((lean_object*)(l_Vector_foldl___redArg___closed__9));
v___x_2879_ = lean_nat_dec_lt(v___x_2877_, v___x_2876_);
if (v___x_2879_ == 0)
{
lean_dec_ref(v_xs_2875_);
lean_dec(v_inst_2873_);
return v_inst_2874_;
}
else
{
lean_object* v___f_2880_; size_t v___x_2881_; size_t v___x_2882_; lean_object* v___x_2883_; 
v___f_2880_ = lean_alloc_closure((void*)(l_Vector_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2880_, 0, v_inst_2873_);
v___x_2881_ = lean_usize_of_nat(v___x_2876_);
v___x_2882_ = ((size_t)0ULL);
v___x_2883_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2878_, v___f_2880_, v_xs_2875_, v___x_2881_, v___x_2882_, v_inst_2874_);
return v___x_2883_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_prod___boxed(lean_object* v_00_u03b1_2884_, lean_object* v_n_2885_, lean_object* v_inst_2886_, lean_object* v_inst_2887_, lean_object* v_xs_2888_){
_start:
{
lean_object* v_res_2889_; 
v_res_2889_ = l_Vector_prod(v_00_u03b1_2884_, v_n_2885_, v_inst_2886_, v_inst_2887_, v_xs_2888_);
lean_dec(v_n_2885_);
return v_res_2889_;
}
}
LEAN_EXPORT lean_object* l_Vector_leftpad___redArg(lean_object* v_m_2890_, lean_object* v_n_2891_, lean_object* v_a_2892_, lean_object* v_xs_2893_){
_start:
{
lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; 
v___x_2894_ = lean_nat_sub(v_n_2891_, v_m_2890_);
v___x_2895_ = lean_mk_array(v___x_2894_, v_a_2892_);
v___x_2896_ = l_Array_append___redArg(v___x_2895_, v_xs_2893_);
return v___x_2896_;
}
}
LEAN_EXPORT lean_object* l_Vector_leftpad___redArg___boxed(lean_object* v_m_2897_, lean_object* v_n_2898_, lean_object* v_a_2899_, lean_object* v_xs_2900_){
_start:
{
lean_object* v_res_2901_; 
v_res_2901_ = l_Vector_leftpad___redArg(v_m_2897_, v_n_2898_, v_a_2899_, v_xs_2900_);
lean_dec_ref(v_xs_2900_);
lean_dec(v_n_2898_);
lean_dec(v_m_2897_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_Vector_leftpad(lean_object* v_00_u03b1_2902_, lean_object* v_m_2903_, lean_object* v_n_2904_, lean_object* v_a_2905_, lean_object* v_xs_2906_){
_start:
{
lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2907_ = lean_nat_sub(v_n_2904_, v_m_2903_);
v___x_2908_ = lean_mk_array(v___x_2907_, v_a_2905_);
v___x_2909_ = l_Array_append___redArg(v___x_2908_, v_xs_2906_);
return v___x_2909_;
}
}
LEAN_EXPORT lean_object* l_Vector_leftpad___boxed(lean_object* v_00_u03b1_2910_, lean_object* v_m_2911_, lean_object* v_n_2912_, lean_object* v_a_2913_, lean_object* v_xs_2914_){
_start:
{
lean_object* v_res_2915_; 
v_res_2915_ = l_Vector_leftpad(v_00_u03b1_2910_, v_m_2911_, v_n_2912_, v_a_2913_, v_xs_2914_);
lean_dec_ref(v_xs_2914_);
lean_dec(v_n_2912_);
lean_dec(v_m_2911_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l_Vector_rightpad___redArg(lean_object* v_m_2916_, lean_object* v_n_2917_, lean_object* v_a_2918_, lean_object* v_xs_2919_){
_start:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; 
v___x_2920_ = lean_nat_sub(v_n_2917_, v_m_2916_);
v___x_2921_ = lean_mk_array(v___x_2920_, v_a_2918_);
v___x_2922_ = l_Array_append___redArg(v_xs_2919_, v___x_2921_);
lean_dec_ref(v___x_2921_);
return v___x_2922_;
}
}
LEAN_EXPORT lean_object* l_Vector_rightpad___redArg___boxed(lean_object* v_m_2923_, lean_object* v_n_2924_, lean_object* v_a_2925_, lean_object* v_xs_2926_){
_start:
{
lean_object* v_res_2927_; 
v_res_2927_ = l_Vector_rightpad___redArg(v_m_2923_, v_n_2924_, v_a_2925_, v_xs_2926_);
lean_dec(v_n_2924_);
lean_dec(v_m_2923_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l_Vector_rightpad(lean_object* v_00_u03b1_2928_, lean_object* v_m_2929_, lean_object* v_n_2930_, lean_object* v_a_2931_, lean_object* v_xs_2932_){
_start:
{
lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; 
v___x_2933_ = lean_nat_sub(v_n_2930_, v_m_2929_);
v___x_2934_ = lean_mk_array(v___x_2933_, v_a_2931_);
v___x_2935_ = l_Array_append___redArg(v_xs_2932_, v___x_2934_);
lean_dec_ref(v___x_2934_);
return v___x_2935_;
}
}
LEAN_EXPORT lean_object* l_Vector_rightpad___boxed(lean_object* v_00_u03b1_2936_, lean_object* v_m_2937_, lean_object* v_n_2938_, lean_object* v_a_2939_, lean_object* v_xs_2940_){
_start:
{
lean_object* v_res_2941_; 
v_res_2941_ = l_Vector_rightpad(v_00_u03b1_2936_, v_m_2937_, v_n_2938_, v_a_2939_, v_xs_2940_);
lean_dec(v_n_2938_);
lean_dec(v_m_2937_);
return v_res_2941_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object* v_f_2942_, lean_object* v_a_2943_, lean_object* v_h_2944_, lean_object* v_b_2945_){
_start:
{
lean_object* v___x_2946_; 
v___x_2946_ = lean_apply_3(v_f_2942_, v_a_2943_, lean_box(0), v_b_2945_);
return v___x_2946_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__1(lean_object* v_inst_2947_, lean_object* v_00_u03b2_2948_, lean_object* v_xs_2949_, lean_object* v_b_2950_, lean_object* v_f_2951_){
_start:
{
lean_object* v___f_2952_; size_t v_sz_2953_; size_t v___x_2954_; lean_object* v___x_2955_; 
v___f_2952_ = lean_alloc_closure((void*)(l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2952_, 0, v_f_2951_);
v_sz_2953_ = lean_array_size(v_xs_2949_);
v___x_2954_ = ((size_t)0ULL);
v___x_2955_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_2947_, v_xs_2949_, v___f_2952_, v_sz_2953_, v___x_2954_, v_b_2950_);
return v___x_2955_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object* v_inst_2956_){
_start:
{
lean_object* v___f_2957_; 
v___f_2957_ = lean_alloc_closure((void*)(l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_2957_, 0, v_inst_2956_);
return v___f_2957_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad(lean_object* v_m_2958_, lean_object* v_00_u03b1_2959_, lean_object* v_n_2960_, lean_object* v_inst_2961_){
_start:
{
lean_object* v___f_2962_; 
v___f_2962_ = lean_alloc_closure((void*)(l_Vector_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_2962_, 0, v_inst_2961_);
return v___f_2962_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForIn_x27InferInstanceMembershipOfMonad___boxed(lean_object* v_m_2963_, lean_object* v_00_u03b1_2964_, lean_object* v_n_2965_, lean_object* v_inst_2966_){
_start:
{
lean_object* v_res_2967_; 
v_res_2967_ = l_Vector_instForIn_x27InferInstanceMembershipOfMonad(v_m_2963_, v_00_u03b1_2964_, v_n_2965_, v_inst_2966_);
lean_dec(v_n_2965_);
return v_res_2967_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForMOfMonad___redArg(lean_object* v_n_2968_, lean_object* v_inst_2969_){
_start:
{
lean_object* v___x_2970_; 
v___x_2970_ = lean_alloc_closure((void*)(l_Vector_forM___boxed), 6, 4);
lean_closure_set(v___x_2970_, 0, lean_box(0));
lean_closure_set(v___x_2970_, 1, lean_box(0));
lean_closure_set(v___x_2970_, 2, v_n_2968_);
lean_closure_set(v___x_2970_, 3, v_inst_2969_);
return v___x_2970_;
}
}
LEAN_EXPORT lean_object* l_Vector_instForMOfMonad(lean_object* v_m_2971_, lean_object* v_00_u03b1_2972_, lean_object* v_n_2973_, lean_object* v_inst_2974_){
_start:
{
lean_object* v___x_2975_; 
v___x_2975_ = lean_alloc_closure((void*)(l_Vector_forM___boxed), 6, 4);
lean_closure_set(v___x_2975_, 0, lean_box(0));
lean_closure_set(v___x_2975_, 1, lean_box(0));
lean_closure_set(v___x_2975_, 2, v_n_2973_);
lean_closure_set(v___x_2975_, 3, v_inst_2974_);
return v___x_2975_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLT___redArg(){
_start:
{
lean_object* v___x_2977_; 
v___x_2977_ = lean_box(0);
return v___x_2977_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLT___redArg___boxed(lean_object* v___dummy_2978_){
_start:
{
lean_object* v_res_2979_; 
v_res_2979_ = l_Vector_instLT___redArg();
return v_res_2979_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLT(lean_object* v_00_u03b1_2980_, lean_object* v_n_2981_, lean_object* v_inst_2982_){
_start:
{
lean_object* v___x_2983_; 
v___x_2983_ = lean_box(0);
return v___x_2983_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLT___boxed(lean_object* v_00_u03b1_2984_, lean_object* v_n_2985_, lean_object* v_inst_2986_){
_start:
{
lean_object* v_res_2987_; 
v_res_2987_ = l_Vector_instLT(v_00_u03b1_2984_, v_n_2985_, v_inst_2986_);
lean_dec(v_n_2985_);
return v_res_2987_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLE___redArg(){
_start:
{
lean_object* v___x_2989_; 
v___x_2989_ = lean_box(0);
return v___x_2989_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLE___redArg___boxed(lean_object* v___dummy_2990_){
_start:
{
lean_object* v_res_2991_; 
v_res_2991_ = l_Vector_instLE___redArg();
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLE(lean_object* v_00_u03b1_2992_, lean_object* v_n_2993_, lean_object* v_inst_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = lean_box(0);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Vector_instLE___boxed(lean_object* v_00_u03b1_2996_, lean_object* v_n_2997_, lean_object* v_inst_2998_){
_start:
{
lean_object* v_res_2999_; 
v_res_2999_ = l_Vector_instLE(v_00_u03b1_2996_, v_n_2997_, v_inst_2998_);
lean_dec(v_n_2997_);
return v_res_2999_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__2(void){
_start:
{
lean_object* v___x_3006_; lean_object* v___x_3007_; 
v___x_3006_ = ((lean_object*)(l_Vector_lex___auto__1___closed__0));
v___x_3007_ = l_Lean_mkAtom(v___x_3006_);
return v___x_3007_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__3(void){
_start:
{
lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; 
v___x_3008_ = lean_obj_once(&l_Vector_lex___auto__1___closed__2, &l_Vector_lex___auto__1___closed__2_once, _init_l_Vector_lex___auto__1___closed__2);
v___x_3009_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3010_ = lean_array_push(v___x_3009_, v___x_3008_);
return v___x_3010_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__8(void){
_start:
{
lean_object* v___x_3023_; lean_object* v___x_3024_; 
v___x_3023_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__17));
v___x_3024_ = l_Lean_mkAtom(v___x_3023_);
return v___x_3024_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__9(void){
_start:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; 
v___x_3025_ = lean_obj_once(&l_Vector_lex___auto__1___closed__8, &l_Vector_lex___auto__1___closed__8_once, _init_l_Vector_lex___auto__1___closed__8);
v___x_3026_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3027_ = lean_array_push(v___x_3026_, v___x_3025_);
return v___x_3027_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__15(void){
_start:
{
lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3041_ = ((lean_object*)(l_Vector_lex___auto__1___closed__14));
v___x_3042_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3043_ = lean_array_push(v___x_3042_, v___x_3041_);
return v___x_3043_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__16(void){
_start:
{
lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3044_ = lean_obj_once(&l_Vector_lex___auto__1___closed__15, &l_Vector_lex___auto__1___closed__15_once, _init_l_Vector_lex___auto__1___closed__15);
v___x_3045_ = ((lean_object*)(l_Vector_lex___auto__1___closed__11));
v___x_3046_ = lean_box(2);
v___x_3047_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3047_, 0, v___x_3046_);
lean_ctor_set(v___x_3047_, 1, v___x_3045_);
lean_ctor_set(v___x_3047_, 2, v___x_3044_);
return v___x_3047_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__17(void){
_start:
{
lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; 
v___x_3048_ = lean_obj_once(&l_Vector_lex___auto__1___closed__16, &l_Vector_lex___auto__1___closed__16_once, _init_l_Vector_lex___auto__1___closed__16);
v___x_3049_ = lean_obj_once(&l_Vector_lex___auto__1___closed__9, &l_Vector_lex___auto__1___closed__9_once, _init_l_Vector_lex___auto__1___closed__9);
v___x_3050_ = lean_array_push(v___x_3049_, v___x_3048_);
return v___x_3050_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__18(void){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; 
v___x_3051_ = lean_obj_once(&l_Vector_lex___auto__1___closed__17, &l_Vector_lex___auto__1___closed__17_once, _init_l_Vector_lex___auto__1___closed__17);
v___x_3052_ = ((lean_object*)(l_Vector_lex___auto__1___closed__7));
v___x_3053_ = lean_box(2);
v___x_3054_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3054_, 0, v___x_3053_);
lean_ctor_set(v___x_3054_, 1, v___x_3052_);
lean_ctor_set(v___x_3054_, 2, v___x_3051_);
return v___x_3054_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__19(void){
_start:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v___x_3055_ = lean_obj_once(&l_Vector_lex___auto__1___closed__18, &l_Vector_lex___auto__1___closed__18_once, _init_l_Vector_lex___auto__1___closed__18);
v___x_3056_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3057_ = lean_array_push(v___x_3056_, v___x_3055_);
return v___x_3057_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__25(void){
_start:
{
lean_object* v___x_3068_; lean_object* v___x_3069_; 
v___x_3068_ = ((lean_object*)(l_Vector_lex___auto__1___closed__24));
v___x_3069_ = l_Lean_mkAtom(v___x_3068_);
return v___x_3069_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__26(void){
_start:
{
lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3070_ = lean_obj_once(&l_Vector_lex___auto__1___closed__25, &l_Vector_lex___auto__1___closed__25_once, _init_l_Vector_lex___auto__1___closed__25);
v___x_3071_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3072_ = lean_array_push(v___x_3071_, v___x_3070_);
return v___x_3072_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__27(void){
_start:
{
lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; 
v___x_3073_ = lean_obj_once(&l_Vector_lex___auto__1___closed__16, &l_Vector_lex___auto__1___closed__16_once, _init_l_Vector_lex___auto__1___closed__16);
v___x_3074_ = lean_obj_once(&l_Vector_lex___auto__1___closed__26, &l_Vector_lex___auto__1___closed__26_once, _init_l_Vector_lex___auto__1___closed__26);
v___x_3075_ = lean_array_push(v___x_3074_, v___x_3073_);
return v___x_3075_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__28(void){
_start:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; 
v___x_3076_ = lean_obj_once(&l_Vector_lex___auto__1___closed__27, &l_Vector_lex___auto__1___closed__27_once, _init_l_Vector_lex___auto__1___closed__27);
v___x_3077_ = ((lean_object*)(l_Vector_lex___auto__1___closed__23));
v___x_3078_ = lean_box(2);
v___x_3079_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3079_, 0, v___x_3078_);
lean_ctor_set(v___x_3079_, 1, v___x_3077_);
lean_ctor_set(v___x_3079_, 2, v___x_3076_);
return v___x_3079_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__29(void){
_start:
{
lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; 
v___x_3080_ = lean_obj_once(&l_Vector_lex___auto__1___closed__28, &l_Vector_lex___auto__1___closed__28_once, _init_l_Vector_lex___auto__1___closed__28);
v___x_3081_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3082_ = lean_array_push(v___x_3081_, v___x_3080_);
return v___x_3082_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__31(void){
_start:
{
lean_object* v___x_3084_; lean_object* v___x_3085_; 
v___x_3084_ = ((lean_object*)(l_Vector_lex___auto__1___closed__30));
v___x_3085_ = l_Lean_mkAtom(v___x_3084_);
return v___x_3085_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__32(void){
_start:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3086_ = lean_obj_once(&l_Vector_lex___auto__1___closed__31, &l_Vector_lex___auto__1___closed__31_once, _init_l_Vector_lex___auto__1___closed__31);
v___x_3087_ = lean_obj_once(&l_Vector_lex___auto__1___closed__29, &l_Vector_lex___auto__1___closed__29_once, _init_l_Vector_lex___auto__1___closed__29);
v___x_3088_ = lean_array_push(v___x_3087_, v___x_3086_);
return v___x_3088_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__33(void){
_start:
{
lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; 
v___x_3089_ = lean_obj_once(&l_Vector_lex___auto__1___closed__28, &l_Vector_lex___auto__1___closed__28_once, _init_l_Vector_lex___auto__1___closed__28);
v___x_3090_ = lean_obj_once(&l_Vector_lex___auto__1___closed__32, &l_Vector_lex___auto__1___closed__32_once, _init_l_Vector_lex___auto__1___closed__32);
v___x_3091_ = lean_array_push(v___x_3090_, v___x_3089_);
return v___x_3091_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__34(void){
_start:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; 
v___x_3092_ = lean_obj_once(&l_Vector_lex___auto__1___closed__33, &l_Vector_lex___auto__1___closed__33_once, _init_l_Vector_lex___auto__1___closed__33);
v___x_3093_ = ((lean_object*)(l_Vector_lex___auto__1___closed__21));
v___x_3094_ = lean_box(2);
v___x_3095_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3095_, 0, v___x_3094_);
lean_ctor_set(v___x_3095_, 1, v___x_3093_);
lean_ctor_set(v___x_3095_, 2, v___x_3092_);
return v___x_3095_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__35(void){
_start:
{
lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; 
v___x_3096_ = lean_obj_once(&l_Vector_lex___auto__1___closed__34, &l_Vector_lex___auto__1___closed__34_once, _init_l_Vector_lex___auto__1___closed__34);
v___x_3097_ = lean_obj_once(&l_Vector_lex___auto__1___closed__19, &l_Vector_lex___auto__1___closed__19_once, _init_l_Vector_lex___auto__1___closed__19);
v___x_3098_ = lean_array_push(v___x_3097_, v___x_3096_);
return v___x_3098_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__36(void){
_start:
{
lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3099_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__22));
v___x_3100_ = l_Lean_mkAtom(v___x_3099_);
return v___x_3100_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__37(void){
_start:
{
lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; 
v___x_3101_ = lean_obj_once(&l_Vector_lex___auto__1___closed__36, &l_Vector_lex___auto__1___closed__36_once, _init_l_Vector_lex___auto__1___closed__36);
v___x_3102_ = lean_obj_once(&l_Vector_lex___auto__1___closed__35, &l_Vector_lex___auto__1___closed__35_once, _init_l_Vector_lex___auto__1___closed__35);
v___x_3103_ = lean_array_push(v___x_3102_, v___x_3101_);
return v___x_3103_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__38(void){
_start:
{
lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; 
v___x_3104_ = lean_obj_once(&l_Vector_lex___auto__1___closed__37, &l_Vector_lex___auto__1___closed__37_once, _init_l_Vector_lex___auto__1___closed__37);
v___x_3105_ = ((lean_object*)(l_Vector_lex___auto__1___closed__5));
v___x_3106_ = lean_box(2);
v___x_3107_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3107_, 0, v___x_3106_);
lean_ctor_set(v___x_3107_, 1, v___x_3105_);
lean_ctor_set(v___x_3107_, 2, v___x_3104_);
return v___x_3107_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__39(void){
_start:
{
lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; 
v___x_3108_ = lean_obj_once(&l_Vector_lex___auto__1___closed__38, &l_Vector_lex___auto__1___closed__38_once, _init_l_Vector_lex___auto__1___closed__38);
v___x_3109_ = lean_obj_once(&l_Vector_lex___auto__1___closed__3, &l_Vector_lex___auto__1___closed__3_once, _init_l_Vector_lex___auto__1___closed__3);
v___x_3110_ = lean_array_push(v___x_3109_, v___x_3108_);
return v___x_3110_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__40(void){
_start:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; 
v___x_3111_ = lean_obj_once(&l_Vector_lex___auto__1___closed__39, &l_Vector_lex___auto__1___closed__39_once, _init_l_Vector_lex___auto__1___closed__39);
v___x_3112_ = ((lean_object*)(l_Vector_lex___auto__1___closed__1));
v___x_3113_ = lean_box(2);
v___x_3114_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3114_, 0, v___x_3113_);
lean_ctor_set(v___x_3114_, 1, v___x_3112_);
lean_ctor_set(v___x_3114_, 2, v___x_3111_);
return v___x_3114_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__41(void){
_start:
{
lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; 
v___x_3115_ = lean_obj_once(&l_Vector_lex___auto__1___closed__40, &l_Vector_lex___auto__1___closed__40_once, _init_l_Vector_lex___auto__1___closed__40);
v___x_3116_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3117_ = lean_array_push(v___x_3116_, v___x_3115_);
return v___x_3117_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__42(void){
_start:
{
lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; 
v___x_3118_ = lean_obj_once(&l_Vector_lex___auto__1___closed__41, &l_Vector_lex___auto__1___closed__41_once, _init_l_Vector_lex___auto__1___closed__41);
v___x_3119_ = ((lean_object*)(l_Vector___aux__Init__Data__Vector__Basic______macroRules__Vector__term_x23v_x5b___x2c_x5d__1___closed__14));
v___x_3120_ = lean_box(2);
v___x_3121_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3121_, 0, v___x_3120_);
lean_ctor_set(v___x_3121_, 1, v___x_3119_);
lean_ctor_set(v___x_3121_, 2, v___x_3118_);
return v___x_3121_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__43(void){
_start:
{
lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; 
v___x_3122_ = lean_obj_once(&l_Vector_lex___auto__1___closed__42, &l_Vector_lex___auto__1___closed__42_once, _init_l_Vector_lex___auto__1___closed__42);
v___x_3123_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3124_ = lean_array_push(v___x_3123_, v___x_3122_);
return v___x_3124_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__44(void){
_start:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; 
v___x_3125_ = lean_obj_once(&l_Vector_lex___auto__1___closed__43, &l_Vector_lex___auto__1___closed__43_once, _init_l_Vector_lex___auto__1___closed__43);
v___x_3126_ = ((lean_object*)(l_Vector_set___auto__1___closed__5));
v___x_3127_ = lean_box(2);
v___x_3128_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3128_, 0, v___x_3127_);
lean_ctor_set(v___x_3128_, 1, v___x_3126_);
lean_ctor_set(v___x_3128_, 2, v___x_3125_);
return v___x_3128_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__45(void){
_start:
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3129_ = lean_obj_once(&l_Vector_lex___auto__1___closed__44, &l_Vector_lex___auto__1___closed__44_once, _init_l_Vector_lex___auto__1___closed__44);
v___x_3130_ = ((lean_object*)(l_Vector_set___auto__1___closed__3));
v___x_3131_ = lean_array_push(v___x_3130_, v___x_3129_);
return v___x_3131_;
}
}
static lean_object* _init_l_Vector_lex___auto__1___closed__46(void){
_start:
{
lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; 
v___x_3132_ = lean_obj_once(&l_Vector_lex___auto__1___closed__45, &l_Vector_lex___auto__1___closed__45_once, _init_l_Vector_lex___auto__1___closed__45);
v___x_3133_ = ((lean_object*)(l_Vector_set___auto__1___closed__2));
v___x_3134_ = lean_box(2);
v___x_3135_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3135_, 0, v___x_3134_);
lean_ctor_set(v___x_3135_, 1, v___x_3133_);
lean_ctor_set(v___x_3135_, 2, v___x_3132_);
return v___x_3135_;
}
}
static lean_object* _init_l_Vector_lex___auto__1(void){
_start:
{
lean_object* v___x_3136_; 
v___x_3136_ = lean_obj_once(&l_Vector_lex___auto__1___closed__46, &l_Vector_lex___auto__1___closed__46_once, _init_l_Vector_lex___auto__1___closed__46);
return v___x_3136_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(lean_object* v_n_3137_, lean_object* v_inst_3138_, lean_object* v_xs_3139_, lean_object* v_ys_3140_, lean_object* v_lt_3141_, lean_object* v_i_3142_){
_start:
{
uint8_t v___x_3143_; 
v___x_3143_ = lean_nat_dec_le(v_n_3137_, v_i_3142_);
if (v___x_3143_ == 0)
{
lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; uint8_t v___x_3147_; 
v___x_3144_ = lean_array_fget_borrowed(v_xs_3139_, v_i_3142_);
v___x_3145_ = lean_array_fget_borrowed(v_ys_3140_, v_i_3142_);
lean_inc_ref(v_lt_3141_);
lean_inc(v___x_3145_);
lean_inc(v___x_3144_);
v___x_3146_ = lean_apply_2(v_lt_3141_, v___x_3144_, v___x_3145_);
v___x_3147_ = lean_unbox(v___x_3146_);
if (v___x_3147_ == 0)
{
lean_object* v___x_3148_; uint8_t v___x_3149_; 
lean_inc_ref(v_inst_3138_);
lean_inc(v___x_3145_);
lean_inc(v___x_3144_);
v___x_3148_ = lean_apply_2(v_inst_3138_, v___x_3144_, v___x_3145_);
v___x_3149_ = lean_unbox(v___x_3148_);
if (v___x_3149_ == 0)
{
uint8_t v___x_3150_; 
lean_dec(v_i_3142_);
lean_dec_ref(v_lt_3141_);
lean_dec_ref(v_inst_3138_);
v___x_3150_ = lean_unbox(v___x_3148_);
return v___x_3150_;
}
else
{
lean_object* v___x_3151_; lean_object* v___x_3152_; 
v___x_3151_ = lean_unsigned_to_nat(1u);
v___x_3152_ = lean_nat_add(v_i_3142_, v___x_3151_);
lean_dec(v_i_3142_);
v_i_3142_ = v___x_3152_;
goto _start;
}
}
else
{
uint8_t v___x_3154_; 
lean_dec(v_i_3142_);
lean_dec_ref(v_lt_3141_);
lean_dec_ref(v_inst_3138_);
v___x_3154_ = lean_unbox(v___x_3146_);
return v___x_3154_;
}
}
else
{
uint8_t v___x_3155_; 
lean_dec(v_i_3142_);
lean_dec_ref(v_lt_3141_);
lean_dec_ref(v_inst_3138_);
v___x_3155_ = 0;
return v___x_3155_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg___boxed(lean_object* v_n_3156_, lean_object* v_inst_3157_, lean_object* v_xs_3158_, lean_object* v_ys_3159_, lean_object* v_lt_3160_, lean_object* v_i_3161_){
_start:
{
uint8_t v_res_3162_; lean_object* v_r_3163_; 
v_res_3162_ = l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(v_n_3156_, v_inst_3157_, v_xs_3158_, v_ys_3159_, v_lt_3160_, v_i_3161_);
lean_dec_ref(v_ys_3159_);
lean_dec_ref(v_xs_3158_);
lean_dec(v_n_3156_);
v_r_3163_ = lean_box(v_res_3162_);
return v_r_3163_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Vector_Basic_0__Vector_lex_go(lean_object* v_00_u03b1_3164_, lean_object* v_n_3165_, lean_object* v_inst_3166_, lean_object* v_xs_3167_, lean_object* v_ys_3168_, lean_object* v_lt_3169_, lean_object* v_i_3170_){
_start:
{
uint8_t v___x_3171_; 
v___x_3171_ = l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(v_n_3165_, v_inst_3166_, v_xs_3167_, v_ys_3168_, v_lt_3169_, v_i_3170_);
return v___x_3171_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_lex_go___boxed(lean_object* v_00_u03b1_3172_, lean_object* v_n_3173_, lean_object* v_inst_3174_, lean_object* v_xs_3175_, lean_object* v_ys_3176_, lean_object* v_lt_3177_, lean_object* v_i_3178_){
_start:
{
uint8_t v_res_3179_; lean_object* v_r_3180_; 
v_res_3179_ = l___private_Init_Data_Vector_Basic_0__Vector_lex_go(v_00_u03b1_3172_, v_n_3173_, v_inst_3174_, v_xs_3175_, v_ys_3176_, v_lt_3177_, v_i_3178_);
lean_dec_ref(v_ys_3176_);
lean_dec_ref(v_xs_3175_);
lean_dec(v_n_3173_);
v_r_3180_ = lean_box(v_res_3179_);
return v_r_3180_;
}
}
LEAN_EXPORT uint8_t l_Vector_lex___redArg(lean_object* v_n_3181_, lean_object* v_inst_3182_, lean_object* v_xs_3183_, lean_object* v_ys_3184_, lean_object* v_lt_3185_){
_start:
{
lean_object* v___x_3186_; uint8_t v___x_3187_; 
v___x_3186_ = lean_unsigned_to_nat(0u);
v___x_3187_ = l___private_Init_Data_Vector_Basic_0__Vector_lex_go___redArg(v_n_3181_, v_inst_3182_, v_xs_3183_, v_ys_3184_, v_lt_3185_, v___x_3186_);
return v___x_3187_;
}
}
LEAN_EXPORT lean_object* l_Vector_lex___redArg___boxed(lean_object* v_n_3188_, lean_object* v_inst_3189_, lean_object* v_xs_3190_, lean_object* v_ys_3191_, lean_object* v_lt_3192_){
_start:
{
uint8_t v_res_3193_; lean_object* v_r_3194_; 
v_res_3193_ = l_Vector_lex___redArg(v_n_3188_, v_inst_3189_, v_xs_3190_, v_ys_3191_, v_lt_3192_);
lean_dec_ref(v_ys_3191_);
lean_dec_ref(v_xs_3190_);
lean_dec(v_n_3188_);
v_r_3194_ = lean_box(v_res_3193_);
return v_r_3194_;
}
}
LEAN_EXPORT uint8_t l_Vector_lex(lean_object* v_00_u03b1_3195_, lean_object* v_n_3196_, lean_object* v_inst_3197_, lean_object* v_xs_3198_, lean_object* v_ys_3199_, lean_object* v_lt_3200_){
_start:
{
uint8_t v___x_3201_; 
v___x_3201_ = l_Vector_lex___redArg(v_n_3196_, v_inst_3197_, v_xs_3198_, v_ys_3199_, v_lt_3200_);
return v___x_3201_;
}
}
LEAN_EXPORT lean_object* l_Vector_lex___boxed(lean_object* v_00_u03b1_3202_, lean_object* v_n_3203_, lean_object* v_inst_3204_, lean_object* v_xs_3205_, lean_object* v_ys_3206_, lean_object* v_lt_3207_){
_start:
{
uint8_t v_res_3208_; lean_object* v_r_3209_; 
v_res_3208_ = l_Vector_lex(v_00_u03b1_3202_, v_n_3203_, v_inst_3204_, v_xs_3205_, v_ys_3206_, v_lt_3207_);
lean_dec_ref(v_ys_3206_);
lean_dec_ref(v_xs_3205_);
lean_dec(v_n_3203_);
v_r_3209_ = lean_box(v_res_3208_);
return v_r_3209_;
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
