// Lean compiler output
// Module: Lean.Parser.Types
// Imports: public import Lean.Data.Trie public import Lean.DocString.Extension import Init.Data.String.OrderInstances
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
uint8_t l_Lean_Syntax_structEq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_prev(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t l_String_instHashableRaw_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_instDecidableEqRaw___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_decEq___boxed(lean_object*, lean_object*);
lean_object* l_List_eraseRepsBy___redArg(lean_object*, lean_object*);
lean_object* l_String_decidableLT___boxed(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_mk(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedFileMap_default;
uint8_t l_Array_isEqvAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Lean_mkErrorStringWithPos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkAtom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Parser_getNext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_getNext___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_maxPrec;
LEAN_EXPORT lean_object* l_Lean_Parser_argPrec;
LEAN_EXPORT lean_object* l_Lean_Parser_leadPrec;
LEAN_EXPORT lean_object* l_Lean_Parser_minPrec;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxNodeKindSet_insert(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__0 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__0_value;
static const lean_string_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__1 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__1_value;
static const lean_string_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__2 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__2_value;
static const lean_string_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__3 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__3_value;
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4_value_aux_0),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4_value_aux_1),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4_value_aux_2),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4_value;
static const lean_array_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5_value;
static const lean_string_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__6 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__6_value;
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7_value_aux_0),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7_value_aux_1),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7_value_aux_2),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7_value;
static const lean_string_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__8 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__8_value;
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__9 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__9_value;
static const lean_string_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__10 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__10_value;
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11_value_aux_0),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11_value_aux_1),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11_value_aux_2),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__10_value),LEAN_SCALAR_PTR_LITERAL(50, 13, 241, 145, 67, 153, 105, 177)}};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11_value;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__12;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__13;
static const lean_string_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__14 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__14_value;
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15_value_aux_0),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15_value_aux_1),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15_value_aux_2),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15_value;
static const lean_ctor_object l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__9_value),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5_value)}};
static const lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__16 = (const lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__16_value;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__17;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__18;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__19;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__20;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__21;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__22;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__23;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__24;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__25;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__26;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__27;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__28;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__29;
static lean_once_cell_t l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30;
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_endPos__valid___autoParam;
static const lean_string_object l_Lean_Parser_instInhabitedInputContext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Parser_instInhabitedInputContext___closed__0 = (const lean_object*)&l_Lean_Parser_instInhabitedInputContext___closed__0_value;
static lean_once_cell_t l_Lean_Parser_instInhabitedInputContext___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instInhabitedInputContext___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedInputContext;
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_mk___auto__1;
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_mk___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_mk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_input(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_input___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_InputContext_atEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_atEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Parser_InputContext_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Parser_InputContext_get_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_get_x27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Parser_InputContext_get_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_get_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next_x27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_extract(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_extract___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_substring(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_substring___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Parser_InputContext_getNext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_getNext___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_prev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_prev___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___closed__0 = (const lean_object*)&l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqCacheableParserContext_unsafe__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_instBEqCacheableParserContext___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instBEqCacheableParserContext___lam__0___closed__0;
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqCacheableParserContext___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqCacheableParserContext___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instBEqCacheableParserContext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instBEqCacheableParserContext___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___closed__0_value)} };
static const lean_object* l_Lean_Parser_instBEqCacheableParserContext___closed__0 = (const lean_object*)&l_Lean_Parser_instBEqCacheableParserContext___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instBEqCacheableParserContext = (const lean_object*)&l_Lean_Parser_instBEqCacheableParserContext___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeParserContextInputContext___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeParserContextInputContext___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_instCoeParserContextInputContext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instCoeParserContextInputContext___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instCoeParserContextInputContext___closed__0 = (const lean_object*)&l_Lean_Parser_instCoeParserContextInputContext___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instCoeParserContextInputContext = (const lean_object*)&l_Lean_Parser_instCoeParserContextInputContext___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_setEndPos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_setEndPos(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Parser_instInhabitedError_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_instInhabitedInputContext___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_instInhabitedError_default___closed__0 = (const lean_object*)&l_Lean_Parser_instInhabitedError_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedError_default = (const lean_object*)&l_Lean_Parser_instInhabitedError_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedError = (const lean_object*)&l_Lean_Parser_instInhabitedError_default___closed__0_value;
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Parser_instBEqError_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Parser_instBEqError_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqError_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqError_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instBEqError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instBEqError_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instBEqError___closed__0 = (const lean_object*)&l_Lean_Parser_instBEqError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instBEqError = (const lean_object*)&l_Lean_Parser_instBEqError___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " or "};
static const lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__0 = (const lean_object*)&l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__1 = (const lean_object*)&l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString(lean_object*);
LEAN_EXPORT lean_object* l_List_eraseReps___at___00Lean_Parser_Error_toString_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_Error_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "; "};
static const lean_object* l_Lean_Parser_Error_toString___closed__0 = (const lean_object*)&l_Lean_Parser_Error_toString___closed__0_value;
static const lean_string_object l_Lean_Parser_Error_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "expected "};
static const lean_object* l_Lean_Parser_Error_toString___closed__1 = (const lean_object*)&l_Lean_Parser_Error_toString___closed__1_value;
static const lean_closure_object l_Lean_Parser_Error_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decidableLT___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_Error_toString___closed__2 = (const lean_object*)&l_Lean_Parser_Error_toString___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_Error_toString(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_Error_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_Error_toString, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_Error_instToString___closed__0 = (const lean_object*)&l_Lean_Parser_Error_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_Error_instToString = (const lean_object*)&l_Lean_Parser_Error_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_Error_merge(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqParserCacheKey_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqParserCacheKey_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instBEqParserCacheKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instBEqParserCacheKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instBEqParserCacheKey___closed__0 = (const lean_object*)&l_Lean_Parser_instBEqParserCacheKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instBEqParserCacheKey = (const lean_object*)&l_Lean_Parser_instBEqParserCacheKey___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Parser_instHashableParserCacheKey___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instHashableParserCacheKey___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_instHashableParserCacheKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instHashableParserCacheKey___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instHashableParserCacheKey___closed__0 = (const lean_object*)&l_Lean_Parser_instHashableParserCacheKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instHashableParserCacheKey = (const lean_object*)&l_Lean_Parser_instHashableParserCacheKey___closed__0_value;
static lean_once_cell_t l_Lean_Parser_initCacheForInput___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_initCacheForInput___closed__0;
static lean_once_cell_t l_Lean_Parser_initCacheForInput___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_initCacheForInput___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_initCacheForInput(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_initCacheForInput___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_toSubarray(lean_object*);
static const lean_array_object l_Lean_Parser_SyntaxStack_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_SyntaxStack_empty___closed__0 = (const lean_object*)&l_Lean_Parser_SyntaxStack_empty___closed__0_value;
static const lean_ctor_object l_Lean_Parser_SyntaxStack_empty___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_SyntaxStack_empty___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_SyntaxStack_empty___closed__1 = (const lean_object*)&l_Lean_Parser_SyntaxStack_empty___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_SyntaxStack_empty = (const lean_object*)&l_Lean_Parser_SyntaxStack_empty___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_size(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_size___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_SyntaxStack_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_isEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_shrink(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_shrink___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_push(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_pop(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_SyntaxStack_back_spec__0(lean_object*);
static const lean_string_object l_Lean_Parser_SyntaxStack_back___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Parser.Types"};
static const lean_object* l_Lean_Parser_SyntaxStack_back___closed__0 = (const lean_object*)&l_Lean_Parser_SyntaxStack_back___closed__0_value;
static const lean_string_object l_Lean_Parser_SyntaxStack_back___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Parser.SyntaxStack.back"};
static const lean_object* l_Lean_Parser_SyntaxStack_back___closed__1 = (const lean_object*)&l_Lean_Parser_SyntaxStack_back___closed__1_value;
static const lean_string_object l_Lean_Parser_SyntaxStack_back___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "SyntaxStack.back: element is inaccessible"};
static const lean_object* l_Lean_Parser_SyntaxStack_back___closed__2 = (const lean_object*)&l_Lean_Parser_SyntaxStack_back___closed__2_value;
static lean_once_cell_t l_Lean_Parser_SyntaxStack_back___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_SyntaxStack_back___closed__3;
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_back(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_back___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_SyntaxStack_get_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Parser.SyntaxStack.get!"};
static const lean_object* l_Lean_Parser_SyntaxStack_get_x21___closed__0 = (const lean_object*)&l_Lean_Parser_SyntaxStack_get_x21___closed__0_value;
static const lean_string_object l_Lean_Parser_SyntaxStack_get_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "SyntaxStack.get!: element is inaccessible"};
static const lean_object* l_Lean_Parser_SyntaxStack_get_x21___closed__1 = (const lean_object*)&l_Lean_Parser_SyntaxStack_get_x21___closed__1_value;
static lean_once_cell_t l_Lean_Parser_SyntaxStack_get_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_SyntaxStack_get_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_get_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_get_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_extract(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_extract___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___private__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___private__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___closed__0 = (const lean_object*)&l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax = (const lean_object*)&l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Parser_ParserState_hasError(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_hasError___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_stackSize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_stackSize___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_restore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_restore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setCache(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_pushSyntax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_popSyntax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_shrinkStack(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_shrinkStack___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkNode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkNode___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkTrailingNode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkTrailingNode___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Parser_ParserState_allErrors___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_ParserState_allErrors___closed__0 = (const lean_object*)&l_Lean_Parser_ParserState_allErrors___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_allErrors(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedError(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedError___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_ParserState_mkEOIError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unexpected end of input"};
static const lean_object* l_Lean_Parser_ParserState_mkEOIError___closed__0 = (const lean_object*)&l_Lean_Parser_ParserState_mkEOIError___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkEOIError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorsAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorsAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_ParserState_mkUnexpectedTokenErrors_spec__0(lean_object*);
static const lean_string_object l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__0 = (const lean_object*)&l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__0_value;
static const lean_string_object l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__1 = (const lean_object*)&l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__1_value;
static const lean_string_object l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__2 = (const lean_object*)&l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__2_value;
static lean_once_cell_t l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenError(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedErrorAt(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_toErrorMsg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserFn___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserFn___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instInhabitedParserFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instInhabitedParserFn___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instInhabitedParserFn___closed__0 = (const lean_object*)&l_Lean_Parser_instInhabitedParserFn___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedParserFn = (const lean_object*)&l_Lean_Parser_instInhabitedParserFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_epsilon_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_epsilon_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_unknown_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_unknown_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_tokens_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_tokens_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_optTokens_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_optTokens_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedFirstTokens_default;
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedFirstTokens;
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_seq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toOptional(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_merge(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__0 = (const lean_object*)&l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__0_value;
static const lean_string_object l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__1 = (const lean_object*)&l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__1_value;
static const lean_string_object l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__2 = (const lean_object*)&l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_FirstTokens_toStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "epsilon"};
static const lean_object* l_Lean_Parser_FirstTokens_toStr___closed__0 = (const lean_object*)&l_Lean_Parser_FirstTokens_toStr___closed__0_value;
static const lean_string_object l_Lean_Parser_FirstTokens_toStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "unknown"};
static const lean_object* l_Lean_Parser_FirstTokens_toStr___closed__1 = (const lean_object*)&l_Lean_Parser_FirstTokens_toStr___closed__1_value;
static const lean_string_object l_Lean_Parser_FirstTokens_toStr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l_Lean_Parser_FirstTokens_toStr___closed__2 = (const lean_object*)&l_Lean_Parser_FirstTokens_toStr___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toStr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toStr___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_FirstTokens_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_FirstTokens_toStr___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_FirstTokens_instToString___closed__0 = (const lean_object*)&l_Lean_Parser_FirstTokens_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_FirstTokens_instToString = (const lean_object*)&l_Lean_Parser_FirstTokens_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_instInhabitedParserInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instInhabitedParserInfo_default___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instInhabitedParserInfo_default___closed__0 = (const lean_object*)&l_Lean_Parser_instInhabitedParserInfo_default___closed__0_value;
static const lean_closure_object l_Lean_Parser_instInhabitedParserInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instInhabitedParserInfo_default___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instInhabitedParserInfo_default___closed__1 = (const lean_object*)&l_Lean_Parser_instInhabitedParserInfo_default___closed__1_value;
static const lean_ctor_object l_Lean_Parser_instInhabitedParserInfo_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_instInhabitedParserInfo_default___closed__0_value),((lean_object*)&l_Lean_Parser_instInhabitedParserInfo_default___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Parser_instInhabitedParserInfo_default___closed__2 = (const lean_object*)&l_Lean_Parser_instInhabitedParserInfo_default___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedParserInfo_default = (const lean_object*)&l_Lean_Parser_instInhabitedParserInfo_default___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedParserInfo = (const lean_object*)&l_Lean_Parser_instInhabitedParserInfo_default___closed__2_value;
static const lean_ctor_object l_Lean_Parser_instInhabitedParser_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_instInhabitedParserInfo_default___closed__2_value),((lean_object*)&l_Lean_Parser_instInhabitedParserFn___closed__0_value)}};
static const lean_object* l_Lean_Parser_instInhabitedParser_default___closed__0 = (const lean_object*)&l_Lean_Parser_instInhabitedParser_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedParser_default = (const lean_object*)&l_Lean_Parser_instInhabitedParser_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedParser = (const lean_object*)&l_Lean_Parser_instInhabitedParser_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_withFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_adaptCacheableContextFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_adaptCacheableContext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withStackDrop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCacheFn___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCacheFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCache(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_adaptUncacheableContextFn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_adaptUncacheableContextFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withCacheFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withCache(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "withCache"};
static const lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 241, 193, 7, 69, 147, 159, 180)}};
static const lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 541, .m_capacity = 541, .m_length = 540, .m_data = "Run `p` and record result in parser cache for any further invocation with this `parserName`, parser context, and parser state.\n`p` cannot access syntax stack elements pushed before the invocation in order to make caching independent of parser history.\nAs this excludes trailing parsers from being cached, we also reset `lhsPrec`, which is not read but set by leading parsers, to 0\nin order to increase cache hits. Finally, `errorMsg` is also reset to `none` as a leading parser should not be called in the first\nplace if there was an error."};
static const lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___boxed(lean_object*);
static const lean_array_object l_Lean_Parser_ParserFn_run___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_ParserFn_run___closed__0 = (const lean_object*)&l_Lean_Parser_ParserFn_run___closed__0_value;
static const lean_ctor_object l_Lean_Parser_ParserFn_run___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_ParserFn_run___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Parser_ParserFn_run___closed__1 = (const lean_object*)&l_Lean_Parser_ParserFn_run___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserFn_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkAtom(lean_object* v_info_1_, lean_object* v_val_2_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3_, 0, v_info_1_);
lean_ctor_set(v___x_3_, 1, v_val_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdent(lean_object* v_info_4_, lean_object* v_rawVal_5_, lean_object* v_val_6_){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = lean_box(0);
v___x_8_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_8_, 0, v_info_4_);
lean_ctor_set(v___x_8_, 1, v_rawVal_5_);
lean_ctor_set(v___x_8_, 2, v_val_6_);
lean_ctor_set(v___x_8_, 3, v___x_7_);
return v___x_8_;
}
}
LEAN_EXPORT uint32_t l_Lean_Parser_getNext(lean_object* v_input_9_, lean_object* v_pos_10_){
_start:
{
lean_object* v___x_11_; uint32_t v___x_12_; 
v___x_11_ = lean_string_utf8_next(v_input_9_, v_pos_10_);
v___x_12_ = lean_string_utf8_get(v_input_9_, v___x_11_);
lean_dec(v___x_11_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_getNext___boxed(lean_object* v_input_13_, lean_object* v_pos_14_){
_start:
{
uint32_t v_res_15_; lean_object* v_r_16_; 
v_res_15_ = l_Lean_Parser_getNext(v_input_13_, v_pos_14_);
lean_dec(v_pos_14_);
lean_dec_ref(v_input_13_);
v_r_16_ = lean_box_uint32(v_res_15_);
return v_r_16_;
}
}
static lean_object* _init_l_Lean_Parser_maxPrec(void){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = lean_unsigned_to_nat(1024u);
return v___x_17_;
}
}
static lean_object* _init_l_Lean_Parser_argPrec(void){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = lean_unsigned_to_nat(1023u);
return v___x_18_;
}
}
static lean_object* _init_l_Lean_Parser_leadPrec(void){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = lean_unsigned_to_nat(1022u);
return v___x_19_;
}
}
static lean_object* _init_l_Lean_Parser_minPrec(void){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_unsigned_to_nat(10u);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_21_, lean_object* v_x_22_, lean_object* v_x_23_, lean_object* v_x_24_){
_start:
{
lean_object* v_ks_25_; lean_object* v_vs_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_50_; 
v_ks_25_ = lean_ctor_get(v_x_21_, 0);
v_vs_26_ = lean_ctor_get(v_x_21_, 1);
v_isSharedCheck_50_ = !lean_is_exclusive(v_x_21_);
if (v_isSharedCheck_50_ == 0)
{
v___x_28_ = v_x_21_;
v_isShared_29_ = v_isSharedCheck_50_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_vs_26_);
lean_inc(v_ks_25_);
lean_dec(v_x_21_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_50_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
lean_object* v___x_30_; uint8_t v___x_31_; 
v___x_30_ = lean_array_get_size(v_ks_25_);
v___x_31_ = lean_nat_dec_lt(v_x_22_, v___x_30_);
if (v___x_31_ == 0)
{
lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_35_; 
lean_dec(v_x_22_);
v___x_32_ = lean_array_push(v_ks_25_, v_x_23_);
v___x_33_ = lean_array_push(v_vs_26_, v_x_24_);
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 1, v___x_33_);
lean_ctor_set(v___x_28_, 0, v___x_32_);
v___x_35_ = v___x_28_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v___x_32_);
lean_ctor_set(v_reuseFailAlloc_36_, 1, v___x_33_);
v___x_35_ = v_reuseFailAlloc_36_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
return v___x_35_;
}
}
else
{
lean_object* v_k_x27_37_; uint8_t v___x_38_; 
v_k_x27_37_ = lean_array_fget_borrowed(v_ks_25_, v_x_22_);
v___x_38_ = lean_name_eq(v_x_23_, v_k_x27_37_);
if (v___x_38_ == 0)
{
lean_object* v___x_40_; 
if (v_isShared_29_ == 0)
{
v___x_40_ = v___x_28_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v_ks_25_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_vs_26_);
v___x_40_ = v_reuseFailAlloc_44_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = lean_unsigned_to_nat(1u);
v___x_42_ = lean_nat_add(v_x_22_, v___x_41_);
lean_dec(v_x_22_);
v_x_21_ = v___x_40_;
v_x_22_ = v___x_42_;
goto _start;
}
}
else
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_48_; 
v___x_45_ = lean_array_fset(v_ks_25_, v_x_22_, v_x_23_);
v___x_46_ = lean_array_fset(v_vs_26_, v_x_22_, v_x_24_);
lean_dec(v_x_22_);
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 1, v___x_46_);
lean_ctor_set(v___x_28_, 0, v___x_45_);
v___x_48_ = v___x_28_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v___x_45_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v___x_46_);
v___x_48_ = v_reuseFailAlloc_49_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
return v___x_48_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1___redArg(lean_object* v_n_51_, lean_object* v_k_52_, lean_object* v_v_53_){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_unsigned_to_nat(0u);
v___x_55_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1_spec__2___redArg(v_n_51_, v___x_54_, v_k_52_, v_v_53_);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg(lean_object* v_x_57_, size_t v_x_58_, size_t v_x_59_, lean_object* v_x_60_, lean_object* v_x_61_){
_start:
{
if (lean_ptr_tag(v_x_57_) == 0)
{
lean_object* v_es_62_; size_t v___x_63_; size_t v___x_64_; lean_object* v_j_65_; lean_object* v___x_66_; uint8_t v___x_67_; 
v_es_62_ = lean_ctor_get(v_x_57_, 0);
v___x_63_ = ((size_t)31ULL);
v___x_64_ = lean_usize_land(v_x_58_, v___x_63_);
v_j_65_ = lean_usize_to_nat(v___x_64_);
v___x_66_ = lean_array_get_size(v_es_62_);
v___x_67_ = lean_nat_dec_lt(v_j_65_, v___x_66_);
if (v___x_67_ == 0)
{
lean_dec(v_j_65_);
lean_dec(v_x_61_);
lean_dec(v_x_60_);
return v_x_57_;
}
else
{
lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_107_; 
lean_inc_ref(v_es_62_);
v_isSharedCheck_107_ = !lean_is_exclusive(v_x_57_);
if (v_isSharedCheck_107_ == 0)
{
lean_object* v_unused_108_; 
v_unused_108_ = lean_ctor_get(v_x_57_, 0);
lean_dec(v_unused_108_);
v___x_69_ = v_x_57_;
v_isShared_70_ = v_isSharedCheck_107_;
goto v_resetjp_68_;
}
else
{
lean_dec(v_x_57_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_107_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
lean_object* v_xs_71_; lean_object* v_v_72_; lean_object* v___x_73_; lean_object* v_xs_x27_74_; lean_object* v___y_76_; 
v_xs_71_ = lean_ensure_exclusive_array(v_es_62_);
v_v_72_ = lean_array_fget_borrowed(v_xs_71_, v_j_65_);
v___x_73_ = lean_box(0);
v_xs_x27_74_ = lean_array_fset_exclusive_no_dec(v_xs_71_, v_j_65_, v___x_73_);
switch(lean_obj_tag(v_v_72_))
{
case 0:
{
lean_object* v_key_81_; lean_object* v_val_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_92_; 
v_key_81_ = lean_ctor_get(v_v_72_, 0);
v_val_82_ = lean_ctor_get(v_v_72_, 1);
v_isSharedCheck_92_ = !lean_is_exclusive(v_v_72_);
if (v_isSharedCheck_92_ == 0)
{
v___x_84_ = v_v_72_;
v_isShared_85_ = v_isSharedCheck_92_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_val_82_);
lean_inc(v_key_81_);
lean_dec(v_v_72_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_92_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
uint8_t v___x_86_; 
v___x_86_ = lean_name_eq(v_x_60_, v_key_81_);
if (v___x_86_ == 0)
{
lean_object* v___x_87_; lean_object* v___x_88_; 
lean_del_object(v___x_84_);
v___x_87_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_81_, v_val_82_, v_x_60_, v_x_61_);
v___x_88_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
v___y_76_ = v___x_88_;
goto v___jp_75_;
}
else
{
lean_object* v___x_90_; 
lean_dec(v_val_82_);
lean_dec(v_key_81_);
if (v_isShared_85_ == 0)
{
lean_ctor_set(v___x_84_, 1, v_x_61_);
lean_ctor_set(v___x_84_, 0, v_x_60_);
v___x_90_ = v___x_84_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v_x_60_);
lean_ctor_set(v_reuseFailAlloc_91_, 1, v_x_61_);
v___x_90_ = v_reuseFailAlloc_91_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
v___y_76_ = v___x_90_;
goto v___jp_75_;
}
}
}
}
case 1:
{
lean_object* v_node_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_105_; 
v_node_93_ = lean_ctor_get(v_v_72_, 0);
v_isSharedCheck_105_ = !lean_is_exclusive(v_v_72_);
if (v_isSharedCheck_105_ == 0)
{
v___x_95_ = v_v_72_;
v_isShared_96_ = v_isSharedCheck_105_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_node_93_);
lean_dec(v_v_72_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_105_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
size_t v___x_97_; size_t v___x_98_; size_t v___x_99_; size_t v___x_100_; lean_object* v___x_101_; lean_object* v___x_103_; 
v___x_97_ = ((size_t)5ULL);
v___x_98_ = lean_usize_shift_right(v_x_58_, v___x_97_);
v___x_99_ = ((size_t)1ULL);
v___x_100_ = lean_usize_add(v_x_59_, v___x_99_);
v___x_101_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg(v_node_93_, v___x_98_, v___x_100_, v_x_60_, v_x_61_);
if (v_isShared_96_ == 0)
{
lean_ctor_set(v___x_95_, 0, v___x_101_);
v___x_103_ = v___x_95_;
goto v_reusejp_102_;
}
else
{
lean_object* v_reuseFailAlloc_104_; 
v_reuseFailAlloc_104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_104_, 0, v___x_101_);
v___x_103_ = v_reuseFailAlloc_104_;
goto v_reusejp_102_;
}
v_reusejp_102_:
{
v___y_76_ = v___x_103_;
goto v___jp_75_;
}
}
}
case 2:
{
lean_object* v___x_106_; 
v___x_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_106_, 0, v_x_60_);
lean_ctor_set(v___x_106_, 1, v_x_61_);
v___y_76_ = v___x_106_;
goto v___jp_75_;
}
default: LEAN_UNREACHABLE();
}
v___jp_75_:
{
lean_object* v___x_77_; lean_object* v___x_79_; 
v___x_77_ = lean_array_fset(v_xs_x27_74_, v_j_65_, v___y_76_);
lean_dec(v_j_65_);
if (v_isShared_70_ == 0)
{
lean_ctor_set(v___x_69_, 0, v___x_77_);
v___x_79_ = v___x_69_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v___x_77_);
v___x_79_ = v_reuseFailAlloc_80_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
return v___x_79_;
}
}
}
}
}
else
{
lean_object* v_ks_109_; lean_object* v_vs_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_128_; 
v_ks_109_ = lean_ctor_get(v_x_57_, 0);
v_vs_110_ = lean_ctor_get(v_x_57_, 1);
v_isSharedCheck_128_ = !lean_is_exclusive(v_x_57_);
if (v_isSharedCheck_128_ == 0)
{
v___x_112_ = v_x_57_;
v_isShared_113_ = v_isSharedCheck_128_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_vs_110_);
lean_inc(v_ks_109_);
lean_dec(v_x_57_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_128_;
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
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v_ks_109_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v_vs_110_);
v___x_115_ = v_reuseFailAlloc_127_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
lean_object* v_newNode_116_; size_t v___x_117_; uint8_t v___x_118_; 
v_newNode_116_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1___redArg(v___x_115_, v_x_60_, v_x_61_);
v___x_117_ = ((size_t)7ULL);
v___x_118_ = lean_usize_dec_le(v___x_117_, v_x_59_);
if (v___x_118_ == 0)
{
lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_119_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_116_);
v___x_120_ = lean_unsigned_to_nat(4u);
v___x_121_ = lean_nat_dec_lt(v___x_119_, v___x_120_);
lean_dec(v___x_119_);
if (v___x_121_ == 0)
{
lean_object* v_ks_122_; lean_object* v_vs_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v_ks_122_ = lean_ctor_get(v_newNode_116_, 0);
lean_inc_ref(v_ks_122_);
v_vs_123_ = lean_ctor_get(v_newNode_116_, 1);
lean_inc_ref(v_vs_123_);
lean_dec_ref(v_newNode_116_);
v___x_124_ = lean_unsigned_to_nat(0u);
v___x_125_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg___closed__0);
v___x_126_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___redArg(v_x_59_, v_ks_122_, v_vs_123_, v___x_124_, v___x_125_);
lean_dec_ref(v_vs_123_);
lean_dec_ref(v_ks_122_);
return v___x_126_;
}
else
{
return v_newNode_116_;
}
}
else
{
return v_newNode_116_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___redArg(size_t v_depth_129_, lean_object* v_keys_130_, lean_object* v_vals_131_, lean_object* v_i_132_, lean_object* v_entries_133_){
_start:
{
lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_134_ = lean_array_get_size(v_keys_130_);
v___x_135_ = lean_nat_dec_lt(v_i_132_, v___x_134_);
if (v___x_135_ == 0)
{
lean_dec(v_i_132_);
return v_entries_133_;
}
else
{
lean_object* v_k_136_; lean_object* v_v_137_; uint64_t v___y_139_; 
v_k_136_ = lean_array_fget_borrowed(v_keys_130_, v_i_132_);
v_v_137_ = lean_array_fget_borrowed(v_vals_131_, v_i_132_);
if (lean_obj_tag(v_k_136_) == 0)
{
uint64_t v___x_150_; 
v___x_150_ = 1723ULL;
v___y_139_ = v___x_150_;
goto v___jp_138_;
}
else
{
uint64_t v_hash_151_; 
v_hash_151_ = lean_ctor_get_uint64(v_k_136_, sizeof(void*)*2);
v___y_139_ = v_hash_151_;
goto v___jp_138_;
}
v___jp_138_:
{
size_t v_h_140_; size_t v___x_141_; lean_object* v___x_142_; size_t v___x_143_; size_t v___x_144_; size_t v___x_145_; size_t v_h_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v_h_140_ = lean_uint64_to_usize(v___y_139_);
v___x_141_ = ((size_t)5ULL);
v___x_142_ = lean_unsigned_to_nat(1u);
v___x_143_ = ((size_t)1ULL);
v___x_144_ = lean_usize_sub(v_depth_129_, v___x_143_);
v___x_145_ = lean_usize_mul(v___x_141_, v___x_144_);
v_h_146_ = lean_usize_shift_right(v_h_140_, v___x_145_);
v___x_147_ = lean_nat_add(v_i_132_, v___x_142_);
lean_dec(v_i_132_);
lean_inc(v_v_137_);
lean_inc(v_k_136_);
v___x_148_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg(v_entries_133_, v_h_146_, v_depth_129_, v_k_136_, v_v_137_);
v_i_132_ = v___x_147_;
v_entries_133_ = v___x_148_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_152_, lean_object* v_keys_153_, lean_object* v_vals_154_, lean_object* v_i_155_, lean_object* v_entries_156_){
_start:
{
size_t v_depth_boxed_157_; lean_object* v_res_158_; 
v_depth_boxed_157_ = lean_unbox_usize(v_depth_152_);
lean_dec(v_depth_152_);
v_res_158_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___redArg(v_depth_boxed_157_, v_keys_153_, v_vals_154_, v_i_155_, v_entries_156_);
lean_dec_ref(v_vals_154_);
lean_dec_ref(v_keys_153_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg___boxed(lean_object* v_x_159_, lean_object* v_x_160_, lean_object* v_x_161_, lean_object* v_x_162_, lean_object* v_x_163_){
_start:
{
size_t v_x_358__boxed_164_; size_t v_x_359__boxed_165_; lean_object* v_res_166_; 
v_x_358__boxed_164_ = lean_unbox_usize(v_x_160_);
lean_dec(v_x_160_);
v_x_359__boxed_165_ = lean_unbox_usize(v_x_161_);
lean_dec(v_x_161_);
v_res_166_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg(v_x_159_, v_x_358__boxed_164_, v_x_359__boxed_165_, v_x_162_, v_x_163_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0___redArg(lean_object* v_x_167_, lean_object* v_x_168_, lean_object* v_x_169_){
_start:
{
uint64_t v___y_171_; 
if (lean_obj_tag(v_x_168_) == 0)
{
uint64_t v___x_175_; 
v___x_175_ = 1723ULL;
v___y_171_ = v___x_175_;
goto v___jp_170_;
}
else
{
uint64_t v_hash_176_; 
v_hash_176_ = lean_ctor_get_uint64(v_x_168_, sizeof(void*)*2);
v___y_171_ = v_hash_176_;
goto v___jp_170_;
}
v___jp_170_:
{
size_t v___x_172_; size_t v___x_173_; lean_object* v___x_174_; 
v___x_172_ = lean_uint64_to_usize(v___y_171_);
v___x_173_ = ((size_t)1ULL);
v___x_174_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg(v_x_167_, v___x_172_, v___x_173_, v_x_168_, v_x_169_);
return v___x_174_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxNodeKindSet_insert(lean_object* v_s_177_, lean_object* v_k_178_){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_179_ = lean_box(0);
v___x_180_ = l_Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0___redArg(v_s_177_, v_k_178_, v___x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0(lean_object* v_00_u03b2_181_, lean_object* v_x_182_, lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = l_Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0___redArg(v_x_182_, v_x_183_, v_x_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0(lean_object* v_00_u03b2_186_, lean_object* v_x_187_, size_t v_x_188_, size_t v_x_189_, lean_object* v_x_190_, lean_object* v_x_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___redArg(v_x_187_, v_x_188_, v_x_189_, v_x_190_, v_x_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_193_, lean_object* v_x_194_, lean_object* v_x_195_, lean_object* v_x_196_, lean_object* v_x_197_, lean_object* v_x_198_){
_start:
{
size_t v_x_544__boxed_199_; size_t v_x_545__boxed_200_; lean_object* v_res_201_; 
v_x_544__boxed_199_ = lean_unbox_usize(v_x_195_);
lean_dec(v_x_195_);
v_x_545__boxed_200_ = lean_unbox_usize(v_x_196_);
lean_dec(v_x_196_);
v_res_201_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0(v_00_u03b2_193_, v_x_194_, v_x_544__boxed_199_, v_x_545__boxed_200_, v_x_197_, v_x_198_);
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_202_, lean_object* v_n_203_, lean_object* v_k_204_, lean_object* v_v_205_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1___redArg(v_n_203_, v_k_204_, v_v_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_207_, size_t v_depth_208_, lean_object* v_keys_209_, lean_object* v_vals_210_, lean_object* v_heq_211_, lean_object* v_i_212_, lean_object* v_entries_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___redArg(v_depth_208_, v_keys_209_, v_vals_210_, v_i_212_, v_entries_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_215_, lean_object* v_depth_216_, lean_object* v_keys_217_, lean_object* v_vals_218_, lean_object* v_heq_219_, lean_object* v_i_220_, lean_object* v_entries_221_){
_start:
{
size_t v_depth_boxed_222_; lean_object* v_res_223_; 
v_depth_boxed_222_ = lean_unbox_usize(v_depth_216_);
lean_dec(v_depth_216_);
v_res_223_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__2(v_00_u03b2_215_, v_depth_boxed_222_, v_keys_217_, v_vals_218_, v_heq_219_, v_i_220_, v_entries_221_);
lean_dec_ref(v_vals_218_);
lean_dec_ref(v_keys_217_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_224_, lean_object* v_x_225_, lean_object* v_x_226_, lean_object* v_x_227_, lean_object* v_x_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Parser_SyntaxNodeKindSet_insert_spec__0_spec__0_spec__1_spec__2___redArg(v_x_225_, v_x_226_, v_x_227_, v_x_228_);
return v___x_229_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__12(void){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__10));
v___x_257_ = l_Lean_mkAtom(v___x_256_);
return v___x_257_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__13(void){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_258_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__12, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__12_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__12);
v___x_259_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5));
v___x_260_ = lean_array_push(v___x_259_, v___x_258_);
return v___x_260_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__17(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__16));
v___x_272_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5));
v___x_273_ = lean_array_push(v___x_272_, v___x_271_);
return v___x_273_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__18(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_274_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__17, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__17_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__17);
v___x_275_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__15));
v___x_276_ = lean_box(2);
v___x_277_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v___x_275_);
lean_ctor_set(v___x_277_, 2, v___x_274_);
return v___x_277_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__19(void){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_278_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__18, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__18_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__18);
v___x_279_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__13, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__13_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__13);
v___x_280_ = lean_array_push(v___x_279_, v___x_278_);
return v___x_280_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__20(void){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_281_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__16));
v___x_282_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__19, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__19_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__19);
v___x_283_ = lean_array_push(v___x_282_, v___x_281_);
return v___x_283_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__21(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_284_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__16));
v___x_285_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__20, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__20_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__20);
v___x_286_ = lean_array_push(v___x_285_, v___x_284_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__22(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_287_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__16));
v___x_288_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__21, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__21_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__21);
v___x_289_ = lean_array_push(v___x_288_, v___x_287_);
return v___x_289_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__23(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_290_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__16));
v___x_291_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__22, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__22_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__22);
v___x_292_ = lean_array_push(v___x_291_, v___x_290_);
return v___x_292_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__24(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_293_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__23, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__23_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__23);
v___x_294_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__11));
v___x_295_ = lean_box(2);
v___x_296_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
lean_ctor_set(v___x_296_, 1, v___x_294_);
lean_ctor_set(v___x_296_, 2, v___x_293_);
return v___x_296_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__25(void){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_297_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__24, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__24_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__24);
v___x_298_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5));
v___x_299_ = lean_array_push(v___x_298_, v___x_297_);
return v___x_299_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__26(void){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_300_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__25, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__25_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__25);
v___x_301_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__9));
v___x_302_ = lean_box(2);
v___x_303_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_303_, 0, v___x_302_);
lean_ctor_set(v___x_303_, 1, v___x_301_);
lean_ctor_set(v___x_303_, 2, v___x_300_);
return v___x_303_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__27(void){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_304_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__26, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__26_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__26);
v___x_305_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5));
v___x_306_ = lean_array_push(v___x_305_, v___x_304_);
return v___x_306_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__28(void){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_307_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__27, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__27_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__27);
v___x_308_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__7));
v___x_309_ = lean_box(2);
v___x_310_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_310_, 0, v___x_309_);
lean_ctor_set(v___x_310_, 1, v___x_308_);
lean_ctor_set(v___x_310_, 2, v___x_307_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__29(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_311_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__28, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__28_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__28);
v___x_312_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__5));
v___x_313_ = lean_array_push(v___x_312_, v___x_311_);
return v___x_313_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_314_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__29, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__29_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__29);
v___x_315_ = ((lean_object*)(l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__4));
v___x_316_ = lean_box(2);
v___x_317_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_317_, 0, v___x_316_);
lean_ctor_set(v___x_317_, 1, v___x_315_);
lean_ctor_set(v___x_317_, 2, v___x_314_);
return v___x_317_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_endPos__valid___autoParam(void){
_start:
{
lean_object* v___x_318_; 
v___x_318_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedInputContext___closed__1(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_320_ = lean_unsigned_to_nat(0u);
v___x_321_ = l_Lean_instInhabitedFileMap_default;
v___x_322_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_323_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v___x_322_);
lean_ctor_set(v___x_323_, 2, v___x_321_);
lean_ctor_set(v___x_323_, 3, v___x_320_);
return v___x_323_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedInputContext(void){
_start:
{
lean_object* v___x_324_; 
v___x_324_ = lean_obj_once(&l_Lean_Parser_instInhabitedInputContext___closed__1, &l_Lean_Parser_instInhabitedInputContext___closed__1_once, _init_l_Lean_Parser_instInhabitedInputContext___closed__1);
return v___x_324_;
}
}
static lean_object* _init_l_Lean_Parser_InputContext_mk___auto__1(void){
_start:
{
lean_object* v___x_325_; 
v___x_325_ = lean_obj_once(&l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30, &l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30_once, _init_l_Lean_Parser_InputContext_endPos__valid___autoParam___closed__30);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_mk___redArg(lean_object* v_input_326_, lean_object* v_fileName_327_, lean_object* v_endPos_328_, lean_object* v_fileMap_329_){
_start:
{
lean_object* v___x_330_; 
v___x_330_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_330_, 0, v_input_326_);
lean_ctor_set(v___x_330_, 1, v_fileName_327_);
lean_ctor_set(v___x_330_, 2, v_fileMap_329_);
lean_ctor_set(v___x_330_, 3, v_endPos_328_);
return v___x_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_mk(lean_object* v_input_331_, lean_object* v_fileName_332_, lean_object* v_endPos_333_, lean_object* v_endPos__valid_334_, lean_object* v_fileMap_335_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_336_, 0, v_input_331_);
lean_ctor_set(v___x_336_, 1, v_fileName_332_);
lean_ctor_set(v___x_336_, 2, v_fileMap_335_);
lean_ctor_set(v___x_336_, 3, v_endPos_333_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_input(lean_object* v_c_337_){
_start:
{
lean_object* v_inputString_338_; lean_object* v_endPos_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v_inputString_338_ = lean_ctor_get(v_c_337_, 0);
v_endPos_339_ = lean_ctor_get(v_c_337_, 3);
v___x_340_ = lean_unsigned_to_nat(0u);
v___x_341_ = lean_string_utf8_extract(v_inputString_338_, v___x_340_, v_endPos_339_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_input___boxed(lean_object* v_c_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_Lean_Parser_InputContext_input(v_c_342_);
lean_dec_ref(v_c_342_);
return v_res_343_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_InputContext_atEnd(lean_object* v_c_344_, lean_object* v_p_345_){
_start:
{
lean_object* v_endPos_346_; uint8_t v___x_347_; 
v_endPos_346_ = lean_ctor_get(v_c_344_, 3);
v___x_347_ = lean_nat_dec_le(v_endPos_346_, v_p_345_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_atEnd___boxed(lean_object* v_c_348_, lean_object* v_p_349_){
_start:
{
uint8_t v_res_350_; lean_object* v_r_351_; 
v_res_350_ = l_Lean_Parser_InputContext_atEnd(v_c_348_, v_p_349_);
lean_dec(v_p_349_);
lean_dec_ref(v_c_348_);
v_r_351_ = lean_box(v_res_350_);
return v_r_351_;
}
}
LEAN_EXPORT uint32_t l_Lean_Parser_InputContext_get(lean_object* v_c_352_, lean_object* v_p_353_){
_start:
{
lean_object* v_inputString_354_; uint32_t v___x_355_; 
v_inputString_354_ = lean_ctor_get(v_c_352_, 0);
v___x_355_ = lean_string_utf8_get(v_inputString_354_, v_p_353_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_get___boxed(lean_object* v_c_356_, lean_object* v_p_357_){
_start:
{
uint32_t v_res_358_; lean_object* v_r_359_; 
v_res_358_ = l_Lean_Parser_InputContext_get(v_c_356_, v_p_357_);
lean_dec(v_p_357_);
lean_dec_ref(v_c_356_);
v_r_359_ = lean_box_uint32(v_res_358_);
return v_r_359_;
}
}
LEAN_EXPORT uint32_t l_Lean_Parser_InputContext_get_x27___redArg(lean_object* v_c_360_, lean_object* v_p_361_){
_start:
{
lean_object* v_inputString_362_; uint32_t v___x_363_; 
v_inputString_362_ = lean_ctor_get(v_c_360_, 0);
v___x_363_ = lean_string_utf8_get_fast(v_inputString_362_, v_p_361_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_get_x27___redArg___boxed(lean_object* v_c_364_, lean_object* v_p_365_){
_start:
{
uint32_t v_res_366_; lean_object* v_r_367_; 
v_res_366_ = l_Lean_Parser_InputContext_get_x27___redArg(v_c_364_, v_p_365_);
lean_dec(v_p_365_);
lean_dec_ref(v_c_364_);
v_r_367_ = lean_box_uint32(v_res_366_);
return v_r_367_;
}
}
LEAN_EXPORT uint32_t l_Lean_Parser_InputContext_get_x27(lean_object* v_c_368_, lean_object* v_p_369_, lean_object* v_h_370_){
_start:
{
lean_object* v_inputString_371_; uint32_t v___x_372_; 
v_inputString_371_ = lean_ctor_get(v_c_368_, 0);
v___x_372_ = lean_string_utf8_get_fast(v_inputString_371_, v_p_369_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_get_x27___boxed(lean_object* v_c_373_, lean_object* v_p_374_, lean_object* v_h_375_){
_start:
{
uint32_t v_res_376_; lean_object* v_r_377_; 
v_res_376_ = l_Lean_Parser_InputContext_get_x27(v_c_373_, v_p_374_, v_h_375_);
lean_dec(v_p_374_);
lean_dec_ref(v_c_373_);
v_r_377_ = lean_box_uint32(v_res_376_);
return v_r_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next(lean_object* v_c_378_, lean_object* v_p_379_){
_start:
{
lean_object* v_inputString_380_; lean_object* v___x_381_; 
v_inputString_380_ = lean_ctor_get(v_c_378_, 0);
v___x_381_ = lean_string_utf8_next(v_inputString_380_, v_p_379_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next___boxed(lean_object* v_c_382_, lean_object* v_p_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l_Lean_Parser_InputContext_next(v_c_382_, v_p_383_);
lean_dec(v_p_383_);
lean_dec_ref(v_c_382_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next_x27___redArg(lean_object* v_c_385_, lean_object* v_p_386_){
_start:
{
lean_object* v_inputString_387_; lean_object* v___x_388_; 
v_inputString_387_ = lean_ctor_get(v_c_385_, 0);
v___x_388_ = lean_string_utf8_next_fast(v_inputString_387_, v_p_386_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next_x27___redArg___boxed(lean_object* v_c_389_, lean_object* v_p_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Lean_Parser_InputContext_next_x27___redArg(v_c_389_, v_p_390_);
lean_dec(v_p_390_);
lean_dec_ref(v_c_389_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next_x27(lean_object* v_c_392_, lean_object* v_p_393_, lean_object* v_h_394_){
_start:
{
lean_object* v_inputString_395_; lean_object* v___x_396_; 
v_inputString_395_ = lean_ctor_get(v_c_392_, 0);
v___x_396_ = lean_string_utf8_next_fast(v_inputString_395_, v_p_393_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_next_x27___boxed(lean_object* v_c_397_, lean_object* v_p_398_, lean_object* v_h_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_Lean_Parser_InputContext_next_x27(v_c_397_, v_p_398_, v_h_399_);
lean_dec(v_p_398_);
lean_dec_ref(v_c_397_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_extract(lean_object* v_c_401_, lean_object* v_a_402_, lean_object* v_a_403_){
_start:
{
lean_object* v_inputString_404_; lean_object* v___x_405_; 
v_inputString_404_ = lean_ctor_get(v_c_401_, 0);
v___x_405_ = lean_string_utf8_extract(v_inputString_404_, v_a_402_, v_a_403_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_extract___boxed(lean_object* v_c_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lean_Parser_InputContext_extract(v_c_406_, v_a_407_, v_a_408_);
lean_dec(v_a_408_);
lean_dec(v_a_407_);
lean_dec_ref(v_c_406_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_substring(lean_object* v_c_410_, lean_object* v_startPos_411_, lean_object* v_stopPos_412_){
_start:
{
lean_object* v_inputString_413_; lean_object* v_endPos_414_; uint8_t v___x_415_; 
v_inputString_413_ = lean_ctor_get(v_c_410_, 0);
v_endPos_414_ = lean_ctor_get(v_c_410_, 3);
v___x_415_ = lean_nat_dec_le(v_stopPos_412_, v_endPos_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; 
lean_dec(v_stopPos_412_);
lean_inc(v_endPos_414_);
lean_inc_ref(v_inputString_413_);
v___x_416_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_416_, 0, v_inputString_413_);
lean_ctor_set(v___x_416_, 1, v_startPos_411_);
lean_ctor_set(v___x_416_, 2, v_endPos_414_);
return v___x_416_;
}
else
{
lean_object* v___x_417_; 
lean_inc_ref(v_inputString_413_);
v___x_417_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_417_, 0, v_inputString_413_);
lean_ctor_set(v___x_417_, 1, v_startPos_411_);
lean_ctor_set(v___x_417_, 2, v_stopPos_412_);
return v___x_417_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_substring___boxed(lean_object* v_c_418_, lean_object* v_startPos_419_, lean_object* v_stopPos_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Parser_InputContext_substring(v_c_418_, v_startPos_419_, v_stopPos_420_);
lean_dec_ref(v_c_418_);
return v_res_421_;
}
}
LEAN_EXPORT uint32_t l_Lean_Parser_InputContext_getNext(lean_object* v_input_422_, lean_object* v_pos_423_){
_start:
{
lean_object* v_inputString_424_; lean_object* v___x_425_; uint32_t v___x_426_; 
v_inputString_424_ = lean_ctor_get(v_input_422_, 0);
v___x_425_ = lean_string_utf8_next(v_inputString_424_, v_pos_423_);
v___x_426_ = lean_string_utf8_get(v_inputString_424_, v___x_425_);
lean_dec(v___x_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_getNext___boxed(lean_object* v_input_427_, lean_object* v_pos_428_){
_start:
{
uint32_t v_res_429_; lean_object* v_r_430_; 
v_res_429_ = l_Lean_Parser_InputContext_getNext(v_input_427_, v_pos_428_);
lean_dec(v_pos_428_);
lean_dec_ref(v_input_427_);
v_r_430_ = lean_box_uint32(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_prev(lean_object* v_c_431_, lean_object* v_pos_432_){
_start:
{
lean_object* v_inputString_433_; lean_object* v___x_434_; 
v_inputString_433_ = lean_ctor_get(v_c_431_, 0);
v___x_434_ = lean_string_utf8_prev(v_inputString_433_, v_pos_432_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_InputContext_prev___boxed(lean_object* v_c_435_, lean_object* v_pos_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Lean_Parser_InputContext_prev(v_c_435_, v_pos_436_);
lean_dec(v_pos_436_);
lean_dec_ref(v_c_435_);
return v_res_437_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqCacheableParserContext_unsafe__2(lean_object* v_a_439_, lean_object* v_b_440_){
_start:
{
lean_object* v_forbiddenTks_441_; lean_object* v_forbiddenTks_442_; size_t v___x_443_; size_t v___x_444_; uint8_t v___x_445_; 
v_forbiddenTks_441_ = lean_ctor_get(v_a_439_, 3);
v_forbiddenTks_442_ = lean_ctor_get(v_b_440_, 3);
v___x_443_ = lean_ptr_addr(v_forbiddenTks_441_);
v___x_444_ = lean_ptr_addr(v_forbiddenTks_442_);
v___x_445_ = lean_usize_dec_eq(v___x_443_, v___x_444_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_446_ = lean_array_get_size(v_forbiddenTks_441_);
v___x_447_ = lean_array_get_size(v_forbiddenTks_442_);
v___x_448_ = lean_nat_dec_eq(v___x_446_, v___x_447_);
if (v___x_448_ == 0)
{
return v___x_448_;
}
else
{
lean_object* v___f_449_; uint8_t v___x_450_; 
v___f_449_ = ((lean_object*)(l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___closed__0));
v___x_450_ = l_Array_isEqvAux___redArg(v_forbiddenTks_441_, v_forbiddenTks_442_, v___f_449_, v___x_446_);
return v___x_450_;
}
}
else
{
return v___x_445_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___boxed(lean_object* v_a_451_, lean_object* v_b_452_){
_start:
{
uint8_t v_res_453_; lean_object* v_r_454_; 
v_res_453_ = l_Lean_Parser_instBEqCacheableParserContext_unsafe__2(v_a_451_, v_b_452_);
lean_dec_ref(v_b_452_);
lean_dec_ref(v_a_451_);
v_r_454_ = lean_box(v_res_453_);
return v_r_454_;
}
}
static lean_object* _init_l_Lean_Parser_instBEqCacheableParserContext___lam__0___closed__0(void){
_start:
{
lean_object* v___x_455_; lean_object* v___f_456_; 
v___x_455_ = lean_alloc_closure((void*)(l_instDecidableEqRaw___boxed), 2, 0);
v___f_456_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_456_, 0, v___x_455_);
return v___f_456_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqCacheableParserContext___lam__0(lean_object* v___f_457_, lean_object* v_a_458_, lean_object* v_b_459_){
_start:
{
lean_object* v_prec_460_; lean_object* v_quotDepth_461_; uint8_t v_suppressInsideQuot_462_; lean_object* v_savedPos_x3f_463_; lean_object* v_forbiddenTks_464_; lean_object* v_prec_465_; lean_object* v_quotDepth_466_; uint8_t v_suppressInsideQuot_467_; lean_object* v_savedPos_x3f_468_; lean_object* v_forbiddenTks_469_; uint8_t v___x_480_; 
v_prec_460_ = lean_ctor_get(v_a_458_, 0);
lean_inc(v_prec_460_);
v_quotDepth_461_ = lean_ctor_get(v_a_458_, 1);
lean_inc(v_quotDepth_461_);
v_suppressInsideQuot_462_ = lean_ctor_get_uint8(v_a_458_, sizeof(void*)*4);
v_savedPos_x3f_463_ = lean_ctor_get(v_a_458_, 2);
lean_inc(v_savedPos_x3f_463_);
v_forbiddenTks_464_ = lean_ctor_get(v_a_458_, 3);
lean_inc_ref(v_forbiddenTks_464_);
lean_dec_ref(v_a_458_);
v_prec_465_ = lean_ctor_get(v_b_459_, 0);
lean_inc(v_prec_465_);
v_quotDepth_466_ = lean_ctor_get(v_b_459_, 1);
lean_inc(v_quotDepth_466_);
v_suppressInsideQuot_467_ = lean_ctor_get_uint8(v_b_459_, sizeof(void*)*4);
v_savedPos_x3f_468_ = lean_ctor_get(v_b_459_, 2);
lean_inc(v_savedPos_x3f_468_);
v_forbiddenTks_469_ = lean_ctor_get(v_b_459_, 3);
lean_inc_ref(v_forbiddenTks_469_);
lean_dec_ref(v_b_459_);
v___x_480_ = lean_nat_dec_eq(v_prec_460_, v_prec_465_);
lean_dec(v_prec_465_);
lean_dec(v_prec_460_);
if (v___x_480_ == 0)
{
lean_dec_ref(v_forbiddenTks_469_);
lean_dec(v_savedPos_x3f_468_);
lean_dec(v_quotDepth_466_);
lean_dec_ref(v_forbiddenTks_464_);
lean_dec(v_savedPos_x3f_463_);
lean_dec(v_quotDepth_461_);
lean_dec_ref(v___f_457_);
return v___x_480_;
}
else
{
uint8_t v___x_481_; 
v___x_481_ = lean_nat_dec_eq(v_quotDepth_461_, v_quotDepth_466_);
lean_dec(v_quotDepth_466_);
lean_dec(v_quotDepth_461_);
if (v___x_481_ == 0)
{
lean_dec_ref(v_forbiddenTks_469_);
lean_dec(v_savedPos_x3f_468_);
lean_dec_ref(v_forbiddenTks_464_);
lean_dec(v_savedPos_x3f_463_);
lean_dec_ref(v___f_457_);
return v___x_481_;
}
else
{
if (v_suppressInsideQuot_467_ == 0)
{
if (v_suppressInsideQuot_462_ == 0)
{
goto v___jp_470_;
}
else
{
lean_dec_ref(v_forbiddenTks_469_);
lean_dec(v_savedPos_x3f_468_);
lean_dec_ref(v_forbiddenTks_464_);
lean_dec(v_savedPos_x3f_463_);
lean_dec_ref(v___f_457_);
return v_suppressInsideQuot_467_;
}
}
else
{
if (v_suppressInsideQuot_462_ == 0)
{
lean_dec_ref(v_forbiddenTks_469_);
lean_dec(v_savedPos_x3f_468_);
lean_dec_ref(v_forbiddenTks_464_);
lean_dec(v_savedPos_x3f_463_);
lean_dec_ref(v___f_457_);
return v_suppressInsideQuot_462_;
}
else
{
goto v___jp_470_;
}
}
}
}
v___jp_470_:
{
lean_object* v___f_471_; uint8_t v___x_472_; 
v___f_471_ = lean_obj_once(&l_Lean_Parser_instBEqCacheableParserContext___lam__0___closed__0, &l_Lean_Parser_instBEqCacheableParserContext___lam__0___closed__0_once, _init_l_Lean_Parser_instBEqCacheableParserContext___lam__0___closed__0);
v___x_472_ = l_instBEqOption_beq___redArg(v___f_471_, v_savedPos_x3f_463_, v_savedPos_x3f_468_);
if (v___x_472_ == 0)
{
lean_dec_ref(v_forbiddenTks_469_);
lean_dec_ref(v_forbiddenTks_464_);
lean_dec_ref(v___f_457_);
return v___x_472_;
}
else
{
size_t v___x_473_; size_t v___x_474_; uint8_t v___x_475_; 
v___x_473_ = lean_ptr_addr(v_forbiddenTks_464_);
v___x_474_ = lean_ptr_addr(v_forbiddenTks_469_);
v___x_475_ = lean_usize_dec_eq(v___x_473_, v___x_474_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_476_ = lean_array_get_size(v_forbiddenTks_464_);
v___x_477_ = lean_array_get_size(v_forbiddenTks_469_);
v___x_478_ = lean_nat_dec_eq(v___x_476_, v___x_477_);
if (v___x_478_ == 0)
{
lean_dec_ref(v_forbiddenTks_469_);
lean_dec_ref(v_forbiddenTks_464_);
lean_dec_ref(v___f_457_);
return v___x_478_;
}
else
{
uint8_t v___x_479_; 
v___x_479_ = l_Array_isEqvAux___redArg(v_forbiddenTks_464_, v_forbiddenTks_469_, v___f_457_, v___x_476_);
lean_dec_ref(v_forbiddenTks_469_);
lean_dec_ref(v_forbiddenTks_464_);
return v___x_479_;
}
}
else
{
lean_dec_ref(v_forbiddenTks_469_);
lean_dec_ref(v_forbiddenTks_464_);
lean_dec_ref(v___f_457_);
return v___x_475_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqCacheableParserContext___lam__0___boxed(lean_object* v___f_482_, lean_object* v_a_483_, lean_object* v_b_484_){
_start:
{
uint8_t v_res_485_; lean_object* v_r_486_; 
v_res_485_ = l_Lean_Parser_instBEqCacheableParserContext___lam__0(v___f_482_, v_a_483_, v_b_484_);
v_r_486_ = lean_box(v_res_485_);
return v_r_486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeParserContextInputContext___lam__0(lean_object* v_x_490_){
_start:
{
lean_object* v_toInputContext_491_; 
v_toInputContext_491_ = lean_ctor_get(v_x_490_, 0);
lean_inc_ref(v_toInputContext_491_);
return v_toInputContext_491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instCoeParserContextInputContext___lam__0___boxed(lean_object* v_x_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_Lean_Parser_instCoeParserContextInputContext___lam__0(v_x_492_);
lean_dec_ref(v_x_492_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_setEndPos___redArg(lean_object* v_c_496_, lean_object* v_endPos_497_){
_start:
{
lean_object* v_toInputContext_498_; lean_object* v_toParserModuleContext_499_; lean_object* v_toCacheableParserContext_500_; lean_object* v_tokens_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_519_; 
v_toInputContext_498_ = lean_ctor_get(v_c_496_, 0);
v_toParserModuleContext_499_ = lean_ctor_get(v_c_496_, 1);
v_toCacheableParserContext_500_ = lean_ctor_get(v_c_496_, 2);
v_tokens_501_ = lean_ctor_get(v_c_496_, 3);
v_isSharedCheck_519_ = !lean_is_exclusive(v_c_496_);
if (v_isSharedCheck_519_ == 0)
{
v___x_503_ = v_c_496_;
v_isShared_504_ = v_isSharedCheck_519_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_tokens_501_);
lean_inc(v_toCacheableParserContext_500_);
lean_inc(v_toParserModuleContext_499_);
lean_inc(v_toInputContext_498_);
lean_dec(v_c_496_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_519_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v_inputString_505_; lean_object* v_fileName_506_; lean_object* v_fileMap_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_517_; 
v_inputString_505_ = lean_ctor_get(v_toInputContext_498_, 0);
v_fileName_506_ = lean_ctor_get(v_toInputContext_498_, 1);
v_fileMap_507_ = lean_ctor_get(v_toInputContext_498_, 2);
v_isSharedCheck_517_ = !lean_is_exclusive(v_toInputContext_498_);
if (v_isSharedCheck_517_ == 0)
{
lean_object* v_unused_518_; 
v_unused_518_ = lean_ctor_get(v_toInputContext_498_, 3);
lean_dec(v_unused_518_);
v___x_509_ = v_toInputContext_498_;
v_isShared_510_ = v_isSharedCheck_517_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_fileMap_507_);
lean_inc(v_fileName_506_);
lean_inc(v_inputString_505_);
lean_dec(v_toInputContext_498_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_517_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_512_; 
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 3, v_endPos_497_);
v___x_512_ = v___x_509_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_inputString_505_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_fileName_506_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v_fileMap_507_);
lean_ctor_set(v_reuseFailAlloc_516_, 3, v_endPos_497_);
v___x_512_ = v_reuseFailAlloc_516_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
lean_object* v___x_514_; 
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v___x_512_);
v___x_514_ = v___x_503_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v___x_512_);
lean_ctor_set(v_reuseFailAlloc_515_, 1, v_toParserModuleContext_499_);
lean_ctor_set(v_reuseFailAlloc_515_, 2, v_toCacheableParserContext_500_);
lean_ctor_set(v_reuseFailAlloc_515_, 3, v_tokens_501_);
v___x_514_ = v_reuseFailAlloc_515_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
return v___x_514_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_setEndPos(lean_object* v_c_520_, lean_object* v_endPos_521_, lean_object* v_endPos__valid_522_){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = l_Lean_Parser_ParserContext_setEndPos___redArg(v_c_520_, v_endPos_521_);
return v___x_523_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Parser_instBEqError_beq_spec__0(lean_object* v_x_530_, lean_object* v_x_531_){
_start:
{
if (!lean_is_scalar(v_x_530_))
{
if (!lean_is_scalar(v_x_531_))
{
lean_object* v_head_535_; lean_object* v_tail_536_; lean_object* v_head_537_; lean_object* v_tail_538_; uint8_t v___x_539_; 
v_head_535_ = lean_ctor_get(v_x_530_, 0);
v_tail_536_ = lean_ctor_get(v_x_530_, 1);
v_head_537_ = lean_ctor_get(v_x_531_, 0);
v_tail_538_ = lean_ctor_get(v_x_531_, 1);
v___x_539_ = lean_string_dec_eq(v_head_535_, v_head_537_);
if (v___x_539_ == 0)
{
return v___x_539_;
}
else
{
v_x_530_ = v_tail_536_;
v_x_531_ = v_tail_538_;
goto _start;
}
}
else
{
uint8_t v___x_534_; 
v___x_534_ = 0;
return v___x_534_;
}
}
else
{
if (!lean_is_scalar(v_x_531_))
{
uint8_t v___x_533_; 
v___x_533_ = 0;
return v___x_533_;
}
else
{
uint8_t v___x_532_; 
v___x_532_ = 1;
return v___x_532_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Parser_instBEqError_beq_spec__0___boxed(lean_object* v_x_541_, lean_object* v_x_542_){
_start:
{
uint8_t v_res_543_; lean_object* v_r_544_; 
v_res_543_ = l_List_beq___at___00Lean_Parser_instBEqError_beq_spec__0(v_x_541_, v_x_542_);
lean_dec(v_x_542_);
lean_dec(v_x_541_);
v_r_544_ = lean_box(v_res_543_);
return v_r_544_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqError_beq(lean_object* v_x_545_, lean_object* v_x_546_){
_start:
{
lean_object* v_unexpectedTk_547_; lean_object* v_unexpected_548_; lean_object* v_expected_549_; lean_object* v_unexpectedTk_550_; lean_object* v_unexpected_551_; lean_object* v_expected_552_; uint8_t v___x_553_; 
v_unexpectedTk_547_ = lean_ctor_get(v_x_545_, 0);
v_unexpected_548_ = lean_ctor_get(v_x_545_, 1);
v_expected_549_ = lean_ctor_get(v_x_545_, 2);
v_unexpectedTk_550_ = lean_ctor_get(v_x_546_, 0);
v_unexpected_551_ = lean_ctor_get(v_x_546_, 1);
v_expected_552_ = lean_ctor_get(v_x_546_, 2);
v___x_553_ = l_Lean_Syntax_structEq(v_unexpectedTk_547_, v_unexpectedTk_550_);
if (v___x_553_ == 0)
{
return v___x_553_;
}
else
{
uint8_t v___x_554_; 
v___x_554_ = lean_string_dec_eq(v_unexpected_548_, v_unexpected_551_);
if (v___x_554_ == 0)
{
return v___x_554_;
}
else
{
uint8_t v___x_555_; 
v___x_555_ = l_List_beq___at___00Lean_Parser_instBEqError_beq_spec__0(v_expected_549_, v_expected_552_);
return v___x_555_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqError_beq___boxed(lean_object* v_x_556_, lean_object* v_x_557_){
_start:
{
uint8_t v_res_558_; lean_object* v_r_559_; 
v_res_558_ = l_Lean_Parser_instBEqError_beq(v_x_556_, v_x_557_);
lean_dec_ref(v_x_557_);
lean_dec_ref(v_x_556_);
v_r_559_ = lean_box(v_res_558_);
return v_r_559_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString(lean_object* v_x_564_){
_start:
{
if (!lean_is_scalar(v_x_564_))
{
lean_object* v_tail_566_; 
v_tail_566_ = lean_ctor_get(v_x_564_, 1);
if (!lean_is_scalar(v_tail_566_))
{
lean_object* v_tail_568_; 
lean_inc_ref(v_tail_566_);
v_tail_568_ = lean_ctor_get(v_tail_566_, 1);
if (lean_obj_tag(v_tail_568_) == 0)
{
lean_object* v_head_569_; lean_object* v_head_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v_head_569_ = lean_ctor_get(v_x_564_, 0);
lean_inc(v_head_569_);
lean_dec_ref_known(v_x_564_, 2);
v_head_570_ = lean_ctor_get(v_tail_566_, 0);
lean_inc(v_head_570_);
lean_dec_ref_known(v_tail_566_, 2);
v___x_571_ = ((lean_object*)(l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__0));
v___x_572_ = lean_string_append(v_head_569_, v___x_571_);
v___x_573_ = lean_string_append(v___x_572_, v_head_570_);
lean_dec(v_head_570_);
return v___x_573_;
}
else
{
lean_object* v_head_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; 
v_head_574_ = lean_ctor_get(v_x_564_, 0);
lean_inc(v_head_574_);
lean_dec_ref_known(v_x_564_, 2);
v___x_575_ = ((lean_object*)(l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__1));
v___x_576_ = lean_string_append(v_head_574_, v___x_575_);
v___x_577_ = l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString(v_tail_566_);
v___x_578_ = lean_string_append(v___x_576_, v___x_577_);
lean_dec_ref(v___x_577_);
return v___x_578_;
}
}
else
{
lean_object* v_head_567_; 
v_head_567_ = lean_ctor_get(v_x_564_, 0);
lean_inc(v_head_567_);
lean_dec_ref_known(v_x_564_, 2);
return v_head_567_;
}
}
else
{
lean_object* v___x_565_; 
v___x_565_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
return v___x_565_;
}
}
}
LEAN_EXPORT lean_object* l_List_eraseReps___at___00Lean_Parser_Error_toString_spec__0(lean_object* v_as_579_){
_start:
{
lean_object* v___f_580_; lean_object* v___x_581_; 
v___f_580_ = ((lean_object*)(l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___closed__0));
v___x_581_ = l_List_eraseRepsBy___redArg(v___f_580_, v_as_579_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(lean_object* v_as_582_, size_t v_lo_583_, size_t v_hi_584_, size_t v_i_585_, size_t v_k_586_){
_start:
{
lean_object* v___y_588_; uint8_t v___x_600_; 
v___x_600_ = lean_usize_dec_lt(v_k_586_, v_hi_584_);
if (v___x_600_ == 0)
{
uint8_t v___x_601_; 
v___x_601_ = lean_usize_dec_eq(v_lo_583_, v_hi_584_);
if (v___x_601_ == 0)
{
lean_object* v_as_602_; uint8_t v___x_603_; 
v_as_602_ = lean_array_uswap(v_as_582_, v_i_585_, v_hi_584_);
v___x_603_ = lean_usize_dec_le(v_hi_584_, v_i_585_);
if (v___x_603_ == 0)
{
lean_object* v___x_604_; size_t v___x_605_; size_t v___x_606_; 
v___x_604_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(v_as_602_, v_lo_583_, v_i_585_, v_lo_583_, v_lo_583_);
v___x_605_ = ((size_t)1ULL);
v___x_606_ = lean_usize_add(v_i_585_, v___x_605_);
v_as_582_ = v___x_604_;
v_lo_583_ = v___x_606_;
v_i_585_ = v___x_606_;
v_k_586_ = v___x_606_;
goto _start;
}
else
{
return v_as_602_;
}
}
else
{
return v_as_582_;
}
}
else
{
uint8_t v___x_608_; 
v___x_608_ = lean_usize_dec_eq(v_k_586_, v_lo_583_);
if (v___x_608_ == 0)
{
v___y_588_ = v_as_582_;
goto v___jp_587_;
}
else
{
size_t v___x_609_; size_t v___x_610_; size_t v___x_611_; size_t v_mid_612_; lean_object* v___y_614_; lean_object* v___y_620_; lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
v___x_609_ = lean_usize_sub(v_hi_584_, v_lo_583_);
v___x_610_ = ((size_t)1ULL);
v___x_611_ = lean_usize_shift_right(v___x_609_, v___x_610_);
v_mid_612_ = lean_usize_add(v_lo_583_, v___x_611_);
v___x_625_ = lean_array_uget_borrowed(v_as_582_, v_mid_612_);
v___x_626_ = lean_array_uget_borrowed(v_as_582_, v_lo_583_);
v___x_627_ = lean_string_dec_lt(v___x_625_, v___x_626_);
if (v___x_627_ == 0)
{
v___y_620_ = v_as_582_;
goto v___jp_619_;
}
else
{
lean_object* v___x_628_; 
v___x_628_ = lean_array_uswap(v_as_582_, v_lo_583_, v_mid_612_);
v___y_620_ = v___x_628_;
goto v___jp_619_;
}
v___jp_613_:
{
lean_object* v___x_615_; lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_615_ = lean_array_uget_borrowed(v___y_614_, v_mid_612_);
v___x_616_ = lean_array_uget_borrowed(v___y_614_, v_hi_584_);
v___x_617_ = lean_string_dec_lt(v___x_615_, v___x_616_);
if (v___x_617_ == 0)
{
v___y_588_ = v___y_614_;
goto v___jp_587_;
}
else
{
lean_object* v___x_618_; 
v___x_618_ = lean_array_uswap(v___y_614_, v_mid_612_, v_hi_584_);
v___y_588_ = v___x_618_;
goto v___jp_587_;
}
}
v___jp_619_:
{
lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_621_ = lean_array_uget_borrowed(v___y_620_, v_hi_584_);
v___x_622_ = lean_array_uget_borrowed(v___y_620_, v_lo_583_);
v___x_623_ = lean_string_dec_lt(v___x_621_, v___x_622_);
if (v___x_623_ == 0)
{
v___y_614_ = v___y_620_;
goto v___jp_613_;
}
else
{
lean_object* v___x_624_; 
v___x_624_ = lean_array_uswap(v___y_620_, v_lo_583_, v_hi_584_);
v___y_614_ = v___x_624_;
goto v___jp_613_;
}
}
}
}
v___jp_587_:
{
lean_object* v___x_589_; lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_589_ = lean_array_uget_borrowed(v___y_588_, v_k_586_);
v___x_590_ = lean_array_uget_borrowed(v___y_588_, v_hi_584_);
v___x_591_ = lean_string_dec_lt(v___x_589_, v___x_590_);
if (v___x_591_ == 0)
{
size_t v___x_592_; size_t v___x_593_; 
v___x_592_ = ((size_t)1ULL);
v___x_593_ = lean_usize_add(v_k_586_, v___x_592_);
v_as_582_ = v___y_588_;
v_k_586_ = v___x_593_;
goto _start;
}
else
{
lean_object* v___x_595_; size_t v___x_596_; size_t v___x_597_; size_t v___x_598_; 
v___x_595_ = lean_array_uswap(v___y_588_, v_i_585_, v_k_586_);
v___x_596_ = ((size_t)1ULL);
v___x_597_ = lean_usize_add(v_i_585_, v___x_596_);
v___x_598_ = lean_usize_add(v_k_586_, v___x_596_);
v_as_582_ = v___x_595_;
v_i_585_ = v___x_597_;
v_k_586_ = v___x_598_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___redArg___boxed(lean_object* v_as_629_, lean_object* v_lo_630_, lean_object* v_hi_631_, lean_object* v_i_632_, lean_object* v_k_633_){
_start:
{
size_t v_lo_boxed_634_; size_t v_hi_boxed_635_; size_t v_i_boxed_636_; size_t v_k_boxed_637_; lean_object* v_res_638_; 
v_lo_boxed_634_ = lean_unbox_usize(v_lo_630_);
lean_dec(v_lo_630_);
v_hi_boxed_635_ = lean_unbox_usize(v_hi_631_);
lean_dec(v_hi_631_);
v_i_boxed_636_ = lean_unbox_usize(v_i_632_);
lean_dec(v_i_632_);
v_k_boxed_637_ = lean_unbox_usize(v_k_633_);
lean_dec(v_k_633_);
v_res_638_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(v_as_629_, v_lo_boxed_634_, v_hi_boxed_635_, v_i_boxed_636_, v_k_boxed_637_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Error_toString(lean_object* v_e_642_){
_start:
{
lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_650_; lean_object* v___y_651_; lean_object* v___y_652_; lean_object* v_unexpected_659_; lean_object* v_expected_660_; lean_object* v___f_661_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_685_; lean_object* v___x_695_; uint8_t v___x_696_; 
v_unexpected_659_ = lean_ctor_get(v_e_642_, 1);
lean_inc_ref(v_unexpected_659_);
v_expected_660_ = lean_ctor_get(v_e_642_, 2);
lean_inc(v_expected_660_);
lean_dec_ref(v_e_642_);
v___f_661_ = ((lean_object*)(l_Lean_Parser_Error_toString___closed__2));
v___x_695_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_696_ = lean_string_dec_eq(v_unexpected_659_, v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_697_ = lean_box(0);
v___x_698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_698_, 0, v_unexpected_659_);
lean_ctor_set(v___x_698_, 1, v___x_697_);
v___y_685_ = v___x_698_;
goto v___jp_684_;
}
else
{
lean_object* v___x_699_; 
lean_dec_ref(v_unexpected_659_);
v___x_699_ = lean_box(0);
v___y_685_ = v___x_699_;
goto v___jp_684_;
}
v___jp_643_:
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_646_ = ((lean_object*)(l_Lean_Parser_Error_toString___closed__0));
v___x_647_ = l_List_appendTR___redArg(v___y_644_, v___y_645_);
v___x_648_ = l_String_intercalate(v___x_646_, v___x_647_);
return v___x_648_;
}
v___jp_649_:
{
lean_object* v___x_653_; lean_object* v_expected_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_653_ = lean_array_to_list(v___y_652_);
v_expected_654_ = l_List_eraseReps___at___00Lean_Parser_Error_toString_spec__0(v___x_653_);
v___x_655_ = ((lean_object*)(l_Lean_Parser_Error_toString___closed__1));
v___x_656_ = l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString(v_expected_654_);
v___x_657_ = lean_string_append(v___x_655_, v___x_656_);
lean_dec_ref(v___x_656_);
v___x_658_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_658_, 0, v___x_657_);
lean_ctor_set(v___x_658_, 1, v___y_650_);
v___y_644_ = v___y_651_;
v___y_645_ = v___x_658_;
goto v___jp_643_;
}
v___jp_662_:
{
size_t v___x_669_; lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_669_ = lean_usize_of_nat(v___y_667_);
v___x_670_ = lean_usize_to_nat(v___x_669_);
v___x_671_ = lean_nat_dec_eq(v___x_670_, v___y_667_);
lean_dec(v___x_670_);
if (v___x_671_ == 0)
{
lean_object* v___x_672_; 
v___x_672_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_661_, v___y_667_, v___y_665_, v___y_663_, v___y_668_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_668_);
lean_dec(v___y_667_);
v___y_650_ = v___y_664_;
v___y_651_ = v___y_666_;
v___y_652_ = v___x_672_;
goto v___jp_649_;
}
else
{
size_t v_lo_673_; size_t v_hi_674_; lean_object* v___x_675_; 
lean_dec(v___y_667_);
v_lo_673_ = lean_usize_of_nat(v___y_663_);
lean_dec(v___y_663_);
v_hi_674_ = lean_usize_of_nat(v___y_668_);
lean_dec(v___y_668_);
v___x_675_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(v___y_665_, v_lo_673_, v_hi_674_, v_lo_673_, v_lo_673_);
v___y_650_ = v___y_664_;
v___y_651_ = v___y_666_;
v___y_652_ = v___x_675_;
goto v___jp_649_;
}
}
v___jp_676_:
{
uint8_t v___x_683_; 
v___x_683_ = lean_nat_dec_le(v___y_682_, v___y_681_);
if (v___x_683_ == 0)
{
lean_dec(v___y_681_);
lean_inc(v___y_682_);
v___y_663_ = v___y_682_;
v___y_664_ = v___y_677_;
v___y_665_ = v___y_678_;
v___y_666_ = v___y_679_;
v___y_667_ = v___y_680_;
v___y_668_ = v___y_682_;
goto v___jp_662_;
}
else
{
v___y_663_ = v___y_682_;
v___y_664_ = v___y_677_;
v___y_665_ = v___y_678_;
v___y_666_ = v___y_679_;
v___y_667_ = v___y_680_;
v___y_668_ = v___y_681_;
goto v___jp_662_;
}
}
v___jp_684_:
{
lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_686_ = lean_box(0);
v___x_687_ = l_List_beq___at___00Lean_Parser_instBEqError_beq_spec__0(v_expected_660_, v___x_686_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v___x_688_ = lean_array_mk(v_expected_660_);
v___x_689_ = lean_array_get_size(v___x_688_);
v___x_690_ = lean_unsigned_to_nat(0u);
v___x_691_ = lean_nat_dec_eq(v___x_689_, v___x_690_);
if (v___x_691_ == 0)
{
lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v___x_692_ = lean_unsigned_to_nat(1u);
v___x_693_ = lean_nat_sub(v___x_689_, v___x_692_);
v___x_694_ = lean_nat_dec_le(v___x_690_, v___x_693_);
if (v___x_694_ == 0)
{
lean_inc(v___x_693_);
v___y_677_ = v___x_686_;
v___y_678_ = v___x_688_;
v___y_679_ = v___y_685_;
v___y_680_ = v___x_689_;
v___y_681_ = v___x_693_;
v___y_682_ = v___x_693_;
goto v___jp_676_;
}
else
{
v___y_677_ = v___x_686_;
v___y_678_ = v___x_688_;
v___y_679_ = v___y_685_;
v___y_680_ = v___x_689_;
v___y_681_ = v___x_693_;
v___y_682_ = v___x_690_;
goto v___jp_676_;
}
}
else
{
v___y_650_ = v___x_686_;
v___y_651_ = v___y_685_;
v___y_652_ = v___x_688_;
goto v___jp_649_;
}
}
else
{
lean_dec(v_expected_660_);
v___y_644_ = v___y_685_;
v___y_645_ = v___x_686_;
goto v___jp_643_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1(lean_object* v_n_700_, lean_object* v_as_701_, size_t v_lo_702_, size_t v_hi_703_, size_t v_i_704_, size_t v_k_705_, lean_object* v_hli_706_, lean_object* v_hik_707_, lean_object* v_hkh_708_, lean_object* v_hhn_709_){
_start:
{
lean_object* v___x_710_; 
v___x_710_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(v_as_701_, v_lo_702_, v_hi_703_, v_i_704_, v_k_705_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1___boxed(lean_object* v_n_711_, lean_object* v_as_712_, lean_object* v_lo_713_, lean_object* v_hi_714_, lean_object* v_i_715_, lean_object* v_k_716_, lean_object* v_hli_717_, lean_object* v_hik_718_, lean_object* v_hkh_719_, lean_object* v_hhn_720_){
_start:
{
size_t v_lo_boxed_721_; size_t v_hi_boxed_722_; size_t v_i_boxed_723_; size_t v_k_boxed_724_; lean_object* v_res_725_; 
v_lo_boxed_721_ = lean_unbox_usize(v_lo_713_);
lean_dec(v_lo_713_);
v_hi_boxed_722_ = lean_unbox_usize(v_hi_714_);
lean_dec(v_hi_714_);
v_i_boxed_723_ = lean_unbox_usize(v_i_715_);
lean_dec(v_i_715_);
v_k_boxed_724_ = lean_unbox_usize(v_k_716_);
lean_dec(v_k_716_);
v_res_725_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Parser_Error_toString_spec__1(v_n_711_, v_as_712_, v_lo_boxed_721_, v_hi_boxed_722_, v_i_boxed_723_, v_k_boxed_724_, v_hli_717_, v_hik_718_, v_hkh_719_, v_hhn_720_);
lean_dec(v_n_711_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Error_merge(lean_object* v_e_u2081_728_, lean_object* v_e_u2082_729_){
_start:
{
lean_object* v_unexpectedTk_730_; lean_object* v_unexpected_731_; lean_object* v_expected_732_; lean_object* v___y_734_; lean_object* v___x_746_; uint8_t v___x_747_; 
v_unexpectedTk_730_ = lean_ctor_get(v_e_u2082_729_, 0);
lean_inc(v_unexpectedTk_730_);
v_unexpected_731_ = lean_ctor_get(v_e_u2082_729_, 1);
lean_inc_ref(v_unexpected_731_);
v_expected_732_ = lean_ctor_get(v_e_u2082_729_, 2);
lean_inc(v_expected_732_);
lean_dec_ref(v_e_u2082_729_);
v___x_746_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_747_ = lean_string_dec_eq(v_unexpected_731_, v___x_746_);
if (v___x_747_ == 0)
{
v___y_734_ = v_unexpected_731_;
goto v___jp_733_;
}
else
{
lean_object* v_unexpected_748_; 
lean_dec_ref(v_unexpected_731_);
v_unexpected_748_ = lean_ctor_get(v_e_u2081_728_, 1);
lean_inc_ref(v_unexpected_748_);
v___y_734_ = v_unexpected_748_;
goto v___jp_733_;
}
v___jp_733_:
{
lean_object* v_expected_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_743_; 
v_expected_735_ = lean_ctor_get(v_e_u2081_728_, 2);
v_isSharedCheck_743_ = !lean_is_exclusive(v_e_u2081_728_);
if (v_isSharedCheck_743_ == 0)
{
lean_object* v_unused_744_; lean_object* v_unused_745_; 
v_unused_744_ = lean_ctor_get(v_e_u2081_728_, 1);
lean_dec(v_unused_744_);
v_unused_745_ = lean_ctor_get(v_e_u2081_728_, 0);
lean_dec(v_unused_745_);
v___x_737_ = v_e_u2081_728_;
v_isShared_738_ = v_isSharedCheck_743_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_expected_735_);
lean_dec(v_e_u2081_728_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_743_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; lean_object* v___x_741_; 
v___x_739_ = l_List_appendTR___redArg(v_expected_735_, v_expected_732_);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 2, v___x_739_);
lean_ctor_set(v___x_737_, 1, v___y_734_);
lean_ctor_set(v___x_737_, 0, v_unexpectedTk_730_);
v___x_741_ = v___x_737_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_unexpectedTk_730_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v___y_734_);
lean_ctor_set(v_reuseFailAlloc_742_, 2, v___x_739_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0(lean_object* v_x_749_, lean_object* v_x_750_){
_start:
{
if (!lean_is_scalar(v_x_749_))
{
if (!lean_is_scalar(v_x_750_))
{
lean_object* v_val_754_; lean_object* v_val_755_; uint8_t v_decide_756_; 
v_val_754_ = lean_ctor_get(v_x_749_, 0);
v_val_755_ = lean_ctor_get(v_x_750_, 0);
v_decide_756_ = lean_nat_dec_eq(v_val_754_, v_val_755_);
return v_decide_756_;
}
else
{
uint8_t v___x_753_; 
v___x_753_ = 0;
return v___x_753_;
}
}
else
{
if (!lean_is_scalar(v_x_750_))
{
uint8_t v___x_752_; 
v___x_752_ = 0;
return v___x_752_;
}
else
{
uint8_t v___x_751_; 
v___x_751_ = 1;
return v___x_751_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0___boxed(lean_object* v_x_757_, lean_object* v_x_758_){
_start:
{
uint8_t v_res_759_; lean_object* v_r_760_; 
v_res_759_ = l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0(v_x_757_, v_x_758_);
lean_dec(v_x_758_);
lean_dec(v_x_757_);
v_r_760_ = lean_box(v_res_759_);
return v_r_760_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(lean_object* v_xs_761_, lean_object* v_ys_762_, lean_object* v_x_763_){
_start:
{
lean_object* v_zero_764_; uint8_t v_isZero_765_; 
v_zero_764_ = lean_unsigned_to_nat(0u);
v_isZero_765_ = lean_nat_dec_eq(v_x_763_, v_zero_764_);
if (v_isZero_765_ == 1)
{
lean_dec(v_x_763_);
return v_isZero_765_;
}
else
{
lean_object* v_one_766_; lean_object* v_n_767_; lean_object* v___x_768_; lean_object* v___x_769_; uint8_t v___x_770_; 
v_one_766_ = lean_unsigned_to_nat(1u);
v_n_767_ = lean_nat_sub(v_x_763_, v_one_766_);
lean_dec(v_x_763_);
v___x_768_ = lean_array_fget_borrowed(v_xs_761_, v_n_767_);
v___x_769_ = lean_array_fget_borrowed(v_ys_762_, v_n_767_);
v___x_770_ = lean_string_dec_eq(v___x_768_, v___x_769_);
if (v___x_770_ == 0)
{
lean_dec(v_n_767_);
return v___x_770_;
}
else
{
v_x_763_ = v_n_767_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg___boxed(lean_object* v_xs_772_, lean_object* v_ys_773_, lean_object* v_x_774_){
_start:
{
uint8_t v_res_775_; lean_object* v_r_776_; 
v_res_775_ = l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(v_xs_772_, v_ys_773_, v_x_774_);
lean_dec_ref(v_ys_773_);
lean_dec_ref(v_xs_772_);
v_r_776_ = lean_box(v_res_775_);
return v_r_776_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqParserCacheKey_beq(lean_object* v_x_777_, lean_object* v_x_778_){
_start:
{
lean_object* v_toCacheableParserContext_779_; lean_object* v_parserName_780_; lean_object* v_pos_781_; lean_object* v_toCacheableParserContext_782_; lean_object* v_parserName_783_; lean_object* v_pos_784_; lean_object* v_prec_788_; lean_object* v_quotDepth_789_; uint8_t v_suppressInsideQuot_790_; lean_object* v_savedPos_x3f_791_; lean_object* v_forbiddenTks_792_; lean_object* v_prec_793_; lean_object* v_quotDepth_794_; uint8_t v_suppressInsideQuot_795_; lean_object* v_savedPos_x3f_796_; lean_object* v_forbiddenTks_797_; uint8_t v___x_807_; 
v_toCacheableParserContext_779_ = lean_ctor_get(v_x_777_, 0);
v_parserName_780_ = lean_ctor_get(v_x_777_, 1);
v_pos_781_ = lean_ctor_get(v_x_777_, 2);
v_toCacheableParserContext_782_ = lean_ctor_get(v_x_778_, 0);
v_parserName_783_ = lean_ctor_get(v_x_778_, 1);
v_pos_784_ = lean_ctor_get(v_x_778_, 2);
v_prec_788_ = lean_ctor_get(v_toCacheableParserContext_779_, 0);
v_quotDepth_789_ = lean_ctor_get(v_toCacheableParserContext_779_, 1);
v_suppressInsideQuot_790_ = lean_ctor_get_uint8(v_toCacheableParserContext_779_, sizeof(void*)*4);
v_savedPos_x3f_791_ = lean_ctor_get(v_toCacheableParserContext_779_, 2);
v_forbiddenTks_792_ = lean_ctor_get(v_toCacheableParserContext_779_, 3);
v_prec_793_ = lean_ctor_get(v_toCacheableParserContext_782_, 0);
v_quotDepth_794_ = lean_ctor_get(v_toCacheableParserContext_782_, 1);
v_suppressInsideQuot_795_ = lean_ctor_get_uint8(v_toCacheableParserContext_782_, sizeof(void*)*4);
v_savedPos_x3f_796_ = lean_ctor_get(v_toCacheableParserContext_782_, 2);
v_forbiddenTks_797_ = lean_ctor_get(v_toCacheableParserContext_782_, 3);
v___x_807_ = lean_nat_dec_eq(v_prec_788_, v_prec_793_);
if (v___x_807_ == 0)
{
return v___x_807_;
}
else
{
uint8_t v___x_808_; 
v___x_808_ = lean_nat_dec_eq(v_quotDepth_789_, v_quotDepth_794_);
if (v___x_808_ == 0)
{
return v___x_808_;
}
else
{
if (v_suppressInsideQuot_795_ == 0)
{
if (v_suppressInsideQuot_790_ == 0)
{
goto v___jp_798_;
}
else
{
return v_suppressInsideQuot_795_;
}
}
else
{
if (v_suppressInsideQuot_790_ == 0)
{
return v_suppressInsideQuot_790_;
}
else
{
goto v___jp_798_;
}
}
}
}
v___jp_785_:
{
uint8_t v___x_786_; 
v___x_786_ = lean_name_eq(v_parserName_780_, v_parserName_783_);
if (v___x_786_ == 0)
{
return v___x_786_;
}
else
{
uint8_t v_decide_787_; 
v_decide_787_ = lean_nat_dec_eq(v_pos_781_, v_pos_784_);
return v_decide_787_;
}
}
v___jp_798_:
{
uint8_t v___x_799_; 
v___x_799_ = l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0(v_savedPos_x3f_791_, v_savedPos_x3f_796_);
if (v___x_799_ == 0)
{
return v___x_799_;
}
else
{
size_t v___x_800_; size_t v___x_801_; uint8_t v___x_802_; 
v___x_800_ = lean_ptr_addr(v_forbiddenTks_792_);
v___x_801_ = lean_ptr_addr(v_forbiddenTks_797_);
v___x_802_ = lean_usize_dec_eq(v___x_800_, v___x_801_);
if (v___x_802_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_804_; uint8_t v___x_805_; 
v___x_803_ = lean_array_get_size(v_forbiddenTks_792_);
v___x_804_ = lean_array_get_size(v_forbiddenTks_797_);
v___x_805_ = lean_nat_dec_eq(v___x_803_, v___x_804_);
if (v___x_805_ == 0)
{
return v___x_805_;
}
else
{
uint8_t v___x_806_; 
v___x_806_ = l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(v_forbiddenTks_792_, v_forbiddenTks_797_, v___x_803_);
if (v___x_806_ == 0)
{
return v___x_806_;
}
else
{
goto v___jp_785_;
}
}
}
else
{
goto v___jp_785_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqParserCacheKey_beq___boxed(lean_object* v_x_809_, lean_object* v_x_810_){
_start:
{
uint8_t v_res_811_; lean_object* v_r_812_; 
v_res_811_ = l_Lean_Parser_instBEqParserCacheKey_beq(v_x_809_, v_x_810_);
lean_dec_ref(v_x_810_);
lean_dec_ref(v_x_809_);
v_r_812_ = lean_box(v_res_811_);
return v_r_812_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1(lean_object* v_xs_813_, lean_object* v_ys_814_, lean_object* v_hsz_815_, lean_object* v_x_816_, lean_object* v_x_817_){
_start:
{
uint8_t v___x_818_; 
v___x_818_ = l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(v_xs_813_, v_ys_814_, v_x_816_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___boxed(lean_object* v_xs_819_, lean_object* v_ys_820_, lean_object* v_hsz_821_, lean_object* v_x_822_, lean_object* v_x_823_){
_start:
{
uint8_t v_res_824_; lean_object* v_r_825_; 
v_res_824_ = l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1(v_xs_819_, v_ys_820_, v_hsz_821_, v_x_822_, v_x_823_);
lean_dec_ref(v_ys_820_);
lean_dec_ref(v_xs_819_);
v_r_825_ = lean_box(v_res_824_);
return v_r_825_;
}
}
LEAN_EXPORT uint64_t l_Lean_Parser_instHashableParserCacheKey___lam__0(lean_object* v_k_828_){
_start:
{
lean_object* v_parserName_829_; lean_object* v_pos_830_; uint64_t v___x_831_; 
v_parserName_829_ = lean_ctor_get(v_k_828_, 1);
v_pos_830_ = lean_ctor_get(v_k_828_, 2);
v___x_831_ = l_String_instHashableRaw_hash(v_pos_830_);
if (lean_obj_tag(v_parserName_829_) == 0)
{
uint64_t v___x_832_; uint64_t v___x_833_; 
v___x_832_ = 1723ULL;
v___x_833_ = lean_uint64_mix_hash(v___x_831_, v___x_832_);
return v___x_833_;
}
else
{
uint64_t v_hash_834_; uint64_t v___x_835_; 
v_hash_834_ = lean_ctor_get_uint64(v_parserName_829_, sizeof(void*)*2);
v___x_835_ = lean_uint64_mix_hash(v___x_831_, v_hash_834_);
return v___x_835_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instHashableParserCacheKey___lam__0___boxed(lean_object* v_k_836_){
_start:
{
uint64_t v_res_837_; lean_object* v_r_838_; 
v_res_837_ = l_Lean_Parser_instHashableParserCacheKey___lam__0(v_k_836_);
lean_dec_ref(v_k_836_);
v_r_838_ = lean_box_uint64(v_res_837_);
return v_r_838_;
}
}
static lean_object* _init_l_Lean_Parser_initCacheForInput___closed__0(void){
_start:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_841_ = lean_box(0);
v___x_842_ = lean_unsigned_to_nat(16u);
v___x_843_ = lean_mk_array(v___x_842_, v___x_841_);
return v___x_843_;
}
}
static lean_object* _init_l_Lean_Parser_initCacheForInput___closed__1(void){
_start:
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_844_ = lean_obj_once(&l_Lean_Parser_initCacheForInput___closed__0, &l_Lean_Parser_initCacheForInput___closed__0_once, _init_l_Lean_Parser_initCacheForInput___closed__0);
v___x_845_ = lean_unsigned_to_nat(0u);
v___x_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_845_);
lean_ctor_set(v___x_846_, 1, v___x_844_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_initCacheForInput(lean_object* v_input_847_){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_848_ = lean_string_utf8_byte_size(v_input_847_);
v___x_849_ = lean_unsigned_to_nat(1u);
v___x_850_ = lean_nat_add(v___x_848_, v___x_849_);
v___x_851_ = lean_unsigned_to_nat(0u);
v___x_852_ = lean_box(0);
v___x_853_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_853_, 0, v___x_850_);
lean_ctor_set(v___x_853_, 1, v___x_851_);
lean_ctor_set(v___x_853_, 2, v___x_852_);
v___x_854_ = lean_obj_once(&l_Lean_Parser_initCacheForInput___closed__1, &l_Lean_Parser_initCacheForInput___closed__1_once, _init_l_Lean_Parser_initCacheForInput___closed__1);
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v___x_853_);
lean_ctor_set(v___x_855_, 1, v___x_854_);
return v___x_855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_initCacheForInput___boxed(lean_object* v_input_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Lean_Parser_initCacheForInput(v_input_856_);
lean_dec_ref(v_input_856_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_toSubarray(lean_object* v_stack_858_){
_start:
{
lean_object* v_raw_859_; lean_object* v_drop_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v_raw_859_ = lean_ctor_get(v_stack_858_, 0);
lean_inc_ref(v_raw_859_);
v_drop_860_ = lean_ctor_get(v_stack_858_, 1);
lean_inc(v_drop_860_);
lean_dec_ref(v_stack_858_);
v___x_861_ = lean_array_get_size(v_raw_859_);
v___x_862_ = l_Array_toSubarray___redArg(v_raw_859_, v_drop_860_, v___x_861_);
return v___x_862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_size(lean_object* v_stack_869_){
_start:
{
lean_object* v_raw_870_; lean_object* v_drop_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v_raw_870_ = lean_ctor_get(v_stack_869_, 0);
v_drop_871_ = lean_ctor_get(v_stack_869_, 1);
v___x_872_ = lean_array_get_size(v_raw_870_);
v___x_873_ = lean_nat_sub(v___x_872_, v_drop_871_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_size___boxed(lean_object* v_stack_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_Lean_Parser_SyntaxStack_size(v_stack_874_);
lean_dec_ref(v_stack_874_);
return v_res_875_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_SyntaxStack_isEmpty(lean_object* v_stack_876_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; uint8_t v___x_879_; 
v___x_877_ = l_Lean_Parser_SyntaxStack_size(v_stack_876_);
v___x_878_ = lean_unsigned_to_nat(0u);
v___x_879_ = lean_nat_dec_eq(v___x_877_, v___x_878_);
lean_dec(v___x_877_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_isEmpty___boxed(lean_object* v_stack_880_){
_start:
{
uint8_t v_res_881_; lean_object* v_r_882_; 
v_res_881_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stack_880_);
lean_dec_ref(v_stack_880_);
v_r_882_ = lean_box(v_res_881_);
return v_r_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_shrink(lean_object* v_stack_883_, lean_object* v_n_884_){
_start:
{
lean_object* v_raw_885_; lean_object* v_drop_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_895_; 
v_raw_885_ = lean_ctor_get(v_stack_883_, 0);
v_drop_886_ = lean_ctor_get(v_stack_883_, 1);
v_isSharedCheck_895_ = !lean_is_exclusive(v_stack_883_);
if (v_isSharedCheck_895_ == 0)
{
v___x_888_ = v_stack_883_;
v_isShared_889_ = v_isSharedCheck_895_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_drop_886_);
lean_inc(v_raw_885_);
lean_dec(v_stack_883_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_895_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_893_; 
v___x_890_ = lean_nat_add(v_drop_886_, v_n_884_);
v___x_891_ = l_Array_shrink___redArg(v_raw_885_, v___x_890_);
lean_dec(v___x_890_);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 0, v___x_891_);
v___x_893_ = v___x_888_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v___x_891_);
lean_ctor_set(v_reuseFailAlloc_894_, 1, v_drop_886_);
v___x_893_ = v_reuseFailAlloc_894_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
return v___x_893_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_shrink___boxed(lean_object* v_stack_896_, lean_object* v_n_897_){
_start:
{
lean_object* v_res_898_; 
v_res_898_ = l_Lean_Parser_SyntaxStack_shrink(v_stack_896_, v_n_897_);
lean_dec(v_n_897_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_push(lean_object* v_stack_899_, lean_object* v_a_900_){
_start:
{
lean_object* v_raw_901_; lean_object* v_drop_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_910_; 
v_raw_901_ = lean_ctor_get(v_stack_899_, 0);
v_drop_902_ = lean_ctor_get(v_stack_899_, 1);
v_isSharedCheck_910_ = !lean_is_exclusive(v_stack_899_);
if (v_isSharedCheck_910_ == 0)
{
v___x_904_ = v_stack_899_;
v_isShared_905_ = v_isSharedCheck_910_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_drop_902_);
lean_inc(v_raw_901_);
lean_dec(v_stack_899_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_910_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_906_; lean_object* v___x_908_; 
v___x_906_ = lean_array_push(v_raw_901_, v_a_900_);
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 0, v___x_906_);
v___x_908_ = v___x_904_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v_drop_902_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
return v___x_908_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_pop(lean_object* v_stack_911_){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; uint8_t v___x_914_; 
v___x_912_ = lean_unsigned_to_nat(0u);
v___x_913_ = l_Lean_Parser_SyntaxStack_size(v_stack_911_);
v___x_914_ = lean_nat_dec_lt(v___x_912_, v___x_913_);
lean_dec(v___x_913_);
if (v___x_914_ == 0)
{
return v_stack_911_;
}
else
{
lean_object* v_raw_915_; lean_object* v_drop_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_924_; 
v_raw_915_ = lean_ctor_get(v_stack_911_, 0);
v_drop_916_ = lean_ctor_get(v_stack_911_, 1);
v_isSharedCheck_924_ = !lean_is_exclusive(v_stack_911_);
if (v_isSharedCheck_924_ == 0)
{
v___x_918_ = v_stack_911_;
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_drop_916_);
lean_inc(v_raw_915_);
lean_dec(v_stack_911_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_922_; 
v___x_920_ = lean_array_pop(v_raw_915_);
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 0, v___x_920_);
v___x_922_ = v___x_918_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v___x_920_);
lean_ctor_set(v_reuseFailAlloc_923_, 1, v_drop_916_);
v___x_922_ = v_reuseFailAlloc_923_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
return v___x_922_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_SyntaxStack_back_spec__0(lean_object* v_msg_925_){
_start:
{
lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_926_ = lean_box(0);
v___x_927_ = lean_panic_fn_borrowed(v___x_926_, v_msg_925_);
return v___x_927_;
}
}
static lean_object* _init_l_Lean_Parser_SyntaxStack_back___closed__3(void){
_start:
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_931_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_back___closed__2));
v___x_932_ = lean_unsigned_to_nat(4u);
v___x_933_ = lean_unsigned_to_nat(315u);
v___x_934_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_back___closed__1));
v___x_935_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_back___closed__0));
v___x_936_ = l_mkPanicMessageWithDecl(v___x_935_, v___x_934_, v___x_933_, v___x_932_, v___x_931_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_back(lean_object* v_stack_937_){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; uint8_t v___x_940_; 
v___x_938_ = lean_unsigned_to_nat(0u);
v___x_939_ = l_Lean_Parser_SyntaxStack_size(v_stack_937_);
v___x_940_ = lean_nat_dec_lt(v___x_938_, v___x_939_);
lean_dec(v___x_939_);
if (v___x_940_ == 0)
{
lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_941_ = lean_obj_once(&l_Lean_Parser_SyntaxStack_back___closed__3, &l_Lean_Parser_SyntaxStack_back___closed__3_once, _init_l_Lean_Parser_SyntaxStack_back___closed__3);
v___x_942_ = l_panic___at___00Lean_Parser_SyntaxStack_back_spec__0(v___x_941_);
return v___x_942_;
}
else
{
lean_object* v_raw_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v_raw_943_ = lean_ctor_get(v_stack_937_, 0);
v___x_944_ = lean_box(0);
v___x_945_ = lean_array_get_size(v_raw_943_);
v___x_946_ = lean_unsigned_to_nat(1u);
v___x_947_ = lean_nat_sub(v___x_945_, v___x_946_);
v___x_948_ = lean_array_get_borrowed(v___x_944_, v_raw_943_, v___x_947_);
lean_dec(v___x_947_);
lean_inc(v___x_948_);
return v___x_948_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_back___boxed(lean_object* v_stack_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_Lean_Parser_SyntaxStack_back(v_stack_949_);
lean_dec_ref(v_stack_949_);
return v_res_950_;
}
}
static lean_object* _init_l_Lean_Parser_SyntaxStack_get_x21___closed__2(void){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_953_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_get_x21___closed__1));
v___x_954_ = lean_unsigned_to_nat(4u);
v___x_955_ = lean_unsigned_to_nat(321u);
v___x_956_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_get_x21___closed__0));
v___x_957_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_back___closed__0));
v___x_958_ = l_mkPanicMessageWithDecl(v___x_957_, v___x_956_, v___x_955_, v___x_954_, v___x_953_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_get_x21(lean_object* v_stack_959_, lean_object* v_i_960_){
_start:
{
lean_object* v___x_961_; uint8_t v___x_962_; 
v___x_961_ = l_Lean_Parser_SyntaxStack_size(v_stack_959_);
v___x_962_ = lean_nat_dec_lt(v_i_960_, v___x_961_);
lean_dec(v___x_961_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = lean_obj_once(&l_Lean_Parser_SyntaxStack_get_x21___closed__2, &l_Lean_Parser_SyntaxStack_get_x21___closed__2_once, _init_l_Lean_Parser_SyntaxStack_get_x21___closed__2);
v___x_964_ = l_panic___at___00Lean_Parser_SyntaxStack_back_spec__0(v___x_963_);
return v___x_964_;
}
else
{
lean_object* v_raw_965_; lean_object* v_drop_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v_raw_965_ = lean_ctor_get(v_stack_959_, 0);
v_drop_966_ = lean_ctor_get(v_stack_959_, 1);
v___x_967_ = lean_box(0);
v___x_968_ = lean_nat_add(v_drop_966_, v_i_960_);
v___x_969_ = lean_array_get_borrowed(v___x_967_, v_raw_965_, v___x_968_);
lean_dec(v___x_968_);
lean_inc(v___x_969_);
return v___x_969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_get_x21___boxed(lean_object* v_stack_970_, lean_object* v_i_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_Lean_Parser_SyntaxStack_get_x21(v_stack_970_, v_i_971_);
lean_dec(v_i_971_);
lean_dec_ref(v_stack_970_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_extract(lean_object* v_stack_973_, lean_object* v_start_974_, lean_object* v_stop_975_){
_start:
{
lean_object* v_raw_976_; lean_object* v_drop_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; 
v_raw_976_ = lean_ctor_get(v_stack_973_, 0);
v_drop_977_ = lean_ctor_get(v_stack_973_, 1);
v___x_978_ = lean_nat_add(v_drop_977_, v_start_974_);
v___x_979_ = lean_nat_add(v_drop_977_, v_stop_975_);
v___x_980_ = l_Array_extract___redArg(v_raw_976_, v___x_978_, v___x_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_extract___boxed(lean_object* v_stack_981_, lean_object* v_start_982_, lean_object* v_stop_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Lean_Parser_SyntaxStack_extract(v_stack_981_, v_start_982_, v_stop_983_);
lean_dec(v_stop_983_);
lean_dec(v_start_982_);
lean_dec_ref(v_stack_981_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___private__1(lean_object* v_stack_985_, lean_object* v_stxs_986_){
_start:
{
lean_object* v_raw_987_; lean_object* v_drop_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_996_; 
v_raw_987_ = lean_ctor_get(v_stack_985_, 0);
v_drop_988_ = lean_ctor_get(v_stack_985_, 1);
v_isSharedCheck_996_ = !lean_is_exclusive(v_stack_985_);
if (v_isSharedCheck_996_ == 0)
{
v___x_990_ = v_stack_985_;
v_isShared_991_ = v_isSharedCheck_996_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_drop_988_);
lean_inc(v_raw_987_);
lean_dec(v_stack_985_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_996_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_992_; lean_object* v___x_994_; 
v___x_992_ = l_Array_append___redArg(v_raw_987_, v_stxs_986_);
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 0, v___x_992_);
v___x_994_ = v___x_990_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v___x_992_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v_drop_988_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___private__1___boxed(lean_object* v_stack_997_, lean_object* v_stxs_998_){
_start:
{
lean_object* v_res_999_; 
v_res_999_ = l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___private__1(v_stack_997_, v_stxs_998_);
lean_dec_ref(v_stxs_998_);
return v_res_999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0(lean_object* v_stack_1000_, lean_object* v_stxs_1001_){
_start:
{
lean_object* v_raw_1002_; lean_object* v_drop_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1011_; 
v_raw_1002_ = lean_ctor_get(v_stack_1000_, 0);
v_drop_1003_ = lean_ctor_get(v_stack_1000_, 1);
v_isSharedCheck_1011_ = !lean_is_exclusive(v_stack_1000_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1005_ = v_stack_1000_;
v_isShared_1006_ = v_isSharedCheck_1011_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_drop_1003_);
lean_inc(v_raw_1002_);
lean_dec(v_stack_1000_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1011_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v___x_1007_; lean_object* v___x_1009_; 
v___x_1007_ = l_Array_append___redArg(v_raw_1002_, v_stxs_1001_);
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 0, v___x_1007_);
v___x_1009_ = v___x_1005_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v___x_1007_);
lean_ctor_set(v_reuseFailAlloc_1010_, 1, v_drop_1003_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0___boxed(lean_object* v_stack_1012_, lean_object* v_stxs_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0(v_stack_1012_, v_stxs_1013_);
lean_dec_ref(v_stxs_1013_);
return v_res_1014_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_ParserState_hasError(lean_object* v_s_1017_){
_start:
{
lean_object* v_errorMsg_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; 
v_errorMsg_1018_ = lean_ctor_get(v_s_1017_, 4);
lean_inc(v_errorMsg_1018_);
lean_dec_ref(v_s_1017_);
v___x_1019_ = ((lean_object*)(l_Lean_Parser_instBEqError___closed__0));
v___x_1020_ = lean_box(0);
v___x_1021_ = l_instBEqOption_beq___redArg(v___x_1019_, v_errorMsg_1018_, v___x_1020_);
if (v___x_1021_ == 0)
{
uint8_t v___x_1022_; 
v___x_1022_ = 1;
return v___x_1022_;
}
else
{
uint8_t v___x_1023_; 
v___x_1023_ = 0;
return v___x_1023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_hasError___boxed(lean_object* v_s_1024_){
_start:
{
uint8_t v_res_1025_; lean_object* v_r_1026_; 
v_res_1025_ = l_Lean_Parser_ParserState_hasError(v_s_1024_);
v_r_1026_ = lean_box(v_res_1025_);
return v_r_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_stackSize(lean_object* v_s_1027_){
_start:
{
lean_object* v_stxStack_1028_; lean_object* v___x_1029_; 
v_stxStack_1028_ = lean_ctor_get(v_s_1027_, 0);
v___x_1029_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_stackSize___boxed(lean_object* v_s_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Lean_Parser_ParserState_stackSize(v_s_1030_);
lean_dec_ref(v_s_1030_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_restore(lean_object* v_s_1032_, lean_object* v_iniStackSz_1033_, lean_object* v_iniPos_1034_){
_start:
{
lean_object* v_stxStack_1035_; lean_object* v_lhsPrec_1036_; lean_object* v_cache_1037_; lean_object* v_recoveredErrors_1038_; lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1047_; 
v_stxStack_1035_ = lean_ctor_get(v_s_1032_, 0);
v_lhsPrec_1036_ = lean_ctor_get(v_s_1032_, 1);
v_cache_1037_ = lean_ctor_get(v_s_1032_, 3);
v_recoveredErrors_1038_ = lean_ctor_get(v_s_1032_, 5);
v_isSharedCheck_1047_ = !lean_is_exclusive(v_s_1032_);
if (v_isSharedCheck_1047_ == 0)
{
lean_object* v_unused_1048_; lean_object* v_unused_1049_; 
v_unused_1048_ = lean_ctor_get(v_s_1032_, 4);
lean_dec(v_unused_1048_);
v_unused_1049_ = lean_ctor_get(v_s_1032_, 2);
lean_dec(v_unused_1049_);
v___x_1040_ = v_s_1032_;
v_isShared_1041_ = v_isSharedCheck_1047_;
goto v_resetjp_1039_;
}
else
{
lean_inc(v_recoveredErrors_1038_);
lean_inc(v_cache_1037_);
lean_inc(v_lhsPrec_1036_);
lean_inc(v_stxStack_1035_);
lean_dec(v_s_1032_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1047_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1045_; 
v___x_1042_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_1035_, v_iniStackSz_1033_);
v___x_1043_ = lean_box(0);
if (v_isShared_1041_ == 0)
{
lean_ctor_set(v___x_1040_, 4, v___x_1043_);
lean_ctor_set(v___x_1040_, 2, v_iniPos_1034_);
lean_ctor_set(v___x_1040_, 0, v___x_1042_);
v___x_1045_ = v___x_1040_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___x_1042_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v_lhsPrec_1036_);
lean_ctor_set(v_reuseFailAlloc_1046_, 2, v_iniPos_1034_);
lean_ctor_set(v_reuseFailAlloc_1046_, 3, v_cache_1037_);
lean_ctor_set(v_reuseFailAlloc_1046_, 4, v___x_1043_);
lean_ctor_set(v_reuseFailAlloc_1046_, 5, v_recoveredErrors_1038_);
v___x_1045_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
return v___x_1045_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_restore___boxed(lean_object* v_s_1050_, lean_object* v_iniStackSz_1051_, lean_object* v_iniPos_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_Lean_Parser_ParserState_restore(v_s_1050_, v_iniStackSz_1051_, v_iniPos_1052_);
lean_dec(v_iniStackSz_1051_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setPos(lean_object* v_s_1054_, lean_object* v_pos_1055_){
_start:
{
lean_object* v_stxStack_1056_; lean_object* v_lhsPrec_1057_; lean_object* v_cache_1058_; lean_object* v_errorMsg_1059_; lean_object* v_recoveredErrors_1060_; lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1067_; 
v_stxStack_1056_ = lean_ctor_get(v_s_1054_, 0);
v_lhsPrec_1057_ = lean_ctor_get(v_s_1054_, 1);
v_cache_1058_ = lean_ctor_get(v_s_1054_, 3);
v_errorMsg_1059_ = lean_ctor_get(v_s_1054_, 4);
v_recoveredErrors_1060_ = lean_ctor_get(v_s_1054_, 5);
v_isSharedCheck_1067_ = !lean_is_exclusive(v_s_1054_);
if (v_isSharedCheck_1067_ == 0)
{
lean_object* v_unused_1068_; 
v_unused_1068_ = lean_ctor_get(v_s_1054_, 2);
lean_dec(v_unused_1068_);
v___x_1062_ = v_s_1054_;
v_isShared_1063_ = v_isSharedCheck_1067_;
goto v_resetjp_1061_;
}
else
{
lean_inc(v_recoveredErrors_1060_);
lean_inc(v_errorMsg_1059_);
lean_inc(v_cache_1058_);
lean_inc(v_lhsPrec_1057_);
lean_inc(v_stxStack_1056_);
lean_dec(v_s_1054_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1067_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v___x_1065_; 
if (v_isShared_1063_ == 0)
{
lean_ctor_set(v___x_1062_, 2, v_pos_1055_);
v___x_1065_ = v___x_1062_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v_stxStack_1056_);
lean_ctor_set(v_reuseFailAlloc_1066_, 1, v_lhsPrec_1057_);
lean_ctor_set(v_reuseFailAlloc_1066_, 2, v_pos_1055_);
lean_ctor_set(v_reuseFailAlloc_1066_, 3, v_cache_1058_);
lean_ctor_set(v_reuseFailAlloc_1066_, 4, v_errorMsg_1059_);
lean_ctor_set(v_reuseFailAlloc_1066_, 5, v_recoveredErrors_1060_);
v___x_1065_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
return v___x_1065_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setCache(lean_object* v_s_1069_, lean_object* v_cache_1070_){
_start:
{
lean_object* v_stxStack_1071_; lean_object* v_lhsPrec_1072_; lean_object* v_pos_1073_; lean_object* v_errorMsg_1074_; lean_object* v_recoveredErrors_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1082_; 
v_stxStack_1071_ = lean_ctor_get(v_s_1069_, 0);
v_lhsPrec_1072_ = lean_ctor_get(v_s_1069_, 1);
v_pos_1073_ = lean_ctor_get(v_s_1069_, 2);
v_errorMsg_1074_ = lean_ctor_get(v_s_1069_, 4);
v_recoveredErrors_1075_ = lean_ctor_get(v_s_1069_, 5);
v_isSharedCheck_1082_ = !lean_is_exclusive(v_s_1069_);
if (v_isSharedCheck_1082_ == 0)
{
lean_object* v_unused_1083_; 
v_unused_1083_ = lean_ctor_get(v_s_1069_, 3);
lean_dec(v_unused_1083_);
v___x_1077_ = v_s_1069_;
v_isShared_1078_ = v_isSharedCheck_1082_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_recoveredErrors_1075_);
lean_inc(v_errorMsg_1074_);
lean_inc(v_pos_1073_);
lean_inc(v_lhsPrec_1072_);
lean_inc(v_stxStack_1071_);
lean_dec(v_s_1069_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1082_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1080_; 
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 3, v_cache_1070_);
v___x_1080_ = v___x_1077_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v_stxStack_1071_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v_lhsPrec_1072_);
lean_ctor_set(v_reuseFailAlloc_1081_, 2, v_pos_1073_);
lean_ctor_set(v_reuseFailAlloc_1081_, 3, v_cache_1070_);
lean_ctor_set(v_reuseFailAlloc_1081_, 4, v_errorMsg_1074_);
lean_ctor_set(v_reuseFailAlloc_1081_, 5, v_recoveredErrors_1075_);
v___x_1080_ = v_reuseFailAlloc_1081_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
return v___x_1080_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_pushSyntax(lean_object* v_s_1084_, lean_object* v_n_1085_){
_start:
{
lean_object* v_stxStack_1086_; lean_object* v_lhsPrec_1087_; lean_object* v_pos_1088_; lean_object* v_cache_1089_; lean_object* v_errorMsg_1090_; lean_object* v_recoveredErrors_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1099_; 
v_stxStack_1086_ = lean_ctor_get(v_s_1084_, 0);
v_lhsPrec_1087_ = lean_ctor_get(v_s_1084_, 1);
v_pos_1088_ = lean_ctor_get(v_s_1084_, 2);
v_cache_1089_ = lean_ctor_get(v_s_1084_, 3);
v_errorMsg_1090_ = lean_ctor_get(v_s_1084_, 4);
v_recoveredErrors_1091_ = lean_ctor_get(v_s_1084_, 5);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_s_1084_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1093_ = v_s_1084_;
v_isShared_1094_ = v_isSharedCheck_1099_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_recoveredErrors_1091_);
lean_inc(v_errorMsg_1090_);
lean_inc(v_cache_1089_);
lean_inc(v_pos_1088_);
lean_inc(v_lhsPrec_1087_);
lean_inc(v_stxStack_1086_);
lean_dec(v_s_1084_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1099_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1095_; lean_object* v___x_1097_; 
v___x_1095_ = l_Lean_Parser_SyntaxStack_push(v_stxStack_1086_, v_n_1085_);
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 0, v___x_1095_);
v___x_1097_ = v___x_1093_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v_lhsPrec_1087_);
lean_ctor_set(v_reuseFailAlloc_1098_, 2, v_pos_1088_);
lean_ctor_set(v_reuseFailAlloc_1098_, 3, v_cache_1089_);
lean_ctor_set(v_reuseFailAlloc_1098_, 4, v_errorMsg_1090_);
lean_ctor_set(v_reuseFailAlloc_1098_, 5, v_recoveredErrors_1091_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_popSyntax(lean_object* v_s_1100_){
_start:
{
lean_object* v_stxStack_1101_; lean_object* v_lhsPrec_1102_; lean_object* v_pos_1103_; lean_object* v_cache_1104_; lean_object* v_errorMsg_1105_; lean_object* v_recoveredErrors_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1114_; 
v_stxStack_1101_ = lean_ctor_get(v_s_1100_, 0);
v_lhsPrec_1102_ = lean_ctor_get(v_s_1100_, 1);
v_pos_1103_ = lean_ctor_get(v_s_1100_, 2);
v_cache_1104_ = lean_ctor_get(v_s_1100_, 3);
v_errorMsg_1105_ = lean_ctor_get(v_s_1100_, 4);
v_recoveredErrors_1106_ = lean_ctor_get(v_s_1100_, 5);
v_isSharedCheck_1114_ = !lean_is_exclusive(v_s_1100_);
if (v_isSharedCheck_1114_ == 0)
{
v___x_1108_ = v_s_1100_;
v_isShared_1109_ = v_isSharedCheck_1114_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_recoveredErrors_1106_);
lean_inc(v_errorMsg_1105_);
lean_inc(v_cache_1104_);
lean_inc(v_pos_1103_);
lean_inc(v_lhsPrec_1102_);
lean_inc(v_stxStack_1101_);
lean_dec(v_s_1100_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1114_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
lean_object* v___x_1110_; lean_object* v___x_1112_; 
v___x_1110_ = l_Lean_Parser_SyntaxStack_pop(v_stxStack_1101_);
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 0, v___x_1110_);
v___x_1112_ = v___x_1108_;
goto v_reusejp_1111_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v___x_1110_);
lean_ctor_set(v_reuseFailAlloc_1113_, 1, v_lhsPrec_1102_);
lean_ctor_set(v_reuseFailAlloc_1113_, 2, v_pos_1103_);
lean_ctor_set(v_reuseFailAlloc_1113_, 3, v_cache_1104_);
lean_ctor_set(v_reuseFailAlloc_1113_, 4, v_errorMsg_1105_);
lean_ctor_set(v_reuseFailAlloc_1113_, 5, v_recoveredErrors_1106_);
v___x_1112_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1111_;
}
v_reusejp_1111_:
{
return v___x_1112_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_shrinkStack(lean_object* v_s_1115_, lean_object* v_iniStackSz_1116_){
_start:
{
lean_object* v_stxStack_1117_; lean_object* v_lhsPrec_1118_; lean_object* v_pos_1119_; lean_object* v_cache_1120_; lean_object* v_errorMsg_1121_; lean_object* v_recoveredErrors_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1130_; 
v_stxStack_1117_ = lean_ctor_get(v_s_1115_, 0);
v_lhsPrec_1118_ = lean_ctor_get(v_s_1115_, 1);
v_pos_1119_ = lean_ctor_get(v_s_1115_, 2);
v_cache_1120_ = lean_ctor_get(v_s_1115_, 3);
v_errorMsg_1121_ = lean_ctor_get(v_s_1115_, 4);
v_recoveredErrors_1122_ = lean_ctor_get(v_s_1115_, 5);
v_isSharedCheck_1130_ = !lean_is_exclusive(v_s_1115_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1124_ = v_s_1115_;
v_isShared_1125_ = v_isSharedCheck_1130_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_recoveredErrors_1122_);
lean_inc(v_errorMsg_1121_);
lean_inc(v_cache_1120_);
lean_inc(v_pos_1119_);
lean_inc(v_lhsPrec_1118_);
lean_inc(v_stxStack_1117_);
lean_dec(v_s_1115_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1130_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1126_; lean_object* v___x_1128_; 
v___x_1126_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_1117_, v_iniStackSz_1116_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 0, v___x_1126_);
v___x_1128_ = v___x_1124_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v___x_1126_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v_lhsPrec_1118_);
lean_ctor_set(v_reuseFailAlloc_1129_, 2, v_pos_1119_);
lean_ctor_set(v_reuseFailAlloc_1129_, 3, v_cache_1120_);
lean_ctor_set(v_reuseFailAlloc_1129_, 4, v_errorMsg_1121_);
lean_ctor_set(v_reuseFailAlloc_1129_, 5, v_recoveredErrors_1122_);
v___x_1128_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
return v___x_1128_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_shrinkStack___boxed(lean_object* v_s_1131_, lean_object* v_iniStackSz_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Lean_Parser_ParserState_shrinkStack(v_s_1131_, v_iniStackSz_1132_);
lean_dec(v_iniStackSz_1132_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next(lean_object* v_s_1134_, lean_object* v_c_1135_, lean_object* v_pos_1136_){
_start:
{
lean_object* v_toInputContext_1137_; lean_object* v_stxStack_1138_; lean_object* v_lhsPrec_1139_; lean_object* v_cache_1140_; lean_object* v_errorMsg_1141_; lean_object* v_recoveredErrors_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1151_; 
v_toInputContext_1137_ = lean_ctor_get(v_c_1135_, 0);
v_stxStack_1138_ = lean_ctor_get(v_s_1134_, 0);
v_lhsPrec_1139_ = lean_ctor_get(v_s_1134_, 1);
v_cache_1140_ = lean_ctor_get(v_s_1134_, 3);
v_errorMsg_1141_ = lean_ctor_get(v_s_1134_, 4);
v_recoveredErrors_1142_ = lean_ctor_get(v_s_1134_, 5);
v_isSharedCheck_1151_ = !lean_is_exclusive(v_s_1134_);
if (v_isSharedCheck_1151_ == 0)
{
lean_object* v_unused_1152_; 
v_unused_1152_ = lean_ctor_get(v_s_1134_, 2);
lean_dec(v_unused_1152_);
v___x_1144_ = v_s_1134_;
v_isShared_1145_ = v_isSharedCheck_1151_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_recoveredErrors_1142_);
lean_inc(v_errorMsg_1141_);
lean_inc(v_cache_1140_);
lean_inc(v_lhsPrec_1139_);
lean_inc(v_stxStack_1138_);
lean_dec(v_s_1134_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1151_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v_inputString_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
v_inputString_1146_ = lean_ctor_get(v_toInputContext_1137_, 0);
v___x_1147_ = lean_string_utf8_next(v_inputString_1146_, v_pos_1136_);
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 2, v___x_1147_);
v___x_1149_ = v___x_1144_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_stxStack_1138_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v_lhsPrec_1139_);
lean_ctor_set(v_reuseFailAlloc_1150_, 2, v___x_1147_);
lean_ctor_set(v_reuseFailAlloc_1150_, 3, v_cache_1140_);
lean_ctor_set(v_reuseFailAlloc_1150_, 4, v_errorMsg_1141_);
lean_ctor_set(v_reuseFailAlloc_1150_, 5, v_recoveredErrors_1142_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next___boxed(lean_object* v_s_1153_, lean_object* v_c_1154_, lean_object* v_pos_1155_){
_start:
{
lean_object* v_res_1156_; 
v_res_1156_ = l_Lean_Parser_ParserState_next(v_s_1153_, v_c_1154_, v_pos_1155_);
lean_dec(v_pos_1155_);
lean_dec_ref(v_c_1154_);
return v_res_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___redArg(lean_object* v_s_1157_, lean_object* v_c_1158_, lean_object* v_pos_1159_){
_start:
{
lean_object* v_toInputContext_1160_; lean_object* v_stxStack_1161_; lean_object* v_lhsPrec_1162_; lean_object* v_cache_1163_; lean_object* v_errorMsg_1164_; lean_object* v_recoveredErrors_1165_; lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1174_; 
v_toInputContext_1160_ = lean_ctor_get(v_c_1158_, 0);
v_stxStack_1161_ = lean_ctor_get(v_s_1157_, 0);
v_lhsPrec_1162_ = lean_ctor_get(v_s_1157_, 1);
v_cache_1163_ = lean_ctor_get(v_s_1157_, 3);
v_errorMsg_1164_ = lean_ctor_get(v_s_1157_, 4);
v_recoveredErrors_1165_ = lean_ctor_get(v_s_1157_, 5);
v_isSharedCheck_1174_ = !lean_is_exclusive(v_s_1157_);
if (v_isSharedCheck_1174_ == 0)
{
lean_object* v_unused_1175_; 
v_unused_1175_ = lean_ctor_get(v_s_1157_, 2);
lean_dec(v_unused_1175_);
v___x_1167_ = v_s_1157_;
v_isShared_1168_ = v_isSharedCheck_1174_;
goto v_resetjp_1166_;
}
else
{
lean_inc(v_recoveredErrors_1165_);
lean_inc(v_errorMsg_1164_);
lean_inc(v_cache_1163_);
lean_inc(v_lhsPrec_1162_);
lean_inc(v_stxStack_1161_);
lean_dec(v_s_1157_);
v___x_1167_ = lean_box(0);
v_isShared_1168_ = v_isSharedCheck_1174_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
lean_object* v_inputString_1169_; lean_object* v___x_1170_; lean_object* v___x_1172_; 
v_inputString_1169_ = lean_ctor_get(v_toInputContext_1160_, 0);
v___x_1170_ = lean_string_utf8_next_fast(v_inputString_1169_, v_pos_1159_);
if (v_isShared_1168_ == 0)
{
lean_ctor_set(v___x_1167_, 2, v___x_1170_);
v___x_1172_ = v___x_1167_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v_stxStack_1161_);
lean_ctor_set(v_reuseFailAlloc_1173_, 1, v_lhsPrec_1162_);
lean_ctor_set(v_reuseFailAlloc_1173_, 2, v___x_1170_);
lean_ctor_set(v_reuseFailAlloc_1173_, 3, v_cache_1163_);
lean_ctor_set(v_reuseFailAlloc_1173_, 4, v_errorMsg_1164_);
lean_ctor_set(v_reuseFailAlloc_1173_, 5, v_recoveredErrors_1165_);
v___x_1172_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
return v___x_1172_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___redArg___boxed(lean_object* v_s_1176_, lean_object* v_c_1177_, lean_object* v_pos_1178_){
_start:
{
lean_object* v_res_1179_; 
v_res_1179_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1176_, v_c_1177_, v_pos_1178_);
lean_dec(v_pos_1178_);
lean_dec_ref(v_c_1177_);
return v_res_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27(lean_object* v_s_1180_, lean_object* v_c_1181_, lean_object* v_pos_1182_, lean_object* v_h_1183_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1180_, v_c_1181_, v_pos_1182_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___boxed(lean_object* v_s_1185_, lean_object* v_c_1186_, lean_object* v_pos_1187_, lean_object* v_h_1188_){
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l_Lean_Parser_ParserState_next_x27(v_s_1185_, v_c_1186_, v_pos_1187_, v_h_1188_);
lean_dec(v_pos_1187_);
lean_dec_ref(v_c_1186_);
return v_res_1189_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0(lean_object* v_x_1190_, lean_object* v_x_1191_){
_start:
{
if (!lean_is_scalar(v_x_1190_))
{
if (!lean_is_scalar(v_x_1191_))
{
lean_object* v_val_1195_; lean_object* v_val_1196_; uint8_t v___x_1197_; 
v_val_1195_ = lean_ctor_get(v_x_1190_, 0);
v_val_1196_ = lean_ctor_get(v_x_1191_, 0);
v___x_1197_ = l_Lean_Parser_instBEqError_beq(v_val_1195_, v_val_1196_);
return v___x_1197_;
}
else
{
uint8_t v___x_1194_; 
v___x_1194_ = 0;
return v___x_1194_;
}
}
else
{
if (!lean_is_scalar(v_x_1191_))
{
uint8_t v___x_1193_; 
v___x_1193_ = 0;
return v___x_1193_;
}
else
{
uint8_t v___x_1192_; 
v___x_1192_ = 1;
return v___x_1192_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0___boxed(lean_object* v_x_1198_, lean_object* v_x_1199_){
_start:
{
uint8_t v_res_1200_; lean_object* v_r_1201_; 
v_res_1200_ = l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0(v_x_1198_, v_x_1199_);
lean_dec(v_x_1199_);
lean_dec(v_x_1198_);
v_r_1201_ = lean_box(v_res_1200_);
return v_r_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkNode(lean_object* v_s_1202_, lean_object* v_k_1203_, lean_object* v_iniStackSz_1204_){
_start:
{
lean_object* v_stxStack_1205_; lean_object* v_lhsPrec_1206_; lean_object* v_pos_1207_; lean_object* v_cache_1208_; lean_object* v_errorMsg_1209_; lean_object* v_recoveredErrors_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1231_; 
v_stxStack_1205_ = lean_ctor_get(v_s_1202_, 0);
v_lhsPrec_1206_ = lean_ctor_get(v_s_1202_, 1);
v_pos_1207_ = lean_ctor_get(v_s_1202_, 2);
v_cache_1208_ = lean_ctor_get(v_s_1202_, 3);
v_errorMsg_1209_ = lean_ctor_get(v_s_1202_, 4);
v_recoveredErrors_1210_ = lean_ctor_get(v_s_1202_, 5);
v_isSharedCheck_1231_ = !lean_is_exclusive(v_s_1202_);
if (v_isSharedCheck_1231_ == 0)
{
v___x_1212_ = v_s_1202_;
v_isShared_1213_ = v_isSharedCheck_1231_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_recoveredErrors_1210_);
lean_inc(v_errorMsg_1209_);
lean_inc(v_cache_1208_);
lean_inc(v_pos_1207_);
lean_inc(v_lhsPrec_1206_);
lean_inc(v_stxStack_1205_);
lean_dec(v_s_1202_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1231_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___x_1224_; uint8_t v___x_1225_; 
v___x_1224_ = lean_box(0);
v___x_1225_ = l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0(v_errorMsg_1209_, v___x_1224_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1226_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_1205_);
v___x_1227_ = lean_nat_dec_eq(v___x_1226_, v_iniStackSz_1204_);
lean_dec(v___x_1226_);
if (v___x_1227_ == 0)
{
goto v___jp_1214_;
}
else
{
lean_object* v___x_1228_; lean_object* v_stack_1229_; lean_object* v___x_1230_; 
lean_del_object(v___x_1212_);
lean_dec(v_k_1203_);
v___x_1228_ = lean_box(0);
v_stack_1229_ = l_Lean_Parser_SyntaxStack_push(v_stxStack_1205_, v___x_1228_);
v___x_1230_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1230_, 0, v_stack_1229_);
lean_ctor_set(v___x_1230_, 1, v_lhsPrec_1206_);
lean_ctor_set(v___x_1230_, 2, v_pos_1207_);
lean_ctor_set(v___x_1230_, 3, v_cache_1208_);
lean_ctor_set(v___x_1230_, 4, v_errorMsg_1209_);
lean_ctor_set(v___x_1230_, 5, v_recoveredErrors_1210_);
return v___x_1230_;
}
}
else
{
goto v___jp_1214_;
}
v___jp_1214_:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v_newNode_1218_; lean_object* v_stack_1219_; lean_object* v_stack_1220_; lean_object* v___x_1222_; 
v___x_1215_ = lean_box(2);
v___x_1216_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_1205_);
v___x_1217_ = l_Lean_Parser_SyntaxStack_extract(v_stxStack_1205_, v_iniStackSz_1204_, v___x_1216_);
lean_dec(v___x_1216_);
v_newNode_1218_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_newNode_1218_, 0, v___x_1215_);
lean_ctor_set(v_newNode_1218_, 1, v_k_1203_);
lean_ctor_set(v_newNode_1218_, 2, v___x_1217_);
v_stack_1219_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_1205_, v_iniStackSz_1204_);
v_stack_1220_ = l_Lean_Parser_SyntaxStack_push(v_stack_1219_, v_newNode_1218_);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 0, v_stack_1220_);
v___x_1222_ = v___x_1212_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_stack_1220_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_lhsPrec_1206_);
lean_ctor_set(v_reuseFailAlloc_1223_, 2, v_pos_1207_);
lean_ctor_set(v_reuseFailAlloc_1223_, 3, v_cache_1208_);
lean_ctor_set(v_reuseFailAlloc_1223_, 4, v_errorMsg_1209_);
lean_ctor_set(v_reuseFailAlloc_1223_, 5, v_recoveredErrors_1210_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
return v___x_1222_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkNode___boxed(lean_object* v_s_1232_, lean_object* v_k_1233_, lean_object* v_iniStackSz_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_Lean_Parser_ParserState_mkNode(v_s_1232_, v_k_1233_, v_iniStackSz_1234_);
lean_dec(v_iniStackSz_1234_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkTrailingNode(lean_object* v_s_1236_, lean_object* v_k_1237_, lean_object* v_iniStackSz_1238_){
_start:
{
lean_object* v_stxStack_1239_; lean_object* v_lhsPrec_1240_; lean_object* v_pos_1241_; lean_object* v_cache_1242_; lean_object* v_errorMsg_1243_; lean_object* v_recoveredErrors_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1259_; 
v_stxStack_1239_ = lean_ctor_get(v_s_1236_, 0);
v_lhsPrec_1240_ = lean_ctor_get(v_s_1236_, 1);
v_pos_1241_ = lean_ctor_get(v_s_1236_, 2);
v_cache_1242_ = lean_ctor_get(v_s_1236_, 3);
v_errorMsg_1243_ = lean_ctor_get(v_s_1236_, 4);
v_recoveredErrors_1244_ = lean_ctor_get(v_s_1236_, 5);
v_isSharedCheck_1259_ = !lean_is_exclusive(v_s_1236_);
if (v_isSharedCheck_1259_ == 0)
{
v___x_1246_ = v_s_1236_;
v_isShared_1247_ = v_isSharedCheck_1259_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_recoveredErrors_1244_);
lean_inc(v_errorMsg_1243_);
lean_inc(v_cache_1242_);
lean_inc(v_pos_1241_);
lean_inc(v_lhsPrec_1240_);
lean_inc(v_stxStack_1239_);
lean_dec(v_s_1236_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1259_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v_newNode_1253_; lean_object* v_stack_1254_; lean_object* v_stack_1255_; lean_object* v___x_1257_; 
v___x_1248_ = lean_box(2);
v___x_1249_ = lean_unsigned_to_nat(1u);
v___x_1250_ = lean_nat_sub(v_iniStackSz_1238_, v___x_1249_);
v___x_1251_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_1239_);
v___x_1252_ = l_Lean_Parser_SyntaxStack_extract(v_stxStack_1239_, v___x_1250_, v___x_1251_);
lean_dec(v___x_1251_);
v_newNode_1253_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_newNode_1253_, 0, v___x_1248_);
lean_ctor_set(v_newNode_1253_, 1, v_k_1237_);
lean_ctor_set(v_newNode_1253_, 2, v___x_1252_);
v_stack_1254_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_1239_, v___x_1250_);
lean_dec(v___x_1250_);
v_stack_1255_ = l_Lean_Parser_SyntaxStack_push(v_stack_1254_, v_newNode_1253_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 0, v_stack_1255_);
v___x_1257_ = v___x_1246_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v_stack_1255_);
lean_ctor_set(v_reuseFailAlloc_1258_, 1, v_lhsPrec_1240_);
lean_ctor_set(v_reuseFailAlloc_1258_, 2, v_pos_1241_);
lean_ctor_set(v_reuseFailAlloc_1258_, 3, v_cache_1242_);
lean_ctor_set(v_reuseFailAlloc_1258_, 4, v_errorMsg_1243_);
lean_ctor_set(v_reuseFailAlloc_1258_, 5, v_recoveredErrors_1244_);
v___x_1257_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
return v___x_1257_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkTrailingNode___boxed(lean_object* v_s_1260_, lean_object* v_k_1261_, lean_object* v_iniStackSz_1262_){
_start:
{
lean_object* v_res_1263_; 
v_res_1263_ = l_Lean_Parser_ParserState_mkTrailingNode(v_s_1260_, v_k_1261_, v_iniStackSz_1262_);
lean_dec(v_iniStackSz_1262_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_allErrors(lean_object* v_s_1266_){
_start:
{
lean_object* v_errorMsg_1267_; 
v_errorMsg_1267_ = lean_ctor_get(v_s_1266_, 4);
if (!lean_is_scalar(v_errorMsg_1267_))
{
lean_object* v_stxStack_1271_; lean_object* v_pos_1272_; lean_object* v_recoveredErrors_1273_; lean_object* v_val_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
lean_inc_ref(v_errorMsg_1267_);
v_stxStack_1271_ = lean_ctor_get(v_s_1266_, 0);
lean_inc_ref(v_stxStack_1271_);
v_pos_1272_ = lean_ctor_get(v_s_1266_, 2);
lean_inc(v_pos_1272_);
v_recoveredErrors_1273_ = lean_ctor_get(v_s_1266_, 5);
lean_inc_ref(v_recoveredErrors_1273_);
lean_dec_ref(v_s_1266_);
v_val_1274_ = lean_ctor_get(v_errorMsg_1267_, 0);
lean_inc(v_val_1274_);
lean_dec_ref_known(v_errorMsg_1267_, 1);
v___x_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1275_, 0, v_stxStack_1271_);
lean_ctor_set(v___x_1275_, 1, v_val_1274_);
v___x_1276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1276_, 0, v_pos_1272_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = lean_unsigned_to_nat(1u);
v___x_1278_ = lean_mk_empty_array_with_capacity(v___x_1277_);
v___x_1279_ = lean_array_push(v___x_1278_, v___x_1276_);
v___x_1280_ = l_Array_append___redArg(v_recoveredErrors_1273_, v___x_1279_);
lean_dec_ref(v___x_1279_);
return v___x_1280_;
}
else
{
lean_object* v_recoveredErrors_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
v_recoveredErrors_1268_ = lean_ctor_get(v_s_1266_, 5);
lean_inc_ref(v_recoveredErrors_1268_);
lean_dec_ref(v_s_1266_);
v___x_1269_ = ((lean_object*)(l_Lean_Parser_ParserState_allErrors___closed__0));
v___x_1270_ = l_Array_append___redArg(v_recoveredErrors_1268_, v___x_1269_);
return v___x_1270_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setError(lean_object* v_s_1281_, lean_object* v_e_1282_){
_start:
{
lean_object* v_stxStack_1283_; lean_object* v_lhsPrec_1284_; lean_object* v_pos_1285_; lean_object* v_cache_1286_; lean_object* v_recoveredErrors_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1295_; 
v_stxStack_1283_ = lean_ctor_get(v_s_1281_, 0);
v_lhsPrec_1284_ = lean_ctor_get(v_s_1281_, 1);
v_pos_1285_ = lean_ctor_get(v_s_1281_, 2);
v_cache_1286_ = lean_ctor_get(v_s_1281_, 3);
v_recoveredErrors_1287_ = lean_ctor_get(v_s_1281_, 5);
v_isSharedCheck_1295_ = !lean_is_exclusive(v_s_1281_);
if (v_isSharedCheck_1295_ == 0)
{
lean_object* v_unused_1296_; 
v_unused_1296_ = lean_ctor_get(v_s_1281_, 4);
lean_dec(v_unused_1296_);
v___x_1289_ = v_s_1281_;
v_isShared_1290_ = v_isSharedCheck_1295_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_recoveredErrors_1287_);
lean_inc(v_cache_1286_);
lean_inc(v_pos_1285_);
lean_inc(v_lhsPrec_1284_);
lean_inc(v_stxStack_1283_);
lean_dec(v_s_1281_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1295_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1291_; lean_object* v___x_1293_; 
v___x_1291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1291_, 0, v_e_1282_);
if (v_isShared_1290_ == 0)
{
lean_ctor_set(v___x_1289_, 4, v___x_1291_);
v___x_1293_ = v___x_1289_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v_stxStack_1283_);
lean_ctor_set(v_reuseFailAlloc_1294_, 1, v_lhsPrec_1284_);
lean_ctor_set(v_reuseFailAlloc_1294_, 2, v_pos_1285_);
lean_ctor_set(v_reuseFailAlloc_1294_, 3, v_cache_1286_);
lean_ctor_set(v_reuseFailAlloc_1294_, 4, v___x_1291_);
lean_ctor_set(v_reuseFailAlloc_1294_, 5, v_recoveredErrors_1287_);
v___x_1293_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
return v___x_1293_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkError(lean_object* v_s_1297_, lean_object* v_msg_1298_){
_start:
{
lean_object* v_stxStack_1299_; lean_object* v_lhsPrec_1300_; lean_object* v_pos_1301_; lean_object* v_cache_1302_; lean_object* v_recoveredErrors_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1317_; 
v_stxStack_1299_ = lean_ctor_get(v_s_1297_, 0);
v_lhsPrec_1300_ = lean_ctor_get(v_s_1297_, 1);
v_pos_1301_ = lean_ctor_get(v_s_1297_, 2);
v_cache_1302_ = lean_ctor_get(v_s_1297_, 3);
v_recoveredErrors_1303_ = lean_ctor_get(v_s_1297_, 5);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_s_1297_);
if (v_isSharedCheck_1317_ == 0)
{
lean_object* v_unused_1318_; 
v_unused_1318_ = lean_ctor_get(v_s_1297_, 4);
lean_dec(v_unused_1318_);
v___x_1305_ = v_s_1297_;
v_isShared_1306_ = v_isSharedCheck_1317_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_recoveredErrors_1303_);
lean_inc(v_cache_1302_);
lean_inc(v_pos_1301_);
lean_inc(v_lhsPrec_1300_);
lean_inc(v_stxStack_1299_);
lean_dec(v_s_1297_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1317_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1307_ = lean_box(0);
v___x_1308_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1309_ = lean_box(0);
v___x_1310_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1310_, 0, v_msg_1298_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
v___x_1311_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1307_);
lean_ctor_set(v___x_1311_, 1, v___x_1308_);
lean_ctor_set(v___x_1311_, 2, v___x_1310_);
v___x_1312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1312_, 0, v___x_1311_);
if (v_isShared_1306_ == 0)
{
lean_ctor_set(v___x_1305_, 4, v___x_1312_);
v___x_1314_ = v___x_1305_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_stxStack_1299_);
lean_ctor_set(v_reuseFailAlloc_1316_, 1, v_lhsPrec_1300_);
lean_ctor_set(v_reuseFailAlloc_1316_, 2, v_pos_1301_);
lean_ctor_set(v_reuseFailAlloc_1316_, 3, v_cache_1302_);
lean_ctor_set(v_reuseFailAlloc_1316_, 4, v___x_1312_);
lean_ctor_set(v_reuseFailAlloc_1316_, 5, v_recoveredErrors_1303_);
v___x_1314_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1315_; 
v___x_1315_ = l_Lean_Parser_ParserState_pushSyntax(v___x_1314_, v___x_1307_);
return v___x_1315_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedError(lean_object* v_s_1319_, lean_object* v_msg_1320_, lean_object* v_expected_1321_, uint8_t v_pushMissing_1322_){
_start:
{
lean_object* v_stxStack_1323_; lean_object* v_lhsPrec_1324_; lean_object* v_pos_1325_; lean_object* v_cache_1326_; lean_object* v_recoveredErrors_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1338_; 
v_stxStack_1323_ = lean_ctor_get(v_s_1319_, 0);
v_lhsPrec_1324_ = lean_ctor_get(v_s_1319_, 1);
v_pos_1325_ = lean_ctor_get(v_s_1319_, 2);
v_cache_1326_ = lean_ctor_get(v_s_1319_, 3);
v_recoveredErrors_1327_ = lean_ctor_get(v_s_1319_, 5);
v_isSharedCheck_1338_ = !lean_is_exclusive(v_s_1319_);
if (v_isSharedCheck_1338_ == 0)
{
lean_object* v_unused_1339_; 
v_unused_1339_ = lean_ctor_get(v_s_1319_, 4);
lean_dec(v_unused_1339_);
v___x_1329_ = v_s_1319_;
v_isShared_1330_ = v_isSharedCheck_1338_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_recoveredErrors_1327_);
lean_inc(v_cache_1326_);
lean_inc(v_pos_1325_);
lean_inc(v_lhsPrec_1324_);
lean_inc(v_stxStack_1323_);
lean_dec(v_s_1319_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1338_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v_s_1335_; 
v___x_1331_ = lean_box(0);
v___x_1332_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
lean_ctor_set(v___x_1332_, 1, v_msg_1320_);
lean_ctor_set(v___x_1332_, 2, v_expected_1321_);
v___x_1333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1332_);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 4, v___x_1333_);
v_s_1335_ = v___x_1329_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_stxStack_1323_);
lean_ctor_set(v_reuseFailAlloc_1337_, 1, v_lhsPrec_1324_);
lean_ctor_set(v_reuseFailAlloc_1337_, 2, v_pos_1325_);
lean_ctor_set(v_reuseFailAlloc_1337_, 3, v_cache_1326_);
lean_ctor_set(v_reuseFailAlloc_1337_, 4, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1337_, 5, v_recoveredErrors_1327_);
v_s_1335_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
if (v_pushMissing_1322_ == 0)
{
return v_s_1335_;
}
else
{
lean_object* v___x_1336_; 
v___x_1336_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1335_, v___x_1331_);
return v___x_1336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedError___boxed(lean_object* v_s_1340_, lean_object* v_msg_1341_, lean_object* v_expected_1342_, lean_object* v_pushMissing_1343_){
_start:
{
uint8_t v_pushMissing_boxed_1344_; lean_object* v_res_1345_; 
v_pushMissing_boxed_1344_ = lean_unbox(v_pushMissing_1343_);
v_res_1345_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1340_, v_msg_1341_, v_expected_1342_, v_pushMissing_boxed_1344_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkEOIError(lean_object* v_s_1347_, lean_object* v_expected_1348_){
_start:
{
lean_object* v___x_1349_; uint8_t v___x_1350_; lean_object* v___x_1351_; 
v___x_1349_ = ((lean_object*)(l_Lean_Parser_ParserState_mkEOIError___closed__0));
v___x_1350_ = 1;
v___x_1351_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1347_, v___x_1349_, v_expected_1348_, v___x_1350_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorsAt(lean_object* v_s_1352_, lean_object* v_ex_1353_, lean_object* v_pos_1354_, lean_object* v_initStackSz_x3f_1355_){
_start:
{
lean_object* v_s_1357_; lean_object* v_s_1376_; 
v_s_1376_ = l_Lean_Parser_ParserState_setPos(v_s_1352_, v_pos_1354_);
if (lean_obj_tag(v_initStackSz_x3f_1355_) == 1)
{
lean_object* v_val_1377_; lean_object* v_s_1378_; 
v_val_1377_ = lean_ctor_get(v_initStackSz_x3f_1355_, 0);
v_s_1378_ = l_Lean_Parser_ParserState_shrinkStack(v_s_1376_, v_val_1377_);
v_s_1357_ = v_s_1378_;
goto v___jp_1356_;
}
else
{
v_s_1357_ = v_s_1376_;
goto v___jp_1356_;
}
v___jp_1356_:
{
lean_object* v_stxStack_1358_; lean_object* v_lhsPrec_1359_; lean_object* v_pos_1360_; lean_object* v_cache_1361_; lean_object* v_recoveredErrors_1362_; lean_object* v___x_1364_; uint8_t v_isShared_1365_; uint8_t v_isSharedCheck_1374_; 
v_stxStack_1358_ = lean_ctor_get(v_s_1357_, 0);
v_lhsPrec_1359_ = lean_ctor_get(v_s_1357_, 1);
v_pos_1360_ = lean_ctor_get(v_s_1357_, 2);
v_cache_1361_ = lean_ctor_get(v_s_1357_, 3);
v_recoveredErrors_1362_ = lean_ctor_get(v_s_1357_, 5);
v_isSharedCheck_1374_ = !lean_is_exclusive(v_s_1357_);
if (v_isSharedCheck_1374_ == 0)
{
lean_object* v_unused_1375_; 
v_unused_1375_ = lean_ctor_get(v_s_1357_, 4);
lean_dec(v_unused_1375_);
v___x_1364_ = v_s_1357_;
v_isShared_1365_ = v_isSharedCheck_1374_;
goto v_resetjp_1363_;
}
else
{
lean_inc(v_recoveredErrors_1362_);
lean_inc(v_cache_1361_);
lean_inc(v_pos_1360_);
lean_inc(v_lhsPrec_1359_);
lean_inc(v_stxStack_1358_);
lean_dec(v_s_1357_);
v___x_1364_ = lean_box(0);
v_isShared_1365_ = v_isSharedCheck_1374_;
goto v_resetjp_1363_;
}
v_resetjp_1363_:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v_s_1371_; 
v___x_1366_ = lean_box(0);
v___x_1367_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1368_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1368_, 0, v___x_1366_);
lean_ctor_set(v___x_1368_, 1, v___x_1367_);
lean_ctor_set(v___x_1368_, 2, v_ex_1353_);
v___x_1369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1369_, 0, v___x_1368_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v___x_1369_);
v_s_1371_ = v___x_1364_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_stxStack_1358_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v_lhsPrec_1359_);
lean_ctor_set(v_reuseFailAlloc_1373_, 2, v_pos_1360_);
lean_ctor_set(v_reuseFailAlloc_1373_, 3, v_cache_1361_);
lean_ctor_set(v_reuseFailAlloc_1373_, 4, v___x_1369_);
lean_ctor_set(v_reuseFailAlloc_1373_, 5, v_recoveredErrors_1362_);
v_s_1371_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1372_; 
v___x_1372_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1371_, v___x_1366_);
return v___x_1372_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorsAt___boxed(lean_object* v_s_1379_, lean_object* v_ex_1380_, lean_object* v_pos_1381_, lean_object* v_initStackSz_x3f_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Lean_Parser_ParserState_mkErrorsAt(v_s_1379_, v_ex_1380_, v_pos_1381_, v_initStackSz_x3f_1382_);
lean_dec(v_initStackSz_x3f_1382_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorAt(lean_object* v_s_1384_, lean_object* v_msg_1385_, lean_object* v_pos_1386_, lean_object* v_initStackSz_x3f_1387_){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1388_ = lean_box(0);
v___x_1389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1389_, 0, v_msg_1385_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v___x_1390_ = l_Lean_Parser_ParserState_mkErrorsAt(v_s_1384_, v___x_1389_, v_pos_1386_, v_initStackSz_x3f_1387_);
return v___x_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorAt___boxed(lean_object* v_s_1391_, lean_object* v_msg_1392_, lean_object* v_pos_1393_, lean_object* v_initStackSz_x3f_1394_){
_start:
{
lean_object* v_res_1395_; 
v_res_1395_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_1391_, v_msg_1392_, v_pos_1393_, v_initStackSz_x3f_1394_);
lean_dec(v_initStackSz_x3f_1394_);
return v_res_1395_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_ParserState_mkUnexpectedTokenErrors_spec__0(lean_object* v_msg_1396_){
_start:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1397_ = lean_unsigned_to_nat(0u);
v___x_1398_ = lean_panic_fn_borrowed(v___x_1397_, v_msg_1396_);
return v___x_1398_;
}
}
static lean_object* _init_l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3(void){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1402_ = ((lean_object*)(l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__2));
v___x_1403_ = lean_unsigned_to_nat(14u);
v___x_1404_ = lean_unsigned_to_nat(22u);
v___x_1405_ = ((lean_object*)(l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__1));
v___x_1406_ = ((lean_object*)(l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__0));
v___x_1407_ = l_mkPanicMessageWithDecl(v___x_1406_, v___x_1405_, v___x_1404_, v___x_1403_, v___x_1402_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(lean_object* v_s_1408_, lean_object* v_ex_1409_, lean_object* v_iniPos_1410_){
_start:
{
lean_object* v_stxStack_1411_; lean_object* v_tk_1412_; lean_object* v___y_1414_; lean_object* v___x_1435_; uint8_t v___x_1436_; 
v_stxStack_1411_ = lean_ctor_get(v_s_1408_, 0);
v_tk_1412_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1411_);
v___x_1435_ = lean_unsigned_to_nat(1u);
v___x_1436_ = lean_nat_dec_le(v___x_1435_, v_iniPos_1410_);
if (v___x_1436_ == 0)
{
lean_object* v___x_1437_; 
lean_dec(v_iniPos_1410_);
v___x_1437_ = l_Lean_Syntax_getPos_x3f(v_tk_1412_, v___x_1436_);
if (!lean_is_scalar(v___x_1437_))
{
lean_object* v_val_1440_; 
v_val_1440_ = lean_ctor_get(v___x_1437_, 0);
lean_inc(v_val_1440_);
lean_dec_ref_known(v___x_1437_, 1);
v___y_1414_ = v_val_1440_;
goto v___jp_1413_;
}
else
{
lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1438_ = lean_obj_once(&l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3, &l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3_once, _init_l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3);
v___x_1439_ = l_panic___at___00Lean_Parser_ParserState_mkUnexpectedTokenErrors_spec__0(v___x_1438_);
v___y_1414_ = v___x_1439_;
goto v___jp_1413_;
}
}
else
{
v___y_1414_ = v_iniPos_1410_;
goto v___jp_1413_;
}
v___jp_1413_:
{
lean_object* v_s_1415_; lean_object* v_stxStack_1416_; lean_object* v_lhsPrec_1417_; lean_object* v_pos_1418_; lean_object* v_cache_1419_; lean_object* v_recoveredErrors_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1433_; 
v_s_1415_ = l_Lean_Parser_ParserState_setPos(v_s_1408_, v___y_1414_);
v_stxStack_1416_ = lean_ctor_get(v_s_1415_, 0);
v_lhsPrec_1417_ = lean_ctor_get(v_s_1415_, 1);
v_pos_1418_ = lean_ctor_get(v_s_1415_, 2);
v_cache_1419_ = lean_ctor_get(v_s_1415_, 3);
v_recoveredErrors_1420_ = lean_ctor_get(v_s_1415_, 5);
v_isSharedCheck_1433_ = !lean_is_exclusive(v_s_1415_);
if (v_isSharedCheck_1433_ == 0)
{
lean_object* v_unused_1434_; 
v_unused_1434_ = lean_ctor_get(v_s_1415_, 4);
lean_dec(v_unused_1434_);
v___x_1422_ = v_s_1415_;
v_isShared_1423_ = v_isSharedCheck_1433_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_recoveredErrors_1420_);
lean_inc(v_cache_1419_);
lean_inc(v_pos_1418_);
lean_inc(v_lhsPrec_1417_);
lean_inc(v_stxStack_1416_);
lean_dec(v_s_1415_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1433_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v_s_1428_; 
v___x_1424_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1425_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1425_, 0, v_tk_1412_);
lean_ctor_set(v___x_1425_, 1, v___x_1424_);
lean_ctor_set(v___x_1425_, 2, v_ex_1409_);
v___x_1426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1425_);
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 4, v___x_1426_);
v_s_1428_ = v___x_1422_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_stxStack_1416_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v_lhsPrec_1417_);
lean_ctor_set(v_reuseFailAlloc_1432_, 2, v_pos_1418_);
lean_ctor_set(v_reuseFailAlloc_1432_, 3, v_cache_1419_);
lean_ctor_set(v_reuseFailAlloc_1432_, 4, v___x_1426_);
lean_ctor_set(v_reuseFailAlloc_1432_, 5, v_recoveredErrors_1420_);
v_s_1428_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1429_ = l_Lean_Parser_ParserState_popSyntax(v_s_1428_);
v___x_1430_ = lean_box(0);
v___x_1431_ = l_Lean_Parser_ParserState_pushSyntax(v___x_1429_, v___x_1430_);
return v___x_1431_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenError(lean_object* v_s_1441_, lean_object* v_msg_1442_, lean_object* v_iniPos_1443_){
_start:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1444_ = lean_box(0);
v___x_1445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1445_, 0, v_msg_1442_);
lean_ctor_set(v___x_1445_, 1, v___x_1444_);
v___x_1446_ = l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(v_s_1441_, v___x_1445_, v_iniPos_1443_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedErrorAt(lean_object* v_s_1447_, lean_object* v_msg_1448_, lean_object* v_pos_1449_){
_start:
{
lean_object* v___x_1450_; lean_object* v___x_1451_; uint8_t v___x_1452_; lean_object* v___x_1453_; 
v___x_1450_ = l_Lean_Parser_ParserState_setPos(v_s_1447_, v_pos_1449_);
v___x_1451_ = lean_box(0);
v___x_1452_ = 1;
v___x_1453_ = l_Lean_Parser_ParserState_mkUnexpectedError(v___x_1450_, v_msg_1448_, v___x_1451_, v___x_1452_);
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0(lean_object* v_ctx_1455_, lean_object* v_as_1456_, size_t v_sz_1457_, size_t v_i_1458_, lean_object* v_b_1459_){
_start:
{
uint8_t v___x_1460_; 
v___x_1460_ = lean_usize_dec_lt(v_i_1458_, v_sz_1457_);
if (v___x_1460_ == 0)
{
lean_dec_ref(v_ctx_1455_);
return v_b_1459_;
}
else
{
lean_object* v_a_1461_; lean_object* v_snd_1462_; lean_object* v_fst_1463_; lean_object* v_snd_1464_; lean_object* v_errStr_1466_; lean_object* v_errStr_1477_; uint8_t v___x_1478_; 
v_a_1461_ = lean_array_uget_borrowed(v_as_1456_, v_i_1458_);
v_snd_1462_ = lean_ctor_get(v_a_1461_, 1);
v_fst_1463_ = lean_ctor_get(v_a_1461_, 0);
v_snd_1464_ = lean_ctor_get(v_snd_1462_, 1);
v_errStr_1477_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1478_ = lean_string_dec_eq(v_b_1459_, v_errStr_1477_);
if (v___x_1478_ == 0)
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0___closed__0));
v___x_1480_ = lean_string_append(v_b_1459_, v___x_1479_);
v_errStr_1466_ = v___x_1480_;
goto v___jp_1465_;
}
else
{
v_errStr_1466_ = v_b_1459_;
goto v___jp_1465_;
}
v___jp_1465_:
{
lean_object* v_fileName_1467_; lean_object* v_fileMap_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; size_t v___x_1474_; size_t v___x_1475_; 
v_fileName_1467_ = lean_ctor_get(v_ctx_1455_, 1);
v_fileMap_1468_ = lean_ctor_get(v_ctx_1455_, 2);
lean_inc_ref(v_fileMap_1468_);
v___x_1469_ = l_Lean_FileMap_toPosition(v_fileMap_1468_, v_fst_1463_);
lean_inc(v_snd_1464_);
v___x_1470_ = l_Lean_Parser_Error_toString(v_snd_1464_);
v___x_1471_ = lean_box(0);
lean_inc_ref(v_fileName_1467_);
v___x_1472_ = l_Lean_mkErrorStringWithPos(v_fileName_1467_, v___x_1469_, v___x_1470_, v___x_1471_, v___x_1471_, v___x_1471_);
lean_dec_ref(v___x_1470_);
lean_dec_ref(v___x_1469_);
v___x_1473_ = lean_string_append(v_errStr_1466_, v___x_1472_);
lean_dec_ref(v___x_1472_);
v___x_1474_ = ((size_t)1ULL);
v___x_1475_ = lean_usize_add(v_i_1458_, v___x_1474_);
v_i_1458_ = v___x_1475_;
v_b_1459_ = v___x_1473_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0___boxed(lean_object* v_ctx_1481_, lean_object* v_as_1482_, lean_object* v_sz_1483_, lean_object* v_i_1484_, lean_object* v_b_1485_){
_start:
{
size_t v_sz_boxed_1486_; size_t v_i_boxed_1487_; lean_object* v_res_1488_; 
v_sz_boxed_1486_ = lean_unbox_usize(v_sz_1483_);
lean_dec(v_sz_1483_);
v_i_boxed_1487_ = lean_unbox_usize(v_i_1484_);
lean_dec(v_i_1484_);
v_res_1488_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0(v_ctx_1481_, v_as_1482_, v_sz_boxed_1486_, v_i_boxed_1487_, v_b_1485_);
lean_dec_ref(v_as_1482_);
return v_res_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_toErrorMsg(lean_object* v_ctx_1489_, lean_object* v_s_1490_){
_start:
{
lean_object* v_errStr_1491_; lean_object* v___x_1492_; size_t v_sz_1493_; size_t v___x_1494_; lean_object* v___x_1495_; 
v_errStr_1491_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1492_ = l_Lean_Parser_ParserState_allErrors(v_s_1490_);
v_sz_1493_ = lean_array_size(v___x_1492_);
v___x_1494_ = ((size_t)0ULL);
v___x_1495_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0(v_ctx_1489_, v___x_1492_, v_sz_1493_, v___x_1494_, v_errStr_1491_);
lean_dec_ref(v___x_1492_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserFn___lam__0(lean_object* v_x_1496_, lean_object* v_s_1497_){
_start:
{
lean_inc_ref(v_s_1497_);
return v_s_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserFn___lam__0___boxed(lean_object* v_x_1498_, lean_object* v_s_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_Lean_Parser_instInhabitedParserFn___lam__0(v_x_1498_, v_s_1499_);
lean_dec_ref(v_s_1499_);
lean_dec_ref(v_x_1498_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorIdx___impl(lean_object* v_x_1503_){
_start:
{
lean_object* v___x_1504_; 
v___x_1504_ = lean_obj_tag_nat(v_x_1503_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorIdx___impl___boxed(lean_object* v_x_1505_){
_start:
{
lean_object* v_res_1506_; 
v_res_1506_ = l_Lean_Parser_FirstTokens_ctorIdx___impl(v_x_1505_);
lean_dec(v_x_1505_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim___redArg(lean_object* v_t_1507_, lean_object* v_k_1508_){
_start:
{
switch(lean_obj_tag(v_t_1507_))
{
case 2:
{
lean_object* v_a_1509_; lean_object* v___x_1510_; 
v_a_1509_ = lean_ctor_get(v_t_1507_, 0);
lean_inc(v_a_1509_);
lean_dec_ref_known(v_t_1507_, 1);
v___x_1510_ = lean_apply_1(v_k_1508_, v_a_1509_);
return v___x_1510_;
}
case 3:
{
lean_object* v_a_1511_; lean_object* v___x_1512_; 
v_a_1511_ = lean_ctor_get(v_t_1507_, 0);
lean_inc(v_a_1511_);
lean_dec_ref_known(v_t_1507_, 1);
v___x_1512_ = lean_apply_1(v_k_1508_, v_a_1511_);
return v___x_1512_;
}
default: 
{
lean_dec(v_t_1507_);
return v_k_1508_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim(lean_object* v_motive_1513_, lean_object* v_ctorIdx_1514_, lean_object* v_t_1515_, lean_object* v_h_1516_, lean_object* v_k_1517_){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1515_, v_k_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim___boxed(lean_object* v_motive_1519_, lean_object* v_ctorIdx_1520_, lean_object* v_t_1521_, lean_object* v_h_1522_, lean_object* v_k_1523_){
_start:
{
lean_object* v_res_1524_; 
v_res_1524_ = l_Lean_Parser_FirstTokens_ctorElim(v_motive_1519_, v_ctorIdx_1520_, v_t_1521_, v_h_1522_, v_k_1523_);
lean_dec(v_ctorIdx_1520_);
return v_res_1524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_epsilon_elim___redArg(lean_object* v_t_1525_, lean_object* v_epsilon_1526_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1525_, v_epsilon_1526_);
return v___x_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_epsilon_elim(lean_object* v_motive_1528_, lean_object* v_t_1529_, lean_object* v_h_1530_, lean_object* v_epsilon_1531_){
_start:
{
lean_object* v___x_1532_; 
v___x_1532_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1529_, v_epsilon_1531_);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_unknown_elim___redArg(lean_object* v_t_1533_, lean_object* v_unknown_1534_){
_start:
{
lean_object* v___x_1535_; 
v___x_1535_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1533_, v_unknown_1534_);
return v___x_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_unknown_elim(lean_object* v_motive_1536_, lean_object* v_t_1537_, lean_object* v_h_1538_, lean_object* v_unknown_1539_){
_start:
{
lean_object* v___x_1540_; 
v___x_1540_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1537_, v_unknown_1539_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_tokens_elim___redArg(lean_object* v_t_1541_, lean_object* v_tokens_1542_){
_start:
{
lean_object* v___x_1543_; 
v___x_1543_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1541_, v_tokens_1542_);
return v___x_1543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_tokens_elim(lean_object* v_motive_1544_, lean_object* v_t_1545_, lean_object* v_h_1546_, lean_object* v_tokens_1547_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1545_, v_tokens_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_optTokens_elim___redArg(lean_object* v_t_1549_, lean_object* v_optTokens_1550_){
_start:
{
lean_object* v___x_1551_; 
v___x_1551_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1549_, v_optTokens_1550_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_optTokens_elim(lean_object* v_motive_1552_, lean_object* v_t_1553_, lean_object* v_h_1554_, lean_object* v_optTokens_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1553_, v_optTokens_1555_);
return v___x_1556_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedFirstTokens_default(void){
_start:
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_box(0);
return v___x_1557_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedFirstTokens(void){
_start:
{
lean_object* v___x_1558_; 
v___x_1558_ = lean_box(0);
return v___x_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_seq(lean_object* v_x_1559_, lean_object* v_x_1560_){
_start:
{
switch(lean_obj_tag(v_x_1559_))
{
case 0:
{
return v_x_1560_;
}
case 3:
{
switch(lean_obj_tag(v_x_1560_))
{
case 3:
{
lean_object* v_a_1561_; lean_object* v_a_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1570_; 
v_a_1561_ = lean_ctor_get(v_x_1559_, 0);
lean_inc(v_a_1561_);
lean_dec_ref_known(v_x_1559_, 1);
v_a_1562_ = lean_ctor_get(v_x_1560_, 0);
v_isSharedCheck_1570_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1570_ == 0)
{
v___x_1564_ = v_x_1560_;
v_isShared_1565_ = v_isSharedCheck_1570_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_a_1562_);
lean_dec(v_x_1560_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1570_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v___x_1566_; lean_object* v___x_1568_; 
v___x_1566_ = l_List_appendTR___redArg(v_a_1561_, v_a_1562_);
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 0, v___x_1566_);
v___x_1568_ = v___x_1564_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v___x_1566_);
v___x_1568_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
return v___x_1568_;
}
}
}
case 2:
{
lean_object* v_a_1571_; lean_object* v_a_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1580_; 
v_a_1571_ = lean_ctor_get(v_x_1559_, 0);
lean_inc(v_a_1571_);
lean_dec_ref_known(v_x_1559_, 1);
v_a_1572_ = lean_ctor_get(v_x_1560_, 0);
v_isSharedCheck_1580_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1574_ = v_x_1560_;
v_isShared_1575_ = v_isSharedCheck_1580_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_a_1572_);
lean_dec(v_x_1560_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1580_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___x_1576_; lean_object* v___x_1578_; 
v___x_1576_ = l_List_appendTR___redArg(v_a_1571_, v_a_1572_);
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 0, v___x_1576_);
v___x_1578_ = v___x_1574_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v___x_1576_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
return v___x_1578_;
}
}
}
case 1:
{
lean_dec_ref_known(v_x_1559_, 1);
return v_x_1560_;
}
default: 
{
lean_dec(v_x_1560_);
return v_x_1559_;
}
}
}
default: 
{
lean_dec(v_x_1560_);
return v_x_1559_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toOptional(lean_object* v_x_1581_){
_start:
{
if (lean_obj_tag(v_x_1581_) == 2)
{
lean_object* v_a_1582_; lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1589_; 
v_a_1582_ = lean_ctor_get(v_x_1581_, 0);
v_isSharedCheck_1589_ = !lean_is_exclusive(v_x_1581_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1584_ = v_x_1581_;
v_isShared_1585_ = v_isSharedCheck_1589_;
goto v_resetjp_1583_;
}
else
{
lean_inc(v_a_1582_);
lean_dec(v_x_1581_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1589_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
lean_object* v___x_1587_; 
if (v_isShared_1585_ == 0)
{
lean_ctor_set_tag(v___x_1584_, 3);
v___x_1587_ = v___x_1584_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v_a_1582_);
v___x_1587_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
return v___x_1587_;
}
}
}
else
{
return v_x_1581_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_merge(lean_object* v_x_1590_, lean_object* v_x_1591_){
_start:
{
lean_object* v_s_u2081_1593_; lean_object* v_s_u2082_1594_; 
switch(lean_obj_tag(v_x_1590_))
{
case 0:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_Lean_Parser_FirstTokens_toOptional(v_x_1591_);
return v___x_1597_;
}
case 2:
{
switch(lean_obj_tag(v_x_1591_))
{
case 0:
{
lean_object* v___x_1598_; 
v___x_1598_ = l_Lean_Parser_FirstTokens_toOptional(v_x_1590_);
return v___x_1598_;
}
case 2:
{
lean_object* v_a_1599_; lean_object* v_a_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1608_; 
v_a_1599_ = lean_ctor_get(v_x_1590_, 0);
lean_inc(v_a_1599_);
lean_dec_ref_known(v_x_1590_, 1);
v_a_1600_ = lean_ctor_get(v_x_1591_, 0);
v_isSharedCheck_1608_ = !lean_is_exclusive(v_x_1591_);
if (v_isSharedCheck_1608_ == 0)
{
v___x_1602_ = v_x_1591_;
v_isShared_1603_ = v_isSharedCheck_1608_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_a_1600_);
lean_dec(v_x_1591_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1608_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___x_1604_; lean_object* v___x_1606_; 
v___x_1604_ = l_List_appendTR___redArg(v_a_1599_, v_a_1600_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1604_);
v___x_1606_ = v___x_1602_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v___x_1604_);
v___x_1606_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
return v___x_1606_;
}
}
}
case 3:
{
lean_object* v_a_1609_; lean_object* v_a_1610_; 
v_a_1609_ = lean_ctor_get(v_x_1590_, 0);
lean_inc(v_a_1609_);
lean_dec_ref_known(v_x_1590_, 1);
v_a_1610_ = lean_ctor_get(v_x_1591_, 0);
lean_inc(v_a_1610_);
lean_dec_ref_known(v_x_1591_, 1);
v_s_u2081_1593_ = v_a_1609_;
v_s_u2082_1594_ = v_a_1610_;
goto v___jp_1592_;
}
default: 
{
lean_object* v___x_1611_; 
lean_dec_ref_known(v_x_1590_, 1);
lean_dec(v_x_1591_);
v___x_1611_ = lean_box(1);
return v___x_1611_;
}
}
}
case 3:
{
switch(lean_obj_tag(v_x_1591_))
{
case 0:
{
lean_object* v___x_1612_; 
v___x_1612_ = l_Lean_Parser_FirstTokens_toOptional(v_x_1590_);
return v___x_1612_;
}
case 3:
{
lean_object* v_a_1613_; lean_object* v_a_1614_; 
v_a_1613_ = lean_ctor_get(v_x_1590_, 0);
lean_inc(v_a_1613_);
lean_dec_ref_known(v_x_1590_, 1);
v_a_1614_ = lean_ctor_get(v_x_1591_, 0);
lean_inc(v_a_1614_);
lean_dec_ref_known(v_x_1591_, 1);
v_s_u2081_1593_ = v_a_1613_;
v_s_u2082_1594_ = v_a_1614_;
goto v___jp_1592_;
}
case 2:
{
lean_object* v_a_1615_; lean_object* v_a_1616_; 
v_a_1615_ = lean_ctor_get(v_x_1590_, 0);
lean_inc(v_a_1615_);
lean_dec_ref_known(v_x_1590_, 1);
v_a_1616_ = lean_ctor_get(v_x_1591_, 0);
lean_inc(v_a_1616_);
lean_dec_ref_known(v_x_1591_, 1);
v_s_u2081_1593_ = v_a_1615_;
v_s_u2082_1594_ = v_a_1616_;
goto v___jp_1592_;
}
default: 
{
lean_object* v___x_1617_; 
lean_dec_ref_known(v_x_1590_, 1);
lean_dec(v_x_1591_);
v___x_1617_ = lean_box(1);
return v___x_1617_;
}
}
}
default: 
{
if (lean_obj_tag(v_x_1591_) == 0)
{
lean_object* v___x_1618_; 
v___x_1618_ = l_Lean_Parser_FirstTokens_toOptional(v_x_1590_);
return v___x_1618_;
}
else
{
lean_object* v___x_1619_; 
lean_dec(v_x_1591_);
lean_dec(v_x_1590_);
v___x_1619_ = lean_box(1);
return v___x_1619_;
}
}
}
v___jp_1592_:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = l_List_appendTR___redArg(v_s_u2081_1593_, v_s_u2082_1594_);
v___x_1596_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1595_);
return v___x_1596_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0(lean_object* v_x_1620_, lean_object* v_x_1621_){
_start:
{
if (!lean_is_scalar(v_x_1621_))
{
lean_object* v_head_1622_; lean_object* v_tail_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v_head_1622_ = lean_ctor_get(v_x_1621_, 0);
v_tail_1623_ = lean_ctor_get(v_x_1621_, 1);
v___x_1624_ = ((lean_object*)(l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__1));
v___x_1625_ = lean_string_append(v_x_1620_, v___x_1624_);
v___x_1626_ = lean_string_append(v___x_1625_, v_head_1622_);
v_x_1620_ = v___x_1626_;
v_x_1621_ = v_tail_1623_;
goto _start;
}
else
{
return v_x_1620_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0___boxed(lean_object* v_x_1628_, lean_object* v_x_1629_){
_start:
{
lean_object* v_res_1630_; 
v_res_1630_ = l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0(v_x_1628_, v_x_1629_);
lean_dec(v_x_1629_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(lean_object* v_x_1634_){
_start:
{
if (!lean_is_scalar(v_x_1634_))
{
lean_object* v_tail_1636_; 
v_tail_1636_ = lean_ctor_get(v_x_1634_, 1);
if (!lean_is_scalar(v_tail_1636_))
{
lean_object* v_head_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; uint32_t v___x_1646_; lean_object* v___x_1647_; 
v_head_1642_ = lean_ctor_get(v_x_1634_, 0);
v___x_1643_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__1));
v___x_1644_ = lean_string_append(v___x_1643_, v_head_1642_);
v___x_1645_ = l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0(v___x_1644_, v_tail_1636_);
v___x_1646_ = 93;
v___x_1647_ = lean_string_push(v___x_1645_, v___x_1646_);
return v___x_1647_;
}
else
{
lean_object* v_head_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v_head_1637_ = lean_ctor_get(v_x_1634_, 0);
v___x_1638_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__1));
v___x_1639_ = lean_string_append(v___x_1638_, v_head_1637_);
v___x_1640_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__2));
v___x_1641_ = lean_string_append(v___x_1639_, v___x_1640_);
return v___x_1641_;
}
}
else
{
lean_object* v___x_1635_; 
v___x_1635_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__0));
return v___x_1635_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___boxed(lean_object* v_x_1648_){
_start:
{
lean_object* v_res_1649_; 
v_res_1649_ = l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(v_x_1648_);
lean_dec(v_x_1648_);
return v_res_1649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toStr(lean_object* v_x_1653_){
_start:
{
switch(lean_obj_tag(v_x_1653_))
{
case 0:
{
lean_object* v___x_1654_; 
v___x_1654_ = ((lean_object*)(l_Lean_Parser_FirstTokens_toStr___closed__0));
return v___x_1654_;
}
case 1:
{
lean_object* v___x_1655_; 
v___x_1655_ = ((lean_object*)(l_Lean_Parser_FirstTokens_toStr___closed__1));
return v___x_1655_;
}
case 2:
{
lean_object* v_a_1656_; lean_object* v___x_1657_; 
v_a_1656_ = lean_ctor_get(v_x_1653_, 0);
v___x_1657_ = l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(v_a_1656_);
return v___x_1657_;
}
case 3:
{
lean_object* v_a_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; 
v_a_1658_ = lean_ctor_get(v_x_1653_, 0);
v___x_1659_ = ((lean_object*)(l_Lean_Parser_FirstTokens_toStr___closed__2));
v___x_1660_ = l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(v_a_1658_);
v___x_1661_ = lean_string_append(v___x_1659_, v___x_1660_);
lean_dec_ref(v___x_1660_);
return v___x_1661_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toStr___boxed(lean_object* v_x_1662_){
_start:
{
lean_object* v_res_1663_; 
v_res_1663_ = l_Lean_Parser_FirstTokens_toStr(v_x_1662_);
lean_dec(v_x_1662_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__0(lean_object* v___y_1666_){
_start:
{
lean_inc(v___y_1666_);
return v___y_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__0___boxed(lean_object* v___y_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l_Lean_Parser_instInhabitedParserInfo_default___lam__0(v___y_1667_);
lean_dec(v___y_1667_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__1(lean_object* v___y_1669_){
_start:
{
lean_inc_ref(v___y_1669_);
return v___y_1669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__1___boxed(lean_object* v___y_1670_){
_start:
{
lean_object* v_res_1671_; 
v_res_1671_ = l_Lean_Parser_instInhabitedParserInfo_default___lam__1(v___y_1670_);
lean_dec_ref(v___y_1670_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withFn(lean_object* v_f_1685_, lean_object* v_p_1686_){
_start:
{
lean_object* v_info_1687_; lean_object* v_fn_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1696_; 
v_info_1687_ = lean_ctor_get(v_p_1686_, 0);
v_fn_1688_ = lean_ctor_get(v_p_1686_, 1);
v_isSharedCheck_1696_ = !lean_is_exclusive(v_p_1686_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1690_ = v_p_1686_;
v_isShared_1691_ = v_isSharedCheck_1696_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_fn_1688_);
lean_inc(v_info_1687_);
lean_dec(v_p_1686_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1696_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1694_; 
v___x_1692_ = lean_apply_1(v_f_1685_, v_fn_1688_);
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 1, v___x_1692_);
v___x_1694_ = v___x_1690_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_info_1687_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v___x_1692_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_adaptCacheableContextFn(lean_object* v_f_1697_, lean_object* v_p_1698_, lean_object* v_c_1699_, lean_object* v_s_1700_){
_start:
{
lean_object* v_toInputContext_1701_; lean_object* v_toParserModuleContext_1702_; lean_object* v_toCacheableParserContext_1703_; lean_object* v_tokens_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1713_; 
v_toInputContext_1701_ = lean_ctor_get(v_c_1699_, 0);
v_toParserModuleContext_1702_ = lean_ctor_get(v_c_1699_, 1);
v_toCacheableParserContext_1703_ = lean_ctor_get(v_c_1699_, 2);
v_tokens_1704_ = lean_ctor_get(v_c_1699_, 3);
v_isSharedCheck_1713_ = !lean_is_exclusive(v_c_1699_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1706_ = v_c_1699_;
v_isShared_1707_ = v_isSharedCheck_1713_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_tokens_1704_);
lean_inc(v_toCacheableParserContext_1703_);
lean_inc(v_toParserModuleContext_1702_);
lean_inc(v_toInputContext_1701_);
lean_dec(v_c_1699_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1713_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v___x_1708_; lean_object* v___x_1710_; 
v___x_1708_ = lean_apply_1(v_f_1697_, v_toCacheableParserContext_1703_);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 2, v___x_1708_);
v___x_1710_ = v___x_1706_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_toInputContext_1701_);
lean_ctor_set(v_reuseFailAlloc_1712_, 1, v_toParserModuleContext_1702_);
lean_ctor_set(v_reuseFailAlloc_1712_, 2, v___x_1708_);
lean_ctor_set(v_reuseFailAlloc_1712_, 3, v_tokens_1704_);
v___x_1710_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
lean_object* v___x_1711_; 
v___x_1711_ = lean_apply_2(v_p_1698_, v___x_1710_, v_s_1700_);
return v___x_1711_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_adaptCacheableContext(lean_object* v_f_1714_, lean_object* v_p_1715_){
_start:
{
lean_object* v_info_1716_; lean_object* v_fn_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1725_; 
v_info_1716_ = lean_ctor_get(v_p_1715_, 0);
v_fn_1717_ = lean_ctor_get(v_p_1715_, 1);
v_isSharedCheck_1725_ = !lean_is_exclusive(v_p_1715_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1719_ = v_p_1715_;
v_isShared_1720_ = v_isSharedCheck_1725_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_fn_1717_);
lean_inc(v_info_1716_);
lean_dec(v_p_1715_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1725_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1721_; lean_object* v___x_1723_; 
v___x_1721_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptCacheableContextFn), 4, 2);
lean_closure_set(v___x_1721_, 0, v_f_1714_);
lean_closure_set(v___x_1721_, 1, v_fn_1717_);
if (v_isShared_1720_ == 0)
{
lean_ctor_set(v___x_1719_, 1, v___x_1721_);
v___x_1723_ = v___x_1719_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v_info_1716_);
lean_ctor_set(v_reuseFailAlloc_1724_, 1, v___x_1721_);
v___x_1723_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
return v___x_1723_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withStackDrop(lean_object* v_drop_1726_, lean_object* v_p_1727_, lean_object* v_c_1728_, lean_object* v_s_1729_){
_start:
{
lean_object* v_stxStack_1730_; lean_object* v_lhsPrec_1731_; lean_object* v_pos_1732_; lean_object* v_cache_1733_; lean_object* v_errorMsg_1734_; lean_object* v_recoveredErrors_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1774_; 
v_stxStack_1730_ = lean_ctor_get(v_s_1729_, 0);
v_lhsPrec_1731_ = lean_ctor_get(v_s_1729_, 1);
v_pos_1732_ = lean_ctor_get(v_s_1729_, 2);
v_cache_1733_ = lean_ctor_get(v_s_1729_, 3);
v_errorMsg_1734_ = lean_ctor_get(v_s_1729_, 4);
v_recoveredErrors_1735_ = lean_ctor_get(v_s_1729_, 5);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_s_1729_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1737_ = v_s_1729_;
v_isShared_1738_ = v_isSharedCheck_1774_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_recoveredErrors_1735_);
lean_inc(v_errorMsg_1734_);
lean_inc(v_cache_1733_);
lean_inc(v_pos_1732_);
lean_inc(v_lhsPrec_1731_);
lean_inc(v_stxStack_1730_);
lean_dec(v_s_1729_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1774_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v_raw_1739_; lean_object* v_drop_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1773_; 
v_raw_1739_ = lean_ctor_get(v_stxStack_1730_, 0);
v_drop_1740_ = lean_ctor_get(v_stxStack_1730_, 1);
v_isSharedCheck_1773_ = !lean_is_exclusive(v_stxStack_1730_);
if (v_isSharedCheck_1773_ == 0)
{
v___x_1742_ = v_stxStack_1730_;
v_isShared_1743_ = v_isSharedCheck_1773_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_drop_1740_);
lean_inc(v_raw_1739_);
lean_dec(v_stxStack_1730_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1773_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
lean_object* v___x_1745_; 
if (v_isShared_1743_ == 0)
{
lean_ctor_set(v___x_1742_, 1, v_drop_1726_);
v___x_1745_ = v___x_1742_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v_raw_1739_);
lean_ctor_set(v_reuseFailAlloc_1772_, 1, v_drop_1726_);
v___x_1745_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
lean_object* v___x_1747_; 
if (v_isShared_1738_ == 0)
{
lean_ctor_set(v___x_1737_, 0, v___x_1745_);
v___x_1747_ = v___x_1737_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___x_1745_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_lhsPrec_1731_);
lean_ctor_set(v_reuseFailAlloc_1771_, 2, v_pos_1732_);
lean_ctor_set(v_reuseFailAlloc_1771_, 3, v_cache_1733_);
lean_ctor_set(v_reuseFailAlloc_1771_, 4, v_errorMsg_1734_);
lean_ctor_set(v_reuseFailAlloc_1771_, 5, v_recoveredErrors_1735_);
v___x_1747_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
lean_object* v_s_1748_; lean_object* v_stxStack_1749_; lean_object* v_lhsPrec_1750_; lean_object* v_pos_1751_; lean_object* v_cache_1752_; lean_object* v_errorMsg_1753_; lean_object* v_recoveredErrors_1754_; lean_object* v___x_1756_; uint8_t v_isShared_1757_; uint8_t v_isSharedCheck_1770_; 
v_s_1748_ = lean_apply_2(v_p_1727_, v_c_1728_, v___x_1747_);
v_stxStack_1749_ = lean_ctor_get(v_s_1748_, 0);
v_lhsPrec_1750_ = lean_ctor_get(v_s_1748_, 1);
v_pos_1751_ = lean_ctor_get(v_s_1748_, 2);
v_cache_1752_ = lean_ctor_get(v_s_1748_, 3);
v_errorMsg_1753_ = lean_ctor_get(v_s_1748_, 4);
v_recoveredErrors_1754_ = lean_ctor_get(v_s_1748_, 5);
v_isSharedCheck_1770_ = !lean_is_exclusive(v_s_1748_);
if (v_isSharedCheck_1770_ == 0)
{
v___x_1756_ = v_s_1748_;
v_isShared_1757_ = v_isSharedCheck_1770_;
goto v_resetjp_1755_;
}
else
{
lean_inc(v_recoveredErrors_1754_);
lean_inc(v_errorMsg_1753_);
lean_inc(v_cache_1752_);
lean_inc(v_pos_1751_);
lean_inc(v_lhsPrec_1750_);
lean_inc(v_stxStack_1749_);
lean_dec(v_s_1748_);
v___x_1756_ = lean_box(0);
v_isShared_1757_ = v_isSharedCheck_1770_;
goto v_resetjp_1755_;
}
v_resetjp_1755_:
{
lean_object* v_raw_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1768_; 
v_raw_1758_ = lean_ctor_get(v_stxStack_1749_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v_stxStack_1749_);
if (v_isSharedCheck_1768_ == 0)
{
lean_object* v_unused_1769_; 
v_unused_1769_ = lean_ctor_get(v_stxStack_1749_, 1);
lean_dec(v_unused_1769_);
v___x_1760_ = v_stxStack_1749_;
v_isShared_1761_ = v_isSharedCheck_1768_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_raw_1758_);
lean_dec(v_stxStack_1749_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1768_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v___x_1763_; 
if (v_isShared_1761_ == 0)
{
lean_ctor_set(v___x_1760_, 1, v_drop_1740_);
v___x_1763_ = v___x_1760_;
goto v_reusejp_1762_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_raw_1758_);
lean_ctor_set(v_reuseFailAlloc_1767_, 1, v_drop_1740_);
v___x_1763_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1762_;
}
v_reusejp_1762_:
{
lean_object* v___x_1765_; 
if (v_isShared_1757_ == 0)
{
lean_ctor_set(v___x_1756_, 0, v___x_1763_);
v___x_1765_ = v___x_1756_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v___x_1763_);
lean_ctor_set(v_reuseFailAlloc_1766_, 1, v_lhsPrec_1750_);
lean_ctor_set(v_reuseFailAlloc_1766_, 2, v_pos_1751_);
lean_ctor_set(v_reuseFailAlloc_1766_, 3, v_cache_1752_);
lean_ctor_set(v_reuseFailAlloc_1766_, 4, v_errorMsg_1753_);
lean_ctor_set(v_reuseFailAlloc_1766_, 5, v_recoveredErrors_1754_);
v___x_1765_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
return v___x_1765_;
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
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCacheFn___lam__0(lean_object* v_p_1775_, lean_object* v_c_1776_, lean_object* v_s_1777_){
_start:
{
lean_object* v_cache_1778_; lean_object* v_stxStack_1779_; lean_object* v_lhsPrec_1780_; lean_object* v_pos_1781_; lean_object* v_errorMsg_1782_; lean_object* v_recoveredErrors_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1823_; 
v_cache_1778_ = lean_ctor_get(v_s_1777_, 3);
v_stxStack_1779_ = lean_ctor_get(v_s_1777_, 0);
v_lhsPrec_1780_ = lean_ctor_get(v_s_1777_, 1);
v_pos_1781_ = lean_ctor_get(v_s_1777_, 2);
v_errorMsg_1782_ = lean_ctor_get(v_s_1777_, 4);
v_recoveredErrors_1783_ = lean_ctor_get(v_s_1777_, 5);
v_isSharedCheck_1823_ = !lean_is_exclusive(v_s_1777_);
if (v_isSharedCheck_1823_ == 0)
{
v___x_1785_ = v_s_1777_;
v_isShared_1786_ = v_isSharedCheck_1823_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_recoveredErrors_1783_);
lean_inc(v_errorMsg_1782_);
lean_inc(v_cache_1778_);
lean_inc(v_pos_1781_);
lean_inc(v_lhsPrec_1780_);
lean_inc(v_stxStack_1779_);
lean_dec(v_s_1777_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1823_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v_tokenCache_1787_; lean_object* v_parserCache_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1822_; 
v_tokenCache_1787_ = lean_ctor_get(v_cache_1778_, 0);
v_parserCache_1788_ = lean_ctor_get(v_cache_1778_, 1);
v_isSharedCheck_1822_ = !lean_is_exclusive(v_cache_1778_);
if (v_isSharedCheck_1822_ == 0)
{
v___x_1790_ = v_cache_1778_;
v_isShared_1791_ = v_isSharedCheck_1822_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_parserCache_1788_);
lean_inc(v_tokenCache_1787_);
lean_dec(v_cache_1778_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1822_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v___x_1792_; lean_object* v___x_1794_; 
v___x_1792_ = lean_obj_once(&l_Lean_Parser_initCacheForInput___closed__1, &l_Lean_Parser_initCacheForInput___closed__1_once, _init_l_Lean_Parser_initCacheForInput___closed__1);
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 1, v___x_1792_);
v___x_1794_ = v___x_1790_;
goto v_reusejp_1793_;
}
else
{
lean_object* v_reuseFailAlloc_1821_; 
v_reuseFailAlloc_1821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1821_, 0, v_tokenCache_1787_);
lean_ctor_set(v_reuseFailAlloc_1821_, 1, v___x_1792_);
v___x_1794_ = v_reuseFailAlloc_1821_;
goto v_reusejp_1793_;
}
v_reusejp_1793_:
{
lean_object* v___x_1796_; 
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 3, v___x_1794_);
v___x_1796_ = v___x_1785_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1820_; 
v_reuseFailAlloc_1820_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1820_, 0, v_stxStack_1779_);
lean_ctor_set(v_reuseFailAlloc_1820_, 1, v_lhsPrec_1780_);
lean_ctor_set(v_reuseFailAlloc_1820_, 2, v_pos_1781_);
lean_ctor_set(v_reuseFailAlloc_1820_, 3, v___x_1794_);
lean_ctor_set(v_reuseFailAlloc_1820_, 4, v_errorMsg_1782_);
lean_ctor_set(v_reuseFailAlloc_1820_, 5, v_recoveredErrors_1783_);
v___x_1796_ = v_reuseFailAlloc_1820_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
lean_object* v_s_x27_1797_; lean_object* v_cache_1798_; lean_object* v_stxStack_1799_; lean_object* v_lhsPrec_1800_; lean_object* v_pos_1801_; lean_object* v_errorMsg_1802_; lean_object* v_recoveredErrors_1803_; lean_object* v___x_1805_; uint8_t v_isShared_1806_; uint8_t v_isSharedCheck_1819_; 
v_s_x27_1797_ = lean_apply_2(v_p_1775_, v_c_1776_, v___x_1796_);
v_cache_1798_ = lean_ctor_get(v_s_x27_1797_, 3);
v_stxStack_1799_ = lean_ctor_get(v_s_x27_1797_, 0);
v_lhsPrec_1800_ = lean_ctor_get(v_s_x27_1797_, 1);
v_pos_1801_ = lean_ctor_get(v_s_x27_1797_, 2);
v_errorMsg_1802_ = lean_ctor_get(v_s_x27_1797_, 4);
v_recoveredErrors_1803_ = lean_ctor_get(v_s_x27_1797_, 5);
v_isSharedCheck_1819_ = !lean_is_exclusive(v_s_x27_1797_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1805_ = v_s_x27_1797_;
v_isShared_1806_ = v_isSharedCheck_1819_;
goto v_resetjp_1804_;
}
else
{
lean_inc(v_recoveredErrors_1803_);
lean_inc(v_errorMsg_1802_);
lean_inc(v_cache_1798_);
lean_inc(v_pos_1801_);
lean_inc(v_lhsPrec_1800_);
lean_inc(v_stxStack_1799_);
lean_dec(v_s_x27_1797_);
v___x_1805_ = lean_box(0);
v_isShared_1806_ = v_isSharedCheck_1819_;
goto v_resetjp_1804_;
}
v_resetjp_1804_:
{
lean_object* v_tokenCache_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1817_; 
v_tokenCache_1807_ = lean_ctor_get(v_cache_1798_, 0);
v_isSharedCheck_1817_ = !lean_is_exclusive(v_cache_1798_);
if (v_isSharedCheck_1817_ == 0)
{
lean_object* v_unused_1818_; 
v_unused_1818_ = lean_ctor_get(v_cache_1798_, 1);
lean_dec(v_unused_1818_);
v___x_1809_ = v_cache_1798_;
v_isShared_1810_ = v_isSharedCheck_1817_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_tokenCache_1807_);
lean_dec(v_cache_1798_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1817_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1812_; 
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 1, v_parserCache_1788_);
v___x_1812_ = v___x_1809_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_tokenCache_1807_);
lean_ctor_set(v_reuseFailAlloc_1816_, 1, v_parserCache_1788_);
v___x_1812_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
lean_object* v___x_1814_; 
if (v_isShared_1806_ == 0)
{
lean_ctor_set(v___x_1805_, 3, v___x_1812_);
v___x_1814_ = v___x_1805_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v_stxStack_1799_);
lean_ctor_set(v_reuseFailAlloc_1815_, 1, v_lhsPrec_1800_);
lean_ctor_set(v_reuseFailAlloc_1815_, 2, v_pos_1801_);
lean_ctor_set(v_reuseFailAlloc_1815_, 3, v___x_1812_);
lean_ctor_set(v_reuseFailAlloc_1815_, 4, v_errorMsg_1802_);
lean_ctor_set(v_reuseFailAlloc_1815_, 5, v_recoveredErrors_1803_);
v___x_1814_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
return v___x_1814_;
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
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCacheFn(lean_object* v_p_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_){
_start:
{
lean_object* v___f_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___f_1827_ = lean_alloc_closure((void*)(l_Lean_Parser_withResetCacheFn___lam__0), 3, 1);
lean_closure_set(v___f_1827_, 0, v_p_1824_);
v___x_1828_ = lean_unsigned_to_nat(0u);
v___x_1829_ = l___private_Lean_Parser_Types_0__Lean_Parser_withStackDrop(v___x_1828_, v___f_1827_, v_a_1825_, v_a_1826_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCache(lean_object* v_p_1830_){
_start:
{
lean_object* v_info_1831_; lean_object* v_fn_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1840_; 
v_info_1831_ = lean_ctor_get(v_p_1830_, 0);
v_fn_1832_ = lean_ctor_get(v_p_1830_, 1);
v_isSharedCheck_1840_ = !lean_is_exclusive(v_p_1830_);
if (v_isSharedCheck_1840_ == 0)
{
v___x_1834_ = v_p_1830_;
v_isShared_1835_ = v_isSharedCheck_1840_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_fn_1832_);
lean_inc(v_info_1831_);
lean_dec(v_p_1830_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1840_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v___x_1836_; lean_object* v___x_1838_; 
v___x_1836_ = lean_alloc_closure((void*)(l_Lean_Parser_withResetCacheFn), 3, 1);
lean_closure_set(v___x_1836_, 0, v_fn_1832_);
if (v_isShared_1835_ == 0)
{
lean_ctor_set(v___x_1834_, 1, v___x_1836_);
v___x_1838_ = v___x_1834_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v_info_1831_);
lean_ctor_set(v_reuseFailAlloc_1839_, 1, v___x_1836_);
v___x_1838_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
return v___x_1838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_adaptUncacheableContextFn___lam__0(lean_object* v_f_1841_, lean_object* v_p_1842_, lean_object* v_c_1843_, lean_object* v_s_1844_){
_start:
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1845_ = lean_apply_1(v_f_1841_, v_c_1843_);
v___x_1846_ = lean_apply_2(v_p_1842_, v___x_1845_, v_s_1844_);
return v___x_1846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_adaptUncacheableContextFn(lean_object* v_f_1847_, lean_object* v_p_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_){
_start:
{
lean_object* v___f_1851_; lean_object* v___x_1852_; 
v___f_1851_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptUncacheableContextFn___lam__0), 4, 2);
lean_closure_set(v___f_1851_, 0, v_f_1847_);
lean_closure_set(v___f_1851_, 1, v_p_1848_);
v___x_1852_ = l_Lean_Parser_withResetCacheFn(v___f_1851_, v_a_1849_, v_a_1850_);
return v___x_1852_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(lean_object* v_a_1853_, lean_object* v_x_1854_){
_start:
{
if (!lean_is_scalar(v_x_1854_))
{
lean_object* v_key_1856_; lean_object* v_tail_1857_; uint8_t v___x_1858_; 
v_key_1856_ = lean_ctor_get(v_x_1854_, 0);
v_tail_1857_ = lean_ctor_get(v_x_1854_, 2);
v___x_1858_ = l_Lean_Parser_instBEqParserCacheKey_beq(v_key_1856_, v_a_1853_);
if (v___x_1858_ == 0)
{
v_x_1854_ = v_tail_1857_;
goto _start;
}
else
{
return v___x_1858_;
}
}
else
{
uint8_t v___x_1855_; 
v___x_1855_ = 0;
return v___x_1855_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg___boxed(lean_object* v_a_1860_, lean_object* v_x_1861_){
_start:
{
uint8_t v_res_1862_; lean_object* v_r_1863_; 
v_res_1862_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(v_a_1860_, v_x_1861_);
lean_dec(v_x_1861_);
lean_dec_ref(v_a_1860_);
v_r_1863_ = lean_box(v_res_1862_);
return v_r_1863_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_1864_, lean_object* v_x_1865_){
_start:
{
if (!lean_is_scalar(v_x_1865_))
{
lean_object* v_key_1866_; lean_object* v_value_1867_; lean_object* v_tail_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1898_; 
v_key_1866_ = lean_ctor_get(v_x_1865_, 0);
v_value_1867_ = lean_ctor_get(v_x_1865_, 1);
v_tail_1868_ = lean_ctor_get(v_x_1865_, 2);
v_isSharedCheck_1898_ = !lean_is_exclusive(v_x_1865_);
if (v_isSharedCheck_1898_ == 0)
{
v___x_1870_ = v_x_1865_;
v_isShared_1871_ = v_isSharedCheck_1898_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_tail_1868_);
lean_inc(v_value_1867_);
lean_inc(v_key_1866_);
lean_dec(v_x_1865_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1898_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v_parserName_1872_; lean_object* v_pos_1873_; lean_object* v___x_1874_; uint64_t v___x_1875_; uint64_t v___y_1877_; 
v_parserName_1872_ = lean_ctor_get(v_key_1866_, 1);
v_pos_1873_ = lean_ctor_get(v_key_1866_, 2);
v___x_1874_ = lean_array_get_size(v_x_1864_);
v___x_1875_ = l_String_instHashableRaw_hash(v_pos_1873_);
if (lean_obj_tag(v_parserName_1872_) == 0)
{
uint64_t v___x_1896_; 
v___x_1896_ = 1723ULL;
v___y_1877_ = v___x_1896_;
goto v___jp_1876_;
}
else
{
uint64_t v_hash_1897_; 
v_hash_1897_ = lean_ctor_get_uint64(v_parserName_1872_, sizeof(void*)*2);
v___y_1877_ = v_hash_1897_;
goto v___jp_1876_;
}
v___jp_1876_:
{
uint64_t v___x_1878_; uint64_t v___x_1879_; uint64_t v___x_1880_; uint64_t v_fold_1881_; uint64_t v___x_1882_; uint64_t v___x_1883_; uint64_t v___x_1884_; size_t v___x_1885_; size_t v___x_1886_; size_t v___x_1887_; size_t v___x_1888_; size_t v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1892_; 
v___x_1878_ = lean_uint64_mix_hash(v___x_1875_, v___y_1877_);
v___x_1879_ = 32ULL;
v___x_1880_ = lean_uint64_shift_right(v___x_1878_, v___x_1879_);
v_fold_1881_ = lean_uint64_xor(v___x_1878_, v___x_1880_);
v___x_1882_ = 16ULL;
v___x_1883_ = lean_uint64_shift_right(v_fold_1881_, v___x_1882_);
v___x_1884_ = lean_uint64_xor(v_fold_1881_, v___x_1883_);
v___x_1885_ = lean_uint64_to_usize(v___x_1884_);
v___x_1886_ = lean_usize_of_nat(v___x_1874_);
v___x_1887_ = ((size_t)1ULL);
v___x_1888_ = lean_usize_sub(v___x_1886_, v___x_1887_);
v___x_1889_ = lean_usize_land(v___x_1885_, v___x_1888_);
v___x_1890_ = lean_array_uget_borrowed(v_x_1864_, v___x_1889_);
lean_inc(v___x_1890_);
if (v_isShared_1871_ == 0)
{
lean_ctor_set(v___x_1870_, 2, v___x_1890_);
v___x_1892_ = v___x_1870_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v_key_1866_);
lean_ctor_set(v_reuseFailAlloc_1895_, 1, v_value_1867_);
lean_ctor_set(v_reuseFailAlloc_1895_, 2, v___x_1890_);
v___x_1892_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
lean_object* v___x_1893_; 
v___x_1893_ = lean_array_uset(v_x_1864_, v___x_1889_, v___x_1892_);
v_x_1864_ = v___x_1893_;
v_x_1865_ = v_tail_1868_;
goto _start;
}
}
}
}
else
{
return v_x_1864_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1899_, lean_object* v_source_1900_, lean_object* v_target_1901_){
_start:
{
lean_object* v___x_1902_; uint8_t v___x_1903_; 
v___x_1902_ = lean_array_get_size(v_source_1900_);
v___x_1903_ = lean_nat_dec_lt(v_i_1899_, v___x_1902_);
if (v___x_1903_ == 0)
{
lean_dec_ref(v_source_1900_);
lean_dec(v_i_1899_);
return v_target_1901_;
}
else
{
lean_object* v_xs_1904_; lean_object* v_es_1905_; lean_object* v___x_1906_; lean_object* v_source_1907_; lean_object* v_target_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v_xs_1904_ = lean_ensure_exclusive_array(v_source_1900_);
v_es_1905_ = lean_array_fget_borrowed(v_xs_1904_, v_i_1899_);
v___x_1906_ = lean_box(0);
v_source_1907_ = lean_array_fset_exclusive_no_dec(v_xs_1904_, v_i_1899_, v___x_1906_);
v_target_1908_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5___redArg(v_target_1901_, v_es_1905_);
v___x_1909_ = lean_unsigned_to_nat(1u);
v___x_1910_ = lean_nat_add(v_i_1899_, v___x_1909_);
lean_dec(v_i_1899_);
v_i_1899_ = v___x_1910_;
v_source_1900_ = v_source_1907_;
v_target_1901_ = v_target_1908_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3___redArg(lean_object* v_data_1912_){
_start:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v_nbuckets_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1913_ = lean_array_get_size(v_data_1912_);
v___x_1914_ = lean_unsigned_to_nat(2u);
v_nbuckets_1915_ = lean_nat_mul(v___x_1913_, v___x_1914_);
v___x_1916_ = lean_unsigned_to_nat(0u);
v___x_1917_ = lean_box(0);
v___x_1918_ = lean_mk_array(v_nbuckets_1915_, v___x_1917_);
v___x_1919_ = lean_array_propagate_mark(v_data_1912_, v___x_1918_);
v___x_1920_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4___redArg(v___x_1916_, v_data_1912_, v___x_1919_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(lean_object* v_a_1921_, lean_object* v_b_1922_, lean_object* v_x_1923_){
_start:
{
if (!lean_is_scalar(v_x_1923_))
{
lean_object* v_key_1924_; lean_object* v_value_1925_; lean_object* v_tail_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1938_; 
v_key_1924_ = lean_ctor_get(v_x_1923_, 0);
v_value_1925_ = lean_ctor_get(v_x_1923_, 1);
v_tail_1926_ = lean_ctor_get(v_x_1923_, 2);
v_isSharedCheck_1938_ = !lean_is_exclusive(v_x_1923_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1928_ = v_x_1923_;
v_isShared_1929_ = v_isSharedCheck_1938_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_tail_1926_);
lean_inc(v_value_1925_);
lean_inc(v_key_1924_);
lean_dec(v_x_1923_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1938_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
uint8_t v___x_1930_; 
v___x_1930_ = l_Lean_Parser_instBEqParserCacheKey_beq(v_key_1924_, v_a_1921_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; lean_object* v___x_1933_; 
v___x_1931_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(v_a_1921_, v_b_1922_, v_tail_1926_);
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 2, v___x_1931_);
v___x_1933_ = v___x_1928_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v_key_1924_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v_value_1925_);
lean_ctor_set(v_reuseFailAlloc_1934_, 2, v___x_1931_);
v___x_1933_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
return v___x_1933_;
}
}
else
{
lean_object* v___x_1936_; 
lean_dec(v_value_1925_);
lean_dec(v_key_1924_);
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 1, v_b_1922_);
lean_ctor_set(v___x_1928_, 0, v_a_1921_);
v___x_1936_ = v___x_1928_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v_a_1921_);
lean_ctor_set(v_reuseFailAlloc_1937_, 1, v_b_1922_);
lean_ctor_set(v_reuseFailAlloc_1937_, 2, v_tail_1926_);
v___x_1936_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
return v___x_1936_;
}
}
}
}
else
{
lean_dec(v_b_1922_);
lean_dec_ref(v_a_1921_);
return v_x_1923_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1___redArg(lean_object* v_m_1939_, lean_object* v_a_1940_, lean_object* v_b_1941_){
_start:
{
lean_object* v_size_1942_; lean_object* v_buckets_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1993_; 
v_size_1942_ = lean_ctor_get(v_m_1939_, 0);
v_buckets_1943_ = lean_ctor_get(v_m_1939_, 1);
v_isSharedCheck_1993_ = !lean_is_exclusive(v_m_1939_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1945_ = v_m_1939_;
v_isShared_1946_ = v_isSharedCheck_1993_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_buckets_1943_);
lean_inc(v_size_1942_);
lean_dec(v_m_1939_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1993_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v_parserName_1947_; lean_object* v_pos_1948_; lean_object* v___x_1949_; uint64_t v___x_1950_; uint64_t v___y_1952_; 
v_parserName_1947_ = lean_ctor_get(v_a_1940_, 1);
v_pos_1948_ = lean_ctor_get(v_a_1940_, 2);
v___x_1949_ = lean_array_get_size(v_buckets_1943_);
v___x_1950_ = l_String_instHashableRaw_hash(v_pos_1948_);
if (lean_obj_tag(v_parserName_1947_) == 0)
{
uint64_t v___x_1991_; 
v___x_1991_ = 1723ULL;
v___y_1952_ = v___x_1991_;
goto v___jp_1951_;
}
else
{
uint64_t v_hash_1992_; 
v_hash_1992_ = lean_ctor_get_uint64(v_parserName_1947_, sizeof(void*)*2);
v___y_1952_ = v_hash_1992_;
goto v___jp_1951_;
}
v___jp_1951_:
{
uint64_t v___x_1953_; uint64_t v___x_1954_; uint64_t v___x_1955_; uint64_t v_fold_1956_; uint64_t v___x_1957_; uint64_t v___x_1958_; uint64_t v___x_1959_; size_t v___x_1960_; size_t v___x_1961_; size_t v___x_1962_; size_t v___x_1963_; size_t v___x_1964_; lean_object* v_bkt_1965_; uint8_t v___x_1966_; 
v___x_1953_ = lean_uint64_mix_hash(v___x_1950_, v___y_1952_);
v___x_1954_ = 32ULL;
v___x_1955_ = lean_uint64_shift_right(v___x_1953_, v___x_1954_);
v_fold_1956_ = lean_uint64_xor(v___x_1953_, v___x_1955_);
v___x_1957_ = 16ULL;
v___x_1958_ = lean_uint64_shift_right(v_fold_1956_, v___x_1957_);
v___x_1959_ = lean_uint64_xor(v_fold_1956_, v___x_1958_);
v___x_1960_ = lean_uint64_to_usize(v___x_1959_);
v___x_1961_ = lean_usize_of_nat(v___x_1949_);
v___x_1962_ = ((size_t)1ULL);
v___x_1963_ = lean_usize_sub(v___x_1961_, v___x_1962_);
v___x_1964_ = lean_usize_land(v___x_1960_, v___x_1963_);
v_bkt_1965_ = lean_array_uget_borrowed(v_buckets_1943_, v___x_1964_);
v___x_1966_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(v_a_1940_, v_bkt_1965_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; lean_object* v_size_x27_1968_; lean_object* v___x_1969_; lean_object* v_buckets_x27_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; uint8_t v___x_1976_; 
v___x_1967_ = lean_unsigned_to_nat(1u);
v_size_x27_1968_ = lean_nat_add(v_size_1942_, v___x_1967_);
lean_dec(v_size_1942_);
lean_inc(v_bkt_1965_);
v___x_1969_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1969_, 0, v_a_1940_);
lean_ctor_set(v___x_1969_, 1, v_b_1941_);
lean_ctor_set(v___x_1969_, 2, v_bkt_1965_);
v_buckets_x27_1970_ = lean_array_uset(v_buckets_1943_, v___x_1964_, v___x_1969_);
v___x_1971_ = lean_unsigned_to_nat(4u);
v___x_1972_ = lean_nat_mul(v_size_x27_1968_, v___x_1971_);
v___x_1973_ = lean_unsigned_to_nat(3u);
v___x_1974_ = lean_nat_div(v___x_1972_, v___x_1973_);
lean_dec(v___x_1972_);
v___x_1975_ = lean_array_get_size(v_buckets_x27_1970_);
v___x_1976_ = lean_nat_dec_le(v___x_1974_, v___x_1975_);
lean_dec(v___x_1974_);
if (v___x_1976_ == 0)
{
lean_object* v_val_1977_; lean_object* v___x_1979_; 
v_val_1977_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3___redArg(v_buckets_x27_1970_);
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 1, v_val_1977_);
lean_ctor_set(v___x_1945_, 0, v_size_x27_1968_);
v___x_1979_ = v___x_1945_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v_size_x27_1968_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v_val_1977_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
else
{
lean_object* v___x_1982_; 
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 1, v_buckets_x27_1970_);
lean_ctor_set(v___x_1945_, 0, v_size_x27_1968_);
v___x_1982_ = v___x_1945_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v_size_x27_1968_);
lean_ctor_set(v_reuseFailAlloc_1983_, 1, v_buckets_x27_1970_);
v___x_1982_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
return v___x_1982_;
}
}
}
else
{
lean_object* v___x_1984_; lean_object* v_buckets_x27_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1989_; 
lean_inc(v_bkt_1965_);
v___x_1984_ = lean_box(0);
v_buckets_x27_1985_ = lean_array_uset(v_buckets_1943_, v___x_1964_, v___x_1984_);
v___x_1986_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(v_a_1940_, v_b_1941_, v_bkt_1965_);
v___x_1987_ = lean_array_uset(v_buckets_x27_1985_, v___x_1964_, v___x_1986_);
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 1, v___x_1987_);
v___x_1989_ = v___x_1945_;
goto v_reusejp_1988_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v_size_1942_);
lean_ctor_set(v_reuseFailAlloc_1990_, 1, v___x_1987_);
v___x_1989_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1988_;
}
v_reusejp_1988_:
{
return v___x_1989_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(lean_object* v_a_1994_, lean_object* v_x_1995_){
_start:
{
if (!lean_is_scalar(v_x_1995_))
{
lean_object* v_key_1997_; lean_object* v_value_1998_; lean_object* v_tail_1999_; uint8_t v___x_2000_; 
v_key_1997_ = lean_ctor_get(v_x_1995_, 0);
v_value_1998_ = lean_ctor_get(v_x_1995_, 1);
v_tail_1999_ = lean_ctor_get(v_x_1995_, 2);
v___x_2000_ = l_Lean_Parser_instBEqParserCacheKey_beq(v_key_1997_, v_a_1994_);
if (v___x_2000_ == 0)
{
v_x_1995_ = v_tail_1999_;
goto _start;
}
else
{
lean_object* v___x_2002_; 
lean_inc(v_value_1998_);
v___x_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2002_, 0, v_value_1998_);
return v___x_2002_;
}
}
else
{
lean_object* v___x_1996_; 
v___x_1996_ = lean_box(0);
return v___x_1996_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg___boxed(lean_object* v_a_2003_, lean_object* v_x_2004_){
_start:
{
lean_object* v_res_2005_; 
v_res_2005_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(v_a_2003_, v_x_2004_);
lean_dec(v_x_2004_);
lean_dec_ref(v_a_2003_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(lean_object* v_m_2006_, lean_object* v_a_2007_){
_start:
{
lean_object* v_buckets_2008_; lean_object* v_parserName_2009_; lean_object* v_pos_2010_; lean_object* v___x_2011_; uint64_t v___x_2012_; uint64_t v___y_2014_; 
v_buckets_2008_ = lean_ctor_get(v_m_2006_, 1);
v_parserName_2009_ = lean_ctor_get(v_a_2007_, 1);
v_pos_2010_ = lean_ctor_get(v_a_2007_, 2);
v___x_2011_ = lean_array_get_size(v_buckets_2008_);
v___x_2012_ = l_String_instHashableRaw_hash(v_pos_2010_);
if (lean_obj_tag(v_parserName_2009_) == 0)
{
uint64_t v___x_2029_; 
v___x_2029_ = 1723ULL;
v___y_2014_ = v___x_2029_;
goto v___jp_2013_;
}
else
{
uint64_t v_hash_2030_; 
v_hash_2030_ = lean_ctor_get_uint64(v_parserName_2009_, sizeof(void*)*2);
v___y_2014_ = v_hash_2030_;
goto v___jp_2013_;
}
v___jp_2013_:
{
uint64_t v___x_2015_; uint64_t v___x_2016_; uint64_t v___x_2017_; uint64_t v_fold_2018_; uint64_t v___x_2019_; uint64_t v___x_2020_; uint64_t v___x_2021_; size_t v___x_2022_; size_t v___x_2023_; size_t v___x_2024_; size_t v___x_2025_; size_t v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2015_ = lean_uint64_mix_hash(v___x_2012_, v___y_2014_);
v___x_2016_ = 32ULL;
v___x_2017_ = lean_uint64_shift_right(v___x_2015_, v___x_2016_);
v_fold_2018_ = lean_uint64_xor(v___x_2015_, v___x_2017_);
v___x_2019_ = 16ULL;
v___x_2020_ = lean_uint64_shift_right(v_fold_2018_, v___x_2019_);
v___x_2021_ = lean_uint64_xor(v_fold_2018_, v___x_2020_);
v___x_2022_ = lean_uint64_to_usize(v___x_2021_);
v___x_2023_ = lean_usize_of_nat(v___x_2011_);
v___x_2024_ = ((size_t)1ULL);
v___x_2025_ = lean_usize_sub(v___x_2023_, v___x_2024_);
v___x_2026_ = lean_usize_land(v___x_2022_, v___x_2025_);
v___x_2027_ = lean_array_uget_borrowed(v_buckets_2008_, v___x_2026_);
v___x_2028_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(v_a_2007_, v___x_2027_);
return v___x_2028_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg___boxed(lean_object* v_m_2031_, lean_object* v_a_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(v_m_2031_, v_a_2032_);
lean_dec_ref(v_a_2032_);
lean_dec_ref(v_m_2031_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withCacheFn(lean_object* v_parserName_2034_, lean_object* v_p_2035_, lean_object* v_c_2036_, lean_object* v_s_2037_){
_start:
{
lean_object* v_cache_2038_; lean_object* v_toCacheableParserContext_2039_; lean_object* v_stxStack_2040_; lean_object* v_pos_2041_; lean_object* v_recoveredErrors_2042_; lean_object* v___x_2044_; uint8_t v_isShared_2045_; uint8_t v_isSharedCheck_2091_; 
v_cache_2038_ = lean_ctor_get(v_s_2037_, 3);
lean_inc_ref(v_cache_2038_);
v_toCacheableParserContext_2039_ = lean_ctor_get(v_c_2036_, 2);
v_stxStack_2040_ = lean_ctor_get(v_s_2037_, 0);
v_pos_2041_ = lean_ctor_get(v_s_2037_, 2);
v_recoveredErrors_2042_ = lean_ctor_get(v_s_2037_, 5);
v_isSharedCheck_2091_ = !lean_is_exclusive(v_s_2037_);
if (v_isSharedCheck_2091_ == 0)
{
lean_object* v_unused_2092_; lean_object* v_unused_2093_; lean_object* v_unused_2094_; 
v_unused_2092_ = lean_ctor_get(v_s_2037_, 4);
lean_dec(v_unused_2092_);
v_unused_2093_ = lean_ctor_get(v_s_2037_, 3);
lean_dec(v_unused_2093_);
v_unused_2094_ = lean_ctor_get(v_s_2037_, 1);
lean_dec(v_unused_2094_);
v___x_2044_ = v_s_2037_;
v_isShared_2045_ = v_isSharedCheck_2091_;
goto v_resetjp_2043_;
}
else
{
lean_inc(v_recoveredErrors_2042_);
lean_inc(v_pos_2041_);
lean_inc(v_stxStack_2040_);
lean_dec(v_s_2037_);
v___x_2044_ = lean_box(0);
v_isShared_2045_ = v_isSharedCheck_2091_;
goto v_resetjp_2043_;
}
v_resetjp_2043_:
{
lean_object* v_parserCache_2046_; lean_object* v_key_2047_; lean_object* v___x_2048_; 
v_parserCache_2046_ = lean_ctor_get(v_cache_2038_, 1);
lean_inc(v_pos_2041_);
lean_inc_ref(v_toCacheableParserContext_2039_);
v_key_2047_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_key_2047_, 0, v_toCacheableParserContext_2039_);
lean_ctor_set(v_key_2047_, 1, v_parserName_2034_);
lean_ctor_set(v_key_2047_, 2, v_pos_2041_);
v___x_2048_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(v_parserCache_2046_, v_key_2047_);
if (lean_obj_tag(v___x_2048_) == 1)
{
lean_object* v_val_2049_; lean_object* v_stx_2050_; lean_object* v_lhsPrec_2051_; lean_object* v_newPos_2052_; lean_object* v_errorMsg_2053_; lean_object* v___x_2054_; lean_object* v___x_2056_; 
lean_dec_ref_known(v_key_2047_, 3);
lean_dec(v_pos_2041_);
lean_dec_ref(v_c_2036_);
lean_dec_ref(v_p_2035_);
v_val_2049_ = lean_ctor_get(v___x_2048_, 0);
lean_inc(v_val_2049_);
lean_dec_ref_known(v___x_2048_, 1);
v_stx_2050_ = lean_ctor_get(v_val_2049_, 0);
lean_inc(v_stx_2050_);
v_lhsPrec_2051_ = lean_ctor_get(v_val_2049_, 1);
lean_inc(v_lhsPrec_2051_);
v_newPos_2052_ = lean_ctor_get(v_val_2049_, 2);
lean_inc(v_newPos_2052_);
v_errorMsg_2053_ = lean_ctor_get(v_val_2049_, 3);
lean_inc(v_errorMsg_2053_);
lean_dec(v_val_2049_);
v___x_2054_ = l_Lean_Parser_SyntaxStack_push(v_stxStack_2040_, v_stx_2050_);
if (v_isShared_2045_ == 0)
{
lean_ctor_set(v___x_2044_, 4, v_errorMsg_2053_);
lean_ctor_set(v___x_2044_, 2, v_newPos_2052_);
lean_ctor_set(v___x_2044_, 1, v_lhsPrec_2051_);
lean_ctor_set(v___x_2044_, 0, v___x_2054_);
v___x_2056_ = v___x_2044_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v___x_2054_);
lean_ctor_set(v_reuseFailAlloc_2057_, 1, v_lhsPrec_2051_);
lean_ctor_set(v_reuseFailAlloc_2057_, 2, v_newPos_2052_);
lean_ctor_set(v_reuseFailAlloc_2057_, 3, v_cache_2038_);
lean_ctor_set(v_reuseFailAlloc_2057_, 4, v_errorMsg_2053_);
lean_ctor_set(v_reuseFailAlloc_2057_, 5, v_recoveredErrors_2042_);
v___x_2056_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
return v___x_2056_;
}
}
else
{
lean_object* v_raw_2058_; lean_object* v_initStackSz_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2063_; 
lean_dec(v___x_2048_);
v_raw_2058_ = lean_ctor_get(v_stxStack_2040_, 0);
v_initStackSz_2059_ = lean_array_get_size(v_raw_2058_);
v___x_2060_ = lean_unsigned_to_nat(0u);
v___x_2061_ = lean_box(0);
if (v_isShared_2045_ == 0)
{
lean_ctor_set(v___x_2044_, 4, v___x_2061_);
lean_ctor_set(v___x_2044_, 1, v___x_2060_);
v___x_2063_ = v___x_2044_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v_stxStack_2040_);
lean_ctor_set(v_reuseFailAlloc_2090_, 1, v___x_2060_);
lean_ctor_set(v_reuseFailAlloc_2090_, 2, v_pos_2041_);
lean_ctor_set(v_reuseFailAlloc_2090_, 3, v_cache_2038_);
lean_ctor_set(v_reuseFailAlloc_2090_, 4, v___x_2061_);
lean_ctor_set(v_reuseFailAlloc_2090_, 5, v_recoveredErrors_2042_);
v___x_2063_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
lean_object* v_s_2064_; lean_object* v_cache_2065_; lean_object* v_stxStack_2066_; lean_object* v_lhsPrec_2067_; lean_object* v_pos_2068_; lean_object* v_errorMsg_2069_; lean_object* v_recoveredErrors_2070_; lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2089_; 
v_s_2064_ = l___private_Lean_Parser_Types_0__Lean_Parser_withStackDrop(v_initStackSz_2059_, v_p_2035_, v_c_2036_, v___x_2063_);
v_cache_2065_ = lean_ctor_get(v_s_2064_, 3);
v_stxStack_2066_ = lean_ctor_get(v_s_2064_, 0);
v_lhsPrec_2067_ = lean_ctor_get(v_s_2064_, 1);
v_pos_2068_ = lean_ctor_get(v_s_2064_, 2);
v_errorMsg_2069_ = lean_ctor_get(v_s_2064_, 4);
v_recoveredErrors_2070_ = lean_ctor_get(v_s_2064_, 5);
v_isSharedCheck_2089_ = !lean_is_exclusive(v_s_2064_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2072_ = v_s_2064_;
v_isShared_2073_ = v_isSharedCheck_2089_;
goto v_resetjp_2071_;
}
else
{
lean_inc(v_recoveredErrors_2070_);
lean_inc(v_errorMsg_2069_);
lean_inc(v_cache_2065_);
lean_inc(v_pos_2068_);
lean_inc(v_lhsPrec_2067_);
lean_inc(v_stxStack_2066_);
lean_dec(v_s_2064_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2089_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
lean_object* v_tokenCache_2074_; lean_object* v_parserCache_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2088_; 
v_tokenCache_2074_ = lean_ctor_get(v_cache_2065_, 0);
v_parserCache_2075_ = lean_ctor_get(v_cache_2065_, 1);
v_isSharedCheck_2088_ = !lean_is_exclusive(v_cache_2065_);
if (v_isSharedCheck_2088_ == 0)
{
v___x_2077_ = v_cache_2065_;
v_isShared_2078_ = v_isSharedCheck_2088_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_parserCache_2075_);
lean_inc(v_tokenCache_2074_);
lean_dec(v_cache_2065_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2088_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2083_; 
v___x_2079_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2066_);
lean_inc(v_errorMsg_2069_);
lean_inc(v_pos_2068_);
lean_inc(v_lhsPrec_2067_);
v___x_2080_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2080_, 0, v___x_2079_);
lean_ctor_set(v___x_2080_, 1, v_lhsPrec_2067_);
lean_ctor_set(v___x_2080_, 2, v_pos_2068_);
lean_ctor_set(v___x_2080_, 3, v_errorMsg_2069_);
v___x_2081_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1___redArg(v_parserCache_2075_, v_key_2047_, v___x_2080_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 1, v___x_2081_);
v___x_2083_ = v___x_2077_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v_tokenCache_2074_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v___x_2081_);
v___x_2083_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
lean_object* v___x_2085_; 
if (v_isShared_2073_ == 0)
{
lean_ctor_set(v___x_2072_, 3, v___x_2083_);
v___x_2085_ = v___x_2072_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2086_; 
v_reuseFailAlloc_2086_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2086_, 0, v_stxStack_2066_);
lean_ctor_set(v_reuseFailAlloc_2086_, 1, v_lhsPrec_2067_);
lean_ctor_set(v_reuseFailAlloc_2086_, 2, v_pos_2068_);
lean_ctor_set(v_reuseFailAlloc_2086_, 3, v___x_2083_);
lean_ctor_set(v_reuseFailAlloc_2086_, 4, v_errorMsg_2069_);
lean_ctor_set(v_reuseFailAlloc_2086_, 5, v_recoveredErrors_2070_);
v___x_2085_ = v_reuseFailAlloc_2086_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
return v___x_2085_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0(lean_object* v_00_u03b2_2095_, lean_object* v_m_2096_, lean_object* v_a_2097_){
_start:
{
lean_object* v___x_2098_; 
v___x_2098_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(v_m_2096_, v_a_2097_);
return v___x_2098_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___boxed(lean_object* v_00_u03b2_2099_, lean_object* v_m_2100_, lean_object* v_a_2101_){
_start:
{
lean_object* v_res_2102_; 
v_res_2102_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0(v_00_u03b2_2099_, v_m_2100_, v_a_2101_);
lean_dec_ref(v_a_2101_);
lean_dec_ref(v_m_2100_);
return v_res_2102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1(lean_object* v_00_u03b2_2103_, lean_object* v_m_2104_, lean_object* v_a_2105_, lean_object* v_b_2106_){
_start:
{
lean_object* v___x_2107_; 
v___x_2107_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1___redArg(v_m_2104_, v_a_2105_, v_b_2106_);
return v___x_2107_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0(lean_object* v_00_u03b2_2108_, lean_object* v_a_2109_, lean_object* v_x_2110_){
_start:
{
lean_object* v___x_2111_; 
v___x_2111_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(v_a_2109_, v_x_2110_);
return v___x_2111_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2112_, lean_object* v_a_2113_, lean_object* v_x_2114_){
_start:
{
lean_object* v_res_2115_; 
v_res_2115_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0(v_00_u03b2_2112_, v_a_2113_, v_x_2114_);
lean_dec(v_x_2114_);
lean_dec_ref(v_a_2113_);
return v_res_2115_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2(lean_object* v_00_u03b2_2116_, lean_object* v_a_2117_, lean_object* v_x_2118_){
_start:
{
uint8_t v___x_2119_; 
v___x_2119_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(v_a_2117_, v_x_2118_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2120_, lean_object* v_a_2121_, lean_object* v_x_2122_){
_start:
{
uint8_t v_res_2123_; lean_object* v_r_2124_; 
v_res_2123_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2(v_00_u03b2_2120_, v_a_2121_, v_x_2122_);
lean_dec(v_x_2122_);
lean_dec_ref(v_a_2121_);
v_r_2124_ = lean_box(v_res_2123_);
return v_r_2124_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3(lean_object* v_00_u03b2_2125_, lean_object* v_data_2126_){
_start:
{
lean_object* v___x_2127_; 
v___x_2127_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3___redArg(v_data_2126_);
return v___x_2127_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4(lean_object* v_00_u03b2_2128_, lean_object* v_a_2129_, lean_object* v_b_2130_, lean_object* v_x_2131_){
_start:
{
lean_object* v___x_2132_; 
v___x_2132_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(v_a_2129_, v_b_2130_, v_x_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2133_, lean_object* v_i_2134_, lean_object* v_source_2135_, lean_object* v_target_2136_){
_start:
{
lean_object* v___x_2137_; 
v___x_2137_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4___redArg(v_i_2134_, v_source_2135_, v_target_2136_);
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_2138_, lean_object* v_x_2139_, lean_object* v_x_2140_){
_start:
{
lean_object* v___x_2141_; 
v___x_2141_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5___redArg(v_x_2139_, v_x_2140_);
return v___x_2141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withCache(lean_object* v_parserName_2142_, lean_object* v_p_2143_){
_start:
{
lean_object* v_info_2144_; lean_object* v_fn_2145_; lean_object* v___x_2147_; uint8_t v_isShared_2148_; uint8_t v_isSharedCheck_2153_; 
v_info_2144_ = lean_ctor_get(v_p_2143_, 0);
v_fn_2145_ = lean_ctor_get(v_p_2143_, 1);
v_isSharedCheck_2153_ = !lean_is_exclusive(v_p_2143_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2147_ = v_p_2143_;
v_isShared_2148_ = v_isSharedCheck_2153_;
goto v_resetjp_2146_;
}
else
{
lean_inc(v_fn_2145_);
lean_inc(v_info_2144_);
lean_dec(v_p_2143_);
v___x_2147_ = lean_box(0);
v_isShared_2148_ = v_isSharedCheck_2153_;
goto v_resetjp_2146_;
}
v_resetjp_2146_:
{
lean_object* v___x_2149_; lean_object* v___x_2151_; 
v___x_2149_ = lean_alloc_closure((void*)(l_Lean_Parser_withCacheFn), 4, 2);
lean_closure_set(v___x_2149_, 0, v_parserName_2142_);
lean_closure_set(v___x_2149_, 1, v_fn_2145_);
if (v_isShared_2148_ == 0)
{
lean_ctor_set(v___x_2147_, 1, v___x_2149_);
v___x_2151_ = v___x_2147_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_info_2144_);
lean_ctor_set(v_reuseFailAlloc_2152_, 1, v___x_2149_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
return v___x_2151_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1(){
_start:
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2161_ = ((lean_object*)(l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1));
v___x_2162_ = ((lean_object*)(l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_2161_, v___x_2162_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___boxed(lean_object* v_a_2165_){
_start:
{
lean_object* v_res_2166_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1();
v_res_2166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2166_, 0, _res.v0);
}
return v_res_2166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserFn_run(lean_object* v_p_2174_, lean_object* v_ictx_2175_, lean_object* v_pmctx_2176_, lean_object* v_tokens_2177_, lean_object* v_s_2178_){
_start:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2179_ = ((lean_object*)(l_Lean_Parser_ParserFn_run___closed__1));
v___x_2180_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2180_, 0, v_ictx_2175_);
lean_ctor_set(v___x_2180_, 1, v_pmctx_2176_);
lean_ctor_set(v___x_2180_, 2, v___x_2179_);
lean_ctor_set(v___x_2180_, 3, v_tokens_2177_);
v___x_2181_ = lean_apply_2(v_p_2174_, v___x_2180_, v_s_2178_);
return v___x_2181_;
}
}
lean_object* runtime_initialize_Lean_Data_Trie(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Extension(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Parser_Types(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Trie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Parser_maxPrec = _init_l_Lean_Parser_maxPrec();
lean_mark_persistent(l_Lean_Parser_maxPrec);
l_Lean_Parser_argPrec = _init_l_Lean_Parser_argPrec();
lean_mark_persistent(l_Lean_Parser_argPrec);
l_Lean_Parser_leadPrec = _init_l_Lean_Parser_leadPrec();
lean_mark_persistent(l_Lean_Parser_leadPrec);
l_Lean_Parser_minPrec = _init_l_Lean_Parser_minPrec();
lean_mark_persistent(l_Lean_Parser_minPrec);
l_Lean_Parser_instInhabitedInputContext = _init_l_Lean_Parser_instInhabitedInputContext();
lean_mark_persistent(l_Lean_Parser_instInhabitedInputContext);
l_Lean_Parser_instInhabitedFirstTokens_default = _init_l_Lean_Parser_instInhabitedFirstTokens_default();
lean_mark_persistent(l_Lean_Parser_instInhabitedFirstTokens_default);
l_Lean_Parser_instInhabitedFirstTokens = _init_l_Lean_Parser_instInhabitedFirstTokens();
lean_mark_persistent(l_Lean_Parser_instInhabitedFirstTokens);
res = l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Parser_Types(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_Parser_InputContext_endPos__valid___autoParam = _init_l_Lean_Parser_InputContext_endPos__valid___autoParam();
lean_mark_persistent(l_Lean_Parser_InputContext_endPos__valid___autoParam);
l_Lean_Parser_InputContext_mk___auto__1 = _init_l_Lean_Parser_InputContext_mk___auto__1();
lean_mark_persistent(l_Lean_Parser_InputContext_mk___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Trie(uint8_t builtin);
lean_object* initialize_Lean_DocString_Extension(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Parser_Types(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Trie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Parser_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Parser_Types(builtin);
}
#ifdef __cplusplus
}
#endif
