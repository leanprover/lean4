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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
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
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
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
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_addBuiltinDocString(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedFileMap_default;
uint8_t l_Array_isEqvAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_Error_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "; "};
static const lean_object* l_Lean_Parser_Error_toString___closed__0 = (const lean_object*)&l_Lean_Parser_Error_toString___closed__0_value;
static const lean_string_object l_Lean_Parser_Error_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "expected "};
static const lean_object* l_Lean_Parser_Error_toString___closed__1 = (const lean_object*)&l_Lean_Parser_Error_toString___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_Error_toString(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1();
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
default: 
{
lean_object* v___x_106_; 
v___x_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_106_, 0, v_x_60_);
lean_ctor_set(v___x_106_, 1, v_x_61_);
v___y_76_ = v___x_106_;
goto v___jp_75_;
}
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___redArg(lean_object* v_hi_582_, lean_object* v_pivot_583_, lean_object* v_as_584_, lean_object* v_i_585_, lean_object* v_k_586_){
_start:
{
uint8_t v___x_587_; 
v___x_587_ = lean_nat_dec_lt(v_k_586_, v_hi_582_);
if (v___x_587_ == 0)
{
lean_object* v___x_588_; lean_object* v___x_589_; 
lean_dec(v_k_586_);
v___x_588_ = lean_array_fswap(v_as_584_, v_i_585_, v_hi_582_);
v___x_589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_589_, 0, v_i_585_);
lean_ctor_set(v___x_589_, 1, v___x_588_);
return v___x_589_;
}
else
{
lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_590_ = lean_array_fget_borrowed(v_as_584_, v_k_586_);
v___x_591_ = lean_string_dec_lt(v___x_590_, v_pivot_583_);
if (v___x_591_ == 0)
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = lean_unsigned_to_nat(1u);
v___x_593_ = lean_nat_add(v_k_586_, v___x_592_);
lean_dec(v_k_586_);
v_k_586_ = v___x_593_;
goto _start;
}
else
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_595_ = lean_array_fswap(v_as_584_, v_i_585_, v_k_586_);
v___x_596_ = lean_unsigned_to_nat(1u);
v___x_597_ = lean_nat_add(v_i_585_, v___x_596_);
lean_dec(v_i_585_);
v___x_598_ = lean_nat_add(v_k_586_, v___x_596_);
lean_dec(v_k_586_);
v_as_584_ = v___x_595_;
v_i_585_ = v___x_597_;
v_k_586_ = v___x_598_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___redArg___boxed(lean_object* v_hi_600_, lean_object* v_pivot_601_, lean_object* v_as_602_, lean_object* v_i_603_, lean_object* v_k_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___redArg(v_hi_600_, v_pivot_601_, v_as_602_, v_i_603_, v_k_604_);
lean_dec_ref(v_pivot_601_);
lean_dec(v_hi_600_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(lean_object* v_n_606_, lean_object* v_as_607_, lean_object* v_lo_608_, lean_object* v_hi_609_){
_start:
{
lean_object* v___y_611_; uint8_t v___x_621_; 
v___x_621_ = lean_nat_dec_lt(v_lo_608_, v_hi_609_);
if (v___x_621_ == 0)
{
lean_dec(v_lo_608_);
return v_as_607_;
}
else
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v_mid_624_; lean_object* v___y_626_; lean_object* v___y_632_; lean_object* v___x_637_; lean_object* v___x_638_; uint8_t v___x_639_; 
v___x_622_ = lean_nat_add(v_lo_608_, v_hi_609_);
v___x_623_ = lean_unsigned_to_nat(1u);
v_mid_624_ = lean_nat_shiftr(v___x_622_, v___x_623_);
lean_dec(v___x_622_);
v___x_637_ = lean_array_fget_borrowed(v_as_607_, v_mid_624_);
v___x_638_ = lean_array_fget_borrowed(v_as_607_, v_lo_608_);
v___x_639_ = lean_string_dec_lt(v___x_637_, v___x_638_);
if (v___x_639_ == 0)
{
v___y_632_ = v_as_607_;
goto v___jp_631_;
}
else
{
lean_object* v___x_640_; 
v___x_640_ = lean_array_fswap(v_as_607_, v_lo_608_, v_mid_624_);
v___y_632_ = v___x_640_;
goto v___jp_631_;
}
v___jp_625_:
{
lean_object* v___x_627_; lean_object* v___x_628_; uint8_t v___x_629_; 
v___x_627_ = lean_array_fget_borrowed(v___y_626_, v_mid_624_);
v___x_628_ = lean_array_fget_borrowed(v___y_626_, v_hi_609_);
v___x_629_ = lean_string_dec_lt(v___x_627_, v___x_628_);
if (v___x_629_ == 0)
{
lean_dec(v_mid_624_);
v___y_611_ = v___y_626_;
goto v___jp_610_;
}
else
{
lean_object* v___x_630_; 
v___x_630_ = lean_array_fswap(v___y_626_, v_mid_624_, v_hi_609_);
lean_dec(v_mid_624_);
v___y_611_ = v___x_630_;
goto v___jp_610_;
}
}
v___jp_631_:
{
lean_object* v___x_633_; lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_633_ = lean_array_fget_borrowed(v___y_632_, v_hi_609_);
v___x_634_ = lean_array_fget_borrowed(v___y_632_, v_lo_608_);
v___x_635_ = lean_string_dec_lt(v___x_633_, v___x_634_);
if (v___x_635_ == 0)
{
v___y_626_ = v___y_632_;
goto v___jp_625_;
}
else
{
lean_object* v___x_636_; 
v___x_636_ = lean_array_fswap(v___y_632_, v_lo_608_, v_hi_609_);
v___y_626_ = v___x_636_;
goto v___jp_625_;
}
}
}
v___jp_610_:
{
lean_object* v_pivot_612_; lean_object* v___x_613_; lean_object* v_fst_614_; lean_object* v_snd_615_; uint8_t v___x_616_; 
v_pivot_612_ = lean_array_fget(v___y_611_, v_hi_609_);
lean_inc_n(v_lo_608_, 2);
v___x_613_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___redArg(v_hi_609_, v_pivot_612_, v___y_611_, v_lo_608_, v_lo_608_);
lean_dec(v_pivot_612_);
v_fst_614_ = lean_ctor_get(v___x_613_, 0);
lean_inc(v_fst_614_);
v_snd_615_ = lean_ctor_get(v___x_613_, 1);
lean_inc(v_snd_615_);
lean_dec_ref(v___x_613_);
v___x_616_ = lean_nat_dec_le(v_hi_609_, v_fst_614_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_617_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(v_n_606_, v_snd_615_, v_lo_608_, v_fst_614_);
v___x_618_ = lean_unsigned_to_nat(1u);
v___x_619_ = lean_nat_add(v_fst_614_, v___x_618_);
lean_dec(v_fst_614_);
v_as_607_ = v___x_617_;
v_lo_608_ = v___x_619_;
goto _start;
}
else
{
lean_dec(v_fst_614_);
lean_dec(v_lo_608_);
return v_snd_615_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___redArg___boxed(lean_object* v_n_641_, lean_object* v_as_642_, lean_object* v_lo_643_, lean_object* v_hi_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(v_n_641_, v_as_642_, v_lo_643_, v_hi_644_);
lean_dec(v_hi_644_);
lean_dec(v_n_641_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Error_toString(lean_object* v_e_648_){
_start:
{
lean_object* v___y_650_; lean_object* v___y_651_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v_unexpected_681_; lean_object* v_expected_682_; lean_object* v___y_684_; lean_object* v___x_694_; uint8_t v___x_695_; 
v_unexpected_681_ = lean_ctor_get(v_e_648_, 1);
lean_inc_ref(v_unexpected_681_);
v_expected_682_ = lean_ctor_get(v_e_648_, 2);
lean_inc(v_expected_682_);
lean_dec_ref(v_e_648_);
v___x_694_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_695_ = lean_string_dec_eq(v_unexpected_681_, v___x_694_);
if (v___x_695_ == 0)
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = lean_box(0);
v___x_697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_697_, 0, v_unexpected_681_);
lean_ctor_set(v___x_697_, 1, v___x_696_);
v___y_684_ = v___x_697_;
goto v___jp_683_;
}
else
{
lean_object* v___x_698_; 
lean_dec_ref(v_unexpected_681_);
v___x_698_ = lean_box(0);
v___y_684_ = v___x_698_;
goto v___jp_683_;
}
v___jp_649_:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_652_ = ((lean_object*)(l_Lean_Parser_Error_toString___closed__0));
v___x_653_ = l_List_appendTR___redArg(v___y_650_, v___y_651_);
v___x_654_ = l_String_intercalate(v___x_652_, v___x_653_);
return v___x_654_;
}
v___jp_655_:
{
lean_object* v___x_659_; lean_object* v_expected_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_659_ = lean_array_to_list(v___y_658_);
v_expected_660_ = l_List_eraseReps___at___00Lean_Parser_Error_toString_spec__0(v___x_659_);
v___x_661_ = ((lean_object*)(l_Lean_Parser_Error_toString___closed__1));
v___x_662_ = l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString(v_expected_660_);
v___x_663_ = lean_string_append(v___x_661_, v___x_662_);
lean_dec_ref(v___x_662_);
v___x_664_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
lean_ctor_set(v___x_664_, 1, v___y_657_);
v___y_650_ = v___y_656_;
v___y_651_ = v___x_664_;
goto v___jp_649_;
}
v___jp_665_:
{
lean_object* v___x_672_; 
v___x_672_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(v___y_669_, v___y_668_, v___y_670_, v___y_671_);
lean_dec(v___y_671_);
lean_dec(v___y_669_);
v___y_656_ = v___y_666_;
v___y_657_ = v___y_667_;
v___y_658_ = v___x_672_;
goto v___jp_655_;
}
v___jp_673_:
{
uint8_t v___x_680_; 
v___x_680_ = lean_nat_dec_le(v___y_679_, v___y_675_);
if (v___x_680_ == 0)
{
lean_dec(v___y_675_);
lean_inc(v___y_679_);
v___y_666_ = v___y_674_;
v___y_667_ = v___y_676_;
v___y_668_ = v___y_678_;
v___y_669_ = v___y_677_;
v___y_670_ = v___y_679_;
v___y_671_ = v___y_679_;
goto v___jp_665_;
}
else
{
v___y_666_ = v___y_674_;
v___y_667_ = v___y_676_;
v___y_668_ = v___y_678_;
v___y_669_ = v___y_677_;
v___y_670_ = v___y_679_;
v___y_671_ = v___y_675_;
goto v___jp_665_;
}
}
v___jp_683_:
{
lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_685_ = lean_box(0);
v___x_686_ = l_List_beq___at___00Lean_Parser_instBEqError_beq_spec__0(v_expected_682_, v___x_685_);
if (v___x_686_ == 0)
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_687_ = lean_array_mk(v_expected_682_);
v___x_688_ = lean_array_get_size(v___x_687_);
v___x_689_ = lean_unsigned_to_nat(0u);
v___x_690_ = lean_nat_dec_eq(v___x_688_, v___x_689_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; lean_object* v___x_692_; uint8_t v___x_693_; 
v___x_691_ = lean_unsigned_to_nat(1u);
v___x_692_ = lean_nat_sub(v___x_688_, v___x_691_);
v___x_693_ = lean_nat_dec_le(v___x_689_, v___x_692_);
if (v___x_693_ == 0)
{
lean_inc(v___x_692_);
v___y_674_ = v___y_684_;
v___y_675_ = v___x_692_;
v___y_676_ = v___x_685_;
v___y_677_ = v___x_688_;
v___y_678_ = v___x_687_;
v___y_679_ = v___x_692_;
goto v___jp_673_;
}
else
{
v___y_674_ = v___y_684_;
v___y_675_ = v___x_692_;
v___y_676_ = v___x_685_;
v___y_677_ = v___x_688_;
v___y_678_ = v___x_687_;
v___y_679_ = v___x_689_;
goto v___jp_673_;
}
}
else
{
v___y_656_ = v___y_684_;
v___y_657_ = v___x_685_;
v___y_658_ = v___x_687_;
goto v___jp_655_;
}
}
else
{
lean_dec(v_expected_682_);
v___y_650_ = v___y_684_;
v___y_651_ = v___x_685_;
goto v___jp_649_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1(lean_object* v_n_699_, lean_object* v_as_700_, lean_object* v_lo_701_, lean_object* v_hi_702_, lean_object* v_w_703_, lean_object* v_hlo_704_, lean_object* v_hhi_705_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___redArg(v_n_699_, v_as_700_, v_lo_701_, v_hi_702_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1___boxed(lean_object* v_n_707_, lean_object* v_as_708_, lean_object* v_lo_709_, lean_object* v_hi_710_, lean_object* v_w_711_, lean_object* v_hlo_712_, lean_object* v_hhi_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1(v_n_707_, v_as_708_, v_lo_709_, v_hi_710_, v_w_711_, v_hlo_712_, v_hhi_713_);
lean_dec(v_hi_710_);
lean_dec(v_n_707_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1(lean_object* v_n_715_, lean_object* v_lo_716_, lean_object* v_hi_717_, lean_object* v_hhi_718_, lean_object* v_pivot_719_, lean_object* v_as_720_, lean_object* v_i_721_, lean_object* v_k_722_, lean_object* v_ilo_723_, lean_object* v_ik_724_, lean_object* v_w_725_){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___redArg(v_hi_717_, v_pivot_719_, v_as_720_, v_i_721_, v_k_722_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1___boxed(lean_object* v_n_727_, lean_object* v_lo_728_, lean_object* v_hi_729_, lean_object* v_hhi_730_, lean_object* v_pivot_731_, lean_object* v_as_732_, lean_object* v_i_733_, lean_object* v_k_734_, lean_object* v_ilo_735_, lean_object* v_ik_736_, lean_object* v_w_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Parser_Error_toString_spec__1_spec__1(v_n_727_, v_lo_728_, v_hi_729_, v_hhi_730_, v_pivot_731_, v_as_732_, v_i_733_, v_k_734_, v_ilo_735_, v_ik_736_, v_w_737_);
lean_dec_ref(v_pivot_731_);
lean_dec(v_hi_729_);
lean_dec(v_lo_728_);
lean_dec(v_n_727_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Error_merge(lean_object* v_e_u2081_741_, lean_object* v_e_u2082_742_){
_start:
{
lean_object* v_unexpectedTk_743_; lean_object* v_unexpected_744_; lean_object* v_expected_745_; lean_object* v___y_747_; lean_object* v___x_759_; uint8_t v___x_760_; 
v_unexpectedTk_743_ = lean_ctor_get(v_e_u2082_742_, 0);
lean_inc(v_unexpectedTk_743_);
v_unexpected_744_ = lean_ctor_get(v_e_u2082_742_, 1);
lean_inc_ref(v_unexpected_744_);
v_expected_745_ = lean_ctor_get(v_e_u2082_742_, 2);
lean_inc(v_expected_745_);
lean_dec_ref(v_e_u2082_742_);
v___x_759_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_760_ = lean_string_dec_eq(v_unexpected_744_, v___x_759_);
if (v___x_760_ == 0)
{
v___y_747_ = v_unexpected_744_;
goto v___jp_746_;
}
else
{
lean_object* v_unexpected_761_; 
lean_dec_ref(v_unexpected_744_);
v_unexpected_761_ = lean_ctor_get(v_e_u2081_741_, 1);
lean_inc_ref(v_unexpected_761_);
v___y_747_ = v_unexpected_761_;
goto v___jp_746_;
}
v___jp_746_:
{
lean_object* v_expected_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_756_; 
v_expected_748_ = lean_ctor_get(v_e_u2081_741_, 2);
v_isSharedCheck_756_ = !lean_is_exclusive(v_e_u2081_741_);
if (v_isSharedCheck_756_ == 0)
{
lean_object* v_unused_757_; lean_object* v_unused_758_; 
v_unused_757_ = lean_ctor_get(v_e_u2081_741_, 1);
lean_dec(v_unused_757_);
v_unused_758_ = lean_ctor_get(v_e_u2081_741_, 0);
lean_dec(v_unused_758_);
v___x_750_ = v_e_u2081_741_;
v_isShared_751_ = v_isSharedCheck_756_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_expected_748_);
lean_dec(v_e_u2081_741_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_756_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_752_; lean_object* v___x_754_; 
v___x_752_ = l_List_appendTR___redArg(v_expected_748_, v_expected_745_);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 2, v___x_752_);
lean_ctor_set(v___x_750_, 1, v___y_747_);
lean_ctor_set(v___x_750_, 0, v_unexpectedTk_743_);
v___x_754_ = v___x_750_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v_unexpectedTk_743_);
lean_ctor_set(v_reuseFailAlloc_755_, 1, v___y_747_);
lean_ctor_set(v_reuseFailAlloc_755_, 2, v___x_752_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
return v___x_754_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0(lean_object* v_x_762_, lean_object* v_x_763_){
_start:
{
if (!lean_is_scalar(v_x_762_))
{
if (!lean_is_scalar(v_x_763_))
{
lean_object* v_val_767_; lean_object* v_val_768_; uint8_t v_decide_769_; 
v_val_767_ = lean_ctor_get(v_x_762_, 0);
v_val_768_ = lean_ctor_get(v_x_763_, 0);
v_decide_769_ = lean_nat_dec_eq(v_val_767_, v_val_768_);
return v_decide_769_;
}
else
{
uint8_t v___x_766_; 
v___x_766_ = 0;
return v___x_766_;
}
}
else
{
if (!lean_is_scalar(v_x_763_))
{
uint8_t v___x_765_; 
v___x_765_ = 0;
return v___x_765_;
}
else
{
uint8_t v___x_764_; 
v___x_764_ = 1;
return v___x_764_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0___boxed(lean_object* v_x_770_, lean_object* v_x_771_){
_start:
{
uint8_t v_res_772_; lean_object* v_r_773_; 
v_res_772_ = l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0(v_x_770_, v_x_771_);
lean_dec(v_x_771_);
lean_dec(v_x_770_);
v_r_773_ = lean_box(v_res_772_);
return v_r_773_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(lean_object* v_xs_774_, lean_object* v_ys_775_, lean_object* v_x_776_){
_start:
{
lean_object* v_zero_777_; uint8_t v_isZero_778_; 
v_zero_777_ = lean_unsigned_to_nat(0u);
v_isZero_778_ = lean_nat_dec_eq(v_x_776_, v_zero_777_);
if (v_isZero_778_ == 1)
{
lean_dec(v_x_776_);
return v_isZero_778_;
}
else
{
lean_object* v_one_779_; lean_object* v_n_780_; lean_object* v___x_781_; lean_object* v___x_782_; uint8_t v___x_783_; 
v_one_779_ = lean_unsigned_to_nat(1u);
v_n_780_ = lean_nat_sub(v_x_776_, v_one_779_);
lean_dec(v_x_776_);
v___x_781_ = lean_array_fget_borrowed(v_xs_774_, v_n_780_);
v___x_782_ = lean_array_fget_borrowed(v_ys_775_, v_n_780_);
v___x_783_ = lean_string_dec_eq(v___x_781_, v___x_782_);
if (v___x_783_ == 0)
{
lean_dec(v_n_780_);
return v___x_783_;
}
else
{
v_x_776_ = v_n_780_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg___boxed(lean_object* v_xs_785_, lean_object* v_ys_786_, lean_object* v_x_787_){
_start:
{
uint8_t v_res_788_; lean_object* v_r_789_; 
v_res_788_ = l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(v_xs_785_, v_ys_786_, v_x_787_);
lean_dec_ref(v_ys_786_);
lean_dec_ref(v_xs_785_);
v_r_789_ = lean_box(v_res_788_);
return v_r_789_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqParserCacheKey_beq(lean_object* v_x_790_, lean_object* v_x_791_){
_start:
{
lean_object* v_toCacheableParserContext_792_; lean_object* v_parserName_793_; lean_object* v_pos_794_; lean_object* v_toCacheableParserContext_795_; lean_object* v_parserName_796_; lean_object* v_pos_797_; lean_object* v_prec_801_; lean_object* v_quotDepth_802_; uint8_t v_suppressInsideQuot_803_; lean_object* v_savedPos_x3f_804_; lean_object* v_forbiddenTks_805_; lean_object* v_prec_806_; lean_object* v_quotDepth_807_; uint8_t v_suppressInsideQuot_808_; lean_object* v_savedPos_x3f_809_; lean_object* v_forbiddenTks_810_; uint8_t v___x_820_; 
v_toCacheableParserContext_792_ = lean_ctor_get(v_x_790_, 0);
v_parserName_793_ = lean_ctor_get(v_x_790_, 1);
v_pos_794_ = lean_ctor_get(v_x_790_, 2);
v_toCacheableParserContext_795_ = lean_ctor_get(v_x_791_, 0);
v_parserName_796_ = lean_ctor_get(v_x_791_, 1);
v_pos_797_ = lean_ctor_get(v_x_791_, 2);
v_prec_801_ = lean_ctor_get(v_toCacheableParserContext_792_, 0);
v_quotDepth_802_ = lean_ctor_get(v_toCacheableParserContext_792_, 1);
v_suppressInsideQuot_803_ = lean_ctor_get_uint8(v_toCacheableParserContext_792_, sizeof(void*)*4);
v_savedPos_x3f_804_ = lean_ctor_get(v_toCacheableParserContext_792_, 2);
v_forbiddenTks_805_ = lean_ctor_get(v_toCacheableParserContext_792_, 3);
v_prec_806_ = lean_ctor_get(v_toCacheableParserContext_795_, 0);
v_quotDepth_807_ = lean_ctor_get(v_toCacheableParserContext_795_, 1);
v_suppressInsideQuot_808_ = lean_ctor_get_uint8(v_toCacheableParserContext_795_, sizeof(void*)*4);
v_savedPos_x3f_809_ = lean_ctor_get(v_toCacheableParserContext_795_, 2);
v_forbiddenTks_810_ = lean_ctor_get(v_toCacheableParserContext_795_, 3);
v___x_820_ = lean_nat_dec_eq(v_prec_801_, v_prec_806_);
if (v___x_820_ == 0)
{
return v___x_820_;
}
else
{
uint8_t v___x_821_; 
v___x_821_ = lean_nat_dec_eq(v_quotDepth_802_, v_quotDepth_807_);
if (v___x_821_ == 0)
{
return v___x_821_;
}
else
{
if (v_suppressInsideQuot_808_ == 0)
{
if (v_suppressInsideQuot_803_ == 0)
{
goto v___jp_811_;
}
else
{
return v_suppressInsideQuot_808_;
}
}
else
{
if (v_suppressInsideQuot_803_ == 0)
{
return v_suppressInsideQuot_803_;
}
else
{
goto v___jp_811_;
}
}
}
}
v___jp_798_:
{
uint8_t v___x_799_; 
v___x_799_ = lean_name_eq(v_parserName_793_, v_parserName_796_);
if (v___x_799_ == 0)
{
return v___x_799_;
}
else
{
uint8_t v_decide_800_; 
v_decide_800_ = lean_nat_dec_eq(v_pos_794_, v_pos_797_);
return v_decide_800_;
}
}
v___jp_811_:
{
uint8_t v___x_812_; 
v___x_812_ = l_instBEqOption_beq___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__0(v_savedPos_x3f_804_, v_savedPos_x3f_809_);
if (v___x_812_ == 0)
{
return v___x_812_;
}
else
{
size_t v___x_813_; size_t v___x_814_; uint8_t v___x_815_; 
v___x_813_ = lean_ptr_addr(v_forbiddenTks_805_);
v___x_814_ = lean_ptr_addr(v_forbiddenTks_810_);
v___x_815_ = lean_usize_dec_eq(v___x_813_, v___x_814_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; lean_object* v___x_817_; uint8_t v___x_818_; 
v___x_816_ = lean_array_get_size(v_forbiddenTks_805_);
v___x_817_ = lean_array_get_size(v_forbiddenTks_810_);
v___x_818_ = lean_nat_dec_eq(v___x_816_, v___x_817_);
if (v___x_818_ == 0)
{
return v___x_818_;
}
else
{
uint8_t v___x_819_; 
v___x_819_ = l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(v_forbiddenTks_805_, v_forbiddenTks_810_, v___x_816_);
if (v___x_819_ == 0)
{
return v___x_819_;
}
else
{
goto v___jp_798_;
}
}
}
else
{
goto v___jp_798_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqParserCacheKey_beq___boxed(lean_object* v_x_822_, lean_object* v_x_823_){
_start:
{
uint8_t v_res_824_; lean_object* v_r_825_; 
v_res_824_ = l_Lean_Parser_instBEqParserCacheKey_beq(v_x_822_, v_x_823_);
lean_dec_ref(v_x_823_);
lean_dec_ref(v_x_822_);
v_r_825_ = lean_box(v_res_824_);
return v_r_825_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1(lean_object* v_xs_826_, lean_object* v_ys_827_, lean_object* v_hsz_828_, lean_object* v_x_829_, lean_object* v_x_830_){
_start:
{
uint8_t v___x_831_; 
v___x_831_ = l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg(v_xs_826_, v_ys_827_, v_x_829_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___boxed(lean_object* v_xs_832_, lean_object* v_ys_833_, lean_object* v_hsz_834_, lean_object* v_x_835_, lean_object* v_x_836_){
_start:
{
uint8_t v_res_837_; lean_object* v_r_838_; 
v_res_837_ = l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1(v_xs_832_, v_ys_833_, v_hsz_834_, v_x_835_, v_x_836_);
lean_dec_ref(v_ys_833_);
lean_dec_ref(v_xs_832_);
v_r_838_ = lean_box(v_res_837_);
return v_r_838_;
}
}
LEAN_EXPORT uint64_t l_Lean_Parser_instHashableParserCacheKey___lam__0(lean_object* v_k_841_){
_start:
{
lean_object* v_parserName_842_; lean_object* v_pos_843_; uint64_t v___x_844_; 
v_parserName_842_ = lean_ctor_get(v_k_841_, 1);
v_pos_843_ = lean_ctor_get(v_k_841_, 2);
v___x_844_ = l_String_instHashableRaw_hash(v_pos_843_);
if (lean_obj_tag(v_parserName_842_) == 0)
{
uint64_t v___x_845_; uint64_t v___x_846_; 
v___x_845_ = 1723ULL;
v___x_846_ = lean_uint64_mix_hash(v___x_844_, v___x_845_);
return v___x_846_;
}
else
{
uint64_t v_hash_847_; uint64_t v___x_848_; 
v_hash_847_ = lean_ctor_get_uint64(v_parserName_842_, sizeof(void*)*2);
v___x_848_ = lean_uint64_mix_hash(v___x_844_, v_hash_847_);
return v___x_848_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instHashableParserCacheKey___lam__0___boxed(lean_object* v_k_849_){
_start:
{
uint64_t v_res_850_; lean_object* v_r_851_; 
v_res_850_ = l_Lean_Parser_instHashableParserCacheKey___lam__0(v_k_849_);
lean_dec_ref(v_k_849_);
v_r_851_ = lean_box_uint64(v_res_850_);
return v_r_851_;
}
}
static lean_object* _init_l_Lean_Parser_initCacheForInput___closed__0(void){
_start:
{
lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_854_ = lean_box(0);
v___x_855_ = lean_unsigned_to_nat(16u);
v___x_856_ = lean_mk_array(v___x_855_, v___x_854_);
return v___x_856_;
}
}
static lean_object* _init_l_Lean_Parser_initCacheForInput___closed__1(void){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_857_ = lean_obj_once(&l_Lean_Parser_initCacheForInput___closed__0, &l_Lean_Parser_initCacheForInput___closed__0_once, _init_l_Lean_Parser_initCacheForInput___closed__0);
v___x_858_ = lean_unsigned_to_nat(0u);
v___x_859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
lean_ctor_set(v___x_859_, 1, v___x_857_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_initCacheForInput(lean_object* v_input_860_){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_861_ = lean_string_utf8_byte_size(v_input_860_);
v___x_862_ = lean_unsigned_to_nat(1u);
v___x_863_ = lean_nat_add(v___x_861_, v___x_862_);
v___x_864_ = lean_unsigned_to_nat(0u);
v___x_865_ = lean_box(0);
v___x_866_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_866_, 0, v___x_863_);
lean_ctor_set(v___x_866_, 1, v___x_864_);
lean_ctor_set(v___x_866_, 2, v___x_865_);
v___x_867_ = lean_obj_once(&l_Lean_Parser_initCacheForInput___closed__1, &l_Lean_Parser_initCacheForInput___closed__1_once, _init_l_Lean_Parser_initCacheForInput___closed__1);
v___x_868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_868_, 0, v___x_866_);
lean_ctor_set(v___x_868_, 1, v___x_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_initCacheForInput___boxed(lean_object* v_input_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Lean_Parser_initCacheForInput(v_input_869_);
lean_dec_ref(v_input_869_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_toSubarray(lean_object* v_stack_871_){
_start:
{
lean_object* v_raw_872_; lean_object* v_drop_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v_raw_872_ = lean_ctor_get(v_stack_871_, 0);
lean_inc_ref(v_raw_872_);
v_drop_873_ = lean_ctor_get(v_stack_871_, 1);
lean_inc(v_drop_873_);
lean_dec_ref(v_stack_871_);
v___x_874_ = lean_array_get_size(v_raw_872_);
v___x_875_ = l_Array_toSubarray___redArg(v_raw_872_, v_drop_873_, v___x_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_size(lean_object* v_stack_882_){
_start:
{
lean_object* v_raw_883_; lean_object* v_drop_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v_raw_883_ = lean_ctor_get(v_stack_882_, 0);
v_drop_884_ = lean_ctor_get(v_stack_882_, 1);
v___x_885_ = lean_array_get_size(v_raw_883_);
v___x_886_ = lean_nat_sub(v___x_885_, v_drop_884_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_size___boxed(lean_object* v_stack_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l_Lean_Parser_SyntaxStack_size(v_stack_887_);
lean_dec_ref(v_stack_887_);
return v_res_888_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_SyntaxStack_isEmpty(lean_object* v_stack_889_){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; uint8_t v___x_892_; 
v___x_890_ = l_Lean_Parser_SyntaxStack_size(v_stack_889_);
v___x_891_ = lean_unsigned_to_nat(0u);
v___x_892_ = lean_nat_dec_eq(v___x_890_, v___x_891_);
lean_dec(v___x_890_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_isEmpty___boxed(lean_object* v_stack_893_){
_start:
{
uint8_t v_res_894_; lean_object* v_r_895_; 
v_res_894_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stack_893_);
lean_dec_ref(v_stack_893_);
v_r_895_ = lean_box(v_res_894_);
return v_r_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_shrink(lean_object* v_stack_896_, lean_object* v_n_897_){
_start:
{
lean_object* v_raw_898_; lean_object* v_drop_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_908_; 
v_raw_898_ = lean_ctor_get(v_stack_896_, 0);
v_drop_899_ = lean_ctor_get(v_stack_896_, 1);
v_isSharedCheck_908_ = !lean_is_exclusive(v_stack_896_);
if (v_isSharedCheck_908_ == 0)
{
v___x_901_ = v_stack_896_;
v_isShared_902_ = v_isSharedCheck_908_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_drop_899_);
lean_inc(v_raw_898_);
lean_dec(v_stack_896_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_908_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_906_; 
v___x_903_ = lean_nat_add(v_drop_899_, v_n_897_);
v___x_904_ = l_Array_shrink___redArg(v_raw_898_, v___x_903_);
lean_dec(v___x_903_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 0, v___x_904_);
v___x_906_ = v___x_901_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v___x_904_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v_drop_899_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_shrink___boxed(lean_object* v_stack_909_, lean_object* v_n_910_){
_start:
{
lean_object* v_res_911_; 
v_res_911_ = l_Lean_Parser_SyntaxStack_shrink(v_stack_909_, v_n_910_);
lean_dec(v_n_910_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_push(lean_object* v_stack_912_, lean_object* v_a_913_){
_start:
{
lean_object* v_raw_914_; lean_object* v_drop_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_923_; 
v_raw_914_ = lean_ctor_get(v_stack_912_, 0);
v_drop_915_ = lean_ctor_get(v_stack_912_, 1);
v_isSharedCheck_923_ = !lean_is_exclusive(v_stack_912_);
if (v_isSharedCheck_923_ == 0)
{
v___x_917_ = v_stack_912_;
v_isShared_918_ = v_isSharedCheck_923_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_drop_915_);
lean_inc(v_raw_914_);
lean_dec(v_stack_912_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_923_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_919_; lean_object* v___x_921_; 
v___x_919_ = lean_array_push(v_raw_914_, v_a_913_);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 0, v___x_919_);
v___x_921_ = v___x_917_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v___x_919_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v_drop_915_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
return v___x_921_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_pop(lean_object* v_stack_924_){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_925_ = lean_unsigned_to_nat(0u);
v___x_926_ = l_Lean_Parser_SyntaxStack_size(v_stack_924_);
v___x_927_ = lean_nat_dec_lt(v___x_925_, v___x_926_);
lean_dec(v___x_926_);
if (v___x_927_ == 0)
{
return v_stack_924_;
}
else
{
lean_object* v_raw_928_; lean_object* v_drop_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_937_; 
v_raw_928_ = lean_ctor_get(v_stack_924_, 0);
v_drop_929_ = lean_ctor_get(v_stack_924_, 1);
v_isSharedCheck_937_ = !lean_is_exclusive(v_stack_924_);
if (v_isSharedCheck_937_ == 0)
{
v___x_931_ = v_stack_924_;
v_isShared_932_ = v_isSharedCheck_937_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_drop_929_);
lean_inc(v_raw_928_);
lean_dec(v_stack_924_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_937_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_933_ = lean_array_pop(v_raw_928_);
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 0, v___x_933_);
v___x_935_ = v___x_931_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v___x_933_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v_drop_929_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_SyntaxStack_back_spec__0(lean_object* v_msg_938_){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_box(0);
v___x_940_ = lean_panic_fn_borrowed(v___x_939_, v_msg_938_);
return v___x_940_;
}
}
static lean_object* _init_l_Lean_Parser_SyntaxStack_back___closed__3(void){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_944_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_back___closed__2));
v___x_945_ = lean_unsigned_to_nat(4u);
v___x_946_ = lean_unsigned_to_nat(315u);
v___x_947_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_back___closed__1));
v___x_948_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_back___closed__0));
v___x_949_ = l_mkPanicMessageWithDecl(v___x_948_, v___x_947_, v___x_946_, v___x_945_, v___x_944_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_back(lean_object* v_stack_950_){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; uint8_t v___x_953_; 
v___x_951_ = lean_unsigned_to_nat(0u);
v___x_952_ = l_Lean_Parser_SyntaxStack_size(v_stack_950_);
v___x_953_ = lean_nat_dec_lt(v___x_951_, v___x_952_);
lean_dec(v___x_952_);
if (v___x_953_ == 0)
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = lean_obj_once(&l_Lean_Parser_SyntaxStack_back___closed__3, &l_Lean_Parser_SyntaxStack_back___closed__3_once, _init_l_Lean_Parser_SyntaxStack_back___closed__3);
v___x_955_ = l_panic___at___00Lean_Parser_SyntaxStack_back_spec__0(v___x_954_);
return v___x_955_;
}
else
{
lean_object* v_raw_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v_raw_956_ = lean_ctor_get(v_stack_950_, 0);
v___x_957_ = lean_box(0);
v___x_958_ = lean_array_get_size(v_raw_956_);
v___x_959_ = lean_unsigned_to_nat(1u);
v___x_960_ = lean_nat_sub(v___x_958_, v___x_959_);
v___x_961_ = lean_array_get_borrowed(v___x_957_, v_raw_956_, v___x_960_);
lean_dec(v___x_960_);
lean_inc(v___x_961_);
return v___x_961_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_back___boxed(lean_object* v_stack_962_){
_start:
{
lean_object* v_res_963_; 
v_res_963_ = l_Lean_Parser_SyntaxStack_back(v_stack_962_);
lean_dec_ref(v_stack_962_);
return v_res_963_;
}
}
static lean_object* _init_l_Lean_Parser_SyntaxStack_get_x21___closed__2(void){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_966_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_get_x21___closed__1));
v___x_967_ = lean_unsigned_to_nat(4u);
v___x_968_ = lean_unsigned_to_nat(321u);
v___x_969_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_get_x21___closed__0));
v___x_970_ = ((lean_object*)(l_Lean_Parser_SyntaxStack_back___closed__0));
v___x_971_ = l_mkPanicMessageWithDecl(v___x_970_, v___x_969_, v___x_968_, v___x_967_, v___x_966_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_get_x21(lean_object* v_stack_972_, lean_object* v_i_973_){
_start:
{
lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_974_ = l_Lean_Parser_SyntaxStack_size(v_stack_972_);
v___x_975_ = lean_nat_dec_lt(v_i_973_, v___x_974_);
lean_dec(v___x_974_);
if (v___x_975_ == 0)
{
lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_976_ = lean_obj_once(&l_Lean_Parser_SyntaxStack_get_x21___closed__2, &l_Lean_Parser_SyntaxStack_get_x21___closed__2_once, _init_l_Lean_Parser_SyntaxStack_get_x21___closed__2);
v___x_977_ = l_panic___at___00Lean_Parser_SyntaxStack_back_spec__0(v___x_976_);
return v___x_977_;
}
else
{
lean_object* v_raw_978_; lean_object* v_drop_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v_raw_978_ = lean_ctor_get(v_stack_972_, 0);
v_drop_979_ = lean_ctor_get(v_stack_972_, 1);
v___x_980_ = lean_box(0);
v___x_981_ = lean_nat_add(v_drop_979_, v_i_973_);
v___x_982_ = lean_array_get_borrowed(v___x_980_, v_raw_978_, v___x_981_);
lean_dec(v___x_981_);
lean_inc(v___x_982_);
return v___x_982_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_get_x21___boxed(lean_object* v_stack_983_, lean_object* v_i_984_){
_start:
{
lean_object* v_res_985_; 
v_res_985_ = l_Lean_Parser_SyntaxStack_get_x21(v_stack_983_, v_i_984_);
lean_dec(v_i_984_);
lean_dec_ref(v_stack_983_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_extract(lean_object* v_stack_986_, lean_object* v_start_987_, lean_object* v_stop_988_){
_start:
{
lean_object* v_raw_989_; lean_object* v_drop_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v_raw_989_ = lean_ctor_get(v_stack_986_, 0);
v_drop_990_ = lean_ctor_get(v_stack_986_, 1);
v___x_991_ = lean_nat_add(v_drop_990_, v_start_987_);
v___x_992_ = lean_nat_add(v_drop_990_, v_stop_988_);
v___x_993_ = l_Array_extract___redArg(v_raw_989_, v___x_991_, v___x_992_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_extract___boxed(lean_object* v_stack_994_, lean_object* v_start_995_, lean_object* v_stop_996_){
_start:
{
lean_object* v_res_997_; 
v_res_997_ = l_Lean_Parser_SyntaxStack_extract(v_stack_994_, v_start_995_, v_stop_996_);
lean_dec(v_stop_996_);
lean_dec(v_start_995_);
lean_dec_ref(v_stack_994_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___private__1(lean_object* v_stack_998_, lean_object* v_stxs_999_){
_start:
{
lean_object* v_raw_1000_; lean_object* v_drop_1001_; lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1009_; 
v_raw_1000_ = lean_ctor_get(v_stack_998_, 0);
v_drop_1001_ = lean_ctor_get(v_stack_998_, 1);
v_isSharedCheck_1009_ = !lean_is_exclusive(v_stack_998_);
if (v_isSharedCheck_1009_ == 0)
{
v___x_1003_ = v_stack_998_;
v_isShared_1004_ = v_isSharedCheck_1009_;
goto v_resetjp_1002_;
}
else
{
lean_inc(v_drop_1001_);
lean_inc(v_raw_1000_);
lean_dec(v_stack_998_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1009_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
lean_object* v___x_1005_; lean_object* v___x_1007_; 
v___x_1005_ = l_Array_append___redArg(v_raw_1000_, v_stxs_999_);
if (v_isShared_1004_ == 0)
{
lean_ctor_set(v___x_1003_, 0, v___x_1005_);
v___x_1007_ = v___x_1003_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v___x_1005_);
lean_ctor_set(v_reuseFailAlloc_1008_, 1, v_drop_1001_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___private__1___boxed(lean_object* v_stack_1010_, lean_object* v_stxs_1011_){
_start:
{
lean_object* v_res_1012_; 
v_res_1012_ = l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___private__1(v_stack_1010_, v_stxs_1011_);
lean_dec_ref(v_stxs_1011_);
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0(lean_object* v_stack_1013_, lean_object* v_stxs_1014_){
_start:
{
lean_object* v_raw_1015_; lean_object* v_drop_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1024_; 
v_raw_1015_ = lean_ctor_get(v_stack_1013_, 0);
v_drop_1016_ = lean_ctor_get(v_stack_1013_, 1);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_stack_1013_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1018_ = v_stack_1013_;
v_isShared_1019_ = v_isSharedCheck_1024_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_drop_1016_);
lean_inc(v_raw_1015_);
lean_dec(v_stack_1013_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1024_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v___x_1020_; lean_object* v___x_1022_; 
v___x_1020_ = l_Array_append___redArg(v_raw_1015_, v_stxs_1014_);
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 0, v___x_1020_);
v___x_1022_ = v___x_1018_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v___x_1020_);
lean_ctor_set(v_reuseFailAlloc_1023_, 1, v_drop_1016_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0___boxed(lean_object* v_stack_1025_, lean_object* v_stxs_1026_){
_start:
{
lean_object* v_res_1027_; 
v_res_1027_ = l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0(v_stack_1025_, v_stxs_1026_);
lean_dec_ref(v_stxs_1026_);
return v_res_1027_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_ParserState_hasError(lean_object* v_s_1030_){
_start:
{
lean_object* v_errorMsg_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; 
v_errorMsg_1031_ = lean_ctor_get(v_s_1030_, 4);
lean_inc(v_errorMsg_1031_);
lean_dec_ref(v_s_1030_);
v___x_1032_ = ((lean_object*)(l_Lean_Parser_instBEqError___closed__0));
v___x_1033_ = lean_box(0);
v___x_1034_ = l_instBEqOption_beq___redArg(v___x_1032_, v_errorMsg_1031_, v___x_1033_);
if (v___x_1034_ == 0)
{
uint8_t v___x_1035_; 
v___x_1035_ = 1;
return v___x_1035_;
}
else
{
uint8_t v___x_1036_; 
v___x_1036_ = 0;
return v___x_1036_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_hasError___boxed(lean_object* v_s_1037_){
_start:
{
uint8_t v_res_1038_; lean_object* v_r_1039_; 
v_res_1038_ = l_Lean_Parser_ParserState_hasError(v_s_1037_);
v_r_1039_ = lean_box(v_res_1038_);
return v_r_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_stackSize(lean_object* v_s_1040_){
_start:
{
lean_object* v_stxStack_1041_; lean_object* v___x_1042_; 
v_stxStack_1041_ = lean_ctor_get(v_s_1040_, 0);
v___x_1042_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_stackSize___boxed(lean_object* v_s_1043_){
_start:
{
lean_object* v_res_1044_; 
v_res_1044_ = l_Lean_Parser_ParserState_stackSize(v_s_1043_);
lean_dec_ref(v_s_1043_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_restore(lean_object* v_s_1045_, lean_object* v_iniStackSz_1046_, lean_object* v_iniPos_1047_){
_start:
{
lean_object* v_stxStack_1048_; lean_object* v_lhsPrec_1049_; lean_object* v_cache_1050_; lean_object* v_recoveredErrors_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1060_; 
v_stxStack_1048_ = lean_ctor_get(v_s_1045_, 0);
v_lhsPrec_1049_ = lean_ctor_get(v_s_1045_, 1);
v_cache_1050_ = lean_ctor_get(v_s_1045_, 3);
v_recoveredErrors_1051_ = lean_ctor_get(v_s_1045_, 5);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_s_1045_);
if (v_isSharedCheck_1060_ == 0)
{
lean_object* v_unused_1061_; lean_object* v_unused_1062_; 
v_unused_1061_ = lean_ctor_get(v_s_1045_, 4);
lean_dec(v_unused_1061_);
v_unused_1062_ = lean_ctor_get(v_s_1045_, 2);
lean_dec(v_unused_1062_);
v___x_1053_ = v_s_1045_;
v_isShared_1054_ = v_isSharedCheck_1060_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_recoveredErrors_1051_);
lean_inc(v_cache_1050_);
lean_inc(v_lhsPrec_1049_);
lean_inc(v_stxStack_1048_);
lean_dec(v_s_1045_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1060_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1058_; 
v___x_1055_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_1048_, v_iniStackSz_1046_);
v___x_1056_ = lean_box(0);
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 4, v___x_1056_);
lean_ctor_set(v___x_1053_, 2, v_iniPos_1047_);
lean_ctor_set(v___x_1053_, 0, v___x_1055_);
v___x_1058_ = v___x_1053_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1055_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v_lhsPrec_1049_);
lean_ctor_set(v_reuseFailAlloc_1059_, 2, v_iniPos_1047_);
lean_ctor_set(v_reuseFailAlloc_1059_, 3, v_cache_1050_);
lean_ctor_set(v_reuseFailAlloc_1059_, 4, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1059_, 5, v_recoveredErrors_1051_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
return v___x_1058_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_restore___boxed(lean_object* v_s_1063_, lean_object* v_iniStackSz_1064_, lean_object* v_iniPos_1065_){
_start:
{
lean_object* v_res_1066_; 
v_res_1066_ = l_Lean_Parser_ParserState_restore(v_s_1063_, v_iniStackSz_1064_, v_iniPos_1065_);
lean_dec(v_iniStackSz_1064_);
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setPos(lean_object* v_s_1067_, lean_object* v_pos_1068_){
_start:
{
lean_object* v_stxStack_1069_; lean_object* v_lhsPrec_1070_; lean_object* v_cache_1071_; lean_object* v_errorMsg_1072_; lean_object* v_recoveredErrors_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1080_; 
v_stxStack_1069_ = lean_ctor_get(v_s_1067_, 0);
v_lhsPrec_1070_ = lean_ctor_get(v_s_1067_, 1);
v_cache_1071_ = lean_ctor_get(v_s_1067_, 3);
v_errorMsg_1072_ = lean_ctor_get(v_s_1067_, 4);
v_recoveredErrors_1073_ = lean_ctor_get(v_s_1067_, 5);
v_isSharedCheck_1080_ = !lean_is_exclusive(v_s_1067_);
if (v_isSharedCheck_1080_ == 0)
{
lean_object* v_unused_1081_; 
v_unused_1081_ = lean_ctor_get(v_s_1067_, 2);
lean_dec(v_unused_1081_);
v___x_1075_ = v_s_1067_;
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_recoveredErrors_1073_);
lean_inc(v_errorMsg_1072_);
lean_inc(v_cache_1071_);
lean_inc(v_lhsPrec_1070_);
lean_inc(v_stxStack_1069_);
lean_dec(v_s_1067_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1078_; 
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 2, v_pos_1068_);
v___x_1078_ = v___x_1075_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_stxStack_1069_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_lhsPrec_1070_);
lean_ctor_set(v_reuseFailAlloc_1079_, 2, v_pos_1068_);
lean_ctor_set(v_reuseFailAlloc_1079_, 3, v_cache_1071_);
lean_ctor_set(v_reuseFailAlloc_1079_, 4, v_errorMsg_1072_);
lean_ctor_set(v_reuseFailAlloc_1079_, 5, v_recoveredErrors_1073_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setCache(lean_object* v_s_1082_, lean_object* v_cache_1083_){
_start:
{
lean_object* v_stxStack_1084_; lean_object* v_lhsPrec_1085_; lean_object* v_pos_1086_; lean_object* v_errorMsg_1087_; lean_object* v_recoveredErrors_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1095_; 
v_stxStack_1084_ = lean_ctor_get(v_s_1082_, 0);
v_lhsPrec_1085_ = lean_ctor_get(v_s_1082_, 1);
v_pos_1086_ = lean_ctor_get(v_s_1082_, 2);
v_errorMsg_1087_ = lean_ctor_get(v_s_1082_, 4);
v_recoveredErrors_1088_ = lean_ctor_get(v_s_1082_, 5);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_s_1082_);
if (v_isSharedCheck_1095_ == 0)
{
lean_object* v_unused_1096_; 
v_unused_1096_ = lean_ctor_get(v_s_1082_, 3);
lean_dec(v_unused_1096_);
v___x_1090_ = v_s_1082_;
v_isShared_1091_ = v_isSharedCheck_1095_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_recoveredErrors_1088_);
lean_inc(v_errorMsg_1087_);
lean_inc(v_pos_1086_);
lean_inc(v_lhsPrec_1085_);
lean_inc(v_stxStack_1084_);
lean_dec(v_s_1082_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1095_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v___x_1093_; 
if (v_isShared_1091_ == 0)
{
lean_ctor_set(v___x_1090_, 3, v_cache_1083_);
v___x_1093_ = v___x_1090_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_stxStack_1084_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v_lhsPrec_1085_);
lean_ctor_set(v_reuseFailAlloc_1094_, 2, v_pos_1086_);
lean_ctor_set(v_reuseFailAlloc_1094_, 3, v_cache_1083_);
lean_ctor_set(v_reuseFailAlloc_1094_, 4, v_errorMsg_1087_);
lean_ctor_set(v_reuseFailAlloc_1094_, 5, v_recoveredErrors_1088_);
v___x_1093_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
return v___x_1093_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_pushSyntax(lean_object* v_s_1097_, lean_object* v_n_1098_){
_start:
{
lean_object* v_stxStack_1099_; lean_object* v_lhsPrec_1100_; lean_object* v_pos_1101_; lean_object* v_cache_1102_; lean_object* v_errorMsg_1103_; lean_object* v_recoveredErrors_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1112_; 
v_stxStack_1099_ = lean_ctor_get(v_s_1097_, 0);
v_lhsPrec_1100_ = lean_ctor_get(v_s_1097_, 1);
v_pos_1101_ = lean_ctor_get(v_s_1097_, 2);
v_cache_1102_ = lean_ctor_get(v_s_1097_, 3);
v_errorMsg_1103_ = lean_ctor_get(v_s_1097_, 4);
v_recoveredErrors_1104_ = lean_ctor_get(v_s_1097_, 5);
v_isSharedCheck_1112_ = !lean_is_exclusive(v_s_1097_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1106_ = v_s_1097_;
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_recoveredErrors_1104_);
lean_inc(v_errorMsg_1103_);
lean_inc(v_cache_1102_);
lean_inc(v_pos_1101_);
lean_inc(v_lhsPrec_1100_);
lean_inc(v_stxStack_1099_);
lean_dec(v_s_1097_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1108_; lean_object* v___x_1110_; 
v___x_1108_ = l_Lean_Parser_SyntaxStack_push(v_stxStack_1099_, v_n_1098_);
if (v_isShared_1107_ == 0)
{
lean_ctor_set(v___x_1106_, 0, v___x_1108_);
v___x_1110_ = v___x_1106_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v___x_1108_);
lean_ctor_set(v_reuseFailAlloc_1111_, 1, v_lhsPrec_1100_);
lean_ctor_set(v_reuseFailAlloc_1111_, 2, v_pos_1101_);
lean_ctor_set(v_reuseFailAlloc_1111_, 3, v_cache_1102_);
lean_ctor_set(v_reuseFailAlloc_1111_, 4, v_errorMsg_1103_);
lean_ctor_set(v_reuseFailAlloc_1111_, 5, v_recoveredErrors_1104_);
v___x_1110_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
return v___x_1110_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_popSyntax(lean_object* v_s_1113_){
_start:
{
lean_object* v_stxStack_1114_; lean_object* v_lhsPrec_1115_; lean_object* v_pos_1116_; lean_object* v_cache_1117_; lean_object* v_errorMsg_1118_; lean_object* v_recoveredErrors_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1127_; 
v_stxStack_1114_ = lean_ctor_get(v_s_1113_, 0);
v_lhsPrec_1115_ = lean_ctor_get(v_s_1113_, 1);
v_pos_1116_ = lean_ctor_get(v_s_1113_, 2);
v_cache_1117_ = lean_ctor_get(v_s_1113_, 3);
v_errorMsg_1118_ = lean_ctor_get(v_s_1113_, 4);
v_recoveredErrors_1119_ = lean_ctor_get(v_s_1113_, 5);
v_isSharedCheck_1127_ = !lean_is_exclusive(v_s_1113_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1121_ = v_s_1113_;
v_isShared_1122_ = v_isSharedCheck_1127_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_recoveredErrors_1119_);
lean_inc(v_errorMsg_1118_);
lean_inc(v_cache_1117_);
lean_inc(v_pos_1116_);
lean_inc(v_lhsPrec_1115_);
lean_inc(v_stxStack_1114_);
lean_dec(v_s_1113_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1127_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1123_; lean_object* v___x_1125_; 
v___x_1123_ = l_Lean_Parser_SyntaxStack_pop(v_stxStack_1114_);
if (v_isShared_1122_ == 0)
{
lean_ctor_set(v___x_1121_, 0, v___x_1123_);
v___x_1125_ = v___x_1121_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v_lhsPrec_1115_);
lean_ctor_set(v_reuseFailAlloc_1126_, 2, v_pos_1116_);
lean_ctor_set(v_reuseFailAlloc_1126_, 3, v_cache_1117_);
lean_ctor_set(v_reuseFailAlloc_1126_, 4, v_errorMsg_1118_);
lean_ctor_set(v_reuseFailAlloc_1126_, 5, v_recoveredErrors_1119_);
v___x_1125_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
return v___x_1125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_shrinkStack(lean_object* v_s_1128_, lean_object* v_iniStackSz_1129_){
_start:
{
lean_object* v_stxStack_1130_; lean_object* v_lhsPrec_1131_; lean_object* v_pos_1132_; lean_object* v_cache_1133_; lean_object* v_errorMsg_1134_; lean_object* v_recoveredErrors_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1143_; 
v_stxStack_1130_ = lean_ctor_get(v_s_1128_, 0);
v_lhsPrec_1131_ = lean_ctor_get(v_s_1128_, 1);
v_pos_1132_ = lean_ctor_get(v_s_1128_, 2);
v_cache_1133_ = lean_ctor_get(v_s_1128_, 3);
v_errorMsg_1134_ = lean_ctor_get(v_s_1128_, 4);
v_recoveredErrors_1135_ = lean_ctor_get(v_s_1128_, 5);
v_isSharedCheck_1143_ = !lean_is_exclusive(v_s_1128_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1137_ = v_s_1128_;
v_isShared_1138_ = v_isSharedCheck_1143_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_recoveredErrors_1135_);
lean_inc(v_errorMsg_1134_);
lean_inc(v_cache_1133_);
lean_inc(v_pos_1132_);
lean_inc(v_lhsPrec_1131_);
lean_inc(v_stxStack_1130_);
lean_dec(v_s_1128_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1143_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1139_; lean_object* v___x_1141_; 
v___x_1139_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_1130_, v_iniStackSz_1129_);
if (v_isShared_1138_ == 0)
{
lean_ctor_set(v___x_1137_, 0, v___x_1139_);
v___x_1141_ = v___x_1137_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v___x_1139_);
lean_ctor_set(v_reuseFailAlloc_1142_, 1, v_lhsPrec_1131_);
lean_ctor_set(v_reuseFailAlloc_1142_, 2, v_pos_1132_);
lean_ctor_set(v_reuseFailAlloc_1142_, 3, v_cache_1133_);
lean_ctor_set(v_reuseFailAlloc_1142_, 4, v_errorMsg_1134_);
lean_ctor_set(v_reuseFailAlloc_1142_, 5, v_recoveredErrors_1135_);
v___x_1141_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
return v___x_1141_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_shrinkStack___boxed(lean_object* v_s_1144_, lean_object* v_iniStackSz_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_Lean_Parser_ParserState_shrinkStack(v_s_1144_, v_iniStackSz_1145_);
lean_dec(v_iniStackSz_1145_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next(lean_object* v_s_1147_, lean_object* v_c_1148_, lean_object* v_pos_1149_){
_start:
{
lean_object* v_toInputContext_1150_; lean_object* v_stxStack_1151_; lean_object* v_lhsPrec_1152_; lean_object* v_cache_1153_; lean_object* v_errorMsg_1154_; lean_object* v_recoveredErrors_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1164_; 
v_toInputContext_1150_ = lean_ctor_get(v_c_1148_, 0);
v_stxStack_1151_ = lean_ctor_get(v_s_1147_, 0);
v_lhsPrec_1152_ = lean_ctor_get(v_s_1147_, 1);
v_cache_1153_ = lean_ctor_get(v_s_1147_, 3);
v_errorMsg_1154_ = lean_ctor_get(v_s_1147_, 4);
v_recoveredErrors_1155_ = lean_ctor_get(v_s_1147_, 5);
v_isSharedCheck_1164_ = !lean_is_exclusive(v_s_1147_);
if (v_isSharedCheck_1164_ == 0)
{
lean_object* v_unused_1165_; 
v_unused_1165_ = lean_ctor_get(v_s_1147_, 2);
lean_dec(v_unused_1165_);
v___x_1157_ = v_s_1147_;
v_isShared_1158_ = v_isSharedCheck_1164_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_recoveredErrors_1155_);
lean_inc(v_errorMsg_1154_);
lean_inc(v_cache_1153_);
lean_inc(v_lhsPrec_1152_);
lean_inc(v_stxStack_1151_);
lean_dec(v_s_1147_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1164_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v_inputString_1159_; lean_object* v___x_1160_; lean_object* v___x_1162_; 
v_inputString_1159_ = lean_ctor_get(v_toInputContext_1150_, 0);
v___x_1160_ = lean_string_utf8_next(v_inputString_1159_, v_pos_1149_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set(v___x_1157_, 2, v___x_1160_);
v___x_1162_ = v___x_1157_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_stxStack_1151_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v_lhsPrec_1152_);
lean_ctor_set(v_reuseFailAlloc_1163_, 2, v___x_1160_);
lean_ctor_set(v_reuseFailAlloc_1163_, 3, v_cache_1153_);
lean_ctor_set(v_reuseFailAlloc_1163_, 4, v_errorMsg_1154_);
lean_ctor_set(v_reuseFailAlloc_1163_, 5, v_recoveredErrors_1155_);
v___x_1162_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1161_;
}
v_reusejp_1161_:
{
return v___x_1162_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next___boxed(lean_object* v_s_1166_, lean_object* v_c_1167_, lean_object* v_pos_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l_Lean_Parser_ParserState_next(v_s_1166_, v_c_1167_, v_pos_1168_);
lean_dec(v_pos_1168_);
lean_dec_ref(v_c_1167_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___redArg(lean_object* v_s_1170_, lean_object* v_c_1171_, lean_object* v_pos_1172_){
_start:
{
lean_object* v_toInputContext_1173_; lean_object* v_stxStack_1174_; lean_object* v_lhsPrec_1175_; lean_object* v_cache_1176_; lean_object* v_errorMsg_1177_; lean_object* v_recoveredErrors_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1187_; 
v_toInputContext_1173_ = lean_ctor_get(v_c_1171_, 0);
v_stxStack_1174_ = lean_ctor_get(v_s_1170_, 0);
v_lhsPrec_1175_ = lean_ctor_get(v_s_1170_, 1);
v_cache_1176_ = lean_ctor_get(v_s_1170_, 3);
v_errorMsg_1177_ = lean_ctor_get(v_s_1170_, 4);
v_recoveredErrors_1178_ = lean_ctor_get(v_s_1170_, 5);
v_isSharedCheck_1187_ = !lean_is_exclusive(v_s_1170_);
if (v_isSharedCheck_1187_ == 0)
{
lean_object* v_unused_1188_; 
v_unused_1188_ = lean_ctor_get(v_s_1170_, 2);
lean_dec(v_unused_1188_);
v___x_1180_ = v_s_1170_;
v_isShared_1181_ = v_isSharedCheck_1187_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_recoveredErrors_1178_);
lean_inc(v_errorMsg_1177_);
lean_inc(v_cache_1176_);
lean_inc(v_lhsPrec_1175_);
lean_inc(v_stxStack_1174_);
lean_dec(v_s_1170_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1187_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v_inputString_1182_; lean_object* v___x_1183_; lean_object* v___x_1185_; 
v_inputString_1182_ = lean_ctor_get(v_toInputContext_1173_, 0);
v___x_1183_ = lean_string_utf8_next_fast(v_inputString_1182_, v_pos_1172_);
if (v_isShared_1181_ == 0)
{
lean_ctor_set(v___x_1180_, 2, v___x_1183_);
v___x_1185_ = v___x_1180_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v_stxStack_1174_);
lean_ctor_set(v_reuseFailAlloc_1186_, 1, v_lhsPrec_1175_);
lean_ctor_set(v_reuseFailAlloc_1186_, 2, v___x_1183_);
lean_ctor_set(v_reuseFailAlloc_1186_, 3, v_cache_1176_);
lean_ctor_set(v_reuseFailAlloc_1186_, 4, v_errorMsg_1177_);
lean_ctor_set(v_reuseFailAlloc_1186_, 5, v_recoveredErrors_1178_);
v___x_1185_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
return v___x_1185_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___redArg___boxed(lean_object* v_s_1189_, lean_object* v_c_1190_, lean_object* v_pos_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1189_, v_c_1190_, v_pos_1191_);
lean_dec(v_pos_1191_);
lean_dec_ref(v_c_1190_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27(lean_object* v_s_1193_, lean_object* v_c_1194_, lean_object* v_pos_1195_, lean_object* v_h_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1193_, v_c_1194_, v_pos_1195_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_next_x27___boxed(lean_object* v_s_1198_, lean_object* v_c_1199_, lean_object* v_pos_1200_, lean_object* v_h_1201_){
_start:
{
lean_object* v_res_1202_; 
v_res_1202_ = l_Lean_Parser_ParserState_next_x27(v_s_1198_, v_c_1199_, v_pos_1200_, v_h_1201_);
lean_dec(v_pos_1200_);
lean_dec_ref(v_c_1199_);
return v_res_1202_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0(lean_object* v_x_1203_, lean_object* v_x_1204_){
_start:
{
if (!lean_is_scalar(v_x_1203_))
{
if (!lean_is_scalar(v_x_1204_))
{
lean_object* v_val_1208_; lean_object* v_val_1209_; uint8_t v___x_1210_; 
v_val_1208_ = lean_ctor_get(v_x_1203_, 0);
v_val_1209_ = lean_ctor_get(v_x_1204_, 0);
v___x_1210_ = l_Lean_Parser_instBEqError_beq(v_val_1208_, v_val_1209_);
return v___x_1210_;
}
else
{
uint8_t v___x_1207_; 
v___x_1207_ = 0;
return v___x_1207_;
}
}
else
{
if (!lean_is_scalar(v_x_1204_))
{
uint8_t v___x_1206_; 
v___x_1206_ = 0;
return v___x_1206_;
}
else
{
uint8_t v___x_1205_; 
v___x_1205_ = 1;
return v___x_1205_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0___boxed(lean_object* v_x_1211_, lean_object* v_x_1212_){
_start:
{
uint8_t v_res_1213_; lean_object* v_r_1214_; 
v_res_1213_ = l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0(v_x_1211_, v_x_1212_);
lean_dec(v_x_1212_);
lean_dec(v_x_1211_);
v_r_1214_ = lean_box(v_res_1213_);
return v_r_1214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkNode(lean_object* v_s_1215_, lean_object* v_k_1216_, lean_object* v_iniStackSz_1217_){
_start:
{
lean_object* v_stxStack_1218_; lean_object* v_lhsPrec_1219_; lean_object* v_pos_1220_; lean_object* v_cache_1221_; lean_object* v_errorMsg_1222_; lean_object* v_recoveredErrors_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1244_; 
v_stxStack_1218_ = lean_ctor_get(v_s_1215_, 0);
v_lhsPrec_1219_ = lean_ctor_get(v_s_1215_, 1);
v_pos_1220_ = lean_ctor_get(v_s_1215_, 2);
v_cache_1221_ = lean_ctor_get(v_s_1215_, 3);
v_errorMsg_1222_ = lean_ctor_get(v_s_1215_, 4);
v_recoveredErrors_1223_ = lean_ctor_get(v_s_1215_, 5);
v_isSharedCheck_1244_ = !lean_is_exclusive(v_s_1215_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1225_ = v_s_1215_;
v_isShared_1226_ = v_isSharedCheck_1244_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_recoveredErrors_1223_);
lean_inc(v_errorMsg_1222_);
lean_inc(v_cache_1221_);
lean_inc(v_pos_1220_);
lean_inc(v_lhsPrec_1219_);
lean_inc(v_stxStack_1218_);
lean_dec(v_s_1215_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1244_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v___x_1237_; uint8_t v___x_1238_; 
v___x_1237_ = lean_box(0);
v___x_1238_ = l_instBEqOption_beq___at___00Lean_Parser_ParserState_mkNode_spec__0(v_errorMsg_1222_, v___x_1237_);
if (v___x_1238_ == 0)
{
lean_object* v___x_1239_; uint8_t v___x_1240_; 
v___x_1239_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_1218_);
v___x_1240_ = lean_nat_dec_eq(v___x_1239_, v_iniStackSz_1217_);
lean_dec(v___x_1239_);
if (v___x_1240_ == 0)
{
goto v___jp_1227_;
}
else
{
lean_object* v___x_1241_; lean_object* v_stack_1242_; lean_object* v___x_1243_; 
lean_del_object(v___x_1225_);
lean_dec(v_k_1216_);
v___x_1241_ = lean_box(0);
v_stack_1242_ = l_Lean_Parser_SyntaxStack_push(v_stxStack_1218_, v___x_1241_);
v___x_1243_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1243_, 0, v_stack_1242_);
lean_ctor_set(v___x_1243_, 1, v_lhsPrec_1219_);
lean_ctor_set(v___x_1243_, 2, v_pos_1220_);
lean_ctor_set(v___x_1243_, 3, v_cache_1221_);
lean_ctor_set(v___x_1243_, 4, v_errorMsg_1222_);
lean_ctor_set(v___x_1243_, 5, v_recoveredErrors_1223_);
return v___x_1243_;
}
}
else
{
goto v___jp_1227_;
}
v___jp_1227_:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v_newNode_1231_; lean_object* v_stack_1232_; lean_object* v_stack_1233_; lean_object* v___x_1235_; 
v___x_1228_ = lean_box(2);
v___x_1229_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_1218_);
v___x_1230_ = l_Lean_Parser_SyntaxStack_extract(v_stxStack_1218_, v_iniStackSz_1217_, v___x_1229_);
lean_dec(v___x_1229_);
v_newNode_1231_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_newNode_1231_, 0, v___x_1228_);
lean_ctor_set(v_newNode_1231_, 1, v_k_1216_);
lean_ctor_set(v_newNode_1231_, 2, v___x_1230_);
v_stack_1232_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_1218_, v_iniStackSz_1217_);
v_stack_1233_ = l_Lean_Parser_SyntaxStack_push(v_stack_1232_, v_newNode_1231_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 0, v_stack_1233_);
v___x_1235_ = v___x_1225_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_stack_1233_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_lhsPrec_1219_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_pos_1220_);
lean_ctor_set(v_reuseFailAlloc_1236_, 3, v_cache_1221_);
lean_ctor_set(v_reuseFailAlloc_1236_, 4, v_errorMsg_1222_);
lean_ctor_set(v_reuseFailAlloc_1236_, 5, v_recoveredErrors_1223_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
return v___x_1235_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkNode___boxed(lean_object* v_s_1245_, lean_object* v_k_1246_, lean_object* v_iniStackSz_1247_){
_start:
{
lean_object* v_res_1248_; 
v_res_1248_ = l_Lean_Parser_ParserState_mkNode(v_s_1245_, v_k_1246_, v_iniStackSz_1247_);
lean_dec(v_iniStackSz_1247_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkTrailingNode(lean_object* v_s_1249_, lean_object* v_k_1250_, lean_object* v_iniStackSz_1251_){
_start:
{
lean_object* v_stxStack_1252_; lean_object* v_lhsPrec_1253_; lean_object* v_pos_1254_; lean_object* v_cache_1255_; lean_object* v_errorMsg_1256_; lean_object* v_recoveredErrors_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1272_; 
v_stxStack_1252_ = lean_ctor_get(v_s_1249_, 0);
v_lhsPrec_1253_ = lean_ctor_get(v_s_1249_, 1);
v_pos_1254_ = lean_ctor_get(v_s_1249_, 2);
v_cache_1255_ = lean_ctor_get(v_s_1249_, 3);
v_errorMsg_1256_ = lean_ctor_get(v_s_1249_, 4);
v_recoveredErrors_1257_ = lean_ctor_get(v_s_1249_, 5);
v_isSharedCheck_1272_ = !lean_is_exclusive(v_s_1249_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1259_ = v_s_1249_;
v_isShared_1260_ = v_isSharedCheck_1272_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_recoveredErrors_1257_);
lean_inc(v_errorMsg_1256_);
lean_inc(v_cache_1255_);
lean_inc(v_pos_1254_);
lean_inc(v_lhsPrec_1253_);
lean_inc(v_stxStack_1252_);
lean_dec(v_s_1249_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1272_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v_newNode_1266_; lean_object* v_stack_1267_; lean_object* v_stack_1268_; lean_object* v___x_1270_; 
v___x_1261_ = lean_box(2);
v___x_1262_ = lean_unsigned_to_nat(1u);
v___x_1263_ = lean_nat_sub(v_iniStackSz_1251_, v___x_1262_);
v___x_1264_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_1252_);
v___x_1265_ = l_Lean_Parser_SyntaxStack_extract(v_stxStack_1252_, v___x_1263_, v___x_1264_);
lean_dec(v___x_1264_);
v_newNode_1266_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_newNode_1266_, 0, v___x_1261_);
lean_ctor_set(v_newNode_1266_, 1, v_k_1250_);
lean_ctor_set(v_newNode_1266_, 2, v___x_1265_);
v_stack_1267_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_1252_, v___x_1263_);
lean_dec(v___x_1263_);
v_stack_1268_ = l_Lean_Parser_SyntaxStack_push(v_stack_1267_, v_newNode_1266_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 0, v_stack_1268_);
v___x_1270_ = v___x_1259_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_stack_1268_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v_lhsPrec_1253_);
lean_ctor_set(v_reuseFailAlloc_1271_, 2, v_pos_1254_);
lean_ctor_set(v_reuseFailAlloc_1271_, 3, v_cache_1255_);
lean_ctor_set(v_reuseFailAlloc_1271_, 4, v_errorMsg_1256_);
lean_ctor_set(v_reuseFailAlloc_1271_, 5, v_recoveredErrors_1257_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkTrailingNode___boxed(lean_object* v_s_1273_, lean_object* v_k_1274_, lean_object* v_iniStackSz_1275_){
_start:
{
lean_object* v_res_1276_; 
v_res_1276_ = l_Lean_Parser_ParserState_mkTrailingNode(v_s_1273_, v_k_1274_, v_iniStackSz_1275_);
lean_dec(v_iniStackSz_1275_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_allErrors(lean_object* v_s_1279_){
_start:
{
lean_object* v_errorMsg_1280_; 
v_errorMsg_1280_ = lean_ctor_get(v_s_1279_, 4);
if (!lean_is_scalar(v_errorMsg_1280_))
{
lean_object* v_stxStack_1284_; lean_object* v_pos_1285_; lean_object* v_recoveredErrors_1286_; lean_object* v_val_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
lean_inc_ref(v_errorMsg_1280_);
v_stxStack_1284_ = lean_ctor_get(v_s_1279_, 0);
lean_inc_ref(v_stxStack_1284_);
v_pos_1285_ = lean_ctor_get(v_s_1279_, 2);
lean_inc(v_pos_1285_);
v_recoveredErrors_1286_ = lean_ctor_get(v_s_1279_, 5);
lean_inc_ref(v_recoveredErrors_1286_);
lean_dec_ref(v_s_1279_);
v_val_1287_ = lean_ctor_get(v_errorMsg_1280_, 0);
lean_inc(v_val_1287_);
lean_dec_ref_known(v_errorMsg_1280_, 1);
v___x_1288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1288_, 0, v_stxStack_1284_);
lean_ctor_set(v___x_1288_, 1, v_val_1287_);
v___x_1289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1289_, 0, v_pos_1285_);
lean_ctor_set(v___x_1289_, 1, v___x_1288_);
v___x_1290_ = lean_unsigned_to_nat(1u);
v___x_1291_ = lean_mk_empty_array_with_capacity(v___x_1290_);
v___x_1292_ = lean_array_push(v___x_1291_, v___x_1289_);
v___x_1293_ = l_Array_append___redArg(v_recoveredErrors_1286_, v___x_1292_);
lean_dec_ref(v___x_1292_);
return v___x_1293_;
}
else
{
lean_object* v_recoveredErrors_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v_recoveredErrors_1281_ = lean_ctor_get(v_s_1279_, 5);
lean_inc_ref(v_recoveredErrors_1281_);
lean_dec_ref(v_s_1279_);
v___x_1282_ = ((lean_object*)(l_Lean_Parser_ParserState_allErrors___closed__0));
v___x_1283_ = l_Array_append___redArg(v_recoveredErrors_1281_, v___x_1282_);
return v___x_1283_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_setError(lean_object* v_s_1294_, lean_object* v_e_1295_){
_start:
{
lean_object* v_stxStack_1296_; lean_object* v_lhsPrec_1297_; lean_object* v_pos_1298_; lean_object* v_cache_1299_; lean_object* v_recoveredErrors_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1308_; 
v_stxStack_1296_ = lean_ctor_get(v_s_1294_, 0);
v_lhsPrec_1297_ = lean_ctor_get(v_s_1294_, 1);
v_pos_1298_ = lean_ctor_get(v_s_1294_, 2);
v_cache_1299_ = lean_ctor_get(v_s_1294_, 3);
v_recoveredErrors_1300_ = lean_ctor_get(v_s_1294_, 5);
v_isSharedCheck_1308_ = !lean_is_exclusive(v_s_1294_);
if (v_isSharedCheck_1308_ == 0)
{
lean_object* v_unused_1309_; 
v_unused_1309_ = lean_ctor_get(v_s_1294_, 4);
lean_dec(v_unused_1309_);
v___x_1302_ = v_s_1294_;
v_isShared_1303_ = v_isSharedCheck_1308_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_recoveredErrors_1300_);
lean_inc(v_cache_1299_);
lean_inc(v_pos_1298_);
lean_inc(v_lhsPrec_1297_);
lean_inc(v_stxStack_1296_);
lean_dec(v_s_1294_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1308_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1304_, 0, v_e_1295_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 4, v___x_1304_);
v___x_1306_ = v___x_1302_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_stxStack_1296_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_lhsPrec_1297_);
lean_ctor_set(v_reuseFailAlloc_1307_, 2, v_pos_1298_);
lean_ctor_set(v_reuseFailAlloc_1307_, 3, v_cache_1299_);
lean_ctor_set(v_reuseFailAlloc_1307_, 4, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1307_, 5, v_recoveredErrors_1300_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkError(lean_object* v_s_1310_, lean_object* v_msg_1311_){
_start:
{
lean_object* v_stxStack_1312_; lean_object* v_lhsPrec_1313_; lean_object* v_pos_1314_; lean_object* v_cache_1315_; lean_object* v_recoveredErrors_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1330_; 
v_stxStack_1312_ = lean_ctor_get(v_s_1310_, 0);
v_lhsPrec_1313_ = lean_ctor_get(v_s_1310_, 1);
v_pos_1314_ = lean_ctor_get(v_s_1310_, 2);
v_cache_1315_ = lean_ctor_get(v_s_1310_, 3);
v_recoveredErrors_1316_ = lean_ctor_get(v_s_1310_, 5);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_s_1310_);
if (v_isSharedCheck_1330_ == 0)
{
lean_object* v_unused_1331_; 
v_unused_1331_ = lean_ctor_get(v_s_1310_, 4);
lean_dec(v_unused_1331_);
v___x_1318_ = v_s_1310_;
v_isShared_1319_ = v_isSharedCheck_1330_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_recoveredErrors_1316_);
lean_inc(v_cache_1315_);
lean_inc(v_pos_1314_);
lean_inc(v_lhsPrec_1313_);
lean_inc(v_stxStack_1312_);
lean_dec(v_s_1310_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1330_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___x_1320_ = lean_box(0);
v___x_1321_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1322_ = lean_box(0);
v___x_1323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1323_, 0, v_msg_1311_);
lean_ctor_set(v___x_1323_, 1, v___x_1322_);
v___x_1324_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1324_, 0, v___x_1320_);
lean_ctor_set(v___x_1324_, 1, v___x_1321_);
lean_ctor_set(v___x_1324_, 2, v___x_1323_);
v___x_1325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1325_, 0, v___x_1324_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v___x_1325_);
v___x_1327_ = v___x_1318_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v_stxStack_1312_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v_lhsPrec_1313_);
lean_ctor_set(v_reuseFailAlloc_1329_, 2, v_pos_1314_);
lean_ctor_set(v_reuseFailAlloc_1329_, 3, v_cache_1315_);
lean_ctor_set(v_reuseFailAlloc_1329_, 4, v___x_1325_);
lean_ctor_set(v_reuseFailAlloc_1329_, 5, v_recoveredErrors_1316_);
v___x_1327_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
lean_object* v___x_1328_; 
v___x_1328_ = l_Lean_Parser_ParserState_pushSyntax(v___x_1327_, v___x_1320_);
return v___x_1328_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedError(lean_object* v_s_1332_, lean_object* v_msg_1333_, lean_object* v_expected_1334_, uint8_t v_pushMissing_1335_){
_start:
{
lean_object* v_stxStack_1336_; lean_object* v_lhsPrec_1337_; lean_object* v_pos_1338_; lean_object* v_cache_1339_; lean_object* v_recoveredErrors_1340_; lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1351_; 
v_stxStack_1336_ = lean_ctor_get(v_s_1332_, 0);
v_lhsPrec_1337_ = lean_ctor_get(v_s_1332_, 1);
v_pos_1338_ = lean_ctor_get(v_s_1332_, 2);
v_cache_1339_ = lean_ctor_get(v_s_1332_, 3);
v_recoveredErrors_1340_ = lean_ctor_get(v_s_1332_, 5);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_s_1332_);
if (v_isSharedCheck_1351_ == 0)
{
lean_object* v_unused_1352_; 
v_unused_1352_ = lean_ctor_get(v_s_1332_, 4);
lean_dec(v_unused_1352_);
v___x_1342_ = v_s_1332_;
v_isShared_1343_ = v_isSharedCheck_1351_;
goto v_resetjp_1341_;
}
else
{
lean_inc(v_recoveredErrors_1340_);
lean_inc(v_cache_1339_);
lean_inc(v_pos_1338_);
lean_inc(v_lhsPrec_1337_);
lean_inc(v_stxStack_1336_);
lean_dec(v_s_1332_);
v___x_1342_ = lean_box(0);
v_isShared_1343_ = v_isSharedCheck_1351_;
goto v_resetjp_1341_;
}
v_resetjp_1341_:
{
lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v_s_1348_; 
v___x_1344_ = lean_box(0);
v___x_1345_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1344_);
lean_ctor_set(v___x_1345_, 1, v_msg_1333_);
lean_ctor_set(v___x_1345_, 2, v_expected_1334_);
v___x_1346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1345_);
if (v_isShared_1343_ == 0)
{
lean_ctor_set(v___x_1342_, 4, v___x_1346_);
v_s_1348_ = v___x_1342_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v_stxStack_1336_);
lean_ctor_set(v_reuseFailAlloc_1350_, 1, v_lhsPrec_1337_);
lean_ctor_set(v_reuseFailAlloc_1350_, 2, v_pos_1338_);
lean_ctor_set(v_reuseFailAlloc_1350_, 3, v_cache_1339_);
lean_ctor_set(v_reuseFailAlloc_1350_, 4, v___x_1346_);
lean_ctor_set(v_reuseFailAlloc_1350_, 5, v_recoveredErrors_1340_);
v_s_1348_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
if (v_pushMissing_1335_ == 0)
{
return v_s_1348_;
}
else
{
lean_object* v___x_1349_; 
v___x_1349_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1348_, v___x_1344_);
return v___x_1349_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedError___boxed(lean_object* v_s_1353_, lean_object* v_msg_1354_, lean_object* v_expected_1355_, lean_object* v_pushMissing_1356_){
_start:
{
uint8_t v_pushMissing_boxed_1357_; lean_object* v_res_1358_; 
v_pushMissing_boxed_1357_ = lean_unbox(v_pushMissing_1356_);
v_res_1358_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1353_, v_msg_1354_, v_expected_1355_, v_pushMissing_boxed_1357_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkEOIError(lean_object* v_s_1360_, lean_object* v_expected_1361_){
_start:
{
lean_object* v___x_1362_; uint8_t v___x_1363_; lean_object* v___x_1364_; 
v___x_1362_ = ((lean_object*)(l_Lean_Parser_ParserState_mkEOIError___closed__0));
v___x_1363_ = 1;
v___x_1364_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1360_, v___x_1362_, v_expected_1361_, v___x_1363_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorsAt(lean_object* v_s_1365_, lean_object* v_ex_1366_, lean_object* v_pos_1367_, lean_object* v_initStackSz_x3f_1368_){
_start:
{
lean_object* v_s_1370_; lean_object* v_s_1389_; 
v_s_1389_ = l_Lean_Parser_ParserState_setPos(v_s_1365_, v_pos_1367_);
if (lean_obj_tag(v_initStackSz_x3f_1368_) == 1)
{
lean_object* v_val_1390_; lean_object* v_s_1391_; 
v_val_1390_ = lean_ctor_get(v_initStackSz_x3f_1368_, 0);
v_s_1391_ = l_Lean_Parser_ParserState_shrinkStack(v_s_1389_, v_val_1390_);
v_s_1370_ = v_s_1391_;
goto v___jp_1369_;
}
else
{
v_s_1370_ = v_s_1389_;
goto v___jp_1369_;
}
v___jp_1369_:
{
lean_object* v_stxStack_1371_; lean_object* v_lhsPrec_1372_; lean_object* v_pos_1373_; lean_object* v_cache_1374_; lean_object* v_recoveredErrors_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1387_; 
v_stxStack_1371_ = lean_ctor_get(v_s_1370_, 0);
v_lhsPrec_1372_ = lean_ctor_get(v_s_1370_, 1);
v_pos_1373_ = lean_ctor_get(v_s_1370_, 2);
v_cache_1374_ = lean_ctor_get(v_s_1370_, 3);
v_recoveredErrors_1375_ = lean_ctor_get(v_s_1370_, 5);
v_isSharedCheck_1387_ = !lean_is_exclusive(v_s_1370_);
if (v_isSharedCheck_1387_ == 0)
{
lean_object* v_unused_1388_; 
v_unused_1388_ = lean_ctor_get(v_s_1370_, 4);
lean_dec(v_unused_1388_);
v___x_1377_ = v_s_1370_;
v_isShared_1378_ = v_isSharedCheck_1387_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_recoveredErrors_1375_);
lean_inc(v_cache_1374_);
lean_inc(v_pos_1373_);
lean_inc(v_lhsPrec_1372_);
lean_inc(v_stxStack_1371_);
lean_dec(v_s_1370_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1387_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v_s_1384_; 
v___x_1379_ = lean_box(0);
v___x_1380_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1381_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1379_);
lean_ctor_set(v___x_1381_, 1, v___x_1380_);
lean_ctor_set(v___x_1381_, 2, v_ex_1366_);
v___x_1382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 4, v___x_1382_);
v_s_1384_ = v___x_1377_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v_stxStack_1371_);
lean_ctor_set(v_reuseFailAlloc_1386_, 1, v_lhsPrec_1372_);
lean_ctor_set(v_reuseFailAlloc_1386_, 2, v_pos_1373_);
lean_ctor_set(v_reuseFailAlloc_1386_, 3, v_cache_1374_);
lean_ctor_set(v_reuseFailAlloc_1386_, 4, v___x_1382_);
lean_ctor_set(v_reuseFailAlloc_1386_, 5, v_recoveredErrors_1375_);
v_s_1384_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
lean_object* v___x_1385_; 
v___x_1385_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1384_, v___x_1379_);
return v___x_1385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorsAt___boxed(lean_object* v_s_1392_, lean_object* v_ex_1393_, lean_object* v_pos_1394_, lean_object* v_initStackSz_x3f_1395_){
_start:
{
lean_object* v_res_1396_; 
v_res_1396_ = l_Lean_Parser_ParserState_mkErrorsAt(v_s_1392_, v_ex_1393_, v_pos_1394_, v_initStackSz_x3f_1395_);
lean_dec(v_initStackSz_x3f_1395_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorAt(lean_object* v_s_1397_, lean_object* v_msg_1398_, lean_object* v_pos_1399_, lean_object* v_initStackSz_x3f_1400_){
_start:
{
lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1401_ = lean_box(0);
v___x_1402_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1402_, 0, v_msg_1398_);
lean_ctor_set(v___x_1402_, 1, v___x_1401_);
v___x_1403_ = l_Lean_Parser_ParserState_mkErrorsAt(v_s_1397_, v___x_1402_, v_pos_1399_, v_initStackSz_x3f_1400_);
return v___x_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkErrorAt___boxed(lean_object* v_s_1404_, lean_object* v_msg_1405_, lean_object* v_pos_1406_, lean_object* v_initStackSz_x3f_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_1404_, v_msg_1405_, v_pos_1406_, v_initStackSz_x3f_1407_);
lean_dec(v_initStackSz_x3f_1407_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_ParserState_mkUnexpectedTokenErrors_spec__0(lean_object* v_msg_1409_){
_start:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1410_ = lean_unsigned_to_nat(0u);
v___x_1411_ = lean_panic_fn_borrowed(v___x_1410_, v_msg_1409_);
return v___x_1411_;
}
}
static lean_object* _init_l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3(void){
_start:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1415_ = ((lean_object*)(l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__2));
v___x_1416_ = lean_unsigned_to_nat(14u);
v___x_1417_ = lean_unsigned_to_nat(22u);
v___x_1418_ = ((lean_object*)(l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__1));
v___x_1419_ = ((lean_object*)(l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__0));
v___x_1420_ = l_mkPanicMessageWithDecl(v___x_1419_, v___x_1418_, v___x_1417_, v___x_1416_, v___x_1415_);
return v___x_1420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(lean_object* v_s_1421_, lean_object* v_ex_1422_, lean_object* v_iniPos_1423_){
_start:
{
lean_object* v_stxStack_1424_; lean_object* v_tk_1425_; lean_object* v___y_1427_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v_stxStack_1424_ = lean_ctor_get(v_s_1421_, 0);
v_tk_1425_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1424_);
v___x_1448_ = lean_unsigned_to_nat(1u);
v___x_1449_ = lean_nat_dec_le(v___x_1448_, v_iniPos_1423_);
if (v___x_1449_ == 0)
{
lean_object* v___x_1450_; 
lean_dec(v_iniPos_1423_);
v___x_1450_ = l_Lean_Syntax_getPos_x3f(v_tk_1425_, v___x_1449_);
if (!lean_is_scalar(v___x_1450_))
{
lean_object* v_val_1453_; 
v_val_1453_ = lean_ctor_get(v___x_1450_, 0);
lean_inc(v_val_1453_);
lean_dec_ref_known(v___x_1450_, 1);
v___y_1427_ = v_val_1453_;
goto v___jp_1426_;
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = lean_obj_once(&l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3, &l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3_once, _init_l_Lean_Parser_ParserState_mkUnexpectedTokenErrors___closed__3);
v___x_1452_ = l_panic___at___00Lean_Parser_ParserState_mkUnexpectedTokenErrors_spec__0(v___x_1451_);
v___y_1427_ = v___x_1452_;
goto v___jp_1426_;
}
}
else
{
v___y_1427_ = v_iniPos_1423_;
goto v___jp_1426_;
}
v___jp_1426_:
{
lean_object* v_s_1428_; lean_object* v_stxStack_1429_; lean_object* v_lhsPrec_1430_; lean_object* v_pos_1431_; lean_object* v_cache_1432_; lean_object* v_recoveredErrors_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1446_; 
v_s_1428_ = l_Lean_Parser_ParserState_setPos(v_s_1421_, v___y_1427_);
v_stxStack_1429_ = lean_ctor_get(v_s_1428_, 0);
v_lhsPrec_1430_ = lean_ctor_get(v_s_1428_, 1);
v_pos_1431_ = lean_ctor_get(v_s_1428_, 2);
v_cache_1432_ = lean_ctor_get(v_s_1428_, 3);
v_recoveredErrors_1433_ = lean_ctor_get(v_s_1428_, 5);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_s_1428_);
if (v_isSharedCheck_1446_ == 0)
{
lean_object* v_unused_1447_; 
v_unused_1447_ = lean_ctor_get(v_s_1428_, 4);
lean_dec(v_unused_1447_);
v___x_1435_ = v_s_1428_;
v_isShared_1436_ = v_isSharedCheck_1446_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_recoveredErrors_1433_);
lean_inc(v_cache_1432_);
lean_inc(v_pos_1431_);
lean_inc(v_lhsPrec_1430_);
lean_inc(v_stxStack_1429_);
lean_dec(v_s_1428_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1446_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v_s_1441_; 
v___x_1437_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1438_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1438_, 0, v_tk_1425_);
lean_ctor_set(v___x_1438_, 1, v___x_1437_);
lean_ctor_set(v___x_1438_, 2, v_ex_1422_);
v___x_1439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1438_);
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 4, v___x_1439_);
v_s_1441_ = v___x_1435_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v_stxStack_1429_);
lean_ctor_set(v_reuseFailAlloc_1445_, 1, v_lhsPrec_1430_);
lean_ctor_set(v_reuseFailAlloc_1445_, 2, v_pos_1431_);
lean_ctor_set(v_reuseFailAlloc_1445_, 3, v_cache_1432_);
lean_ctor_set(v_reuseFailAlloc_1445_, 4, v___x_1439_);
lean_ctor_set(v_reuseFailAlloc_1445_, 5, v_recoveredErrors_1433_);
v_s_1441_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; 
v___x_1442_ = l_Lean_Parser_ParserState_popSyntax(v_s_1441_);
v___x_1443_ = lean_box(0);
v___x_1444_ = l_Lean_Parser_ParserState_pushSyntax(v___x_1442_, v___x_1443_);
return v___x_1444_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenError(lean_object* v_s_1454_, lean_object* v_msg_1455_, lean_object* v_iniPos_1456_){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1457_ = lean_box(0);
v___x_1458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1458_, 0, v_msg_1455_);
lean_ctor_set(v___x_1458_, 1, v___x_1457_);
v___x_1459_ = l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(v_s_1454_, v___x_1458_, v_iniPos_1456_);
return v___x_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mkUnexpectedErrorAt(lean_object* v_s_1460_, lean_object* v_msg_1461_, lean_object* v_pos_1462_){
_start:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; uint8_t v___x_1465_; lean_object* v___x_1466_; 
v___x_1463_ = l_Lean_Parser_ParserState_setPos(v_s_1460_, v_pos_1462_);
v___x_1464_ = lean_box(0);
v___x_1465_ = 1;
v___x_1466_ = l_Lean_Parser_ParserState_mkUnexpectedError(v___x_1463_, v_msg_1461_, v___x_1464_, v___x_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0(lean_object* v_ctx_1468_, lean_object* v_as_1469_, size_t v_sz_1470_, size_t v_i_1471_, lean_object* v_b_1472_){
_start:
{
uint8_t v___x_1473_; 
v___x_1473_ = lean_usize_dec_lt(v_i_1471_, v_sz_1470_);
if (v___x_1473_ == 0)
{
lean_dec_ref(v_ctx_1468_);
return v_b_1472_;
}
else
{
lean_object* v_a_1474_; lean_object* v_snd_1475_; lean_object* v_fst_1476_; lean_object* v_snd_1477_; lean_object* v_errStr_1479_; lean_object* v_errStr_1490_; uint8_t v___x_1491_; 
v_a_1474_ = lean_array_uget_borrowed(v_as_1469_, v_i_1471_);
v_snd_1475_ = lean_ctor_get(v_a_1474_, 1);
v_fst_1476_ = lean_ctor_get(v_a_1474_, 0);
v_snd_1477_ = lean_ctor_get(v_snd_1475_, 1);
v_errStr_1490_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1491_ = lean_string_dec_eq(v_b_1472_, v_errStr_1490_);
if (v___x_1491_ == 0)
{
lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1492_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0___closed__0));
v___x_1493_ = lean_string_append(v_b_1472_, v___x_1492_);
v_errStr_1479_ = v___x_1493_;
goto v___jp_1478_;
}
else
{
v_errStr_1479_ = v_b_1472_;
goto v___jp_1478_;
}
v___jp_1478_:
{
lean_object* v_fileName_1480_; lean_object* v_fileMap_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; size_t v___x_1487_; size_t v___x_1488_; 
v_fileName_1480_ = lean_ctor_get(v_ctx_1468_, 1);
v_fileMap_1481_ = lean_ctor_get(v_ctx_1468_, 2);
lean_inc_ref(v_fileMap_1481_);
v___x_1482_ = l_Lean_FileMap_toPosition(v_fileMap_1481_, v_fst_1476_);
lean_inc(v_snd_1477_);
v___x_1483_ = l_Lean_Parser_Error_toString(v_snd_1477_);
v___x_1484_ = lean_box(0);
lean_inc_ref(v_fileName_1480_);
v___x_1485_ = l_Lean_mkErrorStringWithPos(v_fileName_1480_, v___x_1482_, v___x_1483_, v___x_1484_, v___x_1484_, v___x_1484_);
lean_dec_ref(v___x_1483_);
lean_dec_ref(v___x_1482_);
v___x_1486_ = lean_string_append(v_errStr_1479_, v___x_1485_);
lean_dec_ref(v___x_1485_);
v___x_1487_ = ((size_t)1ULL);
v___x_1488_ = lean_usize_add(v_i_1471_, v___x_1487_);
v_i_1471_ = v___x_1488_;
v_b_1472_ = v___x_1486_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0___boxed(lean_object* v_ctx_1494_, lean_object* v_as_1495_, lean_object* v_sz_1496_, lean_object* v_i_1497_, lean_object* v_b_1498_){
_start:
{
size_t v_sz_boxed_1499_; size_t v_i_boxed_1500_; lean_object* v_res_1501_; 
v_sz_boxed_1499_ = lean_unbox_usize(v_sz_1496_);
lean_dec(v_sz_1496_);
v_i_boxed_1500_ = lean_unbox_usize(v_i_1497_);
lean_dec(v_i_1497_);
v_res_1501_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0(v_ctx_1494_, v_as_1495_, v_sz_boxed_1499_, v_i_boxed_1500_, v_b_1498_);
lean_dec_ref(v_as_1495_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_toErrorMsg(lean_object* v_ctx_1502_, lean_object* v_s_1503_){
_start:
{
lean_object* v_errStr_1504_; lean_object* v___x_1505_; size_t v_sz_1506_; size_t v___x_1507_; lean_object* v___x_1508_; 
v_errStr_1504_ = ((lean_object*)(l_Lean_Parser_instInhabitedInputContext___closed__0));
v___x_1505_ = l_Lean_Parser_ParserState_allErrors(v_s_1503_);
v_sz_1506_ = lean_array_size(v___x_1505_);
v___x_1507_ = ((size_t)0ULL);
v___x_1508_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_ParserState_toErrorMsg_spec__0(v_ctx_1502_, v___x_1505_, v_sz_1506_, v___x_1507_, v_errStr_1504_);
lean_dec_ref(v___x_1505_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserFn___lam__0(lean_object* v_x_1509_, lean_object* v_s_1510_){
_start:
{
lean_inc_ref(v_s_1510_);
return v_s_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserFn___lam__0___boxed(lean_object* v_x_1511_, lean_object* v_s_1512_){
_start:
{
lean_object* v_res_1513_; 
v_res_1513_ = l_Lean_Parser_instInhabitedParserFn___lam__0(v_x_1511_, v_s_1512_);
lean_dec_ref(v_s_1512_);
lean_dec_ref(v_x_1511_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorIdx___impl(lean_object* v_x_1516_){
_start:
{
lean_object* v___x_1517_; 
v___x_1517_ = lean_obj_tag_nat(v_x_1516_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorIdx___impl___boxed(lean_object* v_x_1518_){
_start:
{
lean_object* v_res_1519_; 
v_res_1519_ = l_Lean_Parser_FirstTokens_ctorIdx___impl(v_x_1518_);
lean_dec(v_x_1518_);
return v_res_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim___redArg(lean_object* v_t_1520_, lean_object* v_k_1521_){
_start:
{
switch(lean_obj_tag(v_t_1520_))
{
case 2:
{
lean_object* v_a_1522_; lean_object* v___x_1523_; 
v_a_1522_ = lean_ctor_get(v_t_1520_, 0);
lean_inc(v_a_1522_);
lean_dec_ref_known(v_t_1520_, 1);
v___x_1523_ = lean_apply_1(v_k_1521_, v_a_1522_);
return v___x_1523_;
}
case 3:
{
lean_object* v_a_1524_; lean_object* v___x_1525_; 
v_a_1524_ = lean_ctor_get(v_t_1520_, 0);
lean_inc(v_a_1524_);
lean_dec_ref_known(v_t_1520_, 1);
v___x_1525_ = lean_apply_1(v_k_1521_, v_a_1524_);
return v___x_1525_;
}
default: 
{
lean_dec(v_t_1520_);
return v_k_1521_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim(lean_object* v_motive_1526_, lean_object* v_ctorIdx_1527_, lean_object* v_t_1528_, lean_object* v_h_1529_, lean_object* v_k_1530_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1528_, v_k_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_ctorElim___boxed(lean_object* v_motive_1532_, lean_object* v_ctorIdx_1533_, lean_object* v_t_1534_, lean_object* v_h_1535_, lean_object* v_k_1536_){
_start:
{
lean_object* v_res_1537_; 
v_res_1537_ = l_Lean_Parser_FirstTokens_ctorElim(v_motive_1532_, v_ctorIdx_1533_, v_t_1534_, v_h_1535_, v_k_1536_);
lean_dec(v_ctorIdx_1533_);
return v_res_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_epsilon_elim___redArg(lean_object* v_t_1538_, lean_object* v_epsilon_1539_){
_start:
{
lean_object* v___x_1540_; 
v___x_1540_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1538_, v_epsilon_1539_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_epsilon_elim(lean_object* v_motive_1541_, lean_object* v_t_1542_, lean_object* v_h_1543_, lean_object* v_epsilon_1544_){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1542_, v_epsilon_1544_);
return v___x_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_unknown_elim___redArg(lean_object* v_t_1546_, lean_object* v_unknown_1547_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1546_, v_unknown_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_unknown_elim(lean_object* v_motive_1549_, lean_object* v_t_1550_, lean_object* v_h_1551_, lean_object* v_unknown_1552_){
_start:
{
lean_object* v___x_1553_; 
v___x_1553_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1550_, v_unknown_1552_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_tokens_elim___redArg(lean_object* v_t_1554_, lean_object* v_tokens_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1554_, v_tokens_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_tokens_elim(lean_object* v_motive_1557_, lean_object* v_t_1558_, lean_object* v_h_1559_, lean_object* v_tokens_1560_){
_start:
{
lean_object* v___x_1561_; 
v___x_1561_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1558_, v_tokens_1560_);
return v___x_1561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_optTokens_elim___redArg(lean_object* v_t_1562_, lean_object* v_optTokens_1563_){
_start:
{
lean_object* v___x_1564_; 
v___x_1564_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1562_, v_optTokens_1563_);
return v___x_1564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_optTokens_elim(lean_object* v_motive_1565_, lean_object* v_t_1566_, lean_object* v_h_1567_, lean_object* v_optTokens_1568_){
_start:
{
lean_object* v___x_1569_; 
v___x_1569_ = l_Lean_Parser_FirstTokens_ctorElim___redArg(v_t_1566_, v_optTokens_1568_);
return v___x_1569_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedFirstTokens_default(void){
_start:
{
lean_object* v___x_1570_; 
v___x_1570_ = lean_box(0);
return v___x_1570_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedFirstTokens(void){
_start:
{
lean_object* v___x_1571_; 
v___x_1571_ = lean_box(0);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_seq(lean_object* v_x_1572_, lean_object* v_x_1573_){
_start:
{
switch(lean_obj_tag(v_x_1572_))
{
case 0:
{
return v_x_1573_;
}
case 3:
{
switch(lean_obj_tag(v_x_1573_))
{
case 3:
{
lean_object* v_a_1574_; lean_object* v_a_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1583_; 
v_a_1574_ = lean_ctor_get(v_x_1572_, 0);
lean_inc(v_a_1574_);
lean_dec_ref_known(v_x_1572_, 1);
v_a_1575_ = lean_ctor_get(v_x_1573_, 0);
v_isSharedCheck_1583_ = !lean_is_exclusive(v_x_1573_);
if (v_isSharedCheck_1583_ == 0)
{
v___x_1577_ = v_x_1573_;
v_isShared_1578_ = v_isSharedCheck_1583_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_a_1575_);
lean_dec(v_x_1573_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1583_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1579_; lean_object* v___x_1581_; 
v___x_1579_ = l_List_appendTR___redArg(v_a_1574_, v_a_1575_);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 0, v___x_1579_);
v___x_1581_ = v___x_1577_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v___x_1579_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
}
case 2:
{
lean_object* v_a_1584_; lean_object* v_a_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1593_; 
v_a_1584_ = lean_ctor_get(v_x_1572_, 0);
lean_inc(v_a_1584_);
lean_dec_ref_known(v_x_1572_, 1);
v_a_1585_ = lean_ctor_get(v_x_1573_, 0);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_x_1573_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1587_ = v_x_1573_;
v_isShared_1588_ = v_isSharedCheck_1593_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_a_1585_);
lean_dec(v_x_1573_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1593_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1589_; lean_object* v___x_1591_; 
v___x_1589_ = l_List_appendTR___redArg(v_a_1584_, v_a_1585_);
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 0, v___x_1589_);
v___x_1591_ = v___x_1587_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1589_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
return v___x_1591_;
}
}
}
case 1:
{
lean_dec_ref_known(v_x_1572_, 1);
return v_x_1573_;
}
default: 
{
lean_dec(v_x_1573_);
return v_x_1572_;
}
}
}
default: 
{
lean_dec(v_x_1573_);
return v_x_1572_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toOptional(lean_object* v_x_1594_){
_start:
{
if (lean_obj_tag(v_x_1594_) == 2)
{
lean_object* v_a_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1602_; 
v_a_1595_ = lean_ctor_get(v_x_1594_, 0);
v_isSharedCheck_1602_ = !lean_is_exclusive(v_x_1594_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1597_ = v_x_1594_;
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_a_1595_);
lean_dec(v_x_1594_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___x_1600_; 
if (v_isShared_1598_ == 0)
{
lean_ctor_set_tag(v___x_1597_, 3);
v___x_1600_ = v___x_1597_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_a_1595_);
v___x_1600_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
return v___x_1600_;
}
}
}
else
{
return v_x_1594_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_merge(lean_object* v_x_1603_, lean_object* v_x_1604_){
_start:
{
lean_object* v_s_u2081_1606_; lean_object* v_s_u2082_1607_; 
switch(lean_obj_tag(v_x_1603_))
{
case 0:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_Lean_Parser_FirstTokens_toOptional(v_x_1604_);
return v___x_1610_;
}
case 2:
{
switch(lean_obj_tag(v_x_1604_))
{
case 0:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Lean_Parser_FirstTokens_toOptional(v_x_1603_);
return v___x_1611_;
}
case 2:
{
lean_object* v_a_1612_; lean_object* v_a_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1621_; 
v_a_1612_ = lean_ctor_get(v_x_1603_, 0);
lean_inc(v_a_1612_);
lean_dec_ref_known(v_x_1603_, 1);
v_a_1613_ = lean_ctor_get(v_x_1604_, 0);
v_isSharedCheck_1621_ = !lean_is_exclusive(v_x_1604_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1615_ = v_x_1604_;
v_isShared_1616_ = v_isSharedCheck_1621_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_a_1613_);
lean_dec(v_x_1604_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1621_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1617_; lean_object* v___x_1619_; 
v___x_1617_ = l_List_appendTR___redArg(v_a_1612_, v_a_1613_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 0, v___x_1617_);
v___x_1619_ = v___x_1615_;
goto v_reusejp_1618_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v___x_1617_);
v___x_1619_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1618_;
}
v_reusejp_1618_:
{
return v___x_1619_;
}
}
}
case 3:
{
lean_object* v_a_1622_; lean_object* v_a_1623_; 
v_a_1622_ = lean_ctor_get(v_x_1603_, 0);
lean_inc(v_a_1622_);
lean_dec_ref_known(v_x_1603_, 1);
v_a_1623_ = lean_ctor_get(v_x_1604_, 0);
lean_inc(v_a_1623_);
lean_dec_ref_known(v_x_1604_, 1);
v_s_u2081_1606_ = v_a_1622_;
v_s_u2082_1607_ = v_a_1623_;
goto v___jp_1605_;
}
default: 
{
lean_object* v___x_1624_; 
lean_dec_ref_known(v_x_1603_, 1);
lean_dec(v_x_1604_);
v___x_1624_ = lean_box(1);
return v___x_1624_;
}
}
}
case 3:
{
switch(lean_obj_tag(v_x_1604_))
{
case 0:
{
lean_object* v___x_1625_; 
v___x_1625_ = l_Lean_Parser_FirstTokens_toOptional(v_x_1603_);
return v___x_1625_;
}
case 3:
{
lean_object* v_a_1626_; lean_object* v_a_1627_; 
v_a_1626_ = lean_ctor_get(v_x_1603_, 0);
lean_inc(v_a_1626_);
lean_dec_ref_known(v_x_1603_, 1);
v_a_1627_ = lean_ctor_get(v_x_1604_, 0);
lean_inc(v_a_1627_);
lean_dec_ref_known(v_x_1604_, 1);
v_s_u2081_1606_ = v_a_1626_;
v_s_u2082_1607_ = v_a_1627_;
goto v___jp_1605_;
}
case 2:
{
lean_object* v_a_1628_; lean_object* v_a_1629_; 
v_a_1628_ = lean_ctor_get(v_x_1603_, 0);
lean_inc(v_a_1628_);
lean_dec_ref_known(v_x_1603_, 1);
v_a_1629_ = lean_ctor_get(v_x_1604_, 0);
lean_inc(v_a_1629_);
lean_dec_ref_known(v_x_1604_, 1);
v_s_u2081_1606_ = v_a_1628_;
v_s_u2082_1607_ = v_a_1629_;
goto v___jp_1605_;
}
default: 
{
lean_object* v___x_1630_; 
lean_dec_ref_known(v_x_1603_, 1);
lean_dec(v_x_1604_);
v___x_1630_ = lean_box(1);
return v___x_1630_;
}
}
}
default: 
{
if (lean_obj_tag(v_x_1604_) == 0)
{
lean_object* v___x_1631_; 
v___x_1631_ = l_Lean_Parser_FirstTokens_toOptional(v_x_1603_);
return v___x_1631_;
}
else
{
lean_object* v___x_1632_; 
lean_dec(v_x_1604_);
lean_dec(v_x_1603_);
v___x_1632_ = lean_box(1);
return v___x_1632_;
}
}
}
v___jp_1605_:
{
lean_object* v___x_1608_; lean_object* v___x_1609_; 
v___x_1608_ = l_List_appendTR___redArg(v_s_u2081_1606_, v_s_u2082_1607_);
v___x_1609_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1608_);
return v___x_1609_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0(lean_object* v_x_1633_, lean_object* v_x_1634_){
_start:
{
if (!lean_is_scalar(v_x_1634_))
{
lean_object* v_head_1635_; lean_object* v_tail_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; 
v_head_1635_ = lean_ctor_get(v_x_1634_, 0);
v_tail_1636_ = lean_ctor_get(v_x_1634_, 1);
v___x_1637_ = ((lean_object*)(l___private_Lean_Parser_Types_0__Lean_Parser_Error_expectedToString___closed__1));
v___x_1638_ = lean_string_append(v_x_1633_, v___x_1637_);
v___x_1639_ = lean_string_append(v___x_1638_, v_head_1635_);
v_x_1633_ = v___x_1639_;
v_x_1634_ = v_tail_1636_;
goto _start;
}
else
{
return v_x_1633_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0___boxed(lean_object* v_x_1641_, lean_object* v_x_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0(v_x_1641_, v_x_1642_);
lean_dec(v_x_1642_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(lean_object* v_x_1647_){
_start:
{
if (!lean_is_scalar(v_x_1647_))
{
lean_object* v_tail_1649_; 
v_tail_1649_ = lean_ctor_get(v_x_1647_, 1);
if (!lean_is_scalar(v_tail_1649_))
{
lean_object* v_head_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; uint32_t v___x_1659_; lean_object* v___x_1660_; 
v_head_1655_ = lean_ctor_get(v_x_1647_, 0);
v___x_1656_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__1));
v___x_1657_ = lean_string_append(v___x_1656_, v_head_1655_);
v___x_1658_ = l_List_foldl___at___00List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0_spec__0(v___x_1657_, v_tail_1649_);
v___x_1659_ = 93;
v___x_1660_ = lean_string_push(v___x_1658_, v___x_1659_);
return v___x_1660_;
}
else
{
lean_object* v_head_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; 
v_head_1650_ = lean_ctor_get(v_x_1647_, 0);
v___x_1651_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__1));
v___x_1652_ = lean_string_append(v___x_1651_, v_head_1650_);
v___x_1653_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__2));
v___x_1654_ = lean_string_append(v___x_1652_, v___x_1653_);
return v___x_1654_;
}
}
else
{
lean_object* v___x_1648_; 
v___x_1648_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___closed__0));
return v___x_1648_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0___boxed(lean_object* v_x_1661_){
_start:
{
lean_object* v_res_1662_; 
v_res_1662_ = l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(v_x_1661_);
lean_dec(v_x_1661_);
return v_res_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toStr(lean_object* v_x_1666_){
_start:
{
switch(lean_obj_tag(v_x_1666_))
{
case 0:
{
lean_object* v___x_1667_; 
v___x_1667_ = ((lean_object*)(l_Lean_Parser_FirstTokens_toStr___closed__0));
return v___x_1667_;
}
case 1:
{
lean_object* v___x_1668_; 
v___x_1668_ = ((lean_object*)(l_Lean_Parser_FirstTokens_toStr___closed__1));
return v___x_1668_;
}
case 2:
{
lean_object* v_a_1669_; lean_object* v___x_1670_; 
v_a_1669_ = lean_ctor_get(v_x_1666_, 0);
v___x_1670_ = l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(v_a_1669_);
return v___x_1670_;
}
default: 
{
lean_object* v_a_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v_a_1671_ = lean_ctor_get(v_x_1666_, 0);
v___x_1672_ = ((lean_object*)(l_Lean_Parser_FirstTokens_toStr___closed__2));
v___x_1673_ = l_List_toString___at___00Lean_Parser_FirstTokens_toStr_spec__0(v_a_1671_);
v___x_1674_ = lean_string_append(v___x_1672_, v___x_1673_);
lean_dec_ref(v___x_1673_);
return v___x_1674_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_FirstTokens_toStr___boxed(lean_object* v_x_1675_){
_start:
{
lean_object* v_res_1676_; 
v_res_1676_ = l_Lean_Parser_FirstTokens_toStr(v_x_1675_);
lean_dec(v_x_1675_);
return v_res_1676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__0(lean_object* v___y_1679_){
_start:
{
lean_inc(v___y_1679_);
return v___y_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__0___boxed(lean_object* v___y_1680_){
_start:
{
lean_object* v_res_1681_; 
v_res_1681_ = l_Lean_Parser_instInhabitedParserInfo_default___lam__0(v___y_1680_);
lean_dec(v___y_1680_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__1(lean_object* v___y_1682_){
_start:
{
lean_inc_ref(v___y_1682_);
return v___y_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserInfo_default___lam__1___boxed(lean_object* v___y_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l_Lean_Parser_instInhabitedParserInfo_default___lam__1(v___y_1683_);
lean_dec_ref(v___y_1683_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withFn(lean_object* v_f_1698_, lean_object* v_p_1699_){
_start:
{
lean_object* v_info_1700_; lean_object* v_fn_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1709_; 
v_info_1700_ = lean_ctor_get(v_p_1699_, 0);
v_fn_1701_ = lean_ctor_get(v_p_1699_, 1);
v_isSharedCheck_1709_ = !lean_is_exclusive(v_p_1699_);
if (v_isSharedCheck_1709_ == 0)
{
v___x_1703_ = v_p_1699_;
v_isShared_1704_ = v_isSharedCheck_1709_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_fn_1701_);
lean_inc(v_info_1700_);
lean_dec(v_p_1699_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1709_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1705_; lean_object* v___x_1707_; 
v___x_1705_ = lean_apply_1(v_f_1698_, v_fn_1701_);
if (v_isShared_1704_ == 0)
{
lean_ctor_set(v___x_1703_, 1, v___x_1705_);
v___x_1707_ = v___x_1703_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v_info_1700_);
lean_ctor_set(v_reuseFailAlloc_1708_, 1, v___x_1705_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
return v___x_1707_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_adaptCacheableContextFn(lean_object* v_f_1710_, lean_object* v_p_1711_, lean_object* v_c_1712_, lean_object* v_s_1713_){
_start:
{
lean_object* v_toInputContext_1714_; lean_object* v_toParserModuleContext_1715_; lean_object* v_toCacheableParserContext_1716_; lean_object* v_tokens_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1726_; 
v_toInputContext_1714_ = lean_ctor_get(v_c_1712_, 0);
v_toParserModuleContext_1715_ = lean_ctor_get(v_c_1712_, 1);
v_toCacheableParserContext_1716_ = lean_ctor_get(v_c_1712_, 2);
v_tokens_1717_ = lean_ctor_get(v_c_1712_, 3);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_c_1712_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1719_ = v_c_1712_;
v_isShared_1720_ = v_isSharedCheck_1726_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_tokens_1717_);
lean_inc(v_toCacheableParserContext_1716_);
lean_inc(v_toParserModuleContext_1715_);
lean_inc(v_toInputContext_1714_);
lean_dec(v_c_1712_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1726_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1721_; lean_object* v___x_1723_; 
v___x_1721_ = lean_apply_1(v_f_1710_, v_toCacheableParserContext_1716_);
if (v_isShared_1720_ == 0)
{
lean_ctor_set(v___x_1719_, 2, v___x_1721_);
v___x_1723_ = v___x_1719_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_toInputContext_1714_);
lean_ctor_set(v_reuseFailAlloc_1725_, 1, v_toParserModuleContext_1715_);
lean_ctor_set(v_reuseFailAlloc_1725_, 2, v___x_1721_);
lean_ctor_set(v_reuseFailAlloc_1725_, 3, v_tokens_1717_);
v___x_1723_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
lean_object* v___x_1724_; 
v___x_1724_ = lean_apply_2(v_p_1711_, v___x_1723_, v_s_1713_);
return v___x_1724_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_adaptCacheableContext(lean_object* v_f_1727_, lean_object* v_p_1728_){
_start:
{
lean_object* v_info_1729_; lean_object* v_fn_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1738_; 
v_info_1729_ = lean_ctor_get(v_p_1728_, 0);
v_fn_1730_ = lean_ctor_get(v_p_1728_, 1);
v_isSharedCheck_1738_ = !lean_is_exclusive(v_p_1728_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1732_ = v_p_1728_;
v_isShared_1733_ = v_isSharedCheck_1738_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_fn_1730_);
lean_inc(v_info_1729_);
lean_dec(v_p_1728_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1738_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___x_1734_; lean_object* v___x_1736_; 
v___x_1734_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptCacheableContextFn), 4, 2);
lean_closure_set(v___x_1734_, 0, v_f_1727_);
lean_closure_set(v___x_1734_, 1, v_fn_1730_);
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 1, v___x_1734_);
v___x_1736_ = v___x_1732_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v_info_1729_);
lean_ctor_set(v_reuseFailAlloc_1737_, 1, v___x_1734_);
v___x_1736_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
return v___x_1736_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withStackDrop(lean_object* v_drop_1739_, lean_object* v_p_1740_, lean_object* v_c_1741_, lean_object* v_s_1742_){
_start:
{
lean_object* v_stxStack_1743_; lean_object* v_lhsPrec_1744_; lean_object* v_pos_1745_; lean_object* v_cache_1746_; lean_object* v_errorMsg_1747_; lean_object* v_recoveredErrors_1748_; lean_object* v___x_1750_; uint8_t v_isShared_1751_; uint8_t v_isSharedCheck_1787_; 
v_stxStack_1743_ = lean_ctor_get(v_s_1742_, 0);
v_lhsPrec_1744_ = lean_ctor_get(v_s_1742_, 1);
v_pos_1745_ = lean_ctor_get(v_s_1742_, 2);
v_cache_1746_ = lean_ctor_get(v_s_1742_, 3);
v_errorMsg_1747_ = lean_ctor_get(v_s_1742_, 4);
v_recoveredErrors_1748_ = lean_ctor_get(v_s_1742_, 5);
v_isSharedCheck_1787_ = !lean_is_exclusive(v_s_1742_);
if (v_isSharedCheck_1787_ == 0)
{
v___x_1750_ = v_s_1742_;
v_isShared_1751_ = v_isSharedCheck_1787_;
goto v_resetjp_1749_;
}
else
{
lean_inc(v_recoveredErrors_1748_);
lean_inc(v_errorMsg_1747_);
lean_inc(v_cache_1746_);
lean_inc(v_pos_1745_);
lean_inc(v_lhsPrec_1744_);
lean_inc(v_stxStack_1743_);
lean_dec(v_s_1742_);
v___x_1750_ = lean_box(0);
v_isShared_1751_ = v_isSharedCheck_1787_;
goto v_resetjp_1749_;
}
v_resetjp_1749_:
{
lean_object* v_raw_1752_; lean_object* v_drop_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1786_; 
v_raw_1752_ = lean_ctor_get(v_stxStack_1743_, 0);
v_drop_1753_ = lean_ctor_get(v_stxStack_1743_, 1);
v_isSharedCheck_1786_ = !lean_is_exclusive(v_stxStack_1743_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1755_ = v_stxStack_1743_;
v_isShared_1756_ = v_isSharedCheck_1786_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_drop_1753_);
lean_inc(v_raw_1752_);
lean_dec(v_stxStack_1743_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1786_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set(v___x_1755_, 1, v_drop_1739_);
v___x_1758_ = v___x_1755_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_raw_1752_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_drop_1739_);
v___x_1758_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
lean_object* v___x_1760_; 
if (v_isShared_1751_ == 0)
{
lean_ctor_set(v___x_1750_, 0, v___x_1758_);
v___x_1760_ = v___x_1750_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v___x_1758_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v_lhsPrec_1744_);
lean_ctor_set(v_reuseFailAlloc_1784_, 2, v_pos_1745_);
lean_ctor_set(v_reuseFailAlloc_1784_, 3, v_cache_1746_);
lean_ctor_set(v_reuseFailAlloc_1784_, 4, v_errorMsg_1747_);
lean_ctor_set(v_reuseFailAlloc_1784_, 5, v_recoveredErrors_1748_);
v___x_1760_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v_s_1761_; lean_object* v_stxStack_1762_; lean_object* v_lhsPrec_1763_; lean_object* v_pos_1764_; lean_object* v_cache_1765_; lean_object* v_errorMsg_1766_; lean_object* v_recoveredErrors_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1783_; 
v_s_1761_ = lean_apply_2(v_p_1740_, v_c_1741_, v___x_1760_);
v_stxStack_1762_ = lean_ctor_get(v_s_1761_, 0);
v_lhsPrec_1763_ = lean_ctor_get(v_s_1761_, 1);
v_pos_1764_ = lean_ctor_get(v_s_1761_, 2);
v_cache_1765_ = lean_ctor_get(v_s_1761_, 3);
v_errorMsg_1766_ = lean_ctor_get(v_s_1761_, 4);
v_recoveredErrors_1767_ = lean_ctor_get(v_s_1761_, 5);
v_isSharedCheck_1783_ = !lean_is_exclusive(v_s_1761_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1769_ = v_s_1761_;
v_isShared_1770_ = v_isSharedCheck_1783_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_recoveredErrors_1767_);
lean_inc(v_errorMsg_1766_);
lean_inc(v_cache_1765_);
lean_inc(v_pos_1764_);
lean_inc(v_lhsPrec_1763_);
lean_inc(v_stxStack_1762_);
lean_dec(v_s_1761_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1783_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v_raw_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1781_; 
v_raw_1771_ = lean_ctor_get(v_stxStack_1762_, 0);
v_isSharedCheck_1781_ = !lean_is_exclusive(v_stxStack_1762_);
if (v_isSharedCheck_1781_ == 0)
{
lean_object* v_unused_1782_; 
v_unused_1782_ = lean_ctor_get(v_stxStack_1762_, 1);
lean_dec(v_unused_1782_);
v___x_1773_ = v_stxStack_1762_;
v_isShared_1774_ = v_isSharedCheck_1781_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_raw_1771_);
lean_dec(v_stxStack_1762_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1781_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1776_; 
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 1, v_drop_1753_);
v___x_1776_ = v___x_1773_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v_raw_1771_);
lean_ctor_set(v_reuseFailAlloc_1780_, 1, v_drop_1753_);
v___x_1776_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
lean_object* v___x_1778_; 
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 0, v___x_1776_);
v___x_1778_ = v___x_1769_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v___x_1776_);
lean_ctor_set(v_reuseFailAlloc_1779_, 1, v_lhsPrec_1763_);
lean_ctor_set(v_reuseFailAlloc_1779_, 2, v_pos_1764_);
lean_ctor_set(v_reuseFailAlloc_1779_, 3, v_cache_1765_);
lean_ctor_set(v_reuseFailAlloc_1779_, 4, v_errorMsg_1766_);
lean_ctor_set(v_reuseFailAlloc_1779_, 5, v_recoveredErrors_1767_);
v___x_1778_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
return v___x_1778_;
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
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCacheFn___lam__0(lean_object* v_p_1788_, lean_object* v_c_1789_, lean_object* v_s_1790_){
_start:
{
lean_object* v_cache_1791_; lean_object* v_stxStack_1792_; lean_object* v_lhsPrec_1793_; lean_object* v_pos_1794_; lean_object* v_errorMsg_1795_; lean_object* v_recoveredErrors_1796_; lean_object* v___x_1798_; uint8_t v_isShared_1799_; uint8_t v_isSharedCheck_1836_; 
v_cache_1791_ = lean_ctor_get(v_s_1790_, 3);
v_stxStack_1792_ = lean_ctor_get(v_s_1790_, 0);
v_lhsPrec_1793_ = lean_ctor_get(v_s_1790_, 1);
v_pos_1794_ = lean_ctor_get(v_s_1790_, 2);
v_errorMsg_1795_ = lean_ctor_get(v_s_1790_, 4);
v_recoveredErrors_1796_ = lean_ctor_get(v_s_1790_, 5);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_s_1790_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1798_ = v_s_1790_;
v_isShared_1799_ = v_isSharedCheck_1836_;
goto v_resetjp_1797_;
}
else
{
lean_inc(v_recoveredErrors_1796_);
lean_inc(v_errorMsg_1795_);
lean_inc(v_cache_1791_);
lean_inc(v_pos_1794_);
lean_inc(v_lhsPrec_1793_);
lean_inc(v_stxStack_1792_);
lean_dec(v_s_1790_);
v___x_1798_ = lean_box(0);
v_isShared_1799_ = v_isSharedCheck_1836_;
goto v_resetjp_1797_;
}
v_resetjp_1797_:
{
lean_object* v_tokenCache_1800_; lean_object* v_parserCache_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1835_; 
v_tokenCache_1800_ = lean_ctor_get(v_cache_1791_, 0);
v_parserCache_1801_ = lean_ctor_get(v_cache_1791_, 1);
v_isSharedCheck_1835_ = !lean_is_exclusive(v_cache_1791_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1803_ = v_cache_1791_;
v_isShared_1804_ = v_isSharedCheck_1835_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_parserCache_1801_);
lean_inc(v_tokenCache_1800_);
lean_dec(v_cache_1791_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1835_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v___x_1805_; lean_object* v___x_1807_; 
v___x_1805_ = lean_obj_once(&l_Lean_Parser_initCacheForInput___closed__1, &l_Lean_Parser_initCacheForInput___closed__1_once, _init_l_Lean_Parser_initCacheForInput___closed__1);
if (v_isShared_1804_ == 0)
{
lean_ctor_set(v___x_1803_, 1, v___x_1805_);
v___x_1807_ = v___x_1803_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_tokenCache_1800_);
lean_ctor_set(v_reuseFailAlloc_1834_, 1, v___x_1805_);
v___x_1807_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
lean_object* v___x_1809_; 
if (v_isShared_1799_ == 0)
{
lean_ctor_set(v___x_1798_, 3, v___x_1807_);
v___x_1809_ = v___x_1798_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_stxStack_1792_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v_lhsPrec_1793_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v_pos_1794_);
lean_ctor_set(v_reuseFailAlloc_1833_, 3, v___x_1807_);
lean_ctor_set(v_reuseFailAlloc_1833_, 4, v_errorMsg_1795_);
lean_ctor_set(v_reuseFailAlloc_1833_, 5, v_recoveredErrors_1796_);
v___x_1809_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
lean_object* v_s_x27_1810_; lean_object* v_cache_1811_; lean_object* v_stxStack_1812_; lean_object* v_lhsPrec_1813_; lean_object* v_pos_1814_; lean_object* v_errorMsg_1815_; lean_object* v_recoveredErrors_1816_; lean_object* v___x_1818_; uint8_t v_isShared_1819_; uint8_t v_isSharedCheck_1832_; 
v_s_x27_1810_ = lean_apply_2(v_p_1788_, v_c_1789_, v___x_1809_);
v_cache_1811_ = lean_ctor_get(v_s_x27_1810_, 3);
v_stxStack_1812_ = lean_ctor_get(v_s_x27_1810_, 0);
v_lhsPrec_1813_ = lean_ctor_get(v_s_x27_1810_, 1);
v_pos_1814_ = lean_ctor_get(v_s_x27_1810_, 2);
v_errorMsg_1815_ = lean_ctor_get(v_s_x27_1810_, 4);
v_recoveredErrors_1816_ = lean_ctor_get(v_s_x27_1810_, 5);
v_isSharedCheck_1832_ = !lean_is_exclusive(v_s_x27_1810_);
if (v_isSharedCheck_1832_ == 0)
{
v___x_1818_ = v_s_x27_1810_;
v_isShared_1819_ = v_isSharedCheck_1832_;
goto v_resetjp_1817_;
}
else
{
lean_inc(v_recoveredErrors_1816_);
lean_inc(v_errorMsg_1815_);
lean_inc(v_cache_1811_);
lean_inc(v_pos_1814_);
lean_inc(v_lhsPrec_1813_);
lean_inc(v_stxStack_1812_);
lean_dec(v_s_x27_1810_);
v___x_1818_ = lean_box(0);
v_isShared_1819_ = v_isSharedCheck_1832_;
goto v_resetjp_1817_;
}
v_resetjp_1817_:
{
lean_object* v_tokenCache_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1830_; 
v_tokenCache_1820_ = lean_ctor_get(v_cache_1811_, 0);
v_isSharedCheck_1830_ = !lean_is_exclusive(v_cache_1811_);
if (v_isSharedCheck_1830_ == 0)
{
lean_object* v_unused_1831_; 
v_unused_1831_ = lean_ctor_get(v_cache_1811_, 1);
lean_dec(v_unused_1831_);
v___x_1822_ = v_cache_1811_;
v_isShared_1823_ = v_isSharedCheck_1830_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_tokenCache_1820_);
lean_dec(v_cache_1811_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1830_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1825_; 
if (v_isShared_1823_ == 0)
{
lean_ctor_set(v___x_1822_, 1, v_parserCache_1801_);
v___x_1825_ = v___x_1822_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v_tokenCache_1820_);
lean_ctor_set(v_reuseFailAlloc_1829_, 1, v_parserCache_1801_);
v___x_1825_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
lean_object* v___x_1827_; 
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 3, v___x_1825_);
v___x_1827_ = v___x_1818_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v_stxStack_1812_);
lean_ctor_set(v_reuseFailAlloc_1828_, 1, v_lhsPrec_1813_);
lean_ctor_set(v_reuseFailAlloc_1828_, 2, v_pos_1814_);
lean_ctor_set(v_reuseFailAlloc_1828_, 3, v___x_1825_);
lean_ctor_set(v_reuseFailAlloc_1828_, 4, v_errorMsg_1815_);
lean_ctor_set(v_reuseFailAlloc_1828_, 5, v_recoveredErrors_1816_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
return v___x_1827_;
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
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCacheFn(lean_object* v_p_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_){
_start:
{
lean_object* v___f_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
v___f_1840_ = lean_alloc_closure((void*)(l_Lean_Parser_withResetCacheFn___lam__0), 3, 1);
lean_closure_set(v___f_1840_, 0, v_p_1837_);
v___x_1841_ = lean_unsigned_to_nat(0u);
v___x_1842_ = l___private_Lean_Parser_Types_0__Lean_Parser_withStackDrop(v___x_1841_, v___f_1840_, v_a_1838_, v_a_1839_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResetCache(lean_object* v_p_1843_){
_start:
{
lean_object* v_info_1844_; lean_object* v_fn_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1853_; 
v_info_1844_ = lean_ctor_get(v_p_1843_, 0);
v_fn_1845_ = lean_ctor_get(v_p_1843_, 1);
v_isSharedCheck_1853_ = !lean_is_exclusive(v_p_1843_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1847_ = v_p_1843_;
v_isShared_1848_ = v_isSharedCheck_1853_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_fn_1845_);
lean_inc(v_info_1844_);
lean_dec(v_p_1843_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1853_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1849_; lean_object* v___x_1851_; 
v___x_1849_ = lean_alloc_closure((void*)(l_Lean_Parser_withResetCacheFn), 3, 1);
lean_closure_set(v___x_1849_, 0, v_fn_1845_);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 1, v___x_1849_);
v___x_1851_ = v___x_1847_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_info_1844_);
lean_ctor_set(v_reuseFailAlloc_1852_, 1, v___x_1849_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_adaptUncacheableContextFn___lam__0(lean_object* v_f_1854_, lean_object* v_p_1855_, lean_object* v_c_1856_, lean_object* v_s_1857_){
_start:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; 
v___x_1858_ = lean_apply_1(v_f_1854_, v_c_1856_);
v___x_1859_ = lean_apply_2(v_p_1855_, v___x_1858_, v_s_1857_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_adaptUncacheableContextFn(lean_object* v_f_1860_, lean_object* v_p_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v___f_1864_; lean_object* v___x_1865_; 
v___f_1864_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptUncacheableContextFn___lam__0), 4, 2);
lean_closure_set(v___f_1864_, 0, v_f_1860_);
lean_closure_set(v___f_1864_, 1, v_p_1861_);
v___x_1865_ = l_Lean_Parser_withResetCacheFn(v___f_1864_, v_a_1862_, v_a_1863_);
return v___x_1865_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(lean_object* v_a_1866_, lean_object* v_x_1867_){
_start:
{
if (!lean_is_scalar(v_x_1867_))
{
lean_object* v_key_1869_; lean_object* v_tail_1870_; uint8_t v___x_1871_; 
v_key_1869_ = lean_ctor_get(v_x_1867_, 0);
v_tail_1870_ = lean_ctor_get(v_x_1867_, 2);
v___x_1871_ = l_Lean_Parser_instBEqParserCacheKey_beq(v_key_1869_, v_a_1866_);
if (v___x_1871_ == 0)
{
v_x_1867_ = v_tail_1870_;
goto _start;
}
else
{
return v___x_1871_;
}
}
else
{
uint8_t v___x_1868_; 
v___x_1868_ = 0;
return v___x_1868_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg___boxed(lean_object* v_a_1873_, lean_object* v_x_1874_){
_start:
{
uint8_t v_res_1875_; lean_object* v_r_1876_; 
v_res_1875_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(v_a_1873_, v_x_1874_);
lean_dec(v_x_1874_);
lean_dec_ref(v_a_1873_);
v_r_1876_ = lean_box(v_res_1875_);
return v_r_1876_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_1877_, lean_object* v_x_1878_){
_start:
{
if (!lean_is_scalar(v_x_1878_))
{
lean_object* v_key_1879_; lean_object* v_value_1880_; lean_object* v_tail_1881_; lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1911_; 
v_key_1879_ = lean_ctor_get(v_x_1878_, 0);
v_value_1880_ = lean_ctor_get(v_x_1878_, 1);
v_tail_1881_ = lean_ctor_get(v_x_1878_, 2);
v_isSharedCheck_1911_ = !lean_is_exclusive(v_x_1878_);
if (v_isSharedCheck_1911_ == 0)
{
v___x_1883_ = v_x_1878_;
v_isShared_1884_ = v_isSharedCheck_1911_;
goto v_resetjp_1882_;
}
else
{
lean_inc(v_tail_1881_);
lean_inc(v_value_1880_);
lean_inc(v_key_1879_);
lean_dec(v_x_1878_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1911_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
lean_object* v_parserName_1885_; lean_object* v_pos_1886_; lean_object* v___x_1887_; uint64_t v___x_1888_; uint64_t v___y_1890_; 
v_parserName_1885_ = lean_ctor_get(v_key_1879_, 1);
v_pos_1886_ = lean_ctor_get(v_key_1879_, 2);
v___x_1887_ = lean_array_get_size(v_x_1877_);
v___x_1888_ = l_String_instHashableRaw_hash(v_pos_1886_);
if (lean_obj_tag(v_parserName_1885_) == 0)
{
uint64_t v___x_1909_; 
v___x_1909_ = 1723ULL;
v___y_1890_ = v___x_1909_;
goto v___jp_1889_;
}
else
{
uint64_t v_hash_1910_; 
v_hash_1910_ = lean_ctor_get_uint64(v_parserName_1885_, sizeof(void*)*2);
v___y_1890_ = v_hash_1910_;
goto v___jp_1889_;
}
v___jp_1889_:
{
uint64_t v___x_1891_; uint64_t v___x_1892_; uint64_t v___x_1893_; uint64_t v_fold_1894_; uint64_t v___x_1895_; uint64_t v___x_1896_; uint64_t v___x_1897_; size_t v___x_1898_; size_t v___x_1899_; size_t v___x_1900_; size_t v___x_1901_; size_t v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1905_; 
v___x_1891_ = lean_uint64_mix_hash(v___x_1888_, v___y_1890_);
v___x_1892_ = 32ULL;
v___x_1893_ = lean_uint64_shift_right(v___x_1891_, v___x_1892_);
v_fold_1894_ = lean_uint64_xor(v___x_1891_, v___x_1893_);
v___x_1895_ = 16ULL;
v___x_1896_ = lean_uint64_shift_right(v_fold_1894_, v___x_1895_);
v___x_1897_ = lean_uint64_xor(v_fold_1894_, v___x_1896_);
v___x_1898_ = lean_uint64_to_usize(v___x_1897_);
v___x_1899_ = lean_usize_of_nat(v___x_1887_);
v___x_1900_ = ((size_t)1ULL);
v___x_1901_ = lean_usize_sub(v___x_1899_, v___x_1900_);
v___x_1902_ = lean_usize_land(v___x_1898_, v___x_1901_);
v___x_1903_ = lean_array_uget_borrowed(v_x_1877_, v___x_1902_);
lean_inc(v___x_1903_);
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 2, v___x_1903_);
v___x_1905_ = v___x_1883_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_key_1879_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_value_1880_);
lean_ctor_set(v_reuseFailAlloc_1908_, 2, v___x_1903_);
v___x_1905_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
lean_object* v___x_1906_; 
v___x_1906_ = lean_array_uset(v_x_1877_, v___x_1902_, v___x_1905_);
v_x_1877_ = v___x_1906_;
v_x_1878_ = v_tail_1881_;
goto _start;
}
}
}
}
else
{
return v_x_1877_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1912_, lean_object* v_source_1913_, lean_object* v_target_1914_){
_start:
{
lean_object* v___x_1915_; uint8_t v___x_1916_; 
v___x_1915_ = lean_array_get_size(v_source_1913_);
v___x_1916_ = lean_nat_dec_lt(v_i_1912_, v___x_1915_);
if (v___x_1916_ == 0)
{
lean_dec_ref(v_source_1913_);
lean_dec(v_i_1912_);
return v_target_1914_;
}
else
{
lean_object* v_xs_1917_; lean_object* v_es_1918_; lean_object* v___x_1919_; lean_object* v_source_1920_; lean_object* v_target_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; 
v_xs_1917_ = lean_ensure_exclusive_array(v_source_1913_);
v_es_1918_ = lean_array_fget_borrowed(v_xs_1917_, v_i_1912_);
v___x_1919_ = lean_box(0);
v_source_1920_ = lean_array_fset_exclusive_no_dec(v_xs_1917_, v_i_1912_, v___x_1919_);
v_target_1921_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5___redArg(v_target_1914_, v_es_1918_);
v___x_1922_ = lean_unsigned_to_nat(1u);
v___x_1923_ = lean_nat_add(v_i_1912_, v___x_1922_);
lean_dec(v_i_1912_);
v_i_1912_ = v___x_1923_;
v_source_1913_ = v_source_1920_;
v_target_1914_ = v_target_1921_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3___redArg(lean_object* v_data_1925_){
_start:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v_nbuckets_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v___x_1926_ = lean_array_get_size(v_data_1925_);
v___x_1927_ = lean_unsigned_to_nat(2u);
v_nbuckets_1928_ = lean_nat_mul(v___x_1926_, v___x_1927_);
v___x_1929_ = lean_unsigned_to_nat(0u);
v___x_1930_ = lean_box(0);
v___x_1931_ = lean_mk_array(v_nbuckets_1928_, v___x_1930_);
v___x_1932_ = lean_array_propagate_mark(v_data_1925_, v___x_1931_);
v___x_1933_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4___redArg(v___x_1929_, v_data_1925_, v___x_1932_);
return v___x_1933_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(lean_object* v_a_1934_, lean_object* v_b_1935_, lean_object* v_x_1936_){
_start:
{
if (!lean_is_scalar(v_x_1936_))
{
lean_object* v_key_1937_; lean_object* v_value_1938_; lean_object* v_tail_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1951_; 
v_key_1937_ = lean_ctor_get(v_x_1936_, 0);
v_value_1938_ = lean_ctor_get(v_x_1936_, 1);
v_tail_1939_ = lean_ctor_get(v_x_1936_, 2);
v_isSharedCheck_1951_ = !lean_is_exclusive(v_x_1936_);
if (v_isSharedCheck_1951_ == 0)
{
v___x_1941_ = v_x_1936_;
v_isShared_1942_ = v_isSharedCheck_1951_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_tail_1939_);
lean_inc(v_value_1938_);
lean_inc(v_key_1937_);
lean_dec(v_x_1936_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1951_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
uint8_t v___x_1943_; 
v___x_1943_ = l_Lean_Parser_instBEqParserCacheKey_beq(v_key_1937_, v_a_1934_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1944_; lean_object* v___x_1946_; 
v___x_1944_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(v_a_1934_, v_b_1935_, v_tail_1939_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 2, v___x_1944_);
v___x_1946_ = v___x_1941_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v_key_1937_);
lean_ctor_set(v_reuseFailAlloc_1947_, 1, v_value_1938_);
lean_ctor_set(v_reuseFailAlloc_1947_, 2, v___x_1944_);
v___x_1946_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
return v___x_1946_;
}
}
else
{
lean_object* v___x_1949_; 
lean_dec(v_value_1938_);
lean_dec(v_key_1937_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 1, v_b_1935_);
lean_ctor_set(v___x_1941_, 0, v_a_1934_);
v___x_1949_ = v___x_1941_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_a_1934_);
lean_ctor_set(v_reuseFailAlloc_1950_, 1, v_b_1935_);
lean_ctor_set(v_reuseFailAlloc_1950_, 2, v_tail_1939_);
v___x_1949_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
return v___x_1949_;
}
}
}
}
else
{
lean_dec(v_b_1935_);
lean_dec_ref(v_a_1934_);
return v_x_1936_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1___redArg(lean_object* v_m_1952_, lean_object* v_a_1953_, lean_object* v_b_1954_){
_start:
{
lean_object* v_size_1955_; lean_object* v_buckets_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_2006_; 
v_size_1955_ = lean_ctor_get(v_m_1952_, 0);
v_buckets_1956_ = lean_ctor_get(v_m_1952_, 1);
v_isSharedCheck_2006_ = !lean_is_exclusive(v_m_1952_);
if (v_isSharedCheck_2006_ == 0)
{
v___x_1958_ = v_m_1952_;
v_isShared_1959_ = v_isSharedCheck_2006_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_buckets_1956_);
lean_inc(v_size_1955_);
lean_dec(v_m_1952_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_2006_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v_parserName_1960_; lean_object* v_pos_1961_; lean_object* v___x_1962_; uint64_t v___x_1963_; uint64_t v___y_1965_; 
v_parserName_1960_ = lean_ctor_get(v_a_1953_, 1);
v_pos_1961_ = lean_ctor_get(v_a_1953_, 2);
v___x_1962_ = lean_array_get_size(v_buckets_1956_);
v___x_1963_ = l_String_instHashableRaw_hash(v_pos_1961_);
if (lean_obj_tag(v_parserName_1960_) == 0)
{
uint64_t v___x_2004_; 
v___x_2004_ = 1723ULL;
v___y_1965_ = v___x_2004_;
goto v___jp_1964_;
}
else
{
uint64_t v_hash_2005_; 
v_hash_2005_ = lean_ctor_get_uint64(v_parserName_1960_, sizeof(void*)*2);
v___y_1965_ = v_hash_2005_;
goto v___jp_1964_;
}
v___jp_1964_:
{
uint64_t v___x_1966_; uint64_t v___x_1967_; uint64_t v___x_1968_; uint64_t v_fold_1969_; uint64_t v___x_1970_; uint64_t v___x_1971_; uint64_t v___x_1972_; size_t v___x_1973_; size_t v___x_1974_; size_t v___x_1975_; size_t v___x_1976_; size_t v___x_1977_; lean_object* v_bkt_1978_; uint8_t v___x_1979_; 
v___x_1966_ = lean_uint64_mix_hash(v___x_1963_, v___y_1965_);
v___x_1967_ = 32ULL;
v___x_1968_ = lean_uint64_shift_right(v___x_1966_, v___x_1967_);
v_fold_1969_ = lean_uint64_xor(v___x_1966_, v___x_1968_);
v___x_1970_ = 16ULL;
v___x_1971_ = lean_uint64_shift_right(v_fold_1969_, v___x_1970_);
v___x_1972_ = lean_uint64_xor(v_fold_1969_, v___x_1971_);
v___x_1973_ = lean_uint64_to_usize(v___x_1972_);
v___x_1974_ = lean_usize_of_nat(v___x_1962_);
v___x_1975_ = ((size_t)1ULL);
v___x_1976_ = lean_usize_sub(v___x_1974_, v___x_1975_);
v___x_1977_ = lean_usize_land(v___x_1973_, v___x_1976_);
v_bkt_1978_ = lean_array_uget_borrowed(v_buckets_1956_, v___x_1977_);
v___x_1979_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(v_a_1953_, v_bkt_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; lean_object* v_size_x27_1981_; lean_object* v___x_1982_; lean_object* v_buckets_x27_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; 
v___x_1980_ = lean_unsigned_to_nat(1u);
v_size_x27_1981_ = lean_nat_add(v_size_1955_, v___x_1980_);
lean_dec(v_size_1955_);
lean_inc(v_bkt_1978_);
v___x_1982_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1982_, 0, v_a_1953_);
lean_ctor_set(v___x_1982_, 1, v_b_1954_);
lean_ctor_set(v___x_1982_, 2, v_bkt_1978_);
v_buckets_x27_1983_ = lean_array_uset(v_buckets_1956_, v___x_1977_, v___x_1982_);
v___x_1984_ = lean_unsigned_to_nat(4u);
v___x_1985_ = lean_nat_mul(v_size_x27_1981_, v___x_1984_);
v___x_1986_ = lean_unsigned_to_nat(3u);
v___x_1987_ = lean_nat_div(v___x_1985_, v___x_1986_);
lean_dec(v___x_1985_);
v___x_1988_ = lean_array_get_size(v_buckets_x27_1983_);
v___x_1989_ = lean_nat_dec_le(v___x_1987_, v___x_1988_);
lean_dec(v___x_1987_);
if (v___x_1989_ == 0)
{
lean_object* v_val_1990_; lean_object* v___x_1992_; 
v_val_1990_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3___redArg(v_buckets_x27_1983_);
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 1, v_val_1990_);
lean_ctor_set(v___x_1958_, 0, v_size_x27_1981_);
v___x_1992_ = v___x_1958_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_size_x27_1981_);
lean_ctor_set(v_reuseFailAlloc_1993_, 1, v_val_1990_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
else
{
lean_object* v___x_1995_; 
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 1, v_buckets_x27_1983_);
lean_ctor_set(v___x_1958_, 0, v_size_x27_1981_);
v___x_1995_ = v___x_1958_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1996_; 
v_reuseFailAlloc_1996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1996_, 0, v_size_x27_1981_);
lean_ctor_set(v_reuseFailAlloc_1996_, 1, v_buckets_x27_1983_);
v___x_1995_ = v_reuseFailAlloc_1996_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
return v___x_1995_;
}
}
}
else
{
lean_object* v___x_1997_; lean_object* v_buckets_x27_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2002_; 
lean_inc(v_bkt_1978_);
v___x_1997_ = lean_box(0);
v_buckets_x27_1998_ = lean_array_uset(v_buckets_1956_, v___x_1977_, v___x_1997_);
v___x_1999_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(v_a_1953_, v_b_1954_, v_bkt_1978_);
v___x_2000_ = lean_array_uset(v_buckets_x27_1998_, v___x_1977_, v___x_1999_);
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 1, v___x_2000_);
v___x_2002_ = v___x_1958_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2003_; 
v_reuseFailAlloc_2003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2003_, 0, v_size_1955_);
lean_ctor_set(v_reuseFailAlloc_2003_, 1, v___x_2000_);
v___x_2002_ = v_reuseFailAlloc_2003_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
return v___x_2002_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(lean_object* v_a_2007_, lean_object* v_x_2008_){
_start:
{
if (!lean_is_scalar(v_x_2008_))
{
lean_object* v_key_2010_; lean_object* v_value_2011_; lean_object* v_tail_2012_; uint8_t v___x_2013_; 
v_key_2010_ = lean_ctor_get(v_x_2008_, 0);
v_value_2011_ = lean_ctor_get(v_x_2008_, 1);
v_tail_2012_ = lean_ctor_get(v_x_2008_, 2);
v___x_2013_ = l_Lean_Parser_instBEqParserCacheKey_beq(v_key_2010_, v_a_2007_);
if (v___x_2013_ == 0)
{
v_x_2008_ = v_tail_2012_;
goto _start;
}
else
{
lean_object* v___x_2015_; 
lean_inc(v_value_2011_);
v___x_2015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2015_, 0, v_value_2011_);
return v___x_2015_;
}
}
else
{
lean_object* v___x_2009_; 
v___x_2009_ = lean_box(0);
return v___x_2009_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg___boxed(lean_object* v_a_2016_, lean_object* v_x_2017_){
_start:
{
lean_object* v_res_2018_; 
v_res_2018_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(v_a_2016_, v_x_2017_);
lean_dec(v_x_2017_);
lean_dec_ref(v_a_2016_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(lean_object* v_m_2019_, lean_object* v_a_2020_){
_start:
{
lean_object* v_buckets_2021_; lean_object* v_parserName_2022_; lean_object* v_pos_2023_; lean_object* v___x_2024_; uint64_t v___x_2025_; uint64_t v___y_2027_; 
v_buckets_2021_ = lean_ctor_get(v_m_2019_, 1);
v_parserName_2022_ = lean_ctor_get(v_a_2020_, 1);
v_pos_2023_ = lean_ctor_get(v_a_2020_, 2);
v___x_2024_ = lean_array_get_size(v_buckets_2021_);
v___x_2025_ = l_String_instHashableRaw_hash(v_pos_2023_);
if (lean_obj_tag(v_parserName_2022_) == 0)
{
uint64_t v___x_2042_; 
v___x_2042_ = 1723ULL;
v___y_2027_ = v___x_2042_;
goto v___jp_2026_;
}
else
{
uint64_t v_hash_2043_; 
v_hash_2043_ = lean_ctor_get_uint64(v_parserName_2022_, sizeof(void*)*2);
v___y_2027_ = v_hash_2043_;
goto v___jp_2026_;
}
v___jp_2026_:
{
uint64_t v___x_2028_; uint64_t v___x_2029_; uint64_t v___x_2030_; uint64_t v_fold_2031_; uint64_t v___x_2032_; uint64_t v___x_2033_; uint64_t v___x_2034_; size_t v___x_2035_; size_t v___x_2036_; size_t v___x_2037_; size_t v___x_2038_; size_t v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; 
v___x_2028_ = lean_uint64_mix_hash(v___x_2025_, v___y_2027_);
v___x_2029_ = 32ULL;
v___x_2030_ = lean_uint64_shift_right(v___x_2028_, v___x_2029_);
v_fold_2031_ = lean_uint64_xor(v___x_2028_, v___x_2030_);
v___x_2032_ = 16ULL;
v___x_2033_ = lean_uint64_shift_right(v_fold_2031_, v___x_2032_);
v___x_2034_ = lean_uint64_xor(v_fold_2031_, v___x_2033_);
v___x_2035_ = lean_uint64_to_usize(v___x_2034_);
v___x_2036_ = lean_usize_of_nat(v___x_2024_);
v___x_2037_ = ((size_t)1ULL);
v___x_2038_ = lean_usize_sub(v___x_2036_, v___x_2037_);
v___x_2039_ = lean_usize_land(v___x_2035_, v___x_2038_);
v___x_2040_ = lean_array_uget_borrowed(v_buckets_2021_, v___x_2039_);
v___x_2041_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(v_a_2020_, v___x_2040_);
return v___x_2041_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg___boxed(lean_object* v_m_2044_, lean_object* v_a_2045_){
_start:
{
lean_object* v_res_2046_; 
v_res_2046_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(v_m_2044_, v_a_2045_);
lean_dec_ref(v_a_2045_);
lean_dec_ref(v_m_2044_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withCacheFn(lean_object* v_parserName_2047_, lean_object* v_p_2048_, lean_object* v_c_2049_, lean_object* v_s_2050_){
_start:
{
lean_object* v_cache_2051_; lean_object* v_toCacheableParserContext_2052_; lean_object* v_stxStack_2053_; lean_object* v_pos_2054_; lean_object* v_recoveredErrors_2055_; lean_object* v___x_2057_; uint8_t v_isShared_2058_; uint8_t v_isSharedCheck_2104_; 
v_cache_2051_ = lean_ctor_get(v_s_2050_, 3);
lean_inc_ref(v_cache_2051_);
v_toCacheableParserContext_2052_ = lean_ctor_get(v_c_2049_, 2);
v_stxStack_2053_ = lean_ctor_get(v_s_2050_, 0);
v_pos_2054_ = lean_ctor_get(v_s_2050_, 2);
v_recoveredErrors_2055_ = lean_ctor_get(v_s_2050_, 5);
v_isSharedCheck_2104_ = !lean_is_exclusive(v_s_2050_);
if (v_isSharedCheck_2104_ == 0)
{
lean_object* v_unused_2105_; lean_object* v_unused_2106_; lean_object* v_unused_2107_; 
v_unused_2105_ = lean_ctor_get(v_s_2050_, 4);
lean_dec(v_unused_2105_);
v_unused_2106_ = lean_ctor_get(v_s_2050_, 3);
lean_dec(v_unused_2106_);
v_unused_2107_ = lean_ctor_get(v_s_2050_, 1);
lean_dec(v_unused_2107_);
v___x_2057_ = v_s_2050_;
v_isShared_2058_ = v_isSharedCheck_2104_;
goto v_resetjp_2056_;
}
else
{
lean_inc(v_recoveredErrors_2055_);
lean_inc(v_pos_2054_);
lean_inc(v_stxStack_2053_);
lean_dec(v_s_2050_);
v___x_2057_ = lean_box(0);
v_isShared_2058_ = v_isSharedCheck_2104_;
goto v_resetjp_2056_;
}
v_resetjp_2056_:
{
lean_object* v_parserCache_2059_; lean_object* v_key_2060_; lean_object* v___x_2061_; 
v_parserCache_2059_ = lean_ctor_get(v_cache_2051_, 1);
lean_inc(v_pos_2054_);
lean_inc_ref(v_toCacheableParserContext_2052_);
v_key_2060_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_key_2060_, 0, v_toCacheableParserContext_2052_);
lean_ctor_set(v_key_2060_, 1, v_parserName_2047_);
lean_ctor_set(v_key_2060_, 2, v_pos_2054_);
v___x_2061_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(v_parserCache_2059_, v_key_2060_);
if (lean_obj_tag(v___x_2061_) == 1)
{
lean_object* v_val_2062_; lean_object* v_stx_2063_; lean_object* v_lhsPrec_2064_; lean_object* v_newPos_2065_; lean_object* v_errorMsg_2066_; lean_object* v___x_2067_; lean_object* v___x_2069_; 
lean_dec_ref_known(v_key_2060_, 3);
lean_dec(v_pos_2054_);
lean_dec_ref(v_c_2049_);
lean_dec_ref(v_p_2048_);
v_val_2062_ = lean_ctor_get(v___x_2061_, 0);
lean_inc(v_val_2062_);
lean_dec_ref_known(v___x_2061_, 1);
v_stx_2063_ = lean_ctor_get(v_val_2062_, 0);
lean_inc(v_stx_2063_);
v_lhsPrec_2064_ = lean_ctor_get(v_val_2062_, 1);
lean_inc(v_lhsPrec_2064_);
v_newPos_2065_ = lean_ctor_get(v_val_2062_, 2);
lean_inc(v_newPos_2065_);
v_errorMsg_2066_ = lean_ctor_get(v_val_2062_, 3);
lean_inc(v_errorMsg_2066_);
lean_dec(v_val_2062_);
v___x_2067_ = l_Lean_Parser_SyntaxStack_push(v_stxStack_2053_, v_stx_2063_);
if (v_isShared_2058_ == 0)
{
lean_ctor_set(v___x_2057_, 4, v_errorMsg_2066_);
lean_ctor_set(v___x_2057_, 2, v_newPos_2065_);
lean_ctor_set(v___x_2057_, 1, v_lhsPrec_2064_);
lean_ctor_set(v___x_2057_, 0, v___x_2067_);
v___x_2069_ = v___x_2057_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2067_);
lean_ctor_set(v_reuseFailAlloc_2070_, 1, v_lhsPrec_2064_);
lean_ctor_set(v_reuseFailAlloc_2070_, 2, v_newPos_2065_);
lean_ctor_set(v_reuseFailAlloc_2070_, 3, v_cache_2051_);
lean_ctor_set(v_reuseFailAlloc_2070_, 4, v_errorMsg_2066_);
lean_ctor_set(v_reuseFailAlloc_2070_, 5, v_recoveredErrors_2055_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
else
{
lean_object* v_raw_2071_; lean_object* v_initStackSz_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2076_; 
lean_dec(v___x_2061_);
v_raw_2071_ = lean_ctor_get(v_stxStack_2053_, 0);
v_initStackSz_2072_ = lean_array_get_size(v_raw_2071_);
v___x_2073_ = lean_unsigned_to_nat(0u);
v___x_2074_ = lean_box(0);
if (v_isShared_2058_ == 0)
{
lean_ctor_set(v___x_2057_, 4, v___x_2074_);
lean_ctor_set(v___x_2057_, 1, v___x_2073_);
v___x_2076_ = v___x_2057_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v_stxStack_2053_);
lean_ctor_set(v_reuseFailAlloc_2103_, 1, v___x_2073_);
lean_ctor_set(v_reuseFailAlloc_2103_, 2, v_pos_2054_);
lean_ctor_set(v_reuseFailAlloc_2103_, 3, v_cache_2051_);
lean_ctor_set(v_reuseFailAlloc_2103_, 4, v___x_2074_);
lean_ctor_set(v_reuseFailAlloc_2103_, 5, v_recoveredErrors_2055_);
v___x_2076_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
lean_object* v_s_2077_; lean_object* v_cache_2078_; lean_object* v_stxStack_2079_; lean_object* v_lhsPrec_2080_; lean_object* v_pos_2081_; lean_object* v_errorMsg_2082_; lean_object* v_recoveredErrors_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2102_; 
v_s_2077_ = l___private_Lean_Parser_Types_0__Lean_Parser_withStackDrop(v_initStackSz_2072_, v_p_2048_, v_c_2049_, v___x_2076_);
v_cache_2078_ = lean_ctor_get(v_s_2077_, 3);
v_stxStack_2079_ = lean_ctor_get(v_s_2077_, 0);
v_lhsPrec_2080_ = lean_ctor_get(v_s_2077_, 1);
v_pos_2081_ = lean_ctor_get(v_s_2077_, 2);
v_errorMsg_2082_ = lean_ctor_get(v_s_2077_, 4);
v_recoveredErrors_2083_ = lean_ctor_get(v_s_2077_, 5);
v_isSharedCheck_2102_ = !lean_is_exclusive(v_s_2077_);
if (v_isSharedCheck_2102_ == 0)
{
v___x_2085_ = v_s_2077_;
v_isShared_2086_ = v_isSharedCheck_2102_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_recoveredErrors_2083_);
lean_inc(v_errorMsg_2082_);
lean_inc(v_cache_2078_);
lean_inc(v_pos_2081_);
lean_inc(v_lhsPrec_2080_);
lean_inc(v_stxStack_2079_);
lean_dec(v_s_2077_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2102_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v_tokenCache_2087_; lean_object* v_parserCache_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2101_; 
v_tokenCache_2087_ = lean_ctor_get(v_cache_2078_, 0);
v_parserCache_2088_ = lean_ctor_get(v_cache_2078_, 1);
v_isSharedCheck_2101_ = !lean_is_exclusive(v_cache_2078_);
if (v_isSharedCheck_2101_ == 0)
{
v___x_2090_ = v_cache_2078_;
v_isShared_2091_ = v_isSharedCheck_2101_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_parserCache_2088_);
lean_inc(v_tokenCache_2087_);
lean_dec(v_cache_2078_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2101_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2096_; 
v___x_2092_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2079_);
lean_inc(v_errorMsg_2082_);
lean_inc(v_pos_2081_);
lean_inc(v_lhsPrec_2080_);
v___x_2093_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2092_);
lean_ctor_set(v___x_2093_, 1, v_lhsPrec_2080_);
lean_ctor_set(v___x_2093_, 2, v_pos_2081_);
lean_ctor_set(v___x_2093_, 3, v_errorMsg_2082_);
v___x_2094_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1___redArg(v_parserCache_2088_, v_key_2060_, v___x_2093_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 1, v___x_2094_);
v___x_2096_ = v___x_2090_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v_tokenCache_2087_);
lean_ctor_set(v_reuseFailAlloc_2100_, 1, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
lean_object* v___x_2098_; 
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 3, v___x_2096_);
v___x_2098_ = v___x_2085_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v_stxStack_2079_);
lean_ctor_set(v_reuseFailAlloc_2099_, 1, v_lhsPrec_2080_);
lean_ctor_set(v_reuseFailAlloc_2099_, 2, v_pos_2081_);
lean_ctor_set(v_reuseFailAlloc_2099_, 3, v___x_2096_);
lean_ctor_set(v_reuseFailAlloc_2099_, 4, v_errorMsg_2082_);
lean_ctor_set(v_reuseFailAlloc_2099_, 5, v_recoveredErrors_2083_);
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
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0(lean_object* v_00_u03b2_2108_, lean_object* v_m_2109_, lean_object* v_a_2110_){
_start:
{
lean_object* v___x_2111_; 
v___x_2111_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___redArg(v_m_2109_, v_a_2110_);
return v___x_2111_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0___boxed(lean_object* v_00_u03b2_2112_, lean_object* v_m_2113_, lean_object* v_a_2114_){
_start:
{
lean_object* v_res_2115_; 
v_res_2115_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0(v_00_u03b2_2112_, v_m_2113_, v_a_2114_);
lean_dec_ref(v_a_2114_);
lean_dec_ref(v_m_2113_);
return v_res_2115_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1(lean_object* v_00_u03b2_2116_, lean_object* v_m_2117_, lean_object* v_a_2118_, lean_object* v_b_2119_){
_start:
{
lean_object* v___x_2120_; 
v___x_2120_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1___redArg(v_m_2117_, v_a_2118_, v_b_2119_);
return v___x_2120_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0(lean_object* v_00_u03b2_2121_, lean_object* v_a_2122_, lean_object* v_x_2123_){
_start:
{
lean_object* v___x_2124_; 
v___x_2124_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___redArg(v_a_2122_, v_x_2123_);
return v___x_2124_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2125_, lean_object* v_a_2126_, lean_object* v_x_2127_){
_start:
{
lean_object* v_res_2128_; 
v_res_2128_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Parser_withCacheFn_spec__0_spec__0(v_00_u03b2_2125_, v_a_2126_, v_x_2127_);
lean_dec(v_x_2127_);
lean_dec_ref(v_a_2126_);
return v_res_2128_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2(lean_object* v_00_u03b2_2129_, lean_object* v_a_2130_, lean_object* v_x_2131_){
_start:
{
uint8_t v___x_2132_; 
v___x_2132_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___redArg(v_a_2130_, v_x_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2133_, lean_object* v_a_2134_, lean_object* v_x_2135_){
_start:
{
uint8_t v_res_2136_; lean_object* v_r_2137_; 
v_res_2136_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__2(v_00_u03b2_2133_, v_a_2134_, v_x_2135_);
lean_dec(v_x_2135_);
lean_dec_ref(v_a_2134_);
v_r_2137_ = lean_box(v_res_2136_);
return v_r_2137_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3(lean_object* v_00_u03b2_2138_, lean_object* v_data_2139_){
_start:
{
lean_object* v___x_2140_; 
v___x_2140_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3___redArg(v_data_2139_);
return v___x_2140_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4(lean_object* v_00_u03b2_2141_, lean_object* v_a_2142_, lean_object* v_b_2143_, lean_object* v_x_2144_){
_start:
{
lean_object* v___x_2145_; 
v___x_2145_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__4___redArg(v_a_2142_, v_b_2143_, v_x_2144_);
return v___x_2145_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2146_, lean_object* v_i_2147_, lean_object* v_source_2148_, lean_object* v_target_2149_){
_start:
{
lean_object* v___x_2150_; 
v___x_2150_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4___redArg(v_i_2147_, v_source_2148_, v_target_2149_);
return v___x_2150_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_2151_, lean_object* v_x_2152_, lean_object* v_x_2153_){
_start:
{
lean_object* v___x_2154_; 
v___x_2154_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Parser_withCacheFn_spec__1_spec__3_spec__4_spec__5___redArg(v_x_2152_, v_x_2153_);
return v___x_2154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withCache(lean_object* v_parserName_2155_, lean_object* v_p_2156_){
_start:
{
lean_object* v_info_2157_; lean_object* v_fn_2158_; lean_object* v___x_2160_; uint8_t v_isShared_2161_; uint8_t v_isSharedCheck_2166_; 
v_info_2157_ = lean_ctor_get(v_p_2156_, 0);
v_fn_2158_ = lean_ctor_get(v_p_2156_, 1);
v_isSharedCheck_2166_ = !lean_is_exclusive(v_p_2156_);
if (v_isSharedCheck_2166_ == 0)
{
v___x_2160_ = v_p_2156_;
v_isShared_2161_ = v_isSharedCheck_2166_;
goto v_resetjp_2159_;
}
else
{
lean_inc(v_fn_2158_);
lean_inc(v_info_2157_);
lean_dec(v_p_2156_);
v___x_2160_ = lean_box(0);
v_isShared_2161_ = v_isSharedCheck_2166_;
goto v_resetjp_2159_;
}
v_resetjp_2159_:
{
lean_object* v___x_2162_; lean_object* v___x_2164_; 
v___x_2162_ = lean_alloc_closure((void*)(l_Lean_Parser_withCacheFn), 4, 2);
lean_closure_set(v___x_2162_, 0, v_parserName_2155_);
lean_closure_set(v___x_2162_, 1, v_fn_2158_);
if (v_isShared_2161_ == 0)
{
lean_ctor_set(v___x_2160_, 1, v___x_2162_);
v___x_2164_ = v___x_2160_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v_info_2157_);
lean_ctor_set(v_reuseFailAlloc_2165_, 1, v___x_2162_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1(){
_start:
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
v___x_2174_ = ((lean_object*)(l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__1));
v___x_2175_ = ((lean_object*)(l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___closed__2));
v___x_2176_ = l_Lean_addBuiltinDocString(v___x_2174_, v___x_2175_);
return v___x_2176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1___boxed(lean_object* v_a_2177_){
_start:
{
lean_object* v_res_2178_; 
v_res_2178_ = l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1();
return v_res_2178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserFn_run(lean_object* v_p_2186_, lean_object* v_ictx_2187_, lean_object* v_pmctx_2188_, lean_object* v_tokens_2189_, lean_object* v_s_2190_){
_start:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2191_ = ((lean_object*)(l_Lean_Parser_ParserFn_run___closed__1));
v___x_2192_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2192_, 0, v_ictx_2187_);
lean_ctor_set(v___x_2192_, 1, v_pmctx_2188_);
lean_ctor_set(v___x_2192_, 2, v___x_2191_);
lean_ctor_set(v___x_2192_, 3, v_tokens_2189_);
v___x_2193_ = lean_apply_2(v_p_2186_, v___x_2192_, v_s_2190_);
return v___x_2193_;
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
res = l___private_Lean_Parser_Types_0__Lean_Parser_withCache___regBuiltin_Lean_Parser_withCache_docString__1();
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
