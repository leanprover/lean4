// Lean compiler output
// Module: Lean.Meta.Sym.Simp.CongrInfo
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.FunInfo import Lean.Util.CollectLooseBVars import Init.Omega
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Meta_instBEqCongrArgKind_beq(uint8_t, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getCongrSimpKinds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkCongrSimpCore_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getForallBody(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_getForallArity(lean_object*);
lean_object* l_Lean_Expr_looseBVarMask(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrTheoremInfo(lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0(uint8_t, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__0_value;
static const lean_string_object l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fixedPrefix "};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "interlaced "};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "congrTheorem "};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq(lean_object* v_argKinds_1_, lean_object* v_pre_2_, lean_object* v_i_3_){
_start:
{
lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_4_ = lean_array_get_size(v_argKinds_1_);
v___x_5_ = lean_nat_dec_lt(v_i_3_, v___x_4_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; 
lean_dec(v_i_3_);
v___x_6_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6_, 0, v_pre_2_);
return v___x_6_;
}
else
{
lean_object* v___x_7_; uint8_t v___x_8_; 
v___x_7_ = lean_array_fget_borrowed(v_argKinds_1_, v_i_3_);
v___x_8_ = lean_unbox(v___x_7_);
if (v___x_8_ == 2)
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_unsigned_to_nat(1u);
v___x_10_ = lean_nat_add(v_i_3_, v___x_9_);
lean_dec(v_i_3_);
v_i_3_ = v___x_10_;
goto _start;
}
else
{
lean_object* v___x_12_; 
lean_dec(v_i_3_);
lean_dec(v_pre_2_);
v___x_12_ = lean_box(0);
return v___x_12_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq___boxed(lean_object* v_argKinds_13_, lean_object* v_pre_14_, lean_object* v_i_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq(v_argKinds_13_, v_pre_14_, v_i_15_);
lean_dec_ref(v_argKinds_13_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go(lean_object* v_argKinds_17_, lean_object* v_i_18_){
_start:
{
lean_object* v___x_19_; uint8_t v___x_20_; 
v___x_19_ = lean_array_get_size(v_argKinds_17_);
v___x_20_ = lean_nat_dec_lt(v_i_18_, v___x_19_);
if (v___x_20_ == 0)
{
lean_object* v___x_21_; 
lean_dec(v_i_18_);
v___x_21_ = lean_box(0);
return v___x_21_;
}
else
{
lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_22_ = lean_array_fget_borrowed(v_argKinds_17_, v_i_18_);
v___x_23_ = lean_unbox(v___x_22_);
switch(v___x_23_)
{
case 0:
{
lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_24_ = lean_unsigned_to_nat(1u);
v___x_25_ = lean_nat_add(v_i_18_, v___x_24_);
lean_dec(v_i_18_);
v_i_18_ = v___x_25_;
goto _start;
}
case 2:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_unsigned_to_nat(1u);
v___x_28_ = lean_nat_add(v_i_18_, v___x_27_);
v___x_29_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq(v_argKinds_17_, v_i_18_, v___x_28_);
return v___x_29_;
}
default: 
{
lean_object* v___x_30_; 
lean_dec(v_i_18_);
v___x_30_ = lean_box(0);
return v___x_30_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go___boxed(lean_object* v_argKinds_31_, lean_object* v_i_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go(v_argKinds_31_, v_i_32_);
lean_dec_ref(v_argKinds_31_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f(lean_object* v_argKinds_34_){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = lean_unsigned_to_nat(0u);
v___x_36_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go(v_argKinds_34_, v___x_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f___boxed(lean_object* v_argKinds_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f(v_argKinds_37_);
lean_dec_ref(v_argKinds_37_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrTheoremInfo(lean_object* v_thm_39_){
_start:
{
lean_object* v_type_40_; lean_object* v___x_41_; lean_object* v_rhs_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v_type_40_ = lean_ctor_get(v_thm_39_, 0);
v___x_41_ = l_Lean_Expr_getForallBody(v_type_40_);
v_rhs_42_ = l_Lean_Expr_appArg_x21(v___x_41_);
lean_dec_ref(v___x_41_);
lean_inc_ref(v_type_40_);
v___x_43_ = l_Lean_Expr_getForallArity(v_type_40_);
v___x_44_ = l_Lean_Expr_looseBVarMask(v_rhs_42_, v___x_43_);
lean_dec(v___x_43_);
lean_dec_ref(v_rhs_42_);
v___x_45_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_45_, 0, v_thm_39_);
lean_ctor_set(v___x_45_, 1, v___x_44_);
return v___x_45_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(lean_object* v_xs_46_, lean_object* v_ys_47_, lean_object* v_x_48_){
_start:
{
lean_object* v_zero_49_; uint8_t v_isZero_50_; 
v_zero_49_ = lean_unsigned_to_nat(0u);
v_isZero_50_ = lean_nat_dec_eq(v_x_48_, v_zero_49_);
if (v_isZero_50_ == 1)
{
lean_dec(v_x_48_);
return v_isZero_50_;
}
else
{
lean_object* v_one_51_; lean_object* v_n_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; uint8_t v___x_56_; uint8_t v___x_57_; 
v_one_51_ = lean_unsigned_to_nat(1u);
v_n_52_ = lean_nat_sub(v_x_48_, v_one_51_);
lean_dec(v_x_48_);
v___x_53_ = lean_array_fget_borrowed(v_xs_46_, v_n_52_);
v___x_54_ = lean_array_fget_borrowed(v_ys_47_, v_n_52_);
v___x_55_ = lean_unbox(v___x_53_);
v___x_56_ = lean_unbox(v___x_54_);
v___x_57_ = l_Lean_Meta_instBEqCongrArgKind_beq(v___x_55_, v___x_56_);
if (v___x_57_ == 0)
{
lean_dec(v_n_52_);
return v___x_57_;
}
else
{
v_x_48_ = v_n_52_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg___boxed(lean_object* v_xs_59_, lean_object* v_ys_60_, lean_object* v_x_61_){
_start:
{
uint8_t v_res_62_; lean_object* v_r_63_; 
v_res_62_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(v_xs_59_, v_ys_60_, v_x_61_);
lean_dec_ref(v_ys_60_);
lean_dec_ref(v_xs_59_);
v_r_63_ = lean_box(v_res_62_);
return v_r_63_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0(uint8_t v___y_64_, uint8_t v_a_65_, lean_object* v_as_66_, size_t v_i_67_, size_t v_stop_68_){
_start:
{
uint8_t v___x_69_; 
v___x_69_ = lean_usize_dec_eq(v_i_67_, v_stop_68_);
if (v___x_69_ == 0)
{
uint8_t v___x_70_; uint8_t v___y_72_; lean_object* v___x_76_; uint8_t v___x_77_; uint8_t v___x_78_; uint8_t v___x_79_; 
v___x_70_ = 1;
v___x_76_ = lean_array_uget_borrowed(v_as_66_, v_i_67_);
v___x_77_ = 0;
v___x_78_ = lean_unbox(v___x_76_);
v___x_79_ = l_Lean_Meta_instBEqCongrArgKind_beq(v___x_78_, v___x_77_);
if (v___x_79_ == 0)
{
v___y_72_ = v___y_64_;
goto v___jp_71_;
}
else
{
v___y_72_ = v_a_65_;
goto v___jp_71_;
}
v___jp_71_:
{
if (v___y_72_ == 0)
{
size_t v___x_73_; size_t v___x_74_; 
v___x_73_ = ((size_t)1ULL);
v___x_74_ = lean_usize_add(v_i_67_, v___x_73_);
v_i_67_ = v___x_74_;
goto _start;
}
else
{
return v___x_70_;
}
}
}
else
{
uint8_t v___x_80_; 
v___x_80_ = 0;
return v___x_80_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0___boxed(lean_object* v___y_81_, lean_object* v_a_82_, lean_object* v_as_83_, lean_object* v_i_84_, lean_object* v_stop_85_){
_start:
{
uint8_t v___y_5161__boxed_86_; uint8_t v_a_5162__boxed_87_; size_t v_i_boxed_88_; size_t v_stop_boxed_89_; uint8_t v_res_90_; lean_object* v_r_91_; 
v___y_5161__boxed_86_ = lean_unbox(v___y_81_);
v_a_5162__boxed_87_ = lean_unbox(v_a_82_);
v_i_boxed_88_ = lean_unbox_usize(v_i_84_);
lean_dec(v_i_84_);
v_stop_boxed_89_ = lean_unbox_usize(v_stop_85_);
lean_dec(v_stop_85_);
v_res_90_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0(v___y_5161__boxed_86_, v_a_5162__boxed_87_, v_as_83_, v_i_boxed_88_, v_stop_boxed_89_);
lean_dec_ref(v_as_83_);
v_r_91_ = lean_box(v_res_90_);
return v_r_91_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1(size_t v_sz_92_, size_t v_i_93_, lean_object* v_bs_94_){
_start:
{
uint8_t v___x_95_; 
v___x_95_ = lean_usize_dec_lt(v_i_93_, v_sz_92_);
if (v___x_95_ == 0)
{
return v_bs_94_;
}
else
{
lean_object* v_v_96_; lean_object* v___x_97_; lean_object* v_bs_x27_98_; uint8_t v___x_99_; uint8_t v___x_100_; uint8_t v___x_101_; size_t v___x_102_; size_t v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v_v_96_ = lean_array_uget(v_bs_94_, v_i_93_);
v___x_97_ = lean_unsigned_to_nat(0u);
v_bs_x27_98_ = lean_array_uset(v_bs_94_, v_i_93_, v___x_97_);
v___x_99_ = 2;
v___x_100_ = lean_unbox(v_v_96_);
lean_dec(v_v_96_);
v___x_101_ = l_Lean_Meta_instBEqCongrArgKind_beq(v___x_100_, v___x_99_);
v___x_102_ = ((size_t)1ULL);
v___x_103_ = lean_usize_add(v_i_93_, v___x_102_);
v___x_104_ = lean_box(v___x_101_);
v___x_105_ = lean_array_uset(v_bs_x27_98_, v_i_93_, v___x_104_);
v_i_93_ = v___x_103_;
v_bs_94_ = v___x_105_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1___boxed(lean_object* v_sz_107_, lean_object* v_i_108_, lean_object* v_bs_109_){
_start:
{
size_t v_sz_boxed_110_; size_t v_i_boxed_111_; lean_object* v_res_112_; 
v_sz_boxed_110_ = lean_unbox_usize(v_sz_107_);
lean_dec(v_sz_107_);
v_i_boxed_111_ = lean_unbox_usize(v_i_108_);
lean_dec(v_i_108_);
v_res_112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1(v_sz_boxed_110_, v_i_boxed_111_, v_bs_109_);
return v_res_112_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2(uint8_t v_a_113_, lean_object* v_as_114_, size_t v_i_115_, size_t v_stop_116_){
_start:
{
uint8_t v___x_117_; 
v___x_117_ = lean_usize_dec_eq(v_i_115_, v_stop_116_);
if (v___x_117_ == 0)
{
uint8_t v___x_118_; uint8_t v___y_120_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_118_ = 1;
v___x_124_ = lean_array_uget_borrowed(v_as_114_, v_i_115_);
v___x_125_ = lean_unbox(v___x_124_);
switch(v___x_125_)
{
case 0:
{
v___y_120_ = v_a_113_;
goto v___jp_119_;
}
case 2:
{
v___y_120_ = v_a_113_;
goto v___jp_119_;
}
default: 
{
return v___x_118_;
}
}
v___jp_119_:
{
if (v___y_120_ == 0)
{
size_t v___x_121_; size_t v___x_122_; 
v___x_121_ = ((size_t)1ULL);
v___x_122_ = lean_usize_add(v_i_115_, v___x_121_);
v_i_115_ = v___x_122_;
goto _start;
}
else
{
return v___x_118_;
}
}
}
else
{
uint8_t v___x_126_; 
v___x_126_ = 0;
return v___x_126_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2___boxed(lean_object* v_a_127_, lean_object* v_as_128_, lean_object* v_i_129_, lean_object* v_stop_130_){
_start:
{
uint8_t v_a_5211__boxed_131_; size_t v_i_boxed_132_; size_t v_stop_boxed_133_; uint8_t v_res_134_; lean_object* v_r_135_; 
v_a_5211__boxed_131_ = lean_unbox(v_a_127_);
v_i_boxed_132_ = lean_unbox_usize(v_i_129_);
lean_dec(v_i_129_);
v_stop_boxed_133_ = lean_unbox_usize(v_stop_130_);
lean_dec(v_stop_130_);
v_res_134_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2(v_a_5211__boxed_131_, v_as_128_, v_i_boxed_132_, v_stop_boxed_133_);
lean_dec_ref(v_as_128_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(lean_object* v_f_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v___x_142_; 
lean_inc_ref(v_f_136_);
v___x_142_ = l_Lean_Meta_isProof(v_f_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
if (lean_ptr_tag(v___x_142_) == 0)
{
lean_object* v_a_143_; lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_267_; 
v_a_143_ = lean_ctor_get(v___x_142_, 0);
v_isSharedCheck_267_ = !lean_is_exclusive(v___x_142_);
if (v_isSharedCheck_267_ == 0)
{
v___x_145_ = v___x_142_;
v_isShared_146_ = v_isSharedCheck_267_;
goto v_resetjp_144_;
}
else
{
lean_inc(v_a_143_);
lean_dec(v___x_142_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_267_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
uint8_t v___x_147_; 
v___x_147_ = lean_unbox(v_a_143_);
if (v___x_147_ == 0)
{
uint8_t v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
lean_del_object(v___x_145_);
v___x_148_ = 1;
v___x_149_ = lean_box(0);
lean_inc_ref(v_f_136_);
v___x_150_ = l_Lean_Meta_getFunInfo(v_f_136_, v___x_149_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
if (lean_ptr_tag(v___x_150_) == 0)
{
lean_object* v_a_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_254_; 
v_a_151_ = lean_ctor_get(v___x_150_, 0);
v_isSharedCheck_254_ = !lean_is_exclusive(v___x_150_);
if (v_isSharedCheck_254_ == 0)
{
v___x_153_ = v___x_150_;
v_isShared_154_ = v_isSharedCheck_254_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_a_151_);
lean_dec(v___x_150_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_254_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_155_; 
lean_inc_ref(v_f_136_);
v___x_155_ = l_Lean_Meta_getCongrSimpKinds(v_f_136_, v_a_151_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
if (lean_ptr_tag(v___x_155_) == 0)
{
lean_object* v_a_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_245_; 
v_a_156_ = lean_ctor_get(v___x_155_, 0);
v_isSharedCheck_245_ = !lean_is_exclusive(v___x_155_);
if (v_isSharedCheck_245_ == 0)
{
v___x_158_ = v___x_155_;
v_isShared_159_ = v_isSharedCheck_245_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_a_156_);
lean_dec(v___x_155_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_245_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___y_166_; lean_object* v___y_167_; lean_object* v___y_168_; lean_object* v___y_169_; lean_object* v___x_193_; lean_object* v___x_194_; uint8_t v___y_196_; uint8_t v___x_215_; 
v___x_193_ = lean_unsigned_to_nat(0u);
v___x_194_ = lean_array_get_size(v_a_156_);
v___x_215_ = lean_nat_dec_lt(v___x_193_, v___x_194_);
if (v___x_215_ == 0)
{
lean_dec(v_a_151_);
lean_dec_ref(v_f_136_);
v___y_196_ = v___x_148_;
goto v___jp_195_;
}
else
{
if (v___x_215_ == 0)
{
lean_dec(v_a_151_);
lean_dec_ref(v_f_136_);
v___y_196_ = v___x_148_;
goto v___jp_195_;
}
else
{
size_t v___x_216_; size_t v___x_217_; uint8_t v___x_218_; uint8_t v___x_219_; 
v___x_216_ = ((size_t)0ULL);
v___x_217_ = lean_usize_of_nat(v___x_194_);
v___x_218_ = lean_unbox(v_a_143_);
v___x_219_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2(v___x_218_, v_a_156_, v___x_216_, v___x_217_);
if (v___x_219_ == 0)
{
lean_dec(v_a_151_);
lean_dec_ref(v_f_136_);
v___y_196_ = v___x_215_;
goto v___jp_195_;
}
else
{
lean_del_object(v___x_158_);
lean_del_object(v___x_153_);
lean_dec(v_a_143_);
if (lean_ptr_tag(v_f_136_) == 4)
{
lean_object* v_declName_220_; lean_object* v_us_221_; lean_object* v___x_222_; 
v_declName_220_ = lean_ctor_get(v_f_136_, 0);
v_us_221_ = lean_ctor_get(v_f_136_, 1);
lean_inc(v_us_221_);
lean_inc(v_declName_220_);
v___x_222_ = l_Lean_Meta_mkCongrSimpForConst_x3f(v_declName_220_, v_us_221_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
if (lean_ptr_tag(v___x_222_) == 0)
{
lean_object* v_a_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_236_; 
v_a_223_ = lean_ctor_get(v___x_222_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_222_);
if (v_isSharedCheck_236_ == 0)
{
v___x_225_ = v___x_222_;
v_isShared_226_ = v_isSharedCheck_236_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_a_223_);
lean_dec(v___x_222_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_236_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
if (lean_obj_tag(v_a_223_) == 1)
{
lean_object* v_val_227_; lean_object* v_argKinds_228_; lean_object* v___x_229_; uint8_t v___x_230_; 
v_val_227_ = lean_ctor_get(v_a_223_, 0);
lean_inc(v_val_227_);
lean_dec_ref_known(v_a_223_, 1);
v_argKinds_228_ = lean_ctor_get(v_val_227_, 2);
v___x_229_ = lean_array_get_size(v_argKinds_228_);
v___x_230_ = lean_nat_dec_eq(v___x_229_, v___x_194_);
if (v___x_230_ == 0)
{
lean_dec(v_val_227_);
lean_del_object(v___x_225_);
v___y_166_ = v_a_137_;
v___y_167_ = v_a_138_;
v___y_168_ = v_a_139_;
v___y_169_ = v_a_140_;
goto v___jp_165_;
}
else
{
uint8_t v___x_231_; 
v___x_231_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(v_argKinds_228_, v_a_156_, v___x_229_);
if (v___x_231_ == 0)
{
lean_dec(v_val_227_);
lean_del_object(v___x_225_);
v___y_166_ = v_a_137_;
v___y_167_ = v_a_138_;
v___y_168_ = v_a_139_;
v___y_169_ = v_a_140_;
goto v___jp_165_;
}
else
{
lean_object* v___x_232_; lean_object* v___x_234_; 
lean_dec_ref_known(v_f_136_, 2);
lean_dec(v_a_156_);
lean_dec(v_a_151_);
v___x_232_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrTheoremInfo(v_val_227_);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 0, v___x_232_);
v___x_234_ = v___x_225_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_232_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
}
else
{
lean_del_object(v___x_225_);
lean_dec(v_a_223_);
v___y_166_ = v_a_137_;
v___y_167_ = v_a_138_;
v___y_168_ = v_a_139_;
v___y_169_ = v_a_140_;
goto v___jp_165_;
}
}
}
else
{
lean_object* v_a_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_244_; 
lean_dec_ref_known(v_f_136_, 2);
lean_dec(v_a_156_);
lean_dec(v_a_151_);
v_a_237_ = lean_ctor_get(v___x_222_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v___x_222_);
if (v_isSharedCheck_244_ == 0)
{
v___x_239_ = v___x_222_;
v_isShared_240_ = v_isSharedCheck_244_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_a_237_);
lean_dec(v___x_222_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_244_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v___x_242_; 
if (v_isShared_240_ == 0)
{
v___x_242_ = v___x_239_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v_a_237_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
}
else
{
v___y_166_ = v_a_137_;
v___y_167_ = v_a_138_;
v___y_168_ = v_a_139_;
v___y_169_ = v_a_140_;
goto v___jp_165_;
}
}
}
}
v___jp_160_:
{
lean_object* v___x_161_; lean_object* v___x_163_; 
v___x_161_ = lean_box(0);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 0, v___x_161_);
v___x_163_ = v___x_158_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_161_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
v___jp_165_:
{
lean_object* v___x_170_; 
v___x_170_ = l_Lean_Meta_mkCongrSimpCore_x3f(v_f_136_, v_a_151_, v_a_156_, v___x_148_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
if (lean_ptr_tag(v___x_170_) == 0)
{
lean_object* v_a_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_184_; 
v_a_171_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_184_ == 0)
{
v___x_173_ = v___x_170_;
v_isShared_174_ = v_isSharedCheck_184_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_a_171_);
lean_dec(v___x_170_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_184_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
if (lean_obj_tag(v_a_171_) == 1)
{
lean_object* v_val_175_; lean_object* v___x_176_; lean_object* v___x_178_; 
v_val_175_ = lean_ctor_get(v_a_171_, 0);
lean_inc(v_val_175_);
lean_dec_ref_known(v_a_171_, 1);
v___x_176_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrTheoremInfo(v_val_175_);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_176_);
v___x_178_ = v___x_173_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v___x_176_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
else
{
lean_object* v___x_180_; lean_object* v___x_182_; 
lean_dec(v_a_171_);
v___x_180_ = lean_box(0);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_180_);
v___x_182_ = v___x_173_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_180_);
v___x_182_ = v_reuseFailAlloc_183_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
return v___x_182_;
}
}
}
}
else
{
lean_object* v_a_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_192_; 
v_a_185_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_192_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_192_ == 0)
{
v___x_187_ = v___x_170_;
v_isShared_188_ = v_isSharedCheck_192_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_a_185_);
lean_dec(v___x_170_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_192_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_190_; 
if (v_isShared_188_ == 0)
{
v___x_190_ = v___x_187_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_a_185_);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
return v___x_190_;
}
}
}
}
v___jp_195_:
{
uint8_t v___x_197_; 
v___x_197_ = lean_nat_dec_lt(v___x_193_, v___x_194_);
if (v___x_197_ == 0)
{
lean_dec(v_a_156_);
lean_del_object(v___x_153_);
lean_dec(v_a_143_);
goto v___jp_160_;
}
else
{
if (v___x_197_ == 0)
{
lean_dec(v_a_156_);
lean_del_object(v___x_153_);
lean_dec(v_a_143_);
goto v___jp_160_;
}
else
{
size_t v___x_198_; size_t v___x_199_; uint8_t v___x_200_; uint8_t v___x_201_; 
v___x_198_ = ((size_t)0ULL);
v___x_199_ = lean_usize_of_nat(v___x_194_);
v___x_200_ = lean_unbox(v_a_143_);
lean_dec(v_a_143_);
v___x_201_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0(v___y_196_, v___x_200_, v_a_156_, v___x_198_, v___x_199_);
if (v___x_201_ == 0)
{
lean_dec(v_a_156_);
lean_del_object(v___x_153_);
goto v___jp_160_;
}
else
{
lean_object* v___x_202_; 
lean_del_object(v___x_158_);
v___x_202_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f(v_a_156_);
if (lean_obj_tag(v___x_202_) == 1)
{
lean_object* v_val_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_207_; 
lean_dec(v_a_156_);
v_val_203_ = lean_ctor_get(v___x_202_, 0);
lean_inc(v_val_203_);
lean_dec_ref_known(v___x_202_, 1);
v___x_204_ = lean_nat_sub(v___x_194_, v_val_203_);
v___x_205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_205_, 0, v_val_203_);
lean_ctor_set(v___x_205_, 1, v___x_204_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v___x_205_);
v___x_207_ = v___x_153_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_205_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
return v___x_207_;
}
}
else
{
size_t v_sz_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_213_; 
lean_dec(v___x_202_);
v_sz_209_ = lean_array_size(v_a_156_);
v___x_210_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1(v_sz_209_, v___x_198_, v_a_156_);
v___x_211_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_211_, 0, v___x_210_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v___x_211_);
v___x_213_ = v___x_153_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_211_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
}
}
}
}
}
else
{
lean_object* v_a_246_; lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_253_; 
lean_del_object(v___x_153_);
lean_dec(v_a_151_);
lean_dec(v_a_143_);
lean_dec_ref(v_f_136_);
v_a_246_ = lean_ctor_get(v___x_155_, 0);
v_isSharedCheck_253_ = !lean_is_exclusive(v___x_155_);
if (v_isSharedCheck_253_ == 0)
{
v___x_248_ = v___x_155_;
v_isShared_249_ = v_isSharedCheck_253_;
goto v_resetjp_247_;
}
else
{
lean_inc(v_a_246_);
lean_dec(v___x_155_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_253_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
lean_object* v___x_251_; 
if (v_isShared_249_ == 0)
{
v___x_251_ = v___x_248_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_a_246_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
}
}
}
else
{
lean_object* v_a_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_262_; 
lean_dec(v_a_143_);
lean_dec_ref(v_f_136_);
v_a_255_ = lean_ctor_get(v___x_150_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_150_);
if (v_isSharedCheck_262_ == 0)
{
v___x_257_ = v___x_150_;
v_isShared_258_ = v_isSharedCheck_262_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_a_255_);
lean_dec(v___x_150_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_262_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_260_; 
if (v_isShared_258_ == 0)
{
v___x_260_ = v___x_257_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v_a_255_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
}
else
{
lean_object* v___x_263_; lean_object* v___x_265_; 
lean_dec(v_a_143_);
lean_dec_ref(v_f_136_);
v___x_263_ = lean_box(0);
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 0, v___x_263_);
v___x_265_ = v___x_145_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v___x_263_);
v___x_265_ = v_reuseFailAlloc_266_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
return v___x_265_;
}
}
}
}
else
{
lean_object* v_a_268_; lean_object* v___x_270_; uint8_t v_isShared_271_; uint8_t v_isSharedCheck_275_; 
lean_dec_ref(v_f_136_);
v_a_268_ = lean_ctor_get(v___x_142_, 0);
v_isSharedCheck_275_ = !lean_is_exclusive(v___x_142_);
if (v_isSharedCheck_275_ == 0)
{
v___x_270_ = v___x_142_;
v_isShared_271_ = v_isSharedCheck_275_;
goto v_resetjp_269_;
}
else
{
lean_inc(v_a_268_);
lean_dec(v___x_142_);
v___x_270_ = lean_box(0);
v_isShared_271_ = v_isSharedCheck_275_;
goto v_resetjp_269_;
}
v_resetjp_269_:
{
lean_object* v___x_273_; 
if (v_isShared_271_ == 0)
{
v___x_273_ = v___x_270_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v_a_268_);
v___x_273_ = v_reuseFailAlloc_274_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
return v___x_273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg___boxed(lean_object* v_f_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_){
_start:
{
lean_object* v_res_282_; 
v_res_282_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(v_f_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_);
lean_dec(v_a_280_);
lean_dec_ref(v_a_279_);
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo(lean_object* v_f_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(v_f_283_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___boxed(lean_object* v_f_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
lean_object* v_res_300_; 
v_res_300_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo(v_f_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_);
lean_dec(v_a_298_);
lean_dec_ref(v_a_297_);
lean_dec(v_a_296_);
lean_dec_ref(v_a_295_);
lean_dec(v_a_294_);
lean_dec_ref(v_a_293_);
return v_res_300_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3(lean_object* v_xs_301_, lean_object* v_ys_302_, lean_object* v_hsz_303_, lean_object* v_x_304_, lean_object* v_x_305_){
_start:
{
uint8_t v___x_306_; 
v___x_306_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(v_xs_301_, v_ys_302_, v_x_304_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___boxed(lean_object* v_xs_307_, lean_object* v_ys_308_, lean_object* v_hsz_309_, lean_object* v_x_310_, lean_object* v_x_311_){
_start:
{
uint8_t v_res_312_; lean_object* v_r_313_; 
v_res_312_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3(v_xs_307_, v_ys_308_, v_hsz_309_, v_x_310_, v_x_311_);
lean_dec_ref(v_ys_308_);
lean_dec_ref(v_xs_307_);
v_r_313_ = lean_box(v_res_312_);
return v_r_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_314_, lean_object* v_x_315_, lean_object* v_x_316_, lean_object* v_x_317_){
_start:
{
lean_object* v_ks_318_; lean_object* v_vs_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_345_; 
v_ks_318_ = lean_ctor_get(v_x_314_, 0);
v_vs_319_ = lean_ctor_get(v_x_314_, 1);
v_isSharedCheck_345_ = !lean_is_exclusive(v_x_314_);
if (v_isSharedCheck_345_ == 0)
{
v___x_321_ = v_x_314_;
v_isShared_322_ = v_isSharedCheck_345_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_vs_319_);
lean_inc(v_ks_318_);
lean_dec(v_x_314_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_345_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_323_ = lean_array_get_size(v_ks_318_);
v___x_324_ = lean_nat_dec_lt(v_x_315_, v___x_323_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_328_; 
lean_dec(v_x_315_);
v___x_325_ = lean_array_push(v_ks_318_, v_x_316_);
v___x_326_ = lean_array_push(v_vs_319_, v_x_317_);
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 1, v___x_326_);
lean_ctor_set(v___x_321_, 0, v___x_325_);
v___x_328_ = v___x_321_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v___x_326_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
else
{
lean_object* v_k_x27_330_; size_t v___x_331_; size_t v___x_332_; uint8_t v___x_333_; 
v_k_x27_330_ = lean_array_fget_borrowed(v_ks_318_, v_x_315_);
v___x_331_ = lean_ptr_addr(v_x_316_);
v___x_332_ = lean_ptr_addr(v_k_x27_330_);
v___x_333_ = lean_usize_dec_eq(v___x_331_, v___x_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_335_; 
if (v_isShared_322_ == 0)
{
v___x_335_ = v___x_321_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_ks_318_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_vs_319_);
v___x_335_ = v_reuseFailAlloc_339_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_336_ = lean_unsigned_to_nat(1u);
v___x_337_ = lean_nat_add(v_x_315_, v___x_336_);
lean_dec(v_x_315_);
v_x_314_ = v___x_335_;
v_x_315_ = v___x_337_;
goto _start;
}
}
else
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_340_ = lean_array_fset(v_ks_318_, v_x_315_, v_x_316_);
v___x_341_ = lean_array_fset(v_vs_319_, v_x_315_, v_x_317_);
lean_dec(v_x_315_);
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 1, v___x_341_);
lean_ctor_set(v___x_321_, 0, v___x_340_);
v___x_343_ = v___x_321_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_344_, 1, v___x_341_);
v___x_343_ = v_reuseFailAlloc_344_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
return v___x_343_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4___redArg(lean_object* v_n_346_, lean_object* v_k_347_, lean_object* v_v_348_){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_349_ = lean_unsigned_to_nat(0u);
v___x_350_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5___redArg(v_n_346_, v___x_349_, v_k_347_, v_v_348_);
return v___x_350_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_351_; 
v___x_351_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(lean_object* v_x_352_, size_t v_x_353_, size_t v_x_354_, lean_object* v_x_355_, lean_object* v_x_356_){
_start:
{
if (lean_ptr_tag(v_x_352_) == 0)
{
lean_object* v_es_357_; size_t v___x_358_; size_t v___x_359_; lean_object* v_j_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v_es_357_ = lean_ctor_get(v_x_352_, 0);
v___x_358_ = ((size_t)31ULL);
v___x_359_ = lean_usize_land(v_x_353_, v___x_358_);
v_j_360_ = lean_usize_to_nat(v___x_359_);
v___x_361_ = lean_array_get_size(v_es_357_);
v___x_362_ = lean_nat_dec_lt(v_j_360_, v___x_361_);
if (v___x_362_ == 0)
{
lean_dec(v_j_360_);
lean_dec(v_x_356_);
lean_dec_ref(v_x_355_);
return v_x_352_;
}
else
{
lean_object* v___x_364_; uint8_t v_isShared_365_; uint8_t v_isSharedCheck_404_; 
lean_inc_ref(v_es_357_);
v_isSharedCheck_404_ = !lean_is_exclusive(v_x_352_);
if (v_isSharedCheck_404_ == 0)
{
lean_object* v_unused_405_; 
v_unused_405_ = lean_ctor_get(v_x_352_, 0);
lean_dec(v_unused_405_);
v___x_364_ = v_x_352_;
v_isShared_365_ = v_isSharedCheck_404_;
goto v_resetjp_363_;
}
else
{
lean_dec(v_x_352_);
v___x_364_ = lean_box(0);
v_isShared_365_ = v_isSharedCheck_404_;
goto v_resetjp_363_;
}
v_resetjp_363_:
{
lean_object* v_xs_366_; lean_object* v_v_367_; lean_object* v___x_368_; lean_object* v_xs_x27_369_; lean_object* v___y_371_; 
v_xs_366_ = lean_ensure_exclusive_array(v_es_357_);
v_v_367_ = lean_array_fget_borrowed(v_xs_366_, v_j_360_);
v___x_368_ = lean_box(0);
v_xs_x27_369_ = lean_array_fset_exclusive_no_dec(v_xs_366_, v_j_360_, v___x_368_);
switch(lean_obj_tag(v_v_367_))
{
case 0:
{
lean_object* v_key_376_; lean_object* v_val_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_389_; 
v_key_376_ = lean_ctor_get(v_v_367_, 0);
v_val_377_ = lean_ctor_get(v_v_367_, 1);
v_isSharedCheck_389_ = !lean_is_exclusive(v_v_367_);
if (v_isSharedCheck_389_ == 0)
{
v___x_379_ = v_v_367_;
v_isShared_380_ = v_isSharedCheck_389_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_val_377_);
lean_inc(v_key_376_);
lean_dec(v_v_367_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_389_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
size_t v___x_381_; size_t v___x_382_; uint8_t v___x_383_; 
v___x_381_ = lean_ptr_addr(v_x_355_);
v___x_382_ = lean_ptr_addr(v_key_376_);
v___x_383_ = lean_usize_dec_eq(v___x_381_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___x_385_; 
lean_del_object(v___x_379_);
v___x_384_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_376_, v_val_377_, v_x_355_, v_x_356_);
v___x_385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
v___y_371_ = v___x_385_;
goto v___jp_370_;
}
else
{
lean_object* v___x_387_; 
lean_dec(v_val_377_);
lean_dec(v_key_376_);
if (v_isShared_380_ == 0)
{
lean_ctor_set(v___x_379_, 1, v_x_356_);
lean_ctor_set(v___x_379_, 0, v_x_355_);
v___x_387_ = v___x_379_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v_x_355_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_x_356_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
v___y_371_ = v___x_387_;
goto v___jp_370_;
}
}
}
}
case 1:
{
lean_object* v_node_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_402_; 
v_node_390_ = lean_ctor_get(v_v_367_, 0);
v_isSharedCheck_402_ = !lean_is_exclusive(v_v_367_);
if (v_isSharedCheck_402_ == 0)
{
v___x_392_ = v_v_367_;
v_isShared_393_ = v_isSharedCheck_402_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_node_390_);
lean_dec(v_v_367_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_402_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
size_t v___x_394_; size_t v___x_395_; size_t v___x_396_; size_t v___x_397_; lean_object* v___x_398_; lean_object* v___x_400_; 
v___x_394_ = ((size_t)5ULL);
v___x_395_ = lean_usize_shift_right(v_x_353_, v___x_394_);
v___x_396_ = ((size_t)1ULL);
v___x_397_ = lean_usize_add(v_x_354_, v___x_396_);
v___x_398_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_node_390_, v___x_395_, v___x_397_, v_x_355_, v_x_356_);
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 0, v___x_398_);
v___x_400_ = v___x_392_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v___x_398_);
v___x_400_ = v_reuseFailAlloc_401_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
v___y_371_ = v___x_400_;
goto v___jp_370_;
}
}
}
case 2:
{
lean_object* v___x_403_; 
v___x_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_403_, 0, v_x_355_);
lean_ctor_set(v___x_403_, 1, v_x_356_);
v___y_371_ = v___x_403_;
goto v___jp_370_;
}
default: LEAN_UNREACHABLE();
}
v___jp_370_:
{
lean_object* v___x_372_; lean_object* v___x_374_; 
v___x_372_ = lean_array_fset(v_xs_x27_369_, v_j_360_, v___y_371_);
lean_dec(v_j_360_);
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 0, v___x_372_);
v___x_374_ = v___x_364_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_372_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
}
}
else
{
lean_object* v_ks_406_; lean_object* v_vs_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_425_; 
v_ks_406_ = lean_ctor_get(v_x_352_, 0);
v_vs_407_ = lean_ctor_get(v_x_352_, 1);
v_isSharedCheck_425_ = !lean_is_exclusive(v_x_352_);
if (v_isSharedCheck_425_ == 0)
{
v___x_409_ = v_x_352_;
v_isShared_410_ = v_isSharedCheck_425_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_vs_407_);
lean_inc(v_ks_406_);
lean_dec(v_x_352_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_425_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v___x_412_; 
if (v_isShared_410_ == 0)
{
v___x_412_ = v___x_409_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v_ks_406_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_vs_407_);
v___x_412_ = v_reuseFailAlloc_424_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
lean_object* v_newNode_413_; size_t v___x_414_; uint8_t v___x_415_; 
v_newNode_413_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4___redArg(v___x_412_, v_x_355_, v_x_356_);
v___x_414_ = ((size_t)7ULL);
v___x_415_ = lean_usize_dec_le(v___x_414_, v_x_354_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_416_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_413_);
v___x_417_ = lean_unsigned_to_nat(4u);
v___x_418_ = lean_nat_dec_lt(v___x_416_, v___x_417_);
lean_dec(v___x_416_);
if (v___x_418_ == 0)
{
lean_object* v_ks_419_; lean_object* v_vs_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v_ks_419_ = lean_ctor_get(v_newNode_413_, 0);
lean_inc_ref(v_ks_419_);
v_vs_420_ = lean_ctor_get(v_newNode_413_, 1);
lean_inc_ref(v_vs_420_);
lean_dec_ref(v_newNode_413_);
v___x_421_ = lean_unsigned_to_nat(0u);
v___x_422_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0);
v___x_423_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(v_x_354_, v_ks_419_, v_vs_420_, v___x_421_, v___x_422_);
lean_dec_ref(v_vs_420_);
lean_dec_ref(v_ks_419_);
return v___x_423_;
}
else
{
return v_newNode_413_;
}
}
else
{
return v_newNode_413_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(size_t v_depth_426_, lean_object* v_keys_427_, lean_object* v_vals_428_, lean_object* v_i_429_, lean_object* v_entries_430_){
_start:
{
lean_object* v___x_431_; uint8_t v___x_432_; 
v___x_431_ = lean_array_get_size(v_keys_427_);
v___x_432_ = lean_nat_dec_lt(v_i_429_, v___x_431_);
if (v___x_432_ == 0)
{
lean_dec(v_i_429_);
return v_entries_430_;
}
else
{
lean_object* v_k_433_; lean_object* v_v_434_; size_t v___x_435_; size_t v___x_436_; size_t v___x_437_; uint64_t v___x_438_; size_t v_h_439_; size_t v___x_440_; lean_object* v___x_441_; size_t v___x_442_; size_t v___x_443_; size_t v___x_444_; size_t v_h_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v_k_433_ = lean_array_fget_borrowed(v_keys_427_, v_i_429_);
v_v_434_ = lean_array_fget_borrowed(v_vals_428_, v_i_429_);
v___x_435_ = lean_ptr_addr(v_k_433_);
v___x_436_ = ((size_t)3ULL);
v___x_437_ = lean_usize_shift_right(v___x_435_, v___x_436_);
v___x_438_ = lean_usize_to_uint64(v___x_437_);
v_h_439_ = lean_uint64_to_usize(v___x_438_);
v___x_440_ = ((size_t)5ULL);
v___x_441_ = lean_unsigned_to_nat(1u);
v___x_442_ = ((size_t)1ULL);
v___x_443_ = lean_usize_sub(v_depth_426_, v___x_442_);
v___x_444_ = lean_usize_mul(v___x_440_, v___x_443_);
v_h_445_ = lean_usize_shift_right(v_h_439_, v___x_444_);
v___x_446_ = lean_nat_add(v_i_429_, v___x_441_);
lean_dec(v_i_429_);
lean_inc(v_v_434_);
lean_inc(v_k_433_);
v___x_447_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_entries_430_, v_h_445_, v_depth_426_, v_k_433_, v_v_434_);
v_i_429_ = v___x_446_;
v_entries_430_ = v___x_447_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_449_, lean_object* v_keys_450_, lean_object* v_vals_451_, lean_object* v_i_452_, lean_object* v_entries_453_){
_start:
{
size_t v_depth_boxed_454_; lean_object* v_res_455_; 
v_depth_boxed_454_ = lean_unbox_usize(v_depth_449_);
lean_dec(v_depth_449_);
v_res_455_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(v_depth_boxed_454_, v_keys_450_, v_vals_451_, v_i_452_, v_entries_453_);
lean_dec_ref(v_vals_451_);
lean_dec_ref(v_keys_450_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___boxed(lean_object* v_x_456_, lean_object* v_x_457_, lean_object* v_x_458_, lean_object* v_x_459_, lean_object* v_x_460_){
_start:
{
size_t v_x_2312__boxed_461_; size_t v_x_2313__boxed_462_; lean_object* v_res_463_; 
v_x_2312__boxed_461_ = lean_unbox_usize(v_x_457_);
lean_dec(v_x_457_);
v_x_2313__boxed_462_ = lean_unbox_usize(v_x_458_);
lean_dec(v_x_458_);
v_res_463_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_x_456_, v_x_2312__boxed_461_, v_x_2313__boxed_462_, v_x_459_, v_x_460_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1___redArg(lean_object* v_x_464_, lean_object* v_x_465_, lean_object* v_x_466_){
_start:
{
size_t v___x_467_; size_t v___x_468_; size_t v___x_469_; uint64_t v___x_470_; size_t v___x_471_; size_t v___x_472_; lean_object* v___x_473_; 
v___x_467_ = lean_ptr_addr(v_x_465_);
v___x_468_ = ((size_t)3ULL);
v___x_469_ = lean_usize_shift_right(v___x_467_, v___x_468_);
v___x_470_ = lean_usize_to_uint64(v___x_469_);
v___x_471_ = lean_uint64_to_usize(v___x_470_);
v___x_472_ = ((size_t)1ULL);
v___x_473_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_x_464_, v___x_471_, v___x_472_, v_x_465_, v_x_466_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_474_, lean_object* v_vals_475_, lean_object* v_k_476_, lean_object* v_miss_477_, size_t v_i_478_){
_start:
{
size_t v___x_479_; uint8_t v___x_480_; 
v___x_479_ = lean_array_size(v_keys_474_);
v___x_480_ = lean_usize_dec_lt(v_i_478_, v___x_479_);
if (v___x_480_ == 0)
{
lean_inc(v_miss_477_);
return v_miss_477_;
}
else
{
lean_object* v_key_481_; size_t v___x_482_; size_t v___x_483_; uint8_t v___x_484_; 
v_key_481_ = lean_array_uget_borrowed(v_keys_474_, v_i_478_);
v___x_482_ = lean_ptr_addr(v_k_476_);
v___x_483_ = lean_ptr_addr(v_key_481_);
v___x_484_ = lean_usize_dec_eq(v___x_482_, v___x_483_);
if (v___x_484_ == 0)
{
size_t v___x_485_; size_t v___x_486_; 
v___x_485_ = ((size_t)1ULL);
v___x_486_ = lean_usize_add(v_i_478_, v___x_485_);
v_i_478_ = v___x_486_;
goto _start;
}
else
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = lean_array_uget_borrowed(v_vals_475_, v_i_478_);
lean_inc(v___x_488_);
v___x_489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_489_, 0, v___x_488_);
return v___x_489_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_490_, lean_object* v_vals_491_, lean_object* v_k_492_, lean_object* v_miss_493_, lean_object* v_i_494_){
_start:
{
size_t v_i_boxed_495_; lean_object* v_res_496_; 
v_i_boxed_495_ = lean_unbox_usize(v_i_494_);
lean_dec(v_i_494_);
v_res_496_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(v_keys_490_, v_vals_491_, v_k_492_, v_miss_493_, v_i_boxed_495_);
lean_dec(v_miss_493_);
lean_dec_ref(v_k_492_);
lean_dec_ref(v_vals_491_);
lean_dec_ref(v_keys_490_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(lean_object* v_x_497_, size_t v_x_498_, lean_object* v_x_499_){
_start:
{
if (lean_ptr_tag(v_x_497_) == 0)
{
lean_object* v_es_500_; lean_object* v___x_501_; size_t v___x_502_; size_t v___x_503_; lean_object* v_j_504_; lean_object* v___x_505_; 
v_es_500_ = lean_ctor_get(v_x_497_, 0);
v___x_501_ = lean_box(2);
v___x_502_ = ((size_t)31ULL);
v___x_503_ = lean_usize_land(v_x_498_, v___x_502_);
v_j_504_ = lean_usize_to_nat(v___x_503_);
v___x_505_ = lean_array_get_borrowed(v___x_501_, v_es_500_, v_j_504_);
lean_dec(v_j_504_);
switch(lean_obj_tag(v___x_505_))
{
case 0:
{
lean_object* v_key_506_; lean_object* v_val_507_; size_t v___x_508_; size_t v___x_509_; uint8_t v___x_510_; 
v_key_506_ = lean_ctor_get(v___x_505_, 0);
v_val_507_ = lean_ctor_get(v___x_505_, 1);
v___x_508_ = lean_ptr_addr(v_x_499_);
v___x_509_ = lean_ptr_addr(v_key_506_);
v___x_510_ = lean_usize_dec_eq(v___x_508_, v___x_509_);
if (v___x_510_ == 0)
{
lean_object* v___x_511_; 
v___x_511_ = lean_box(0);
return v___x_511_;
}
else
{
lean_object* v___x_512_; 
lean_inc(v_val_507_);
v___x_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_512_, 0, v_val_507_);
return v___x_512_;
}
}
case 1:
{
lean_object* v_node_513_; size_t v___x_514_; size_t v___x_515_; 
v_node_513_ = lean_ctor_get(v___x_505_, 0);
v___x_514_ = ((size_t)5ULL);
v___x_515_ = lean_usize_shift_right(v_x_498_, v___x_514_);
v_x_497_ = v_node_513_;
v_x_498_ = v___x_515_;
goto _start;
}
case 2:
{
lean_object* v___x_517_; 
v___x_517_ = lean_box(0);
return v___x_517_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_518_; lean_object* v_vs_519_; lean_object* v___x_520_; size_t v_i_521_; lean_object* v___x_522_; 
v_ks_518_ = lean_ctor_get(v_x_497_, 0);
v_vs_519_ = lean_ctor_get(v_x_497_, 1);
v___x_520_ = lean_box(0);
v_i_521_ = ((size_t)0ULL);
v___x_522_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(v_ks_518_, v_vs_519_, v_x_499_, v___x_520_, v_i_521_);
return v___x_522_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg___boxed(lean_object* v_x_523_, lean_object* v_x_524_, lean_object* v_x_525_){
_start:
{
size_t v_x_2513__boxed_526_; lean_object* v_res_527_; 
v_x_2513__boxed_526_ = lean_unbox_usize(v_x_524_);
lean_dec(v_x_524_);
v_res_527_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(v_x_523_, v_x_2513__boxed_526_, v_x_525_);
lean_dec_ref(v_x_525_);
lean_dec_ref(v_x_523_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(lean_object* v_x_528_, lean_object* v_x_529_){
_start:
{
size_t v___x_530_; size_t v___x_531_; size_t v___x_532_; uint64_t v___x_533_; size_t v___x_534_; lean_object* v___x_535_; 
v___x_530_ = lean_ptr_addr(v_x_529_);
v___x_531_ = ((size_t)3ULL);
v___x_532_ = lean_usize_shift_right(v___x_530_, v___x_531_);
v___x_533_ = lean_usize_to_uint64(v___x_532_);
v___x_534_ = lean_uint64_to_usize(v___x_533_);
v___x_535_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(v_x_528_, v___x_534_, v_x_529_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg___boxed(lean_object* v_x_536_, lean_object* v_x_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(v_x_536_, v_x_537_);
lean_dec_ref(v_x_537_);
lean_dec_ref(v_x_536_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___redArg(lean_object* v_f_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v___x_546_; lean_object* v_congrInfo_547_; lean_object* v___x_548_; 
v___x_546_ = lean_st_ref_get(v_a_540_);
v_congrInfo_547_ = lean_ctor_get(v___x_546_, 7);
lean_inc_ref(v_congrInfo_547_);
lean_dec(v___x_546_);
v___x_548_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(v_congrInfo_547_, v_f_539_);
lean_dec_ref(v_congrInfo_547_);
if (lean_obj_tag(v___x_548_) == 1)
{
lean_object* v_val_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_556_; 
lean_dec_ref(v_f_539_);
v_val_549_ = lean_ctor_get(v___x_548_, 0);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_548_);
if (v_isSharedCheck_556_ == 0)
{
v___x_551_ = v___x_548_;
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_val_549_);
lean_dec(v___x_548_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_554_; 
if (v_isShared_552_ == 0)
{
lean_ctor_set_tag(v___x_551_, 0);
v___x_554_ = v___x_551_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_val_549_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
return v___x_554_;
}
}
}
else
{
lean_object* v___x_557_; 
lean_dec(v___x_548_);
lean_inc_ref(v_f_539_);
v___x_557_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(v_f_539_, v_a_541_, v_a_542_, v_a_543_, v_a_544_);
if (lean_ptr_tag(v___x_557_) == 0)
{
lean_object* v_a_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_589_; 
v_a_558_ = lean_ctor_get(v___x_557_, 0);
v_isSharedCheck_589_ = !lean_is_exclusive(v___x_557_);
if (v_isSharedCheck_589_ == 0)
{
v___x_560_ = v___x_557_;
v_isShared_561_ = v_isSharedCheck_589_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_a_558_);
lean_dec(v___x_557_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_589_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v___x_562_; lean_object* v_share_563_; lean_object* v_maxFVar_564_; lean_object* v_proofInstInfo_565_; lean_object* v_proofInstInfoFVar_566_; lean_object* v_letValue_567_; lean_object* v_inferType_568_; lean_object* v_getLevel_569_; lean_object* v_congrInfo_570_; lean_object* v_defEqI_571_; lean_object* v_extensions_572_; lean_object* v_issues_573_; lean_object* v_canon_574_; lean_object* v_instanceOverrides_575_; uint8_t v_debug_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_588_; 
v___x_562_ = lean_st_ref_take(v_a_540_);
v_share_563_ = lean_ctor_get(v___x_562_, 0);
v_maxFVar_564_ = lean_ctor_get(v___x_562_, 1);
v_proofInstInfo_565_ = lean_ctor_get(v___x_562_, 2);
v_proofInstInfoFVar_566_ = lean_ctor_get(v___x_562_, 3);
v_letValue_567_ = lean_ctor_get(v___x_562_, 4);
v_inferType_568_ = lean_ctor_get(v___x_562_, 5);
v_getLevel_569_ = lean_ctor_get(v___x_562_, 6);
v_congrInfo_570_ = lean_ctor_get(v___x_562_, 7);
v_defEqI_571_ = lean_ctor_get(v___x_562_, 8);
v_extensions_572_ = lean_ctor_get(v___x_562_, 9);
v_issues_573_ = lean_ctor_get(v___x_562_, 10);
v_canon_574_ = lean_ctor_get(v___x_562_, 11);
v_instanceOverrides_575_ = lean_ctor_get(v___x_562_, 12);
v_debug_576_ = lean_ctor_get_uint8(v___x_562_, sizeof(void*)*13);
v_isSharedCheck_588_ = !lean_is_exclusive(v___x_562_);
if (v_isSharedCheck_588_ == 0)
{
v___x_578_ = v___x_562_;
v_isShared_579_ = v_isSharedCheck_588_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_instanceOverrides_575_);
lean_inc(v_canon_574_);
lean_inc(v_issues_573_);
lean_inc(v_extensions_572_);
lean_inc(v_defEqI_571_);
lean_inc(v_congrInfo_570_);
lean_inc(v_getLevel_569_);
lean_inc(v_inferType_568_);
lean_inc(v_letValue_567_);
lean_inc(v_proofInstInfoFVar_566_);
lean_inc(v_proofInstInfo_565_);
lean_inc(v_maxFVar_564_);
lean_inc(v_share_563_);
lean_dec(v___x_562_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_588_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_580_; lean_object* v___x_582_; 
lean_inc(v_a_558_);
v___x_580_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1___redArg(v_congrInfo_570_, v_f_539_, v_a_558_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 7, v___x_580_);
v___x_582_ = v___x_578_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_share_563_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_maxFVar_564_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v_proofInstInfo_565_);
lean_ctor_set(v_reuseFailAlloc_587_, 3, v_proofInstInfoFVar_566_);
lean_ctor_set(v_reuseFailAlloc_587_, 4, v_letValue_567_);
lean_ctor_set(v_reuseFailAlloc_587_, 5, v_inferType_568_);
lean_ctor_set(v_reuseFailAlloc_587_, 6, v_getLevel_569_);
lean_ctor_set(v_reuseFailAlloc_587_, 7, v___x_580_);
lean_ctor_set(v_reuseFailAlloc_587_, 8, v_defEqI_571_);
lean_ctor_set(v_reuseFailAlloc_587_, 9, v_extensions_572_);
lean_ctor_set(v_reuseFailAlloc_587_, 10, v_issues_573_);
lean_ctor_set(v_reuseFailAlloc_587_, 11, v_canon_574_);
lean_ctor_set(v_reuseFailAlloc_587_, 12, v_instanceOverrides_575_);
lean_ctor_set_uint8(v_reuseFailAlloc_587_, sizeof(void*)*13, v_debug_576_);
v___x_582_ = v_reuseFailAlloc_587_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_583_; lean_object* v___x_585_; 
v___x_583_ = lean_st_ref_put(v_a_540_, v___x_582_);
if (v_isShared_561_ == 0)
{
v___x_585_ = v___x_560_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_a_558_);
v___x_585_ = v_reuseFailAlloc_586_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
return v___x_585_;
}
}
}
}
}
else
{
lean_dec_ref(v_f_539_);
return v___x_557_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___redArg___boxed(lean_object* v_f_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l_Lean_Meta_Sym_getCongrInfo___redArg(v_f_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
lean_dec(v_a_595_);
lean_dec_ref(v_a_594_);
lean_dec(v_a_593_);
lean_dec_ref(v_a_592_);
lean_dec(v_a_591_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo(lean_object* v_f_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l_Lean_Meta_Sym_getCongrInfo___redArg(v_f_598_, v_a_600_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___boxed(lean_object* v_f_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l_Lean_Meta_Sym_getCongrInfo(v_f_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_, v_a_612_, v_a_613_);
lean_dec(v_a_613_);
lean_dec_ref(v_a_612_);
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec(v_a_609_);
lean_dec_ref(v_a_608_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0(lean_object* v_00_u03b2_616_, lean_object* v_x_617_, lean_object* v_x_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(v_x_617_, v_x_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___boxed(lean_object* v_00_u03b2_620_, lean_object* v_x_621_, lean_object* v_x_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0(v_00_u03b2_620_, v_x_621_, v_x_622_);
lean_dec_ref(v_x_622_);
lean_dec_ref(v_x_621_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1(lean_object* v_00_u03b2_624_, lean_object* v_x_625_, lean_object* v_x_626_, lean_object* v_x_627_){
_start:
{
lean_object* v___x_628_; 
v___x_628_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1___redArg(v_x_625_, v_x_626_, v_x_627_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0(lean_object* v_00_u03b2_629_, lean_object* v_x_630_, size_t v_x_631_, lean_object* v_x_632_){
_start:
{
lean_object* v___x_633_; 
v___x_633_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(v_x_630_, v_x_631_, v_x_632_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___boxed(lean_object* v_00_u03b2_634_, lean_object* v_x_635_, lean_object* v_x_636_, lean_object* v_x_637_){
_start:
{
size_t v_x_2665__boxed_638_; lean_object* v_res_639_; 
v_x_2665__boxed_638_ = lean_unbox_usize(v_x_636_);
lean_dec(v_x_636_);
v_res_639_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0(v_00_u03b2_634_, v_x_635_, v_x_2665__boxed_638_, v_x_637_);
lean_dec_ref(v_x_637_);
lean_dec_ref(v_x_635_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2(lean_object* v_00_u03b2_640_, lean_object* v_x_641_, size_t v_x_642_, size_t v_x_643_, lean_object* v_x_644_, lean_object* v_x_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_x_641_, v_x_642_, v_x_643_, v_x_644_, v_x_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___boxed(lean_object* v_00_u03b2_647_, lean_object* v_x_648_, lean_object* v_x_649_, lean_object* v_x_650_, lean_object* v_x_651_, lean_object* v_x_652_){
_start:
{
size_t v_x_2676__boxed_653_; size_t v_x_2677__boxed_654_; lean_object* v_res_655_; 
v_x_2676__boxed_653_ = lean_unbox_usize(v_x_649_);
lean_dec(v_x_649_);
v_x_2677__boxed_654_ = lean_unbox_usize(v_x_650_);
lean_dec(v_x_650_);
v_res_655_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2(v_00_u03b2_647_, v_x_648_, v_x_2676__boxed_653_, v_x_2677__boxed_654_, v_x_651_, v_x_652_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_656_, lean_object* v_keys_657_, lean_object* v_vals_658_, lean_object* v_heq_659_, lean_object* v_k_660_, lean_object* v_miss_661_, size_t v_i_662_){
_start:
{
lean_object* v___x_663_; 
v___x_663_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(v_keys_657_, v_vals_658_, v_k_660_, v_miss_661_, v_i_662_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_664_, lean_object* v_keys_665_, lean_object* v_vals_666_, lean_object* v_heq_667_, lean_object* v_k_668_, lean_object* v_miss_669_, lean_object* v_i_670_){
_start:
{
size_t v_i_boxed_671_; lean_object* v_res_672_; 
v_i_boxed_671_ = lean_unbox_usize(v_i_670_);
lean_dec(v_i_670_);
v_res_672_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1(v_00_u03b2_664_, v_keys_665_, v_vals_666_, v_heq_667_, v_k_668_, v_miss_669_, v_i_boxed_671_);
lean_dec(v_miss_669_);
lean_dec_ref(v_k_668_);
lean_dec_ref(v_vals_666_);
lean_dec_ref(v_keys_665_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_673_, lean_object* v_n_674_, lean_object* v_k_675_, lean_object* v_v_676_){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4___redArg(v_n_674_, v_k_675_, v_v_676_);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_678_, size_t v_depth_679_, lean_object* v_keys_680_, lean_object* v_vals_681_, lean_object* v_heq_682_, lean_object* v_i_683_, lean_object* v_entries_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(v_depth_679_, v_keys_680_, v_vals_681_, v_i_683_, v_entries_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_686_, lean_object* v_depth_687_, lean_object* v_keys_688_, lean_object* v_vals_689_, lean_object* v_heq_690_, lean_object* v_i_691_, lean_object* v_entries_692_){
_start:
{
size_t v_depth_boxed_693_; lean_object* v_res_694_; 
v_depth_boxed_693_ = lean_unbox_usize(v_depth_687_);
lean_dec(v_depth_687_);
v_res_694_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5(v_00_u03b2_686_, v_depth_boxed_693_, v_keys_688_, v_vals_689_, v_heq_690_, v_i_691_, v_entries_692_);
lean_dec_ref(v_vals_689_);
lean_dec_ref(v_keys_688_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_695_, lean_object* v_x_696_, lean_object* v_x_697_, lean_object* v_x_698_, lean_object* v_x_699_){
_start:
{
lean_object* v___x_700_; 
v___x_700_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5___redArg(v_x_696_, v_x_697_, v_x_698_, v_x_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0(lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
if (!lean_is_scalar(v_a_703_))
{
lean_object* v_head_706_; lean_object* v_tail_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_722_; 
v_head_706_ = lean_ctor_get(v_a_703_, 0);
v_tail_707_ = lean_ctor_get(v_a_703_, 1);
v_isSharedCheck_722_ = !lean_is_exclusive(v_a_703_);
if (v_isSharedCheck_722_ == 0)
{
v___x_709_ = v_a_703_;
v_isShared_710_ = v_isSharedCheck_722_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_tail_707_);
lean_inc(v_head_706_);
lean_dec(v_a_703_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_722_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___y_712_; uint8_t v___x_719_; 
v___x_719_ = lean_unbox(v_head_706_);
lean_dec(v_head_706_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; 
v___x_720_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__0));
v___y_712_ = v___x_720_;
goto v___jp_711_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__1));
v___y_712_ = v___x_721_;
goto v___jp_711_;
}
v___jp_711_:
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_716_; 
lean_inc_ref(v___y_712_);
v___x_713_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_713_, 0, v___y_712_);
v___x_714_ = l_Lean_MessageData_ofFormat(v___x_713_);
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 1, v_a_704_);
lean_ctor_set(v___x_709_, 0, v___x_714_);
v___x_716_ = v___x_709_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v___x_714_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v_a_704_);
v___x_716_ = v_reuseFailAlloc_718_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
v_a_703_ = v_tail_707_;
v_a_704_ = v___x_716_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_705_; 
v___x_705_ = l_List_reverse___redArg(v_a_704_);
return v___x_705_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2(void){
_start:
{
lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_726_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__1));
v___x_727_ = l_Lean_MessageData_ofFormat(v___x_726_);
return v___x_727_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4(void){
_start:
{
lean_object* v___x_729_; lean_object* v___x_730_; 
v___x_729_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__3));
v___x_730_ = l_Lean_stringToMessageData(v___x_729_);
return v___x_730_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6(void){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__5));
v___x_733_ = l_Lean_stringToMessageData(v___x_732_);
return v___x_733_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__7));
v___x_736_ = l_Lean_stringToMessageData(v___x_735_);
return v___x_736_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__9));
v___x_739_ = l_Lean_stringToMessageData(v___x_738_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData(lean_object* v_x_740_){
_start:
{
switch(lean_obj_tag(v_x_740_))
{
case 0:
{
lean_object* v___x_741_; 
v___x_741_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2);
return v___x_741_;
}
case 1:
{
lean_object* v_prefixSize_742_; lean_object* v_suffixSize_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_760_; 
v_prefixSize_742_ = lean_ctor_get(v_x_740_, 0);
v_suffixSize_743_ = lean_ctor_get(v_x_740_, 1);
v_isSharedCheck_760_ = !lean_is_exclusive(v_x_740_);
if (v_isSharedCheck_760_ == 0)
{
v___x_745_ = v_x_740_;
v_isShared_746_ = v_isSharedCheck_760_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_suffixSize_743_);
lean_inc(v_prefixSize_742_);
lean_dec(v_x_740_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_760_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_752_; 
v___x_747_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4);
v___x_748_ = l_Nat_reprFast(v_prefixSize_742_);
lean_dec(v_prefixSize_742_);
v___x_749_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
v___x_750_ = l_Lean_MessageData_ofFormat(v___x_749_);
if (v_isShared_746_ == 0)
{
lean_ctor_set_tag(v___x_745_, 7);
lean_ctor_set(v___x_745_, 1, v___x_750_);
lean_ctor_set(v___x_745_, 0, v___x_747_);
v___x_752_ = v___x_745_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v___x_750_);
v___x_752_ = v_reuseFailAlloc_759_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_753_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6);
v___x_754_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_752_);
lean_ctor_set(v___x_754_, 1, v___x_753_);
v___x_755_ = l_Nat_reprFast(v_suffixSize_743_);
lean_dec(v_suffixSize_743_);
v___x_756_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
v___x_757_ = l_Lean_MessageData_ofFormat(v___x_756_);
v___x_758_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_754_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
return v___x_758_;
}
}
}
case 2:
{
lean_object* v_rewritable_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v_rewritable_761_ = lean_ctor_get(v_x_740_, 0);
lean_inc_ref(v_rewritable_761_);
lean_dec_ref_known(v_x_740_, 1);
v___x_762_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8);
v___x_763_ = lean_array_to_list(v_rewritable_761_);
v___x_764_ = lean_box(0);
v___x_765_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0(v___x_763_, v___x_764_);
v___x_766_ = l_Lean_MessageData_ofList(v___x_765_);
v___x_767_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_767_, 0, v___x_762_);
lean_ctor_set(v___x_767_, 1, v___x_766_);
return v___x_767_;
}
case 3:
{
lean_object* v_thm_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_778_; 
v_thm_768_ = lean_ctor_get(v_x_740_, 0);
v_isSharedCheck_778_ = !lean_is_exclusive(v_x_740_);
if (v_isSharedCheck_778_ == 0)
{
lean_object* v_unused_779_; 
v_unused_779_ = lean_ctor_get(v_x_740_, 1);
lean_dec(v_unused_779_);
v___x_770_ = v_x_740_;
v_isShared_771_ = v_isSharedCheck_778_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_thm_768_);
lean_dec(v_x_740_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_778_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v_proof_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_776_; 
v_proof_772_ = lean_ctor_get(v_thm_768_, 1);
lean_inc_ref(v_proof_772_);
lean_dec_ref(v_thm_768_);
v___x_773_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10);
v___x_774_ = l_Lean_MessageData_ofExpr(v_proof_772_);
if (v_isShared_771_ == 0)
{
lean_ctor_set_tag(v___x_770_, 7);
lean_ctor_set(v___x_770_, 1, v___x_774_);
lean_ctor_set(v___x_770_, 0, v___x_773_);
v___x_776_ = v___x_770_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v___x_774_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectLooseBVars(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_CongrInfo(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectLooseBVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_CongrInfo(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectLooseBVars(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_CongrInfo(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectLooseBVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_CongrInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_CongrInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_CongrInfo(builtin);
}
#ifdef __cplusplus
}
#endif
