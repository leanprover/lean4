// Lean compiler output
// Module: Lean.Data.PersistentHashMap
// Imports: public import Init.Data.Array.BasicAux public import Init.Data.UInt.Basic public import Init.Control.Except public import Init.Data.Array.Basic import Init.Data.String.Defs import Init.Data.ToString.Macro import Init.Data.Array.Lemmas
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
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Array_mapM_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_finIdxOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorIdx___impl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_entry_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_entry_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ref_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ref_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_null_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_null_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedEntry___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedEntry___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedEntry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorIdx___impl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_entries_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_entries_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_collision_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_collision_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_Node_isEmpty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_isEmpty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_PersistentHashMap_instInhabitedNode___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PersistentHashMap_instInhabitedNode___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_instInhabitedNode___redArg___closed__0_value;
static const lean_ctor_object l_Lean_PersistentHashMap_instInhabitedNode___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PersistentHashMap_instInhabitedNode___redArg___closed__0_value)}};
static const lean_object* l_Lean_PersistentHashMap_instInhabitedNode___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_instInhabitedNode___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedNode___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedNode___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_instInhabitedNode___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_instInhabitedNode___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedNode(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_PersistentHashMap_shift;
LEAN_EXPORT size_t l_Lean_PersistentHashMap_branching;
LEAN_EXPORT size_t l_Lean_PersistentHashMap_maxDepth;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_maxCollisions;
static lean_once_cell_t l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabited(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabited___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_mkEmptyEntries___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntries(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_PersistentHashMap_mul2Shift(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mul2Shift___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_PersistentHashMap_div2Shift(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_div2Shift___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_PersistentHashMap_mod2Shift(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mod2Shift___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkCollisionNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___redArg(lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_findAtAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_findAtAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_findAtAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_findAtAux___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_findAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_findAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_findAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_findAux___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instGetElemOptionTrue(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_PersistentHashMap_find_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Data.PersistentHashMap"};
static const lean_object* l_Lean_PersistentHashMap_find_x21___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_find_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_PersistentHashMap_find_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.PersistentHashMap.find!"};
static const lean_object* l_Lean_PersistentHashMap_find_x21___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_find_x21___redArg___closed__1_value;
static const lean_string_object l_Lean_PersistentHashMap_find_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "key is not in the map"};
static const lean_object* l_Lean_PersistentHashMap_find_x21___redArg___closed__2 = (const lean_object*)&l_Lean_PersistentHashMap_find_x21___redArg___closed__2_value;
static lean_once_cell_t l_Lean_PersistentHashMap_find_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_find_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_findEntryAtAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_findEntryAtAux___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_findEntryAtAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_findEntryAtAux___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_findEntryAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_findEntryAux___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_findEntryAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_findEntryAux___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_findKeyDAtAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_findKeyDAtAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_findKeyDAtAux___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_findKeyDAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_findKeyDAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_findKeyDAux___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg(lean_object*, lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_containsAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_containsAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_containsAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_containsAux___redArg___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryEntries___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryEntries___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryNode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_foldl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__0_value;
static const lean_closure_object l_Lean_PersistentHashMap_foldl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__1_value;
static const lean_closure_object l_Lean_PersistentHashMap_foldl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__2 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__2_value;
static const lean_closure_object l_Lean_PersistentHashMap_foldl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__3 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__3_value;
static const lean_closure_object l_Lean_PersistentHashMap_foldl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__4 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__4_value;
static const lean_closure_object l_Lean_PersistentHashMap_foldl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__5 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__5_value;
static const lean_closure_object l_Lean_PersistentHashMap_foldl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__6 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__6_value;
static const lean_ctor_object l_Lean_PersistentHashMap_foldl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__0_value),((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__1_value)}};
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__7 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__7_value;
static const lean_ctor_object l_Lean_PersistentHashMap_foldl___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__7_value),((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__2_value),((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__3_value),((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__4_value),((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__5_value)}};
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__8 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__8_value;
static const lean_ctor_object l_Lean_PersistentHashMap_foldl___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__8_value),((lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__6_value)}};
static const lean_object* l_Lean_PersistentHashMap_foldl___redArg___closed__9 = (const lean_object*)&l_Lean_PersistentHashMap_foldl___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_forIn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_forIn___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_forIn___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_forIn___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toList___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toArray___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___redArg___closed__0_value;
static const lean_array_object l_Lean_PersistentHashMap_toArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PersistentHashMap_toArray___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_collectStats___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_collectStats___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_collectStats(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_collectStats___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_PersistentHashMap_stats___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_PersistentHashMap_stats___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_stats___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_stats___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_stats___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_stats(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_stats___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_PersistentHashMap_Stats_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "{ nodes := "};
static const lean_object* l_Lean_PersistentHashMap_Stats_toString___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_Stats_toString___closed__0_value;
static const lean_string_object l_Lean_PersistentHashMap_Stats_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ", null := "};
static const lean_object* l_Lean_PersistentHashMap_Stats_toString___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_Stats_toString___closed__1_value;
static const lean_string_object l_Lean_PersistentHashMap_Stats_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = ", collisions := "};
static const lean_object* l_Lean_PersistentHashMap_Stats_toString___closed__2 = (const lean_object*)&l_Lean_PersistentHashMap_Stats_toString___closed__2_value;
static const lean_string_object l_Lean_PersistentHashMap_Stats_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ", depth := "};
static const lean_object* l_Lean_PersistentHashMap_Stats_toString___closed__3 = (const lean_object*)&l_Lean_PersistentHashMap_Stats_toString___closed__3_value;
static const lean_string_object l_Lean_PersistentHashMap_Stats_toString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lean_PersistentHashMap_Stats_toString___closed__4 = (const lean_object*)&l_Lean_PersistentHashMap_Stats_toString___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Stats_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Stats_toString___boxed(lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_instToStringStats___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_Stats_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_instToStringStats___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_instToStringStats___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_PersistentHashMap_instToStringStats = (const lean_object*)&l_Lean_PersistentHashMap_instToStringStats___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_PersistentHashMap_Entry_ctorIdx___impl___redArg(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorIdx___impl(lean_object* v_00_u03b1_5_, lean_object* v_00_u03b2_6_, lean_object* v_00_u03c3_7_, lean_object* v_x_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = lean_obj_tag_nat(v_x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorIdx___impl___boxed(lean_object* v_00_u03b1_10_, lean_object* v_00_u03b2_11_, lean_object* v_00_u03c3_12_, lean_object* v_x_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Lean_PersistentHashMap_Entry_ctorIdx___impl(v_00_u03b1_10_, v_00_u03b2_11_, v_00_u03c3_12_, v_x_13_);
lean_dec(v_x_13_);
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorElim___redArg(lean_object* v_t_15_, lean_object* v_k_16_){
_start:
{
switch(lean_obj_tag(v_t_15_))
{
case 0:
{
lean_object* v_key_17_; lean_object* v_val_18_; lean_object* v___x_19_; 
v_key_17_ = lean_ctor_get(v_t_15_, 0);
lean_inc(v_key_17_);
v_val_18_ = lean_ctor_get(v_t_15_, 1);
lean_inc(v_val_18_);
lean_dec_ref_known(v_t_15_, 2);
v___x_19_ = lean_apply_2(v_k_16_, v_key_17_, v_val_18_);
return v___x_19_;
}
case 1:
{
lean_object* v_node_20_; lean_object* v___x_21_; 
v_node_20_ = lean_ctor_get(v_t_15_, 0);
lean_inc(v_node_20_);
lean_dec_ref_known(v_t_15_, 1);
v___x_21_ = lean_apply_1(v_k_16_, v_node_20_);
return v___x_21_;
}
case 2:
{
return v_k_16_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorElim(lean_object* v_00_u03b1_22_, lean_object* v_00_u03b2_23_, lean_object* v_00_u03c3_24_, lean_object* v_motive_25_, lean_object* v_ctorIdx_26_, lean_object* v_t_27_, lean_object* v_h_28_, lean_object* v_k_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = l_Lean_PersistentHashMap_Entry_ctorElim___redArg(v_t_27_, v_k_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ctorElim___boxed(lean_object* v_00_u03b1_31_, lean_object* v_00_u03b2_32_, lean_object* v_00_u03c3_33_, lean_object* v_motive_34_, lean_object* v_ctorIdx_35_, lean_object* v_t_36_, lean_object* v_h_37_, lean_object* v_k_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lean_PersistentHashMap_Entry_ctorElim(v_00_u03b1_31_, v_00_u03b2_32_, v_00_u03c3_33_, v_motive_34_, v_ctorIdx_35_, v_t_36_, v_h_37_, v_k_38_);
lean_dec(v_ctorIdx_35_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_entry_elim___redArg(lean_object* v_t_40_, lean_object* v_entry_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lean_PersistentHashMap_Entry_ctorElim___redArg(v_t_40_, v_entry_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_entry_elim(lean_object* v_00_u03b1_43_, lean_object* v_00_u03b2_44_, lean_object* v_00_u03c3_45_, lean_object* v_motive_46_, lean_object* v_t_47_, lean_object* v_h_48_, lean_object* v_entry_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_PersistentHashMap_Entry_ctorElim___redArg(v_t_47_, v_entry_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ref_elim___redArg(lean_object* v_t_51_, lean_object* v_ref_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Lean_PersistentHashMap_Entry_ctorElim___redArg(v_t_51_, v_ref_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_ref_elim(lean_object* v_00_u03b1_54_, lean_object* v_00_u03b2_55_, lean_object* v_00_u03c3_56_, lean_object* v_motive_57_, lean_object* v_t_58_, lean_object* v_h_59_, lean_object* v_ref_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lean_PersistentHashMap_Entry_ctorElim___redArg(v_t_58_, v_ref_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_null_elim___redArg(lean_object* v_t_62_, lean_object* v_null_63_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = l_Lean_PersistentHashMap_Entry_ctorElim___redArg(v_t_62_, v_null_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Entry_null_elim(lean_object* v_00_u03b1_65_, lean_object* v_00_u03b2_66_, lean_object* v_00_u03c3_67_, lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_null_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l_Lean_PersistentHashMap_Entry_ctorElim___redArg(v_t_69_, v_null_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedEntry___redArg(){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lean_box(2);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedEntry___redArg___boxed(lean_object* v___dummy_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Lean_PersistentHashMap_instInhabitedEntry___redArg();
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedEntry(lean_object* v_00_u03b1_77_, lean_object* v_00_u03b2_78_, lean_object* v_00_u03c3_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = lean_box(2);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorIdx___impl___redArg(lean_object* v_x_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = lean_obj_tag_nat(v_x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorIdx___impl___redArg___boxed(lean_object* v_x_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Lean_PersistentHashMap_Node_ctorIdx___impl___redArg(v_x_83_);
lean_dec_ref(v_x_83_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorIdx___impl(lean_object* v_00_u03b1_85_, lean_object* v_00_u03b2_86_, lean_object* v_x_87_){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = lean_obj_tag_nat(v_x_87_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorIdx___impl___boxed(lean_object* v_00_u03b1_89_, lean_object* v_00_u03b2_90_, lean_object* v_x_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l_Lean_PersistentHashMap_Node_ctorIdx___impl(v_00_u03b1_89_, v_00_u03b2_90_, v_x_91_);
lean_dec_ref(v_x_91_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorElim___redArg(lean_object* v_t_93_, lean_object* v_k_94_){
_start:
{
if (lean_ptr_tag(v_t_93_) == 0)
{
lean_object* v_es_95_; lean_object* v___x_96_; 
v_es_95_ = lean_ctor_get(v_t_93_, 0);
lean_inc_ref(v_es_95_);
lean_dec_ref_known(v_t_93_, 1);
v___x_96_ = lean_apply_1(v_k_94_, v_es_95_);
return v___x_96_;
}
else
{
lean_object* v_ks_97_; lean_object* v_vs_98_; lean_object* v___x_99_; 
v_ks_97_ = lean_ctor_get(v_t_93_, 0);
lean_inc_ref(v_ks_97_);
v_vs_98_ = lean_ctor_get(v_t_93_, 1);
lean_inc_ref(v_vs_98_);
lean_dec_ref_known(v_t_93_, 2);
v___x_99_ = lean_apply_3(v_k_94_, v_ks_97_, v_vs_98_, lean_box(0));
return v___x_99_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorElim(lean_object* v_00_u03b1_100_, lean_object* v_00_u03b2_101_, lean_object* v_motive__1_102_, lean_object* v_ctorIdx_103_, lean_object* v_t_104_, lean_object* v_h_105_, lean_object* v_k_106_){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = l_Lean_PersistentHashMap_Node_ctorElim___redArg(v_t_104_, v_k_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_ctorElim___boxed(lean_object* v_00_u03b1_108_, lean_object* v_00_u03b2_109_, lean_object* v_motive__1_110_, lean_object* v_ctorIdx_111_, lean_object* v_t_112_, lean_object* v_h_113_, lean_object* v_k_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l_Lean_PersistentHashMap_Node_ctorElim(v_00_u03b1_108_, v_00_u03b2_109_, v_motive__1_110_, v_ctorIdx_111_, v_t_112_, v_h_113_, v_k_114_);
lean_dec(v_ctorIdx_111_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_entries_elim___redArg(lean_object* v_t_116_, lean_object* v_entries_117_){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = l_Lean_PersistentHashMap_Node_ctorElim___redArg(v_t_116_, v_entries_117_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_entries_elim(lean_object* v_00_u03b1_119_, lean_object* v_00_u03b2_120_, lean_object* v_motive__1_121_, lean_object* v_t_122_, lean_object* v_h_123_, lean_object* v_entries_124_){
_start:
{
lean_object* v___x_125_; 
v___x_125_ = l_Lean_PersistentHashMap_Node_ctorElim___redArg(v_t_122_, v_entries_124_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_collision_elim___redArg(lean_object* v_t_126_, lean_object* v_collision_127_){
_start:
{
lean_object* v___x_128_; 
v___x_128_ = l_Lean_PersistentHashMap_Node_ctorElim___redArg(v_t_126_, v_collision_127_);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_collision_elim(lean_object* v_00_u03b1_129_, lean_object* v_00_u03b2_130_, lean_object* v_motive__1_131_, lean_object* v_t_132_, lean_object* v_h_133_, lean_object* v_collision_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Lean_PersistentHashMap_Node_ctorElim___redArg(v_t_132_, v_collision_134_);
return v___x_135_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object* v_x_136_){
_start:
{
if (lean_ptr_tag(v_x_136_) == 0)
{
lean_object* v_es_137_; lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v_es_137_ = lean_ctor_get(v_x_136_, 0);
v___x_138_ = lean_unsigned_to_nat(0u);
v___x_139_ = lean_array_get_size(v_es_137_);
v___x_140_ = lean_nat_dec_lt(v___x_138_, v___x_139_);
if (v___x_140_ == 0)
{
uint8_t v___x_141_; 
v___x_141_ = 1;
return v___x_141_;
}
else
{
if (v___x_140_ == 0)
{
return v___x_140_;
}
else
{
size_t v___x_142_; size_t v___x_143_; uint8_t v___x_144_; 
v___x_142_ = ((size_t)0ULL);
v___x_143_ = lean_usize_of_nat(v___x_139_);
v___x_144_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___redArg(v_es_137_, v___x_142_, v___x_143_);
if (v___x_144_ == 0)
{
return v___x_140_;
}
else
{
uint8_t v___x_145_; 
v___x_145_ = 0;
return v___x_145_;
}
}
}
}
else
{
uint8_t v___x_146_; 
v___x_146_ = 0;
return v___x_146_;
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___redArg(lean_object* v_as_147_, size_t v_i_148_, size_t v_stop_149_){
_start:
{
uint8_t v___x_154_; 
v___x_154_ = lean_usize_dec_eq(v_i_148_, v_stop_149_);
if (v___x_154_ == 0)
{
uint8_t v___x_155_; lean_object* v___x_156_; 
v___x_155_ = 1;
v___x_156_ = lean_array_uget_borrowed(v_as_147_, v_i_148_);
switch(lean_obj_tag(v___x_156_))
{
case 0:
{
return v___x_155_;
}
case 1:
{
lean_object* v_node_157_; uint8_t v___x_158_; 
v_node_157_ = lean_ctor_get(v___x_156_, 0);
v___x_158_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_node_157_);
if (v___x_158_ == 0)
{
return v___x_155_;
}
else
{
goto v___jp_150_;
}
}
case 2:
{
goto v___jp_150_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_159_; 
v___x_159_ = 0;
return v___x_159_;
}
v___jp_150_:
{
size_t v___x_151_; size_t v___x_152_; 
v___x_151_ = ((size_t)1ULL);
v___x_152_ = lean_usize_add(v_i_148_, v___x_151_);
v_i_148_ = v___x_152_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___redArg___boxed(lean_object* v_as_160_, lean_object* v_i_161_, lean_object* v_stop_162_){
_start:
{
size_t v_i_boxed_163_; size_t v_stop_boxed_164_; uint8_t v_res_165_; lean_object* v_r_166_; 
v_i_boxed_163_ = lean_unbox_usize(v_i_161_);
lean_dec(v_i_161_);
v_stop_boxed_164_ = lean_unbox_usize(v_stop_162_);
lean_dec(v_stop_162_);
v_res_165_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___redArg(v_as_160_, v_i_boxed_163_, v_stop_boxed_164_);
lean_dec_ref(v_as_160_);
v_r_166_ = lean_box(v_res_165_);
return v_r_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_isEmpty___redArg___boxed(lean_object* v_x_167_){
_start:
{
uint8_t v_res_168_; lean_object* v_r_169_; 
v_res_168_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_167_);
lean_dec_ref(v_x_167_);
v_r_169_ = lean_box(v_res_168_);
return v_r_169_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_Node_isEmpty(lean_object* v_00_u03b1_170_, lean_object* v_00_u03b2_171_, lean_object* v_x_172_){
_start:
{
uint8_t v___x_173_; 
v___x_173_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Node_isEmpty___boxed(lean_object* v_00_u03b1_174_, lean_object* v_00_u03b2_175_, lean_object* v_x_176_){
_start:
{
uint8_t v_res_177_; lean_object* v_r_178_; 
v_res_177_ = l_Lean_PersistentHashMap_Node_isEmpty(v_00_u03b1_174_, v_00_u03b2_175_, v_x_176_);
lean_dec_ref(v_x_176_);
v_r_178_ = lean_box(v_res_177_);
return v_r_178_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0(lean_object* v_00_u03b1_179_, lean_object* v_00_u03b2_180_, lean_object* v_as_181_, size_t v_i_182_, size_t v_stop_183_){
_start:
{
uint8_t v___x_184_; 
v___x_184_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___redArg(v_as_181_, v_i_182_, v_stop_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0___boxed(lean_object* v_00_u03b1_185_, lean_object* v_00_u03b2_186_, lean_object* v_as_187_, lean_object* v_i_188_, lean_object* v_stop_189_){
_start:
{
size_t v_i_boxed_190_; size_t v_stop_boxed_191_; uint8_t v_res_192_; lean_object* v_r_193_; 
v_i_boxed_190_ = lean_unbox_usize(v_i_188_);
lean_dec(v_i_188_);
v_stop_boxed_191_ = lean_unbox_usize(v_stop_189_);
lean_dec(v_stop_189_);
v_res_192_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentHashMap_Node_isEmpty_spec__0(v_00_u03b1_185_, v_00_u03b2_186_, v_as_187_, v_i_boxed_190_, v_stop_boxed_191_);
lean_dec_ref(v_as_187_);
v_r_193_ = lean_box(v_res_192_);
return v_r_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedNode___redArg(){
_start:
{
lean_object* v___x_199_; 
v___x_199_ = ((lean_object*)(l_Lean_PersistentHashMap_instInhabitedNode___redArg___closed__1));
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedNode___redArg___boxed(lean_object* v___dummy_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = l_Lean_PersistentHashMap_instInhabitedNode___redArg();
return v_res_201_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_instInhabitedNode___closed__0(void){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l_Lean_PersistentHashMap_instInhabitedNode___redArg();
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabitedNode(lean_object* v_00_u03b1_203_, lean_object* v_00_u03b2_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = lean_obj_once(&l_Lean_PersistentHashMap_instInhabitedNode___closed__0, &l_Lean_PersistentHashMap_instInhabitedNode___closed__0_once, _init_l_Lean_PersistentHashMap_instInhabitedNode___closed__0);
return v___x_205_;
}
}
static size_t _init_l_Lean_PersistentHashMap_shift(void){
_start:
{
size_t v___x_206_; 
v___x_206_ = ((size_t)5ULL);
return v___x_206_;
}
}
static size_t _init_l_Lean_PersistentHashMap_branching(void){
_start:
{
size_t v___x_207_; 
v___x_207_ = ((size_t)32ULL);
return v___x_207_;
}
}
static size_t _init_l_Lean_PersistentHashMap_maxDepth(void){
_start:
{
size_t v___x_208_; 
v___x_208_ = ((size_t)7ULL);
return v___x_208_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_maxCollisions(void){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = lean_unsigned_to_nat(4u);
return v___x_209_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg___closed__0(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_210_ = lean_box(2);
v___x_211_ = lean_unsigned_to_nat(32u);
v___x_212_ = lean_mk_array(v___x_211_, v___x_210_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg(){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = lean_obj_once(&l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg___closed__0, &l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg___closed__0);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg___boxed(lean_object* v___dummy_215_){
_start:
{
lean_object* v_res_216_; 
v_res_216_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v_res_216_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0(void){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray(lean_object* v_00_u03b1_218_, lean_object* v_00_u03b2_219_){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = lean_obj_once(&l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0, &l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0_once, _init_l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0);
return v___x_220_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___redArg___closed__0(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_221_ = lean_obj_once(&l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0, &l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0_once, _init_l_Lean_PersistentHashMap_mkEmptyEntriesArray___closed__0);
v___x_222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_222_, 0, v___x_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___redArg(){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___redArg___closed__0, &l_Lean_PersistentHashMap_empty___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___redArg___closed__0);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___redArg___boxed(lean_object* v___dummy_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Lean_PersistentHashMap_empty___redArg();
return v_res_226_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___closed__0(void){
_start:
{
lean_object* v___x_227_; 
v___x_227_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty(lean_object* v_00_u03b1_228_, lean_object* v_00_u03b2_229_, lean_object* v_inst_230_, lean_object* v_inst_231_){
_start:
{
lean_object* v___x_232_; 
v___x_232_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___closed__0, &l_Lean_PersistentHashMap_empty___closed__0_once, _init_l_Lean_PersistentHashMap_empty___closed__0);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___boxed(lean_object* v_00_u03b1_233_, lean_object* v_00_u03b2_234_, lean_object* v_inst_235_, lean_object* v_inst_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Lean_PersistentHashMap_empty(v_00_u03b1_233_, v_00_u03b2_234_, v_inst_235_, v_inst_236_);
lean_dec_ref(v_inst_236_);
lean_dec_ref(v_inst_235_);
return v_res_237_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___redArg(lean_object* v_x_238_){
_start:
{
uint8_t v___x_239_; 
v___x_239_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___redArg___boxed(lean_object* v_x_240_){
_start:
{
uint8_t v_res_241_; lean_object* v_r_242_; 
v_res_241_ = l_Lean_PersistentHashMap_isEmpty___redArg(v_x_240_);
lean_dec_ref(v_x_240_);
v_r_242_ = lean_box(v_res_241_);
return v_r_242_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty(lean_object* v_00_u03b1_243_, lean_object* v_00_u03b2_244_, lean_object* v_x_245_, lean_object* v_x_246_, lean_object* v_x_247_){
_start:
{
uint8_t v___x_248_; 
v___x_248_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_247_);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___boxed(lean_object* v_00_u03b1_249_, lean_object* v_00_u03b2_250_, lean_object* v_x_251_, lean_object* v_x_252_, lean_object* v_x_253_){
_start:
{
uint8_t v_res_254_; lean_object* v_r_255_; 
v_res_254_ = l_Lean_PersistentHashMap_isEmpty(v_00_u03b1_249_, v_00_u03b2_250_, v_x_251_, v_x_252_, v_x_253_);
lean_dec_ref(v_x_253_);
lean_dec_ref(v_x_252_);
lean_dec_ref(v_x_251_);
v_r_255_ = lean_box(v_res_254_);
return v_r_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabited___redArg(){
_start:
{
lean_object* v___x_257_; 
v___x_257_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___redArg___closed__0, &l_Lean_PersistentHashMap_empty___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___redArg___closed__0);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabited___redArg___boxed(lean_object* v___dummy_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v_res_259_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabited(lean_object* v_00_u03b1_261_, lean_object* v_00_u03b2_262_, lean_object* v_inst_263_, lean_object* v_inst_264_){
_start:
{
lean_object* v___x_265_; 
v___x_265_ = lean_obj_once(&l_Lean_PersistentHashMap_instInhabited___closed__0, &l_Lean_PersistentHashMap_instInhabited___closed__0_once, _init_l_Lean_PersistentHashMap_instInhabited___closed__0);
return v___x_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instInhabited___boxed(lean_object* v_00_u03b1_266_, lean_object* v_00_u03b2_267_, lean_object* v_inst_268_, lean_object* v_inst_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Lean_PersistentHashMap_instInhabited(v_00_u03b1_266_, v_00_u03b2_267_, v_inst_268_, v_inst_269_);
lean_dec_ref(v_inst_269_);
lean_dec_ref(v_inst_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg(){
_start:
{
lean_object* v___x_272_; 
v___x_272_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___redArg___closed__0, &l_Lean_PersistentHashMap_empty___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___redArg___closed__0);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg___boxed(lean_object* v___dummy_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v_res_274_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_mkEmptyEntries___closed__0(void){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkEmptyEntries(lean_object* v_00_u03b1_276_, lean_object* v_00_u03b2_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = lean_obj_once(&l_Lean_PersistentHashMap_mkEmptyEntries___closed__0, &l_Lean_PersistentHashMap_mkEmptyEntries___closed__0_once, _init_l_Lean_PersistentHashMap_mkEmptyEntries___closed__0);
return v___x_278_;
}
}
LEAN_EXPORT size_t l_Lean_PersistentHashMap_mul2Shift(size_t v_i_279_, size_t v_shift_280_){
_start:
{
size_t v___x_281_; 
v___x_281_ = lean_usize_shift_left(v_i_279_, v_shift_280_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mul2Shift___boxed(lean_object* v_i_282_, lean_object* v_shift_283_){
_start:
{
size_t v_i_boxed_284_; size_t v_shift_boxed_285_; size_t v_res_286_; lean_object* v_r_287_; 
v_i_boxed_284_ = lean_unbox_usize(v_i_282_);
lean_dec(v_i_282_);
v_shift_boxed_285_ = lean_unbox_usize(v_shift_283_);
lean_dec(v_shift_283_);
v_res_286_ = l_Lean_PersistentHashMap_mul2Shift(v_i_boxed_284_, v_shift_boxed_285_);
v_r_287_ = lean_box_usize(v_res_286_);
return v_r_287_;
}
}
LEAN_EXPORT size_t l_Lean_PersistentHashMap_div2Shift(size_t v_i_288_, size_t v_shift_289_){
_start:
{
size_t v___x_290_; 
v___x_290_ = lean_usize_shift_right(v_i_288_, v_shift_289_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_div2Shift___boxed(lean_object* v_i_291_, lean_object* v_shift_292_){
_start:
{
size_t v_i_boxed_293_; size_t v_shift_boxed_294_; size_t v_res_295_; lean_object* v_r_296_; 
v_i_boxed_293_ = lean_unbox_usize(v_i_291_);
lean_dec(v_i_291_);
v_shift_boxed_294_ = lean_unbox_usize(v_shift_292_);
lean_dec(v_shift_292_);
v_res_295_ = l_Lean_PersistentHashMap_div2Shift(v_i_boxed_293_, v_shift_boxed_294_);
v_r_296_ = lean_box_usize(v_res_295_);
return v_r_296_;
}
}
LEAN_EXPORT size_t l_Lean_PersistentHashMap_mod2Shift(size_t v_i_297_, size_t v_shift_298_){
_start:
{
size_t v___x_299_; size_t v___x_300_; size_t v___x_301_; size_t v___x_302_; 
v___x_299_ = ((size_t)1ULL);
v___x_300_ = lean_usize_shift_left(v___x_299_, v_shift_298_);
v___x_301_ = lean_usize_sub(v___x_300_, v___x_299_);
v___x_302_ = lean_usize_land(v_i_297_, v___x_301_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mod2Shift___boxed(lean_object* v_i_303_, lean_object* v_shift_304_){
_start:
{
size_t v_i_boxed_305_; size_t v_shift_boxed_306_; size_t v_res_307_; lean_object* v_r_308_; 
v_i_boxed_305_ = lean_unbox_usize(v_i_303_);
lean_dec(v_i_303_);
v_shift_boxed_306_ = lean_unbox_usize(v_shift_304_);
lean_dec(v_shift_304_);
v_res_307_ = l_Lean_PersistentHashMap_mod2Shift(v_i_boxed_305_, v_shift_boxed_306_);
v_r_308_ = lean_box_usize(v_res_307_);
return v_r_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___redArg(lean_object* v_inst_309_, lean_object* v_x_310_, lean_object* v_x_311_, lean_object* v_x_312_, lean_object* v_x_313_){
_start:
{
lean_object* v_ks_314_; lean_object* v_vs_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_340_; 
v_ks_314_ = lean_ctor_get(v_x_310_, 0);
v_vs_315_ = lean_ctor_get(v_x_310_, 1);
v_isSharedCheck_340_ = !lean_is_exclusive(v_x_310_);
if (v_isSharedCheck_340_ == 0)
{
v___x_317_ = v_x_310_;
v_isShared_318_ = v_isSharedCheck_340_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_vs_315_);
lean_inc(v_ks_314_);
lean_dec(v_x_310_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_340_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_319_ = lean_array_get_size(v_ks_314_);
v___x_320_ = lean_nat_dec_lt(v_x_311_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_324_; 
lean_dec(v_x_311_);
lean_dec_ref(v_inst_309_);
v___x_321_ = lean_array_push(v_ks_314_, v_x_312_);
v___x_322_ = lean_array_push(v_vs_315_, v_x_313_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v___x_322_);
lean_ctor_set(v___x_317_, 0, v___x_321_);
v___x_324_ = v___x_317_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v___x_321_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v___x_322_);
v___x_324_ = v_reuseFailAlloc_325_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
return v___x_324_;
}
}
else
{
lean_object* v_k_x27_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v_k_x27_326_ = lean_array_fget_borrowed(v_ks_314_, v_x_311_);
lean_inc_ref(v_inst_309_);
lean_inc(v_k_x27_326_);
lean_inc(v_x_312_);
v___x_327_ = lean_apply_2(v_inst_309_, v_x_312_, v_k_x27_326_);
v___x_328_ = lean_unbox(v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___x_330_; 
if (v_isShared_318_ == 0)
{
v___x_330_ = v___x_317_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_ks_314_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_vs_315_);
v___x_330_ = v_reuseFailAlloc_334_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_331_ = lean_unsigned_to_nat(1u);
v___x_332_ = lean_nat_add(v_x_311_, v___x_331_);
lean_dec(v_x_311_);
v_x_310_ = v___x_330_;
v_x_311_ = v___x_332_;
goto _start;
}
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_338_; 
lean_dec_ref(v_inst_309_);
v___x_335_ = lean_array_fset(v_ks_314_, v_x_311_, v_x_312_);
v___x_336_ = lean_array_fset(v_vs_315_, v_x_311_, v_x_313_);
lean_dec(v_x_311_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v___x_336_);
lean_ctor_set(v___x_317_, 0, v___x_335_);
v___x_338_ = v___x_317_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v___x_336_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux(lean_object* v_00_u03b1_341_, lean_object* v_00_u03b2_342_, lean_object* v_inst_343_, lean_object* v_x_344_, lean_object* v_x_345_, lean_object* v_x_346_, lean_object* v_x_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___redArg(v_inst_343_, v_x_344_, v_x_345_, v_x_346_, v_x_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___redArg(lean_object* v_inst_349_, lean_object* v_n_350_, lean_object* v_k_351_, lean_object* v_v_352_){
_start:
{
lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_353_ = lean_unsigned_to_nat(0u);
v___x_354_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___redArg(v_inst_349_, v_n_350_, v___x_353_, v_k_351_, v_v_352_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode(lean_object* v_00_u03b1_355_, lean_object* v_00_u03b2_356_, lean_object* v_inst_357_, lean_object* v_n_358_, lean_object* v_k_359_, lean_object* v_v_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = l_Lean_PersistentHashMap_insertAtCollisionNode___redArg(v_inst_357_, v_n_358_, v_k_359_, v_v_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object* v_x_362_){
_start:
{
lean_object* v_ks_363_; lean_object* v___x_364_; 
v_ks_363_ = lean_ctor_get(v_x_362_, 0);
v___x_364_ = lean_array_get_size(v_ks_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg___boxed(lean_object* v_x_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_x_365_);
lean_dec_ref(v_x_365_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize(lean_object* v_00_u03b1_367_, lean_object* v_00_u03b2_368_, lean_object* v_x_369_){
_start:
{
lean_object* v___x_370_; 
v___x_370_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_x_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___boxed(lean_object* v_00_u03b1_371_, lean_object* v_00_u03b2_372_, lean_object* v_x_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Lean_PersistentHashMap_getCollisionNodeSize(v_00_u03b1_371_, v_00_u03b2_372_, v_x_373_);
lean_dec_ref(v_x_373_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object* v_k_u2081_375_, lean_object* v_v_u2081_376_, lean_object* v_k_u2082_377_, lean_object* v_v_u2082_378_){
_start:
{
lean_object* v___x_379_; lean_object* v_ks_380_; lean_object* v___x_381_; lean_object* v_ks_382_; lean_object* v___x_383_; lean_object* v_vs_384_; lean_object* v___x_385_; 
v___x_379_ = lean_unsigned_to_nat(4u);
v_ks_380_ = lean_mk_empty_array_with_capacity(v___x_379_);
lean_inc_ref(v_ks_380_);
v___x_381_ = lean_array_push(v_ks_380_, v_k_u2081_375_);
v_ks_382_ = lean_array_push(v___x_381_, v_k_u2082_377_);
v___x_383_ = lean_array_push(v_ks_380_, v_v_u2081_376_);
v_vs_384_ = lean_array_push(v___x_383_, v_v_u2082_378_);
v___x_385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_385_, 0, v_ks_382_);
lean_ctor_set(v___x_385_, 1, v_vs_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mkCollisionNode(lean_object* v_00_u03b1_386_, lean_object* v_00_u03b2_387_, lean_object* v_k_u2081_388_, lean_object* v_v_u2081_389_, lean_object* v_k_u2082_390_, lean_object* v_v_u2082_391_){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_k_u2081_388_, v_v_u2081_389_, v_k_u2082_390_, v_v_u2082_391_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___redArg(lean_object* v_inst_393_, lean_object* v_inst_394_, lean_object* v_x_395_, size_t v_x_396_, size_t v_x_397_, lean_object* v_x_398_, lean_object* v_x_399_){
_start:
{
if (lean_ptr_tag(v_x_395_) == 0)
{
lean_object* v_es_400_; size_t v___x_401_; size_t v___x_402_; lean_object* v_j_403_; lean_object* v___x_404_; uint8_t v___x_405_; 
v_es_400_ = lean_ctor_get(v_x_395_, 0);
v___x_401_ = ((size_t)31ULL);
v___x_402_ = lean_usize_land(v_x_396_, v___x_401_);
v_j_403_ = lean_usize_to_nat(v___x_402_);
v___x_404_ = lean_array_get_size(v_es_400_);
v___x_405_ = lean_nat_dec_lt(v_j_403_, v___x_404_);
if (v___x_405_ == 0)
{
lean_dec(v_j_403_);
lean_dec(v_x_399_);
lean_dec(v_x_398_);
lean_dec_ref(v_inst_394_);
lean_dec_ref(v_inst_393_);
return v_x_395_;
}
else
{
lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_446_; 
lean_inc_ref(v_es_400_);
v_isSharedCheck_446_ = !lean_is_exclusive(v_x_395_);
if (v_isSharedCheck_446_ == 0)
{
lean_object* v_unused_447_; 
v_unused_447_ = lean_ctor_get(v_x_395_, 0);
lean_dec(v_unused_447_);
v___x_407_ = v_x_395_;
v_isShared_408_ = v_isSharedCheck_446_;
goto v_resetjp_406_;
}
else
{
lean_dec(v_x_395_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_446_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v_xs_409_; lean_object* v_v_410_; lean_object* v___x_411_; lean_object* v_xs_x27_412_; lean_object* v___y_414_; 
v_xs_409_ = lean_ensure_exclusive_array(v_es_400_);
v_v_410_ = lean_array_fget_borrowed(v_xs_409_, v_j_403_);
v___x_411_ = lean_box(0);
v_xs_x27_412_ = lean_array_fset_exclusive_no_dec(v_xs_409_, v_j_403_, v___x_411_);
switch(lean_obj_tag(v_v_410_))
{
case 0:
{
lean_object* v_key_419_; lean_object* v_val_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_431_; 
lean_dec_ref(v_inst_394_);
v_key_419_ = lean_ctor_get(v_v_410_, 0);
v_val_420_ = lean_ctor_get(v_v_410_, 1);
v_isSharedCheck_431_ = !lean_is_exclusive(v_v_410_);
if (v_isSharedCheck_431_ == 0)
{
v___x_422_ = v_v_410_;
v_isShared_423_ = v_isSharedCheck_431_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_val_420_);
lean_inc(v_key_419_);
lean_dec(v_v_410_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_431_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_424_; uint8_t v___x_425_; 
lean_inc(v_key_419_);
lean_inc(v_x_398_);
v___x_424_ = lean_apply_2(v_inst_393_, v_x_398_, v_key_419_);
v___x_425_ = lean_unbox(v___x_424_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; lean_object* v___x_427_; 
lean_del_object(v___x_422_);
v___x_426_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_419_, v_val_420_, v_x_398_, v_x_399_);
v___x_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
v___y_414_ = v___x_427_;
goto v___jp_413_;
}
else
{
lean_object* v___x_429_; 
lean_dec(v_val_420_);
lean_dec(v_key_419_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 1, v_x_399_);
lean_ctor_set(v___x_422_, 0, v_x_398_);
v___x_429_ = v___x_422_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_x_398_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v_x_399_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
v___y_414_ = v___x_429_;
goto v___jp_413_;
}
}
}
}
case 1:
{
lean_object* v_node_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_444_; 
v_node_432_ = lean_ctor_get(v_v_410_, 0);
v_isSharedCheck_444_ = !lean_is_exclusive(v_v_410_);
if (v_isSharedCheck_444_ == 0)
{
v___x_434_ = v_v_410_;
v_isShared_435_ = v_isSharedCheck_444_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_node_432_);
lean_dec(v_v_410_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_444_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
size_t v___x_436_; size_t v___x_437_; size_t v___x_438_; size_t v___x_439_; lean_object* v___x_440_; lean_object* v___x_442_; 
v___x_436_ = ((size_t)5ULL);
v___x_437_ = lean_usize_shift_right(v_x_396_, v___x_436_);
v___x_438_ = ((size_t)1ULL);
v___x_439_ = lean_usize_add(v_x_397_, v___x_438_);
v___x_440_ = l_Lean_PersistentHashMap_insertAux___redArg(v_inst_393_, v_inst_394_, v_node_432_, v___x_437_, v___x_439_, v_x_398_, v_x_399_);
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 0, v___x_440_);
v___x_442_ = v___x_434_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v___x_440_);
v___x_442_ = v_reuseFailAlloc_443_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
v___y_414_ = v___x_442_;
goto v___jp_413_;
}
}
}
case 2:
{
lean_object* v___x_445_; 
lean_dec_ref(v_inst_394_);
lean_dec_ref(v_inst_393_);
v___x_445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_445_, 0, v_x_398_);
lean_ctor_set(v___x_445_, 1, v_x_399_);
v___y_414_ = v___x_445_;
goto v___jp_413_;
}
default: LEAN_UNREACHABLE();
}
v___jp_413_:
{
lean_object* v___x_415_; lean_object* v___x_417_; 
v___x_415_ = lean_array_fset(v_xs_x27_412_, v_j_403_, v___y_414_);
lean_dec(v_j_403_);
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 0, v___x_415_);
v___x_417_ = v___x_407_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_415_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
return v___x_417_;
}
}
}
}
}
else
{
lean_object* v_ks_448_; lean_object* v_vs_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_467_; 
v_ks_448_ = lean_ctor_get(v_x_395_, 0);
v_vs_449_ = lean_ctor_get(v_x_395_, 1);
v_isSharedCheck_467_ = !lean_is_exclusive(v_x_395_);
if (v_isSharedCheck_467_ == 0)
{
v___x_451_ = v_x_395_;
v_isShared_452_ = v_isSharedCheck_467_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_vs_449_);
lean_inc(v_ks_448_);
lean_dec(v_x_395_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_467_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v___x_454_; 
if (v_isShared_452_ == 0)
{
v___x_454_ = v___x_451_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_ks_448_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_vs_449_);
v___x_454_ = v_reuseFailAlloc_466_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
lean_object* v_val_455_; size_t v___x_456_; uint8_t v___x_457_; 
lean_inc_ref(v_inst_393_);
v_val_455_ = l_Lean_PersistentHashMap_insertAtCollisionNode___redArg(v_inst_393_, v___x_454_, v_x_398_, v_x_399_);
v___x_456_ = ((size_t)7ULL);
v___x_457_ = lean_usize_dec_le(v___x_456_, v_x_397_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_458_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_val_455_);
v___x_459_ = lean_unsigned_to_nat(4u);
v___x_460_ = lean_nat_dec_lt(v___x_458_, v___x_459_);
lean_dec(v___x_458_);
if (v___x_460_ == 0)
{
lean_object* v_ks_461_; lean_object* v_vs_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v_ks_461_ = lean_ctor_get(v_val_455_, 0);
lean_inc_ref(v_ks_461_);
v_vs_462_ = lean_ctor_get(v_val_455_, 1);
lean_inc_ref(v_vs_462_);
lean_dec_ref(v_val_455_);
v___x_463_ = lean_unsigned_to_nat(0u);
v___x_464_ = lean_obj_once(&l_Lean_PersistentHashMap_mkEmptyEntries___closed__0, &l_Lean_PersistentHashMap_mkEmptyEntries___closed__0_once, _init_l_Lean_PersistentHashMap_mkEmptyEntries___closed__0);
v___x_465_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___redArg(v_inst_393_, v_inst_394_, v_x_397_, v_ks_461_, v_vs_462_, v___x_463_, v___x_464_);
lean_dec_ref(v_vs_462_);
lean_dec_ref(v_ks_461_);
return v___x_465_;
}
else
{
lean_dec_ref(v_inst_394_);
lean_dec_ref(v_inst_393_);
return v_val_455_;
}
}
else
{
lean_dec_ref(v_inst_394_);
lean_dec_ref(v_inst_393_);
return v_val_455_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___redArg(lean_object* v_inst_468_, lean_object* v_inst_469_, size_t v_depth_470_, lean_object* v_keys_471_, lean_object* v_vals_472_, lean_object* v_i_473_, lean_object* v_entries_474_){
_start:
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = lean_array_get_size(v_keys_471_);
v___x_476_ = lean_nat_dec_lt(v_i_473_, v___x_475_);
if (v___x_476_ == 0)
{
lean_dec(v_i_473_);
lean_dec_ref(v_inst_469_);
lean_dec_ref(v_inst_468_);
return v_entries_474_;
}
else
{
lean_object* v_k_477_; lean_object* v_v_478_; lean_object* v___x_479_; uint64_t v___x_480_; size_t v_h_481_; size_t v___x_482_; lean_object* v___x_483_; size_t v___x_484_; size_t v___x_485_; size_t v___x_486_; size_t v_h_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v_k_477_ = lean_array_fget_borrowed(v_keys_471_, v_i_473_);
v_v_478_ = lean_array_fget_borrowed(v_vals_472_, v_i_473_);
lean_inc_ref_n(v_inst_469_, 2);
lean_inc_n(v_k_477_, 2);
v___x_479_ = lean_apply_1(v_inst_469_, v_k_477_);
v___x_480_ = lean_unbox_uint64(v___x_479_);
lean_dec_ref(v___x_479_);
v_h_481_ = lean_uint64_to_usize(v___x_480_);
v___x_482_ = ((size_t)5ULL);
v___x_483_ = lean_unsigned_to_nat(1u);
v___x_484_ = ((size_t)1ULL);
v___x_485_ = lean_usize_sub(v_depth_470_, v___x_484_);
v___x_486_ = lean_usize_mul(v___x_482_, v___x_485_);
v_h_487_ = lean_usize_shift_right(v_h_481_, v___x_486_);
v___x_488_ = lean_nat_add(v_i_473_, v___x_483_);
lean_dec(v_i_473_);
lean_inc(v_v_478_);
lean_inc_ref(v_inst_468_);
v___x_489_ = l_Lean_PersistentHashMap_insertAux___redArg(v_inst_468_, v_inst_469_, v_entries_474_, v_h_487_, v_depth_470_, v_k_477_, v_v_478_);
v_i_473_ = v___x_488_;
v_entries_474_ = v___x_489_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___redArg___boxed(lean_object* v_inst_491_, lean_object* v_inst_492_, lean_object* v_depth_493_, lean_object* v_keys_494_, lean_object* v_vals_495_, lean_object* v_i_496_, lean_object* v_entries_497_){
_start:
{
size_t v_depth_boxed_498_; lean_object* v_res_499_; 
v_depth_boxed_498_ = lean_unbox_usize(v_depth_493_);
lean_dec(v_depth_493_);
v_res_499_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___redArg(v_inst_491_, v_inst_492_, v_depth_boxed_498_, v_keys_494_, v_vals_495_, v_i_496_, v_entries_497_);
lean_dec_ref(v_vals_495_);
lean_dec_ref(v_keys_494_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___redArg___boxed(lean_object* v_inst_500_, lean_object* v_inst_501_, lean_object* v_x_502_, lean_object* v_x_503_, lean_object* v_x_504_, lean_object* v_x_505_, lean_object* v_x_506_){
_start:
{
size_t v_x_394__boxed_507_; size_t v_x_395__boxed_508_; lean_object* v_res_509_; 
v_x_394__boxed_507_ = lean_unbox_usize(v_x_503_);
lean_dec(v_x_503_);
v_x_395__boxed_508_ = lean_unbox_usize(v_x_504_);
lean_dec(v_x_504_);
v_res_509_ = l_Lean_PersistentHashMap_insertAux___redArg(v_inst_500_, v_inst_501_, v_x_502_, v_x_394__boxed_507_, v_x_395__boxed_508_, v_x_505_, v_x_506_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse(lean_object* v_00_u03b1_510_, lean_object* v_00_u03b2_511_, lean_object* v_inst_512_, lean_object* v_inst_513_, size_t v_depth_514_, lean_object* v_keys_515_, lean_object* v_vals_516_, lean_object* v_heq_517_, lean_object* v_i_518_, lean_object* v_entries_519_){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___redArg(v_inst_512_, v_inst_513_, v_depth_514_, v_keys_515_, v_vals_516_, v_i_518_, v_entries_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___boxed(lean_object* v_00_u03b1_521_, lean_object* v_00_u03b2_522_, lean_object* v_inst_523_, lean_object* v_inst_524_, lean_object* v_depth_525_, lean_object* v_keys_526_, lean_object* v_vals_527_, lean_object* v_heq_528_, lean_object* v_i_529_, lean_object* v_entries_530_){
_start:
{
size_t v_depth_boxed_531_; lean_object* v_res_532_; 
v_depth_boxed_531_ = lean_unbox_usize(v_depth_525_);
lean_dec(v_depth_525_);
v_res_532_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse(v_00_u03b1_521_, v_00_u03b2_522_, v_inst_523_, v_inst_524_, v_depth_boxed_531_, v_keys_526_, v_vals_527_, v_heq_528_, v_i_529_, v_entries_530_);
lean_dec_ref(v_vals_527_);
lean_dec_ref(v_keys_526_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux(lean_object* v_00_u03b1_533_, lean_object* v_00_u03b2_534_, lean_object* v_inst_535_, lean_object* v_inst_536_, lean_object* v_x_537_, size_t v_x_538_, size_t v_x_539_, lean_object* v_x_540_, lean_object* v_x_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_Lean_PersistentHashMap_insertAux___redArg(v_inst_535_, v_inst_536_, v_x_537_, v_x_538_, v_x_539_, v_x_540_, v_x_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___boxed(lean_object* v_00_u03b1_543_, lean_object* v_00_u03b2_544_, lean_object* v_inst_545_, lean_object* v_inst_546_, lean_object* v_x_547_, lean_object* v_x_548_, lean_object* v_x_549_, lean_object* v_x_550_, lean_object* v_x_551_){
_start:
{
size_t v_x_571__boxed_552_; size_t v_x_572__boxed_553_; lean_object* v_res_554_; 
v_x_571__boxed_552_ = lean_unbox_usize(v_x_548_);
lean_dec(v_x_548_);
v_x_572__boxed_553_ = lean_unbox_usize(v_x_549_);
lean_dec(v_x_549_);
v_res_554_ = l_Lean_PersistentHashMap_insertAux(v_00_u03b1_543_, v_00_u03b2_544_, v_inst_545_, v_inst_546_, v_x_547_, v_x_571__boxed_552_, v_x_572__boxed_553_, v_x_550_, v_x_551_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object* v_x_555_, lean_object* v_x_556_, lean_object* v_x_557_, lean_object* v_x_558_, lean_object* v_x_559_){
_start:
{
lean_object* v___x_560_; uint64_t v___x_561_; size_t v___x_562_; size_t v___x_563_; lean_object* v___x_564_; 
lean_inc_ref(v_x_556_);
lean_inc(v_x_558_);
v___x_560_ = lean_apply_1(v_x_556_, v_x_558_);
v___x_561_ = lean_unbox_uint64(v___x_560_);
lean_dec_ref(v___x_560_);
v___x_562_ = lean_uint64_to_usize(v___x_561_);
v___x_563_ = ((size_t)1ULL);
v___x_564_ = l_Lean_PersistentHashMap_insertAux___redArg(v_x_555_, v_x_556_, v_x_557_, v___x_562_, v___x_563_, v_x_558_, v_x_559_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert(lean_object* v_00_u03b1_565_, lean_object* v_00_u03b2_566_, lean_object* v_x_567_, lean_object* v_x_568_, lean_object* v_x_569_, lean_object* v_x_570_, lean_object* v_x_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l_Lean_PersistentHashMap_insert___redArg(v_x_567_, v_x_568_, v_x_569_, v_x_570_, v_x_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(lean_object* v_inst_573_, lean_object* v_keys_574_, lean_object* v_vals_575_, lean_object* v_k_576_, lean_object* v_miss_577_, lean_object* v_hit_578_, size_t v_i_579_){
_start:
{
size_t v___x_580_; uint8_t v___x_581_; 
v___x_580_ = lean_array_size(v_keys_574_);
v___x_581_ = lean_usize_dec_lt(v_i_579_, v___x_580_);
if (v___x_581_ == 0)
{
lean_dec(v_hit_578_);
lean_dec(v_k_576_);
lean_dec_ref(v_inst_573_);
lean_inc(v_miss_577_);
return v_miss_577_;
}
else
{
lean_object* v_key_582_; lean_object* v___x_583_; uint8_t v___x_584_; 
v_key_582_ = lean_array_uget_borrowed(v_keys_574_, v_i_579_);
lean_inc_ref(v_inst_573_);
lean_inc(v_key_582_);
lean_inc(v_k_576_);
v___x_583_ = lean_apply_2(v_inst_573_, v_k_576_, v_key_582_);
v___x_584_ = lean_unbox(v___x_583_);
if (v___x_584_ == 0)
{
size_t v___x_585_; size_t v___x_586_; 
v___x_585_ = ((size_t)1ULL);
v___x_586_ = lean_usize_add(v_i_579_, v___x_585_);
v_i_579_ = v___x_586_;
goto _start;
}
else
{
lean_object* v___x_588_; lean_object* v___x_589_; 
lean_dec(v_k_576_);
lean_dec_ref(v_inst_573_);
v___x_588_ = lean_array_uget_borrowed(v_vals_575_, v_i_579_);
lean_inc(v___x_588_);
lean_inc(v_key_582_);
v___x_589_ = lean_apply_2(v_hit_578_, v_key_582_, v___x_588_);
return v___x_589_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg___boxed(lean_object* v_inst_590_, lean_object* v_keys_591_, lean_object* v_vals_592_, lean_object* v_k_593_, lean_object* v_miss_594_, lean_object* v_hit_595_, lean_object* v_i_596_){
_start:
{
size_t v_i_boxed_597_; lean_object* v_res_598_; 
v_i_boxed_597_ = lean_unbox_usize(v_i_596_);
lean_dec(v_i_596_);
v_res_598_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_590_, v_keys_591_, v_vals_592_, v_k_593_, v_miss_594_, v_hit_595_, v_i_boxed_597_);
lean_dec(v_miss_594_);
lean_dec_ref(v_vals_592_);
lean_dec_ref(v_keys_591_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go(lean_object* v_00_u03b1_599_, lean_object* v_00_u03b2_600_, lean_object* v_00_u03b3_601_, lean_object* v_inst_602_, lean_object* v_keys_603_, lean_object* v_vals_604_, lean_object* v_heq_605_, lean_object* v_k_606_, lean_object* v_miss_607_, lean_object* v_hit_608_, size_t v_i_609_){
_start:
{
lean_object* v___x_610_; 
v___x_610_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_602_, v_keys_603_, v_vals_604_, v_k_606_, v_miss_607_, v_hit_608_, v_i_609_);
return v___x_610_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___boxed(lean_object* v_00_u03b1_611_, lean_object* v_00_u03b2_612_, lean_object* v_00_u03b3_613_, lean_object* v_inst_614_, lean_object* v_keys_615_, lean_object* v_vals_616_, lean_object* v_heq_617_, lean_object* v_k_618_, lean_object* v_miss_619_, lean_object* v_hit_620_, lean_object* v_i_621_){
_start:
{
size_t v_i_boxed_622_; lean_object* v_res_623_; 
v_i_boxed_622_ = lean_unbox_usize(v_i_621_);
lean_dec(v_i_621_);
v_res_623_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go(v_00_u03b1_611_, v_00_u03b2_612_, v_00_u03b3_613_, v_inst_614_, v_keys_615_, v_vals_616_, v_heq_617_, v_k_618_, v_miss_619_, v_hit_620_, v_i_boxed_622_);
lean_dec(v_miss_619_);
lean_dec_ref(v_vals_616_);
lean_dec_ref(v_keys_615_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision___redArg(lean_object* v_inst_624_, lean_object* v_keys_625_, lean_object* v_vals_626_, lean_object* v_start_627_, lean_object* v_k_628_, lean_object* v_miss_629_, lean_object* v_hit_630_){
_start:
{
size_t v_i_631_; lean_object* v___x_632_; uint8_t v___x_633_; 
v_i_631_ = lean_usize_of_nat(v_start_627_);
v___x_632_ = lean_usize_to_nat(v_i_631_);
v___x_633_ = lean_nat_dec_eq(v___x_632_, v_start_627_);
lean_dec(v___x_632_);
if (v___x_633_ == 0)
{
lean_dec(v_hit_630_);
lean_dec(v_k_628_);
lean_dec_ref(v_inst_624_);
lean_inc(v_miss_629_);
return v_miss_629_;
}
else
{
lean_object* v___x_634_; 
v___x_634_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_624_, v_keys_625_, v_vals_626_, v_k_628_, v_miss_629_, v_hit_630_, v_i_631_);
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision___redArg___boxed(lean_object* v_inst_635_, lean_object* v_keys_636_, lean_object* v_vals_637_, lean_object* v_start_638_, lean_object* v_k_639_, lean_object* v_miss_640_, lean_object* v_hit_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision___redArg(v_inst_635_, v_keys_636_, v_vals_637_, v_start_638_, v_k_639_, v_miss_640_, v_hit_641_);
lean_dec(v_miss_640_);
lean_dec(v_start_638_);
lean_dec_ref(v_vals_637_);
lean_dec_ref(v_keys_636_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision(lean_object* v_00_u03b1_643_, lean_object* v_00_u03b2_644_, lean_object* v_00_u03b3_645_, lean_object* v_inst_646_, lean_object* v_keys_647_, lean_object* v_vals_648_, lean_object* v_heq_649_, lean_object* v_start_650_, lean_object* v_k_651_, lean_object* v_miss_652_, lean_object* v_hit_653_){
_start:
{
size_t v_i_654_; lean_object* v___x_655_; uint8_t v___x_656_; 
v_i_654_ = lean_usize_of_nat(v_start_650_);
v___x_655_ = lean_usize_to_nat(v_i_654_);
v___x_656_ = lean_nat_dec_eq(v___x_655_, v_start_650_);
lean_dec(v___x_655_);
if (v___x_656_ == 0)
{
lean_dec(v_hit_653_);
lean_dec(v_k_651_);
lean_dec_ref(v_inst_646_);
lean_inc(v_miss_652_);
return v_miss_652_;
}
else
{
lean_object* v___x_657_; 
v___x_657_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_646_, v_keys_647_, v_vals_648_, v_k_651_, v_miss_652_, v_hit_653_, v_i_654_);
return v___x_657_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision___boxed(lean_object* v_00_u03b1_658_, lean_object* v_00_u03b2_659_, lean_object* v_00_u03b3_660_, lean_object* v_inst_661_, lean_object* v_keys_662_, lean_object* v_vals_663_, lean_object* v_heq_664_, lean_object* v_start_665_, lean_object* v_k_666_, lean_object* v_miss_667_, lean_object* v_hit_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision(v_00_u03b1_658_, v_00_u03b2_659_, v_00_u03b3_660_, v_inst_661_, v_keys_662_, v_vals_663_, v_heq_664_, v_start_665_, v_k_666_, v_miss_667_, v_hit_668_);
lean_dec(v_miss_667_);
lean_dec(v_start_665_);
lean_dec_ref(v_vals_663_);
lean_dec_ref(v_keys_662_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___redArg___lam__0(lean_object* v_x_670_, lean_object* v_v_671_){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_672_, 0, v_v_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___redArg___lam__0___boxed(lean_object* v_x_673_, lean_object* v_v_674_){
_start:
{
lean_object* v_res_675_; 
v_res_675_ = l_Lean_PersistentHashMap_findAtAux___redArg___lam__0(v_x_673_, v_v_674_);
lean_dec(v_x_673_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___redArg(lean_object* v_inst_677_, lean_object* v_keys_678_, lean_object* v_vals_679_, lean_object* v_i_680_, lean_object* v_k_681_){
_start:
{
lean_object* v___x_682_; size_t v_i_683_; lean_object* v___x_684_; uint8_t v___x_685_; 
v___x_682_ = lean_box(0);
v_i_683_ = lean_usize_of_nat(v_i_680_);
v___x_684_ = lean_usize_to_nat(v_i_683_);
v___x_685_ = lean_nat_dec_eq(v___x_684_, v_i_680_);
lean_dec(v___x_684_);
if (v___x_685_ == 0)
{
lean_dec(v_k_681_);
lean_dec_ref(v_inst_677_);
return v___x_682_;
}
else
{
lean_object* v___f_686_; lean_object* v___x_687_; 
v___f_686_ = ((lean_object*)(l_Lean_PersistentHashMap_findAtAux___redArg___closed__0));
v___x_687_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_677_, v_keys_678_, v_vals_679_, v_k_681_, v___x_682_, v___f_686_, v_i_683_);
return v___x_687_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___redArg___boxed(lean_object* v_inst_688_, lean_object* v_keys_689_, lean_object* v_vals_690_, lean_object* v_i_691_, lean_object* v_k_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l_Lean_PersistentHashMap_findAtAux___redArg(v_inst_688_, v_keys_689_, v_vals_690_, v_i_691_, v_k_692_);
lean_dec(v_i_691_);
lean_dec_ref(v_vals_690_);
lean_dec_ref(v_keys_689_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux(lean_object* v_00_u03b1_694_, lean_object* v_00_u03b2_695_, lean_object* v_inst_696_, lean_object* v_keys_697_, lean_object* v_vals_698_, lean_object* v_heq_699_, lean_object* v_i_700_, lean_object* v_k_701_){
_start:
{
lean_object* v___x_702_; size_t v_i_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v___x_702_ = lean_box(0);
v_i_703_ = lean_usize_of_nat(v_i_700_);
v___x_704_ = lean_usize_to_nat(v_i_703_);
v___x_705_ = lean_nat_dec_eq(v___x_704_, v_i_700_);
lean_dec(v___x_704_);
if (v___x_705_ == 0)
{
lean_dec(v_k_701_);
lean_dec_ref(v_inst_696_);
return v___x_702_;
}
else
{
lean_object* v___f_706_; lean_object* v___x_707_; 
v___f_706_ = ((lean_object*)(l_Lean_PersistentHashMap_findAtAux___redArg___closed__0));
v___x_707_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_696_, v_keys_697_, v_vals_698_, v_k_701_, v___x_702_, v___f_706_, v_i_703_);
return v___x_707_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___boxed(lean_object* v_00_u03b1_708_, lean_object* v_00_u03b2_709_, lean_object* v_inst_710_, lean_object* v_keys_711_, lean_object* v_vals_712_, lean_object* v_heq_713_, lean_object* v_i_714_, lean_object* v_k_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_PersistentHashMap_findAtAux(v_00_u03b1_708_, v_00_u03b2_709_, v_inst_710_, v_keys_711_, v_vals_712_, v_heq_713_, v_i_714_, v_k_715_);
lean_dec(v_i_714_);
lean_dec_ref(v_vals_712_);
lean_dec_ref(v_keys_711_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___redArg___lam__0(lean_object* v_x_717_, lean_object* v_v_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_719_, 0, v_v_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___redArg___lam__0___boxed(lean_object* v_x_720_, lean_object* v_v_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l_Lean_PersistentHashMap_findAux___redArg___lam__0(v_x_720_, v_v_721_);
lean_dec(v_x_720_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___redArg(lean_object* v_inst_724_, lean_object* v_x_725_, size_t v_x_726_, lean_object* v_x_727_){
_start:
{
if (lean_ptr_tag(v_x_725_) == 0)
{
lean_object* v_es_728_; lean_object* v___x_729_; size_t v___x_730_; size_t v___x_731_; lean_object* v_j_732_; lean_object* v___x_733_; 
v_es_728_ = lean_ctor_get(v_x_725_, 0);
lean_inc_ref(v_es_728_);
lean_dec_ref_known(v_x_725_, 1);
v___x_729_ = lean_box(2);
v___x_730_ = ((size_t)31ULL);
v___x_731_ = lean_usize_land(v_x_726_, v___x_730_);
v_j_732_ = lean_usize_to_nat(v___x_731_);
v___x_733_ = lean_array_get(v___x_729_, v_es_728_, v_j_732_);
lean_dec(v_j_732_);
lean_dec_ref(v_es_728_);
switch(lean_obj_tag(v___x_733_))
{
case 0:
{
lean_object* v_key_734_; lean_object* v_val_735_; lean_object* v___x_736_; uint8_t v___x_737_; 
v_key_734_ = lean_ctor_get(v___x_733_, 0);
lean_inc(v_key_734_);
v_val_735_ = lean_ctor_get(v___x_733_, 1);
lean_inc(v_val_735_);
lean_dec_ref_known(v___x_733_, 2);
v___x_736_ = lean_apply_2(v_inst_724_, v_x_727_, v_key_734_);
v___x_737_ = lean_unbox(v___x_736_);
if (v___x_737_ == 0)
{
lean_object* v___x_738_; 
lean_dec(v_val_735_);
v___x_738_ = lean_box(0);
return v___x_738_;
}
else
{
lean_object* v___x_739_; 
v___x_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_739_, 0, v_val_735_);
return v___x_739_;
}
}
case 1:
{
lean_object* v_node_740_; size_t v___x_741_; size_t v___x_742_; 
v_node_740_ = lean_ctor_get(v___x_733_, 0);
lean_inc(v_node_740_);
lean_dec_ref_known(v___x_733_, 1);
v___x_741_ = ((size_t)5ULL);
v___x_742_ = lean_usize_shift_right(v_x_726_, v___x_741_);
v_x_725_ = v_node_740_;
v_x_726_ = v___x_742_;
goto _start;
}
case 2:
{
lean_object* v___x_744_; 
lean_dec(v_x_727_);
lean_dec_ref(v_inst_724_);
v___x_744_ = lean_box(0);
return v___x_744_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_745_; lean_object* v_vs_746_; lean_object* v___f_747_; lean_object* v___x_748_; size_t v_i_749_; lean_object* v___x_750_; 
v_ks_745_ = lean_ctor_get(v_x_725_, 0);
lean_inc_ref(v_ks_745_);
v_vs_746_ = lean_ctor_get(v_x_725_, 1);
lean_inc_ref(v_vs_746_);
lean_dec_ref_known(v_x_725_, 2);
v___f_747_ = ((lean_object*)(l_Lean_PersistentHashMap_findAux___redArg___closed__0));
v___x_748_ = lean_box(0);
v_i_749_ = ((size_t)0ULL);
v___x_750_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_724_, v_ks_745_, v_vs_746_, v_x_727_, v___x_748_, v___f_747_, v_i_749_);
lean_dec_ref(v_vs_746_);
lean_dec_ref(v_ks_745_);
return v___x_750_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___redArg___boxed(lean_object* v_inst_751_, lean_object* v_x_752_, lean_object* v_x_753_, lean_object* v_x_754_){
_start:
{
size_t v_x_140__boxed_755_; lean_object* v_res_756_; 
v_x_140__boxed_755_ = lean_unbox_usize(v_x_753_);
lean_dec(v_x_753_);
v_res_756_ = l_Lean_PersistentHashMap_findAux___redArg(v_inst_751_, v_x_752_, v_x_140__boxed_755_, v_x_754_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux(lean_object* v_00_u03b1_757_, lean_object* v_00_u03b2_758_, lean_object* v_inst_759_, lean_object* v_x_760_, size_t v_x_761_, lean_object* v_x_762_){
_start:
{
lean_object* v___x_763_; 
lean_inc_ref(v_x_760_);
v___x_763_ = l_Lean_PersistentHashMap_findAux___redArg(v_inst_759_, v_x_760_, v_x_761_, v_x_762_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___boxed(lean_object* v_00_u03b1_764_, lean_object* v_00_u03b2_765_, lean_object* v_inst_766_, lean_object* v_x_767_, lean_object* v_x_768_, lean_object* v_x_769_){
_start:
{
size_t v_x_195__boxed_770_; lean_object* v_res_771_; 
v_x_195__boxed_770_ = lean_unbox_usize(v_x_768_);
lean_dec(v_x_768_);
v_res_771_ = l_Lean_PersistentHashMap_findAux(v_00_u03b1_764_, v_00_u03b2_765_, v_inst_766_, v_x_767_, v_x_195__boxed_770_, v_x_769_);
lean_dec_ref(v_x_767_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object* v_x_772_, lean_object* v_x_773_, lean_object* v_x_774_, lean_object* v_x_775_){
_start:
{
lean_object* v___x_776_; uint64_t v___x_777_; size_t v___x_778_; lean_object* v___x_779_; 
lean_inc(v_x_775_);
v___x_776_ = lean_apply_1(v_x_773_, v_x_775_);
v___x_777_ = lean_unbox_uint64(v___x_776_);
lean_dec_ref(v___x_776_);
v___x_778_ = lean_uint64_to_usize(v___x_777_);
lean_inc_ref(v_x_774_);
v___x_779_ = l_Lean_PersistentHashMap_findAux___redArg(v_x_772_, v_x_774_, v___x_778_, v_x_775_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___redArg___boxed(lean_object* v_x_780_, lean_object* v_x_781_, lean_object* v_x_782_, lean_object* v_x_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_x_780_, v_x_781_, v_x_782_, v_x_783_);
lean_dec_ref(v_x_782_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f(lean_object* v_00_u03b1_785_, lean_object* v_00_u03b2_786_, lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_, lean_object* v_x_790_){
_start:
{
lean_object* v___x_791_; 
v___x_791_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_x_787_, v_x_788_, v_x_789_, v_x_790_);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___boxed(lean_object* v_00_u03b1_792_, lean_object* v_00_u03b2_793_, lean_object* v_x_794_, lean_object* v_x_795_, lean_object* v_x_796_, lean_object* v_x_797_){
_start:
{
lean_object* v_res_798_; 
v_res_798_ = l_Lean_PersistentHashMap_find_x3f(v_00_u03b1_792_, v_00_u03b2_793_, v_x_794_, v_x_795_, v_x_796_, v_x_797_);
lean_dec_ref(v_x_796_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg___lam__0(lean_object* v_x_799_, lean_object* v_x_800_, lean_object* v_m_801_, lean_object* v_i_802_, lean_object* v_x_803_){
_start:
{
lean_object* v___x_804_; 
v___x_804_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_x_799_, v_x_800_, v_m_801_, v_i_802_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg___lam__0___boxed(lean_object* v_x_805_, lean_object* v_x_806_, lean_object* v_m_807_, lean_object* v_i_808_, lean_object* v_x_809_){
_start:
{
lean_object* v_res_810_; 
v_res_810_ = l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg___lam__0(v_x_805_, v_x_806_, v_m_807_, v_i_808_, v_x_809_);
lean_dec_ref(v_m_807_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg(lean_object* v_x_811_, lean_object* v_x_812_){
_start:
{
lean_object* v___f_813_; 
v___f_813_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_813_, 0, v_x_811_);
lean_closure_set(v___f_813_, 1, v_x_812_);
return v___f_813_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instGetElemOptionTrue(lean_object* v_00_u03b1_814_, lean_object* v_00_u03b2_815_, lean_object* v_x_816_, lean_object* v_x_817_){
_start:
{
lean_object* v___f_818_; 
v___f_818_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_instGetElemOptionTrue___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_818_, 0, v_x_816_);
lean_closure_set(v___f_818_, 1, v_x_817_);
return v___f_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findD___redArg(lean_object* v_x_819_, lean_object* v_x_820_, lean_object* v_m_821_, lean_object* v_a_822_, lean_object* v_b_u2080_823_){
_start:
{
lean_object* v___x_824_; 
v___x_824_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_x_819_, v_x_820_, v_m_821_, v_a_822_);
if (!lean_is_scalar(v___x_824_))
{
lean_object* v_val_825_; 
v_val_825_ = lean_ctor_get(v___x_824_, 0);
lean_inc(v_val_825_);
lean_dec_ref_known(v___x_824_, 1);
return v_val_825_;
}
else
{
lean_inc(v_b_u2080_823_);
return v_b_u2080_823_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findD___redArg___boxed(lean_object* v_x_826_, lean_object* v_x_827_, lean_object* v_m_828_, lean_object* v_a_829_, lean_object* v_b_u2080_830_){
_start:
{
lean_object* v_res_831_; 
v_res_831_ = l_Lean_PersistentHashMap_findD___redArg(v_x_826_, v_x_827_, v_m_828_, v_a_829_, v_b_u2080_830_);
lean_dec(v_b_u2080_830_);
lean_dec_ref(v_m_828_);
return v_res_831_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findD(lean_object* v_00_u03b1_832_, lean_object* v_00_u03b2_833_, lean_object* v_x_834_, lean_object* v_x_835_, lean_object* v_m_836_, lean_object* v_a_837_, lean_object* v_b_u2080_838_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_x_834_, v_x_835_, v_m_836_, v_a_837_);
if (!lean_is_scalar(v___x_839_))
{
lean_object* v_val_840_; 
v_val_840_ = lean_ctor_get(v___x_839_, 0);
lean_inc(v_val_840_);
lean_dec_ref_known(v___x_839_, 1);
return v_val_840_;
}
else
{
lean_inc(v_b_u2080_838_);
return v_b_u2080_838_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findD___boxed(lean_object* v_00_u03b1_841_, lean_object* v_00_u03b2_842_, lean_object* v_x_843_, lean_object* v_x_844_, lean_object* v_m_845_, lean_object* v_a_846_, lean_object* v_b_u2080_847_){
_start:
{
lean_object* v_res_848_; 
v_res_848_ = l_Lean_PersistentHashMap_findD(v_00_u03b1_841_, v_00_u03b2_842_, v_x_843_, v_x_844_, v_m_845_, v_a_846_, v_b_u2080_847_);
lean_dec(v_b_u2080_847_);
lean_dec_ref(v_m_845_);
return v_res_848_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_find_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_852_ = ((lean_object*)(l_Lean_PersistentHashMap_find_x21___redArg___closed__2));
v___x_853_ = lean_unsigned_to_nat(14u);
v___x_854_ = lean_unsigned_to_nat(186u);
v___x_855_ = ((lean_object*)(l_Lean_PersistentHashMap_find_x21___redArg___closed__1));
v___x_856_ = ((lean_object*)(l_Lean_PersistentHashMap_find_x21___redArg___closed__0));
v___x_857_ = l_mkPanicMessageWithDecl(v___x_856_, v___x_855_, v___x_854_, v___x_853_, v___x_852_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x21___redArg(lean_object* v_x_858_, lean_object* v_x_859_, lean_object* v_inst_860_, lean_object* v_m_861_, lean_object* v_a_862_){
_start:
{
lean_object* v___x_863_; 
v___x_863_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_x_858_, v_x_859_, v_m_861_, v_a_862_);
if (!lean_is_scalar(v___x_863_))
{
lean_object* v_val_866_; 
v_val_866_ = lean_ctor_get(v___x_863_, 0);
lean_inc(v_val_866_);
lean_dec_ref_known(v___x_863_, 1);
return v_val_866_;
}
else
{
lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_864_ = lean_obj_once(&l_Lean_PersistentHashMap_find_x21___redArg___closed__3, &l_Lean_PersistentHashMap_find_x21___redArg___closed__3_once, _init_l_Lean_PersistentHashMap_find_x21___redArg___closed__3);
v___x_865_ = l_panic___redArg(v_inst_860_, v___x_864_);
return v___x_865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x21___redArg___boxed(lean_object* v_x_867_, lean_object* v_x_868_, lean_object* v_inst_869_, lean_object* v_m_870_, lean_object* v_a_871_){
_start:
{
lean_object* v_res_872_; 
v_res_872_ = l_Lean_PersistentHashMap_find_x21___redArg(v_x_867_, v_x_868_, v_inst_869_, v_m_870_, v_a_871_);
lean_dec_ref(v_m_870_);
lean_dec(v_inst_869_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x21(lean_object* v_00_u03b1_873_, lean_object* v_00_u03b2_874_, lean_object* v_x_875_, lean_object* v_x_876_, lean_object* v_inst_877_, lean_object* v_m_878_, lean_object* v_a_879_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_x_875_, v_x_876_, v_m_878_, v_a_879_);
if (!lean_is_scalar(v___x_880_))
{
lean_object* v_val_883_; 
v_val_883_ = lean_ctor_get(v___x_880_, 0);
lean_inc(v_val_883_);
lean_dec_ref_known(v___x_880_, 1);
return v_val_883_;
}
else
{
lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_881_ = lean_obj_once(&l_Lean_PersistentHashMap_find_x21___redArg___closed__3, &l_Lean_PersistentHashMap_find_x21___redArg___closed__3_once, _init_l_Lean_PersistentHashMap_find_x21___redArg___closed__3);
v___x_882_ = l_panic___redArg(v_inst_877_, v___x_881_);
return v___x_882_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x21___boxed(lean_object* v_00_u03b1_884_, lean_object* v_00_u03b2_885_, lean_object* v_x_886_, lean_object* v_x_887_, lean_object* v_inst_888_, lean_object* v_m_889_, lean_object* v_a_890_){
_start:
{
lean_object* v_res_891_; 
v_res_891_ = l_Lean_PersistentHashMap_find_x21(v_00_u03b1_884_, v_00_u03b2_885_, v_x_886_, v_x_887_, v_inst_888_, v_m_889_, v_a_890_);
lean_dec_ref(v_m_889_);
lean_dec(v_inst_888_);
return v_res_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___redArg___lam__0(lean_object* v_k_892_, lean_object* v_v_893_){
_start:
{
lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v_k_892_);
lean_ctor_set(v___x_894_, 1, v_v_893_);
v___x_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_895_, 0, v___x_894_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___redArg(lean_object* v_inst_897_, lean_object* v_keys_898_, lean_object* v_vals_899_, lean_object* v_i_900_, lean_object* v_k_901_){
_start:
{
lean_object* v___x_902_; size_t v_i_903_; lean_object* v___x_904_; uint8_t v___x_905_; 
v___x_902_ = lean_box(0);
v_i_903_ = lean_usize_of_nat(v_i_900_);
v___x_904_ = lean_usize_to_nat(v_i_903_);
v___x_905_ = lean_nat_dec_eq(v___x_904_, v_i_900_);
lean_dec(v___x_904_);
if (v___x_905_ == 0)
{
lean_dec(v_k_901_);
lean_dec_ref(v_inst_897_);
return v___x_902_;
}
else
{
lean_object* v___f_906_; lean_object* v___x_907_; 
v___f_906_ = ((lean_object*)(l_Lean_PersistentHashMap_findEntryAtAux___redArg___closed__0));
v___x_907_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_897_, v_keys_898_, v_vals_899_, v_k_901_, v___x_902_, v___f_906_, v_i_903_);
return v___x_907_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___redArg___boxed(lean_object* v_inst_908_, lean_object* v_keys_909_, lean_object* v_vals_910_, lean_object* v_i_911_, lean_object* v_k_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l_Lean_PersistentHashMap_findEntryAtAux___redArg(v_inst_908_, v_keys_909_, v_vals_910_, v_i_911_, v_k_912_);
lean_dec(v_i_911_);
lean_dec_ref(v_vals_910_);
lean_dec_ref(v_keys_909_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux(lean_object* v_00_u03b1_914_, lean_object* v_00_u03b2_915_, lean_object* v_inst_916_, lean_object* v_keys_917_, lean_object* v_vals_918_, lean_object* v_heq_919_, lean_object* v_i_920_, lean_object* v_k_921_){
_start:
{
lean_object* v___x_922_; size_t v_i_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_922_ = lean_box(0);
v_i_923_ = lean_usize_of_nat(v_i_920_);
v___x_924_ = lean_usize_to_nat(v_i_923_);
v___x_925_ = lean_nat_dec_eq(v___x_924_, v_i_920_);
lean_dec(v___x_924_);
if (v___x_925_ == 0)
{
lean_dec(v_k_921_);
lean_dec_ref(v_inst_916_);
return v___x_922_;
}
else
{
lean_object* v___f_926_; lean_object* v___x_927_; 
v___f_926_ = ((lean_object*)(l_Lean_PersistentHashMap_findEntryAtAux___redArg___closed__0));
v___x_927_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_916_, v_keys_917_, v_vals_918_, v_k_921_, v___x_922_, v___f_926_, v_i_923_);
return v___x_927_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___boxed(lean_object* v_00_u03b1_928_, lean_object* v_00_u03b2_929_, lean_object* v_inst_930_, lean_object* v_keys_931_, lean_object* v_vals_932_, lean_object* v_heq_933_, lean_object* v_i_934_, lean_object* v_k_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l_Lean_PersistentHashMap_findEntryAtAux(v_00_u03b1_928_, v_00_u03b2_929_, v_inst_930_, v_keys_931_, v_vals_932_, v_heq_933_, v_i_934_, v_k_935_);
lean_dec(v_i_934_);
lean_dec_ref(v_vals_932_);
lean_dec_ref(v_keys_931_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___redArg___lam__0(lean_object* v_k_937_, lean_object* v_v_938_){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_939_, 0, v_k_937_);
lean_ctor_set(v___x_939_, 1, v_v_938_);
v___x_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___redArg(lean_object* v_inst_942_, lean_object* v_x_943_, size_t v_x_944_, lean_object* v_x_945_){
_start:
{
if (lean_ptr_tag(v_x_943_) == 0)
{
lean_object* v_es_946_; lean_object* v___x_947_; size_t v___x_948_; size_t v___x_949_; lean_object* v_j_950_; lean_object* v___x_951_; 
v_es_946_ = lean_ctor_get(v_x_943_, 0);
lean_inc_ref(v_es_946_);
lean_dec_ref_known(v_x_943_, 1);
v___x_947_ = lean_box(2);
v___x_948_ = ((size_t)31ULL);
v___x_949_ = lean_usize_land(v_x_944_, v___x_948_);
v_j_950_ = lean_usize_to_nat(v___x_949_);
v___x_951_ = lean_array_get(v___x_947_, v_es_946_, v_j_950_);
lean_dec(v_j_950_);
lean_dec_ref(v_es_946_);
switch(lean_obj_tag(v___x_951_))
{
case 0:
{
lean_object* v_key_952_; lean_object* v_val_953_; lean_object* v___x_954_; uint8_t v___x_955_; 
v_key_952_ = lean_ctor_get(v___x_951_, 0);
lean_inc_n(v_key_952_, 2);
v_val_953_ = lean_ctor_get(v___x_951_, 1);
lean_inc(v_val_953_);
lean_dec_ref_known(v___x_951_, 2);
v___x_954_ = lean_apply_2(v_inst_942_, v_x_945_, v_key_952_);
v___x_955_ = lean_unbox(v___x_954_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; 
lean_dec(v_val_953_);
lean_dec(v_key_952_);
v___x_956_ = lean_box(0);
return v___x_956_;
}
else
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_957_, 0, v_key_952_);
lean_ctor_set(v___x_957_, 1, v_val_953_);
v___x_958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_958_, 0, v___x_957_);
return v___x_958_;
}
}
case 1:
{
lean_object* v_node_959_; size_t v___x_960_; size_t v___x_961_; 
v_node_959_ = lean_ctor_get(v___x_951_, 0);
lean_inc(v_node_959_);
lean_dec_ref_known(v___x_951_, 1);
v___x_960_ = ((size_t)5ULL);
v___x_961_ = lean_usize_shift_right(v_x_944_, v___x_960_);
v_x_943_ = v_node_959_;
v_x_944_ = v___x_961_;
goto _start;
}
case 2:
{
lean_object* v___x_963_; 
lean_dec(v_x_945_);
lean_dec_ref(v_inst_942_);
v___x_963_ = lean_box(0);
return v___x_963_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_964_; lean_object* v_vs_965_; lean_object* v___f_966_; lean_object* v___x_967_; size_t v_i_968_; lean_object* v___x_969_; 
v_ks_964_ = lean_ctor_get(v_x_943_, 0);
lean_inc_ref(v_ks_964_);
v_vs_965_ = lean_ctor_get(v_x_943_, 1);
lean_inc_ref(v_vs_965_);
lean_dec_ref_known(v_x_943_, 2);
v___f_966_ = ((lean_object*)(l_Lean_PersistentHashMap_findEntryAux___redArg___closed__0));
v___x_967_ = lean_box(0);
v_i_968_ = ((size_t)0ULL);
v___x_969_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_942_, v_ks_964_, v_vs_965_, v_x_945_, v___x_967_, v___f_966_, v_i_968_);
lean_dec_ref(v_vs_965_);
lean_dec_ref(v_ks_964_);
return v___x_969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___redArg___boxed(lean_object* v_inst_970_, lean_object* v_x_971_, lean_object* v_x_972_, lean_object* v_x_973_){
_start:
{
size_t v_x_142__boxed_974_; lean_object* v_res_975_; 
v_x_142__boxed_974_ = lean_unbox_usize(v_x_972_);
lean_dec(v_x_972_);
v_res_975_ = l_Lean_PersistentHashMap_findEntryAux___redArg(v_inst_970_, v_x_971_, v_x_142__boxed_974_, v_x_973_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux(lean_object* v_00_u03b1_976_, lean_object* v_00_u03b2_977_, lean_object* v_inst_978_, lean_object* v_x_979_, size_t v_x_980_, lean_object* v_x_981_){
_start:
{
lean_object* v___x_982_; 
lean_inc_ref(v_x_979_);
v___x_982_ = l_Lean_PersistentHashMap_findEntryAux___redArg(v_inst_978_, v_x_979_, v_x_980_, v_x_981_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___boxed(lean_object* v_00_u03b1_983_, lean_object* v_00_u03b2_984_, lean_object* v_inst_985_, lean_object* v_x_986_, lean_object* v_x_987_, lean_object* v_x_988_){
_start:
{
size_t v_x_199__boxed_989_; lean_object* v_res_990_; 
v_x_199__boxed_989_ = lean_unbox_usize(v_x_987_);
lean_dec(v_x_987_);
v_res_990_ = l_Lean_PersistentHashMap_findEntryAux(v_00_u03b1_983_, v_00_u03b2_984_, v_inst_985_, v_x_986_, v_x_199__boxed_989_, v_x_988_);
lean_dec_ref(v_x_986_);
return v_res_990_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___redArg(lean_object* v_x_991_, lean_object* v_x_992_, lean_object* v_x_993_, lean_object* v_x_994_){
_start:
{
lean_object* v___x_995_; uint64_t v___x_996_; size_t v___x_997_; lean_object* v___x_998_; 
lean_inc(v_x_994_);
v___x_995_ = lean_apply_1(v_x_992_, v_x_994_);
v___x_996_ = lean_unbox_uint64(v___x_995_);
lean_dec_ref(v___x_995_);
v___x_997_ = lean_uint64_to_usize(v___x_996_);
lean_inc_ref(v_x_993_);
v___x_998_ = l_Lean_PersistentHashMap_findEntryAux___redArg(v_x_991_, v_x_993_, v___x_997_, v_x_994_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___redArg___boxed(lean_object* v_x_999_, lean_object* v_x_1000_, lean_object* v_x_1001_, lean_object* v_x_1002_){
_start:
{
lean_object* v_res_1003_; 
v_res_1003_ = l_Lean_PersistentHashMap_findEntry_x3f___redArg(v_x_999_, v_x_1000_, v_x_1001_, v_x_1002_);
lean_dec_ref(v_x_1001_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f(lean_object* v_00_u03b1_1004_, lean_object* v_00_u03b2_1005_, lean_object* v_x_1006_, lean_object* v_x_1007_, lean_object* v_x_1008_, lean_object* v_x_1009_){
_start:
{
lean_object* v___x_1010_; 
v___x_1010_ = l_Lean_PersistentHashMap_findEntry_x3f___redArg(v_x_1006_, v_x_1007_, v_x_1008_, v_x_1009_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___boxed(lean_object* v_00_u03b1_1011_, lean_object* v_00_u03b2_1012_, lean_object* v_x_1013_, lean_object* v_x_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_){
_start:
{
lean_object* v_res_1017_; 
v_res_1017_ = l_Lean_PersistentHashMap_findEntry_x3f(v_00_u03b1_1011_, v_00_u03b2_1012_, v_x_1013_, v_x_1014_, v_x_1015_, v_x_1016_);
lean_dec_ref(v_x_1015_);
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg___lam__0(lean_object* v_k_1018_, lean_object* v_x_1019_){
_start:
{
lean_inc(v_k_1018_);
return v_k_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg___lam__0___boxed(lean_object* v_k_1020_, lean_object* v_x_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l_Lean_PersistentHashMap_findKeyDAtAux___redArg___lam__0(v_k_1020_, v_x_1021_);
lean_dec(v_x_1021_);
lean_dec(v_k_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg(lean_object* v_inst_1024_, lean_object* v_keys_1025_, lean_object* v_vals_1026_, lean_object* v_i_1027_, lean_object* v_k_1028_, lean_object* v_k_u2080_1029_){
_start:
{
size_t v_i_1030_; lean_object* v___x_1031_; uint8_t v___x_1032_; 
v_i_1030_ = lean_usize_of_nat(v_i_1027_);
v___x_1031_ = lean_usize_to_nat(v_i_1030_);
v___x_1032_ = lean_nat_dec_eq(v___x_1031_, v_i_1027_);
lean_dec(v___x_1031_);
if (v___x_1032_ == 0)
{
lean_dec(v_k_1028_);
lean_dec_ref(v_inst_1024_);
lean_inc(v_k_u2080_1029_);
return v_k_u2080_1029_;
}
else
{
lean_object* v___f_1033_; lean_object* v___x_1034_; 
v___f_1033_ = ((lean_object*)(l_Lean_PersistentHashMap_findKeyDAtAux___redArg___closed__0));
v___x_1034_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_1024_, v_keys_1025_, v_vals_1026_, v_k_1028_, v_k_u2080_1029_, v___f_1033_, v_i_1030_);
return v___x_1034_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___redArg___boxed(lean_object* v_inst_1035_, lean_object* v_keys_1036_, lean_object* v_vals_1037_, lean_object* v_i_1038_, lean_object* v_k_1039_, lean_object* v_k_u2080_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_Lean_PersistentHashMap_findKeyDAtAux___redArg(v_inst_1035_, v_keys_1036_, v_vals_1037_, v_i_1038_, v_k_1039_, v_k_u2080_1040_);
lean_dec(v_k_u2080_1040_);
lean_dec(v_i_1038_);
lean_dec_ref(v_vals_1037_);
lean_dec_ref(v_keys_1036_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux(lean_object* v_00_u03b1_1042_, lean_object* v_00_u03b2_1043_, lean_object* v_inst_1044_, lean_object* v_keys_1045_, lean_object* v_vals_1046_, lean_object* v_heq_1047_, lean_object* v_i_1048_, lean_object* v_k_1049_, lean_object* v_k_u2080_1050_){
_start:
{
size_t v_i_1051_; lean_object* v___x_1052_; uint8_t v___x_1053_; 
v_i_1051_ = lean_usize_of_nat(v_i_1048_);
v___x_1052_ = lean_usize_to_nat(v_i_1051_);
v___x_1053_ = lean_nat_dec_eq(v___x_1052_, v_i_1048_);
lean_dec(v___x_1052_);
if (v___x_1053_ == 0)
{
lean_dec(v_k_1049_);
lean_dec_ref(v_inst_1044_);
lean_inc(v_k_u2080_1050_);
return v_k_u2080_1050_;
}
else
{
lean_object* v___f_1054_; lean_object* v___x_1055_; 
v___f_1054_ = ((lean_object*)(l_Lean_PersistentHashMap_findKeyDAtAux___redArg___closed__0));
v___x_1055_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_1044_, v_keys_1045_, v_vals_1046_, v_k_1049_, v_k_u2080_1050_, v___f_1054_, v_i_1051_);
return v___x_1055_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___boxed(lean_object* v_00_u03b1_1056_, lean_object* v_00_u03b2_1057_, lean_object* v_inst_1058_, lean_object* v_keys_1059_, lean_object* v_vals_1060_, lean_object* v_heq_1061_, lean_object* v_i_1062_, lean_object* v_k_1063_, lean_object* v_k_u2080_1064_){
_start:
{
lean_object* v_res_1065_; 
v_res_1065_ = l_Lean_PersistentHashMap_findKeyDAtAux(v_00_u03b1_1056_, v_00_u03b2_1057_, v_inst_1058_, v_keys_1059_, v_vals_1060_, v_heq_1061_, v_i_1062_, v_k_1063_, v_k_u2080_1064_);
lean_dec(v_k_u2080_1064_);
lean_dec(v_i_1062_);
lean_dec_ref(v_vals_1060_);
lean_dec_ref(v_keys_1059_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg___lam__0(lean_object* v_k_1066_, lean_object* v_x_1067_){
_start:
{
lean_inc(v_k_1066_);
return v_k_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg___lam__0___boxed(lean_object* v_k_1068_, lean_object* v_x_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l_Lean_PersistentHashMap_findKeyDAux___redArg___lam__0(v_k_1068_, v_x_1069_);
lean_dec(v_x_1069_);
lean_dec(v_k_1068_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg(lean_object* v_inst_1072_, lean_object* v_x_1073_, size_t v_x_1074_, lean_object* v_x_1075_, lean_object* v_x_1076_){
_start:
{
if (lean_ptr_tag(v_x_1073_) == 0)
{
lean_object* v_es_1077_; lean_object* v___x_1078_; size_t v___x_1079_; size_t v___x_1080_; lean_object* v_j_1081_; lean_object* v___x_1082_; 
v_es_1077_ = lean_ctor_get(v_x_1073_, 0);
lean_inc_ref(v_es_1077_);
lean_dec_ref_known(v_x_1073_, 1);
v___x_1078_ = lean_box(2);
v___x_1079_ = ((size_t)31ULL);
v___x_1080_ = lean_usize_land(v_x_1074_, v___x_1079_);
v_j_1081_ = lean_usize_to_nat(v___x_1080_);
v___x_1082_ = lean_array_get(v___x_1078_, v_es_1077_, v_j_1081_);
lean_dec(v_j_1081_);
lean_dec_ref(v_es_1077_);
switch(lean_obj_tag(v___x_1082_))
{
case 0:
{
lean_object* v_key_1083_; lean_object* v___x_1084_; uint8_t v___x_1085_; 
v_key_1083_ = lean_ctor_get(v___x_1082_, 0);
lean_inc_n(v_key_1083_, 2);
lean_dec_ref_known(v___x_1082_, 2);
v___x_1084_ = lean_apply_2(v_inst_1072_, v_x_1075_, v_key_1083_);
v___x_1085_ = lean_unbox(v___x_1084_);
if (v___x_1085_ == 0)
{
lean_dec(v_key_1083_);
lean_inc(v_x_1076_);
return v_x_1076_;
}
else
{
return v_key_1083_;
}
}
case 1:
{
lean_object* v_node_1086_; size_t v___x_1087_; size_t v___x_1088_; 
v_node_1086_ = lean_ctor_get(v___x_1082_, 0);
lean_inc(v_node_1086_);
lean_dec_ref_known(v___x_1082_, 1);
v___x_1087_ = ((size_t)5ULL);
v___x_1088_ = lean_usize_shift_right(v_x_1074_, v___x_1087_);
v_x_1073_ = v_node_1086_;
v_x_1074_ = v___x_1088_;
goto _start;
}
case 2:
{
lean_dec(v_x_1075_);
lean_dec_ref(v_inst_1072_);
lean_inc(v_x_1076_);
return v_x_1076_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1090_; lean_object* v_vs_1091_; lean_object* v___f_1092_; size_t v_i_1093_; lean_object* v___x_1094_; 
v_ks_1090_ = lean_ctor_get(v_x_1073_, 0);
lean_inc_ref(v_ks_1090_);
v_vs_1091_ = lean_ctor_get(v_x_1073_, 1);
lean_inc_ref(v_vs_1091_);
lean_dec_ref_known(v_x_1073_, 2);
v___f_1092_ = ((lean_object*)(l_Lean_PersistentHashMap_findKeyDAux___redArg___closed__0));
v_i_1093_ = ((size_t)0ULL);
v___x_1094_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_1072_, v_ks_1090_, v_vs_1091_, v_x_1075_, v_x_1076_, v___f_1092_, v_i_1093_);
lean_dec_ref(v_vs_1091_);
lean_dec_ref(v_ks_1090_);
return v___x_1094_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg___boxed(lean_object* v_inst_1095_, lean_object* v_x_1096_, lean_object* v_x_1097_, lean_object* v_x_1098_, lean_object* v_x_1099_){
_start:
{
size_t v_x_128__boxed_1100_; lean_object* v_res_1101_; 
v_x_128__boxed_1100_ = lean_unbox_usize(v_x_1097_);
lean_dec(v_x_1097_);
v_res_1101_ = l_Lean_PersistentHashMap_findKeyDAux___redArg(v_inst_1095_, v_x_1096_, v_x_128__boxed_1100_, v_x_1098_, v_x_1099_);
lean_dec(v_x_1099_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux(lean_object* v_00_u03b1_1102_, lean_object* v_00_u03b2_1103_, lean_object* v_inst_1104_, lean_object* v_x_1105_, size_t v_x_1106_, lean_object* v_x_1107_, lean_object* v_x_1108_){
_start:
{
lean_object* v___x_1109_; 
v___x_1109_ = l_Lean_PersistentHashMap_findKeyDAux___redArg(v_inst_1104_, v_x_1105_, v_x_1106_, v_x_1107_, v_x_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___boxed(lean_object* v_00_u03b1_1110_, lean_object* v_00_u03b2_1111_, lean_object* v_inst_1112_, lean_object* v_x_1113_, lean_object* v_x_1114_, lean_object* v_x_1115_, lean_object* v_x_1116_){
_start:
{
size_t v_x_177__boxed_1117_; lean_object* v_res_1118_; 
v_x_177__boxed_1117_ = lean_unbox_usize(v_x_1114_);
lean_dec(v_x_1114_);
v_res_1118_ = l_Lean_PersistentHashMap_findKeyDAux(v_00_u03b1_1110_, v_00_u03b2_1111_, v_inst_1112_, v_x_1113_, v_x_177__boxed_1117_, v_x_1115_, v_x_1116_);
lean_dec(v_x_1116_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyD___redArg(lean_object* v_x_1119_, lean_object* v_x_1120_, lean_object* v_m_1121_, lean_object* v_a_1122_, lean_object* v_a_u2080_1123_){
_start:
{
lean_object* v___x_1124_; uint64_t v___x_1125_; size_t v___x_1126_; lean_object* v___x_1127_; 
lean_inc(v_a_1122_);
v___x_1124_ = lean_apply_1(v_x_1120_, v_a_1122_);
v___x_1125_ = lean_unbox_uint64(v___x_1124_);
lean_dec_ref(v___x_1124_);
v___x_1126_ = lean_uint64_to_usize(v___x_1125_);
v___x_1127_ = l_Lean_PersistentHashMap_findKeyDAux___redArg(v_x_1119_, v_m_1121_, v___x_1126_, v_a_1122_, v_a_u2080_1123_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyD___redArg___boxed(lean_object* v_x_1128_, lean_object* v_x_1129_, lean_object* v_m_1130_, lean_object* v_a_1131_, lean_object* v_a_u2080_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Lean_PersistentHashMap_findKeyD___redArg(v_x_1128_, v_x_1129_, v_m_1130_, v_a_1131_, v_a_u2080_1132_);
lean_dec(v_a_u2080_1132_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyD(lean_object* v_00_u03b1_1134_, lean_object* v_00_u03b2_1135_, lean_object* v_x_1136_, lean_object* v_x_1137_, lean_object* v_m_1138_, lean_object* v_a_1139_, lean_object* v_a_u2080_1140_){
_start:
{
lean_object* v___x_1141_; uint64_t v___x_1142_; size_t v___x_1143_; lean_object* v___x_1144_; 
lean_inc(v_a_1139_);
v___x_1141_ = lean_apply_1(v_x_1137_, v_a_1139_);
v___x_1142_ = lean_unbox_uint64(v___x_1141_);
lean_dec_ref(v___x_1141_);
v___x_1143_ = lean_uint64_to_usize(v___x_1142_);
v___x_1144_ = l_Lean_PersistentHashMap_findKeyDAux___redArg(v_x_1136_, v_m_1138_, v___x_1143_, v_a_1139_, v_a_u2080_1140_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyD___boxed(lean_object* v_00_u03b1_1145_, lean_object* v_00_u03b2_1146_, lean_object* v_x_1147_, lean_object* v_x_1148_, lean_object* v_m_1149_, lean_object* v_a_1150_, lean_object* v_a_u2080_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_PersistentHashMap_findKeyD(v_00_u03b1_1145_, v_00_u03b2_1146_, v_x_1147_, v_x_1148_, v_m_1149_, v_a_1150_, v_a_u2080_1151_);
lean_dec(v_a_u2080_1151_);
return v_res_1152_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___redArg___lam__0(uint8_t v___x_1153_, lean_object* v_x_1154_, lean_object* v_x_1155_){
_start:
{
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___redArg___lam__0___boxed(lean_object* v___x_1156_, lean_object* v_x_1157_, lean_object* v_x_1158_){
_start:
{
uint8_t v___x_35__boxed_1159_; uint8_t v_res_1160_; lean_object* v_r_1161_; 
v___x_35__boxed_1159_ = lean_unbox(v___x_1156_);
v_res_1160_ = l_Lean_PersistentHashMap_containsAtAux___redArg___lam__0(v___x_35__boxed_1159_, v_x_1157_, v_x_1158_);
lean_dec(v_x_1158_);
lean_dec(v_x_1157_);
v_r_1161_ = lean_box(v_res_1160_);
return v_r_1161_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___redArg(lean_object* v_inst_1162_, lean_object* v_keys_1163_, lean_object* v_vals_1164_, lean_object* v_i_1165_, lean_object* v_k_1166_){
_start:
{
uint8_t v___x_1167_; size_t v_i_1168_; lean_object* v___x_1169_; uint8_t v___x_1170_; 
v___x_1167_ = 0;
v_i_1168_ = lean_usize_of_nat(v_i_1165_);
v___x_1169_ = lean_usize_to_nat(v_i_1168_);
v___x_1170_ = lean_nat_dec_eq(v___x_1169_, v_i_1165_);
lean_dec(v___x_1169_);
if (v___x_1170_ == 0)
{
lean_dec(v_k_1166_);
lean_dec_ref(v_inst_1162_);
return v___x_1167_;
}
else
{
lean_object* v___x_1171_; lean_object* v___f_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; 
v___x_1171_ = lean_box(v___x_1170_);
v___f_1172_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_containsAtAux___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1172_, 0, v___x_1171_);
v___x_1173_ = lean_box(v___x_1167_);
v___x_1174_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_1162_, v_keys_1163_, v_vals_1164_, v_k_1166_, v___x_1173_, v___f_1172_, v_i_1168_);
lean_dec(v___x_1173_);
v___x_1175_ = lean_unbox(v___x_1174_);
lean_dec(v___x_1174_);
return v___x_1175_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___redArg___boxed(lean_object* v_inst_1176_, lean_object* v_keys_1177_, lean_object* v_vals_1178_, lean_object* v_i_1179_, lean_object* v_k_1180_){
_start:
{
uint8_t v_res_1181_; lean_object* v_r_1182_; 
v_res_1181_ = l_Lean_PersistentHashMap_containsAtAux___redArg(v_inst_1176_, v_keys_1177_, v_vals_1178_, v_i_1179_, v_k_1180_);
lean_dec(v_i_1179_);
lean_dec_ref(v_vals_1178_);
lean_dec_ref(v_keys_1177_);
v_r_1182_ = lean_box(v_res_1181_);
return v_r_1182_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux(lean_object* v_00_u03b1_1183_, lean_object* v_00_u03b2_1184_, lean_object* v_inst_1185_, lean_object* v_keys_1186_, lean_object* v_vals_1187_, lean_object* v_heq_1188_, lean_object* v_i_1189_, lean_object* v_k_1190_){
_start:
{
uint8_t v___x_1191_; size_t v_i_1192_; lean_object* v___x_1193_; uint8_t v___x_1194_; 
v___x_1191_ = 0;
v_i_1192_ = lean_usize_of_nat(v_i_1189_);
v___x_1193_ = lean_usize_to_nat(v_i_1192_);
v___x_1194_ = lean_nat_dec_eq(v___x_1193_, v_i_1189_);
lean_dec(v___x_1193_);
if (v___x_1194_ == 0)
{
lean_dec(v_k_1190_);
lean_dec_ref(v_inst_1185_);
return v___x_1191_;
}
else
{
lean_object* v___x_1195_; lean_object* v___f_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; 
v___x_1195_ = lean_box(v___x_1194_);
v___f_1196_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_containsAtAux___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1196_, 0, v___x_1195_);
v___x_1197_ = lean_box(v___x_1191_);
v___x_1198_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_1185_, v_keys_1186_, v_vals_1187_, v_k_1190_, v___x_1197_, v___f_1196_, v_i_1192_);
lean_dec(v___x_1197_);
v___x_1199_ = lean_unbox(v___x_1198_);
lean_dec(v___x_1198_);
return v___x_1199_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___boxed(lean_object* v_00_u03b1_1200_, lean_object* v_00_u03b2_1201_, lean_object* v_inst_1202_, lean_object* v_keys_1203_, lean_object* v_vals_1204_, lean_object* v_heq_1205_, lean_object* v_i_1206_, lean_object* v_k_1207_){
_start:
{
uint8_t v_res_1208_; lean_object* v_r_1209_; 
v_res_1208_ = l_Lean_PersistentHashMap_containsAtAux(v_00_u03b1_1200_, v_00_u03b2_1201_, v_inst_1202_, v_keys_1203_, v_vals_1204_, v_heq_1205_, v_i_1206_, v_k_1207_);
lean_dec(v_i_1206_);
lean_dec_ref(v_vals_1204_);
lean_dec_ref(v_keys_1203_);
v_r_1209_ = lean_box(v_res_1208_);
return v_r_1209_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___redArg___lam__0(lean_object* v_x_1210_, lean_object* v_x_1211_){
_start:
{
uint8_t v___x_1212_; 
v___x_1212_ = 1;
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___redArg___lam__0___boxed(lean_object* v_x_1213_, lean_object* v_x_1214_){
_start:
{
uint8_t v_res_1215_; lean_object* v_r_1216_; 
v_res_1215_ = l_Lean_PersistentHashMap_containsAux___redArg___lam__0(v_x_1213_, v_x_1214_);
lean_dec(v_x_1214_);
lean_dec(v_x_1213_);
v_r_1216_ = lean_box(v_res_1215_);
return v_r_1216_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___redArg(lean_object* v_inst_1218_, lean_object* v_x_1219_, size_t v_x_1220_, lean_object* v_x_1221_){
_start:
{
if (lean_ptr_tag(v_x_1219_) == 0)
{
lean_object* v_es_1222_; lean_object* v___x_1223_; size_t v___x_1224_; size_t v___x_1225_; lean_object* v_j_1226_; lean_object* v___x_1227_; 
v_es_1222_ = lean_ctor_get(v_x_1219_, 0);
lean_inc_ref(v_es_1222_);
lean_dec_ref_known(v_x_1219_, 1);
v___x_1223_ = lean_box(2);
v___x_1224_ = ((size_t)31ULL);
v___x_1225_ = lean_usize_land(v_x_1220_, v___x_1224_);
v_j_1226_ = lean_usize_to_nat(v___x_1225_);
v___x_1227_ = lean_array_get(v___x_1223_, v_es_1222_, v_j_1226_);
lean_dec(v_j_1226_);
lean_dec_ref(v_es_1222_);
switch(lean_obj_tag(v___x_1227_))
{
case 0:
{
lean_object* v_key_1228_; lean_object* v___x_1229_; uint8_t v___x_1230_; 
v_key_1228_ = lean_ctor_get(v___x_1227_, 0);
lean_inc(v_key_1228_);
lean_dec_ref_known(v___x_1227_, 2);
v___x_1229_ = lean_apply_2(v_inst_1218_, v_x_1221_, v_key_1228_);
v___x_1230_ = lean_unbox(v___x_1229_);
return v___x_1230_;
}
case 1:
{
lean_object* v_node_1231_; size_t v___x_1232_; size_t v___x_1233_; 
v_node_1231_ = lean_ctor_get(v___x_1227_, 0);
lean_inc(v_node_1231_);
lean_dec_ref_known(v___x_1227_, 1);
v___x_1232_ = ((size_t)5ULL);
v___x_1233_ = lean_usize_shift_right(v_x_1220_, v___x_1232_);
v_x_1219_ = v_node_1231_;
v_x_1220_ = v___x_1233_;
goto _start;
}
case 2:
{
uint8_t v___x_1235_; 
lean_dec(v_x_1221_);
lean_dec_ref(v_inst_1218_);
v___x_1235_ = 0;
return v___x_1235_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1236_; lean_object* v_vs_1237_; lean_object* v___f_1238_; uint8_t v___x_1239_; size_t v_i_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; uint8_t v___x_1243_; 
v_ks_1236_ = lean_ctor_get(v_x_1219_, 0);
lean_inc_ref(v_ks_1236_);
v_vs_1237_ = lean_ctor_get(v_x_1219_, 1);
lean_inc_ref(v_vs_1237_);
lean_dec_ref_known(v_x_1219_, 2);
v___f_1238_ = ((lean_object*)(l_Lean_PersistentHashMap_containsAux___redArg___closed__0));
v___x_1239_ = 0;
v_i_1240_ = ((size_t)0ULL);
v___x_1241_ = lean_box(v___x_1239_);
v___x_1242_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___redArg(v_inst_1218_, v_ks_1236_, v_vs_1237_, v_x_1221_, v___x_1241_, v___f_1238_, v_i_1240_);
lean_dec(v___x_1241_);
lean_dec_ref(v_vs_1237_);
lean_dec_ref(v_ks_1236_);
v___x_1243_ = lean_unbox(v___x_1242_);
lean_dec(v___x_1242_);
return v___x_1243_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___redArg___boxed(lean_object* v_inst_1244_, lean_object* v_x_1245_, lean_object* v_x_1246_, lean_object* v_x_1247_){
_start:
{
size_t v_x_132__boxed_1248_; uint8_t v_res_1249_; lean_object* v_r_1250_; 
v_x_132__boxed_1248_ = lean_unbox_usize(v_x_1246_);
lean_dec(v_x_1246_);
v_res_1249_ = l_Lean_PersistentHashMap_containsAux___redArg(v_inst_1244_, v_x_1245_, v_x_132__boxed_1248_, v_x_1247_);
v_r_1250_ = lean_box(v_res_1249_);
return v_r_1250_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux(lean_object* v_00_u03b1_1251_, lean_object* v_00_u03b2_1252_, lean_object* v_inst_1253_, lean_object* v_x_1254_, size_t v_x_1255_, lean_object* v_x_1256_){
_start:
{
uint8_t v___x_1257_; 
v___x_1257_ = l_Lean_PersistentHashMap_containsAux___redArg(v_inst_1253_, v_x_1254_, v_x_1255_, v_x_1256_);
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___boxed(lean_object* v_00_u03b1_1258_, lean_object* v_00_u03b2_1259_, lean_object* v_inst_1260_, lean_object* v_x_1261_, lean_object* v_x_1262_, lean_object* v_x_1263_){
_start:
{
size_t v_x_186__boxed_1264_; uint8_t v_res_1265_; lean_object* v_r_1266_; 
v_x_186__boxed_1264_ = lean_unbox_usize(v_x_1262_);
lean_dec(v_x_1262_);
v_res_1265_ = l_Lean_PersistentHashMap_containsAux(v_00_u03b1_1258_, v_00_u03b2_1259_, v_inst_1260_, v_x_1261_, v_x_186__boxed_1264_, v_x_1263_);
v_r_1266_ = lean_box(v_res_1265_);
return v_r_1266_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___redArg(lean_object* v_inst_1267_, lean_object* v_inst_1268_, lean_object* v_x_1269_, lean_object* v_x_1270_){
_start:
{
lean_object* v___x_1271_; uint64_t v___x_1272_; size_t v___x_1273_; uint8_t v___x_1274_; 
lean_inc(v_x_1270_);
v___x_1271_ = lean_apply_1(v_inst_1268_, v_x_1270_);
v___x_1272_ = lean_unbox_uint64(v___x_1271_);
lean_dec_ref(v___x_1271_);
v___x_1273_ = lean_uint64_to_usize(v___x_1272_);
v___x_1274_ = l_Lean_PersistentHashMap_containsAux___redArg(v_inst_1267_, v_x_1269_, v___x_1273_, v_x_1270_);
return v___x_1274_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___redArg___boxed(lean_object* v_inst_1275_, lean_object* v_inst_1276_, lean_object* v_x_1277_, lean_object* v_x_1278_){
_start:
{
uint8_t v_res_1279_; lean_object* v_r_1280_; 
v_res_1279_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_1275_, v_inst_1276_, v_x_1277_, v_x_1278_);
v_r_1280_ = lean_box(v_res_1279_);
return v_r_1280_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains(lean_object* v_00_u03b1_1281_, lean_object* v_00_u03b2_1282_, lean_object* v_inst_1283_, lean_object* v_inst_1284_, lean_object* v_x_1285_, lean_object* v_x_1286_){
_start:
{
uint8_t v___x_1287_; 
v___x_1287_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_1283_, v_inst_1284_, v_x_1285_, v_x_1286_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___boxed(lean_object* v_00_u03b1_1288_, lean_object* v_00_u03b2_1289_, lean_object* v_inst_1290_, lean_object* v_inst_1291_, lean_object* v_x_1292_, lean_object* v_x_1293_){
_start:
{
uint8_t v_res_1294_; lean_object* v_r_1295_; 
v_res_1294_ = l_Lean_PersistentHashMap_contains(v_00_u03b1_1288_, v_00_u03b2_1289_, v_inst_1290_, v_inst_1291_, v_x_1292_, v_x_1293_);
v_r_1295_ = lean_box(v_res_1294_);
return v_r_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryEntries___redArg(lean_object* v_a_1296_, lean_object* v_i_1297_, lean_object* v_acc_1298_){
_start:
{
lean_object* v___x_1299_; uint8_t v___x_1300_; 
v___x_1299_ = lean_array_get_size(v_a_1296_);
v___x_1300_ = lean_nat_dec_lt(v_i_1297_, v___x_1299_);
if (v___x_1300_ == 0)
{
lean_dec(v_i_1297_);
return v_acc_1298_;
}
else
{
lean_object* v___x_1301_; 
v___x_1301_ = lean_array_fget(v_a_1296_, v_i_1297_);
switch(lean_obj_tag(v___x_1301_))
{
case 0:
{
if (!lean_is_scalar(v_acc_1298_))
{
lean_object* v___x_1315_; 
lean_dec_ref_known(v_acc_1298_, 1);
lean_dec_ref_known(v___x_1301_, 2);
lean_dec(v_i_1297_);
v___x_1315_ = lean_box(0);
return v___x_1315_;
}
else
{
lean_object* v_key_1302_; lean_object* v_val_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1314_; 
v_key_1302_ = lean_ctor_get(v___x_1301_, 0);
v_val_1303_ = lean_ctor_get(v___x_1301_, 1);
v_isSharedCheck_1314_ = !lean_is_exclusive(v___x_1301_);
if (v_isSharedCheck_1314_ == 0)
{
v___x_1305_ = v___x_1301_;
v_isShared_1306_ = v_isSharedCheck_1314_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_val_1303_);
lean_inc(v_key_1302_);
lean_dec(v___x_1301_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1314_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1310_; 
v___x_1307_ = lean_unsigned_to_nat(1u);
v___x_1308_ = lean_nat_add(v_i_1297_, v___x_1307_);
lean_dec(v_i_1297_);
if (v_isShared_1306_ == 0)
{
v___x_1310_ = v___x_1305_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_key_1302_);
lean_ctor_set(v_reuseFailAlloc_1313_, 1, v_val_1303_);
v___x_1310_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
lean_object* v___x_1311_; 
v___x_1311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1310_);
v_i_1297_ = v___x_1308_;
v_acc_1298_ = v___x_1311_;
goto _start;
}
}
}
}
case 1:
{
lean_object* v___x_1316_; 
lean_dec_ref_known(v___x_1301_, 1);
lean_dec(v_acc_1298_);
lean_dec(v_i_1297_);
v___x_1316_ = lean_box(0);
return v___x_1316_;
}
case 2:
{
lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1317_ = lean_unsigned_to_nat(1u);
v___x_1318_ = lean_nat_add(v_i_1297_, v___x_1317_);
lean_dec(v_i_1297_);
v_i_1297_ = v___x_1318_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryEntries___redArg___boxed(lean_object* v_a_1320_, lean_object* v_i_1321_, lean_object* v_acc_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_Lean_PersistentHashMap_isUnaryEntries___redArg(v_a_1320_, v_i_1321_, v_acc_1322_);
lean_dec_ref(v_a_1320_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryEntries(lean_object* v_00_u03b1_1324_, lean_object* v_00_u03b2_1325_, lean_object* v_a_1326_, lean_object* v_i_1327_, lean_object* v_acc_1328_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l_Lean_PersistentHashMap_isUnaryEntries___redArg(v_a_1326_, v_i_1327_, v_acc_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryEntries___boxed(lean_object* v_00_u03b1_1330_, lean_object* v_00_u03b2_1331_, lean_object* v_a_1332_, lean_object* v_i_1333_, lean_object* v_acc_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_Lean_PersistentHashMap_isUnaryEntries(v_00_u03b1_1330_, v_00_u03b2_1331_, v_a_1332_, v_i_1333_, v_acc_1334_);
lean_dec_ref(v_a_1332_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object* v_x_1336_){
_start:
{
if (lean_ptr_tag(v_x_1336_) == 0)
{
lean_object* v_es_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v_es_1337_ = lean_ctor_get(v_x_1336_, 0);
lean_inc_ref(v_es_1337_);
lean_dec_ref_known(v_x_1336_, 1);
v___x_1338_ = lean_unsigned_to_nat(0u);
v___x_1339_ = lean_box(0);
v___x_1340_ = l_Lean_PersistentHashMap_isUnaryEntries___redArg(v_es_1337_, v___x_1338_, v___x_1339_);
lean_dec_ref(v_es_1337_);
return v___x_1340_;
}
else
{
lean_object* v_ks_1341_; lean_object* v_vs_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1357_; 
v_ks_1341_ = lean_ctor_get(v_x_1336_, 0);
v_vs_1342_ = lean_ctor_get(v_x_1336_, 1);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_x_1336_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1344_ = v_x_1336_;
v_isShared_1345_ = v_isSharedCheck_1357_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_vs_1342_);
lean_inc(v_ks_1341_);
lean_dec(v_x_1336_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1357_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; uint8_t v___x_1348_; 
v___x_1346_ = lean_unsigned_to_nat(1u);
v___x_1347_ = lean_array_get_size(v_ks_1341_);
v___x_1348_ = lean_nat_dec_eq(v___x_1346_, v___x_1347_);
if (v___x_1348_ == 0)
{
lean_object* v___x_1349_; 
lean_del_object(v___x_1344_);
lean_dec_ref(v_vs_1342_);
lean_dec_ref(v_ks_1341_);
v___x_1349_ = lean_box(0);
return v___x_1349_;
}
else
{
lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1354_; 
v___x_1350_ = lean_unsigned_to_nat(0u);
v___x_1351_ = lean_array_fget(v_ks_1341_, v___x_1350_);
lean_dec_ref(v_ks_1341_);
v___x_1352_ = lean_array_fget(v_vs_1342_, v___x_1350_);
lean_dec_ref(v_vs_1342_);
if (v_isShared_1345_ == 0)
{
lean_ctor_set_tag(v___x_1344_, 0);
lean_ctor_set(v___x_1344_, 1, v___x_1352_);
lean_ctor_set(v___x_1344_, 0, v___x_1351_);
v___x_1354_ = v___x_1344_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1351_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v___x_1352_);
v___x_1354_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
lean_object* v___x_1355_; 
v___x_1355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1354_);
return v___x_1355_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isUnaryNode(lean_object* v_00_u03b1_1358_, lean_object* v_00_u03b2_1359_, lean_object* v_x_1360_){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_x_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___redArg(lean_object* v_inst_1362_, lean_object* v_x_1363_, size_t v_x_1364_, lean_object* v_x_1365_){
_start:
{
if (lean_ptr_tag(v_x_1363_) == 0)
{
lean_object* v_es_1366_; lean_object* v___x_1367_; size_t v___x_1368_; size_t v___x_1369_; lean_object* v_j_1370_; lean_object* v_entry_1371_; 
v_es_1366_ = lean_ctor_get(v_x_1363_, 0);
v___x_1367_ = lean_box(2);
v___x_1368_ = ((size_t)31ULL);
v___x_1369_ = lean_usize_land(v_x_1364_, v___x_1368_);
v_j_1370_ = lean_usize_to_nat(v___x_1369_);
v_entry_1371_ = lean_array_get(v___x_1367_, v_es_1366_, v_j_1370_);
switch(lean_obj_tag(v_entry_1371_))
{
case 0:
{
lean_object* v_key_1372_; lean_object* v___x_1373_; uint8_t v___x_1374_; 
v_key_1372_ = lean_ctor_get(v_entry_1371_, 0);
lean_inc(v_key_1372_);
lean_dec_ref_known(v_entry_1371_, 2);
v___x_1373_ = lean_apply_2(v_inst_1362_, v_x_1365_, v_key_1372_);
v___x_1374_ = lean_unbox(v___x_1373_);
if (v___x_1374_ == 0)
{
lean_dec(v_j_1370_);
return v_x_1363_;
}
else
{
lean_object* v___x_1376_; uint8_t v_isShared_1377_; uint8_t v_isSharedCheck_1382_; 
lean_inc_ref(v_es_1366_);
v_isSharedCheck_1382_ = !lean_is_exclusive(v_x_1363_);
if (v_isSharedCheck_1382_ == 0)
{
lean_object* v_unused_1383_; 
v_unused_1383_ = lean_ctor_get(v_x_1363_, 0);
lean_dec(v_unused_1383_);
v___x_1376_ = v_x_1363_;
v_isShared_1377_ = v_isSharedCheck_1382_;
goto v_resetjp_1375_;
}
else
{
lean_dec(v_x_1363_);
v___x_1376_ = lean_box(0);
v_isShared_1377_ = v_isSharedCheck_1382_;
goto v_resetjp_1375_;
}
v_resetjp_1375_:
{
lean_object* v___x_1378_; lean_object* v___x_1380_; 
v___x_1378_ = lean_array_set(v_es_1366_, v_j_1370_, v___x_1367_);
lean_dec(v_j_1370_);
if (v_isShared_1377_ == 0)
{
lean_ctor_set(v___x_1376_, 0, v___x_1378_);
v___x_1380_ = v___x_1376_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___x_1378_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return v___x_1380_;
}
}
}
}
case 1:
{
lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1418_; 
lean_inc_ref(v_es_1366_);
v_isSharedCheck_1418_ = !lean_is_exclusive(v_x_1363_);
if (v_isSharedCheck_1418_ == 0)
{
lean_object* v_unused_1419_; 
v_unused_1419_ = lean_ctor_get(v_x_1363_, 0);
lean_dec(v_unused_1419_);
v___x_1385_ = v_x_1363_;
v_isShared_1386_ = v_isSharedCheck_1418_;
goto v_resetjp_1384_;
}
else
{
lean_dec(v_x_1363_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1418_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
lean_object* v_node_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1417_; 
v_node_1387_ = lean_ctor_get(v_entry_1371_, 0);
v_isSharedCheck_1417_ = !lean_is_exclusive(v_entry_1371_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1389_ = v_entry_1371_;
v_isShared_1390_ = v_isSharedCheck_1417_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_node_1387_);
lean_dec(v_entry_1371_);
v___x_1389_ = lean_box(0);
v_isShared_1390_ = v_isSharedCheck_1417_;
goto v_resetjp_1388_;
}
v_resetjp_1388_:
{
size_t v___x_1391_; lean_object* v_entries_1392_; size_t v___x_1393_; lean_object* v_newNode_1394_; lean_object* v___x_1395_; 
v___x_1391_ = ((size_t)5ULL);
v_entries_1392_ = lean_array_set(v_es_1366_, v_j_1370_, v___x_1367_);
v___x_1393_ = lean_usize_shift_right(v_x_1364_, v___x_1391_);
v_newNode_1394_ = l_Lean_PersistentHashMap_eraseAux___redArg(v_inst_1362_, v_node_1387_, v___x_1393_, v_x_1365_);
lean_inc_ref(v_newNode_1394_);
v___x_1395_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_1394_);
if (!lean_is_scalar(v___x_1395_))
{
lean_object* v_val_1403_; lean_object* v_fst_1404_; lean_object* v_snd_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1416_; 
lean_dec_ref(v_newNode_1394_);
lean_del_object(v___x_1389_);
v_val_1403_ = lean_ctor_get(v___x_1395_, 0);
lean_inc(v_val_1403_);
lean_dec_ref_known(v___x_1395_, 1);
v_fst_1404_ = lean_ctor_get(v_val_1403_, 0);
v_snd_1405_ = lean_ctor_get(v_val_1403_, 1);
v_isSharedCheck_1416_ = !lean_is_exclusive(v_val_1403_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1407_ = v_val_1403_;
v_isShared_1408_ = v_isSharedCheck_1416_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_snd_1405_);
lean_inc(v_fst_1404_);
lean_dec(v_val_1403_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1416_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_fst_1404_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v_snd_1405_);
v___x_1410_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1411_; lean_object* v___x_1413_; 
v___x_1411_ = lean_array_set(v_entries_1392_, v_j_1370_, v___x_1410_);
lean_dec(v_j_1370_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set(v___x_1385_, 0, v___x_1411_);
v___x_1413_ = v___x_1385_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1411_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
}
}
else
{
lean_object* v___x_1397_; 
if (v_isShared_1390_ == 0)
{
lean_ctor_set(v___x_1389_, 0, v_newNode_1394_);
v___x_1397_ = v___x_1389_;
goto v_reusejp_1396_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v_newNode_1394_);
v___x_1397_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1396_;
}
v_reusejp_1396_:
{
lean_object* v___x_1398_; lean_object* v___x_1400_; 
v___x_1398_ = lean_array_set(v_entries_1392_, v_j_1370_, v___x_1397_);
lean_dec(v_j_1370_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set(v___x_1385_, 0, v___x_1398_);
v___x_1400_ = v___x_1385_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1398_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
}
}
}
case 2:
{
lean_dec(v_j_1370_);
lean_dec(v_x_1365_);
lean_dec_ref(v_inst_1362_);
return v_x_1363_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1420_; lean_object* v_vs_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1435_; 
v_ks_1420_ = lean_ctor_get(v_x_1363_, 0);
v_vs_1421_ = lean_ctor_get(v_x_1363_, 1);
v_isSharedCheck_1435_ = !lean_is_exclusive(v_x_1363_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1423_ = v_x_1363_;
v_isShared_1424_ = v_isSharedCheck_1435_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_vs_1421_);
lean_inc(v_ks_1420_);
lean_dec(v_x_1363_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1435_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___x_1425_; 
v___x_1425_ = l_Array_finIdxOf_x3f___redArg(v_inst_1362_, v_ks_1420_, v_x_1365_);
if (!lean_is_scalar(v___x_1425_))
{
lean_object* v_val_1429_; lean_object* v_keys_x27_1430_; lean_object* v_vals_x27_1431_; lean_object* v___x_1433_; 
v_val_1429_ = lean_ctor_get(v___x_1425_, 0);
lean_inc_n(v_val_1429_, 2);
lean_dec_ref_known(v___x_1425_, 1);
v_keys_x27_1430_ = l_Array_eraseIdx___redArg(v_ks_1420_, v_val_1429_);
v_vals_x27_1431_ = l_Array_eraseIdx___redArg(v_vs_1421_, v_val_1429_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 1, v_vals_x27_1431_);
lean_ctor_set(v___x_1423_, 0, v_keys_x27_1430_);
v___x_1433_ = v___x_1423_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v_keys_x27_1430_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_vals_x27_1431_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
return v___x_1433_;
}
}
else
{
lean_object* v___x_1427_; 
if (v_isShared_1424_ == 0)
{
v___x_1427_ = v___x_1423_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_ks_1420_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v_vs_1421_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
return v___x_1427_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___redArg___boxed(lean_object* v_inst_1436_, lean_object* v_x_1437_, lean_object* v_x_1438_, lean_object* v_x_1439_){
_start:
{
size_t v_x_194__boxed_1440_; lean_object* v_res_1441_; 
v_x_194__boxed_1440_ = lean_unbox_usize(v_x_1438_);
lean_dec(v_x_1438_);
v_res_1441_ = l_Lean_PersistentHashMap_eraseAux___redArg(v_inst_1436_, v_x_1437_, v_x_194__boxed_1440_, v_x_1439_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux(lean_object* v_00_u03b1_1442_, lean_object* v_00_u03b2_1443_, lean_object* v_inst_1444_, lean_object* v_x_1445_, size_t v_x_1446_, lean_object* v_x_1447_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_PersistentHashMap_eraseAux___redArg(v_inst_1444_, v_x_1445_, v_x_1446_, v_x_1447_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___boxed(lean_object* v_00_u03b1_1449_, lean_object* v_00_u03b2_1450_, lean_object* v_inst_1451_, lean_object* v_x_1452_, lean_object* v_x_1453_, lean_object* v_x_1454_){
_start:
{
size_t v_x_335__boxed_1455_; lean_object* v_res_1456_; 
v_x_335__boxed_1455_ = lean_unbox_usize(v_x_1453_);
lean_dec(v_x_1453_);
v_res_1456_ = l_Lean_PersistentHashMap_eraseAux(v_00_u03b1_1449_, v_00_u03b2_1450_, v_inst_1451_, v_x_1452_, v_x_335__boxed_1455_, v_x_1454_);
return v_res_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___redArg(lean_object* v_x_1457_, lean_object* v_x_1458_, lean_object* v_x_1459_, lean_object* v_x_1460_){
_start:
{
lean_object* v___x_1461_; uint64_t v___x_1462_; size_t v_h_1463_; lean_object* v___x_1464_; 
lean_inc(v_x_1460_);
v___x_1461_ = lean_apply_1(v_x_1458_, v_x_1460_);
v___x_1462_ = lean_unbox_uint64(v___x_1461_);
lean_dec_ref(v___x_1461_);
v_h_1463_ = lean_uint64_to_usize(v___x_1462_);
v___x_1464_ = l_Lean_PersistentHashMap_eraseAux___redArg(v_x_1457_, v_x_1459_, v_h_1463_, v_x_1460_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase(lean_object* v_00_u03b1_1465_, lean_object* v_00_u03b2_1466_, lean_object* v_x_1467_, lean_object* v_x_1468_, lean_object* v_x_1469_, lean_object* v_x_1470_){
_start:
{
lean_object* v___x_1471_; 
v___x_1471_ = l_Lean_PersistentHashMap_erase___redArg(v_x_1467_, v_x_1468_, v_x_1469_, v_x_1470_);
return v___x_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___redArg(lean_object* v_inst_1472_, lean_object* v_inst_1473_, lean_object* v_f_1474_, lean_object* v_x_1475_, size_t v_x_1476_, size_t v_x_1477_, lean_object* v_x_1478_){
_start:
{
if (lean_ptr_tag(v_x_1475_) == 0)
{
lean_object* v_es_1479_; size_t v___x_1480_; size_t v___x_1481_; lean_object* v_j_1482_; lean_object* v___x_1483_; uint8_t v___x_1484_; 
v_es_1479_ = lean_ctor_get(v_x_1475_, 0);
v___x_1480_ = ((size_t)31ULL);
v___x_1481_ = lean_usize_land(v_x_1476_, v___x_1480_);
v_j_1482_ = lean_usize_to_nat(v___x_1481_);
v___x_1483_ = lean_array_get_size(v_es_1479_);
v___x_1484_ = lean_nat_dec_lt(v_j_1482_, v___x_1483_);
if (v___x_1484_ == 0)
{
lean_dec(v_j_1482_);
lean_dec(v_x_1478_);
lean_dec_ref(v_f_1474_);
lean_dec_ref(v_inst_1473_);
lean_dec_ref(v_inst_1472_);
return v_x_1475_;
}
else
{
lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1554_; 
lean_inc_ref(v_es_1479_);
v_isSharedCheck_1554_ = !lean_is_exclusive(v_x_1475_);
if (v_isSharedCheck_1554_ == 0)
{
lean_object* v_unused_1555_; 
v_unused_1555_ = lean_ctor_get(v_x_1475_, 0);
lean_dec(v_unused_1555_);
v___x_1486_ = v_x_1475_;
v_isShared_1487_ = v_isSharedCheck_1554_;
goto v_resetjp_1485_;
}
else
{
lean_dec(v_x_1475_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1554_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
lean_object* v_xs_1488_; lean_object* v_v_1489_; lean_object* v___x_1490_; lean_object* v_xs_x27_1491_; lean_object* v___y_1493_; 
v_xs_1488_ = lean_ensure_exclusive_array(v_es_1479_);
v_v_1489_ = lean_array_fget_borrowed(v_xs_1488_, v_j_1482_);
v___x_1490_ = lean_box(0);
v_xs_x27_1491_ = lean_array_fset_exclusive_no_dec(v_xs_1488_, v_j_1482_, v___x_1490_);
switch(lean_obj_tag(v_v_1489_))
{
case 0:
{
lean_object* v_key_1498_; lean_object* v_val_1499_; lean_object* v___x_1500_; uint8_t v___x_1501_; 
lean_dec_ref(v_inst_1473_);
v_key_1498_ = lean_ctor_get(v_v_1489_, 0);
v_val_1499_ = lean_ctor_get(v_v_1489_, 1);
lean_inc(v_key_1498_);
lean_inc(v_x_1478_);
v___x_1500_ = lean_apply_2(v_inst_1472_, v_x_1478_, v_key_1498_);
v___x_1501_ = lean_unbox(v___x_1500_);
if (v___x_1501_ == 0)
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1502_ = lean_box(0);
v___x_1503_ = lean_apply_1(v_f_1474_, v___x_1502_);
if (!lean_is_scalar(v___x_1503_))
{
lean_object* v_val_1504_; lean_object* v___x_1506_; uint8_t v_isShared_1507_; uint8_t v_isSharedCheck_1512_; 
lean_inc(v_val_1499_);
lean_inc(v_key_1498_);
lean_dec_ref_known(v_v_1489_, 2);
v_val_1504_ = lean_ctor_get(v___x_1503_, 0);
v_isSharedCheck_1512_ = !lean_is_exclusive(v___x_1503_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1506_ = v___x_1503_;
v_isShared_1507_ = v_isSharedCheck_1512_;
goto v_resetjp_1505_;
}
else
{
lean_inc(v_val_1504_);
lean_dec(v___x_1503_);
v___x_1506_ = lean_box(0);
v_isShared_1507_ = v_isSharedCheck_1512_;
goto v_resetjp_1505_;
}
v_resetjp_1505_:
{
lean_object* v___x_1508_; lean_object* v___x_1510_; 
v___x_1508_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1498_, v_val_1499_, v_x_1478_, v_val_1504_);
if (v_isShared_1507_ == 0)
{
lean_ctor_set(v___x_1506_, 0, v___x_1508_);
v___x_1510_ = v___x_1506_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v___x_1508_);
v___x_1510_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
v___y_1493_ = v___x_1510_;
goto v___jp_1492_;
}
}
}
else
{
lean_dec(v_x_1478_);
v___y_1493_ = v_v_1489_;
goto v___jp_1492_;
}
}
else
{
lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1523_; 
lean_inc(v_val_1499_);
v_isSharedCheck_1523_ = !lean_is_exclusive(v_v_1489_);
if (v_isSharedCheck_1523_ == 0)
{
lean_object* v_unused_1524_; lean_object* v_unused_1525_; 
v_unused_1524_ = lean_ctor_get(v_v_1489_, 1);
lean_dec(v_unused_1524_);
v_unused_1525_ = lean_ctor_get(v_v_1489_, 0);
lean_dec(v_unused_1525_);
v___x_1514_ = v_v_1489_;
v_isShared_1515_ = v_isSharedCheck_1523_;
goto v_resetjp_1513_;
}
else
{
lean_dec(v_v_1489_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1523_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1516_, 0, v_val_1499_);
v___x_1517_ = lean_apply_1(v_f_1474_, v___x_1516_);
if (!lean_is_scalar(v___x_1517_))
{
lean_object* v_val_1519_; lean_object* v___x_1521_; 
v_val_1519_ = lean_ctor_get(v___x_1517_, 0);
lean_inc(v_val_1519_);
lean_dec_ref_known(v___x_1517_, 1);
if (v_isShared_1515_ == 0)
{
lean_ctor_set(v___x_1514_, 1, v_val_1519_);
lean_ctor_set(v___x_1514_, 0, v_x_1478_);
v___x_1521_ = v___x_1514_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v_x_1478_);
lean_ctor_set(v_reuseFailAlloc_1522_, 1, v_val_1519_);
v___x_1521_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
v___y_1493_ = v___x_1521_;
goto v___jp_1492_;
}
}
else
{
lean_object* v___x_1518_; 
lean_del_object(v___x_1514_);
lean_dec(v_x_1478_);
v___x_1518_ = lean_box(2);
v___y_1493_ = v___x_1518_;
goto v___jp_1492_;
}
}
}
}
case 1:
{
lean_object* v_node_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1549_; 
v_node_1526_ = lean_ctor_get(v_v_1489_, 0);
v_isSharedCheck_1549_ = !lean_is_exclusive(v_v_1489_);
if (v_isSharedCheck_1549_ == 0)
{
v___x_1528_ = v_v_1489_;
v_isShared_1529_ = v_isSharedCheck_1549_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_node_1526_);
lean_dec(v_v_1489_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1549_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
size_t v___x_1530_; size_t v___x_1531_; size_t v___x_1532_; size_t v___x_1533_; lean_object* v_newNode_1534_; lean_object* v___x_1535_; 
v___x_1530_ = ((size_t)5ULL);
v___x_1531_ = lean_usize_shift_right(v_x_1476_, v___x_1530_);
v___x_1532_ = ((size_t)1ULL);
v___x_1533_ = lean_usize_add(v_x_1477_, v___x_1532_);
v_newNode_1534_ = l_Lean_PersistentHashMap_alterAux___redArg(v_inst_1472_, v_inst_1473_, v_f_1474_, v_node_1526_, v___x_1531_, v___x_1533_, v_x_1478_);
lean_inc_ref(v_newNode_1534_);
v___x_1535_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_1534_);
if (!lean_is_scalar(v___x_1535_))
{
lean_object* v_val_1539_; lean_object* v_fst_1540_; lean_object* v_snd_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1548_; 
lean_dec_ref(v_newNode_1534_);
lean_del_object(v___x_1528_);
v_val_1539_ = lean_ctor_get(v___x_1535_, 0);
lean_inc(v_val_1539_);
lean_dec_ref_known(v___x_1535_, 1);
v_fst_1540_ = lean_ctor_get(v_val_1539_, 0);
v_snd_1541_ = lean_ctor_get(v_val_1539_, 1);
v_isSharedCheck_1548_ = !lean_is_exclusive(v_val_1539_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1543_ = v_val_1539_;
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_snd_1541_);
lean_inc(v_fst_1540_);
lean_dec(v_val_1539_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v___x_1546_; 
if (v_isShared_1544_ == 0)
{
v___x_1546_ = v___x_1543_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v_fst_1540_);
lean_ctor_set(v_reuseFailAlloc_1547_, 1, v_snd_1541_);
v___x_1546_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
v___y_1493_ = v___x_1546_;
goto v___jp_1492_;
}
}
}
else
{
lean_object* v___x_1537_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 0, v_newNode_1534_);
v___x_1537_ = v___x_1528_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_newNode_1534_);
v___x_1537_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
v___y_1493_ = v___x_1537_;
goto v___jp_1492_;
}
}
}
}
case 2:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
lean_dec_ref(v_inst_1473_);
lean_dec_ref(v_inst_1472_);
v___x_1550_ = lean_box(0);
v___x_1551_ = lean_apply_1(v_f_1474_, v___x_1550_);
if (!lean_is_scalar(v___x_1551_))
{
lean_object* v_val_1552_; lean_object* v___x_1553_; 
v_val_1552_ = lean_ctor_get(v___x_1551_, 0);
lean_inc(v_val_1552_);
lean_dec_ref_known(v___x_1551_, 1);
v___x_1553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1553_, 0, v_x_1478_);
lean_ctor_set(v___x_1553_, 1, v_val_1552_);
v___y_1493_ = v___x_1553_;
goto v___jp_1492_;
}
else
{
lean_dec(v_x_1478_);
v___y_1493_ = v_v_1489_;
goto v___jp_1492_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1492_:
{
lean_object* v___x_1494_; lean_object* v___x_1496_; 
v___x_1494_ = lean_array_fset(v_xs_x27_1491_, v_j_1482_, v___y_1493_);
lean_dec(v_j_1482_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 0, v___x_1494_);
v___x_1496_ = v___x_1486_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___x_1494_);
v___x_1496_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
return v___x_1496_;
}
}
}
}
}
else
{
lean_object* v_ks_1556_; lean_object* v_vs_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1590_; 
v_ks_1556_ = lean_ctor_get(v_x_1475_, 0);
v_vs_1557_ = lean_ctor_get(v_x_1475_, 1);
v_isSharedCheck_1590_ = !lean_is_exclusive(v_x_1475_);
if (v_isSharedCheck_1590_ == 0)
{
v___x_1559_ = v_x_1475_;
v_isShared_1560_ = v_isSharedCheck_1590_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_vs_1557_);
lean_inc(v_ks_1556_);
lean_dec(v_x_1475_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1590_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1561_; 
lean_inc(v_x_1478_);
lean_inc_ref(v_inst_1472_);
v___x_1561_ = l_Array_finIdxOf_x3f___redArg(v_inst_1472_, v_ks_1556_, v_x_1478_);
if (!lean_is_scalar(v___x_1561_))
{
lean_object* v_val_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1589_; 
lean_dec_ref(v_inst_1473_);
lean_dec_ref(v_inst_1472_);
v_val_1569_ = lean_ctor_get(v___x_1561_, 0);
v_isSharedCheck_1589_ = !lean_is_exclusive(v___x_1561_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1571_ = v___x_1561_;
v_isShared_1572_ = v_isSharedCheck_1589_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_val_1569_);
lean_dec(v___x_1561_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1589_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
lean_object* v_v_x27_1573_; lean_object* v_keys_1574_; lean_object* v_vals_1575_; lean_object* v___x_1577_; 
v_v_x27_1573_ = lean_array_fget(v_vs_1557_, v_val_1569_);
lean_inc(v_val_1569_);
v_keys_1574_ = l_Array_eraseIdx___redArg(v_ks_1556_, v_val_1569_);
v_vals_1575_ = l_Array_eraseIdx___redArg(v_vs_1557_, v_val_1569_);
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 0, v_v_x27_1573_);
v___x_1577_ = v___x_1571_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v_v_x27_1573_);
v___x_1577_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
lean_object* v___x_1578_; 
v___x_1578_ = lean_apply_1(v_f_1474_, v___x_1577_);
if (!lean_is_scalar(v___x_1578_))
{
lean_object* v_val_1582_; lean_object* v_keys_1583_; lean_object* v_vals_1584_; lean_object* v___x_1586_; 
v_val_1582_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_val_1582_);
lean_dec_ref_known(v___x_1578_, 1);
v_keys_1583_ = lean_array_push(v_keys_1574_, v_x_1478_);
v_vals_1584_ = lean_array_push(v_vals_1575_, v_val_1582_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 1, v_vals_1584_);
lean_ctor_set(v___x_1559_, 0, v_keys_1583_);
v___x_1586_ = v___x_1559_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_keys_1583_);
lean_ctor_set(v_reuseFailAlloc_1587_, 1, v_vals_1584_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
return v___x_1586_;
}
}
else
{
lean_object* v___x_1580_; 
lean_dec(v_x_1478_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 1, v_vals_1575_);
lean_ctor_set(v___x_1559_, 0, v_keys_1574_);
v___x_1580_ = v___x_1559_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v_keys_1574_);
lean_ctor_set(v_reuseFailAlloc_1581_, 1, v_vals_1575_);
v___x_1580_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
return v___x_1580_;
}
}
}
}
}
else
{
lean_object* v___x_1563_; 
if (v_isShared_1560_ == 0)
{
v___x_1563_ = v___x_1559_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_ks_1556_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_vs_1557_);
v___x_1563_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1564_ = lean_box(0);
v___x_1565_ = lean_apply_1(v_f_1474_, v___x_1564_);
if (!lean_is_scalar(v___x_1565_))
{
lean_object* v_val_1566_; lean_object* v___x_1567_; 
v_val_1566_ = lean_ctor_get(v___x_1565_, 0);
lean_inc(v_val_1566_);
lean_dec_ref_known(v___x_1565_, 1);
v___x_1567_ = l_Lean_PersistentHashMap_insertAux___redArg(v_inst_1472_, v_inst_1473_, v___x_1563_, v_x_1476_, v_x_1477_, v_x_1478_, v_val_1566_);
return v___x_1567_;
}
else
{
lean_dec(v_x_1478_);
lean_dec_ref(v_inst_1473_);
lean_dec_ref(v_inst_1472_);
return v___x_1563_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___redArg___boxed(lean_object* v_inst_1591_, lean_object* v_inst_1592_, lean_object* v_f_1593_, lean_object* v_x_1594_, lean_object* v_x_1595_, lean_object* v_x_1596_, lean_object* v_x_1597_){
_start:
{
size_t v_x_413__boxed_1598_; size_t v_x_414__boxed_1599_; lean_object* v_res_1600_; 
v_x_413__boxed_1598_ = lean_unbox_usize(v_x_1595_);
lean_dec(v_x_1595_);
v_x_414__boxed_1599_ = lean_unbox_usize(v_x_1596_);
lean_dec(v_x_1596_);
v_res_1600_ = l_Lean_PersistentHashMap_alterAux___redArg(v_inst_1591_, v_inst_1592_, v_f_1593_, v_x_1594_, v_x_413__boxed_1598_, v_x_414__boxed_1599_, v_x_1597_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux(lean_object* v_00_u03b1_1601_, lean_object* v_00_u03b2_1602_, lean_object* v_inst_1603_, lean_object* v_inst_1604_, lean_object* v_f_1605_, lean_object* v_x_1606_, size_t v_x_1607_, size_t v_x_1608_, lean_object* v_x_1609_){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_Lean_PersistentHashMap_alterAux___redArg(v_inst_1603_, v_inst_1604_, v_f_1605_, v_x_1606_, v_x_1607_, v_x_1608_, v_x_1609_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___boxed(lean_object* v_00_u03b1_1611_, lean_object* v_00_u03b2_1612_, lean_object* v_inst_1613_, lean_object* v_inst_1614_, lean_object* v_f_1615_, lean_object* v_x_1616_, lean_object* v_x_1617_, lean_object* v_x_1618_, lean_object* v_x_1619_){
_start:
{
size_t v_x_637__boxed_1620_; size_t v_x_638__boxed_1621_; lean_object* v_res_1622_; 
v_x_637__boxed_1620_ = lean_unbox_usize(v_x_1617_);
lean_dec(v_x_1617_);
v_x_638__boxed_1621_ = lean_unbox_usize(v_x_1618_);
lean_dec(v_x_1618_);
v_res_1622_ = l_Lean_PersistentHashMap_alterAux(v_00_u03b1_1611_, v_00_u03b2_1612_, v_inst_1613_, v_inst_1614_, v_f_1615_, v_x_1616_, v_x_637__boxed_1620_, v_x_638__boxed_1621_, v_x_1619_);
return v_res_1622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alter___redArg(lean_object* v_x_1623_, lean_object* v_x_1624_, lean_object* v_x_1625_, lean_object* v_x_1626_, lean_object* v_x_1627_){
_start:
{
lean_object* v___x_1628_; uint64_t v___x_1629_; size_t v_h_1630_; size_t v___x_1631_; lean_object* v___x_1632_; 
lean_inc_ref(v_x_1624_);
lean_inc(v_x_1626_);
v___x_1628_ = lean_apply_1(v_x_1624_, v_x_1626_);
v___x_1629_ = lean_unbox_uint64(v___x_1628_);
lean_dec_ref(v___x_1628_);
v_h_1630_ = lean_uint64_to_usize(v___x_1629_);
v___x_1631_ = ((size_t)1ULL);
v___x_1632_ = l_Lean_PersistentHashMap_alterAux___redArg(v_x_1623_, v_x_1624_, v_x_1627_, v_x_1625_, v_h_1630_, v___x_1631_, v_x_1626_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alter(lean_object* v_00_u03b1_1633_, lean_object* v_00_u03b2_1634_, lean_object* v_x_1635_, lean_object* v_x_1636_, lean_object* v_x_1637_, lean_object* v_x_1638_, lean_object* v_x_1639_){
_start:
{
lean_object* v___x_1640_; uint64_t v___x_1641_; size_t v_h_1642_; size_t v___x_1643_; lean_object* v___x_1644_; 
lean_inc_ref(v_x_1636_);
lean_inc(v_x_1638_);
v___x_1640_ = lean_apply_1(v_x_1636_, v_x_1638_);
v___x_1641_ = lean_unbox_uint64(v___x_1640_);
lean_dec_ref(v___x_1640_);
v_h_1642_ = lean_uint64_to_usize(v___x_1641_);
v___x_1643_ = ((size_t)1ULL);
v___x_1644_ = l_Lean_PersistentHashMap_alterAux___redArg(v_x_1635_, v_x_1636_, v_x_1639_, v_x_1637_, v_h_1642_, v___x_1643_, v_x_1638_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg___lam__0___boxed(lean_object* v_i_1645_, lean_object* v_inst_1646_, lean_object* v_f_1647_, lean_object* v_keys_1648_, lean_object* v_vals_1649_, lean_object* v_____do__lift_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg___lam__0(v_i_1645_, v_inst_1646_, v_f_1647_, v_keys_1648_, v_vals_1649_, v_____do__lift_1650_);
lean_dec(v_i_1645_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg(lean_object* v_inst_1652_, lean_object* v_f_1653_, lean_object* v_keys_1654_, lean_object* v_vals_1655_, lean_object* v_i_1656_, lean_object* v_acc_1657_){
_start:
{
lean_object* v_toApplicative_1658_; lean_object* v_toBind_1659_; lean_object* v_toPure_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
v_toApplicative_1658_ = lean_ctor_get(v_inst_1652_, 0);
v_toBind_1659_ = lean_ctor_get(v_inst_1652_, 1);
lean_inc(v_toBind_1659_);
v_toPure_1660_ = lean_ctor_get(v_toApplicative_1658_, 1);
v___x_1661_ = lean_array_get_size(v_keys_1654_);
v___x_1662_ = lean_nat_dec_lt(v_i_1656_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; 
lean_inc(v_toPure_1660_);
lean_dec(v_toBind_1659_);
lean_dec(v_i_1656_);
lean_dec_ref(v_vals_1655_);
lean_dec_ref(v_keys_1654_);
lean_dec(v_f_1653_);
lean_dec_ref(v_inst_1652_);
v___x_1663_ = lean_apply_2(v_toPure_1660_, lean_box(0), v_acc_1657_);
return v___x_1663_;
}
else
{
lean_object* v___f_1664_; lean_object* v_k_1665_; lean_object* v_v_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
lean_inc_ref(v_vals_1655_);
lean_inc_ref(v_keys_1654_);
lean_inc(v_f_1653_);
lean_inc(v_i_1656_);
v___f_1664_ = lean_alloc_closure((void*)(l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1664_, 0, v_i_1656_);
lean_closure_set(v___f_1664_, 1, v_inst_1652_);
lean_closure_set(v___f_1664_, 2, v_f_1653_);
lean_closure_set(v___f_1664_, 3, v_keys_1654_);
lean_closure_set(v___f_1664_, 4, v_vals_1655_);
v_k_1665_ = lean_array_fget(v_keys_1654_, v_i_1656_);
lean_dec_ref(v_keys_1654_);
v_v_1666_ = lean_array_fget(v_vals_1655_, v_i_1656_);
lean_dec(v_i_1656_);
lean_dec_ref(v_vals_1655_);
v___x_1667_ = lean_apply_3(v_f_1653_, v_acc_1657_, v_k_1665_, v_v_1666_);
v___x_1668_ = lean_apply_4(v_toBind_1659_, lean_box(0), lean_box(0), v___x_1667_, v___f_1664_);
return v___x_1668_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg___lam__0(lean_object* v_i_1669_, lean_object* v_inst_1670_, lean_object* v_f_1671_, lean_object* v_keys_1672_, lean_object* v_vals_1673_, lean_object* v_____do__lift_1674_){
_start:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1675_ = lean_unsigned_to_nat(1u);
v___x_1676_ = lean_nat_add(v_i_1669_, v___x_1675_);
v___x_1677_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg(v_inst_1670_, v_f_1671_, v_keys_1672_, v_vals_1673_, v___x_1676_, v_____do__lift_1674_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse(lean_object* v_m_1678_, lean_object* v_inst_1679_, lean_object* v_00_u03c3_1680_, lean_object* v_00_u03b1_1681_, lean_object* v_00_u03b2_1682_, lean_object* v_f_1683_, lean_object* v_keys_1684_, lean_object* v_vals_1685_, lean_object* v_heq_1686_, lean_object* v_i_1687_, lean_object* v_acc_1688_){
_start:
{
lean_object* v___x_1689_; 
v___x_1689_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg(v_inst_1679_, v_f_1683_, v_keys_1684_, v_vals_1685_, v_i_1687_, v_acc_1688_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___redArg(lean_object* v_inst_1690_, lean_object* v_f_1691_, lean_object* v_x_1692_, lean_object* v_x_1693_){
_start:
{
if (lean_ptr_tag(v_x_1692_) == 0)
{
lean_object* v_toApplicative_1694_; lean_object* v_toPure_1695_; lean_object* v_es_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; uint8_t v___x_1699_; 
v_toApplicative_1694_ = lean_ctor_get(v_inst_1690_, 0);
v_toPure_1695_ = lean_ctor_get(v_toApplicative_1694_, 1);
v_es_1696_ = lean_ctor_get(v_x_1692_, 0);
lean_inc_ref(v_es_1696_);
lean_dec_ref_known(v_x_1692_, 1);
v___x_1697_ = lean_unsigned_to_nat(0u);
v___x_1698_ = lean_array_get_size(v_es_1696_);
v___x_1699_ = lean_nat_dec_lt(v___x_1697_, v___x_1698_);
if (v___x_1699_ == 0)
{
lean_object* v___x_1700_; 
lean_inc(v_toPure_1695_);
lean_dec_ref(v_es_1696_);
lean_dec(v_f_1691_);
lean_dec_ref(v_inst_1690_);
v___x_1700_ = lean_apply_2(v_toPure_1695_, lean_box(0), v_x_1693_);
return v___x_1700_;
}
else
{
lean_object* v___f_1701_; size_t v___x_1702_; size_t v___x_1703_; lean_object* v___x_1704_; 
lean_inc(v_toPure_1695_);
lean_inc_ref(v_inst_1690_);
v___f_1701_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldlMAux___redArg___lam__0), 5, 3);
lean_closure_set(v___f_1701_, 0, v_f_1691_);
lean_closure_set(v___f_1701_, 1, v_inst_1690_);
lean_closure_set(v___f_1701_, 2, v_toPure_1695_);
v___x_1702_ = ((size_t)0ULL);
v___x_1703_ = lean_usize_of_nat(v___x_1698_);
v___x_1704_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1690_, v___f_1701_, v_es_1696_, v___x_1702_, v___x_1703_, v_x_1693_);
return v___x_1704_;
}
}
else
{
lean_object* v_ks_1705_; lean_object* v_vs_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v_ks_1705_ = lean_ctor_get(v_x_1692_, 0);
lean_inc_ref(v_ks_1705_);
v_vs_1706_ = lean_ctor_get(v_x_1692_, 1);
lean_inc_ref(v_vs_1706_);
lean_dec_ref_known(v_x_1692_, 2);
v___x_1707_ = lean_unsigned_to_nat(0u);
v___x_1708_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___redArg(v_inst_1690_, v_f_1691_, v_ks_1705_, v_vs_1706_, v___x_1707_, v_x_1693_);
return v___x_1708_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___redArg___lam__0(lean_object* v_f_1709_, lean_object* v_inst_1710_, lean_object* v_toPure_1711_, lean_object* v_acc_1712_, lean_object* v_entry_1713_){
_start:
{
switch(lean_obj_tag(v_entry_1713_))
{
case 0:
{
lean_object* v_key_1714_; lean_object* v_val_1715_; lean_object* v___x_1716_; 
lean_dec(v_toPure_1711_);
lean_dec_ref(v_inst_1710_);
v_key_1714_ = lean_ctor_get(v_entry_1713_, 0);
lean_inc(v_key_1714_);
v_val_1715_ = lean_ctor_get(v_entry_1713_, 1);
lean_inc(v_val_1715_);
lean_dec_ref_known(v_entry_1713_, 2);
v___x_1716_ = lean_apply_3(v_f_1709_, v_acc_1712_, v_key_1714_, v_val_1715_);
return v___x_1716_;
}
case 1:
{
lean_object* v_node_1717_; lean_object* v___x_1718_; 
lean_dec(v_toPure_1711_);
v_node_1717_ = lean_ctor_get(v_entry_1713_, 0);
lean_inc(v_node_1717_);
lean_dec_ref_known(v_entry_1713_, 1);
v___x_1718_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1710_, v_f_1709_, v_node_1717_, v_acc_1712_);
return v___x_1718_;
}
case 2:
{
lean_object* v___x_1719_; 
lean_dec_ref(v_inst_1710_);
lean_dec(v_f_1709_);
v___x_1719_ = lean_apply_2(v_toPure_1711_, lean_box(0), v_acc_1712_);
return v___x_1719_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux(lean_object* v_m_1720_, lean_object* v_inst_1721_, lean_object* v_00_u03c3_1722_, lean_object* v_00_u03b1_1723_, lean_object* v_00_u03b2_1724_, lean_object* v_f_1725_, lean_object* v_x_1726_, lean_object* v_x_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1721_, v_f_1725_, v_x_1726_, v_x_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___redArg(lean_object* v_inst_1729_, lean_object* v_map_1730_, lean_object* v_f_1731_, lean_object* v_init_1732_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1729_, v_f_1731_, v_map_1730_, v_init_1732_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM(lean_object* v_m_1734_, lean_object* v_inst_1735_, lean_object* v_00_u03c3_1736_, lean_object* v_00_u03b1_1737_, lean_object* v_00_u03b2_1738_, lean_object* v_x_1739_, lean_object* v_x_1740_, lean_object* v_map_1741_, lean_object* v_f_1742_, lean_object* v_init_1743_){
_start:
{
lean_object* v___x_1744_; 
v___x_1744_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1735_, v_f_1742_, v_map_1741_, v_init_1743_);
return v___x_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___boxed(lean_object* v_m_1745_, lean_object* v_inst_1746_, lean_object* v_00_u03c3_1747_, lean_object* v_00_u03b1_1748_, lean_object* v_00_u03b2_1749_, lean_object* v_x_1750_, lean_object* v_x_1751_, lean_object* v_map_1752_, lean_object* v_f_1753_, lean_object* v_init_1754_){
_start:
{
lean_object* v_res_1755_; 
v_res_1755_ = l_Lean_PersistentHashMap_foldlM(v_m_1745_, v_inst_1746_, v_00_u03c3_1747_, v_00_u03b1_1748_, v_00_u03b2_1749_, v_x_1750_, v_x_1751_, v_map_1752_, v_f_1753_, v_init_1754_);
lean_dec_ref(v_x_1751_);
lean_dec_ref(v_x_1750_);
return v_res_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___redArg___lam__0(lean_object* v_f_1756_, lean_object* v_x_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = lean_apply_2(v_f_1756_, v___y_1758_, v___y_1759_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___redArg(lean_object* v_inst_1761_, lean_object* v_map_1762_, lean_object* v_f_1763_){
_start:
{
lean_object* v___f_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___f_1764_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1764_, 0, v_f_1763_);
v___x_1765_ = lean_box(0);
v___x_1766_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1761_, v___f_1764_, v_map_1762_, v___x_1765_);
return v___x_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM(lean_object* v_m_1767_, lean_object* v_inst_1768_, lean_object* v_00_u03b1_1769_, lean_object* v_00_u03b2_1770_, lean_object* v_x_1771_, lean_object* v_x_1772_, lean_object* v_map_1773_, lean_object* v_f_1774_){
_start:
{
lean_object* v___x_1775_; 
v___x_1775_ = l_Lean_PersistentHashMap_forM___redArg(v_inst_1768_, v_map_1773_, v_f_1774_);
return v___x_1775_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___boxed(lean_object* v_m_1776_, lean_object* v_inst_1777_, lean_object* v_00_u03b1_1778_, lean_object* v_00_u03b2_1779_, lean_object* v_x_1780_, lean_object* v_x_1781_, lean_object* v_map_1782_, lean_object* v_f_1783_){
_start:
{
lean_object* v_res_1784_; 
v_res_1784_ = l_Lean_PersistentHashMap_forM(v_m_1776_, v_inst_1777_, v_00_u03b1_1778_, v_00_u03b2_1779_, v_x_1780_, v_x_1781_, v_map_1782_, v_f_1783_);
lean_dec_ref(v_x_1781_);
lean_dec_ref(v_x_1780_);
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___redArg___lam__0(lean_object* v_f_1785_, lean_object* v_x1_1786_, lean_object* v_x2_1787_, lean_object* v_x3_1788_){
_start:
{
lean_object* v___x_1789_; 
v___x_1789_ = lean_apply_3(v_f_1785_, v_x1_1786_, v_x2_1787_, v_x3_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___redArg(lean_object* v_map_1809_, lean_object* v_f_1810_, lean_object* v_init_1811_){
_start:
{
lean_object* v___f_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
v___f_1812_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1812_, 0, v_f_1810_);
v___x_1813_ = ((lean_object*)(l_Lean_PersistentHashMap_foldl___redArg___closed__9));
v___x_1814_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1813_, v___f_1812_, v_map_1809_, v_init_1811_);
return v___x_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl(lean_object* v_00_u03c3_1815_, lean_object* v_00_u03b1_1816_, lean_object* v_00_u03b2_1817_, lean_object* v_x_1818_, lean_object* v_x_1819_, lean_object* v_map_1820_, lean_object* v_f_1821_, lean_object* v_init_1822_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Lean_PersistentHashMap_foldl___redArg(v_map_1820_, v_f_1821_, v_init_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___boxed(lean_object* v_00_u03c3_1824_, lean_object* v_00_u03b1_1825_, lean_object* v_00_u03b2_1826_, lean_object* v_x_1827_, lean_object* v_x_1828_, lean_object* v_map_1829_, lean_object* v_f_1830_, lean_object* v_init_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l_Lean_PersistentHashMap_foldl(v_00_u03c3_1824_, v_00_u03b1_1825_, v_00_u03b2_1826_, v_x_1827_, v_x_1828_, v_map_1829_, v_f_1830_, v_init_1831_);
lean_dec_ref(v_x_1828_);
lean_dec_ref(v_x_1827_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_visit___redArg(lean_object* v_x_1833_, lean_object* v_x_1834_, lean_object* v_f_1835_, lean_object* v_old_1836_, lean_object* v_acc_1837_, lean_object* v_k_1838_, lean_object* v_v_1839_){
_start:
{
uint8_t v___x_1840_; 
lean_inc(v_k_1838_);
v___x_1840_ = l_Lean_PersistentHashMap_contains___redArg(v_x_1833_, v_x_1834_, v_old_1836_, v_k_1838_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1841_; 
v___x_1841_ = lean_apply_3(v_f_1835_, v_acc_1837_, v_k_1838_, v_v_1839_);
return v___x_1841_;
}
else
{
lean_dec(v_v_1839_);
lean_dec(v_k_1838_);
lean_dec(v_f_1835_);
return v_acc_1837_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_visit(lean_object* v_00_u03c3_1842_, lean_object* v_00_u03b1_1843_, lean_object* v_00_u03b2_1844_, lean_object* v_x_1845_, lean_object* v_x_1846_, lean_object* v_f_1847_, lean_object* v_old_1848_, lean_object* v_acc_1849_, lean_object* v_k_1850_, lean_object* v_v_1851_){
_start:
{
lean_object* v___x_1852_; 
v___x_1852_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_visit___redArg(v_x_1845_, v_x_1846_, v_f_1847_, v_old_1848_, v_acc_1849_, v_k_1850_, v_v_1851_);
return v___x_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___redArg(lean_object* v_x_1853_, lean_object* v_x_1854_, lean_object* v_f_1855_, lean_object* v_old_1856_, lean_object* v_ks_1857_, lean_object* v_vs_1858_, lean_object* v_i_1859_, lean_object* v_acc_1860_){
_start:
{
lean_object* v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = lean_array_get_size(v_ks_1857_);
v___x_1862_ = lean_nat_dec_lt(v_i_1859_, v___x_1861_);
if (v___x_1862_ == 0)
{
lean_dec(v_i_1859_);
lean_dec_ref(v_old_1856_);
lean_dec(v_f_1855_);
lean_dec_ref(v_x_1854_);
lean_dec_ref(v_x_1853_);
return v_acc_1860_;
}
else
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; 
v___x_1863_ = lean_unsigned_to_nat(1u);
v___x_1864_ = lean_nat_add(v_i_1859_, v___x_1863_);
v___x_1865_ = lean_array_fget_borrowed(v_ks_1857_, v_i_1859_);
v___x_1866_ = lean_array_fget_borrowed(v_vs_1858_, v_i_1859_);
lean_dec(v_i_1859_);
lean_inc(v___x_1866_);
lean_inc(v___x_1865_);
lean_inc_ref(v_old_1856_);
lean_inc(v_f_1855_);
lean_inc_ref(v_x_1854_);
lean_inc_ref(v_x_1853_);
v___x_1867_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_visit___redArg(v_x_1853_, v_x_1854_, v_f_1855_, v_old_1856_, v_acc_1860_, v___x_1865_, v___x_1866_);
v_i_1859_ = v___x_1864_;
v_acc_1860_ = v___x_1867_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___redArg___boxed(lean_object* v_x_1869_, lean_object* v_x_1870_, lean_object* v_f_1871_, lean_object* v_old_1872_, lean_object* v_ks_1873_, lean_object* v_vs_1874_, lean_object* v_i_1875_, lean_object* v_acc_1876_){
_start:
{
lean_object* v_res_1877_; 
v_res_1877_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___redArg(v_x_1869_, v_x_1870_, v_f_1871_, v_old_1872_, v_ks_1873_, v_vs_1874_, v_i_1875_, v_acc_1876_);
lean_dec_ref(v_vs_1874_);
lean_dec_ref(v_ks_1873_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision(lean_object* v_00_u03c3_1878_, lean_object* v_00_u03b1_1879_, lean_object* v_00_u03b2_1880_, lean_object* v_x_1881_, lean_object* v_x_1882_, lean_object* v_f_1883_, lean_object* v_old_1884_, lean_object* v_ks_1885_, lean_object* v_vs_1886_, lean_object* v_h_1887_, lean_object* v_i_1888_, lean_object* v_acc_1889_){
_start:
{
lean_object* v___x_1890_; 
v___x_1890_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___redArg(v_x_1881_, v_x_1882_, v_f_1883_, v_old_1884_, v_ks_1885_, v_vs_1886_, v_i_1888_, v_acc_1889_);
return v___x_1890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___boxed(lean_object* v_00_u03c3_1891_, lean_object* v_00_u03b1_1892_, lean_object* v_00_u03b2_1893_, lean_object* v_x_1894_, lean_object* v_x_1895_, lean_object* v_f_1896_, lean_object* v_old_1897_, lean_object* v_ks_1898_, lean_object* v_vs_1899_, lean_object* v_h_1900_, lean_object* v_i_1901_, lean_object* v_acc_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision(v_00_u03c3_1891_, v_00_u03b1_1892_, v_00_u03b2_1893_, v_x_1894_, v_x_1895_, v_f_1896_, v_old_1897_, v_ks_1898_, v_vs_1899_, v_h_1900_, v_i_1901_, v_acc_1902_);
lean_dec_ref(v_vs_1899_);
lean_dec_ref(v_ks_1898_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg(lean_object* v_x_1904_, lean_object* v_x_1905_, lean_object* v_f_1906_, lean_object* v_old_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_){
_start:
{
if (lean_ptr_tag(v_a_1908_) == 0)
{
lean_object* v_es_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; uint8_t v___x_1914_; 
v_es_1910_ = lean_ctor_get(v_a_1908_, 0);
lean_inc_ref(v_es_1910_);
lean_dec_ref_known(v_a_1908_, 1);
v___x_1911_ = lean_unsigned_to_nat(0u);
v___x_1912_ = lean_array_get_size(v_es_1910_);
v___x_1913_ = ((lean_object*)(l_Lean_PersistentHashMap_foldl___redArg___closed__9));
v___x_1914_ = lean_nat_dec_lt(v___x_1911_, v___x_1912_);
if (v___x_1914_ == 0)
{
lean_dec_ref(v_es_1910_);
lean_dec_ref(v_old_1907_);
lean_dec(v_f_1906_);
lean_dec_ref(v_x_1905_);
lean_dec_ref(v_x_1904_);
return v_a_1909_;
}
else
{
lean_object* v___f_1915_; size_t v___x_1916_; size_t v___x_1917_; lean_object* v___x_1918_; 
v___f_1915_ = lean_alloc_closure((void*)(l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg___lam__0), 6, 4);
lean_closure_set(v___f_1915_, 0, v_x_1904_);
lean_closure_set(v___f_1915_, 1, v_x_1905_);
lean_closure_set(v___f_1915_, 2, v_f_1906_);
lean_closure_set(v___f_1915_, 3, v_old_1907_);
v___x_1916_ = ((size_t)0ULL);
v___x_1917_ = lean_usize_of_nat(v___x_1912_);
v___x_1918_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1913_, v___f_1915_, v_es_1910_, v___x_1916_, v___x_1917_, v_a_1909_);
return v___x_1918_;
}
}
else
{
lean_object* v_ks_1919_; lean_object* v_vs_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; 
v_ks_1919_ = lean_ctor_get(v_a_1908_, 0);
lean_inc_ref(v_ks_1919_);
v_vs_1920_ = lean_ctor_get(v_a_1908_, 1);
lean_inc_ref(v_vs_1920_);
lean_dec_ref_known(v_a_1908_, 2);
v___x_1921_ = lean_unsigned_to_nat(0u);
v___x_1922_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goCollision___redArg(v_x_1904_, v_x_1905_, v_f_1906_, v_old_1907_, v_ks_1919_, v_vs_1920_, v___x_1921_, v_a_1909_);
lean_dec_ref(v_vs_1920_);
lean_dec_ref(v_ks_1919_);
return v___x_1922_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg___lam__0(lean_object* v_x_1923_, lean_object* v_x_1924_, lean_object* v_f_1925_, lean_object* v_old_1926_, lean_object* v_x1_1927_, lean_object* v_x2_1928_){
_start:
{
switch(lean_obj_tag(v_x2_1928_))
{
case 0:
{
lean_object* v_key_1929_; lean_object* v_val_1930_; lean_object* v___x_1931_; 
v_key_1929_ = lean_ctor_get(v_x2_1928_, 0);
lean_inc(v_key_1929_);
v_val_1930_ = lean_ctor_get(v_x2_1928_, 1);
lean_inc(v_val_1930_);
lean_dec_ref_known(v_x2_1928_, 2);
v___x_1931_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_visit___redArg(v_x_1923_, v_x_1924_, v_f_1925_, v_old_1926_, v_x1_1927_, v_key_1929_, v_val_1930_);
return v___x_1931_;
}
case 1:
{
lean_object* v_node_1932_; lean_object* v___x_1933_; 
v_node_1932_ = lean_ctor_get(v_x2_1928_, 0);
lean_inc(v_node_1932_);
lean_dec_ref_known(v_x2_1928_, 1);
v___x_1933_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg(v_x_1923_, v_x_1924_, v_f_1925_, v_old_1926_, v_node_1932_, v_x1_1927_);
return v___x_1933_;
}
case 2:
{
lean_dec_ref(v_old_1926_);
lean_dec(v_f_1925_);
lean_dec_ref(v_x_1924_);
lean_dec_ref(v_x_1923_);
return v_x1_1927_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll(lean_object* v_00_u03c3_1934_, lean_object* v_00_u03b1_1935_, lean_object* v_00_u03b2_1936_, lean_object* v_x_1937_, lean_object* v_x_1938_, lean_object* v_f_1939_, lean_object* v_old_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_){
_start:
{
lean_object* v___x_1943_; 
v___x_1943_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg(v_x_1937_, v_x_1938_, v_f_1939_, v_old_1940_, v_a_1941_, v_a_1942_);
return v___x_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___redArg(lean_object* v_x_1944_, lean_object* v_x_1945_, lean_object* v_f_1946_, lean_object* v_old_1947_, lean_object* v_nes_1948_, lean_object* v_oes_1949_, lean_object* v_i_1950_, lean_object* v_acc_1951_){
_start:
{
lean_object* v___y_1953_; lean_object* v___x_1957_; uint8_t v___x_1958_; 
v___x_1957_ = lean_array_get_size(v_nes_1948_);
v___x_1958_ = lean_nat_dec_lt(v_i_1950_, v___x_1957_);
if (v___x_1958_ == 0)
{
lean_dec(v_i_1950_);
lean_dec_ref(v_old_1947_);
lean_dec(v_f_1946_);
lean_dec_ref(v_x_1945_);
lean_dec_ref(v_x_1944_);
return v_acc_1951_;
}
else
{
lean_object* v_ne_1959_; lean_object* v___y_1961_; lean_object* v___x_1973_; uint8_t v___x_1974_; 
v_ne_1959_ = lean_array_fget_borrowed(v_nes_1948_, v_i_1950_);
v___x_1973_ = lean_array_get_size(v_oes_1949_);
v___x_1974_ = lean_nat_dec_lt(v_i_1950_, v___x_1973_);
if (v___x_1974_ == 0)
{
lean_object* v___x_1975_; 
v___x_1975_ = lean_box(2);
v___y_1961_ = v___x_1975_;
goto v___jp_1960_;
}
else
{
lean_object* v___x_1976_; 
v___x_1976_ = lean_array_fget_borrowed(v_oes_1949_, v_i_1950_);
v___y_1961_ = v___x_1976_;
goto v___jp_1960_;
}
v___jp_1960_:
{
size_t v___x_1962_; size_t v___x_1963_; uint8_t v___x_1964_; 
v___x_1962_ = lean_ptr_addr(v_ne_1959_);
v___x_1963_ = lean_ptr_addr(v___y_1961_);
v___x_1964_ = lean_usize_dec_eq(v___x_1962_, v___x_1963_);
if (v___x_1964_ == 0)
{
switch(lean_obj_tag(v_ne_1959_))
{
case 0:
{
lean_object* v_key_1965_; lean_object* v_val_1966_; lean_object* v___x_1967_; 
v_key_1965_ = lean_ctor_get(v_ne_1959_, 0);
v_val_1966_ = lean_ctor_get(v_ne_1959_, 1);
lean_inc(v_val_1966_);
lean_inc(v_key_1965_);
lean_inc_ref(v_old_1947_);
lean_inc(v_f_1946_);
lean_inc_ref(v_x_1945_);
lean_inc_ref(v_x_1944_);
v___x_1967_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_visit___redArg(v_x_1944_, v_x_1945_, v_f_1946_, v_old_1947_, v_acc_1951_, v_key_1965_, v_val_1966_);
v___y_1953_ = v___x_1967_;
goto v___jp_1952_;
}
case 1:
{
if (lean_obj_tag(v___y_1961_) == 1)
{
lean_object* v_node_1968_; lean_object* v_node_1969_; lean_object* v___x_1970_; 
v_node_1968_ = lean_ctor_get(v_ne_1959_, 0);
v_node_1969_ = lean_ctor_get(v___y_1961_, 0);
lean_inc(v_node_1968_);
lean_inc_ref(v_old_1947_);
lean_inc(v_f_1946_);
lean_inc_ref(v_x_1945_);
lean_inc_ref(v_x_1944_);
v___x_1970_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg(v_x_1944_, v_x_1945_, v_f_1946_, v_old_1947_, v_node_1968_, v_node_1969_, v_acc_1951_);
v___y_1953_ = v___x_1970_;
goto v___jp_1952_;
}
else
{
lean_object* v_node_1971_; lean_object* v___x_1972_; 
v_node_1971_ = lean_ctor_get(v_ne_1959_, 0);
lean_inc(v_node_1971_);
lean_inc_ref(v_old_1947_);
lean_inc(v_f_1946_);
lean_inc_ref(v_x_1945_);
lean_inc_ref(v_x_1944_);
v___x_1972_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg(v_x_1944_, v_x_1945_, v_f_1946_, v_old_1947_, v_node_1971_, v_acc_1951_);
v___y_1953_ = v___x_1972_;
goto v___jp_1952_;
}
}
case 2:
{
v___y_1953_ = v_acc_1951_;
goto v___jp_1952_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
v___y_1953_ = v_acc_1951_;
goto v___jp_1952_;
}
}
}
v___jp_1952_:
{
lean_object* v___x_1954_; lean_object* v___x_1955_; 
v___x_1954_ = lean_unsigned_to_nat(1u);
v___x_1955_ = lean_nat_add(v_i_1950_, v___x_1954_);
lean_dec(v_i_1950_);
v_i_1950_ = v___x_1955_;
v_acc_1951_ = v___y_1953_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg(lean_object* v_x_1977_, lean_object* v_x_1978_, lean_object* v_f_1979_, lean_object* v_old_1980_, lean_object* v_new_1981_, lean_object* v_old_1982_, lean_object* v_acc_1983_){
_start:
{
size_t v___x_1984_; size_t v___x_1985_; uint8_t v___x_1986_; 
v___x_1984_ = lean_ptr_addr(v_new_1981_);
v___x_1985_ = lean_ptr_addr(v_old_1982_);
v___x_1986_ = lean_usize_dec_eq(v___x_1984_, v___x_1985_);
if (v___x_1986_ == 0)
{
if (lean_ptr_tag(v_new_1981_) == 0)
{
if (lean_ptr_tag(v_old_1982_) == 0)
{
lean_object* v_es_1987_; lean_object* v_es_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; 
v_es_1987_ = lean_ctor_get(v_new_1981_, 0);
lean_inc_ref(v_es_1987_);
lean_dec_ref_known(v_new_1981_, 1);
v_es_1988_ = lean_ctor_get(v_old_1982_, 0);
v___x_1989_ = lean_unsigned_to_nat(0u);
v___x_1990_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___redArg(v_x_1977_, v_x_1978_, v_f_1979_, v_old_1980_, v_es_1987_, v_es_1988_, v___x_1989_, v_acc_1983_);
lean_dec_ref(v_es_1987_);
return v___x_1990_;
}
else
{
lean_object* v___x_1991_; 
v___x_1991_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg(v_x_1977_, v_x_1978_, v_f_1979_, v_old_1980_, v_new_1981_, v_acc_1983_);
return v___x_1991_;
}
}
else
{
lean_object* v___x_1992_; 
v___x_1992_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goAll___redArg(v_x_1977_, v_x_1978_, v_f_1979_, v_old_1980_, v_new_1981_, v_acc_1983_);
return v___x_1992_;
}
}
else
{
lean_dec_ref(v_new_1981_);
lean_dec_ref(v_old_1980_);
lean_dec(v_f_1979_);
lean_dec_ref(v_x_1978_);
lean_dec_ref(v_x_1977_);
return v_acc_1983_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg___boxed(lean_object* v_x_1993_, lean_object* v_x_1994_, lean_object* v_f_1995_, lean_object* v_old_1996_, lean_object* v_new_1997_, lean_object* v_old_1998_, lean_object* v_acc_1999_){
_start:
{
lean_object* v_res_2000_; 
v_res_2000_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg(v_x_1993_, v_x_1994_, v_f_1995_, v_old_1996_, v_new_1997_, v_old_1998_, v_acc_1999_);
lean_dec_ref(v_old_1998_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___redArg___boxed(lean_object* v_x_2001_, lean_object* v_x_2002_, lean_object* v_f_2003_, lean_object* v_old_2004_, lean_object* v_nes_2005_, lean_object* v_oes_2006_, lean_object* v_i_2007_, lean_object* v_acc_2008_){
_start:
{
lean_object* v_res_2009_; 
v_res_2009_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___redArg(v_x_2001_, v_x_2002_, v_f_2003_, v_old_2004_, v_nes_2005_, v_oes_2006_, v_i_2007_, v_acc_2008_);
lean_dec_ref(v_oes_2006_);
lean_dec_ref(v_nes_2005_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries(lean_object* v_00_u03c3_2010_, lean_object* v_00_u03b1_2011_, lean_object* v_00_u03b2_2012_, lean_object* v_x_2013_, lean_object* v_x_2014_, lean_object* v_f_2015_, lean_object* v_old_2016_, lean_object* v_nes_2017_, lean_object* v_oes_2018_, lean_object* v_i_2019_, lean_object* v_acc_2020_){
_start:
{
lean_object* v___x_2021_; 
v___x_2021_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___redArg(v_x_2013_, v_x_2014_, v_f_2015_, v_old_2016_, v_nes_2017_, v_oes_2018_, v_i_2019_, v_acc_2020_);
return v___x_2021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries___boxed(lean_object* v_00_u03c3_2022_, lean_object* v_00_u03b1_2023_, lean_object* v_00_u03b2_2024_, lean_object* v_x_2025_, lean_object* v_x_2026_, lean_object* v_f_2027_, lean_object* v_old_2028_, lean_object* v_nes_2029_, lean_object* v_oes_2030_, lean_object* v_i_2031_, lean_object* v_acc_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_goEntries(v_00_u03c3_2022_, v_00_u03b1_2023_, v_00_u03b2_2024_, v_x_2025_, v_x_2026_, v_f_2027_, v_old_2028_, v_nes_2029_, v_oes_2030_, v_i_2031_, v_acc_2032_);
lean_dec_ref(v_oes_2030_);
lean_dec_ref(v_nes_2029_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go(lean_object* v_00_u03c3_2034_, lean_object* v_00_u03b1_2035_, lean_object* v_00_u03b2_2036_, lean_object* v_x_2037_, lean_object* v_x_2038_, lean_object* v_f_2039_, lean_object* v_old_2040_, lean_object* v_new_2041_, lean_object* v_old_2042_, lean_object* v_acc_2043_){
_start:
{
lean_object* v___x_2044_; 
v___x_2044_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg(v_x_2037_, v_x_2038_, v_f_2039_, v_old_2040_, v_new_2041_, v_old_2042_, v_acc_2043_);
return v___x_2044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___boxed(lean_object* v_00_u03c3_2045_, lean_object* v_00_u03b1_2046_, lean_object* v_00_u03b2_2047_, lean_object* v_x_2048_, lean_object* v_x_2049_, lean_object* v_f_2050_, lean_object* v_old_2051_, lean_object* v_new_2052_, lean_object* v_old_2053_, lean_object* v_acc_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go(v_00_u03c3_2045_, v_00_u03b1_2046_, v_00_u03b2_2047_, v_x_2048_, v_x_2049_, v_f_2050_, v_old_2051_, v_new_2052_, v_old_2053_, v_acc_2054_);
lean_dec_ref(v_old_2053_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe___redArg(lean_object* v_x_2056_, lean_object* v_x_2057_, lean_object* v_f_2058_, lean_object* v_new_2059_, lean_object* v_old_2060_, lean_object* v_init_2061_){
_start:
{
lean_object* v___x_2062_; 
lean_inc_ref(v_old_2060_);
v___x_2062_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg(v_x_2056_, v_x_2057_, v_f_2058_, v_old_2060_, v_new_2059_, v_old_2060_, v_init_2061_);
lean_dec_ref(v_old_2060_);
return v___x_2062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe(lean_object* v_00_u03c3_2063_, lean_object* v_00_u03b1_2064_, lean_object* v_00_u03b2_2065_, lean_object* v_x_2066_, lean_object* v_x_2067_, lean_object* v_f_2068_, lean_object* v_new_2069_, lean_object* v_old_2070_, lean_object* v_init_2071_){
_start:
{
lean_object* v___x_2072_; 
lean_inc_ref(v_old_2070_);
v___x_2072_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlNewEntriesUnsafe_go___redArg(v_x_2066_, v_x_2067_, v_f_2068_, v_old_2070_, v_new_2069_, v_old_2070_, v_init_2071_);
lean_dec_ref(v_old_2070_);
return v___x_2072_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg___lam__0(lean_object* v_x_2073_){
_start:
{
if (lean_ptr_tag(v_x_2073_) == 0)
{
lean_object* v_a_2074_; lean_object* v___x_2076_; uint8_t v_isShared_2077_; uint8_t v_isSharedCheck_2081_; 
v_a_2074_ = lean_ctor_get(v_x_2073_, 0);
v_isSharedCheck_2081_ = !lean_is_exclusive(v_x_2073_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_2076_ = v_x_2073_;
v_isShared_2077_ = v_isSharedCheck_2081_;
goto v_resetjp_2075_;
}
else
{
lean_inc(v_a_2074_);
lean_dec(v_x_2073_);
v___x_2076_ = lean_box(0);
v_isShared_2077_ = v_isSharedCheck_2081_;
goto v_resetjp_2075_;
}
v_resetjp_2075_:
{
lean_object* v___x_2079_; 
if (v_isShared_2077_ == 0)
{
v___x_2079_ = v___x_2076_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v_a_2074_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
return v___x_2079_;
}
}
}
else
{
lean_object* v_a_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2089_; 
v_a_2082_ = lean_ctor_get(v_x_2073_, 0);
v_isSharedCheck_2089_ = !lean_is_exclusive(v_x_2073_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2084_ = v_x_2073_;
v_isShared_2085_ = v_isSharedCheck_2089_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_a_2082_);
lean_dec(v_x_2073_);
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
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v_a_2082_);
v___x_2087_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
return v___x_2087_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg___lam__1(lean_object* v_toPure_2090_, lean_object* v_result_2091_){
_start:
{
lean_object* v_a_2092_; lean_object* v___x_2093_; 
v_a_2092_ = lean_ctor_get(v_result_2091_, 0);
lean_inc(v_a_2092_);
lean_dec_ref(v_result_2091_);
v___x_2093_ = lean_apply_2(v_toPure_2090_, lean_box(0), v_a_2092_);
return v___x_2093_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg___lam__2(lean_object* v_toFunctor_2094_, lean_object* v_f_2095_, lean_object* v_intoError_2096_, lean_object* v_s_2097_, lean_object* v_a_2098_, lean_object* v_b_2099_){
_start:
{
lean_object* v_map_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2109_; 
v_map_2100_ = lean_ctor_get(v_toFunctor_2094_, 0);
v_isSharedCheck_2109_ = !lean_is_exclusive(v_toFunctor_2094_);
if (v_isSharedCheck_2109_ == 0)
{
lean_object* v_unused_2110_; 
v_unused_2110_ = lean_ctor_get(v_toFunctor_2094_, 1);
lean_dec(v_unused_2110_);
v___x_2102_ = v_toFunctor_2094_;
v_isShared_2103_ = v_isSharedCheck_2109_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_map_2100_);
lean_dec(v_toFunctor_2094_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2109_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2105_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 1, v_b_2099_);
lean_ctor_set(v___x_2102_, 0, v_a_2098_);
v___x_2105_ = v___x_2102_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v_a_2098_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_b_2099_);
v___x_2105_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; 
v___x_2106_ = lean_apply_2(v_f_2095_, v___x_2105_, v_s_2097_);
v___x_2107_ = lean_apply_4(v_map_2100_, lean_box(0), lean_box(0), v_intoError_2096_, v___x_2106_);
return v___x_2107_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg(lean_object* v_inst_2112_, lean_object* v_map_2113_, lean_object* v_init_2114_, lean_object* v_f_2115_){
_start:
{
lean_object* v_toApplicative_2116_; lean_object* v_toBind_2117_; lean_object* v___f_2118_; lean_object* v___f_2119_; lean_object* v___f_2120_; lean_object* v___f_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v_toFunctor_2128_; lean_object* v_toPure_2129_; lean_object* v_intoError_2130_; lean_object* v___f_2131_; lean_object* v___f_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
v_toApplicative_2116_ = lean_ctor_get(v_inst_2112_, 0);
lean_inc_ref(v_toApplicative_2116_);
v_toBind_2117_ = lean_ctor_get(v_inst_2112_, 1);
lean_inc(v_toBind_2117_);
lean_inc_ref_n(v_inst_2112_, 6);
v___f_2118_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_2118_, 0, v_inst_2112_);
v___f_2119_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_2119_, 0, v_inst_2112_);
v___f_2120_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_2120_, 0, v_inst_2112_);
v___f_2121_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_2121_, 0, v_inst_2112_);
v___x_2122_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_2122_, 0, lean_box(0));
lean_closure_set(v___x_2122_, 1, lean_box(0));
lean_closure_set(v___x_2122_, 2, v_inst_2112_);
v___x_2123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2122_);
lean_ctor_set(v___x_2123_, 1, v___f_2118_);
v___x_2124_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_2124_, 0, lean_box(0));
lean_closure_set(v___x_2124_, 1, lean_box(0));
lean_closure_set(v___x_2124_, 2, v_inst_2112_);
v___x_2125_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2123_);
lean_ctor_set(v___x_2125_, 1, v___x_2124_);
lean_ctor_set(v___x_2125_, 2, v___f_2119_);
lean_ctor_set(v___x_2125_, 3, v___f_2120_);
lean_ctor_set(v___x_2125_, 4, v___f_2121_);
v___x_2126_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_2126_, 0, lean_box(0));
lean_closure_set(v___x_2126_, 1, lean_box(0));
lean_closure_set(v___x_2126_, 2, v_inst_2112_);
v___x_2127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2125_);
lean_ctor_set(v___x_2127_, 1, v___x_2126_);
v_toFunctor_2128_ = lean_ctor_get(v_toApplicative_2116_, 0);
lean_inc_ref(v_toFunctor_2128_);
v_toPure_2129_ = lean_ctor_get(v_toApplicative_2116_, 1);
lean_inc(v_toPure_2129_);
lean_dec_ref(v_toApplicative_2116_);
v_intoError_2130_ = ((lean_object*)(l_Lean_PersistentHashMap_forIn___redArg___closed__0));
v___f_2131_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2131_, 0, v_toPure_2129_);
v___f_2132_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___redArg___lam__2), 6, 3);
lean_closure_set(v___f_2132_, 0, v_toFunctor_2128_);
lean_closure_set(v___f_2132_, 1, v_f_2115_);
lean_closure_set(v___f_2132_, 2, v_intoError_2130_);
lean_inc_ref(v_map_2113_);
v___x_2133_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_2127_, v___f_2132_, v_map_2113_, v_init_2114_);
v___x_2134_ = lean_apply_4(v_toBind_2117_, lean_box(0), lean_box(0), v___x_2133_, v___f_2131_);
return v___x_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___redArg___boxed(lean_object* v_inst_2135_, lean_object* v_map_2136_, lean_object* v_init_2137_, lean_object* v_f_2138_){
_start:
{
lean_object* v_res_2139_; 
v_res_2139_ = l_Lean_PersistentHashMap_forIn___redArg(v_inst_2135_, v_map_2136_, v_init_2137_, v_f_2138_);
lean_dec_ref(v_map_2136_);
return v_res_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn(lean_object* v_m_2140_, lean_object* v_00_u03c3_2141_, lean_object* v_00_u03b1_2142_, lean_object* v_00_u03b2_2143_, lean_object* v_x_2144_, lean_object* v_x_2145_, lean_object* v_inst_2146_, lean_object* v_map_2147_, lean_object* v_init_2148_, lean_object* v_f_2149_){
_start:
{
lean_object* v___x_2150_; 
v___x_2150_ = l_Lean_PersistentHashMap_forIn___redArg(v_inst_2146_, v_map_2147_, v_init_2148_, v_f_2149_);
return v___x_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___boxed(lean_object* v_m_2151_, lean_object* v_00_u03c3_2152_, lean_object* v_00_u03b1_2153_, lean_object* v_00_u03b2_2154_, lean_object* v_x_2155_, lean_object* v_x_2156_, lean_object* v_inst_2157_, lean_object* v_map_2158_, lean_object* v_init_2159_, lean_object* v_f_2160_){
_start:
{
lean_object* v_res_2161_; 
v_res_2161_ = l_Lean_PersistentHashMap_forIn(v_m_2151_, v_00_u03c3_2152_, v_00_u03b1_2153_, v_00_u03b2_2154_, v_x_2155_, v_x_2156_, v_inst_2157_, v_map_2158_, v_init_2159_, v_f_2160_);
lean_dec_ref(v_map_2158_);
lean_dec_ref(v_x_2156_);
lean_dec_ref(v_x_2155_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad___redArg___lam__0(lean_object* v_inst_2162_, lean_object* v_00_u03b2_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
lean_object* v___x_2167_; 
v___x_2167_ = l_Lean_PersistentHashMap_forIn___redArg(v_inst_2162_, v___y_2164_, v___y_2165_, v___y_2166_);
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad___redArg___lam__0___boxed(lean_object* v_inst_2168_, lean_object* v_00_u03b2_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_){
_start:
{
lean_object* v_res_2173_; 
v_res_2173_ = l_Lean_PersistentHashMap_instForInProdOfMonad___redArg___lam__0(v_inst_2168_, v_00_u03b2_2169_, v___y_2170_, v___y_2171_, v___y_2172_);
lean_dec_ref(v___y_2170_);
return v_res_2173_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad___redArg(lean_object* v_inst_2174_){
_start:
{
lean_object* v___f_2175_; 
v___f_2175_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_instForInProdOfMonad___redArg___lam__0___boxed), 5, 1);
lean_closure_set(v___f_2175_, 0, v_inst_2174_);
return v___f_2175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad(lean_object* v_m_2176_, lean_object* v_00_u03b1_2177_, lean_object* v_00_u03b2_2178_, lean_object* v_x_2179_, lean_object* v_x_2180_, lean_object* v_inst_2181_){
_start:
{
lean_object* v___f_2182_; 
v___f_2182_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_instForInProdOfMonad___redArg___lam__0___boxed), 5, 1);
lean_closure_set(v___f_2182_, 0, v_inst_2181_);
return v___f_2182_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_instForInProdOfMonad___boxed(lean_object* v_m_2183_, lean_object* v_00_u03b1_2184_, lean_object* v_00_u03b2_2185_, lean_object* v_x_2186_, lean_object* v_x_2187_, lean_object* v_inst_2188_){
_start:
{
lean_object* v_res_2189_; 
v_res_2189_ = l_Lean_PersistentHashMap_instForInProdOfMonad(v_m_2183_, v_00_u03b1_2184_, v_00_u03b2_2185_, v_x_2186_, v_x_2187_, v_inst_2188_);
lean_dec_ref(v_x_2187_);
lean_dec_ref(v_x_2186_);
return v_res_2189_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__0(lean_object* v_toPure_2190_, lean_object* v_entries_x27_2191_){
_start:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2192_, 0, v_entries_x27_2191_);
v___x_2193_ = lean_apply_2(v_toPure_2190_, lean_box(0), v___x_2192_);
return v___x_2193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__1(lean_object* v_toPure_2194_, lean_object* v_____do__lift_2195_){
_start:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; 
v___x_2196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2196_, 0, v_____do__lift_2195_);
v___x_2197_ = lean_apply_2(v_toPure_2194_, lean_box(0), v___x_2196_);
return v___x_2197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__2(lean_object* v_key_2198_, lean_object* v_toPure_2199_, lean_object* v_____do__lift_2200_){
_start:
{
lean_object* v___x_2201_; lean_object* v___x_2202_; 
v___x_2201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2201_, 0, v_key_2198_);
lean_ctor_set(v___x_2201_, 1, v_____do__lift_2200_);
v___x_2202_ = lean_apply_2(v_toPure_2199_, lean_box(0), v___x_2201_);
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__4(lean_object* v_ks_2203_, lean_object* v_toPure_2204_, lean_object* v_____x_2205_){
_start:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; 
v___x_2206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2206_, 0, v_ks_2203_);
lean_ctor_set(v___x_2206_, 1, v_____x_2205_);
v___x_2207_ = lean_apply_2(v_toPure_2204_, lean_box(0), v___x_2206_);
return v___x_2207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg(lean_object* v_inst_2208_, lean_object* v_f_2209_, lean_object* v_n_2210_){
_start:
{
if (lean_ptr_tag(v_n_2210_) == 0)
{
lean_object* v_toApplicative_2211_; lean_object* v_toBind_2212_; lean_object* v_toPure_2213_; lean_object* v_es_2214_; lean_object* v___f_2215_; lean_object* v___f_2216_; lean_object* v___f_2217_; size_t v_sz_2218_; size_t v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
v_toApplicative_2211_ = lean_ctor_get(v_inst_2208_, 0);
v_toBind_2212_ = lean_ctor_get(v_inst_2208_, 1);
lean_inc_n(v_toBind_2212_, 2);
v_toPure_2213_ = lean_ctor_get(v_toApplicative_2211_, 1);
v_es_2214_ = lean_ctor_get(v_n_2210_, 0);
lean_inc_ref(v_es_2214_);
lean_dec_ref_known(v_n_2210_, 1);
lean_inc_n(v_toPure_2213_, 3);
v___f_2215_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_mapMAux___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2215_, 0, v_toPure_2213_);
v___f_2216_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_mapMAux___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2216_, 0, v_toPure_2213_);
lean_inc_ref(v_inst_2208_);
v___f_2217_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_mapMAux___redArg___lam__3), 6, 5);
lean_closure_set(v___f_2217_, 0, v_toPure_2213_);
lean_closure_set(v___f_2217_, 1, v_f_2209_);
lean_closure_set(v___f_2217_, 2, v_toBind_2212_);
lean_closure_set(v___f_2217_, 3, v_inst_2208_);
lean_closure_set(v___f_2217_, 4, v___f_2216_);
v_sz_2218_ = lean_array_size(v_es_2214_);
v___x_2219_ = ((size_t)0ULL);
v___x_2220_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2208_, v___f_2217_, v_sz_2218_, v___x_2219_, v_es_2214_);
v___x_2221_ = lean_apply_4(v_toBind_2212_, lean_box(0), lean_box(0), v___x_2220_, v___f_2215_);
return v___x_2221_;
}
else
{
lean_object* v_toApplicative_2222_; lean_object* v_toBind_2223_; lean_object* v_toPure_2224_; lean_object* v_ks_2225_; lean_object* v_vs_2226_; lean_object* v___f_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v_toApplicative_2222_ = lean_ctor_get(v_inst_2208_, 0);
v_toBind_2223_ = lean_ctor_get(v_inst_2208_, 1);
lean_inc(v_toBind_2223_);
v_toPure_2224_ = lean_ctor_get(v_toApplicative_2222_, 1);
v_ks_2225_ = lean_ctor_get(v_n_2210_, 0);
lean_inc_ref(v_ks_2225_);
v_vs_2226_ = lean_ctor_get(v_n_2210_, 1);
lean_inc_ref(v_vs_2226_);
lean_dec_ref_known(v_n_2210_, 2);
lean_inc(v_toPure_2224_);
v___f_2227_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_mapMAux___redArg___lam__4), 3, 2);
lean_closure_set(v___f_2227_, 0, v_ks_2225_);
lean_closure_set(v___f_2227_, 1, v_toPure_2224_);
v___x_2228_ = l_Array_mapM_x27___redArg(v_inst_2208_, v_f_2209_, v_vs_2226_);
v___x_2229_ = lean_apply_4(v_toBind_2223_, lean_box(0), lean_box(0), v___x_2228_, v___f_2227_);
return v___x_2229_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___redArg___lam__3(lean_object* v_toPure_2230_, lean_object* v_f_2231_, lean_object* v_toBind_2232_, lean_object* v_inst_2233_, lean_object* v___f_2234_, lean_object* v_x_2235_){
_start:
{
switch(lean_obj_tag(v_x_2235_))
{
case 0:
{
lean_object* v_key_2236_; lean_object* v_val_2237_; lean_object* v___f_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
lean_dec(v___f_2234_);
lean_dec_ref(v_inst_2233_);
v_key_2236_ = lean_ctor_get(v_x_2235_, 0);
lean_inc(v_key_2236_);
v_val_2237_ = lean_ctor_get(v_x_2235_, 1);
lean_inc(v_val_2237_);
lean_dec_ref_known(v_x_2235_, 2);
v___f_2238_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_mapMAux___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2238_, 0, v_key_2236_);
lean_closure_set(v___f_2238_, 1, v_toPure_2230_);
v___x_2239_ = lean_apply_1(v_f_2231_, v_val_2237_);
v___x_2240_ = lean_apply_4(v_toBind_2232_, lean_box(0), lean_box(0), v___x_2239_, v___f_2238_);
return v___x_2240_;
}
case 1:
{
lean_object* v_node_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
lean_dec(v_toPure_2230_);
v_node_2241_ = lean_ctor_get(v_x_2235_, 0);
lean_inc(v_node_2241_);
lean_dec_ref_known(v_x_2235_, 1);
v___x_2242_ = l_Lean_PersistentHashMap_mapMAux___redArg(v_inst_2233_, v_f_2231_, v_node_2241_);
v___x_2243_ = lean_apply_4(v_toBind_2232_, lean_box(0), lean_box(0), v___x_2242_, v___f_2234_);
return v___x_2243_;
}
case 2:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; 
lean_dec(v___f_2234_);
lean_dec_ref(v_inst_2233_);
lean_dec(v_toBind_2232_);
lean_dec(v_f_2231_);
v___x_2244_ = lean_box(2);
v___x_2245_ = lean_apply_2(v_toPure_2230_, lean_box(0), v___x_2244_);
return v___x_2245_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux(lean_object* v_00_u03b1_2246_, lean_object* v_00_u03b2_2247_, lean_object* v_00_u03c3_2248_, lean_object* v_m_2249_, lean_object* v_inst_2250_, lean_object* v_f_2251_, lean_object* v_n_2252_){
_start:
{
lean_object* v___x_2253_; 
v___x_2253_ = l_Lean_PersistentHashMap_mapMAux___redArg(v_inst_2250_, v_f_2251_, v_n_2252_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___redArg___lam__0(lean_object* v_toPure_2254_, lean_object* v_root_2255_){
_start:
{
lean_object* v___x_2256_; 
v___x_2256_ = lean_apply_2(v_toPure_2254_, lean_box(0), v_root_2255_);
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___redArg(lean_object* v_inst_2257_, lean_object* v_pm_2258_, lean_object* v_f_2259_){
_start:
{
lean_object* v_toApplicative_2260_; lean_object* v_toBind_2261_; lean_object* v_toPure_2262_; lean_object* v___x_2263_; lean_object* v___f_2264_; lean_object* v___x_2265_; 
v_toApplicative_2260_ = lean_ctor_get(v_inst_2257_, 0);
v_toBind_2261_ = lean_ctor_get(v_inst_2257_, 1);
lean_inc(v_toBind_2261_);
v_toPure_2262_ = lean_ctor_get(v_toApplicative_2260_, 1);
lean_inc(v_toPure_2262_);
v___x_2263_ = l_Lean_PersistentHashMap_mapMAux___redArg(v_inst_2257_, v_f_2259_, v_pm_2258_);
v___f_2264_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_mapM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2264_, 0, v_toPure_2262_);
v___x_2265_ = lean_apply_4(v_toBind_2261_, lean_box(0), lean_box(0), v___x_2263_, v___f_2264_);
return v___x_2265_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM(lean_object* v_00_u03b1_2266_, lean_object* v_00_u03b2_2267_, lean_object* v_00_u03c3_2268_, lean_object* v_m_2269_, lean_object* v_inst_2270_, lean_object* v_x_2271_, lean_object* v_x_2272_, lean_object* v_pm_2273_, lean_object* v_f_2274_){
_start:
{
lean_object* v___x_2275_; 
v___x_2275_ = l_Lean_PersistentHashMap_mapM___redArg(v_inst_2270_, v_pm_2273_, v_f_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___boxed(lean_object* v_00_u03b1_2276_, lean_object* v_00_u03b2_2277_, lean_object* v_00_u03c3_2278_, lean_object* v_m_2279_, lean_object* v_inst_2280_, lean_object* v_x_2281_, lean_object* v_x_2282_, lean_object* v_pm_2283_, lean_object* v_f_2284_){
_start:
{
lean_object* v_res_2285_; 
v_res_2285_ = l_Lean_PersistentHashMap_mapM(v_00_u03b1_2276_, v_00_u03b2_2277_, v_00_u03c3_2278_, v_m_2279_, v_inst_2280_, v_x_2281_, v_x_2282_, v_pm_2283_, v_f_2284_);
lean_dec_ref(v_x_2282_);
lean_dec_ref(v_x_2281_);
return v_res_2285_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___redArg___lam__0(lean_object* v_f_2286_, lean_object* v_x_2287_){
_start:
{
lean_object* v___x_2288_; 
v___x_2288_ = lean_apply_1(v_f_2286_, v_x_2287_);
return v___x_2288_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___redArg(lean_object* v_pm_2289_, lean_object* v_f_2290_){
_start:
{
lean_object* v___f_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; 
v___f_2291_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2291_, 0, v_f_2290_);
v___x_2292_ = ((lean_object*)(l_Lean_PersistentHashMap_foldl___redArg___closed__9));
v___x_2293_ = l_Lean_PersistentHashMap_mapM___redArg(v___x_2292_, v_pm_2289_, v___f_2291_);
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map(lean_object* v_00_u03b1_2294_, lean_object* v_00_u03b2_2295_, lean_object* v_00_u03c3_2296_, lean_object* v_x_2297_, lean_object* v_x_2298_, lean_object* v_pm_2299_, lean_object* v_f_2300_){
_start:
{
lean_object* v___x_2301_; 
v___x_2301_ = l_Lean_PersistentHashMap_map___redArg(v_pm_2299_, v_f_2300_);
return v___x_2301_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___boxed(lean_object* v_00_u03b1_2302_, lean_object* v_00_u03b2_2303_, lean_object* v_00_u03c3_2304_, lean_object* v_x_2305_, lean_object* v_x_2306_, lean_object* v_pm_2307_, lean_object* v_f_2308_){
_start:
{
lean_object* v_res_2309_; 
v_res_2309_ = l_Lean_PersistentHashMap_map(v_00_u03b1_2302_, v_00_u03b2_2303_, v_00_u03c3_2304_, v_x_2305_, v_x_2306_, v_pm_2307_, v_f_2308_);
lean_dec_ref(v_x_2306_);
lean_dec_ref(v_x_2305_);
return v_res_2309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___redArg___lam__0(lean_object* v_ps_2310_, lean_object* v_k_2311_, lean_object* v_v_2312_){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2313_, 0, v_k_2311_);
lean_ctor_set(v___x_2313_, 1, v_v_2312_);
v___x_2314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2313_);
lean_ctor_set(v___x_2314_, 1, v_ps_2310_);
return v___x_2314_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___redArg(lean_object* v_m_2316_){
_start:
{
lean_object* v___f_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; 
v___f_2317_ = ((lean_object*)(l_Lean_PersistentHashMap_toList___redArg___closed__0));
v___x_2318_ = lean_box(0);
v___x_2319_ = l_Lean_PersistentHashMap_foldl___redArg(v_m_2316_, v___f_2317_, v___x_2318_);
return v___x_2319_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList(lean_object* v_00_u03b1_2320_, lean_object* v_00_u03b2_2321_, lean_object* v_x_2322_, lean_object* v_x_2323_, lean_object* v_m_2324_){
_start:
{
lean_object* v___x_2325_; 
v___x_2325_ = l_Lean_PersistentHashMap_toList___redArg(v_m_2324_);
return v___x_2325_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___boxed(lean_object* v_00_u03b1_2326_, lean_object* v_00_u03b2_2327_, lean_object* v_x_2328_, lean_object* v_x_2329_, lean_object* v_m_2330_){
_start:
{
lean_object* v_res_2331_; 
v_res_2331_ = l_Lean_PersistentHashMap_toList(v_00_u03b1_2326_, v_00_u03b2_2327_, v_x_2328_, v_x_2329_, v_m_2330_);
lean_dec_ref(v_x_2329_);
lean_dec_ref(v_x_2328_);
return v_res_2331_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___redArg___lam__0(lean_object* v_ps_2332_, lean_object* v_k_2333_, lean_object* v_v_2334_){
_start:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2335_, 0, v_k_2333_);
lean_ctor_set(v___x_2335_, 1, v_v_2334_);
v___x_2336_ = lean_array_push(v_ps_2332_, v___x_2335_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___redArg(lean_object* v_m_2340_){
_start:
{
lean_object* v___f_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___f_2341_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___redArg___closed__0));
v___x_2342_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___redArg___closed__1));
v___x_2343_ = l_Lean_PersistentHashMap_foldl___redArg(v_m_2340_, v___f_2341_, v___x_2342_);
return v___x_2343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray(lean_object* v_00_u03b1_2344_, lean_object* v_00_u03b2_2345_, lean_object* v_x_2346_, lean_object* v_x_2347_, lean_object* v_m_2348_){
_start:
{
lean_object* v___x_2349_; 
v___x_2349_ = l_Lean_PersistentHashMap_toArray___redArg(v_m_2348_);
return v___x_2349_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___boxed(lean_object* v_00_u03b1_2350_, lean_object* v_00_u03b2_2351_, lean_object* v_x_2352_, lean_object* v_x_2353_, lean_object* v_m_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l_Lean_PersistentHashMap_toArray(v_00_u03b1_2350_, v_00_u03b2_2351_, v_x_2352_, v_x_2353_, v_m_2354_);
lean_dec_ref(v_x_2353_);
lean_dec_ref(v_x_2352_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_collectStats___redArg(lean_object* v_x_2356_, lean_object* v_x_2357_, lean_object* v_x_2358_){
_start:
{
if (lean_ptr_tag(v_x_2356_) == 0)
{
lean_object* v_es_2359_; lean_object* v_numNodes_2360_; lean_object* v_numNull_2361_; lean_object* v_numCollisions_2362_; lean_object* v_maxDepth_2363_; lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2381_; 
v_es_2359_ = lean_ctor_get(v_x_2356_, 0);
v_numNodes_2360_ = lean_ctor_get(v_x_2357_, 0);
v_numNull_2361_ = lean_ctor_get(v_x_2357_, 1);
v_numCollisions_2362_ = lean_ctor_get(v_x_2357_, 2);
v_maxDepth_2363_ = lean_ctor_get(v_x_2357_, 3);
v_isSharedCheck_2381_ = !lean_is_exclusive(v_x_2357_);
if (v_isSharedCheck_2381_ == 0)
{
v___x_2365_ = v_x_2357_;
v_isShared_2366_ = v_isSharedCheck_2381_;
goto v_resetjp_2364_;
}
else
{
lean_inc(v_maxDepth_2363_);
lean_inc(v_numCollisions_2362_);
lean_inc(v_numNull_2361_);
lean_inc(v_numNodes_2360_);
lean_dec(v_x_2357_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2381_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___y_2370_; uint8_t v___x_2380_; 
v___x_2367_ = lean_unsigned_to_nat(1u);
v___x_2368_ = lean_nat_add(v_numNodes_2360_, v___x_2367_);
lean_dec(v_numNodes_2360_);
v___x_2380_ = lean_nat_dec_le(v_maxDepth_2363_, v_x_2358_);
if (v___x_2380_ == 0)
{
v___y_2370_ = v_maxDepth_2363_;
goto v___jp_2369_;
}
else
{
lean_dec(v_maxDepth_2363_);
lean_inc(v_x_2358_);
v___y_2370_ = v_x_2358_;
goto v___jp_2369_;
}
v___jp_2369_:
{
lean_object* v_stats_2372_; 
if (v_isShared_2366_ == 0)
{
lean_ctor_set(v___x_2365_, 3, v___y_2370_);
lean_ctor_set(v___x_2365_, 0, v___x_2368_);
v_stats_2372_ = v___x_2365_;
goto v_reusejp_2371_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v___x_2368_);
lean_ctor_set(v_reuseFailAlloc_2379_, 1, v_numNull_2361_);
lean_ctor_set(v_reuseFailAlloc_2379_, 2, v_numCollisions_2362_);
lean_ctor_set(v_reuseFailAlloc_2379_, 3, v___y_2370_);
v_stats_2372_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2371_;
}
v_reusejp_2371_:
{
lean_object* v___x_2373_; lean_object* v___x_2374_; uint8_t v___x_2375_; 
v___x_2373_ = lean_unsigned_to_nat(0u);
v___x_2374_ = lean_array_get_size(v_es_2359_);
v___x_2375_ = lean_nat_dec_lt(v___x_2373_, v___x_2374_);
if (v___x_2375_ == 0)
{
lean_dec(v_x_2358_);
return v_stats_2372_;
}
else
{
size_t v___x_2376_; size_t v___x_2377_; lean_object* v___x_2378_; 
v___x_2376_ = ((size_t)0ULL);
v___x_2377_ = lean_usize_of_nat(v___x_2374_);
v___x_2378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___redArg(v_x_2358_, v_es_2359_, v___x_2376_, v___x_2377_, v_stats_2372_);
lean_dec(v_x_2358_);
return v___x_2378_;
}
}
}
}
}
else
{
lean_object* v_ks_2382_; lean_object* v_numNodes_2383_; lean_object* v_numNull_2384_; lean_object* v_numCollisions_2385_; lean_object* v_maxDepth_2386_; lean_object* v___x_2388_; uint8_t v_isShared_2389_; uint8_t v_isSharedCheck_2402_; 
v_ks_2382_ = lean_ctor_get(v_x_2356_, 0);
v_numNodes_2383_ = lean_ctor_get(v_x_2357_, 0);
v_numNull_2384_ = lean_ctor_get(v_x_2357_, 1);
v_numCollisions_2385_ = lean_ctor_get(v_x_2357_, 2);
v_maxDepth_2386_ = lean_ctor_get(v_x_2357_, 3);
v_isSharedCheck_2402_ = !lean_is_exclusive(v_x_2357_);
if (v_isSharedCheck_2402_ == 0)
{
v___x_2388_ = v_x_2357_;
v_isShared_2389_ = v_isSharedCheck_2402_;
goto v_resetjp_2387_;
}
else
{
lean_inc(v_maxDepth_2386_);
lean_inc(v_numCollisions_2385_);
lean_inc(v_numNull_2384_);
lean_inc(v_numNodes_2383_);
lean_dec(v_x_2357_);
v___x_2388_ = lean_box(0);
v_isShared_2389_ = v_isSharedCheck_2402_;
goto v_resetjp_2387_;
}
v_resetjp_2387_:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; uint8_t v___x_2395_; 
v___x_2390_ = lean_unsigned_to_nat(1u);
v___x_2391_ = lean_nat_add(v_numNodes_2383_, v___x_2390_);
lean_dec(v_numNodes_2383_);
v___x_2392_ = lean_array_get_size(v_ks_2382_);
v___x_2393_ = lean_nat_add(v_numCollisions_2385_, v___x_2392_);
lean_dec(v_numCollisions_2385_);
v___x_2394_ = lean_nat_sub(v___x_2393_, v___x_2390_);
lean_dec(v___x_2393_);
v___x_2395_ = lean_nat_dec_le(v_maxDepth_2386_, v_x_2358_);
if (v___x_2395_ == 0)
{
lean_object* v___x_2397_; 
lean_dec(v_x_2358_);
if (v_isShared_2389_ == 0)
{
lean_ctor_set(v___x_2388_, 2, v___x_2394_);
lean_ctor_set(v___x_2388_, 0, v___x_2391_);
v___x_2397_ = v___x_2388_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v___x_2391_);
lean_ctor_set(v_reuseFailAlloc_2398_, 1, v_numNull_2384_);
lean_ctor_set(v_reuseFailAlloc_2398_, 2, v___x_2394_);
lean_ctor_set(v_reuseFailAlloc_2398_, 3, v_maxDepth_2386_);
v___x_2397_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
return v___x_2397_;
}
}
else
{
lean_object* v___x_2400_; 
lean_dec(v_maxDepth_2386_);
if (v_isShared_2389_ == 0)
{
lean_ctor_set(v___x_2388_, 3, v_x_2358_);
lean_ctor_set(v___x_2388_, 2, v___x_2394_);
lean_ctor_set(v___x_2388_, 0, v___x_2391_);
v___x_2400_ = v___x_2388_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v___x_2391_);
lean_ctor_set(v_reuseFailAlloc_2401_, 1, v_numNull_2384_);
lean_ctor_set(v_reuseFailAlloc_2401_, 2, v___x_2394_);
lean_ctor_set(v_reuseFailAlloc_2401_, 3, v_x_2358_);
v___x_2400_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
return v___x_2400_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___redArg(lean_object* v_x_2403_, lean_object* v_as_2404_, size_t v_i_2405_, size_t v_stop_2406_, lean_object* v_b_2407_){
_start:
{
lean_object* v___y_2409_; uint8_t v___x_2413_; 
v___x_2413_ = lean_usize_dec_eq(v_i_2405_, v_stop_2406_);
if (v___x_2413_ == 0)
{
lean_object* v___x_2414_; lean_object* v___x_2415_; 
v___x_2414_ = lean_unsigned_to_nat(1u);
v___x_2415_ = lean_array_uget_borrowed(v_as_2404_, v_i_2405_);
switch(lean_obj_tag(v___x_2415_))
{
case 0:
{
v___y_2409_ = v_b_2407_;
goto v___jp_2408_;
}
case 1:
{
lean_object* v_node_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v_node_2416_ = lean_ctor_get(v___x_2415_, 0);
v___x_2417_ = lean_nat_add(v_x_2403_, v___x_2414_);
v___x_2418_ = l_Lean_PersistentHashMap_collectStats___redArg(v_node_2416_, v_b_2407_, v___x_2417_);
v___y_2409_ = v___x_2418_;
goto v___jp_2408_;
}
case 2:
{
lean_object* v_numNodes_2419_; lean_object* v_numNull_2420_; lean_object* v_numCollisions_2421_; lean_object* v_maxDepth_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2430_; 
v_numNodes_2419_ = lean_ctor_get(v_b_2407_, 0);
v_numNull_2420_ = lean_ctor_get(v_b_2407_, 1);
v_numCollisions_2421_ = lean_ctor_get(v_b_2407_, 2);
v_maxDepth_2422_ = lean_ctor_get(v_b_2407_, 3);
v_isSharedCheck_2430_ = !lean_is_exclusive(v_b_2407_);
if (v_isSharedCheck_2430_ == 0)
{
v___x_2424_ = v_b_2407_;
v_isShared_2425_ = v_isSharedCheck_2430_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_maxDepth_2422_);
lean_inc(v_numCollisions_2421_);
lean_inc(v_numNull_2420_);
lean_inc(v_numNodes_2419_);
lean_dec(v_b_2407_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2430_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
lean_object* v___x_2426_; lean_object* v___x_2428_; 
v___x_2426_ = lean_nat_add(v_numNull_2420_, v___x_2414_);
lean_dec(v_numNull_2420_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 1, v___x_2426_);
v___x_2428_ = v___x_2424_;
goto v_reusejp_2427_;
}
else
{
lean_object* v_reuseFailAlloc_2429_; 
v_reuseFailAlloc_2429_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2429_, 0, v_numNodes_2419_);
lean_ctor_set(v_reuseFailAlloc_2429_, 1, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2429_, 2, v_numCollisions_2421_);
lean_ctor_set(v_reuseFailAlloc_2429_, 3, v_maxDepth_2422_);
v___x_2428_ = v_reuseFailAlloc_2429_;
goto v_reusejp_2427_;
}
v_reusejp_2427_:
{
v___y_2409_ = v___x_2428_;
goto v___jp_2408_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_b_2407_;
}
v___jp_2408_:
{
size_t v___x_2410_; size_t v___x_2411_; 
v___x_2410_ = ((size_t)1ULL);
v___x_2411_ = lean_usize_add(v_i_2405_, v___x_2410_);
v_i_2405_ = v___x_2411_;
v_b_2407_ = v___y_2409_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___redArg___boxed(lean_object* v_x_2431_, lean_object* v_as_2432_, lean_object* v_i_2433_, lean_object* v_stop_2434_, lean_object* v_b_2435_){
_start:
{
size_t v_i_boxed_2436_; size_t v_stop_boxed_2437_; lean_object* v_res_2438_; 
v_i_boxed_2436_ = lean_unbox_usize(v_i_2433_);
lean_dec(v_i_2433_);
v_stop_boxed_2437_ = lean_unbox_usize(v_stop_2434_);
lean_dec(v_stop_2434_);
v_res_2438_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___redArg(v_x_2431_, v_as_2432_, v_i_boxed_2436_, v_stop_boxed_2437_, v_b_2435_);
lean_dec_ref(v_as_2432_);
lean_dec(v_x_2431_);
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_collectStats___redArg___boxed(lean_object* v_x_2439_, lean_object* v_x_2440_, lean_object* v_x_2441_){
_start:
{
lean_object* v_res_2442_; 
v_res_2442_ = l_Lean_PersistentHashMap_collectStats___redArg(v_x_2439_, v_x_2440_, v_x_2441_);
lean_dec_ref(v_x_2439_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_collectStats(lean_object* v_00_u03b1_2443_, lean_object* v_00_u03b2_2444_, lean_object* v_x_2445_, lean_object* v_x_2446_, lean_object* v_x_2447_){
_start:
{
lean_object* v___x_2448_; 
v___x_2448_ = l_Lean_PersistentHashMap_collectStats___redArg(v_x_2445_, v_x_2446_, v_x_2447_);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_collectStats___boxed(lean_object* v_00_u03b1_2449_, lean_object* v_00_u03b2_2450_, lean_object* v_x_2451_, lean_object* v_x_2452_, lean_object* v_x_2453_){
_start:
{
lean_object* v_res_2454_; 
v_res_2454_ = l_Lean_PersistentHashMap_collectStats(v_00_u03b1_2449_, v_00_u03b2_2450_, v_x_2451_, v_x_2452_, v_x_2453_);
lean_dec_ref(v_x_2451_);
return v_res_2454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0(lean_object* v_00_u03b1_2455_, lean_object* v_00_u03b2_2456_, lean_object* v_x_2457_, lean_object* v_as_2458_, size_t v_i_2459_, size_t v_stop_2460_, lean_object* v_b_2461_){
_start:
{
lean_object* v___x_2462_; 
v___x_2462_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___redArg(v_x_2457_, v_as_2458_, v_i_2459_, v_stop_2460_, v_b_2461_);
return v___x_2462_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0___boxed(lean_object* v_00_u03b1_2463_, lean_object* v_00_u03b2_2464_, lean_object* v_x_2465_, lean_object* v_as_2466_, lean_object* v_i_2467_, lean_object* v_stop_2468_, lean_object* v_b_2469_){
_start:
{
size_t v_i_boxed_2470_; size_t v_stop_boxed_2471_; lean_object* v_res_2472_; 
v_i_boxed_2470_ = lean_unbox_usize(v_i_2467_);
lean_dec(v_i_2467_);
v_stop_boxed_2471_ = lean_unbox_usize(v_stop_2468_);
lean_dec(v_stop_2468_);
v_res_2472_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_collectStats_spec__0(v_00_u03b1_2463_, v_00_u03b2_2464_, v_x_2465_, v_as_2466_, v_i_boxed_2470_, v_stop_boxed_2471_, v_b_2469_);
lean_dec_ref(v_as_2466_);
lean_dec(v_x_2465_);
return v_res_2472_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_stats___redArg(lean_object* v_m_2475_){
_start:
{
lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___x_2476_ = ((lean_object*)(l_Lean_PersistentHashMap_stats___redArg___closed__0));
v___x_2477_ = lean_unsigned_to_nat(1u);
v___x_2478_ = l_Lean_PersistentHashMap_collectStats___redArg(v_m_2475_, v___x_2476_, v___x_2477_);
return v___x_2478_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_stats___redArg___boxed(lean_object* v_m_2479_){
_start:
{
lean_object* v_res_2480_; 
v_res_2480_ = l_Lean_PersistentHashMap_stats___redArg(v_m_2479_);
lean_dec_ref(v_m_2479_);
return v_res_2480_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_stats(lean_object* v_00_u03b1_2481_, lean_object* v_00_u03b2_2482_, lean_object* v_x_2483_, lean_object* v_x_2484_, lean_object* v_m_2485_){
_start:
{
lean_object* v___x_2486_; 
v___x_2486_ = l_Lean_PersistentHashMap_stats___redArg(v_m_2485_);
return v___x_2486_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_stats___boxed(lean_object* v_00_u03b1_2487_, lean_object* v_00_u03b2_2488_, lean_object* v_x_2489_, lean_object* v_x_2490_, lean_object* v_m_2491_){
_start:
{
lean_object* v_res_2492_; 
v_res_2492_ = l_Lean_PersistentHashMap_stats(v_00_u03b1_2487_, v_00_u03b2_2488_, v_x_2489_, v_x_2490_, v_m_2491_);
lean_dec_ref(v_m_2491_);
lean_dec_ref(v_x_2490_);
lean_dec_ref(v_x_2489_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Stats_toString(lean_object* v_s_2498_){
_start:
{
lean_object* v_numNodes_2499_; lean_object* v_numNull_2500_; lean_object* v_numCollisions_2501_; lean_object* v_maxDepth_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; 
v_numNodes_2499_ = lean_ctor_get(v_s_2498_, 0);
v_numNull_2500_ = lean_ctor_get(v_s_2498_, 1);
v_numCollisions_2501_ = lean_ctor_get(v_s_2498_, 2);
v_maxDepth_2502_ = lean_ctor_get(v_s_2498_, 3);
v___x_2503_ = ((lean_object*)(l_Lean_PersistentHashMap_Stats_toString___closed__0));
v___x_2504_ = l_Nat_reprFast(v_numNodes_2499_);
v___x_2505_ = lean_string_append(v___x_2503_, v___x_2504_);
lean_dec_ref(v___x_2504_);
v___x_2506_ = ((lean_object*)(l_Lean_PersistentHashMap_Stats_toString___closed__1));
v___x_2507_ = lean_string_append(v___x_2505_, v___x_2506_);
v___x_2508_ = l_Nat_reprFast(v_numNull_2500_);
v___x_2509_ = lean_string_append(v___x_2507_, v___x_2508_);
lean_dec_ref(v___x_2508_);
v___x_2510_ = ((lean_object*)(l_Lean_PersistentHashMap_Stats_toString___closed__2));
v___x_2511_ = lean_string_append(v___x_2509_, v___x_2510_);
v___x_2512_ = l_Nat_reprFast(v_numCollisions_2501_);
v___x_2513_ = lean_string_append(v___x_2511_, v___x_2512_);
lean_dec_ref(v___x_2512_);
v___x_2514_ = ((lean_object*)(l_Lean_PersistentHashMap_Stats_toString___closed__3));
v___x_2515_ = lean_string_append(v___x_2513_, v___x_2514_);
v___x_2516_ = l_Nat_reprFast(v_maxDepth_2502_);
v___x_2517_ = lean_string_append(v___x_2515_, v___x_2516_);
lean_dec_ref(v___x_2516_);
v___x_2518_ = ((lean_object*)(l_Lean_PersistentHashMap_Stats_toString___closed__4));
v___x_2519_ = lean_string_append(v___x_2517_, v___x_2518_);
return v___x_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_Stats_toString___boxed(lean_object* v_s_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l_Lean_PersistentHashMap_Stats_toString(v_s_2520_);
lean_dec_ref(v_s_2520_);
return v_res_2521_;
}
}
lean_object* runtime_initialize_Init_Data_Array_BasicAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Except(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_PersistentHashMap(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Except(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_PersistentHashMap_shift = _init_l_Lean_PersistentHashMap_shift();
l_Lean_PersistentHashMap_branching = _init_l_Lean_PersistentHashMap_branching();
l_Lean_PersistentHashMap_maxDepth = _init_l_Lean_PersistentHashMap_maxDepth();
l_Lean_PersistentHashMap_maxCollisions = _init_l_Lean_PersistentHashMap_maxCollisions();
lean_mark_persistent(l_Lean_PersistentHashMap_maxCollisions);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_PersistentHashMap(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array_BasicAux(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Control_Except(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_PersistentHashMap(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Except(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_PersistentHashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_PersistentHashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_PersistentHashMap(builtin);
}
#ifdef __cplusplus
}
#endif
