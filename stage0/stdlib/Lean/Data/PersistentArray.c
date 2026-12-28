// Lean compiler output
// Module: Lean.Data.PersistentArray
// Imports: public import Init.Data.Nat.Fold public import Init.Data.UInt.Basic import Init.Data.String.Defs import Init.Data.ToString.Macro import Init.Omega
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
lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
extern lean_object* l_System_Platform_numBits;
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_node_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_node_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_leaf_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_leaf_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedPersistentArrayNode_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg___closed__0 = (const lean_object*)&l_Lean_instInhabitedPersistentArrayNode_default___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedPersistentArrayNode_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedPersistentArrayNode_default___redArg___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedPersistentArrayNode_default___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedPersistentArrayNode_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArrayNode_isNode___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_isNode___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArrayNode_isNode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_isNode___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_PersistentArray_initShift;
LEAN_EXPORT size_t l_Lean_PersistentArray_branching;
static lean_once_cell_t l_Lean_instInhabitedPersistentArray_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedPersistentArray_default___redArg___closed__0;
static lean_once_cell_t l_Lean_instInhabitedPersistentArray_default___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedPersistentArray_default___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray_default___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedPersistentArray_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedPersistentArray_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentArray_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentArray_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_empty(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_isEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_isEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkEmptyArray___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkEmptyArray___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentArray_mkEmptyArray___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_mkEmptyArray___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkEmptyArray(lean_object*);
LEAN_EXPORT size_t l_Lean_PersistentArray_mul2Shift(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mul2Shift___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_PersistentArray_div2Shift(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_div2Shift___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_PersistentArray_mod2Shift(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mod2Shift___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_getAux___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_getAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_getAux(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_getAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_get_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_setAux___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_setAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_setAux(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_setAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_set___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_set(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_set___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewPath___redArg(size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewPath___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewPath(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewPath___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_insertNewLeaf___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_insertNewLeaf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_insertNewLeaf(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_insertNewLeaf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_PersistentArray_mkNewTail___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PersistentArray_mkNewTail___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentArray_mkNewTail___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewTail___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewTail(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentArray_tooBig___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_tooBig___closed__0;
static lean_once_cell_t l_Lean_PersistentArray_tooBig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_tooBig___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_tooBig;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_push(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_rightpad_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_rightpad_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_rightpad___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_rightpad___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_rightpad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_rightpad___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___redArg();
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___redArg___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray(lean_object*);
static lean_once_cell_t l_Lean_PersistentArray_popLeaf___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_popLeaf___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_popLeaf___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_popLeaf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_pop___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_pop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instForInOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instForInOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_PersistentArray_findSomeMAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentArray_findSomeMAux___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentArray_foldl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__0_value;
static const lean_closure_object l_Lean_PersistentArray_foldl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__1_value;
static const lean_closure_object l_Lean_PersistentArray_foldl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__2 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__2_value;
static const lean_closure_object l_Lean_PersistentArray_foldl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__3 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__3_value;
static const lean_closure_object l_Lean_PersistentArray_foldl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__4 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__4_value;
static const lean_closure_object l_Lean_PersistentArray_foldl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__5 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__5_value;
static const lean_closure_object l_Lean_PersistentArray_foldl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__6 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__6_value;
static const lean_ctor_object l_Lean_PersistentArray_foldl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__0_value),((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__1_value)}};
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__7 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__7_value;
static const lean_ctor_object l_Lean_PersistentArray_foldl___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__7_value),((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__2_value),((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__3_value),((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__4_value),((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__5_value)}};
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__8 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__8_value;
static const lean_ctor_object l_Lean_PersistentArray_foldl___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__8_value),((lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__6_value)}};
static const lean_object* l_Lean_PersistentArray_foldl___redArg___closed__9 = (const lean_object*)&l_Lean_PersistentArray_foldl___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_filter___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_filter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_filter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentArray_instAppend___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentArray_append___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_PersistentArray_instAppend___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentArray_instAppend___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRev_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRev_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_any___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_any(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__2(lean_object*);
static const lean_closure_object l_Lean_PersistentArray_mapMAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentArray_mapMAux___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_mapMAux___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentArray_mapMAux___redArg___closed__0_value;
static const lean_closure_object l_Lean_PersistentArray_mapMAux___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentArray_mapMAux___redArg___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_mapMAux___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentArray_mapMAux___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__0(lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__1(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_PersistentArray_Stats_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "{nodes := "};
static const lean_object* l_Lean_PersistentArray_Stats_toString___closed__0 = (const lean_object*)&l_Lean_PersistentArray_Stats_toString___closed__0_value;
static const lean_string_object l_Lean_PersistentArray_Stats_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ", depth := "};
static const lean_object* l_Lean_PersistentArray_Stats_toString___closed__1 = (const lean_object*)&l_Lean_PersistentArray_Stats_toString___closed__1_value;
static const lean_string_object l_Lean_PersistentArray_Stats_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = ", tail size := "};
static const lean_object* l_Lean_PersistentArray_Stats_toString___closed__2 = (const lean_object*)&l_Lean_PersistentArray_Stats_toString___closed__2_value;
static const lean_string_object l_Lean_PersistentArray_Stats_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lean_PersistentArray_Stats_toString___closed__3 = (const lean_object*)&l_Lean_PersistentArray_Stats_toString___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_Stats_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_Stats_toString___boxed(lean_object*);
static const lean_closure_object l_Lean_PersistentArray_instToStringStats___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentArray_Stats_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentArray_instToStringStats___closed__0 = (const lean_object*)&l_Lean_PersistentArray_instToStringStats___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_PersistentArray_instToStringStats = (const lean_object*)&l_Lean_PersistentArray_instToStringStats___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPersistentArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPersistentArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_List_toPArray_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_List_toPArray_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_PersistentArrayNode_ctorIdx___impl___redArg(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorIdx___impl(lean_object* v_00_u03b1_5_, lean_object* v_x_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_tag_nat(v_x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorIdx___impl___boxed(lean_object* v_00_u03b1_8_, lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_PersistentArrayNode_ctorIdx___impl(v_00_u03b1_8_, v_x_9_);
lean_dec_ref(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorElim___redArg(lean_object* v_t_11_, lean_object* v_k_12_){
_start:
{
lean_object* v_cs_13_; lean_object* v___x_14_; 
v_cs_13_ = lean_ctor_get(v_t_11_, 0);
lean_inc_ref(v_cs_13_);
lean_dec_ref(v_t_11_);
v___x_14_ = lean_apply_1(v_k_12_, v_cs_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorElim(lean_object* v_00_u03b1_15_, lean_object* v_motive__1_16_, lean_object* v_ctorIdx_17_, lean_object* v_t_18_, lean_object* v_h_19_, lean_object* v_k_20_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = l_Lean_PersistentArrayNode_ctorElim___redArg(v_t_18_, v_k_20_);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_ctorElim___boxed(lean_object* v_00_u03b1_22_, lean_object* v_motive__1_23_, lean_object* v_ctorIdx_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_k_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l_Lean_PersistentArrayNode_ctorElim(v_00_u03b1_22_, v_motive__1_23_, v_ctorIdx_24_, v_t_25_, v_h_26_, v_k_27_);
lean_dec(v_ctorIdx_24_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_node_elim___redArg(lean_object* v_t_29_, lean_object* v_node_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_PersistentArrayNode_ctorElim___redArg(v_t_29_, v_node_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_node_elim(lean_object* v_00_u03b1_32_, lean_object* v_motive__1_33_, lean_object* v_t_34_, lean_object* v_h_35_, lean_object* v_node_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lean_PersistentArrayNode_ctorElim___redArg(v_t_34_, v_node_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_leaf_elim___redArg(lean_object* v_t_38_, lean_object* v_leaf_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_PersistentArrayNode_ctorElim___redArg(v_t_38_, v_leaf_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_leaf_elim(lean_object* v_00_u03b1_41_, lean_object* v_motive__1_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_leaf_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Lean_PersistentArrayNode_ctorElim___redArg(v_t_43_, v_leaf_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg(){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = ((lean_object*)(l_Lean_instInhabitedPersistentArrayNode_default___redArg___closed__1));
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg___boxed(lean_object* v___dummy_53_){
_start:
{
lean_object* v_res_54_; 
v_res_54_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v_res_54_;
}
}
static lean_object* _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0(void){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode_default(lean_object* v_00_u03b1_56_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode___redArg(){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode___redArg___boxed(lean_object* v___dummy_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l_Lean_instInhabitedPersistentArrayNode___redArg();
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArrayNode(lean_object* v_a_62_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
return v___x_63_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArrayNode_isNode___redArg(lean_object* v_x_64_){
_start:
{
if (lean_ptr_tag(v_x_64_) == 0)
{
uint8_t v___x_65_; 
v___x_65_ = 1;
return v___x_65_;
}
else
{
uint8_t v___x_66_; 
v___x_66_ = 0;
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_isNode___redArg___boxed(lean_object* v_x_67_){
_start:
{
uint8_t v_res_68_; lean_object* v_r_69_; 
v_res_68_ = l_Lean_PersistentArrayNode_isNode___redArg(v_x_67_);
lean_dec_ref(v_x_67_);
v_r_69_ = lean_box(v_res_68_);
return v_r_69_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArrayNode_isNode(lean_object* v_00_u03b1_70_, lean_object* v_x_71_){
_start:
{
uint8_t v___x_72_; 
v___x_72_ = l_Lean_PersistentArrayNode_isNode___redArg(v_x_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArrayNode_isNode___boxed(lean_object* v_00_u03b1_73_, lean_object* v_x_74_){
_start:
{
uint8_t v_res_75_; lean_object* v_r_76_; 
v_res_75_ = l_Lean_PersistentArrayNode_isNode(v_00_u03b1_73_, v_x_74_);
lean_dec_ref(v_x_74_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
static size_t _init_l_Lean_PersistentArray_initShift(void){
_start:
{
size_t v___x_77_; 
v___x_77_ = ((size_t)5ULL);
return v___x_77_;
}
}
static size_t _init_l_Lean_PersistentArray_branching(void){
_start:
{
size_t v___x_78_; 
v___x_78_ = ((size_t)32ULL);
return v___x_78_;
}
}
static lean_object* _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_79_ = lean_unsigned_to_nat(32u);
v___x_80_ = lean_mk_empty_array_with_capacity(v___x_79_);
v___x_81_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
return v___x_81_;
}
}
static lean_object* _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__1(void){
_start:
{
size_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_82_ = ((size_t)5ULL);
v___x_83_ = lean_unsigned_to_nat(0u);
v___x_84_ = lean_unsigned_to_nat(32u);
v___x_85_ = lean_mk_empty_array_with_capacity(v___x_84_);
v___x_86_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___redArg___closed__0, &l_Lean_instInhabitedPersistentArray_default___redArg___closed__0_once, _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__0);
v___x_87_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_87_, 0, v___x_86_);
lean_ctor_set(v___x_87_, 1, v___x_85_);
lean_ctor_set(v___x_87_, 2, v___x_83_);
lean_ctor_set(v___x_87_, 3, v___x_83_);
lean_ctor_set_usize(v___x_87_, 4, v___x_82_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray_default___redArg(){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___redArg___closed__1, &l_Lean_instInhabitedPersistentArray_default___redArg___closed__1_once, _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__1);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray_default___redArg___boxed(lean_object* v___dummy_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v_res_91_;
}
}
static lean_object* _init_l_Lean_instInhabitedPersistentArray_default___closed__0(void){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray_default(lean_object* v_00_u03b1_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___closed__0, &l_Lean_instInhabitedPersistentArray_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArray_default___closed__0);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray___redArg(){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___closed__0, &l_Lean_instInhabitedPersistentArray_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArray_default___closed__0);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray___redArg___boxed(lean_object* v___dummy_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l_Lean_instInhabitedPersistentArray___redArg();
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedPersistentArray(lean_object* v_a_99_){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___closed__0, &l_Lean_instInhabitedPersistentArray_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArray_default___closed__0);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_empty___redArg(){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_102_ = lean_unsigned_to_nat(32u);
v___x_103_ = lean_mk_empty_array_with_capacity(v___x_102_);
lean_dec_ref(v___x_103_);
v___x_104_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___redArg___closed__1, &l_Lean_instInhabitedPersistentArray_default___redArg___closed__1_once, _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__1);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_empty___redArg___boxed(lean_object* v___dummy_105_){
_start:
{
lean_object* v_res_106_; 
v_res_106_ = l_Lean_PersistentArray_empty___redArg();
return v_res_106_;
}
}
static lean_object* _init_l_Lean_PersistentArray_empty___closed__0(void){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = l_Lean_PersistentArray_empty___redArg();
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_empty(lean_object* v_00_u03b1_108_){
_start:
{
lean_object* v___x_109_; 
v___x_109_ = lean_obj_once(&l_Lean_PersistentArray_empty___closed__0, &l_Lean_PersistentArray_empty___closed__0_once, _init_l_Lean_PersistentArray_empty___closed__0);
return v___x_109_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object* v_a_110_){
_start:
{
lean_object* v_size_111_; lean_object* v___x_112_; uint8_t v___x_113_; 
v_size_111_ = lean_ctor_get(v_a_110_, 2);
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = lean_nat_dec_eq(v_size_111_, v___x_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_isEmpty___redArg___boxed(lean_object* v_a_114_){
_start:
{
uint8_t v_res_115_; lean_object* v_r_116_; 
v_res_115_ = l_Lean_PersistentArray_isEmpty___redArg(v_a_114_);
lean_dec_ref(v_a_114_);
v_r_116_ = lean_box(v_res_115_);
return v_r_116_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_isEmpty(lean_object* v_00_u03b1_117_, lean_object* v_a_118_){
_start:
{
uint8_t v___x_119_; 
v___x_119_ = l_Lean_PersistentArray_isEmpty___redArg(v_a_118_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_isEmpty___boxed(lean_object* v_00_u03b1_120_, lean_object* v_a_121_){
_start:
{
uint8_t v_res_122_; lean_object* v_r_123_; 
v_res_122_ = l_Lean_PersistentArray_isEmpty(v_00_u03b1_120_, v_a_121_);
lean_dec_ref(v_a_121_);
v_r_123_ = lean_box(v_res_122_);
return v_r_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkEmptyArray___redArg(){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = lean_unsigned_to_nat(32u);
v___x_126_ = lean_mk_empty_array_with_capacity(v___x_125_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkEmptyArray___redArg___boxed(lean_object* v___dummy_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Lean_PersistentArray_mkEmptyArray___redArg();
return v_res_128_;
}
}
static lean_object* _init_l_Lean_PersistentArray_mkEmptyArray___closed__0(void){
_start:
{
lean_object* v___x_129_; 
v___x_129_ = l_Lean_PersistentArray_mkEmptyArray___redArg();
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkEmptyArray(lean_object* v_00_u03b1_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = lean_obj_once(&l_Lean_PersistentArray_mkEmptyArray___closed__0, &l_Lean_PersistentArray_mkEmptyArray___closed__0_once, _init_l_Lean_PersistentArray_mkEmptyArray___closed__0);
return v___x_131_;
}
}
LEAN_EXPORT size_t l_Lean_PersistentArray_mul2Shift(size_t v_i_132_, size_t v_shift_133_){
_start:
{
size_t v___x_134_; 
v___x_134_ = lean_usize_shift_left(v_i_132_, v_shift_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mul2Shift___boxed(lean_object* v_i_135_, lean_object* v_shift_136_){
_start:
{
size_t v_i_boxed_137_; size_t v_shift_boxed_138_; size_t v_res_139_; lean_object* v_r_140_; 
v_i_boxed_137_ = lean_unbox_usize(v_i_135_);
lean_dec(v_i_135_);
v_shift_boxed_138_ = lean_unbox_usize(v_shift_136_);
lean_dec(v_shift_136_);
v_res_139_ = l_Lean_PersistentArray_mul2Shift(v_i_boxed_137_, v_shift_boxed_138_);
v_r_140_ = lean_box_usize(v_res_139_);
return v_r_140_;
}
}
LEAN_EXPORT size_t l_Lean_PersistentArray_div2Shift(size_t v_i_141_, size_t v_shift_142_){
_start:
{
size_t v___x_143_; 
v___x_143_ = lean_usize_shift_right(v_i_141_, v_shift_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_div2Shift___boxed(lean_object* v_i_144_, lean_object* v_shift_145_){
_start:
{
size_t v_i_boxed_146_; size_t v_shift_boxed_147_; size_t v_res_148_; lean_object* v_r_149_; 
v_i_boxed_146_ = lean_unbox_usize(v_i_144_);
lean_dec(v_i_144_);
v_shift_boxed_147_ = lean_unbox_usize(v_shift_145_);
lean_dec(v_shift_145_);
v_res_148_ = l_Lean_PersistentArray_div2Shift(v_i_boxed_146_, v_shift_boxed_147_);
v_r_149_ = lean_box_usize(v_res_148_);
return v_r_149_;
}
}
LEAN_EXPORT size_t l_Lean_PersistentArray_mod2Shift(size_t v_i_150_, size_t v_shift_151_){
_start:
{
size_t v___x_152_; size_t v___x_153_; size_t v___x_154_; size_t v___x_155_; 
v___x_152_ = ((size_t)1ULL);
v___x_153_ = lean_usize_shift_left(v___x_152_, v_shift_151_);
v___x_154_ = lean_usize_sub(v___x_153_, v___x_152_);
v___x_155_ = lean_usize_land(v_i_150_, v___x_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mod2Shift___boxed(lean_object* v_i_156_, lean_object* v_shift_157_){
_start:
{
size_t v_i_boxed_158_; size_t v_shift_boxed_159_; size_t v_res_160_; lean_object* v_r_161_; 
v_i_boxed_158_ = lean_unbox_usize(v_i_156_);
lean_dec(v_i_156_);
v_shift_boxed_159_ = lean_unbox_usize(v_shift_157_);
lean_dec(v_shift_157_);
v_res_160_ = l_Lean_PersistentArray_mod2Shift(v_i_boxed_158_, v_shift_boxed_159_);
v_r_161_ = lean_box_usize(v_res_160_);
return v_r_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_getAux___redArg(lean_object* v_inst_162_, lean_object* v_x_163_, size_t v_x_164_, size_t v_x_165_){
_start:
{
if (lean_ptr_tag(v_x_163_) == 0)
{
lean_object* v_cs_166_; lean_object* v___x_167_; size_t v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; size_t v___x_171_; size_t v___x_172_; size_t v___x_173_; size_t v___x_174_; size_t v___x_175_; size_t v___x_176_; 
v_cs_166_ = lean_ctor_get(v_x_163_, 0);
v___x_167_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_168_ = lean_usize_shift_right(v_x_164_, v_x_165_);
v___x_169_ = lean_usize_to_nat(v___x_168_);
v___x_170_ = lean_array_get_borrowed(v___x_167_, v_cs_166_, v___x_169_);
lean_dec(v___x_169_);
v___x_171_ = ((size_t)1ULL);
v___x_172_ = lean_usize_shift_left(v___x_171_, v_x_165_);
v___x_173_ = lean_usize_sub(v___x_172_, v___x_171_);
v___x_174_ = lean_usize_land(v_x_164_, v___x_173_);
v___x_175_ = ((size_t)5ULL);
v___x_176_ = lean_usize_sub(v_x_165_, v___x_175_);
v_x_163_ = v___x_170_;
v_x_164_ = v___x_174_;
v_x_165_ = v___x_176_;
goto _start;
}
else
{
lean_object* v_vs_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v_vs_178_ = lean_ctor_get(v_x_163_, 0);
v___x_179_ = lean_usize_to_nat(v_x_164_);
v___x_180_ = lean_array_get_borrowed(v_inst_162_, v_vs_178_, v___x_179_);
lean_dec(v___x_179_);
lean_inc(v___x_180_);
return v___x_180_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_getAux___redArg___boxed(lean_object* v_inst_181_, lean_object* v_x_182_, lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
size_t v_x_78__boxed_185_; size_t v_x_79__boxed_186_; lean_object* v_res_187_; 
v_x_78__boxed_185_ = lean_unbox_usize(v_x_183_);
lean_dec(v_x_183_);
v_x_79__boxed_186_ = lean_unbox_usize(v_x_184_);
lean_dec(v_x_184_);
v_res_187_ = l_Lean_PersistentArray_getAux___redArg(v_inst_181_, v_x_182_, v_x_78__boxed_185_, v_x_79__boxed_186_);
lean_dec_ref(v_x_182_);
lean_dec(v_inst_181_);
return v_res_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_getAux(lean_object* v_00_u03b1_188_, lean_object* v_inst_189_, lean_object* v_x_190_, size_t v_x_191_, size_t v_x_192_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = l_Lean_PersistentArray_getAux___redArg(v_inst_189_, v_x_190_, v_x_191_, v_x_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_getAux___boxed(lean_object* v_00_u03b1_194_, lean_object* v_inst_195_, lean_object* v_x_196_, lean_object* v_x_197_, lean_object* v_x_198_){
_start:
{
size_t v_x_120__boxed_199_; size_t v_x_121__boxed_200_; lean_object* v_res_201_; 
v_x_120__boxed_199_ = lean_unbox_usize(v_x_197_);
lean_dec(v_x_197_);
v_x_121__boxed_200_ = lean_unbox_usize(v_x_198_);
lean_dec(v_x_198_);
v_res_201_ = l_Lean_PersistentArray_getAux(v_00_u03b1_194_, v_inst_195_, v_x_196_, v_x_120__boxed_199_, v_x_121__boxed_200_);
lean_dec_ref(v_x_196_);
lean_dec(v_inst_195_);
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object* v_inst_202_, lean_object* v_t_203_, lean_object* v_i_204_){
_start:
{
lean_object* v_root_205_; lean_object* v_tail_206_; size_t v_shift_207_; lean_object* v_tailOff_208_; uint8_t v___x_209_; 
v_root_205_ = lean_ctor_get(v_t_203_, 0);
v_tail_206_ = lean_ctor_get(v_t_203_, 1);
v_shift_207_ = lean_ctor_get_usize(v_t_203_, 4);
v_tailOff_208_ = lean_ctor_get(v_t_203_, 3);
v___x_209_ = lean_nat_dec_le(v_tailOff_208_, v_i_204_);
if (v___x_209_ == 0)
{
size_t v___x_210_; lean_object* v___x_211_; 
v___x_210_ = lean_usize_of_nat(v_i_204_);
v___x_211_ = l_Lean_PersistentArray_getAux___redArg(v_inst_202_, v_root_205_, v___x_210_, v_shift_207_);
return v___x_211_;
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = lean_nat_sub(v_i_204_, v_tailOff_208_);
v___x_213_ = lean_array_get_borrowed(v_inst_202_, v_tail_206_, v___x_212_);
lean_dec(v___x_212_);
lean_inc(v___x_213_);
return v___x_213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_get_x21___redArg___boxed(lean_object* v_inst_214_, lean_object* v_t_215_, lean_object* v_i_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_Lean_PersistentArray_get_x21___redArg(v_inst_214_, v_t_215_, v_i_216_);
lean_dec(v_i_216_);
lean_dec_ref(v_t_215_);
lean_dec(v_inst_214_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_get_x21(lean_object* v_00_u03b1_218_, lean_object* v_inst_219_, lean_object* v_t_220_, lean_object* v_i_221_){
_start:
{
lean_object* v___x_222_; 
v___x_222_ = l_Lean_PersistentArray_get_x21___redArg(v_inst_219_, v_t_220_, v_i_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_get_x21___boxed(lean_object* v_00_u03b1_223_, lean_object* v_inst_224_, lean_object* v_t_225_, lean_object* v_i_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Lean_PersistentArray_get_x21(v_00_u03b1_223_, v_inst_224_, v_t_225_, v_i_226_);
lean_dec(v_i_226_);
lean_dec_ref(v_t_225_);
lean_dec(v_inst_224_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg___lam__0(lean_object* v_inst_228_, lean_object* v_xs_229_, lean_object* v_i_230_, lean_object* v_x_231_){
_start:
{
lean_object* v___x_232_; 
v___x_232_ = l_Lean_PersistentArray_get_x21___redArg(v_inst_228_, v_xs_229_, v_i_230_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_233_, lean_object* v_xs_234_, lean_object* v_i_235_, lean_object* v_x_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg___lam__0(v_inst_233_, v_xs_234_, v_i_235_, v_x_236_);
lean_dec(v_i_235_);
lean_dec_ref(v_xs_234_);
lean_dec(v_inst_233_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg(lean_object* v_inst_238_){
_start:
{
lean_object* v___f_239_; 
v___f_239_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_239_, 0, v_inst_238_);
return v___f_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited(lean_object* v_00_u03b1_240_, lean_object* v_inst_241_){
_start:
{
lean_object* v___f_242_; 
v___f_242_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_instGetElemNatLtSizeOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_242_, 0, v_inst_241_);
return v___f_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_setAux___redArg(lean_object* v_x_243_, size_t v_x_244_, size_t v_x_245_, lean_object* v_x_246_){
_start:
{
if (lean_ptr_tag(v_x_243_) == 0)
{
lean_object* v_cs_247_; size_t v_j_248_; lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v___x_251_; 
v_cs_247_ = lean_ctor_get(v_x_243_, 0);
v_j_248_ = lean_usize_shift_right(v_x_244_, v_x_245_);
v___x_249_ = lean_usize_to_nat(v_j_248_);
v___x_250_ = lean_array_get_size(v_cs_247_);
v___x_251_ = lean_nat_dec_lt(v___x_249_, v___x_250_);
if (v___x_251_ == 0)
{
lean_dec(v___x_249_);
lean_dec(v_x_246_);
return v_x_243_;
}
else
{
lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_270_; 
lean_inc_ref(v_cs_247_);
v_isSharedCheck_270_ = !lean_is_exclusive(v_x_243_);
if (v_isSharedCheck_270_ == 0)
{
lean_object* v_unused_271_; 
v_unused_271_ = lean_ctor_get(v_x_243_, 0);
lean_dec(v_unused_271_);
v___x_253_ = v_x_243_;
v_isShared_254_ = v_isSharedCheck_270_;
goto v_resetjp_252_;
}
else
{
lean_dec(v_x_243_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_270_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
size_t v___x_255_; size_t v___x_256_; size_t v___x_257_; size_t v_i_258_; size_t v___x_259_; size_t v_shift_260_; lean_object* v_xs_261_; lean_object* v_v_262_; lean_object* v___x_263_; lean_object* v_xs_x27_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_268_; 
v___x_255_ = ((size_t)1ULL);
v___x_256_ = lean_usize_shift_left(v___x_255_, v_x_245_);
v___x_257_ = lean_usize_sub(v___x_256_, v___x_255_);
v_i_258_ = lean_usize_land(v_x_244_, v___x_257_);
v___x_259_ = ((size_t)5ULL);
v_shift_260_ = lean_usize_sub(v_x_245_, v___x_259_);
v_xs_261_ = lean_ensure_exclusive_array(v_cs_247_);
v_v_262_ = lean_array_fget_borrowed(v_xs_261_, v___x_249_);
v___x_263_ = lean_box(0);
v_xs_x27_264_ = lean_array_fset_exclusive_no_dec(v_xs_261_, v___x_249_, v___x_263_);
v___x_265_ = l_Lean_PersistentArray_setAux___redArg(v_v_262_, v_i_258_, v_shift_260_, v_x_246_);
v___x_266_ = lean_array_fset(v_xs_x27_264_, v___x_249_, v___x_265_);
lean_dec(v___x_249_);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 0, v___x_266_);
v___x_268_ = v___x_253_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_266_);
v___x_268_ = v_reuseFailAlloc_269_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
return v___x_268_;
}
}
}
}
else
{
lean_object* v_vs_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_281_; 
v_vs_272_ = lean_ctor_get(v_x_243_, 0);
v_isSharedCheck_281_ = !lean_is_exclusive(v_x_243_);
if (v_isSharedCheck_281_ == 0)
{
v___x_274_ = v_x_243_;
v_isShared_275_ = v_isSharedCheck_281_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_vs_272_);
lean_dec(v_x_243_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_281_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_279_; 
v___x_276_ = lean_usize_to_nat(v_x_244_);
v___x_277_ = lean_array_set(v_vs_272_, v___x_276_, v_x_246_);
lean_dec(v___x_276_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 0, v___x_277_);
v___x_279_ = v___x_274_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_277_);
v___x_279_ = v_reuseFailAlloc_280_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
return v___x_279_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_setAux___redArg___boxed(lean_object* v_x_282_, lean_object* v_x_283_, lean_object* v_x_284_, lean_object* v_x_285_){
_start:
{
size_t v_x_79__boxed_286_; size_t v_x_80__boxed_287_; lean_object* v_res_288_; 
v_x_79__boxed_286_ = lean_unbox_usize(v_x_283_);
lean_dec(v_x_283_);
v_x_80__boxed_287_ = lean_unbox_usize(v_x_284_);
lean_dec(v_x_284_);
v_res_288_ = l_Lean_PersistentArray_setAux___redArg(v_x_282_, v_x_79__boxed_286_, v_x_80__boxed_287_, v_x_285_);
return v_res_288_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_setAux(lean_object* v_00_u03b1_289_, lean_object* v_x_290_, size_t v_x_291_, size_t v_x_292_, lean_object* v_x_293_){
_start:
{
lean_object* v___x_294_; 
v___x_294_ = l_Lean_PersistentArray_setAux___redArg(v_x_290_, v_x_291_, v_x_292_, v_x_293_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_setAux___boxed(lean_object* v_00_u03b1_295_, lean_object* v_x_296_, lean_object* v_x_297_, lean_object* v_x_298_, lean_object* v_x_299_){
_start:
{
size_t v_x_151__boxed_300_; size_t v_x_152__boxed_301_; lean_object* v_res_302_; 
v_x_151__boxed_300_ = lean_unbox_usize(v_x_297_);
lean_dec(v_x_297_);
v_x_152__boxed_301_ = lean_unbox_usize(v_x_298_);
lean_dec(v_x_298_);
v_res_302_ = l_Lean_PersistentArray_setAux(v_00_u03b1_295_, v_x_296_, v_x_151__boxed_300_, v_x_152__boxed_301_, v_x_299_);
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_set___redArg(lean_object* v_t_303_, lean_object* v_i_304_, lean_object* v_a_305_){
_start:
{
lean_object* v_root_306_; lean_object* v_tail_307_; lean_object* v_size_308_; size_t v_shift_309_; lean_object* v_tailOff_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_325_; 
v_root_306_ = lean_ctor_get(v_t_303_, 0);
v_tail_307_ = lean_ctor_get(v_t_303_, 1);
v_size_308_ = lean_ctor_get(v_t_303_, 2);
v_shift_309_ = lean_ctor_get_usize(v_t_303_, 4);
v_tailOff_310_ = lean_ctor_get(v_t_303_, 3);
v_isSharedCheck_325_ = !lean_is_exclusive(v_t_303_);
if (v_isSharedCheck_325_ == 0)
{
v___x_312_ = v_t_303_;
v_isShared_313_ = v_isSharedCheck_325_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_tailOff_310_);
lean_inc(v_size_308_);
lean_inc(v_tail_307_);
lean_inc(v_root_306_);
lean_dec(v_t_303_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_325_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
uint8_t v___x_314_; 
v___x_314_ = lean_nat_dec_le(v_tailOff_310_, v_i_304_);
if (v___x_314_ == 0)
{
size_t v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
v___x_315_ = lean_usize_of_nat(v_i_304_);
v___x_316_ = l_Lean_PersistentArray_setAux___redArg(v_root_306_, v___x_315_, v_shift_309_, v_a_305_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 0, v___x_316_);
v___x_318_ = v___x_312_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_316_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v_tail_307_);
lean_ctor_set(v_reuseFailAlloc_319_, 2, v_size_308_);
lean_ctor_set(v_reuseFailAlloc_319_, 3, v_tailOff_310_);
lean_ctor_set_usize(v_reuseFailAlloc_319_, 4, v_shift_309_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
else
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_323_; 
v___x_320_ = lean_nat_sub(v_i_304_, v_tailOff_310_);
v___x_321_ = lean_array_set(v_tail_307_, v___x_320_, v_a_305_);
lean_dec(v___x_320_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 1, v___x_321_);
v___x_323_ = v___x_312_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_root_306_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v___x_321_);
lean_ctor_set(v_reuseFailAlloc_324_, 2, v_size_308_);
lean_ctor_set(v_reuseFailAlloc_324_, 3, v_tailOff_310_);
lean_ctor_set_usize(v_reuseFailAlloc_324_, 4, v_shift_309_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_set___redArg___boxed(lean_object* v_t_326_, lean_object* v_i_327_, lean_object* v_a_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l_Lean_PersistentArray_set___redArg(v_t_326_, v_i_327_, v_a_328_);
lean_dec(v_i_327_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_set(lean_object* v_00_u03b1_330_, lean_object* v_t_331_, lean_object* v_i_332_, lean_object* v_a_333_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = l_Lean_PersistentArray_set___redArg(v_t_331_, v_i_332_, v_a_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_set___boxed(lean_object* v_00_u03b1_335_, lean_object* v_t_336_, lean_object* v_i_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
v_res_339_ = l_Lean_PersistentArray_set(v_00_u03b1_335_, v_t_336_, v_i_337_, v_a_338_);
lean_dec(v_i_337_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___redArg(lean_object* v_f_340_, lean_object* v_x_341_, size_t v_x_342_, size_t v_x_343_){
_start:
{
if (lean_ptr_tag(v_x_341_) == 0)
{
lean_object* v_cs_344_; size_t v_j_345_; lean_object* v___x_346_; lean_object* v___x_347_; uint8_t v___x_348_; 
v_cs_344_ = lean_ctor_get(v_x_341_, 0);
v_j_345_ = lean_usize_shift_right(v_x_342_, v_x_343_);
v___x_346_ = lean_usize_to_nat(v_j_345_);
v___x_347_ = lean_array_get_size(v_cs_344_);
v___x_348_ = lean_nat_dec_lt(v___x_346_, v___x_347_);
if (v___x_348_ == 0)
{
lean_dec(v___x_346_);
lean_dec(v_f_340_);
return v_x_341_;
}
else
{
lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_367_; 
lean_inc_ref(v_cs_344_);
v_isSharedCheck_367_ = !lean_is_exclusive(v_x_341_);
if (v_isSharedCheck_367_ == 0)
{
lean_object* v_unused_368_; 
v_unused_368_ = lean_ctor_get(v_x_341_, 0);
lean_dec(v_unused_368_);
v___x_350_ = v_x_341_;
v_isShared_351_ = v_isSharedCheck_367_;
goto v_resetjp_349_;
}
else
{
lean_dec(v_x_341_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_367_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
size_t v___x_352_; size_t v___x_353_; size_t v___x_354_; size_t v_i_355_; size_t v___x_356_; size_t v_shift_357_; lean_object* v_xs_358_; lean_object* v_v_359_; lean_object* v___x_360_; lean_object* v_xs_x27_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_365_; 
v___x_352_ = ((size_t)1ULL);
v___x_353_ = lean_usize_shift_left(v___x_352_, v_x_343_);
v___x_354_ = lean_usize_sub(v___x_353_, v___x_352_);
v_i_355_ = lean_usize_land(v_x_342_, v___x_354_);
v___x_356_ = ((size_t)5ULL);
v_shift_357_ = lean_usize_sub(v_x_343_, v___x_356_);
v_xs_358_ = lean_ensure_exclusive_array(v_cs_344_);
v_v_359_ = lean_array_fget_borrowed(v_xs_358_, v___x_346_);
v___x_360_ = lean_box(0);
v_xs_x27_361_ = lean_array_fset_exclusive_no_dec(v_xs_358_, v___x_346_, v___x_360_);
v___x_362_ = l_Lean_PersistentArray_modifyAux___redArg(v_f_340_, v_v_359_, v_i_355_, v_shift_357_);
v___x_363_ = lean_array_fset(v_xs_x27_361_, v___x_346_, v___x_362_);
lean_dec(v___x_346_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 0, v___x_363_);
v___x_365_ = v___x_350_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_363_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
}
else
{
lean_object* v_vs_369_; lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v_vs_369_ = lean_ctor_get(v_x_341_, 0);
v___x_370_ = lean_usize_to_nat(v_x_342_);
v___x_371_ = lean_array_get_size(v_vs_369_);
v___x_372_ = lean_nat_dec_lt(v___x_370_, v___x_371_);
if (v___x_372_ == 0)
{
lean_dec(v___x_370_);
lean_dec(v_f_340_);
return v_x_341_;
}
else
{
lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_385_; 
lean_inc_ref(v_vs_369_);
v_isSharedCheck_385_ = !lean_is_exclusive(v_x_341_);
if (v_isSharedCheck_385_ == 0)
{
lean_object* v_unused_386_; 
v_unused_386_ = lean_ctor_get(v_x_341_, 0);
lean_dec(v_unused_386_);
v___x_374_ = v_x_341_;
v_isShared_375_ = v_isSharedCheck_385_;
goto v_resetjp_373_;
}
else
{
lean_dec(v_x_341_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_385_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v_xs_376_; lean_object* v_v_377_; lean_object* v___x_378_; lean_object* v_xs_x27_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_383_; 
v_xs_376_ = lean_ensure_exclusive_array(v_vs_369_);
v_v_377_ = lean_array_fget_borrowed(v_xs_376_, v___x_370_);
v___x_378_ = lean_box(0);
v_xs_x27_379_ = lean_array_fset_exclusive_no_dec(v_xs_376_, v___x_370_, v___x_378_);
v___x_380_ = lean_apply_1(v_f_340_, v_v_377_);
v___x_381_ = lean_array_fset(v_xs_x27_379_, v___x_370_, v___x_380_);
lean_dec(v___x_370_);
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 0, v___x_381_);
v___x_383_ = v___x_374_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_381_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___redArg___boxed(lean_object* v_f_387_, lean_object* v_x_388_, lean_object* v_x_389_, lean_object* v_x_390_){
_start:
{
size_t v_x_96__boxed_391_; size_t v_x_97__boxed_392_; lean_object* v_res_393_; 
v_x_96__boxed_391_ = lean_unbox_usize(v_x_389_);
lean_dec(v_x_389_);
v_x_97__boxed_392_ = lean_unbox_usize(v_x_390_);
lean_dec(v_x_390_);
v_res_393_ = l_Lean_PersistentArray_modifyAux___redArg(v_f_387_, v_x_388_, v_x_96__boxed_391_, v_x_97__boxed_392_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux(lean_object* v_00_u03b1_394_, lean_object* v_inst_395_, lean_object* v_f_396_, lean_object* v_x_397_, size_t v_x_398_, size_t v_x_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_Lean_PersistentArray_modifyAux___redArg(v_f_396_, v_x_397_, v_x_398_, v_x_399_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___boxed(lean_object* v_00_u03b1_401_, lean_object* v_inst_402_, lean_object* v_f_403_, lean_object* v_x_404_, lean_object* v_x_405_, lean_object* v_x_406_){
_start:
{
size_t v_x_178__boxed_407_; size_t v_x_179__boxed_408_; lean_object* v_res_409_; 
v_x_178__boxed_407_ = lean_unbox_usize(v_x_405_);
lean_dec(v_x_405_);
v_x_179__boxed_408_ = lean_unbox_usize(v_x_406_);
lean_dec(v_x_406_);
v_res_409_ = l_Lean_PersistentArray_modifyAux(v_00_u03b1_401_, v_inst_402_, v_f_403_, v_x_404_, v_x_178__boxed_407_, v_x_179__boxed_408_);
lean_dec(v_inst_402_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___redArg(lean_object* v_t_410_, lean_object* v_i_411_, lean_object* v_f_412_){
_start:
{
lean_object* v_root_413_; lean_object* v_tail_414_; lean_object* v_size_415_; size_t v_shift_416_; lean_object* v_tailOff_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_442_; 
v_root_413_ = lean_ctor_get(v_t_410_, 0);
v_tail_414_ = lean_ctor_get(v_t_410_, 1);
v_size_415_ = lean_ctor_get(v_t_410_, 2);
v_shift_416_ = lean_ctor_get_usize(v_t_410_, 4);
v_tailOff_417_ = lean_ctor_get(v_t_410_, 3);
v_isSharedCheck_442_ = !lean_is_exclusive(v_t_410_);
if (v_isSharedCheck_442_ == 0)
{
v___x_419_ = v_t_410_;
v_isShared_420_ = v_isSharedCheck_442_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_tailOff_417_);
lean_inc(v_size_415_);
lean_inc(v_tail_414_);
lean_inc(v_root_413_);
lean_dec(v_t_410_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_442_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
uint8_t v___x_421_; 
v___x_421_ = lean_nat_dec_le(v_tailOff_417_, v_i_411_);
if (v___x_421_ == 0)
{
size_t v___x_422_; lean_object* v___x_423_; lean_object* v___x_425_; 
v___x_422_ = lean_usize_of_nat(v_i_411_);
v___x_423_ = l_Lean_PersistentArray_modifyAux___redArg(v_f_412_, v_root_413_, v___x_422_, v_shift_416_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 0, v___x_423_);
v___x_425_ = v___x_419_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v___x_423_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_tail_414_);
lean_ctor_set(v_reuseFailAlloc_426_, 2, v_size_415_);
lean_ctor_set(v_reuseFailAlloc_426_, 3, v_tailOff_417_);
lean_ctor_set_usize(v_reuseFailAlloc_426_, 4, v_shift_416_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_427_ = lean_nat_sub(v_i_411_, v_tailOff_417_);
v___x_428_ = lean_array_get_size(v_tail_414_);
v___x_429_ = lean_nat_dec_lt(v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_431_; 
lean_dec(v___x_427_);
lean_dec(v_f_412_);
if (v_isShared_420_ == 0)
{
v___x_431_ = v___x_419_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_root_413_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v_tail_414_);
lean_ctor_set(v_reuseFailAlloc_432_, 2, v_size_415_);
lean_ctor_set(v_reuseFailAlloc_432_, 3, v_tailOff_417_);
lean_ctor_set_usize(v_reuseFailAlloc_432_, 4, v_shift_416_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
else
{
lean_object* v_xs_433_; lean_object* v_v_434_; lean_object* v___x_435_; lean_object* v_xs_x27_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_440_; 
v_xs_433_ = lean_ensure_exclusive_array(v_tail_414_);
v_v_434_ = lean_array_fget_borrowed(v_xs_433_, v___x_427_);
v___x_435_ = lean_box(0);
v_xs_x27_436_ = lean_array_fset_exclusive_no_dec(v_xs_433_, v___x_427_, v___x_435_);
v___x_437_ = lean_apply_1(v_f_412_, v_v_434_);
v___x_438_ = lean_array_fset(v_xs_x27_436_, v___x_427_, v___x_437_);
lean_dec(v___x_427_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 1, v___x_438_);
v___x_440_ = v___x_419_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_root_413_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_441_, 2, v_size_415_);
lean_ctor_set(v_reuseFailAlloc_441_, 3, v_tailOff_417_);
lean_ctor_set_usize(v_reuseFailAlloc_441_, 4, v_shift_416_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___redArg___boxed(lean_object* v_t_443_, lean_object* v_i_444_, lean_object* v_f_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l_Lean_PersistentArray_modify___redArg(v_t_443_, v_i_444_, v_f_445_);
lean_dec(v_i_444_);
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify(lean_object* v_00_u03b1_447_, lean_object* v_inst_448_, lean_object* v_t_449_, lean_object* v_i_450_, lean_object* v_f_451_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l_Lean_PersistentArray_modify___redArg(v_t_449_, v_i_450_, v_f_451_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___boxed(lean_object* v_00_u03b1_453_, lean_object* v_inst_454_, lean_object* v_t_455_, lean_object* v_i_456_, lean_object* v_f_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l_Lean_PersistentArray_modify(v_00_u03b1_453_, v_inst_454_, v_t_455_, v_i_456_, v_f_457_);
lean_dec(v_i_456_);
lean_dec(v_inst_454_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewPath___redArg(size_t v_shift_459_, lean_object* v_a_460_){
_start:
{
size_t v___x_461_; uint8_t v___x_462_; 
v___x_461_ = ((size_t)0ULL);
v___x_462_ = lean_usize_dec_eq(v_shift_459_, v___x_461_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; size_t v___x_464_; size_t v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_463_ = lean_obj_once(&l_Lean_PersistentArray_mkEmptyArray___closed__0, &l_Lean_PersistentArray_mkEmptyArray___closed__0_once, _init_l_Lean_PersistentArray_mkEmptyArray___closed__0);
v___x_464_ = ((size_t)5ULL);
v___x_465_ = lean_usize_sub(v_shift_459_, v___x_464_);
v___x_466_ = l_Lean_PersistentArray_mkNewPath___redArg(v___x_465_, v_a_460_);
v___x_467_ = lean_array_push(v___x_463_, v___x_466_);
v___x_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_468_, 0, v___x_467_);
return v___x_468_;
}
else
{
lean_object* v___x_469_; 
v___x_469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_469_, 0, v_a_460_);
return v___x_469_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewPath___redArg___boxed(lean_object* v_shift_470_, lean_object* v_a_471_){
_start:
{
size_t v_shift_boxed_472_; lean_object* v_res_473_; 
v_shift_boxed_472_ = lean_unbox_usize(v_shift_470_);
lean_dec(v_shift_470_);
v_res_473_ = l_Lean_PersistentArray_mkNewPath___redArg(v_shift_boxed_472_, v_a_471_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewPath(lean_object* v_00_u03b1_474_, size_t v_shift_475_, lean_object* v_a_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = l_Lean_PersistentArray_mkNewPath___redArg(v_shift_475_, v_a_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewPath___boxed(lean_object* v_00_u03b1_478_, lean_object* v_shift_479_, lean_object* v_a_480_){
_start:
{
size_t v_shift_boxed_481_; lean_object* v_res_482_; 
v_shift_boxed_481_ = lean_unbox_usize(v_shift_479_);
lean_dec(v_shift_479_);
v_res_482_ = l_Lean_PersistentArray_mkNewPath(v_00_u03b1_478_, v_shift_boxed_481_, v_a_480_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_insertNewLeaf___redArg(lean_object* v_x_483_, size_t v_x_484_, size_t v_x_485_, lean_object* v_x_486_){
_start:
{
if (lean_ptr_tag(v_x_483_) == 0)
{
lean_object* v_cs_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_522_; 
v_cs_487_ = lean_ctor_get(v_x_483_, 0);
v_isSharedCheck_522_ = !lean_is_exclusive(v_x_483_);
if (v_isSharedCheck_522_ == 0)
{
v___x_489_ = v_x_483_;
v_isShared_490_ = v_isSharedCheck_522_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_cs_487_);
lean_dec(v_x_483_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_522_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
size_t v___x_491_; uint8_t v___x_492_; 
v___x_491_ = ((size_t)32ULL);
v___x_492_ = lean_usize_dec_lt(v_x_484_, v___x_491_);
if (v___x_492_ == 0)
{
size_t v_j_493_; size_t v___x_494_; size_t v___x_495_; size_t v___x_496_; size_t v_shift_497_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v_j_493_ = lean_usize_shift_right(v_x_484_, v_x_485_);
v___x_494_ = ((size_t)1ULL);
v___x_495_ = lean_usize_shift_left(v___x_494_, v_x_485_);
v___x_496_ = ((size_t)5ULL);
v_shift_497_ = lean_usize_sub(v_x_485_, v___x_496_);
v___x_498_ = lean_usize_to_nat(v_j_493_);
v___x_499_ = lean_array_get_size(v_cs_487_);
v___x_500_ = lean_nat_dec_lt(v___x_498_, v___x_499_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_504_; 
lean_dec(v___x_498_);
v___x_501_ = l_Lean_PersistentArray_mkNewPath___redArg(v_shift_497_, v_x_486_);
v___x_502_ = lean_array_push(v_cs_487_, v___x_501_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 0, v___x_502_);
v___x_504_ = v___x_489_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v___x_502_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
return v___x_504_;
}
}
else
{
size_t v___x_506_; size_t v_i_507_; lean_object* v_xs_508_; lean_object* v_v_509_; lean_object* v___x_510_; lean_object* v_xs_x27_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_506_ = lean_usize_sub(v___x_495_, v___x_494_);
v_i_507_ = lean_usize_land(v_x_484_, v___x_506_);
v_xs_508_ = lean_ensure_exclusive_array(v_cs_487_);
v_v_509_ = lean_array_fget_borrowed(v_xs_508_, v___x_498_);
v___x_510_ = lean_box(0);
v_xs_x27_511_ = lean_array_fset_exclusive_no_dec(v_xs_508_, v___x_498_, v___x_510_);
v___x_512_ = l_Lean_PersistentArray_insertNewLeaf___redArg(v_v_509_, v_i_507_, v_shift_497_, v_x_486_);
v___x_513_ = lean_array_fset(v_xs_x27_511_, v___x_498_, v___x_512_);
lean_dec(v___x_498_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 0, v___x_513_);
v___x_515_ = v___x_489_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_513_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
else
{
lean_object* v___x_518_; 
if (v_isShared_490_ == 0)
{
lean_ctor_set_tag(v___x_489_, 1);
lean_ctor_set(v___x_489_, 0, v_x_486_);
v___x_518_ = v___x_489_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v_x_486_);
v___x_518_ = v_reuseFailAlloc_521_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = lean_array_push(v_cs_487_, v___x_518_);
v___x_520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
return v___x_520_;
}
}
}
}
else
{
lean_dec_ref(v_x_486_);
return v_x_483_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_insertNewLeaf___redArg___boxed(lean_object* v_x_523_, lean_object* v_x_524_, lean_object* v_x_525_, lean_object* v_x_526_){
_start:
{
size_t v_x_104__boxed_527_; size_t v_x_105__boxed_528_; lean_object* v_res_529_; 
v_x_104__boxed_527_ = lean_unbox_usize(v_x_524_);
lean_dec(v_x_524_);
v_x_105__boxed_528_ = lean_unbox_usize(v_x_525_);
lean_dec(v_x_525_);
v_res_529_ = l_Lean_PersistentArray_insertNewLeaf___redArg(v_x_523_, v_x_104__boxed_527_, v_x_105__boxed_528_, v_x_526_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_insertNewLeaf(lean_object* v_00_u03b1_530_, lean_object* v_x_531_, size_t v_x_532_, size_t v_x_533_, lean_object* v_x_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_Lean_PersistentArray_insertNewLeaf___redArg(v_x_531_, v_x_532_, v_x_533_, v_x_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_insertNewLeaf___boxed(lean_object* v_00_u03b1_536_, lean_object* v_x_537_, lean_object* v_x_538_, lean_object* v_x_539_, lean_object* v_x_540_){
_start:
{
size_t v_x_179__boxed_541_; size_t v_x_180__boxed_542_; lean_object* v_res_543_; 
v_x_179__boxed_541_ = lean_unbox_usize(v_x_538_);
lean_dec(v_x_538_);
v_x_180__boxed_542_ = lean_unbox_usize(v_x_539_);
lean_dec(v_x_539_);
v_res_543_ = l_Lean_PersistentArray_insertNewLeaf(v_00_u03b1_536_, v_x_537_, v_x_179__boxed_541_, v_x_180__boxed_542_, v_x_540_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewTail___redArg(lean_object* v_t_546_){
_start:
{
lean_object* v_root_547_; lean_object* v_tail_548_; lean_object* v_size_549_; size_t v_shift_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_577_; 
v_root_547_ = lean_ctor_get(v_t_546_, 0);
v_tail_548_ = lean_ctor_get(v_t_546_, 1);
v_size_549_ = lean_ctor_get(v_t_546_, 2);
v_shift_550_ = lean_ctor_get_usize(v_t_546_, 4);
v_isSharedCheck_577_ = !lean_is_exclusive(v_t_546_);
if (v_isSharedCheck_577_ == 0)
{
lean_object* v_unused_578_; 
v_unused_578_ = lean_ctor_get(v_t_546_, 3);
lean_dec(v_unused_578_);
v___x_552_ = v_t_546_;
v_isShared_553_ = v_isSharedCheck_577_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_size_549_);
lean_inc(v_tail_548_);
lean_inc(v_root_547_);
lean_dec(v_t_546_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_577_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
size_t v___x_554_; size_t v___x_555_; size_t v___x_556_; size_t v___x_557_; lean_object* v___x_558_; uint8_t v___x_559_; 
v___x_554_ = ((size_t)1ULL);
v___x_555_ = ((size_t)5ULL);
v___x_556_ = lean_usize_add(v_shift_550_, v___x_555_);
v___x_557_ = lean_usize_shift_left(v___x_554_, v___x_556_);
v___x_558_ = lean_usize_to_nat(v___x_557_);
v___x_559_ = lean_nat_dec_le(v_size_549_, v___x_558_);
lean_dec(v___x_558_);
if (v___x_559_ == 0)
{
lean_object* v___x_560_; lean_object* v_n_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_567_; 
v___x_560_ = lean_obj_once(&l_Lean_PersistentArray_mkEmptyArray___closed__0, &l_Lean_PersistentArray_mkEmptyArray___closed__0_once, _init_l_Lean_PersistentArray_mkEmptyArray___closed__0);
v_n_561_ = lean_array_push(v___x_560_, v_root_547_);
v___x_562_ = l_Lean_PersistentArray_mkNewPath___redArg(v_shift_550_, v_tail_548_);
v___x_563_ = lean_array_push(v_n_561_, v___x_562_);
v___x_564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
v___x_565_ = ((lean_object*)(l_Lean_PersistentArray_mkNewTail___redArg___closed__0));
lean_inc(v_size_549_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 3, v_size_549_);
lean_ctor_set(v___x_552_, 1, v___x_565_);
lean_ctor_set(v___x_552_, 0, v___x_564_);
v___x_567_ = v___x_552_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___x_564_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v___x_565_);
lean_ctor_set(v_reuseFailAlloc_568_, 2, v_size_549_);
lean_ctor_set(v_reuseFailAlloc_568_, 3, v_size_549_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_ctor_set_usize(v___x_567_, 4, v___x_556_);
return v___x_567_;
}
}
else
{
lean_object* v___x_569_; lean_object* v___x_570_; size_t v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_575_; 
v___x_569_ = lean_unsigned_to_nat(1u);
v___x_570_ = lean_nat_sub(v_size_549_, v___x_569_);
v___x_571_ = lean_usize_of_nat(v___x_570_);
lean_dec(v___x_570_);
v___x_572_ = l_Lean_PersistentArray_insertNewLeaf___redArg(v_root_547_, v___x_571_, v_shift_550_, v_tail_548_);
v___x_573_ = lean_obj_once(&l_Lean_PersistentArray_mkEmptyArray___closed__0, &l_Lean_PersistentArray_mkEmptyArray___closed__0_once, _init_l_Lean_PersistentArray_mkEmptyArray___closed__0);
lean_inc(v_size_549_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 3, v_size_549_);
lean_ctor_set(v___x_552_, 1, v___x_573_);
lean_ctor_set(v___x_552_, 0, v___x_572_);
v___x_575_ = v___x_552_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_572_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v___x_573_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_size_549_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v_size_549_);
lean_ctor_set_usize(v_reuseFailAlloc_576_, 4, v_shift_550_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mkNewTail(lean_object* v_00_u03b1_579_, lean_object* v_t_580_){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l_Lean_PersistentArray_mkNewTail___redArg(v_t_580_);
return v___x_581_;
}
}
static lean_object* _init_l_Lean_PersistentArray_tooBig___closed__0(void){
_start:
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_582_ = l_System_Platform_numBits;
v___x_583_ = lean_unsigned_to_nat(2u);
v___x_584_ = lean_nat_pow(v___x_583_, v___x_582_);
return v___x_584_;
}
}
static lean_object* _init_l_Lean_PersistentArray_tooBig___closed__1(void){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_585_ = lean_unsigned_to_nat(3u);
v___x_586_ = lean_obj_once(&l_Lean_PersistentArray_tooBig___closed__0, &l_Lean_PersistentArray_tooBig___closed__0_once, _init_l_Lean_PersistentArray_tooBig___closed__0);
v___x_587_ = lean_nat_shiftr(v___x_586_, v___x_585_);
return v___x_587_;
}
}
static lean_object* _init_l_Lean_PersistentArray_tooBig(void){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = lean_obj_once(&l_Lean_PersistentArray_tooBig___closed__1, &l_Lean_PersistentArray_tooBig___closed__1_once, _init_l_Lean_PersistentArray_tooBig___closed__1);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_push___redArg(lean_object* v_t_589_, lean_object* v_a_590_){
_start:
{
lean_object* v_root_591_; lean_object* v_tail_592_; lean_object* v_size_593_; size_t v_shift_594_; lean_object* v_tailOff_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_611_; 
v_root_591_ = lean_ctor_get(v_t_589_, 0);
v_tail_592_ = lean_ctor_get(v_t_589_, 1);
v_size_593_ = lean_ctor_get(v_t_589_, 2);
v_shift_594_ = lean_ctor_get_usize(v_t_589_, 4);
v_tailOff_595_ = lean_ctor_get(v_t_589_, 3);
v_isSharedCheck_611_ = !lean_is_exclusive(v_t_589_);
if (v_isSharedCheck_611_ == 0)
{
v___x_597_ = v_t_589_;
v_isShared_598_ = v_isSharedCheck_611_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_tailOff_595_);
lean_inc(v_size_593_);
lean_inc(v_tail_592_);
lean_inc(v_root_591_);
lean_dec(v_t_589_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_611_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v_r_603_; 
v___x_599_ = lean_array_push(v_tail_592_, v_a_590_);
v___x_600_ = lean_unsigned_to_nat(1u);
v___x_601_ = lean_nat_add(v_size_593_, v___x_600_);
lean_inc_ref(v___x_599_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 2, v___x_601_);
lean_ctor_set(v___x_597_, 1, v___x_599_);
v_r_603_ = v___x_597_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_root_591_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v___x_599_);
lean_ctor_set(v_reuseFailAlloc_610_, 2, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_610_, 3, v_tailOff_595_);
lean_ctor_set_usize(v_reuseFailAlloc_610_, 4, v_shift_594_);
v_r_603_ = v_reuseFailAlloc_610_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v___x_606_; 
v___x_604_ = lean_array_get_size(v___x_599_);
lean_dec_ref(v___x_599_);
v___x_605_ = lean_unsigned_to_nat(32u);
v___x_606_ = lean_nat_dec_lt(v___x_604_, v___x_605_);
if (v___x_606_ == 0)
{
lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_607_ = l_Lean_PersistentArray_tooBig;
v___x_608_ = lean_nat_dec_le(v___x_607_, v_size_593_);
lean_dec(v_size_593_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_PersistentArray_mkNewTail___redArg(v_r_603_);
return v___x_609_;
}
else
{
return v_r_603_;
}
}
else
{
lean_dec(v_size_593_);
return v_r_603_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_push(lean_object* v_00_u03b1_612_, lean_object* v_t_613_, lean_object* v_a_614_){
_start:
{
lean_object* v___x_615_; 
v___x_615_ = l_Lean_PersistentArray_push___redArg(v_t_613_, v_a_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_rightpad_go___redArg(lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_){
_start:
{
lean_object* v_zero_619_; uint8_t v_isZero_620_; 
v_zero_619_ = lean_unsigned_to_nat(0u);
v_isZero_620_ = lean_nat_dec_eq(v_a_617_, v_zero_619_);
if (v_isZero_620_ == 1)
{
lean_dec(v_a_617_);
lean_dec(v_a_616_);
return v_a_618_;
}
else
{
lean_object* v_one_621_; lean_object* v_n_622_; lean_object* v___x_623_; 
v_one_621_ = lean_unsigned_to_nat(1u);
v_n_622_ = lean_nat_sub(v_a_617_, v_one_621_);
lean_dec(v_a_617_);
lean_inc(v_a_616_);
v___x_623_ = l_Lean_PersistentArray_push___redArg(v_a_618_, v_a_616_);
v_a_617_ = v_n_622_;
v_a_618_ = v___x_623_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_rightpad_go(lean_object* v_00_u03b1_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_rightpad_go___redArg(v_a_626_, v_a_627_, v_a_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_rightpad___redArg(lean_object* v_n_630_, lean_object* v_a_631_, lean_object* v_t_632_){
_start:
{
lean_object* v_size_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v_size_633_ = lean_ctor_get(v_t_632_, 2);
v___x_634_ = lean_nat_sub(v_n_630_, v_size_633_);
v___x_635_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_rightpad_go___redArg(v_a_631_, v___x_634_, v_t_632_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_rightpad___redArg___boxed(lean_object* v_n_636_, lean_object* v_a_637_, lean_object* v_t_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l_Lean_PersistentArray_rightpad___redArg(v_n_636_, v_a_637_, v_t_638_);
lean_dec(v_n_636_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_rightpad(lean_object* v_00_u03b1_640_, lean_object* v_n_641_, lean_object* v_a_642_, lean_object* v_t_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l_Lean_PersistentArray_rightpad___redArg(v_n_641_, v_a_642_, v_t_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_rightpad___boxed(lean_object* v_00_u03b1_645_, lean_object* v_n_646_, lean_object* v_a_647_, lean_object* v_t_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_Lean_PersistentArray_rightpad(v_00_u03b1_645_, v_n_646_, v_a_647_, v_t_648_);
lean_dec(v_n_646_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___redArg(){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_651_ = lean_unsigned_to_nat(32u);
v___x_652_ = lean_mk_empty_array_with_capacity(v___x_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___redArg___boxed(lean_object* v___dummy_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___redArg();
return v_res_654_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0(void){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___redArg();
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray(lean_object* v_00_u03b1_656_){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0);
return v___x_657_;
}
}
static lean_object* _init_l_Lean_PersistentArray_popLeaf___redArg___closed__0(void){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_658_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0);
v___x_659_ = lean_box(0);
v___x_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_660_, 0, v___x_659_);
lean_ctor_set(v___x_660_, 1, v___x_658_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_popLeaf___redArg(lean_object* v_x_661_){
_start:
{
if (lean_ptr_tag(v_x_661_) == 0)
{
lean_object* v_cs_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_712_; 
v_cs_662_ = lean_ctor_get(v_x_661_, 0);
v_isSharedCheck_712_ = !lean_is_exclusive(v_x_661_);
if (v_isSharedCheck_712_ == 0)
{
v___x_664_ = v_x_661_;
v_isShared_665_ = v_isSharedCheck_712_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_cs_662_);
lean_dec(v_x_661_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_712_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_666_ = lean_array_get_size(v_cs_662_);
v___x_667_ = lean_unsigned_to_nat(0u);
v___x_668_ = lean_nat_dec_eq(v___x_666_, v___x_667_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; lean_object* v_idx_670_; lean_object* v_last_671_; lean_object* v___x_672_; lean_object* v_fst_673_; 
v___x_669_ = lean_unsigned_to_nat(1u);
v_idx_670_ = lean_nat_sub(v___x_666_, v___x_669_);
v_last_671_ = lean_array_fget_borrowed(v_cs_662_, v_idx_670_);
lean_inc(v_last_671_);
v___x_672_ = l_Lean_PersistentArray_popLeaf___redArg(v_last_671_);
v_fst_673_ = lean_ctor_get(v___x_672_, 0);
lean_inc(v_fst_673_);
if (!lean_is_scalar(v_fst_673_))
{
lean_object* v_snd_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_709_; 
v_snd_684_ = lean_ctor_get(v___x_672_, 1);
v_isSharedCheck_709_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_709_ == 0)
{
lean_object* v_unused_710_; 
v_unused_710_ = lean_ctor_get(v___x_672_, 0);
lean_dec(v_unused_710_);
v___x_686_ = v___x_672_;
v_isShared_687_ = v_isSharedCheck_709_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_snd_684_);
lean_dec(v___x_672_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_709_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_688_; lean_object* v_cs_x27_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v___x_688_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v_cs_x27_689_ = lean_array_fset(v_cs_662_, v_idx_670_, v___x_688_);
v___x_690_ = lean_array_get_size(v_snd_684_);
v___x_691_ = lean_nat_dec_eq(v___x_690_, v___x_667_);
if (v___x_691_ == 0)
{
lean_object* v___x_693_; 
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 0, v_snd_684_);
v___x_693_ = v___x_664_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v_snd_684_);
v___x_693_ = v_reuseFailAlloc_698_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_694_; lean_object* v___x_696_; 
v___x_694_ = lean_array_fset(v_cs_x27_689_, v_idx_670_, v___x_693_);
lean_dec(v_idx_670_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 1, v___x_694_);
v___x_696_ = v___x_686_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_fst_673_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v___x_694_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
}
else
{
lean_object* v_cs_x27_699_; lean_object* v___x_700_; uint8_t v___x_701_; 
lean_dec(v_snd_684_);
lean_dec(v_idx_670_);
lean_del_object(v___x_664_);
v_cs_x27_699_ = lean_array_pop(v_cs_x27_689_);
v___x_700_ = lean_array_get_size(v_cs_x27_699_);
v___x_701_ = lean_nat_dec_eq(v___x_700_, v___x_667_);
if (v___x_701_ == 0)
{
lean_object* v___x_703_; 
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 1, v_cs_x27_699_);
v___x_703_ = v___x_686_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_fst_673_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_cs_x27_699_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
else
{
lean_object* v___x_705_; lean_object* v___x_707_; 
lean_dec_ref(v_cs_x27_699_);
v___x_705_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 1, v___x_705_);
v___x_707_ = v___x_686_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v_fst_673_);
lean_ctor_set(v_reuseFailAlloc_708_, 1, v___x_705_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
return v___x_707_;
}
}
}
}
}
else
{
lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_681_; 
lean_dec(v_idx_670_);
lean_del_object(v___x_664_);
lean_dec_ref(v_cs_662_);
v_isSharedCheck_681_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_681_ == 0)
{
lean_object* v_unused_682_; lean_object* v_unused_683_; 
v_unused_682_ = lean_ctor_get(v___x_672_, 1);
lean_dec(v_unused_682_);
v_unused_683_ = lean_ctor_get(v___x_672_, 0);
lean_dec(v_unused_683_);
v___x_675_ = v___x_672_;
v_isShared_676_ = v_isSharedCheck_681_;
goto v_resetjp_674_;
}
else
{
lean_dec(v___x_672_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_681_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_677_; lean_object* v___x_679_; 
v___x_677_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 1, v___x_677_);
v___x_679_ = v___x_675_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_fst_673_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v___x_677_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
else
{
lean_object* v___x_711_; 
lean_del_object(v___x_664_);
lean_dec_ref(v_cs_662_);
v___x_711_ = lean_obj_once(&l_Lean_PersistentArray_popLeaf___redArg___closed__0, &l_Lean_PersistentArray_popLeaf___redArg___closed__0_once, _init_l_Lean_PersistentArray_popLeaf___redArg___closed__0);
return v___x_711_;
}
}
}
else
{
lean_object* v_vs_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v_vs_713_ = lean_ctor_get(v_x_661_, 0);
lean_inc_ref(v_vs_713_);
lean_dec_ref_known(v_x_661_, 1);
v___x_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_714_, 0, v_vs_713_);
v___x_715_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_emptyArray___closed__0);
v___x_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_716_, 0, v___x_714_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
return v___x_716_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_popLeaf(lean_object* v_00_u03b1_717_, lean_object* v_x_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l_Lean_PersistentArray_popLeaf___redArg(v_x_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_pop___redArg(lean_object* v_t_720_){
_start:
{
lean_object* v_root_721_; lean_object* v_tail_722_; lean_object* v_size_723_; size_t v_shift_724_; lean_object* v_tailOff_725_; lean_object* v___x_726_; lean_object* v___x_727_; uint8_t v___x_728_; 
v_root_721_ = lean_ctor_get(v_t_720_, 0);
v_tail_722_ = lean_ctor_get(v_t_720_, 1);
v_size_723_ = lean_ctor_get(v_t_720_, 2);
v_shift_724_ = lean_ctor_get_usize(v_t_720_, 4);
v_tailOff_725_ = lean_ctor_get(v_t_720_, 3);
v___x_726_ = lean_unsigned_to_nat(0u);
v___x_727_ = lean_array_get_size(v_tail_722_);
v___x_728_ = lean_nat_dec_lt(v___x_726_, v___x_727_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; lean_object* v_fst_730_; 
lean_inc_ref(v_root_721_);
v___x_729_ = l_Lean_PersistentArray_popLeaf___redArg(v_root_721_);
v_fst_730_ = lean_ctor_get(v___x_729_, 0);
lean_inc(v_fst_730_);
if (!lean_is_scalar(v_fst_730_))
{
lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_759_; 
lean_inc(v_size_723_);
v_isSharedCheck_759_ = !lean_is_exclusive(v_t_720_);
if (v_isSharedCheck_759_ == 0)
{
lean_object* v_unused_760_; lean_object* v_unused_761_; lean_object* v_unused_762_; lean_object* v_unused_763_; 
v_unused_760_ = lean_ctor_get(v_t_720_, 3);
lean_dec(v_unused_760_);
v_unused_761_ = lean_ctor_get(v_t_720_, 2);
lean_dec(v_unused_761_);
v_unused_762_ = lean_ctor_get(v_t_720_, 1);
lean_dec(v_unused_762_);
v_unused_763_ = lean_ctor_get(v_t_720_, 0);
lean_dec(v_unused_763_);
v___x_732_ = v_t_720_;
v_isShared_733_ = v_isSharedCheck_759_;
goto v_resetjp_731_;
}
else
{
lean_dec(v_t_720_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_759_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v_snd_734_; lean_object* v_val_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_758_; 
v_snd_734_ = lean_ctor_get(v___x_729_, 1);
lean_inc(v_snd_734_);
lean_dec_ref(v___x_729_);
v_val_735_ = lean_ctor_get(v_fst_730_, 0);
v_isSharedCheck_758_ = !lean_is_exclusive(v_fst_730_);
if (v_isSharedCheck_758_ == 0)
{
v___x_737_ = v_fst_730_;
v_isShared_738_ = v_isSharedCheck_758_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_val_735_);
lean_dec(v_fst_730_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_758_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v_last_739_; lean_object* v___x_740_; lean_object* v_newSize_741_; lean_object* v___x_742_; lean_object* v_newTailOff_743_; lean_object* v___x_751_; uint8_t v___x_752_; 
v_last_739_ = lean_array_pop(v_val_735_);
v___x_740_ = lean_unsigned_to_nat(1u);
v_newSize_741_ = lean_nat_sub(v_size_723_, v___x_740_);
lean_dec(v_size_723_);
v___x_742_ = lean_array_get_size(v_last_739_);
v_newTailOff_743_ = lean_nat_sub(v_newSize_741_, v___x_742_);
v___x_751_ = lean_array_get_size(v_snd_734_);
v___x_752_ = lean_nat_dec_eq(v___x_751_, v___x_740_);
if (v___x_752_ == 0)
{
goto v___jp_744_;
}
else
{
lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_753_ = lean_array_fget_borrowed(v_snd_734_, v___x_726_);
v___x_754_ = l_Lean_PersistentArrayNode_isNode___redArg(v___x_753_);
if (v___x_754_ == 0)
{
goto v___jp_744_;
}
else
{
size_t v___x_755_; size_t v___x_756_; lean_object* v___x_757_; 
lean_inc(v___x_753_);
lean_del_object(v___x_737_);
lean_dec(v_snd_734_);
lean_del_object(v___x_732_);
v___x_755_ = ((size_t)5ULL);
v___x_756_ = lean_usize_sub(v_shift_724_, v___x_755_);
v___x_757_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_757_, 0, v___x_753_);
lean_ctor_set(v___x_757_, 1, v_last_739_);
lean_ctor_set(v___x_757_, 2, v_newSize_741_);
lean_ctor_set(v___x_757_, 3, v_newTailOff_743_);
lean_ctor_set_usize(v___x_757_, 4, v___x_756_);
return v___x_757_;
}
}
v___jp_744_:
{
lean_object* v___x_746_; 
if (v_isShared_738_ == 0)
{
lean_ctor_set_tag(v___x_737_, 0);
lean_ctor_set(v___x_737_, 0, v_snd_734_);
v___x_746_ = v___x_737_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v_snd_734_);
v___x_746_ = v_reuseFailAlloc_750_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_748_; 
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 3, v_newTailOff_743_);
lean_ctor_set(v___x_732_, 2, v_newSize_741_);
lean_ctor_set(v___x_732_, 1, v_last_739_);
lean_ctor_set(v___x_732_, 0, v___x_746_);
v___x_748_ = v___x_732_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_746_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_last_739_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_newSize_741_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v_newTailOff_743_);
lean_ctor_set_usize(v_reuseFailAlloc_749_, 4, v_shift_724_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_729_);
return v_t_720_;
}
}
else
{
lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_773_; 
lean_inc(v_tailOff_725_);
lean_inc(v_size_723_);
lean_inc_ref(v_tail_722_);
lean_inc_ref(v_root_721_);
v_isSharedCheck_773_ = !lean_is_exclusive(v_t_720_);
if (v_isSharedCheck_773_ == 0)
{
lean_object* v_unused_774_; lean_object* v_unused_775_; lean_object* v_unused_776_; lean_object* v_unused_777_; 
v_unused_774_ = lean_ctor_get(v_t_720_, 3);
lean_dec(v_unused_774_);
v_unused_775_ = lean_ctor_get(v_t_720_, 2);
lean_dec(v_unused_775_);
v_unused_776_ = lean_ctor_get(v_t_720_, 1);
lean_dec(v_unused_776_);
v_unused_777_ = lean_ctor_get(v_t_720_, 0);
lean_dec(v_unused_777_);
v___x_765_ = v_t_720_;
v_isShared_766_ = v_isSharedCheck_773_;
goto v_resetjp_764_;
}
else
{
lean_dec(v_t_720_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_773_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_771_; 
v___x_767_ = lean_array_pop(v_tail_722_);
v___x_768_ = lean_unsigned_to_nat(1u);
v___x_769_ = lean_nat_sub(v_size_723_, v___x_768_);
lean_dec(v_size_723_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 2, v___x_769_);
lean_ctor_set(v___x_765_, 1, v___x_767_);
v___x_771_ = v___x_765_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_root_721_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v___x_767_);
lean_ctor_set(v_reuseFailAlloc_772_, 2, v___x_769_);
lean_ctor_set(v_reuseFailAlloc_772_, 3, v_tailOff_725_);
lean_ctor_set_usize(v_reuseFailAlloc_772_, 4, v_shift_724_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentArray_pop(lean_object* v_00_u03b1_778_, lean_object* v_t_779_){
_start:
{
lean_object* v___x_780_; 
v___x_780_ = l_Lean_PersistentArray_pop___redArg(v_t_779_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg(lean_object* v_inst_781_, lean_object* v_f_782_, lean_object* v_x_783_, lean_object* v_x_784_){
_start:
{
if (lean_ptr_tag(v_x_783_) == 0)
{
lean_object* v_toApplicative_785_; lean_object* v_cs_786_; lean_object* v_toPure_787_; lean_object* v___x_788_; lean_object* v___x_789_; uint8_t v___x_790_; 
v_toApplicative_785_ = lean_ctor_get(v_inst_781_, 0);
v_cs_786_ = lean_ctor_get(v_x_783_, 0);
lean_inc_ref(v_cs_786_);
lean_dec_ref_known(v_x_783_, 1);
v_toPure_787_ = lean_ctor_get(v_toApplicative_785_, 1);
v___x_788_ = lean_unsigned_to_nat(0u);
v___x_789_ = lean_array_get_size(v_cs_786_);
v___x_790_ = lean_nat_dec_lt(v___x_788_, v___x_789_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; 
lean_inc(v_toPure_787_);
lean_dec_ref(v_cs_786_);
lean_dec(v_f_782_);
lean_dec_ref(v_inst_781_);
v___x_791_ = lean_apply_2(v_toPure_787_, lean_box(0), v_x_784_);
return v___x_791_;
}
else
{
lean_object* v___f_792_; size_t v___x_793_; size_t v___x_794_; lean_object* v___x_795_; 
lean_inc_ref(v_inst_781_);
v___f_792_ = lean_alloc_closure((void*)(l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg___lam__0), 4, 2);
lean_closure_set(v___f_792_, 0, v_inst_781_);
lean_closure_set(v___f_792_, 1, v_f_782_);
v___x_793_ = ((size_t)0ULL);
v___x_794_ = lean_usize_of_nat(v___x_789_);
v___x_795_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_781_, v___f_792_, v_cs_786_, v___x_793_, v___x_794_, v_x_784_);
return v___x_795_;
}
}
else
{
lean_object* v_toApplicative_796_; lean_object* v_vs_797_; lean_object* v_toPure_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; 
v_toApplicative_796_ = lean_ctor_get(v_inst_781_, 0);
v_vs_797_ = lean_ctor_get(v_x_783_, 0);
lean_inc_ref(v_vs_797_);
lean_dec_ref_known(v_x_783_, 1);
v_toPure_798_ = lean_ctor_get(v_toApplicative_796_, 1);
v___x_799_ = lean_unsigned_to_nat(0u);
v___x_800_ = lean_array_get_size(v_vs_797_);
v___x_801_ = lean_nat_dec_lt(v___x_799_, v___x_800_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; 
lean_inc(v_toPure_798_);
lean_dec_ref(v_vs_797_);
lean_dec(v_f_782_);
lean_dec_ref(v_inst_781_);
v___x_802_ = lean_apply_2(v_toPure_798_, lean_box(0), v_x_784_);
return v___x_802_;
}
else
{
size_t v___x_803_; size_t v___x_804_; lean_object* v___x_805_; 
v___x_803_ = ((size_t)0ULL);
v___x_804_ = lean_usize_of_nat(v___x_800_);
v___x_805_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_781_, v_f_782_, v_vs_797_, v___x_803_, v___x_804_, v_x_784_);
return v___x_805_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg___lam__0(lean_object* v_inst_806_, lean_object* v_f_807_, lean_object* v_b_808_, lean_object* v_c_809_){
_start:
{
lean_object* v___x_810_; 
v___x_810_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg(v_inst_806_, v_f_807_, v_c_809_, v_b_808_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux(lean_object* v_00_u03b1_811_, lean_object* v_m_812_, lean_object* v_inst_813_, lean_object* v_00_u03b2_814_, lean_object* v_f_815_, lean_object* v_x_816_, lean_object* v_x_817_){
_start:
{
lean_object* v___x_818_; 
v___x_818_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg(v_inst_813_, v_f_815_, v_x_816_, v_x_817_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg___lam__1(lean_object* v_toApplicative_819_, lean_object* v_j_820_, lean_object* v_cs_821_, lean_object* v_inst_822_, lean_object* v___f_823_, lean_object* v_b_824_){
_start:
{
lean_object* v_toPure_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; uint8_t v___x_829_; 
v_toPure_825_ = lean_ctor_get(v_toApplicative_819_, 1);
lean_inc(v_toPure_825_);
lean_dec_ref(v_toApplicative_819_);
v___x_826_ = lean_unsigned_to_nat(1u);
v___x_827_ = lean_nat_add(v_j_820_, v___x_826_);
v___x_828_ = lean_array_get_size(v_cs_821_);
v___x_829_ = lean_nat_dec_lt(v___x_827_, v___x_828_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
lean_dec(v___x_827_);
lean_dec(v___f_823_);
lean_dec_ref(v_inst_822_);
lean_dec_ref(v_cs_821_);
v___x_830_ = lean_apply_2(v_toPure_825_, lean_box(0), v_b_824_);
return v___x_830_;
}
else
{
size_t v___x_831_; size_t v___x_832_; lean_object* v___x_833_; 
lean_dec(v_toPure_825_);
v___x_831_ = lean_usize_of_nat(v___x_827_);
lean_dec(v___x_827_);
v___x_832_ = lean_usize_of_nat(v___x_828_);
v___x_833_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_822_, v___f_823_, v_cs_821_, v___x_831_, v___x_832_, v_b_824_);
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg___lam__1___boxed(lean_object* v_toApplicative_834_, lean_object* v_j_835_, lean_object* v_cs_836_, lean_object* v_inst_837_, lean_object* v___f_838_, lean_object* v_b_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg___lam__1(v_toApplicative_834_, v_j_835_, v_cs_836_, v_inst_837_, v___f_838_, v_b_839_);
lean_dec(v_j_835_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg(lean_object* v_inst_841_, lean_object* v_f_842_, lean_object* v_x_843_, size_t v_x_844_, size_t v_x_845_, lean_object* v_x_846_){
_start:
{
if (lean_ptr_tag(v_x_843_) == 0)
{
lean_object* v_toApplicative_847_; lean_object* v_toBind_848_; lean_object* v_cs_849_; lean_object* v___f_850_; lean_object* v___x_851_; size_t v___x_852_; lean_object* v_j_853_; lean_object* v___f_854_; lean_object* v___x_855_; size_t v___x_856_; size_t v___x_857_; size_t v___x_858_; size_t v___x_859_; size_t v___x_860_; size_t v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
v_toApplicative_847_ = lean_ctor_get(v_inst_841_, 0);
v_toBind_848_ = lean_ctor_get(v_inst_841_, 1);
lean_inc(v_toBind_848_);
v_cs_849_ = lean_ctor_get(v_x_843_, 0);
lean_inc_ref_n(v_cs_849_, 2);
lean_dec_ref_known(v_x_843_, 1);
lean_inc(v_f_842_);
lean_inc_ref_n(v_inst_841_, 2);
v___f_850_ = lean_alloc_closure((void*)(l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg___lam__0), 4, 2);
lean_closure_set(v___f_850_, 0, v_inst_841_);
lean_closure_set(v___f_850_, 1, v_f_842_);
v___x_851_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_852_ = lean_usize_shift_right(v_x_844_, v_x_845_);
v_j_853_ = lean_usize_to_nat(v___x_852_);
lean_inc(v_j_853_);
lean_inc_ref(v_toApplicative_847_);
v___f_854_ = lean_alloc_closure((void*)(l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_854_, 0, v_toApplicative_847_);
lean_closure_set(v___f_854_, 1, v_j_853_);
lean_closure_set(v___f_854_, 2, v_cs_849_);
lean_closure_set(v___f_854_, 3, v_inst_841_);
lean_closure_set(v___f_854_, 4, v___f_850_);
v___x_855_ = lean_array_get(v___x_851_, v_cs_849_, v_j_853_);
lean_dec(v_j_853_);
lean_dec_ref(v_cs_849_);
v___x_856_ = ((size_t)1ULL);
v___x_857_ = lean_usize_shift_left(v___x_856_, v_x_845_);
v___x_858_ = lean_usize_sub(v___x_857_, v___x_856_);
v___x_859_ = lean_usize_land(v_x_844_, v___x_858_);
v___x_860_ = ((size_t)5ULL);
v___x_861_ = lean_usize_sub(v_x_845_, v___x_860_);
v___x_862_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg(v_inst_841_, v_f_842_, v___x_855_, v___x_859_, v___x_861_, v_x_846_);
v___x_863_ = lean_apply_4(v_toBind_848_, lean_box(0), lean_box(0), v___x_862_, v___f_854_);
return v___x_863_;
}
else
{
lean_object* v_toApplicative_864_; lean_object* v_vs_865_; lean_object* v_toPure_866_; lean_object* v___x_867_; lean_object* v___x_868_; uint8_t v___x_869_; 
v_toApplicative_864_ = lean_ctor_get(v_inst_841_, 0);
v_vs_865_ = lean_ctor_get(v_x_843_, 0);
lean_inc_ref(v_vs_865_);
lean_dec_ref_known(v_x_843_, 1);
v_toPure_866_ = lean_ctor_get(v_toApplicative_864_, 1);
v___x_867_ = lean_usize_to_nat(v_x_844_);
v___x_868_ = lean_array_get_size(v_vs_865_);
v___x_869_ = lean_nat_dec_lt(v___x_867_, v___x_868_);
if (v___x_869_ == 0)
{
lean_object* v___x_870_; 
lean_inc(v_toPure_866_);
lean_dec(v___x_867_);
lean_dec_ref(v_vs_865_);
lean_dec(v_f_842_);
lean_dec_ref(v_inst_841_);
v___x_870_ = lean_apply_2(v_toPure_866_, lean_box(0), v_x_846_);
return v___x_870_;
}
else
{
size_t v___x_871_; size_t v___x_872_; lean_object* v___x_873_; 
v___x_871_ = lean_usize_of_nat(v___x_867_);
lean_dec(v___x_867_);
v___x_872_ = lean_usize_of_nat(v___x_868_);
v___x_873_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_841_, v_f_842_, v_vs_865_, v___x_871_, v___x_872_, v_x_846_);
return v___x_873_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg___boxed(lean_object* v_inst_874_, lean_object* v_f_875_, lean_object* v_x_876_, lean_object* v_x_877_, lean_object* v_x_878_, lean_object* v_x_879_){
_start:
{
size_t v_x_184__boxed_880_; size_t v_x_185__boxed_881_; lean_object* v_res_882_; 
v_x_184__boxed_880_ = lean_unbox_usize(v_x_877_);
lean_dec(v_x_877_);
v_x_185__boxed_881_ = lean_unbox_usize(v_x_878_);
lean_dec(v_x_878_);
v_res_882_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg(v_inst_874_, v_f_875_, v_x_876_, v_x_184__boxed_880_, v_x_185__boxed_881_, v_x_879_);
return v_res_882_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux(lean_object* v_00_u03b1_883_, lean_object* v_m_884_, lean_object* v_inst_885_, lean_object* v_00_u03b2_886_, lean_object* v_f_887_, lean_object* v_x_888_, size_t v_x_889_, size_t v_x_890_, lean_object* v_x_891_){
_start:
{
lean_object* v___x_892_; 
v___x_892_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg(v_inst_885_, v_f_887_, v_x_888_, v_x_889_, v_x_890_, v_x_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___boxed(lean_object* v_00_u03b1_893_, lean_object* v_m_894_, lean_object* v_inst_895_, lean_object* v_00_u03b2_896_, lean_object* v_f_897_, lean_object* v_x_898_, lean_object* v_x_899_, lean_object* v_x_900_, lean_object* v_x_901_){
_start:
{
size_t v_x_243__boxed_902_; size_t v_x_244__boxed_903_; lean_object* v_res_904_; 
v_x_243__boxed_902_ = lean_unbox_usize(v_x_899_);
lean_dec(v_x_899_);
v_x_244__boxed_903_ = lean_unbox_usize(v_x_900_);
lean_dec(v_x_900_);
v_res_904_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux(v_00_u03b1_893_, v_m_894_, v_inst_895_, v_00_u03b2_896_, v_f_897_, v_x_898_, v_x_243__boxed_902_, v_x_244__boxed_903_, v_x_901_);
return v_res_904_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___redArg___lam__0(lean_object* v_toApplicative_905_, lean_object* v_tail_906_, lean_object* v___x_907_, lean_object* v_inst_908_, lean_object* v_f_909_, lean_object* v_b_910_){
_start:
{
lean_object* v_toPure_911_; lean_object* v___x_912_; uint8_t v___x_913_; 
v_toPure_911_ = lean_ctor_get(v_toApplicative_905_, 1);
lean_inc(v_toPure_911_);
lean_dec_ref(v_toApplicative_905_);
v___x_912_ = lean_array_get_size(v_tail_906_);
v___x_913_ = lean_nat_dec_lt(v___x_907_, v___x_912_);
if (v___x_913_ == 0)
{
lean_object* v___x_914_; 
lean_dec(v_f_909_);
lean_dec_ref(v_inst_908_);
lean_dec_ref(v_tail_906_);
v___x_914_ = lean_apply_2(v_toPure_911_, lean_box(0), v_b_910_);
return v___x_914_;
}
else
{
size_t v___x_915_; size_t v___x_916_; lean_object* v___x_917_; 
lean_dec(v_toPure_911_);
v___x_915_ = ((size_t)0ULL);
v___x_916_ = lean_usize_of_nat(v___x_912_);
v___x_917_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_908_, v_f_909_, v_tail_906_, v___x_915_, v___x_916_, v_b_910_);
return v___x_917_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___redArg___lam__0___boxed(lean_object* v_toApplicative_918_, lean_object* v_tail_919_, lean_object* v___x_920_, lean_object* v_inst_921_, lean_object* v_f_922_, lean_object* v_b_923_){
_start:
{
lean_object* v_res_924_; 
v_res_924_ = l_Lean_PersistentArray_foldlM___redArg___lam__0(v_toApplicative_918_, v_tail_919_, v___x_920_, v_inst_921_, v_f_922_, v_b_923_);
lean_dec(v___x_920_);
return v_res_924_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___redArg(lean_object* v_inst_925_, lean_object* v_t_926_, lean_object* v_f_927_, lean_object* v_init_928_, lean_object* v_start_929_){
_start:
{
lean_object* v_toApplicative_930_; lean_object* v_toBind_931_; lean_object* v___x_932_; uint8_t v___x_933_; 
v_toApplicative_930_ = lean_ctor_get(v_inst_925_, 0);
v_toBind_931_ = lean_ctor_get(v_inst_925_, 1);
v___x_932_ = lean_unsigned_to_nat(0u);
v___x_933_ = lean_nat_dec_eq(v_start_929_, v___x_932_);
if (v___x_933_ == 0)
{
lean_object* v_root_934_; lean_object* v_tail_935_; size_t v_shift_936_; lean_object* v_tailOff_937_; uint8_t v___x_938_; 
v_root_934_ = lean_ctor_get(v_t_926_, 0);
lean_inc_ref(v_root_934_);
v_tail_935_ = lean_ctor_get(v_t_926_, 1);
lean_inc_ref(v_tail_935_);
v_shift_936_ = lean_ctor_get_usize(v_t_926_, 4);
v_tailOff_937_ = lean_ctor_get(v_t_926_, 3);
lean_inc(v_tailOff_937_);
lean_dec_ref(v_t_926_);
v___x_938_ = lean_nat_dec_le(v_tailOff_937_, v_start_929_);
if (v___x_938_ == 0)
{
lean_object* v___f_939_; size_t v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; 
lean_inc(v_toBind_931_);
lean_dec(v_tailOff_937_);
lean_inc(v_f_927_);
lean_inc_ref(v_inst_925_);
lean_inc_ref(v_toApplicative_930_);
v___f_939_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_foldlM___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_939_, 0, v_toApplicative_930_);
lean_closure_set(v___f_939_, 1, v_tail_935_);
lean_closure_set(v___f_939_, 2, v___x_932_);
lean_closure_set(v___f_939_, 3, v_inst_925_);
lean_closure_set(v___f_939_, 4, v_f_927_);
v___x_940_ = lean_usize_of_nat(v_start_929_);
v___x_941_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___redArg(v_inst_925_, v_f_927_, v_root_934_, v___x_940_, v_shift_936_, v_init_928_);
v___x_942_ = lean_apply_4(v_toBind_931_, lean_box(0), lean_box(0), v___x_941_, v___f_939_);
return v___x_942_;
}
else
{
lean_object* v_toPure_943_; lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
lean_dec_ref(v_root_934_);
v_toPure_943_ = lean_ctor_get(v_toApplicative_930_, 1);
v___x_944_ = lean_nat_sub(v_start_929_, v_tailOff_937_);
lean_dec(v_tailOff_937_);
v___x_945_ = lean_array_get_size(v_tail_935_);
v___x_946_ = lean_nat_dec_lt(v___x_944_, v___x_945_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; 
lean_inc(v_toPure_943_);
lean_dec(v___x_944_);
lean_dec_ref(v_tail_935_);
lean_dec(v_f_927_);
lean_dec_ref(v_inst_925_);
v___x_947_ = lean_apply_2(v_toPure_943_, lean_box(0), v_init_928_);
return v___x_947_;
}
else
{
size_t v___x_948_; size_t v___x_949_; lean_object* v___x_950_; 
v___x_948_ = lean_usize_of_nat(v___x_944_);
lean_dec(v___x_944_);
v___x_949_ = lean_usize_of_nat(v___x_945_);
v___x_950_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_925_, v_f_927_, v_tail_935_, v___x_948_, v___x_949_, v_init_928_);
return v___x_950_;
}
}
}
else
{
lean_object* v_root_951_; lean_object* v_tail_952_; lean_object* v___f_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
lean_inc(v_toBind_931_);
v_root_951_ = lean_ctor_get(v_t_926_, 0);
lean_inc_ref(v_root_951_);
v_tail_952_ = lean_ctor_get(v_t_926_, 1);
lean_inc_ref(v_tail_952_);
lean_dec_ref(v_t_926_);
lean_inc(v_f_927_);
lean_inc_ref(v_inst_925_);
lean_inc_ref(v_toApplicative_930_);
v___f_953_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_foldlM___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_953_, 0, v_toApplicative_930_);
lean_closure_set(v___f_953_, 1, v_tail_952_);
lean_closure_set(v___f_953_, 2, v___x_932_);
lean_closure_set(v___f_953_, 3, v_inst_925_);
lean_closure_set(v___f_953_, 4, v_f_927_);
v___x_954_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___redArg(v_inst_925_, v_f_927_, v_root_951_, v_init_928_);
v___x_955_ = lean_apply_4(v_toBind_931_, lean_box(0), lean_box(0), v___x_954_, v___f_953_);
return v___x_955_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___redArg___boxed(lean_object* v_inst_956_, lean_object* v_t_957_, lean_object* v_f_958_, lean_object* v_init_959_, lean_object* v_start_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_Lean_PersistentArray_foldlM___redArg(v_inst_956_, v_t_957_, v_f_958_, v_init_959_, v_start_960_);
lean_dec(v_start_960_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM(lean_object* v_00_u03b1_962_, lean_object* v_m_963_, lean_object* v_inst_964_, lean_object* v_00_u03b2_965_, lean_object* v_t_966_, lean_object* v_f_967_, lean_object* v_init_968_, lean_object* v_start_969_){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = l_Lean_PersistentArray_foldlM___redArg(v_inst_964_, v_t_966_, v_f_967_, v_init_968_, v_start_969_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___boxed(lean_object* v_00_u03b1_971_, lean_object* v_m_972_, lean_object* v_inst_973_, lean_object* v_00_u03b2_974_, lean_object* v_t_975_, lean_object* v_f_976_, lean_object* v_init_977_, lean_object* v_start_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l_Lean_PersistentArray_foldlM(v_00_u03b1_971_, v_m_972_, v_inst_973_, v_00_u03b2_974_, v_t_975_, v_f_976_, v_init_977_, v_start_978_);
lean_dec(v_start_978_);
return v_res_979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___redArg(lean_object* v_inst_980_, lean_object* v_f_981_, lean_object* v_x_982_, lean_object* v_x_983_){
_start:
{
if (lean_ptr_tag(v_x_982_) == 0)
{
lean_object* v_toApplicative_984_; lean_object* v_cs_985_; lean_object* v_toPure_986_; lean_object* v___x_987_; lean_object* v___x_988_; uint8_t v___x_989_; 
v_toApplicative_984_ = lean_ctor_get(v_inst_980_, 0);
v_cs_985_ = lean_ctor_get(v_x_982_, 0);
lean_inc_ref(v_cs_985_);
lean_dec_ref_known(v_x_982_, 1);
v_toPure_986_ = lean_ctor_get(v_toApplicative_984_, 1);
v___x_987_ = lean_array_get_size(v_cs_985_);
v___x_988_ = lean_unsigned_to_nat(0u);
v___x_989_ = lean_nat_dec_lt(v___x_988_, v___x_987_);
if (v___x_989_ == 0)
{
lean_object* v___x_990_; 
lean_inc(v_toPure_986_);
lean_dec_ref(v_cs_985_);
lean_dec(v_f_981_);
lean_dec_ref(v_inst_980_);
v___x_990_ = lean_apply_2(v_toPure_986_, lean_box(0), v_x_983_);
return v___x_990_;
}
else
{
lean_object* v___f_991_; size_t v___x_992_; size_t v___x_993_; lean_object* v___x_994_; 
lean_inc_ref(v_inst_980_);
v___f_991_ = lean_alloc_closure((void*)(l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___redArg___lam__0), 4, 2);
lean_closure_set(v___f_991_, 0, v_inst_980_);
lean_closure_set(v___f_991_, 1, v_f_981_);
v___x_992_ = lean_usize_of_nat(v___x_987_);
v___x_993_ = ((size_t)0ULL);
v___x_994_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_980_, v___f_991_, v_cs_985_, v___x_992_, v___x_993_, v_x_983_);
return v___x_994_;
}
}
else
{
lean_object* v_toApplicative_995_; lean_object* v_vs_996_; lean_object* v_toPure_997_; lean_object* v___x_998_; lean_object* v___x_999_; uint8_t v___x_1000_; 
v_toApplicative_995_ = lean_ctor_get(v_inst_980_, 0);
v_vs_996_ = lean_ctor_get(v_x_982_, 0);
lean_inc_ref(v_vs_996_);
lean_dec_ref_known(v_x_982_, 1);
v_toPure_997_ = lean_ctor_get(v_toApplicative_995_, 1);
v___x_998_ = lean_array_get_size(v_vs_996_);
v___x_999_ = lean_unsigned_to_nat(0u);
v___x_1000_ = lean_nat_dec_lt(v___x_999_, v___x_998_);
if (v___x_1000_ == 0)
{
lean_object* v___x_1001_; 
lean_inc(v_toPure_997_);
lean_dec_ref(v_vs_996_);
lean_dec(v_f_981_);
lean_dec_ref(v_inst_980_);
v___x_1001_ = lean_apply_2(v_toPure_997_, lean_box(0), v_x_983_);
return v___x_1001_;
}
else
{
size_t v___x_1002_; size_t v___x_1003_; lean_object* v___x_1004_; 
v___x_1002_ = lean_usize_of_nat(v___x_998_);
v___x_1003_ = ((size_t)0ULL);
v___x_1004_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_980_, v_f_981_, v_vs_996_, v___x_1002_, v___x_1003_, v_x_983_);
return v___x_1004_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___redArg___lam__0(lean_object* v_inst_1005_, lean_object* v_f_1006_, lean_object* v_c_1007_, lean_object* v_b_1008_){
_start:
{
lean_object* v___x_1009_; 
v___x_1009_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___redArg(v_inst_1005_, v_f_1006_, v_c_1007_, v_b_1008_);
return v___x_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux(lean_object* v_00_u03b1_1010_, lean_object* v_m_1011_, lean_object* v_00_u03b2_1012_, lean_object* v_inst_1013_, lean_object* v_f_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_){
_start:
{
lean_object* v___x_1017_; 
v___x_1017_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___redArg(v_inst_1013_, v_f_1014_, v_x_1015_, v_x_1016_);
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___redArg___lam__0(lean_object* v_inst_1018_, lean_object* v_f_1019_, lean_object* v_root_1020_, lean_object* v_____do__lift_1021_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___redArg(v_inst_1018_, v_f_1019_, v_root_1020_, v_____do__lift_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___redArg(lean_object* v_inst_1023_, lean_object* v_t_1024_, lean_object* v_f_1025_, lean_object* v_init_1026_){
_start:
{
lean_object* v_toApplicative_1027_; lean_object* v_toBind_1028_; lean_object* v_root_1029_; lean_object* v_tail_1030_; lean_object* v_toPure_1031_; lean_object* v___f_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; 
v_toApplicative_1027_ = lean_ctor_get(v_inst_1023_, 0);
v_toBind_1028_ = lean_ctor_get(v_inst_1023_, 1);
lean_inc(v_toBind_1028_);
v_root_1029_ = lean_ctor_get(v_t_1024_, 0);
lean_inc_ref(v_root_1029_);
v_tail_1030_ = lean_ctor_get(v_t_1024_, 1);
lean_inc_ref(v_tail_1030_);
lean_dec_ref(v_t_1024_);
v_toPure_1031_ = lean_ctor_get(v_toApplicative_1027_, 1);
lean_inc(v_f_1025_);
lean_inc_ref(v_inst_1023_);
v___f_1032_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_foldrM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1032_, 0, v_inst_1023_);
lean_closure_set(v___f_1032_, 1, v_f_1025_);
lean_closure_set(v___f_1032_, 2, v_root_1029_);
v___x_1033_ = lean_array_get_size(v_tail_1030_);
v___x_1034_ = lean_unsigned_to_nat(0u);
v___x_1035_ = lean_nat_dec_lt(v___x_1034_, v___x_1033_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
lean_inc(v_toPure_1031_);
lean_dec_ref(v_tail_1030_);
lean_dec(v_f_1025_);
lean_dec_ref(v_inst_1023_);
v___x_1036_ = lean_apply_2(v_toPure_1031_, lean_box(0), v_init_1026_);
v___x_1037_ = lean_apply_4(v_toBind_1028_, lean_box(0), lean_box(0), v___x_1036_, v___f_1032_);
return v___x_1037_;
}
else
{
size_t v___x_1038_; size_t v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1038_ = lean_usize_of_nat(v___x_1033_);
v___x_1039_ = ((size_t)0ULL);
v___x_1040_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1023_, v_f_1025_, v_tail_1030_, v___x_1038_, v___x_1039_, v_init_1026_);
v___x_1041_ = lean_apply_4(v_toBind_1028_, lean_box(0), lean_box(0), v___x_1040_, v___f_1032_);
return v___x_1041_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM(lean_object* v_00_u03b1_1042_, lean_object* v_m_1043_, lean_object* v_00_u03b2_1044_, lean_object* v_inst_1045_, lean_object* v_t_1046_, lean_object* v_f_1047_, lean_object* v_init_1048_){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = l_Lean_PersistentArray_foldrM___redArg(v_inst_1045_, v_t_1046_, v_f_1047_, v_init_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__0(lean_object* v_toPure_1050_, lean_object* v_____s_1051_){
_start:
{
lean_object* v_fst_1052_; 
v_fst_1052_ = lean_ctor_get(v_____s_1051_, 0);
if (!lean_is_scalar(v_fst_1052_))
{
lean_object* v_val_1056_; lean_object* v___x_1057_; 
lean_inc_ref(v_fst_1052_);
lean_dec_ref(v_____s_1051_);
v_val_1056_ = lean_ctor_get(v_fst_1052_, 0);
lean_inc(v_val_1056_);
lean_dec_ref_known(v_fst_1052_, 1);
v___x_1057_ = lean_apply_2(v_toPure_1050_, lean_box(0), v_val_1056_);
return v___x_1057_;
}
else
{
lean_object* v_snd_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; 
v_snd_1053_ = lean_ctor_get(v_____s_1051_, 1);
lean_inc(v_snd_1053_);
lean_dec_ref(v_____s_1051_);
v___x_1054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1054_, 0, v_snd_1053_);
v___x_1055_ = lean_apply_2(v_toPure_1050_, lean_box(0), v___x_1054_);
return v___x_1055_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__1(lean_object* v_snd_1058_, lean_object* v_toPure_1059_, lean_object* v___x_1060_, lean_object* v_____do__lift_1061_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1061_) == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
lean_dec(v___x_1060_);
v___x_1062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1062_, 0, v_____do__lift_1061_);
v___x_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
lean_ctor_set(v___x_1063_, 1, v_snd_1058_);
v___x_1064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
v___x_1065_ = lean_apply_2(v_toPure_1059_, lean_box(0), v___x_1064_);
return v___x_1065_;
}
else
{
lean_object* v_a_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1075_; 
lean_dec(v_snd_1058_);
v_a_1066_ = lean_ctor_get(v_____do__lift_1061_, 0);
v_isSharedCheck_1075_ = !lean_is_exclusive(v_____do__lift_1061_);
if (v_isSharedCheck_1075_ == 0)
{
v___x_1068_ = v_____do__lift_1061_;
v_isShared_1069_ = v_isSharedCheck_1075_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_a_1066_);
lean_dec(v_____do__lift_1061_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1075_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v___x_1070_; lean_object* v___x_1072_; 
v___x_1070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1060_);
lean_ctor_set(v___x_1070_, 1, v_a_1066_);
if (v_isShared_1069_ == 0)
{
lean_ctor_set(v___x_1068_, 0, v___x_1070_);
v___x_1072_ = v___x_1068_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v___x_1070_);
v___x_1072_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
lean_object* v___x_1073_; 
v___x_1073_ = lean_apply_2(v_toPure_1059_, lean_box(0), v___x_1072_);
return v___x_1073_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__5(lean_object* v_toPure_1076_, lean_object* v___x_1077_, lean_object* v_f_1078_, lean_object* v_toBind_1079_, lean_object* v_a_1080_, lean_object* v_x_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v_snd_1083_; lean_object* v___f_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v_snd_1083_ = lean_ctor_get(v___y_1082_, 1);
lean_inc_n(v_snd_1083_, 2);
lean_dec_ref(v___y_1082_);
v___f_1084_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forInAux___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1084_, 0, v_snd_1083_);
lean_closure_set(v___f_1084_, 1, v_toPure_1076_);
lean_closure_set(v___f_1084_, 2, v___x_1077_);
v___x_1085_ = lean_apply_2(v_f_1078_, v_a_1080_, v_snd_1083_);
v___x_1086_ = lean_apply_4(v_toBind_1079_, lean_box(0), lean_box(0), v___x_1085_, v___f_1084_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__2___boxed(lean_object* v_toPure_1087_, lean_object* v___x_1088_, lean_object* v_inst_1089_, lean_object* v_f_1090_, lean_object* v_toBind_1091_, lean_object* v_a_1092_, lean_object* v_x_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_Lean_PersistentArray_forInAux___redArg___lam__2(v_toPure_1087_, v___x_1088_, v_inst_1089_, v_f_1090_, v_toBind_1091_, v_a_1092_, v_x_1093_, v___y_1094_);
lean_dec_ref(v_a_1092_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg(lean_object* v_inst_1096_, lean_object* v_f_1097_, lean_object* v_n_1098_, lean_object* v_b_1099_){
_start:
{
if (lean_ptr_tag(v_n_1098_) == 0)
{
lean_object* v_toApplicative_1100_; lean_object* v_toBind_1101_; lean_object* v_toPure_1102_; lean_object* v_cs_1103_; lean_object* v___f_1104_; lean_object* v___x_1105_; lean_object* v___f_1106_; lean_object* v___x_1107_; size_t v_sz_1108_; size_t v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v_toApplicative_1100_ = lean_ctor_get(v_inst_1096_, 0);
v_toBind_1101_ = lean_ctor_get(v_inst_1096_, 1);
lean_inc_n(v_toBind_1101_, 2);
v_toPure_1102_ = lean_ctor_get(v_toApplicative_1100_, 1);
v_cs_1103_ = lean_ctor_get(v_n_1098_, 0);
lean_inc_n(v_toPure_1102_, 2);
v___f_1104_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forInAux___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1104_, 0, v_toPure_1102_);
v___x_1105_ = lean_box(0);
lean_inc_ref(v_inst_1096_);
v___f_1106_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forInAux___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_1106_, 0, v_toPure_1102_);
lean_closure_set(v___f_1106_, 1, v___x_1105_);
lean_closure_set(v___f_1106_, 2, v_inst_1096_);
lean_closure_set(v___f_1106_, 3, v_f_1097_);
lean_closure_set(v___f_1106_, 4, v_toBind_1101_);
v___x_1107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1107_, 0, v___x_1105_);
lean_ctor_set(v___x_1107_, 1, v_b_1099_);
v_sz_1108_ = lean_array_size(v_cs_1103_);
v___x_1109_ = ((size_t)0ULL);
lean_inc_ref(v_cs_1103_);
v___x_1110_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1096_, v_cs_1103_, v___f_1106_, v_sz_1108_, v___x_1109_, v___x_1107_);
v___x_1111_ = lean_apply_4(v_toBind_1101_, lean_box(0), lean_box(0), v___x_1110_, v___f_1104_);
return v___x_1111_;
}
else
{
lean_object* v_toApplicative_1112_; lean_object* v_toBind_1113_; lean_object* v_toPure_1114_; lean_object* v_vs_1115_; lean_object* v___f_1116_; lean_object* v___x_1117_; lean_object* v___f_1118_; lean_object* v___x_1119_; size_t v_sz_1120_; size_t v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v_toApplicative_1112_ = lean_ctor_get(v_inst_1096_, 0);
v_toBind_1113_ = lean_ctor_get(v_inst_1096_, 1);
lean_inc_n(v_toBind_1113_, 2);
v_toPure_1114_ = lean_ctor_get(v_toApplicative_1112_, 1);
v_vs_1115_ = lean_ctor_get(v_n_1098_, 0);
lean_inc_n(v_toPure_1114_, 2);
v___f_1116_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forInAux___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1116_, 0, v_toPure_1114_);
v___x_1117_ = lean_box(0);
v___f_1118_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forInAux___redArg___lam__5), 7, 4);
lean_closure_set(v___f_1118_, 0, v_toPure_1114_);
lean_closure_set(v___f_1118_, 1, v___x_1117_);
lean_closure_set(v___f_1118_, 2, v_f_1097_);
lean_closure_set(v___f_1118_, 3, v_toBind_1113_);
v___x_1119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1117_);
lean_ctor_set(v___x_1119_, 1, v_b_1099_);
v_sz_1120_ = lean_array_size(v_vs_1115_);
v___x_1121_ = ((size_t)0ULL);
lean_inc_ref(v_vs_1115_);
v___x_1122_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1096_, v_vs_1115_, v___f_1118_, v_sz_1120_, v___x_1121_, v___x_1119_);
v___x_1123_ = lean_apply_4(v_toBind_1113_, lean_box(0), lean_box(0), v___x_1122_, v___f_1116_);
return v___x_1123_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___lam__2(lean_object* v_toPure_1124_, lean_object* v___x_1125_, lean_object* v_inst_1126_, lean_object* v_f_1127_, lean_object* v_toBind_1128_, lean_object* v_a_1129_, lean_object* v_x_1130_, lean_object* v___y_1131_){
_start:
{
lean_object* v_snd_1132_; lean_object* v___f_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v_snd_1132_ = lean_ctor_get(v___y_1131_, 1);
lean_inc_n(v_snd_1132_, 2);
lean_dec_ref(v___y_1131_);
v___f_1133_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forInAux___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1133_, 0, v_snd_1132_);
lean_closure_set(v___f_1133_, 1, v_toPure_1124_);
lean_closure_set(v___f_1133_, 2, v___x_1125_);
v___x_1134_ = l_Lean_PersistentArray_forInAux___redArg(v_inst_1126_, v_f_1127_, v_a_1129_, v_snd_1132_);
v___x_1135_ = lean_apply_4(v_toBind_1128_, lean_box(0), lean_box(0), v___x_1134_, v___f_1133_);
return v___x_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___redArg___boxed(lean_object* v_inst_1136_, lean_object* v_f_1137_, lean_object* v_n_1138_, lean_object* v_b_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l_Lean_PersistentArray_forInAux___redArg(v_inst_1136_, v_f_1137_, v_n_1138_, v_b_1139_);
lean_dec_ref(v_n_1138_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux(lean_object* v_00_u03b1_1141_, lean_object* v_00_u03b2_1142_, lean_object* v_m_1143_, lean_object* v_inst_1144_, lean_object* v_inh_1145_, lean_object* v_f_1146_, lean_object* v_n_1147_, lean_object* v_b_1148_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = l_Lean_PersistentArray_forInAux___redArg(v_inst_1144_, v_f_1146_, v_n_1147_, v_b_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___boxed(lean_object* v_00_u03b1_1150_, lean_object* v_00_u03b2_1151_, lean_object* v_m_1152_, lean_object* v_inst_1153_, lean_object* v_inh_1154_, lean_object* v_f_1155_, lean_object* v_n_1156_, lean_object* v_b_1157_){
_start:
{
lean_object* v_res_1158_; 
v_res_1158_ = l_Lean_PersistentArray_forInAux(v_00_u03b1_1150_, v_00_u03b2_1151_, v_m_1152_, v_inst_1153_, v_inh_1154_, v_f_1155_, v_n_1156_, v_b_1157_);
lean_dec_ref(v_n_1156_);
lean_dec(v_inh_1154_);
return v_res_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___lam__0(lean_object* v_toPure_1159_, lean_object* v_____s_1160_){
_start:
{
lean_object* v_fst_1161_; 
v_fst_1161_ = lean_ctor_get(v_____s_1160_, 0);
if (!lean_is_scalar(v_fst_1161_))
{
lean_object* v_val_1164_; lean_object* v___x_1165_; 
lean_inc_ref(v_fst_1161_);
lean_dec_ref(v_____s_1160_);
v_val_1164_ = lean_ctor_get(v_fst_1161_, 0);
lean_inc(v_val_1164_);
lean_dec_ref_known(v_fst_1161_, 1);
v___x_1165_ = lean_apply_2(v_toPure_1159_, lean_box(0), v_val_1164_);
return v___x_1165_;
}
else
{
lean_object* v_snd_1162_; lean_object* v___x_1163_; 
v_snd_1162_ = lean_ctor_get(v_____s_1160_, 1);
lean_inc(v_snd_1162_);
lean_dec_ref(v_____s_1160_);
v___x_1163_ = lean_apply_2(v_toPure_1159_, lean_box(0), v_snd_1162_);
return v___x_1163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___lam__1(lean_object* v_snd_1166_, lean_object* v_toPure_1167_, lean_object* v___x_1168_, lean_object* v_____do__lift_1169_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1169_) == 0)
{
lean_object* v_a_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1180_; 
lean_dec(v___x_1168_);
v_a_1170_ = lean_ctor_get(v_____do__lift_1169_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_____do__lift_1169_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1172_ = v_____do__lift_1169_;
v_isShared_1173_ = v_isSharedCheck_1180_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_a_1170_);
lean_dec(v_____do__lift_1169_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1180_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1177_; 
v___x_1174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1174_, 0, v_a_1170_);
v___x_1175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
lean_ctor_set(v___x_1175_, 1, v_snd_1166_);
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 0, v___x_1175_);
v___x_1177_ = v___x_1172_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1175_);
v___x_1177_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_apply_2(v_toPure_1167_, lean_box(0), v___x_1177_);
return v___x_1178_;
}
}
}
else
{
lean_object* v_a_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1190_; 
lean_dec(v_snd_1166_);
v_a_1181_ = lean_ctor_get(v_____do__lift_1169_, 0);
v_isSharedCheck_1190_ = !lean_is_exclusive(v_____do__lift_1169_);
if (v_isSharedCheck_1190_ == 0)
{
v___x_1183_ = v_____do__lift_1169_;
v_isShared_1184_ = v_isSharedCheck_1190_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_a_1181_);
lean_dec(v_____do__lift_1169_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1190_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___x_1185_; lean_object* v___x_1187_; 
v___x_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1168_);
lean_ctor_set(v___x_1185_, 1, v_a_1181_);
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 0, v___x_1185_);
v___x_1187_ = v___x_1183_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v___x_1185_);
v___x_1187_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
lean_object* v___x_1188_; 
v___x_1188_ = lean_apply_2(v_toPure_1167_, lean_box(0), v___x_1187_);
return v___x_1188_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___lam__2(lean_object* v_toPure_1191_, lean_object* v___x_1192_, lean_object* v_f_1193_, lean_object* v_toBind_1194_, lean_object* v_a_1195_, lean_object* v_x_1196_, lean_object* v___y_1197_){
_start:
{
lean_object* v_snd_1198_; lean_object* v___f_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; 
v_snd_1198_ = lean_ctor_get(v___y_1197_, 1);
lean_inc_n(v_snd_1198_, 2);
lean_dec_ref(v___y_1197_);
v___f_1199_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forIn___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1199_, 0, v_snd_1198_);
lean_closure_set(v___f_1199_, 1, v_toPure_1191_);
lean_closure_set(v___f_1199_, 2, v___x_1192_);
v___x_1200_ = lean_apply_2(v_f_1193_, v_a_1195_, v_snd_1198_);
v___x_1201_ = lean_apply_4(v_toBind_1194_, lean_box(0), lean_box(0), v___x_1200_, v___f_1199_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___lam__3(lean_object* v_toPure_1202_, lean_object* v_f_1203_, lean_object* v_toBind_1204_, lean_object* v_tail_1205_, lean_object* v_inst_1206_, lean_object* v___f_1207_, lean_object* v_____do__lift_1208_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1208_) == 0)
{
lean_object* v_a_1209_; lean_object* v___x_1210_; 
lean_dec(v___f_1207_);
lean_dec_ref(v_inst_1206_);
lean_dec_ref(v_tail_1205_);
lean_dec(v_toBind_1204_);
lean_dec(v_f_1203_);
v_a_1209_ = lean_ctor_get(v_____do__lift_1208_, 0);
lean_inc(v_a_1209_);
lean_dec_ref_known(v_____do__lift_1208_, 1);
v___x_1210_ = lean_apply_2(v_toPure_1202_, lean_box(0), v_a_1209_);
return v___x_1210_;
}
else
{
lean_object* v_a_1211_; lean_object* v___x_1212_; lean_object* v___f_1213_; lean_object* v___x_1214_; size_t v_sz_1215_; size_t v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v_a_1211_ = lean_ctor_get(v_____do__lift_1208_, 0);
lean_inc(v_a_1211_);
lean_dec_ref_known(v_____do__lift_1208_, 1);
v___x_1212_ = lean_box(0);
lean_inc(v_toBind_1204_);
v___f_1213_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forIn___redArg___lam__2), 7, 4);
lean_closure_set(v___f_1213_, 0, v_toPure_1202_);
lean_closure_set(v___f_1213_, 1, v___x_1212_);
lean_closure_set(v___f_1213_, 2, v_f_1203_);
lean_closure_set(v___f_1213_, 3, v_toBind_1204_);
v___x_1214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1212_);
lean_ctor_set(v___x_1214_, 1, v_a_1211_);
v_sz_1215_ = lean_array_size(v_tail_1205_);
v___x_1216_ = ((size_t)0ULL);
v___x_1217_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1206_, v_tail_1205_, v___f_1213_, v_sz_1215_, v___x_1216_, v___x_1214_);
v___x_1218_ = lean_apply_4(v_toBind_1204_, lean_box(0), lean_box(0), v___x_1217_, v___f_1207_);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg(lean_object* v_inst_1219_, lean_object* v_t_1220_, lean_object* v_init_1221_, lean_object* v_f_1222_){
_start:
{
lean_object* v_toApplicative_1223_; lean_object* v_toBind_1224_; lean_object* v_root_1225_; lean_object* v_tail_1226_; lean_object* v_toPure_1227_; lean_object* v___x_1228_; lean_object* v___f_1229_; lean_object* v___f_1230_; lean_object* v___x_1231_; 
v_toApplicative_1223_ = lean_ctor_get(v_inst_1219_, 0);
v_toBind_1224_ = lean_ctor_get(v_inst_1219_, 1);
lean_inc_n(v_toBind_1224_, 2);
v_root_1225_ = lean_ctor_get(v_t_1220_, 0);
v_tail_1226_ = lean_ctor_get(v_t_1220_, 1);
v_toPure_1227_ = lean_ctor_get(v_toApplicative_1223_, 1);
lean_inc_n(v_toPure_1227_, 2);
lean_inc(v_f_1222_);
lean_inc_ref(v_inst_1219_);
v___x_1228_ = l_Lean_PersistentArray_forInAux___redArg(v_inst_1219_, v_f_1222_, v_root_1225_, v_init_1221_);
v___f_1229_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1229_, 0, v_toPure_1227_);
lean_inc_ref(v_tail_1226_);
v___f_1230_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forIn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_1230_, 0, v_toPure_1227_);
lean_closure_set(v___f_1230_, 1, v_f_1222_);
lean_closure_set(v___f_1230_, 2, v_toBind_1224_);
lean_closure_set(v___f_1230_, 3, v_tail_1226_);
lean_closure_set(v___f_1230_, 4, v_inst_1219_);
lean_closure_set(v___f_1230_, 5, v___f_1229_);
v___x_1231_ = lean_apply_4(v_toBind_1224_, lean_box(0), lean_box(0), v___x_1228_, v___f_1230_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___redArg___boxed(lean_object* v_inst_1232_, lean_object* v_t_1233_, lean_object* v_init_1234_, lean_object* v_f_1235_){
_start:
{
lean_object* v_res_1236_; 
v_res_1236_ = l_Lean_PersistentArray_forIn___redArg(v_inst_1232_, v_t_1233_, v_init_1234_, v_f_1235_);
lean_dec_ref(v_t_1233_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn(lean_object* v_00_u03b1_1237_, lean_object* v_m_1238_, lean_object* v_inst_1239_, lean_object* v_00_u03b2_1240_, lean_object* v_t_1241_, lean_object* v_init_1242_, lean_object* v_f_1243_){
_start:
{
lean_object* v___x_1244_; 
v___x_1244_ = l_Lean_PersistentArray_forIn___redArg(v_inst_1239_, v_t_1241_, v_init_1242_, v_f_1243_);
return v___x_1244_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___boxed(lean_object* v_00_u03b1_1245_, lean_object* v_m_1246_, lean_object* v_inst_1247_, lean_object* v_00_u03b2_1248_, lean_object* v_t_1249_, lean_object* v_init_1250_, lean_object* v_f_1251_){
_start:
{
lean_object* v_res_1252_; 
v_res_1252_ = l_Lean_PersistentArray_forIn(v_00_u03b1_1245_, v_m_1246_, v_inst_1247_, v_00_u03b2_1248_, v_t_1249_, v_init_1250_, v_f_1251_);
lean_dec_ref(v_t_1249_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instForInOfMonad___redArg(lean_object* v_inst_1253_){
_start:
{
lean_object* v___x_1254_; 
v___x_1254_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forIn___boxed), 7, 3);
lean_closure_set(v___x_1254_, 0, lean_box(0));
lean_closure_set(v___x_1254_, 1, lean_box(0));
lean_closure_set(v___x_1254_, 2, v_inst_1253_);
return v___x_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instForInOfMonad(lean_object* v_00_u03b1_1255_, lean_object* v_m_1256_, lean_object* v_inst_1257_){
_start:
{
lean_object* v___x_1258_; 
v___x_1258_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forIn___boxed), 7, 3);
lean_closure_set(v___x_1258_, 0, lean_box(0));
lean_closure_set(v___x_1258_, 1, lean_box(0));
lean_closure_set(v___x_1258_, 2, v_inst_1257_);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__0(lean_object* v_toPure_1259_, lean_object* v_____s_1260_){
_start:
{
lean_object* v_fst_1261_; 
v_fst_1261_ = lean_ctor_get(v_____s_1260_, 0);
lean_inc(v_fst_1261_);
lean_dec_ref(v_____s_1260_);
if (!lean_is_scalar(v_fst_1261_))
{
lean_object* v_val_1264_; lean_object* v___x_1265_; 
v_val_1264_ = lean_ctor_get(v_fst_1261_, 0);
lean_inc(v_val_1264_);
lean_dec_ref_known(v_fst_1261_, 1);
v___x_1265_ = lean_apply_2(v_toPure_1259_, lean_box(0), v_val_1264_);
return v___x_1265_;
}
else
{
lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1262_ = lean_box(0);
v___x_1263_ = lean_apply_2(v_toPure_1259_, lean_box(0), v___x_1262_);
return v___x_1263_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__1(lean_object* v___x_1266_, lean_object* v_toPure_1267_, lean_object* v___x_1268_, lean_object* v_____do__lift_1269_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1269_))
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
lean_dec_ref(v___x_1266_);
v___x_1272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1272_, 0, v_____do__lift_1269_);
v___x_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1272_);
lean_ctor_set(v___x_1273_, 1, v___x_1268_);
v___x_1274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
v___x_1275_ = lean_apply_2(v_toPure_1267_, lean_box(0), v___x_1274_);
return v___x_1275_;
}
else
{
lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1266_);
v___x_1271_ = lean_apply_2(v_toPure_1267_, lean_box(0), v___x_1270_);
return v___x_1271_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__5(lean_object* v_f_1276_, lean_object* v_toBind_1277_, lean_object* v___f_1278_, lean_object* v_a_1279_, lean_object* v_x_1280_, lean_object* v___y_1281_){
_start:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = lean_apply_1(v_f_1276_, v_a_1279_);
v___x_1283_ = lean_apply_4(v_toBind_1277_, lean_box(0), lean_box(0), v___x_1282_, v___f_1278_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__5___boxed(lean_object* v_f_1284_, lean_object* v_toBind_1285_, lean_object* v___f_1286_, lean_object* v_a_1287_, lean_object* v_x_1288_, lean_object* v___y_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Lean_PersistentArray_findSomeMAux___redArg___lam__5(v_f_1284_, v_toBind_1285_, v___f_1286_, v_a_1287_, v_x_1288_, v___y_1289_);
lean_dec_ref(v___y_1289_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__2___boxed(lean_object* v_inst_1294_, lean_object* v_f_1295_, lean_object* v_toBind_1296_, lean_object* v___f_1297_, lean_object* v_a_1298_, lean_object* v_x_1299_, lean_object* v___y_1300_){
_start:
{
lean_object* v_res_1301_; 
v_res_1301_ = l_Lean_PersistentArray_findSomeMAux___redArg___lam__2(v_inst_1294_, v_f_1295_, v_toBind_1296_, v___f_1297_, v_a_1298_, v_x_1299_, v___y_1300_);
lean_dec_ref(v___y_1300_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg(lean_object* v_inst_1302_, lean_object* v_f_1303_, lean_object* v_x_1304_){
_start:
{
if (lean_ptr_tag(v_x_1304_) == 0)
{
lean_object* v_toApplicative_1305_; lean_object* v_cs_1306_; lean_object* v_toBind_1307_; lean_object* v_toPure_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___f_1311_; lean_object* v___f_1312_; lean_object* v___f_1313_; size_t v_sz_1314_; size_t v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; 
v_toApplicative_1305_ = lean_ctor_get(v_inst_1302_, 0);
v_cs_1306_ = lean_ctor_get(v_x_1304_, 0);
lean_inc_ref(v_cs_1306_);
lean_dec_ref_known(v_x_1304_, 1);
v_toBind_1307_ = lean_ctor_get(v_inst_1302_, 1);
lean_inc_n(v_toBind_1307_, 2);
v_toPure_1308_ = lean_ctor_get(v_toApplicative_1305_, 1);
v___x_1309_ = lean_box(0);
v___x_1310_ = ((lean_object*)(l_Lean_PersistentArray_findSomeMAux___redArg___closed__0));
lean_inc_n(v_toPure_1308_, 2);
v___f_1311_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeMAux___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1311_, 0, v_toPure_1308_);
v___f_1312_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeMAux___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1312_, 0, v___x_1310_);
lean_closure_set(v___f_1312_, 1, v_toPure_1308_);
lean_closure_set(v___f_1312_, 2, v___x_1309_);
lean_inc_ref(v_inst_1302_);
v___f_1313_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeMAux___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1313_, 0, v_inst_1302_);
lean_closure_set(v___f_1313_, 1, v_f_1303_);
lean_closure_set(v___f_1313_, 2, v_toBind_1307_);
lean_closure_set(v___f_1313_, 3, v___f_1312_);
v_sz_1314_ = lean_array_size(v_cs_1306_);
v___x_1315_ = ((size_t)0ULL);
v___x_1316_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1302_, v_cs_1306_, v___f_1313_, v_sz_1314_, v___x_1315_, v___x_1310_);
v___x_1317_ = lean_apply_4(v_toBind_1307_, lean_box(0), lean_box(0), v___x_1316_, v___f_1311_);
return v___x_1317_;
}
else
{
lean_object* v_toApplicative_1318_; lean_object* v_vs_1319_; lean_object* v_toBind_1320_; lean_object* v_toPure_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___f_1324_; lean_object* v___f_1325_; lean_object* v___f_1326_; size_t v_sz_1327_; size_t v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v_toApplicative_1318_ = lean_ctor_get(v_inst_1302_, 0);
v_vs_1319_ = lean_ctor_get(v_x_1304_, 0);
lean_inc_ref(v_vs_1319_);
lean_dec_ref_known(v_x_1304_, 1);
v_toBind_1320_ = lean_ctor_get(v_inst_1302_, 1);
lean_inc_n(v_toBind_1320_, 2);
v_toPure_1321_ = lean_ctor_get(v_toApplicative_1318_, 1);
v___x_1322_ = lean_box(0);
v___x_1323_ = ((lean_object*)(l_Lean_PersistentArray_findSomeMAux___redArg___closed__0));
lean_inc_n(v_toPure_1321_, 2);
v___f_1324_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeMAux___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1324_, 0, v_toPure_1321_);
v___f_1325_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeMAux___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1325_, 0, v___x_1323_);
lean_closure_set(v___f_1325_, 1, v_toPure_1321_);
lean_closure_set(v___f_1325_, 2, v___x_1322_);
v___f_1326_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeMAux___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_1326_, 0, v_f_1303_);
lean_closure_set(v___f_1326_, 1, v_toBind_1320_);
lean_closure_set(v___f_1326_, 2, v___f_1325_);
v_sz_1327_ = lean_array_size(v_vs_1319_);
v___x_1328_ = ((size_t)0ULL);
v___x_1329_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1302_, v_vs_1319_, v___f_1326_, v_sz_1327_, v___x_1328_, v___x_1323_);
v___x_1330_ = lean_apply_4(v_toBind_1320_, lean_box(0), lean_box(0), v___x_1329_, v___f_1324_);
return v___x_1330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___redArg___lam__2(lean_object* v_inst_1331_, lean_object* v_f_1332_, lean_object* v_toBind_1333_, lean_object* v___f_1334_, lean_object* v_a_1335_, lean_object* v_x_1336_, lean_object* v___y_1337_){
_start:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1338_ = l_Lean_PersistentArray_findSomeMAux___redArg(v_inst_1331_, v_f_1332_, v_a_1335_);
v___x_1339_ = lean_apply_4(v_toBind_1333_, lean_box(0), lean_box(0), v___x_1338_, v___f_1334_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux(lean_object* v_00_u03b1_1340_, lean_object* v_m_1341_, lean_object* v_inst_1342_, lean_object* v_00_u03b2_1343_, lean_object* v_f_1344_, lean_object* v_x_1345_){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = l_Lean_PersistentArray_findSomeMAux___redArg(v_inst_1342_, v_f_1344_, v_x_1345_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__0(lean_object* v_toPure_1347_, lean_object* v_____do__lift_1348_, lean_object* v_____s_1349_){
_start:
{
lean_object* v_fst_1350_; 
v_fst_1350_ = lean_ctor_get(v_____s_1349_, 0);
lean_inc(v_fst_1350_);
lean_dec_ref(v_____s_1349_);
if (!lean_is_scalar(v_fst_1350_))
{
lean_object* v_val_1352_; lean_object* v___x_1353_; 
lean_dec(v_____do__lift_1348_);
v_val_1352_ = lean_ctor_get(v_fst_1350_, 0);
lean_inc(v_val_1352_);
lean_dec_ref_known(v_fst_1350_, 1);
v___x_1353_ = lean_apply_2(v_toPure_1347_, lean_box(0), v_val_1352_);
return v___x_1353_;
}
else
{
lean_object* v___x_1351_; 
v___x_1351_ = lean_apply_2(v_toPure_1347_, lean_box(0), v_____do__lift_1348_);
return v___x_1351_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__1(lean_object* v___x_1354_, lean_object* v_toPure_1355_, lean_object* v___x_1356_, lean_object* v_____do__lift_1357_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1357_))
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
lean_dec_ref(v___x_1354_);
v___x_1360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1360_, 0, v_____do__lift_1357_);
v___x_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1360_);
lean_ctor_set(v___x_1361_, 1, v___x_1356_);
v___x_1362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1362_, 0, v___x_1361_);
v___x_1363_ = lean_apply_2(v_toPure_1355_, lean_box(0), v___x_1362_);
return v___x_1363_;
}
else
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1354_);
v___x_1359_ = lean_apply_2(v_toPure_1355_, lean_box(0), v___x_1358_);
return v___x_1359_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__2(lean_object* v_f_1364_, lean_object* v_toBind_1365_, lean_object* v___f_1366_, lean_object* v_a_1367_, lean_object* v_x_1368_, lean_object* v___y_1369_){
_start:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1370_ = lean_apply_1(v_f_1364_, v_a_1367_);
v___x_1371_ = lean_apply_4(v_toBind_1365_, lean_box(0), lean_box(0), v___x_1370_, v___f_1366_);
return v___x_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__2___boxed(lean_object* v_f_1372_, lean_object* v_toBind_1373_, lean_object* v___f_1374_, lean_object* v_a_1375_, lean_object* v_x_1376_, lean_object* v___y_1377_){
_start:
{
lean_object* v_res_1378_; 
v_res_1378_ = l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__2(v_f_1372_, v_toBind_1373_, v___f_1374_, v_a_1375_, v_x_1376_, v___y_1377_);
lean_dec_ref(v___y_1377_);
return v_res_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__3(lean_object* v_toPure_1379_, lean_object* v_f_1380_, lean_object* v_toBind_1381_, lean_object* v_tail_1382_, lean_object* v_inst_1383_, lean_object* v_____do__lift_1384_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1384_))
{
lean_object* v___x_1394_; 
lean_dec_ref(v_inst_1383_);
lean_dec_ref(v_tail_1382_);
lean_dec(v_toBind_1381_);
lean_dec(v_f_1380_);
v___x_1394_ = lean_apply_2(v_toPure_1379_, lean_box(0), v_____do__lift_1384_);
return v___x_1394_;
}
else
{
lean_object* v___f_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___f_1388_; lean_object* v___f_1389_; size_t v_sz_1390_; size_t v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
lean_inc(v_toPure_1379_);
v___f_1385_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1385_, 0, v_toPure_1379_);
lean_closure_set(v___f_1385_, 1, v_____do__lift_1384_);
v___x_1386_ = lean_box(0);
v___x_1387_ = ((lean_object*)(l_Lean_PersistentArray_findSomeMAux___redArg___closed__0));
v___f_1388_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1388_, 0, v___x_1387_);
lean_closure_set(v___f_1388_, 1, v_toPure_1379_);
lean_closure_set(v___f_1388_, 2, v___x_1386_);
lean_inc(v_toBind_1381_);
v___f_1389_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__2___boxed), 6, 3);
lean_closure_set(v___f_1389_, 0, v_f_1380_);
lean_closure_set(v___f_1389_, 1, v_toBind_1381_);
lean_closure_set(v___f_1389_, 2, v___f_1388_);
v_sz_1390_ = lean_array_size(v_tail_1382_);
v___x_1391_ = ((size_t)0ULL);
v___x_1392_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1383_, v_tail_1382_, v___f_1389_, v_sz_1390_, v___x_1391_, v___x_1387_);
v___x_1393_ = lean_apply_4(v_toBind_1381_, lean_box(0), lean_box(0), v___x_1392_, v___f_1385_);
return v___x_1393_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg(lean_object* v_inst_1395_, lean_object* v_t_1396_, lean_object* v_f_1397_){
_start:
{
lean_object* v_toApplicative_1398_; lean_object* v_toBind_1399_; lean_object* v_root_1400_; lean_object* v_tail_1401_; lean_object* v_toPure_1402_; lean_object* v___x_1403_; lean_object* v___f_1404_; lean_object* v___x_1405_; 
v_toApplicative_1398_ = lean_ctor_get(v_inst_1395_, 0);
v_toBind_1399_ = lean_ctor_get(v_inst_1395_, 1);
lean_inc_n(v_toBind_1399_, 2);
v_root_1400_ = lean_ctor_get(v_t_1396_, 0);
lean_inc_ref(v_root_1400_);
v_tail_1401_ = lean_ctor_get(v_t_1396_, 1);
lean_inc_ref(v_tail_1401_);
lean_dec_ref(v_t_1396_);
v_toPure_1402_ = lean_ctor_get(v_toApplicative_1398_, 1);
lean_inc(v_toPure_1402_);
lean_inc(v_f_1397_);
lean_inc_ref(v_inst_1395_);
v___x_1403_ = l_Lean_PersistentArray_findSomeMAux___redArg(v_inst_1395_, v_f_1397_, v_root_1400_);
v___f_1404_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeM_x3f___redArg___lam__3), 6, 5);
lean_closure_set(v___f_1404_, 0, v_toPure_1402_);
lean_closure_set(v___f_1404_, 1, v_f_1397_);
lean_closure_set(v___f_1404_, 2, v_toBind_1399_);
lean_closure_set(v___f_1404_, 3, v_tail_1401_);
lean_closure_set(v___f_1404_, 4, v_inst_1395_);
v___x_1405_ = lean_apply_4(v_toBind_1399_, lean_box(0), lean_box(0), v___x_1403_, v___f_1404_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f(lean_object* v_00_u03b1_1406_, lean_object* v_m_1407_, lean_object* v_inst_1408_, lean_object* v_00_u03b2_1409_, lean_object* v_t_1410_, lean_object* v_f_1411_){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v_inst_1408_, v_t_1410_, v_f_1411_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___redArg(lean_object* v_inst_1413_, lean_object* v_f_1414_, lean_object* v_x_1415_){
_start:
{
if (lean_ptr_tag(v_x_1415_) == 0)
{
lean_object* v_cs_1416_; lean_object* v___f_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v_cs_1416_ = lean_ctor_get(v_x_1415_, 0);
lean_inc_ref(v_cs_1416_);
lean_dec_ref_known(v_x_1415_, 1);
lean_inc_ref(v_inst_1413_);
v___f_1417_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeRevMAux___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1417_, 0, v_inst_1413_);
lean_closure_set(v___f_1417_, 1, v_f_1414_);
v___x_1418_ = lean_array_get_size(v_cs_1416_);
v___x_1419_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_1413_, v___f_1417_, v_cs_1416_, v___x_1418_, lean_box(0));
return v___x_1419_;
}
else
{
lean_object* v_vs_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v_vs_1420_ = lean_ctor_get(v_x_1415_, 0);
lean_inc_ref(v_vs_1420_);
lean_dec_ref_known(v_x_1415_, 1);
v___x_1421_ = lean_array_get_size(v_vs_1420_);
v___x_1422_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_1413_, v_f_1414_, v_vs_1420_, v___x_1421_, lean_box(0));
return v___x_1422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___redArg___lam__0(lean_object* v_inst_1423_, lean_object* v_f_1424_, lean_object* v_c_1425_){
_start:
{
lean_object* v___x_1426_; 
v___x_1426_ = l_Lean_PersistentArray_findSomeRevMAux___redArg(v_inst_1423_, v_f_1424_, v_c_1425_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux(lean_object* v_00_u03b1_1427_, lean_object* v_m_1428_, lean_object* v_inst_1429_, lean_object* v_00_u03b2_1430_, lean_object* v_f_1431_, lean_object* v_x_1432_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Lean_PersistentArray_findSomeRevMAux___redArg(v_inst_1429_, v_f_1431_, v_x_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___redArg___lam__0(lean_object* v_inst_1434_, lean_object* v_f_1435_, lean_object* v_root_1436_, lean_object* v_toPure_1437_, lean_object* v_____do__lift_1438_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1438_))
{
lean_object* v___x_1440_; 
lean_dec_ref(v_root_1436_);
lean_dec(v_f_1435_);
lean_dec_ref(v_inst_1434_);
v___x_1440_ = lean_apply_2(v_toPure_1437_, lean_box(0), v_____do__lift_1438_);
return v___x_1440_;
}
else
{
lean_object* v___x_1439_; 
lean_dec(v_toPure_1437_);
v___x_1439_ = l_Lean_PersistentArray_findSomeRevMAux___redArg(v_inst_1434_, v_f_1435_, v_root_1436_);
return v___x_1439_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___redArg(lean_object* v_inst_1441_, lean_object* v_t_1442_, lean_object* v_f_1443_){
_start:
{
lean_object* v_toApplicative_1444_; lean_object* v_toBind_1445_; lean_object* v_root_1446_; lean_object* v_tail_1447_; lean_object* v_toPure_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___f_1451_; lean_object* v___x_1452_; 
v_toApplicative_1444_ = lean_ctor_get(v_inst_1441_, 0);
v_toBind_1445_ = lean_ctor_get(v_inst_1441_, 1);
lean_inc(v_toBind_1445_);
v_root_1446_ = lean_ctor_get(v_t_1442_, 0);
lean_inc_ref(v_root_1446_);
v_tail_1447_ = lean_ctor_get(v_t_1442_, 1);
lean_inc_ref(v_tail_1447_);
lean_dec_ref(v_t_1442_);
v_toPure_1448_ = lean_ctor_get(v_toApplicative_1444_, 1);
lean_inc(v_toPure_1448_);
v___x_1449_ = lean_array_get_size(v_tail_1447_);
lean_inc(v_f_1443_);
lean_inc_ref(v_inst_1441_);
v___x_1450_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_box(0), lean_box(0), lean_box(0), v_inst_1441_, v_f_1443_, v_tail_1447_, v___x_1449_, lean_box(0));
v___f_1451_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSomeRevM_x3f___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1451_, 0, v_inst_1441_);
lean_closure_set(v___f_1451_, 1, v_f_1443_);
lean_closure_set(v___f_1451_, 2, v_root_1446_);
lean_closure_set(v___f_1451_, 3, v_toPure_1448_);
v___x_1452_ = lean_apply_4(v_toBind_1445_, lean_box(0), lean_box(0), v___x_1450_, v___f_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f(lean_object* v_00_u03b1_1453_, lean_object* v_m_1454_, lean_object* v_inst_1455_, lean_object* v_00_u03b2_1456_, lean_object* v_t_1457_, lean_object* v_f_1458_){
_start:
{
lean_object* v___x_1459_; 
v___x_1459_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v_inst_1455_, v_t_1457_, v_f_1458_);
return v___x_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___redArg___lam__1(lean_object* v_f_1460_, lean_object* v_x_1461_, lean_object* v___y_1462_){
_start:
{
lean_object* v___x_1463_; 
v___x_1463_ = lean_apply_1(v_f_1460_, v___y_1462_);
return v___x_1463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___redArg(lean_object* v_inst_1464_, lean_object* v_f_1465_, lean_object* v_x_1466_){
_start:
{
if (lean_ptr_tag(v_x_1466_) == 0)
{
lean_object* v_toApplicative_1467_; lean_object* v_cs_1468_; lean_object* v_toPure_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
v_toApplicative_1467_ = lean_ctor_get(v_inst_1464_, 0);
v_cs_1468_ = lean_ctor_get(v_x_1466_, 0);
lean_inc_ref(v_cs_1468_);
lean_dec_ref_known(v_x_1466_, 1);
v_toPure_1469_ = lean_ctor_get(v_toApplicative_1467_, 1);
v___x_1470_ = lean_unsigned_to_nat(0u);
v___x_1471_ = lean_array_get_size(v_cs_1468_);
v___x_1472_ = lean_box(0);
v___x_1473_ = lean_nat_dec_lt(v___x_1470_, v___x_1471_);
if (v___x_1473_ == 0)
{
lean_object* v___x_1474_; 
lean_inc(v_toPure_1469_);
lean_dec_ref(v_cs_1468_);
lean_dec(v_f_1465_);
lean_dec_ref(v_inst_1464_);
v___x_1474_ = lean_apply_2(v_toPure_1469_, lean_box(0), v___x_1472_);
return v___x_1474_;
}
else
{
lean_object* v___f_1475_; size_t v___x_1476_; size_t v___x_1477_; lean_object* v___x_1478_; 
lean_inc_ref(v_inst_1464_);
v___f_1475_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forMAux___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1475_, 0, v_inst_1464_);
lean_closure_set(v___f_1475_, 1, v_f_1465_);
v___x_1476_ = ((size_t)0ULL);
v___x_1477_ = lean_usize_of_nat(v___x_1471_);
v___x_1478_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1464_, v___f_1475_, v_cs_1468_, v___x_1476_, v___x_1477_, v___x_1472_);
return v___x_1478_;
}
}
else
{
lean_object* v_toApplicative_1479_; lean_object* v_vs_1480_; lean_object* v_toPure_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; uint8_t v___x_1485_; 
v_toApplicative_1479_ = lean_ctor_get(v_inst_1464_, 0);
v_vs_1480_ = lean_ctor_get(v_x_1466_, 0);
lean_inc_ref(v_vs_1480_);
lean_dec_ref_known(v_x_1466_, 1);
v_toPure_1481_ = lean_ctor_get(v_toApplicative_1479_, 1);
v___x_1482_ = lean_unsigned_to_nat(0u);
v___x_1483_ = lean_array_get_size(v_vs_1480_);
v___x_1484_ = lean_box(0);
v___x_1485_ = lean_nat_dec_lt(v___x_1482_, v___x_1483_);
if (v___x_1485_ == 0)
{
lean_object* v___x_1486_; 
lean_inc(v_toPure_1481_);
lean_dec_ref(v_vs_1480_);
lean_dec(v_f_1465_);
lean_dec_ref(v_inst_1464_);
v___x_1486_ = lean_apply_2(v_toPure_1481_, lean_box(0), v___x_1484_);
return v___x_1486_;
}
else
{
lean_object* v___f_1487_; size_t v___x_1488_; size_t v___x_1489_; lean_object* v___x_1490_; 
v___f_1487_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forMAux___redArg___lam__1), 3, 1);
lean_closure_set(v___f_1487_, 0, v_f_1465_);
v___x_1488_ = ((size_t)0ULL);
v___x_1489_ = lean_usize_of_nat(v___x_1483_);
v___x_1490_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1464_, v___f_1487_, v_vs_1480_, v___x_1488_, v___x_1489_, v___x_1484_);
return v___x_1490_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___redArg___lam__0(lean_object* v_inst_1491_, lean_object* v_f_1492_, lean_object* v_x_1493_, lean_object* v___y_1494_){
_start:
{
lean_object* v___x_1495_; 
v___x_1495_ = l_Lean_PersistentArray_forMAux___redArg(v_inst_1491_, v_f_1492_, v___y_1494_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux(lean_object* v_00_u03b1_1496_, lean_object* v_m_1497_, lean_object* v_inst_1498_, lean_object* v_f_1499_, lean_object* v_x_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_Lean_PersistentArray_forMAux___redArg(v_inst_1498_, v_f_1499_, v_x_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___redArg___lam__0(lean_object* v_f_1502_, lean_object* v_x_1503_, lean_object* v___y_1504_){
_start:
{
lean_object* v___x_1505_; 
v___x_1505_ = lean_apply_1(v_f_1502_, v___y_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___redArg___lam__1(lean_object* v_tail_1506_, lean_object* v_toPure_1507_, lean_object* v_inst_1508_, lean_object* v___f_1509_, lean_object* v_x_1510_){
_start:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1511_ = lean_unsigned_to_nat(0u);
v___x_1512_ = lean_array_get_size(v_tail_1506_);
v___x_1513_ = lean_box(0);
v___x_1514_ = lean_nat_dec_lt(v___x_1511_, v___x_1512_);
if (v___x_1514_ == 0)
{
lean_object* v___x_1515_; 
lean_dec(v___f_1509_);
lean_dec_ref(v_inst_1508_);
lean_dec_ref(v_tail_1506_);
v___x_1515_ = lean_apply_2(v_toPure_1507_, lean_box(0), v___x_1513_);
return v___x_1515_;
}
else
{
size_t v___x_1516_; size_t v___x_1517_; lean_object* v___x_1518_; 
lean_dec(v_toPure_1507_);
v___x_1516_ = ((size_t)0ULL);
v___x_1517_ = lean_usize_of_nat(v___x_1512_);
v___x_1518_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1508_, v___f_1509_, v_tail_1506_, v___x_1516_, v___x_1517_, v___x_1513_);
return v___x_1518_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___redArg(lean_object* v_inst_1519_, lean_object* v_t_1520_, lean_object* v_f_1521_){
_start:
{
lean_object* v_toApplicative_1522_; lean_object* v_toPure_1523_; lean_object* v_toSeqRight_1524_; lean_object* v_root_1525_; lean_object* v_tail_1526_; lean_object* v___f_1527_; lean_object* v___f_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; 
v_toApplicative_1522_ = lean_ctor_get(v_inst_1519_, 0);
v_toPure_1523_ = lean_ctor_get(v_toApplicative_1522_, 1);
v_toSeqRight_1524_ = lean_ctor_get(v_toApplicative_1522_, 4);
lean_inc(v_toSeqRight_1524_);
v_root_1525_ = lean_ctor_get(v_t_1520_, 0);
lean_inc_ref(v_root_1525_);
v_tail_1526_ = lean_ctor_get(v_t_1520_, 1);
lean_inc_ref(v_tail_1526_);
lean_dec_ref(v_t_1520_);
lean_inc(v_f_1521_);
v___f_1527_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forMFrom0___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1527_, 0, v_f_1521_);
lean_inc_ref(v_inst_1519_);
lean_inc(v_toPure_1523_);
v___f_1528_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forMFrom0___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1528_, 0, v_tail_1526_);
lean_closure_set(v___f_1528_, 1, v_toPure_1523_);
lean_closure_set(v___f_1528_, 2, v_inst_1519_);
lean_closure_set(v___f_1528_, 3, v___f_1527_);
v___x_1529_ = l_Lean_PersistentArray_forMAux___redArg(v_inst_1519_, v_f_1521_, v_root_1525_);
v___x_1530_ = lean_apply_4(v_toSeqRight_1524_, lean_box(0), lean_box(0), v___x_1529_, v___f_1528_);
return v___x_1530_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0(lean_object* v_00_u03b1_1531_, lean_object* v_m_1532_, lean_object* v_inst_1533_, lean_object* v_t_1534_, lean_object* v_f_1535_){
_start:
{
lean_object* v___x_1536_; 
v___x_1536_ = l_Lean_PersistentArray_forMFrom0___redArg(v_inst_1533_, v_t_1534_, v_f_1535_);
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg___lam__1(lean_object* v_toApplicative_1537_, lean_object* v_j_1538_, lean_object* v_cs_1539_, lean_object* v_inst_1540_, lean_object* v___f_1541_, lean_object* v_____r_1542_){
_start:
{
lean_object* v_toPure_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; uint8_t v___x_1548_; 
v_toPure_1543_ = lean_ctor_get(v_toApplicative_1537_, 1);
lean_inc(v_toPure_1543_);
lean_dec_ref(v_toApplicative_1537_);
v___x_1544_ = lean_unsigned_to_nat(1u);
v___x_1545_ = lean_nat_add(v_j_1538_, v___x_1544_);
v___x_1546_ = lean_array_get_size(v_cs_1539_);
v___x_1547_ = lean_box(0);
v___x_1548_ = lean_nat_dec_lt(v___x_1545_, v___x_1546_);
if (v___x_1548_ == 0)
{
lean_object* v___x_1549_; 
lean_dec(v___x_1545_);
lean_dec(v___f_1541_);
lean_dec_ref(v_inst_1540_);
lean_dec_ref(v_cs_1539_);
v___x_1549_ = lean_apply_2(v_toPure_1543_, lean_box(0), v___x_1547_);
return v___x_1549_;
}
else
{
size_t v___x_1550_; size_t v___x_1551_; lean_object* v___x_1552_; 
lean_dec(v_toPure_1543_);
v___x_1550_ = lean_usize_of_nat(v___x_1545_);
lean_dec(v___x_1545_);
v___x_1551_ = lean_usize_of_nat(v___x_1546_);
v___x_1552_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1540_, v___f_1541_, v_cs_1539_, v___x_1550_, v___x_1551_, v___x_1547_);
return v___x_1552_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg___lam__1___boxed(lean_object* v_toApplicative_1553_, lean_object* v_j_1554_, lean_object* v_cs_1555_, lean_object* v_inst_1556_, lean_object* v___f_1557_, lean_object* v_____r_1558_){
_start:
{
lean_object* v_res_1559_; 
v_res_1559_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg___lam__1(v_toApplicative_1553_, v_j_1554_, v_cs_1555_, v_inst_1556_, v___f_1557_, v_____r_1558_);
lean_dec(v_j_1554_);
return v_res_1559_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg(lean_object* v_inst_1560_, lean_object* v_f_1561_, lean_object* v_x_1562_, size_t v_x_1563_, size_t v_x_1564_){
_start:
{
if (lean_ptr_tag(v_x_1562_) == 0)
{
lean_object* v_toApplicative_1565_; lean_object* v_toBind_1566_; lean_object* v_cs_1567_; lean_object* v___f_1568_; lean_object* v___x_1569_; size_t v___x_1570_; lean_object* v_j_1571_; lean_object* v___f_1572_; lean_object* v___x_1573_; size_t v___x_1574_; size_t v___x_1575_; size_t v___x_1576_; size_t v___x_1577_; size_t v___x_1578_; size_t v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
v_toApplicative_1565_ = lean_ctor_get(v_inst_1560_, 0);
v_toBind_1566_ = lean_ctor_get(v_inst_1560_, 1);
lean_inc(v_toBind_1566_);
v_cs_1567_ = lean_ctor_get(v_x_1562_, 0);
lean_inc_ref_n(v_cs_1567_, 2);
lean_dec_ref_known(v_x_1562_, 1);
lean_inc(v_f_1561_);
lean_inc_ref_n(v_inst_1560_, 2);
v___f_1568_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forMAux___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1568_, 0, v_inst_1560_);
lean_closure_set(v___f_1568_, 1, v_f_1561_);
v___x_1569_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_1570_ = lean_usize_shift_right(v_x_1563_, v_x_1564_);
v_j_1571_ = lean_usize_to_nat(v___x_1570_);
lean_inc(v_j_1571_);
lean_inc_ref(v_toApplicative_1565_);
v___f_1572_ = lean_alloc_closure((void*)(l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1572_, 0, v_toApplicative_1565_);
lean_closure_set(v___f_1572_, 1, v_j_1571_);
lean_closure_set(v___f_1572_, 2, v_cs_1567_);
lean_closure_set(v___f_1572_, 3, v_inst_1560_);
lean_closure_set(v___f_1572_, 4, v___f_1568_);
v___x_1573_ = lean_array_get(v___x_1569_, v_cs_1567_, v_j_1571_);
lean_dec(v_j_1571_);
lean_dec_ref(v_cs_1567_);
v___x_1574_ = ((size_t)1ULL);
v___x_1575_ = lean_usize_shift_left(v___x_1574_, v_x_1564_);
v___x_1576_ = lean_usize_sub(v___x_1575_, v___x_1574_);
v___x_1577_ = lean_usize_land(v_x_1563_, v___x_1576_);
v___x_1578_ = ((size_t)5ULL);
v___x_1579_ = lean_usize_sub(v_x_1564_, v___x_1578_);
v___x_1580_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg(v_inst_1560_, v_f_1561_, v___x_1573_, v___x_1577_, v___x_1579_);
v___x_1581_ = lean_apply_4(v_toBind_1566_, lean_box(0), lean_box(0), v___x_1580_, v___f_1572_);
return v___x_1581_;
}
else
{
lean_object* v_toApplicative_1582_; lean_object* v_vs_1583_; lean_object* v_toPure_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; uint8_t v___x_1588_; 
v_toApplicative_1582_ = lean_ctor_get(v_inst_1560_, 0);
v_vs_1583_ = lean_ctor_get(v_x_1562_, 0);
lean_inc_ref(v_vs_1583_);
lean_dec_ref_known(v_x_1562_, 1);
v_toPure_1584_ = lean_ctor_get(v_toApplicative_1582_, 1);
v___x_1585_ = lean_usize_to_nat(v_x_1563_);
v___x_1586_ = lean_array_get_size(v_vs_1583_);
v___x_1587_ = lean_box(0);
v___x_1588_ = lean_nat_dec_lt(v___x_1585_, v___x_1586_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; 
lean_inc(v_toPure_1584_);
lean_dec(v___x_1585_);
lean_dec_ref(v_vs_1583_);
lean_dec(v_f_1561_);
lean_dec_ref(v_inst_1560_);
v___x_1589_ = lean_apply_2(v_toPure_1584_, lean_box(0), v___x_1587_);
return v___x_1589_;
}
else
{
lean_object* v___f_1590_; size_t v___x_1591_; size_t v___x_1592_; lean_object* v___x_1593_; 
v___f_1590_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forMAux___redArg___lam__1), 3, 1);
lean_closure_set(v___f_1590_, 0, v_f_1561_);
v___x_1591_ = lean_usize_of_nat(v___x_1585_);
lean_dec(v___x_1585_);
v___x_1592_ = lean_usize_of_nat(v___x_1586_);
v___x_1593_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1560_, v___f_1590_, v_vs_1583_, v___x_1591_, v___x_1592_, v___x_1587_);
return v___x_1593_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg___boxed(lean_object* v_inst_1594_, lean_object* v_f_1595_, lean_object* v_x_1596_, lean_object* v_x_1597_, lean_object* v_x_1598_){
_start:
{
size_t v_x_249__boxed_1599_; size_t v_x_250__boxed_1600_; lean_object* v_res_1601_; 
v_x_249__boxed_1599_ = lean_unbox_usize(v_x_1597_);
lean_dec(v_x_1597_);
v_x_250__boxed_1600_ = lean_unbox_usize(v_x_1598_);
lean_dec(v_x_1598_);
v_res_1601_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg(v_inst_1594_, v_f_1595_, v_x_1596_, v_x_249__boxed_1599_, v_x_250__boxed_1600_);
return v_res_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux(lean_object* v_00_u03b1_1602_, lean_object* v_m_1603_, lean_object* v_inst_1604_, lean_object* v_f_1605_, lean_object* v_x_1606_, size_t v_x_1607_, size_t v_x_1608_){
_start:
{
lean_object* v___x_1609_; 
v___x_1609_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg(v_inst_1604_, v_f_1605_, v_x_1606_, v_x_1607_, v_x_1608_);
return v___x_1609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___boxed(lean_object* v_00_u03b1_1610_, lean_object* v_m_1611_, lean_object* v_inst_1612_, lean_object* v_f_1613_, lean_object* v_x_1614_, lean_object* v_x_1615_, lean_object* v_x_1616_){
_start:
{
size_t v_x_309__boxed_1617_; size_t v_x_310__boxed_1618_; lean_object* v_res_1619_; 
v_x_309__boxed_1617_ = lean_unbox_usize(v_x_1615_);
lean_dec(v_x_1615_);
v_x_310__boxed_1618_ = lean_unbox_usize(v_x_1616_);
lean_dec(v_x_1616_);
v_res_1619_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux(v_00_u03b1_1610_, v_m_1611_, v_inst_1612_, v_f_1613_, v_x_1614_, v_x_309__boxed_1617_, v_x_310__boxed_1618_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___redArg___lam__1(lean_object* v_toApplicative_1620_, lean_object* v_tail_1621_, lean_object* v___x_1622_, lean_object* v_inst_1623_, lean_object* v___f_1624_, lean_object* v_____r_1625_){
_start:
{
lean_object* v_toPure_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; uint8_t v___x_1629_; 
v_toPure_1626_ = lean_ctor_get(v_toApplicative_1620_, 1);
lean_inc(v_toPure_1626_);
lean_dec_ref(v_toApplicative_1620_);
v___x_1627_ = lean_array_get_size(v_tail_1621_);
v___x_1628_ = lean_box(0);
v___x_1629_ = lean_nat_dec_lt(v___x_1622_, v___x_1627_);
if (v___x_1629_ == 0)
{
lean_object* v___x_1630_; 
lean_dec(v___f_1624_);
lean_dec_ref(v_inst_1623_);
lean_dec_ref(v_tail_1621_);
v___x_1630_ = lean_apply_2(v_toPure_1626_, lean_box(0), v___x_1628_);
return v___x_1630_;
}
else
{
size_t v___x_1631_; size_t v___x_1632_; lean_object* v___x_1633_; 
lean_dec(v_toPure_1626_);
v___x_1631_ = ((size_t)0ULL);
v___x_1632_ = lean_usize_of_nat(v___x_1627_);
v___x_1633_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1623_, v___f_1624_, v_tail_1621_, v___x_1631_, v___x_1632_, v___x_1628_);
return v___x_1633_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___redArg___lam__1___boxed(lean_object* v_toApplicative_1634_, lean_object* v_tail_1635_, lean_object* v___x_1636_, lean_object* v_inst_1637_, lean_object* v___f_1638_, lean_object* v_____r_1639_){
_start:
{
lean_object* v_res_1640_; 
v_res_1640_ = l_Lean_PersistentArray_forM___redArg___lam__1(v_toApplicative_1634_, v_tail_1635_, v___x_1636_, v_inst_1637_, v___f_1638_, v_____r_1639_);
lean_dec(v___x_1636_);
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___redArg(lean_object* v_inst_1641_, lean_object* v_t_1642_, lean_object* v_f_1643_, lean_object* v_start_1644_){
_start:
{
lean_object* v_toApplicative_1645_; lean_object* v_toBind_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v_toApplicative_1645_ = lean_ctor_get(v_inst_1641_, 0);
v_toBind_1646_ = lean_ctor_get(v_inst_1641_, 1);
v___x_1647_ = lean_unsigned_to_nat(0u);
v___x_1648_ = lean_nat_dec_eq(v_start_1644_, v___x_1647_);
if (v___x_1648_ == 0)
{
lean_object* v_root_1649_; lean_object* v_tail_1650_; size_t v_shift_1651_; lean_object* v_tailOff_1652_; uint8_t v___x_1653_; 
v_root_1649_ = lean_ctor_get(v_t_1642_, 0);
lean_inc_ref(v_root_1649_);
v_tail_1650_ = lean_ctor_get(v_t_1642_, 1);
lean_inc_ref(v_tail_1650_);
v_shift_1651_ = lean_ctor_get_usize(v_t_1642_, 4);
v_tailOff_1652_ = lean_ctor_get(v_t_1642_, 3);
lean_inc(v_tailOff_1652_);
lean_dec_ref(v_t_1642_);
v___x_1653_ = lean_nat_dec_le(v_tailOff_1652_, v_start_1644_);
if (v___x_1653_ == 0)
{
lean_object* v___f_1654_; lean_object* v___f_1655_; size_t v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
lean_inc(v_toBind_1646_);
lean_dec(v_tailOff_1652_);
lean_inc(v_f_1643_);
v___f_1654_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forMFrom0___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1654_, 0, v_f_1643_);
lean_inc_ref(v_inst_1641_);
lean_inc_ref(v_toApplicative_1645_);
v___f_1655_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forM___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1655_, 0, v_toApplicative_1645_);
lean_closure_set(v___f_1655_, 1, v_tail_1650_);
lean_closure_set(v___f_1655_, 2, v___x_1647_);
lean_closure_set(v___f_1655_, 3, v_inst_1641_);
lean_closure_set(v___f_1655_, 4, v___f_1654_);
v___x_1656_ = lean_usize_of_nat(v_start_1644_);
v___x_1657_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___redArg(v_inst_1641_, v_f_1643_, v_root_1649_, v___x_1656_, v_shift_1651_);
v___x_1658_ = lean_apply_4(v_toBind_1646_, lean_box(0), lean_box(0), v___x_1657_, v___f_1655_);
return v___x_1658_;
}
else
{
lean_object* v_toPure_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; uint8_t v___x_1663_; 
lean_dec_ref(v_root_1649_);
v_toPure_1659_ = lean_ctor_get(v_toApplicative_1645_, 1);
v___x_1660_ = lean_nat_sub(v_start_1644_, v_tailOff_1652_);
lean_dec(v_tailOff_1652_);
v___x_1661_ = lean_array_get_size(v_tail_1650_);
v___x_1662_ = lean_box(0);
v___x_1663_ = lean_nat_dec_lt(v___x_1660_, v___x_1661_);
if (v___x_1663_ == 0)
{
lean_object* v___x_1664_; 
lean_inc(v_toPure_1659_);
lean_dec(v___x_1660_);
lean_dec_ref(v_tail_1650_);
lean_dec(v_f_1643_);
lean_dec_ref(v_inst_1641_);
v___x_1664_ = lean_apply_2(v_toPure_1659_, lean_box(0), v___x_1662_);
return v___x_1664_;
}
else
{
lean_object* v___f_1665_; size_t v___x_1666_; size_t v___x_1667_; lean_object* v___x_1668_; 
v___f_1665_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_forMFrom0___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1665_, 0, v_f_1643_);
v___x_1666_ = lean_usize_of_nat(v___x_1660_);
lean_dec(v___x_1660_);
v___x_1667_ = lean_usize_of_nat(v___x_1661_);
v___x_1668_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_1641_, v___f_1665_, v_tail_1650_, v___x_1666_, v___x_1667_, v___x_1662_);
return v___x_1668_;
}
}
}
else
{
lean_object* v___x_1669_; 
v___x_1669_ = l_Lean_PersistentArray_forMFrom0___redArg(v_inst_1641_, v_t_1642_, v_f_1643_);
return v___x_1669_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___redArg___boxed(lean_object* v_inst_1670_, lean_object* v_t_1671_, lean_object* v_f_1672_, lean_object* v_start_1673_){
_start:
{
lean_object* v_res_1674_; 
v_res_1674_ = l_Lean_PersistentArray_forM___redArg(v_inst_1670_, v_t_1671_, v_f_1672_, v_start_1673_);
lean_dec(v_start_1673_);
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM(lean_object* v_00_u03b1_1675_, lean_object* v_m_1676_, lean_object* v_inst_1677_, lean_object* v_t_1678_, lean_object* v_f_1679_, lean_object* v_start_1680_){
_start:
{
lean_object* v___x_1681_; 
v___x_1681_ = l_Lean_PersistentArray_forM___redArg(v_inst_1677_, v_t_1678_, v_f_1679_, v_start_1680_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___boxed(lean_object* v_00_u03b1_1682_, lean_object* v_m_1683_, lean_object* v_inst_1684_, lean_object* v_t_1685_, lean_object* v_f_1686_, lean_object* v_start_1687_){
_start:
{
lean_object* v_res_1688_; 
v_res_1688_ = l_Lean_PersistentArray_forM(v_00_u03b1_1682_, v_m_1683_, v_inst_1684_, v_t_1685_, v_f_1686_, v_start_1687_);
lean_dec(v_start_1687_);
return v_res_1688_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl___redArg___lam__0(lean_object* v_f_1689_, lean_object* v_x1_1690_, lean_object* v_x2_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = lean_apply_2(v_f_1689_, v_x1_1690_, v_x2_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl___redArg(lean_object* v_t_1712_, lean_object* v_f_1713_, lean_object* v_init_1714_, lean_object* v_start_1715_){
_start:
{
lean_object* v___f_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___f_1716_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1716_, 0, v_f_1713_);
v___x_1717_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_1718_ = l_Lean_PersistentArray_foldlM___redArg(v___x_1717_, v_t_1712_, v___f_1716_, v_init_1714_, v_start_1715_);
return v___x_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl___redArg___boxed(lean_object* v_t_1719_, lean_object* v_f_1720_, lean_object* v_init_1721_, lean_object* v_start_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l_Lean_PersistentArray_foldl___redArg(v_t_1719_, v_f_1720_, v_init_1721_, v_start_1722_);
lean_dec(v_start_1722_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl(lean_object* v_00_u03b1_1724_, lean_object* v_00_u03b2_1725_, lean_object* v_t_1726_, lean_object* v_f_1727_, lean_object* v_init_1728_, lean_object* v_start_1729_){
_start:
{
lean_object* v___f_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
v___f_1730_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1730_, 0, v_f_1727_);
v___x_1731_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_1732_ = l_Lean_PersistentArray_foldlM___redArg(v___x_1731_, v_t_1726_, v___f_1730_, v_init_1728_, v_start_1729_);
return v___x_1732_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldl___boxed(lean_object* v_00_u03b1_1733_, lean_object* v_00_u03b2_1734_, lean_object* v_t_1735_, lean_object* v_f_1736_, lean_object* v_init_1737_, lean_object* v_start_1738_){
_start:
{
lean_object* v_res_1739_; 
v_res_1739_ = l_Lean_PersistentArray_foldl(v_00_u03b1_1733_, v_00_u03b2_1734_, v_t_1735_, v_f_1736_, v_init_1737_, v_start_1738_);
lean_dec(v_start_1738_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldr___redArg(lean_object* v_t_1740_, lean_object* v_f_1741_, lean_object* v_init_1742_){
_start:
{
lean_object* v___f_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___f_1743_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1743_, 0, v_f_1741_);
v___x_1744_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_1745_ = l_Lean_PersistentArray_foldrM___redArg(v___x_1744_, v_t_1740_, v___f_1743_, v_init_1742_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldr(lean_object* v_00_u03b1_1746_, lean_object* v_00_u03b2_1747_, lean_object* v_t_1748_, lean_object* v_f_1749_, lean_object* v_init_1750_){
_start:
{
lean_object* v___f_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; 
v___f_1751_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1751_, 0, v_f_1749_);
v___x_1752_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_1753_ = l_Lean_PersistentArray_foldrM___redArg(v___x_1752_, v_t_1748_, v___f_1751_, v_init_1750_);
return v___x_1753_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_filter___redArg___lam__0(lean_object* v_p_1754_, lean_object* v_x1_1755_, lean_object* v_x2_1756_){
_start:
{
lean_object* v___x_1757_; uint8_t v___x_1758_; 
lean_inc(v_x2_1756_);
v___x_1757_ = lean_apply_1(v_p_1754_, v_x2_1756_);
v___x_1758_ = lean_unbox(v___x_1757_);
if (v___x_1758_ == 0)
{
lean_dec(v_x2_1756_);
return v_x1_1755_;
}
else
{
lean_object* v___x_1759_; 
v___x_1759_ = l_Lean_PersistentArray_push___redArg(v_x1_1755_, v_x2_1756_);
return v___x_1759_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_filter___redArg(lean_object* v_as_1760_, lean_object* v_p_1761_){
_start:
{
lean_object* v___f_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___f_1762_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1762_, 0, v_p_1761_);
v___x_1763_ = lean_unsigned_to_nat(32u);
v___x_1764_ = lean_mk_empty_array_with_capacity(v___x_1763_);
lean_dec_ref(v___x_1764_);
v___x_1765_ = lean_unsigned_to_nat(0u);
v___x_1766_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___redArg___closed__1, &l_Lean_instInhabitedPersistentArray_default___redArg___closed__1_once, _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__1);
v___x_1767_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_1768_ = l_Lean_PersistentArray_foldlM___redArg(v___x_1767_, v_as_1760_, v___f_1762_, v___x_1766_, v___x_1765_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_filter(lean_object* v_00_u03b1_1769_, lean_object* v_as_1770_, lean_object* v_p_1771_){
_start:
{
lean_object* v___f_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
v___f_1772_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1772_, 0, v_p_1771_);
v___x_1773_ = lean_unsigned_to_nat(32u);
v___x_1774_ = lean_mk_empty_array_with_capacity(v___x_1773_);
lean_dec_ref(v___x_1774_);
v___x_1775_ = lean_unsigned_to_nat(0u);
v___x_1776_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___redArg___closed__1, &l_Lean_instInhabitedPersistentArray_default___redArg___closed__1_once, _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__1);
v___x_1777_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_1778_ = l_Lean_PersistentArray_foldlM___redArg(v___x_1777_, v_as_1770_, v___f_1772_, v___x_1776_, v___x_1775_);
return v___x_1778_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(lean_object* v_as_1779_, size_t v_i_1780_, size_t v_stop_1781_, lean_object* v_b_1782_){
_start:
{
uint8_t v___x_1783_; 
v___x_1783_ = lean_usize_dec_eq(v_i_1780_, v_stop_1781_);
if (v___x_1783_ == 0)
{
lean_object* v___x_1784_; lean_object* v___x_1785_; size_t v___x_1786_; size_t v___x_1787_; 
v___x_1784_ = lean_array_uget_borrowed(v_as_1779_, v_i_1780_);
lean_inc(v___x_1784_);
v___x_1785_ = lean_array_push(v_b_1782_, v___x_1784_);
v___x_1786_ = ((size_t)1ULL);
v___x_1787_ = lean_usize_add(v_i_1780_, v___x_1786_);
v_i_1780_ = v___x_1787_;
v_b_1782_ = v___x_1785_;
goto _start;
}
else
{
return v_b_1782_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg___boxed(lean_object* v_as_1789_, lean_object* v_i_1790_, lean_object* v_stop_1791_, lean_object* v_b_1792_){
_start:
{
size_t v_i_boxed_1793_; size_t v_stop_boxed_1794_; lean_object* v_res_1795_; 
v_i_boxed_1793_ = lean_unbox_usize(v_i_1790_);
lean_dec(v_i_1790_);
v_stop_boxed_1794_ = lean_unbox_usize(v_stop_1791_);
lean_dec(v_stop_1791_);
v_res_1795_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_as_1789_, v_i_boxed_1793_, v_stop_boxed_1794_, v_b_1792_);
lean_dec_ref(v_as_1789_);
return v_res_1795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(lean_object* v_x_1796_, lean_object* v_x_1797_){
_start:
{
if (lean_ptr_tag(v_x_1796_) == 0)
{
lean_object* v_cs_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; uint8_t v___x_1801_; 
v_cs_1798_ = lean_ctor_get(v_x_1796_, 0);
v___x_1799_ = lean_unsigned_to_nat(0u);
v___x_1800_ = lean_array_get_size(v_cs_1798_);
v___x_1801_ = lean_nat_dec_lt(v___x_1799_, v___x_1800_);
if (v___x_1801_ == 0)
{
return v_x_1797_;
}
else
{
size_t v___x_1802_; size_t v___x_1803_; lean_object* v___x_1804_; 
v___x_1802_ = ((size_t)0ULL);
v___x_1803_ = lean_usize_of_nat(v___x_1800_);
v___x_1804_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(v_cs_1798_, v___x_1802_, v___x_1803_, v_x_1797_);
return v___x_1804_;
}
}
else
{
lean_object* v_vs_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; uint8_t v___x_1808_; 
v_vs_1805_ = lean_ctor_get(v_x_1796_, 0);
v___x_1806_ = lean_unsigned_to_nat(0u);
v___x_1807_ = lean_array_get_size(v_vs_1805_);
v___x_1808_ = lean_nat_dec_lt(v___x_1806_, v___x_1807_);
if (v___x_1808_ == 0)
{
return v_x_1797_;
}
else
{
size_t v___x_1809_; size_t v___x_1810_; lean_object* v___x_1811_; 
v___x_1809_ = ((size_t)0ULL);
v___x_1810_ = lean_usize_of_nat(v___x_1807_);
v___x_1811_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_vs_1805_, v___x_1809_, v___x_1810_, v_x_1797_);
return v___x_1811_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_as_1812_, size_t v_i_1813_, size_t v_stop_1814_, lean_object* v_b_1815_){
_start:
{
uint8_t v___x_1816_; 
v___x_1816_ = lean_usize_dec_eq(v_i_1813_, v_stop_1814_);
if (v___x_1816_ == 0)
{
lean_object* v___x_1817_; lean_object* v___x_1818_; size_t v___x_1819_; size_t v___x_1820_; 
v___x_1817_ = lean_array_uget_borrowed(v_as_1812_, v_i_1813_);
v___x_1818_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(v___x_1817_, v_b_1815_);
v___x_1819_ = ((size_t)1ULL);
v___x_1820_ = lean_usize_add(v_i_1813_, v___x_1819_);
v_i_1813_ = v___x_1820_;
v_b_1815_ = v___x_1818_;
goto _start;
}
else
{
return v_b_1815_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_as_1822_, lean_object* v_i_1823_, lean_object* v_stop_1824_, lean_object* v_b_1825_){
_start:
{
size_t v_i_boxed_1826_; size_t v_stop_boxed_1827_; lean_object* v_res_1828_; 
v_i_boxed_1826_ = lean_unbox_usize(v_i_1823_);
lean_dec(v_i_1823_);
v_stop_boxed_1827_ = lean_unbox_usize(v_stop_1824_);
lean_dec(v_stop_1824_);
v_res_1828_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(v_as_1822_, v_i_boxed_1826_, v_stop_boxed_1827_, v_b_1825_);
lean_dec_ref(v_as_1822_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg___boxed(lean_object* v_x_1829_, lean_object* v_x_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(v_x_1829_, v_x_1830_);
lean_dec_ref(v_x_1829_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(lean_object* v_x_1832_, size_t v_x_1833_, size_t v_x_1834_, lean_object* v_x_1835_){
_start:
{
if (lean_ptr_tag(v_x_1832_) == 0)
{
lean_object* v_cs_1836_; lean_object* v___x_1837_; size_t v___x_1838_; lean_object* v_j_1839_; lean_object* v___x_1840_; size_t v___x_1841_; size_t v___x_1842_; size_t v___x_1843_; size_t v___x_1844_; size_t v___x_1845_; size_t v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; uint8_t v___x_1851_; 
v_cs_1836_ = lean_ctor_get(v_x_1832_, 0);
v___x_1837_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_1838_ = lean_usize_shift_right(v_x_1833_, v_x_1834_);
v_j_1839_ = lean_usize_to_nat(v___x_1838_);
v___x_1840_ = lean_array_get_borrowed(v___x_1837_, v_cs_1836_, v_j_1839_);
v___x_1841_ = ((size_t)1ULL);
v___x_1842_ = lean_usize_shift_left(v___x_1841_, v_x_1834_);
v___x_1843_ = lean_usize_sub(v___x_1842_, v___x_1841_);
v___x_1844_ = lean_usize_land(v_x_1833_, v___x_1843_);
v___x_1845_ = ((size_t)5ULL);
v___x_1846_ = lean_usize_sub(v_x_1834_, v___x_1845_);
v___x_1847_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(v___x_1840_, v___x_1844_, v___x_1846_, v_x_1835_);
v___x_1848_ = lean_unsigned_to_nat(1u);
v___x_1849_ = lean_nat_add(v_j_1839_, v___x_1848_);
lean_dec(v_j_1839_);
v___x_1850_ = lean_array_get_size(v_cs_1836_);
v___x_1851_ = lean_nat_dec_lt(v___x_1849_, v___x_1850_);
if (v___x_1851_ == 0)
{
lean_dec(v___x_1849_);
return v___x_1847_;
}
else
{
size_t v___x_1852_; size_t v___x_1853_; lean_object* v___x_1854_; 
v___x_1852_ = lean_usize_of_nat(v___x_1849_);
lean_dec(v___x_1849_);
v___x_1853_ = lean_usize_of_nat(v___x_1850_);
v___x_1854_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(v_cs_1836_, v___x_1852_, v___x_1853_, v___x_1847_);
return v___x_1854_;
}
}
else
{
lean_object* v_vs_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; uint8_t v___x_1858_; 
v_vs_1855_ = lean_ctor_get(v_x_1832_, 0);
v___x_1856_ = lean_usize_to_nat(v_x_1833_);
v___x_1857_ = lean_array_get_size(v_vs_1855_);
v___x_1858_ = lean_nat_dec_lt(v___x_1856_, v___x_1857_);
if (v___x_1858_ == 0)
{
lean_dec(v___x_1856_);
return v_x_1835_;
}
else
{
size_t v___x_1859_; size_t v___x_1860_; lean_object* v___x_1861_; 
v___x_1859_ = lean_usize_of_nat(v___x_1856_);
lean_dec(v___x_1856_);
v___x_1860_ = lean_usize_of_nat(v___x_1857_);
v___x_1861_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_vs_1855_, v___x_1859_, v___x_1860_, v_x_1835_);
return v___x_1861_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg___boxed(lean_object* v_x_1862_, lean_object* v_x_1863_, lean_object* v_x_1864_, lean_object* v_x_1865_){
_start:
{
size_t v_x_675__boxed_1866_; size_t v_x_676__boxed_1867_; lean_object* v_res_1868_; 
v_x_675__boxed_1866_ = lean_unbox_usize(v_x_1863_);
lean_dec(v_x_1863_);
v_x_676__boxed_1867_ = lean_unbox_usize(v_x_1864_);
lean_dec(v_x_1864_);
v_res_1868_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(v_x_1862_, v_x_675__boxed_1866_, v_x_676__boxed_1867_, v_x_1865_);
lean_dec_ref(v_x_1862_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(lean_object* v_t_1869_, lean_object* v_init_1870_, lean_object* v_start_1871_){
_start:
{
lean_object* v___x_1872_; uint8_t v___x_1873_; 
v___x_1872_ = lean_unsigned_to_nat(0u);
v___x_1873_ = lean_nat_dec_eq(v_start_1871_, v___x_1872_);
if (v___x_1873_ == 0)
{
lean_object* v_root_1874_; lean_object* v_tail_1875_; size_t v_shift_1876_; lean_object* v_tailOff_1877_; uint8_t v___x_1878_; 
v_root_1874_ = lean_ctor_get(v_t_1869_, 0);
v_tail_1875_ = lean_ctor_get(v_t_1869_, 1);
v_shift_1876_ = lean_ctor_get_usize(v_t_1869_, 4);
v_tailOff_1877_ = lean_ctor_get(v_t_1869_, 3);
v___x_1878_ = lean_nat_dec_le(v_tailOff_1877_, v_start_1871_);
if (v___x_1878_ == 0)
{
size_t v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; uint8_t v___x_1882_; 
v___x_1879_ = lean_usize_of_nat(v_start_1871_);
v___x_1880_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(v_root_1874_, v___x_1879_, v_shift_1876_, v_init_1870_);
v___x_1881_ = lean_array_get_size(v_tail_1875_);
v___x_1882_ = lean_nat_dec_lt(v___x_1872_, v___x_1881_);
if (v___x_1882_ == 0)
{
return v___x_1880_;
}
else
{
size_t v___x_1883_; size_t v___x_1884_; lean_object* v___x_1885_; 
v___x_1883_ = ((size_t)0ULL);
v___x_1884_ = lean_usize_of_nat(v___x_1881_);
v___x_1885_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_tail_1875_, v___x_1883_, v___x_1884_, v___x_1880_);
return v___x_1885_;
}
}
else
{
lean_object* v___x_1886_; lean_object* v___x_1887_; uint8_t v___x_1888_; 
v___x_1886_ = lean_nat_sub(v_start_1871_, v_tailOff_1877_);
v___x_1887_ = lean_array_get_size(v_tail_1875_);
v___x_1888_ = lean_nat_dec_lt(v___x_1886_, v___x_1887_);
if (v___x_1888_ == 0)
{
lean_dec(v___x_1886_);
return v_init_1870_;
}
else
{
size_t v___x_1889_; size_t v___x_1890_; lean_object* v___x_1891_; 
v___x_1889_ = lean_usize_of_nat(v___x_1886_);
lean_dec(v___x_1886_);
v___x_1890_ = lean_usize_of_nat(v___x_1887_);
v___x_1891_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_tail_1875_, v___x_1889_, v___x_1890_, v_init_1870_);
return v___x_1891_;
}
}
}
else
{
lean_object* v_root_1892_; lean_object* v_tail_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; uint8_t v___x_1896_; 
v_root_1892_ = lean_ctor_get(v_t_1869_, 0);
v_tail_1893_ = lean_ctor_get(v_t_1869_, 1);
v___x_1894_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(v_root_1892_, v_init_1870_);
v___x_1895_ = lean_array_get_size(v_tail_1893_);
v___x_1896_ = lean_nat_dec_lt(v___x_1872_, v___x_1895_);
if (v___x_1896_ == 0)
{
return v___x_1894_;
}
else
{
size_t v___x_1897_; size_t v___x_1898_; lean_object* v___x_1899_; 
v___x_1897_ = ((size_t)0ULL);
v___x_1898_ = lean_usize_of_nat(v___x_1895_);
v___x_1899_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_tail_1893_, v___x_1897_, v___x_1898_, v___x_1894_);
return v___x_1899_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg___boxed(lean_object* v_t_1900_, lean_object* v_init_1901_, lean_object* v_start_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(v_t_1900_, v_init_1901_, v_start_1902_);
lean_dec(v_start_1902_);
lean_dec_ref(v_t_1900_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object* v_t_1904_){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1905_ = lean_unsigned_to_nat(0u);
v___x_1906_ = ((lean_object*)(l_Lean_PersistentArray_mkNewTail___redArg___closed__0));
v___x_1907_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(v_t_1904_, v___x_1906_, v___x_1905_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___redArg___boxed(lean_object* v_t_1908_){
_start:
{
lean_object* v_res_1909_; 
v_res_1909_ = l_Lean_PersistentArray_toArray___redArg(v_t_1908_);
lean_dec_ref(v_t_1908_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray(lean_object* v_00_u03b1_1910_, lean_object* v_t_1911_){
_start:
{
lean_object* v___x_1912_; 
v___x_1912_ = l_Lean_PersistentArray_toArray___redArg(v_t_1911_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___boxed(lean_object* v_00_u03b1_1913_, lean_object* v_t_1914_){
_start:
{
lean_object* v_res_1915_; 
v_res_1915_ = l_Lean_PersistentArray_toArray(v_00_u03b1_1913_, v_t_1914_);
lean_dec_ref(v_t_1914_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0(lean_object* v_00_u03b1_1916_, lean_object* v_t_1917_, lean_object* v_init_1918_, lean_object* v_start_1919_){
_start:
{
lean_object* v___x_1920_; 
v___x_1920_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(v_t_1917_, v_init_1918_, v_start_1919_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___boxed(lean_object* v_00_u03b1_1921_, lean_object* v_t_1922_, lean_object* v_init_1923_, lean_object* v_start_1924_){
_start:
{
lean_object* v_res_1925_; 
v_res_1925_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0(v_00_u03b1_1921_, v_t_1922_, v_init_1923_, v_start_1924_);
lean_dec(v_start_1924_);
lean_dec_ref(v_t_1922_);
return v_res_1925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0(lean_object* v_00_u03b1_1926_, lean_object* v_x_1927_, size_t v_x_1928_, size_t v_x_1929_, lean_object* v_x_1930_){
_start:
{
lean_object* v___x_1931_; 
v___x_1931_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(v_x_1927_, v_x_1928_, v_x_1929_, v_x_1930_);
return v___x_1931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1932_, lean_object* v_x_1933_, lean_object* v_x_1934_, lean_object* v_x_1935_, lean_object* v_x_1936_){
_start:
{
size_t v_x_793__boxed_1937_; size_t v_x_794__boxed_1938_; lean_object* v_res_1939_; 
v_x_793__boxed_1937_ = lean_unbox_usize(v_x_1934_);
lean_dec(v_x_1934_);
v_x_794__boxed_1938_ = lean_unbox_usize(v_x_1935_);
lean_dec(v_x_1935_);
v_res_1939_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0(v_00_u03b1_1932_, v_x_1933_, v_x_793__boxed_1937_, v_x_794__boxed_1938_, v_x_1936_);
lean_dec_ref(v_x_1933_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1(lean_object* v_00_u03b1_1940_, lean_object* v_as_1941_, size_t v_i_1942_, size_t v_stop_1943_, lean_object* v_b_1944_){
_start:
{
lean_object* v___x_1945_; 
v___x_1945_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_as_1941_, v_i_1942_, v_stop_1943_, v_b_1944_);
return v___x_1945_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1946_, lean_object* v_as_1947_, lean_object* v_i_1948_, lean_object* v_stop_1949_, lean_object* v_b_1950_){
_start:
{
size_t v_i_boxed_1951_; size_t v_stop_boxed_1952_; lean_object* v_res_1953_; 
v_i_boxed_1951_ = lean_unbox_usize(v_i_1948_);
lean_dec(v_i_1948_);
v_stop_boxed_1952_ = lean_unbox_usize(v_stop_1949_);
lean_dec(v_stop_1949_);
v_res_1953_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1(v_00_u03b1_1946_, v_as_1947_, v_i_boxed_1951_, v_stop_boxed_1952_, v_b_1950_);
lean_dec_ref(v_as_1947_);
return v_res_1953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2(lean_object* v_00_u03b1_1954_, lean_object* v_x_1955_, lean_object* v_x_1956_){
_start:
{
lean_object* v___x_1957_; 
v___x_1957_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(v_x_1955_, v_x_1956_);
return v___x_1957_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1958_, lean_object* v_x_1959_, lean_object* v_x_1960_){
_start:
{
lean_object* v_res_1961_; 
v_res_1961_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2(v_00_u03b1_1958_, v_x_1959_, v_x_1960_);
lean_dec_ref(v_x_1959_);
return v_res_1961_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1962_, lean_object* v_as_1963_, size_t v_i_1964_, size_t v_stop_1965_, lean_object* v_b_1966_){
_start:
{
lean_object* v___x_1967_; 
v___x_1967_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(v_as_1963_, v_i_1964_, v_stop_1965_, v_b_1966_);
return v___x_1967_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1968_, lean_object* v_as_1969_, lean_object* v_i_1970_, lean_object* v_stop_1971_, lean_object* v_b_1972_){
_start:
{
size_t v_i_boxed_1973_; size_t v_stop_boxed_1974_; lean_object* v_res_1975_; 
v_i_boxed_1973_ = lean_unbox_usize(v_i_1970_);
lean_dec(v_i_1970_);
v_stop_boxed_1974_ = lean_unbox_usize(v_stop_1971_);
lean_dec(v_stop_1971_);
v_res_1975_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1(v_00_u03b1_1968_, v_as_1969_, v_i_boxed_1973_, v_stop_boxed_1974_, v_b_1972_);
lean_dec_ref(v_as_1969_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(lean_object* v_as_1976_, size_t v_i_1977_, size_t v_stop_1978_, lean_object* v_b_1979_){
_start:
{
uint8_t v___x_1980_; 
v___x_1980_ = lean_usize_dec_eq(v_i_1977_, v_stop_1978_);
if (v___x_1980_ == 0)
{
lean_object* v___x_1981_; lean_object* v___x_1982_; size_t v___x_1983_; size_t v___x_1984_; 
v___x_1981_ = lean_array_uget_borrowed(v_as_1976_, v_i_1977_);
lean_inc(v___x_1981_);
v___x_1982_ = l_Lean_PersistentArray_push___redArg(v_b_1979_, v___x_1981_);
v___x_1983_ = ((size_t)1ULL);
v___x_1984_ = lean_usize_add(v_i_1977_, v___x_1983_);
v_i_1977_ = v___x_1984_;
v_b_1979_ = v___x_1982_;
goto _start;
}
else
{
return v_b_1979_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg___boxed(lean_object* v_as_1986_, lean_object* v_i_1987_, lean_object* v_stop_1988_, lean_object* v_b_1989_){
_start:
{
size_t v_i_boxed_1990_; size_t v_stop_boxed_1991_; lean_object* v_res_1992_; 
v_i_boxed_1990_ = lean_unbox_usize(v_i_1987_);
lean_dec(v_i_1987_);
v_stop_boxed_1991_ = lean_unbox_usize(v_stop_1988_);
lean_dec(v_stop_1988_);
v_res_1992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_as_1986_, v_i_boxed_1990_, v_stop_boxed_1991_, v_b_1989_);
lean_dec_ref(v_as_1986_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(lean_object* v_x_1993_, lean_object* v_x_1994_){
_start:
{
if (lean_ptr_tag(v_x_1993_) == 0)
{
lean_object* v_cs_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; uint8_t v___x_1998_; 
v_cs_1995_ = lean_ctor_get(v_x_1993_, 0);
v___x_1996_ = lean_unsigned_to_nat(0u);
v___x_1997_ = lean_array_get_size(v_cs_1995_);
v___x_1998_ = lean_nat_dec_lt(v___x_1996_, v___x_1997_);
if (v___x_1998_ == 0)
{
return v_x_1994_;
}
else
{
size_t v___x_1999_; size_t v___x_2000_; lean_object* v___x_2001_; 
v___x_1999_ = ((size_t)0ULL);
v___x_2000_ = lean_usize_of_nat(v___x_1997_);
v___x_2001_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(v_cs_1995_, v___x_1999_, v___x_2000_, v_x_1994_);
return v___x_2001_;
}
}
else
{
lean_object* v_vs_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; uint8_t v___x_2005_; 
v_vs_2002_ = lean_ctor_get(v_x_1993_, 0);
v___x_2003_ = lean_unsigned_to_nat(0u);
v___x_2004_ = lean_array_get_size(v_vs_2002_);
v___x_2005_ = lean_nat_dec_lt(v___x_2003_, v___x_2004_);
if (v___x_2005_ == 0)
{
return v_x_1994_;
}
else
{
size_t v___x_2006_; size_t v___x_2007_; lean_object* v___x_2008_; 
v___x_2006_ = ((size_t)0ULL);
v___x_2007_ = lean_usize_of_nat(v___x_2004_);
v___x_2008_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_vs_2002_, v___x_2006_, v___x_2007_, v_x_1994_);
return v___x_2008_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(lean_object* v_as_2009_, size_t v_i_2010_, size_t v_stop_2011_, lean_object* v_b_2012_){
_start:
{
uint8_t v___x_2013_; 
v___x_2013_ = lean_usize_dec_eq(v_i_2010_, v_stop_2011_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; lean_object* v___x_2015_; size_t v___x_2016_; size_t v___x_2017_; 
v___x_2014_ = lean_array_uget_borrowed(v_as_2009_, v_i_2010_);
v___x_2015_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(v___x_2014_, v_b_2012_);
v___x_2016_ = ((size_t)1ULL);
v___x_2017_ = lean_usize_add(v_i_2010_, v___x_2016_);
v_i_2010_ = v___x_2017_;
v_b_2012_ = v___x_2015_;
goto _start;
}
else
{
return v_b_2012_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_as_2019_, lean_object* v_i_2020_, lean_object* v_stop_2021_, lean_object* v_b_2022_){
_start:
{
size_t v_i_boxed_2023_; size_t v_stop_boxed_2024_; lean_object* v_res_2025_; 
v_i_boxed_2023_ = lean_unbox_usize(v_i_2020_);
lean_dec(v_i_2020_);
v_stop_boxed_2024_ = lean_unbox_usize(v_stop_2021_);
lean_dec(v_stop_2021_);
v_res_2025_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(v_as_2019_, v_i_boxed_2023_, v_stop_boxed_2024_, v_b_2022_);
lean_dec_ref(v_as_2019_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg___boxed(lean_object* v_x_2026_, lean_object* v_x_2027_){
_start:
{
lean_object* v_res_2028_; 
v_res_2028_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(v_x_2026_, v_x_2027_);
lean_dec_ref(v_x_2026_);
return v_res_2028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(lean_object* v_x_2029_, size_t v_x_2030_, size_t v_x_2031_, lean_object* v_x_2032_){
_start:
{
if (lean_ptr_tag(v_x_2029_) == 0)
{
lean_object* v_cs_2033_; lean_object* v___x_2034_; size_t v___x_2035_; lean_object* v_j_2036_; lean_object* v___x_2037_; size_t v___x_2038_; size_t v___x_2039_; size_t v___x_2040_; size_t v___x_2041_; size_t v___x_2042_; size_t v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; uint8_t v___x_2048_; 
v_cs_2033_ = lean_ctor_get(v_x_2029_, 0);
v___x_2034_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_2035_ = lean_usize_shift_right(v_x_2030_, v_x_2031_);
v_j_2036_ = lean_usize_to_nat(v___x_2035_);
v___x_2037_ = lean_array_get_borrowed(v___x_2034_, v_cs_2033_, v_j_2036_);
v___x_2038_ = ((size_t)1ULL);
v___x_2039_ = lean_usize_shift_left(v___x_2038_, v_x_2031_);
v___x_2040_ = lean_usize_sub(v___x_2039_, v___x_2038_);
v___x_2041_ = lean_usize_land(v_x_2030_, v___x_2040_);
v___x_2042_ = ((size_t)5ULL);
v___x_2043_ = lean_usize_sub(v_x_2031_, v___x_2042_);
v___x_2044_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(v___x_2037_, v___x_2041_, v___x_2043_, v_x_2032_);
v___x_2045_ = lean_unsigned_to_nat(1u);
v___x_2046_ = lean_nat_add(v_j_2036_, v___x_2045_);
lean_dec(v_j_2036_);
v___x_2047_ = lean_array_get_size(v_cs_2033_);
v___x_2048_ = lean_nat_dec_lt(v___x_2046_, v___x_2047_);
if (v___x_2048_ == 0)
{
lean_dec(v___x_2046_);
return v___x_2044_;
}
else
{
size_t v___x_2049_; size_t v___x_2050_; lean_object* v___x_2051_; 
v___x_2049_ = lean_usize_of_nat(v___x_2046_);
lean_dec(v___x_2046_);
v___x_2050_ = lean_usize_of_nat(v___x_2047_);
v___x_2051_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(v_cs_2033_, v___x_2049_, v___x_2050_, v___x_2044_);
return v___x_2051_;
}
}
else
{
lean_object* v_vs_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; uint8_t v___x_2055_; 
v_vs_2052_ = lean_ctor_get(v_x_2029_, 0);
v___x_2053_ = lean_usize_to_nat(v_x_2030_);
v___x_2054_ = lean_array_get_size(v_vs_2052_);
v___x_2055_ = lean_nat_dec_lt(v___x_2053_, v___x_2054_);
if (v___x_2055_ == 0)
{
lean_dec(v___x_2053_);
return v_x_2032_;
}
else
{
size_t v___x_2056_; size_t v___x_2057_; lean_object* v___x_2058_; 
v___x_2056_ = lean_usize_of_nat(v___x_2053_);
lean_dec(v___x_2053_);
v___x_2057_ = lean_usize_of_nat(v___x_2054_);
v___x_2058_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_vs_2052_, v___x_2056_, v___x_2057_, v_x_2032_);
return v___x_2058_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg___boxed(lean_object* v_x_2059_, lean_object* v_x_2060_, lean_object* v_x_2061_, lean_object* v_x_2062_){
_start:
{
size_t v_x_682__boxed_2063_; size_t v_x_683__boxed_2064_; lean_object* v_res_2065_; 
v_x_682__boxed_2063_ = lean_unbox_usize(v_x_2060_);
lean_dec(v_x_2060_);
v_x_683__boxed_2064_ = lean_unbox_usize(v_x_2061_);
lean_dec(v_x_2061_);
v_res_2065_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(v_x_2059_, v_x_682__boxed_2063_, v_x_683__boxed_2064_, v_x_2062_);
lean_dec_ref(v_x_2059_);
return v_res_2065_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(lean_object* v_t_2066_, lean_object* v_init_2067_, lean_object* v_start_2068_){
_start:
{
lean_object* v___x_2069_; uint8_t v___x_2070_; 
v___x_2069_ = lean_unsigned_to_nat(0u);
v___x_2070_ = lean_nat_dec_eq(v_start_2068_, v___x_2069_);
if (v___x_2070_ == 0)
{
lean_object* v_root_2071_; lean_object* v_tail_2072_; size_t v_shift_2073_; lean_object* v_tailOff_2074_; uint8_t v___x_2075_; 
v_root_2071_ = lean_ctor_get(v_t_2066_, 0);
v_tail_2072_ = lean_ctor_get(v_t_2066_, 1);
v_shift_2073_ = lean_ctor_get_usize(v_t_2066_, 4);
v_tailOff_2074_ = lean_ctor_get(v_t_2066_, 3);
v___x_2075_ = lean_nat_dec_le(v_tailOff_2074_, v_start_2068_);
if (v___x_2075_ == 0)
{
size_t v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; uint8_t v___x_2079_; 
v___x_2076_ = lean_usize_of_nat(v_start_2068_);
v___x_2077_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(v_root_2071_, v___x_2076_, v_shift_2073_, v_init_2067_);
v___x_2078_ = lean_array_get_size(v_tail_2072_);
v___x_2079_ = lean_nat_dec_lt(v___x_2069_, v___x_2078_);
if (v___x_2079_ == 0)
{
return v___x_2077_;
}
else
{
size_t v___x_2080_; size_t v___x_2081_; lean_object* v___x_2082_; 
v___x_2080_ = ((size_t)0ULL);
v___x_2081_ = lean_usize_of_nat(v___x_2078_);
v___x_2082_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_tail_2072_, v___x_2080_, v___x_2081_, v___x_2077_);
return v___x_2082_;
}
}
else
{
lean_object* v___x_2083_; lean_object* v___x_2084_; uint8_t v___x_2085_; 
v___x_2083_ = lean_nat_sub(v_start_2068_, v_tailOff_2074_);
v___x_2084_ = lean_array_get_size(v_tail_2072_);
v___x_2085_ = lean_nat_dec_lt(v___x_2083_, v___x_2084_);
if (v___x_2085_ == 0)
{
lean_dec(v___x_2083_);
return v_init_2067_;
}
else
{
size_t v___x_2086_; size_t v___x_2087_; lean_object* v___x_2088_; 
v___x_2086_ = lean_usize_of_nat(v___x_2083_);
lean_dec(v___x_2083_);
v___x_2087_ = lean_usize_of_nat(v___x_2084_);
v___x_2088_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_tail_2072_, v___x_2086_, v___x_2087_, v_init_2067_);
return v___x_2088_;
}
}
}
else
{
lean_object* v_root_2089_; lean_object* v_tail_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; uint8_t v___x_2093_; 
v_root_2089_ = lean_ctor_get(v_t_2066_, 0);
v_tail_2090_ = lean_ctor_get(v_t_2066_, 1);
v___x_2091_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(v_root_2089_, v_init_2067_);
v___x_2092_ = lean_array_get_size(v_tail_2090_);
v___x_2093_ = lean_nat_dec_lt(v___x_2069_, v___x_2092_);
if (v___x_2093_ == 0)
{
return v___x_2091_;
}
else
{
size_t v___x_2094_; size_t v___x_2095_; lean_object* v___x_2096_; 
v___x_2094_ = ((size_t)0ULL);
v___x_2095_ = lean_usize_of_nat(v___x_2092_);
v___x_2096_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_tail_2090_, v___x_2094_, v___x_2095_, v___x_2091_);
return v___x_2096_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg___boxed(lean_object* v_t_2097_, lean_object* v_init_2098_, lean_object* v_start_2099_){
_start:
{
lean_object* v_res_2100_; 
v_res_2100_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(v_t_2097_, v_init_2098_, v_start_2099_);
lean_dec(v_start_2099_);
lean_dec_ref(v_t_2097_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___redArg(lean_object* v_t_u2081_2101_, lean_object* v_t_u2082_2102_){
_start:
{
uint8_t v___x_2103_; 
v___x_2103_ = l_Lean_PersistentArray_isEmpty___redArg(v_t_u2081_2101_);
if (v___x_2103_ == 0)
{
lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2104_ = lean_unsigned_to_nat(0u);
v___x_2105_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(v_t_u2082_2102_, v_t_u2081_2101_, v___x_2104_);
return v___x_2105_;
}
else
{
lean_dec_ref(v_t_u2081_2101_);
lean_inc_ref(v_t_u2082_2102_);
return v_t_u2082_2102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___redArg___boxed(lean_object* v_t_u2081_2106_, lean_object* v_t_u2082_2107_){
_start:
{
lean_object* v_res_2108_; 
v_res_2108_ = l_Lean_PersistentArray_append___redArg(v_t_u2081_2106_, v_t_u2082_2107_);
lean_dec_ref(v_t_u2082_2107_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append(lean_object* v_00_u03b1_2109_, lean_object* v_t_u2081_2110_, lean_object* v_t_u2082_2111_){
_start:
{
lean_object* v___x_2112_; 
v___x_2112_ = l_Lean_PersistentArray_append___redArg(v_t_u2081_2110_, v_t_u2082_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___boxed(lean_object* v_00_u03b1_2113_, lean_object* v_t_u2081_2114_, lean_object* v_t_u2082_2115_){
_start:
{
lean_object* v_res_2116_; 
v_res_2116_ = l_Lean_PersistentArray_append(v_00_u03b1_2113_, v_t_u2081_2114_, v_t_u2082_2115_);
lean_dec_ref(v_t_u2082_2115_);
return v_res_2116_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0(lean_object* v_00_u03b1_2117_, lean_object* v_t_2118_, lean_object* v_init_2119_, lean_object* v_start_2120_){
_start:
{
lean_object* v___x_2121_; 
v___x_2121_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(v_t_2118_, v_init_2119_, v_start_2120_);
return v___x_2121_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___boxed(lean_object* v_00_u03b1_2122_, lean_object* v_t_2123_, lean_object* v_init_2124_, lean_object* v_start_2125_){
_start:
{
lean_object* v_res_2126_; 
v_res_2126_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0(v_00_u03b1_2122_, v_t_2123_, v_init_2124_, v_start_2125_);
lean_dec(v_start_2125_);
lean_dec_ref(v_t_2123_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0(lean_object* v_00_u03b1_2127_, lean_object* v_x_2128_, size_t v_x_2129_, size_t v_x_2130_, lean_object* v_x_2131_){
_start:
{
lean_object* v___x_2132_; 
v___x_2132_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(v_x_2128_, v_x_2129_, v_x_2130_, v_x_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2133_, lean_object* v_x_2134_, lean_object* v_x_2135_, lean_object* v_x_2136_, lean_object* v_x_2137_){
_start:
{
size_t v_x_798__boxed_2138_; size_t v_x_799__boxed_2139_; lean_object* v_res_2140_; 
v_x_798__boxed_2138_ = lean_unbox_usize(v_x_2135_);
lean_dec(v_x_2135_);
v_x_799__boxed_2139_ = lean_unbox_usize(v_x_2136_);
lean_dec(v_x_2136_);
v_res_2140_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0(v_00_u03b1_2133_, v_x_2134_, v_x_798__boxed_2138_, v_x_799__boxed_2139_, v_x_2137_);
lean_dec_ref(v_x_2134_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1(lean_object* v_00_u03b1_2141_, lean_object* v_as_2142_, size_t v_i_2143_, size_t v_stop_2144_, lean_object* v_b_2145_){
_start:
{
lean_object* v___x_2146_; 
v___x_2146_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_as_2142_, v_i_2143_, v_stop_2144_, v_b_2145_);
return v___x_2146_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2147_, lean_object* v_as_2148_, lean_object* v_i_2149_, lean_object* v_stop_2150_, lean_object* v_b_2151_){
_start:
{
size_t v_i_boxed_2152_; size_t v_stop_boxed_2153_; lean_object* v_res_2154_; 
v_i_boxed_2152_ = lean_unbox_usize(v_i_2149_);
lean_dec(v_i_2149_);
v_stop_boxed_2153_ = lean_unbox_usize(v_stop_2150_);
lean_dec(v_stop_2150_);
v_res_2154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1(v_00_u03b1_2147_, v_as_2148_, v_i_boxed_2152_, v_stop_boxed_2153_, v_b_2151_);
lean_dec_ref(v_as_2148_);
return v_res_2154_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2(lean_object* v_00_u03b1_2155_, lean_object* v_x_2156_, lean_object* v_x_2157_){
_start:
{
lean_object* v___x_2158_; 
v___x_2158_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(v_x_2156_, v_x_2157_);
return v___x_2158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2159_, lean_object* v_x_2160_, lean_object* v_x_2161_){
_start:
{
lean_object* v_res_2162_; 
v_res_2162_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2(v_00_u03b1_2159_, v_x_2160_, v_x_2161_);
lean_dec_ref(v_x_2160_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2163_, lean_object* v_as_2164_, size_t v_i_2165_, size_t v_stop_2166_, lean_object* v_b_2167_){
_start:
{
lean_object* v___x_2168_; 
v___x_2168_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(v_as_2164_, v_i_2165_, v_stop_2166_, v_b_2167_);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2169_, lean_object* v_as_2170_, lean_object* v_i_2171_, lean_object* v_stop_2172_, lean_object* v_b_2173_){
_start:
{
size_t v_i_boxed_2174_; size_t v_stop_boxed_2175_; lean_object* v_res_2176_; 
v_i_boxed_2174_ = lean_unbox_usize(v_i_2171_);
lean_dec(v_i_2171_);
v_stop_boxed_2175_ = lean_unbox_usize(v_stop_2172_);
lean_dec(v_stop_2172_);
v_res_2176_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1(v_00_u03b1_2169_, v_as_2170_, v_i_boxed_2174_, v_stop_boxed_2175_, v_b_2173_);
lean_dec_ref(v_as_2170_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend___redArg(){
_start:
{
lean_object* v___x_2179_; 
v___x_2179_ = ((lean_object*)(l_Lean_PersistentArray_instAppend___redArg___closed__0));
return v___x_2179_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend___redArg___boxed(lean_object* v___dummy_2180_){
_start:
{
lean_object* v_res_2181_; 
v_res_2181_ = l_Lean_PersistentArray_instAppend___redArg();
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend(lean_object* v_00_u03b1_2182_){
_start:
{
lean_object* v___x_2183_; 
v___x_2183_ = ((lean_object*)(l_Lean_PersistentArray_instAppend___redArg___closed__0));
return v___x_2183_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f___redArg___lam__0(lean_object* v_f_2184_, lean_object* v_x_2185_){
_start:
{
lean_object* v___x_2186_; 
v___x_2186_ = lean_apply_1(v_f_2184_, v_x_2185_);
return v___x_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f___redArg(lean_object* v_t_2187_, lean_object* v_f_2188_){
_start:
{
lean_object* v___f_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; 
v___f_2189_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSome_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2189_, 0, v_f_2188_);
v___x_2190_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2191_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v___x_2190_, v_t_2187_, v___f_2189_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f(lean_object* v_00_u03b1_2192_, lean_object* v_00_u03b2_2193_, lean_object* v_t_2194_, lean_object* v_f_2195_){
_start:
{
lean_object* v___f_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
v___f_2196_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSome_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2196_, 0, v_f_2195_);
v___x_2197_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2198_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v___x_2197_, v_t_2194_, v___f_2196_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRev_x3f___redArg(lean_object* v_t_2199_, lean_object* v_f_2200_){
_start:
{
lean_object* v___f_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; 
v___f_2201_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSome_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2201_, 0, v_f_2200_);
v___x_2202_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2203_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2202_, v_t_2199_, v___f_2201_);
return v___x_2203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRev_x3f(lean_object* v_00_u03b1_2204_, lean_object* v_00_u03b2_2205_, lean_object* v_t_2206_, lean_object* v_f_2207_){
_start:
{
lean_object* v___f_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___f_2208_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSome_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2208_, 0, v_f_2207_);
v___x_2209_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2210_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2209_, v_t_2206_, v___f_2208_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(lean_object* v_as_2211_, size_t v_i_2212_, size_t v_stop_2213_, lean_object* v_b_2214_){
_start:
{
uint8_t v___x_2215_; 
v___x_2215_ = lean_usize_dec_eq(v_i_2212_, v_stop_2213_);
if (v___x_2215_ == 0)
{
lean_object* v___x_2216_; lean_object* v___x_2217_; size_t v___x_2218_; size_t v___x_2219_; 
v___x_2216_ = lean_array_uget_borrowed(v_as_2211_, v_i_2212_);
lean_inc(v___x_2216_);
v___x_2217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
lean_ctor_set(v___x_2217_, 1, v_b_2214_);
v___x_2218_ = ((size_t)1ULL);
v___x_2219_ = lean_usize_add(v_i_2212_, v___x_2218_);
v_i_2212_ = v___x_2219_;
v_b_2214_ = v___x_2217_;
goto _start;
}
else
{
return v_b_2214_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg___boxed(lean_object* v_as_2221_, lean_object* v_i_2222_, lean_object* v_stop_2223_, lean_object* v_b_2224_){
_start:
{
size_t v_i_boxed_2225_; size_t v_stop_boxed_2226_; lean_object* v_res_2227_; 
v_i_boxed_2225_ = lean_unbox_usize(v_i_2222_);
lean_dec(v_i_2222_);
v_stop_boxed_2226_ = lean_unbox_usize(v_stop_2223_);
lean_dec(v_stop_2223_);
v_res_2227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_as_2221_, v_i_boxed_2225_, v_stop_boxed_2226_, v_b_2224_);
lean_dec_ref(v_as_2221_);
return v_res_2227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(lean_object* v_x_2228_, lean_object* v_x_2229_){
_start:
{
if (lean_ptr_tag(v_x_2228_) == 0)
{
lean_object* v_cs_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; uint8_t v___x_2233_; 
v_cs_2230_ = lean_ctor_get(v_x_2228_, 0);
v___x_2231_ = lean_unsigned_to_nat(0u);
v___x_2232_ = lean_array_get_size(v_cs_2230_);
v___x_2233_ = lean_nat_dec_lt(v___x_2231_, v___x_2232_);
if (v___x_2233_ == 0)
{
return v_x_2229_;
}
else
{
size_t v___x_2234_; size_t v___x_2235_; lean_object* v___x_2236_; 
v___x_2234_ = ((size_t)0ULL);
v___x_2235_ = lean_usize_of_nat(v___x_2232_);
v___x_2236_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(v_cs_2230_, v___x_2234_, v___x_2235_, v_x_2229_);
return v___x_2236_;
}
}
else
{
lean_object* v_vs_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; uint8_t v___x_2240_; 
v_vs_2237_ = lean_ctor_get(v_x_2228_, 0);
v___x_2238_ = lean_unsigned_to_nat(0u);
v___x_2239_ = lean_array_get_size(v_vs_2237_);
v___x_2240_ = lean_nat_dec_lt(v___x_2238_, v___x_2239_);
if (v___x_2240_ == 0)
{
return v_x_2229_;
}
else
{
size_t v___x_2241_; size_t v___x_2242_; lean_object* v___x_2243_; 
v___x_2241_ = ((size_t)0ULL);
v___x_2242_ = lean_usize_of_nat(v___x_2239_);
v___x_2243_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_vs_2237_, v___x_2241_, v___x_2242_, v_x_2229_);
return v___x_2243_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(lean_object* v_as_2244_, size_t v_i_2245_, size_t v_stop_2246_, lean_object* v_b_2247_){
_start:
{
uint8_t v___x_2248_; 
v___x_2248_ = lean_usize_dec_eq(v_i_2245_, v_stop_2246_);
if (v___x_2248_ == 0)
{
lean_object* v___x_2249_; lean_object* v___x_2250_; size_t v___x_2251_; size_t v___x_2252_; 
v___x_2249_ = lean_array_uget_borrowed(v_as_2244_, v_i_2245_);
v___x_2250_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(v___x_2249_, v_b_2247_);
v___x_2251_ = ((size_t)1ULL);
v___x_2252_ = lean_usize_add(v_i_2245_, v___x_2251_);
v_i_2245_ = v___x_2252_;
v_b_2247_ = v___x_2250_;
goto _start;
}
else
{
return v_b_2247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_as_2254_, lean_object* v_i_2255_, lean_object* v_stop_2256_, lean_object* v_b_2257_){
_start:
{
size_t v_i_boxed_2258_; size_t v_stop_boxed_2259_; lean_object* v_res_2260_; 
v_i_boxed_2258_ = lean_unbox_usize(v_i_2255_);
lean_dec(v_i_2255_);
v_stop_boxed_2259_ = lean_unbox_usize(v_stop_2256_);
lean_dec(v_stop_2256_);
v_res_2260_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(v_as_2254_, v_i_boxed_2258_, v_stop_boxed_2259_, v_b_2257_);
lean_dec_ref(v_as_2254_);
return v_res_2260_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg___boxed(lean_object* v_x_2261_, lean_object* v_x_2262_){
_start:
{
lean_object* v_res_2263_; 
v_res_2263_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(v_x_2261_, v_x_2262_);
lean_dec_ref(v_x_2261_);
return v_res_2263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(lean_object* v_x_2264_, size_t v_x_2265_, size_t v_x_2266_, lean_object* v_x_2267_){
_start:
{
if (lean_ptr_tag(v_x_2264_) == 0)
{
lean_object* v_cs_2268_; lean_object* v___x_2269_; size_t v___x_2270_; lean_object* v_j_2271_; lean_object* v___x_2272_; size_t v___x_2273_; size_t v___x_2274_; size_t v___x_2275_; size_t v___x_2276_; size_t v___x_2277_; size_t v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v_cs_2268_ = lean_ctor_get(v_x_2264_, 0);
v___x_2269_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_2270_ = lean_usize_shift_right(v_x_2265_, v_x_2266_);
v_j_2271_ = lean_usize_to_nat(v___x_2270_);
v___x_2272_ = lean_array_get_borrowed(v___x_2269_, v_cs_2268_, v_j_2271_);
v___x_2273_ = ((size_t)1ULL);
v___x_2274_ = lean_usize_shift_left(v___x_2273_, v_x_2266_);
v___x_2275_ = lean_usize_sub(v___x_2274_, v___x_2273_);
v___x_2276_ = lean_usize_land(v_x_2265_, v___x_2275_);
v___x_2277_ = ((size_t)5ULL);
v___x_2278_ = lean_usize_sub(v_x_2266_, v___x_2277_);
v___x_2279_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(v___x_2272_, v___x_2276_, v___x_2278_, v_x_2267_);
v___x_2280_ = lean_unsigned_to_nat(1u);
v___x_2281_ = lean_nat_add(v_j_2271_, v___x_2280_);
lean_dec(v_j_2271_);
v___x_2282_ = lean_array_get_size(v_cs_2268_);
v___x_2283_ = lean_nat_dec_lt(v___x_2281_, v___x_2282_);
if (v___x_2283_ == 0)
{
lean_dec(v___x_2281_);
return v___x_2279_;
}
else
{
size_t v___x_2284_; size_t v___x_2285_; lean_object* v___x_2286_; 
v___x_2284_ = lean_usize_of_nat(v___x_2281_);
lean_dec(v___x_2281_);
v___x_2285_ = lean_usize_of_nat(v___x_2282_);
v___x_2286_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(v_cs_2268_, v___x_2284_, v___x_2285_, v___x_2279_);
return v___x_2286_;
}
}
else
{
lean_object* v_vs_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; uint8_t v___x_2290_; 
v_vs_2287_ = lean_ctor_get(v_x_2264_, 0);
v___x_2288_ = lean_usize_to_nat(v_x_2265_);
v___x_2289_ = lean_array_get_size(v_vs_2287_);
v___x_2290_ = lean_nat_dec_lt(v___x_2288_, v___x_2289_);
if (v___x_2290_ == 0)
{
lean_dec(v___x_2288_);
return v_x_2267_;
}
else
{
size_t v___x_2291_; size_t v___x_2292_; lean_object* v___x_2293_; 
v___x_2291_ = lean_usize_of_nat(v___x_2288_);
lean_dec(v___x_2288_);
v___x_2292_ = lean_usize_of_nat(v___x_2289_);
v___x_2293_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_vs_2287_, v___x_2291_, v___x_2292_, v_x_2267_);
return v___x_2293_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg___boxed(lean_object* v_x_2294_, lean_object* v_x_2295_, lean_object* v_x_2296_, lean_object* v_x_2297_){
_start:
{
size_t v_x_676__boxed_2298_; size_t v_x_677__boxed_2299_; lean_object* v_res_2300_; 
v_x_676__boxed_2298_ = lean_unbox_usize(v_x_2295_);
lean_dec(v_x_2295_);
v_x_677__boxed_2299_ = lean_unbox_usize(v_x_2296_);
lean_dec(v_x_2296_);
v_res_2300_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(v_x_2294_, v_x_676__boxed_2298_, v_x_677__boxed_2299_, v_x_2297_);
lean_dec_ref(v_x_2294_);
return v_res_2300_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(lean_object* v_t_2301_, lean_object* v_init_2302_, lean_object* v_start_2303_){
_start:
{
lean_object* v___x_2304_; uint8_t v___x_2305_; 
v___x_2304_ = lean_unsigned_to_nat(0u);
v___x_2305_ = lean_nat_dec_eq(v_start_2303_, v___x_2304_);
if (v___x_2305_ == 0)
{
lean_object* v_root_2306_; lean_object* v_tail_2307_; size_t v_shift_2308_; lean_object* v_tailOff_2309_; uint8_t v___x_2310_; 
v_root_2306_ = lean_ctor_get(v_t_2301_, 0);
v_tail_2307_ = lean_ctor_get(v_t_2301_, 1);
v_shift_2308_ = lean_ctor_get_usize(v_t_2301_, 4);
v_tailOff_2309_ = lean_ctor_get(v_t_2301_, 3);
v___x_2310_ = lean_nat_dec_le(v_tailOff_2309_, v_start_2303_);
if (v___x_2310_ == 0)
{
size_t v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; uint8_t v___x_2314_; 
v___x_2311_ = lean_usize_of_nat(v_start_2303_);
v___x_2312_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(v_root_2306_, v___x_2311_, v_shift_2308_, v_init_2302_);
v___x_2313_ = lean_array_get_size(v_tail_2307_);
v___x_2314_ = lean_nat_dec_lt(v___x_2304_, v___x_2313_);
if (v___x_2314_ == 0)
{
return v___x_2312_;
}
else
{
size_t v___x_2315_; size_t v___x_2316_; lean_object* v___x_2317_; 
v___x_2315_ = ((size_t)0ULL);
v___x_2316_ = lean_usize_of_nat(v___x_2313_);
v___x_2317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_tail_2307_, v___x_2315_, v___x_2316_, v___x_2312_);
return v___x_2317_;
}
}
else
{
lean_object* v___x_2318_; lean_object* v___x_2319_; uint8_t v___x_2320_; 
v___x_2318_ = lean_nat_sub(v_start_2303_, v_tailOff_2309_);
v___x_2319_ = lean_array_get_size(v_tail_2307_);
v___x_2320_ = lean_nat_dec_lt(v___x_2318_, v___x_2319_);
if (v___x_2320_ == 0)
{
lean_dec(v___x_2318_);
return v_init_2302_;
}
else
{
size_t v___x_2321_; size_t v___x_2322_; lean_object* v___x_2323_; 
v___x_2321_ = lean_usize_of_nat(v___x_2318_);
lean_dec(v___x_2318_);
v___x_2322_ = lean_usize_of_nat(v___x_2319_);
v___x_2323_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_tail_2307_, v___x_2321_, v___x_2322_, v_init_2302_);
return v___x_2323_;
}
}
}
else
{
lean_object* v_root_2324_; lean_object* v_tail_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v_root_2324_ = lean_ctor_get(v_t_2301_, 0);
v_tail_2325_ = lean_ctor_get(v_t_2301_, 1);
v___x_2326_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(v_root_2324_, v_init_2302_);
v___x_2327_ = lean_array_get_size(v_tail_2325_);
v___x_2328_ = lean_nat_dec_lt(v___x_2304_, v___x_2327_);
if (v___x_2328_ == 0)
{
return v___x_2326_;
}
else
{
size_t v___x_2329_; size_t v___x_2330_; lean_object* v___x_2331_; 
v___x_2329_ = ((size_t)0ULL);
v___x_2330_ = lean_usize_of_nat(v___x_2327_);
v___x_2331_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_tail_2325_, v___x_2329_, v___x_2330_, v___x_2326_);
return v___x_2331_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg___boxed(lean_object* v_t_2332_, lean_object* v_init_2333_, lean_object* v_start_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(v_t_2332_, v_init_2333_, v_start_2334_);
lean_dec(v_start_2334_);
lean_dec_ref(v_t_2332_);
return v_res_2335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___redArg(lean_object* v_t_2336_){
_start:
{
lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; 
v___x_2337_ = lean_box(0);
v___x_2338_ = lean_unsigned_to_nat(0u);
v___x_2339_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(v_t_2336_, v___x_2337_, v___x_2338_);
v___x_2340_ = l_List_reverse___redArg(v___x_2339_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___redArg___boxed(lean_object* v_t_2341_){
_start:
{
lean_object* v_res_2342_; 
v_res_2342_ = l_Lean_PersistentArray_toList___redArg(v_t_2341_);
lean_dec_ref(v_t_2341_);
return v_res_2342_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList(lean_object* v_00_u03b1_2343_, lean_object* v_t_2344_){
_start:
{
lean_object* v___x_2345_; 
v___x_2345_ = l_Lean_PersistentArray_toList___redArg(v_t_2344_);
return v___x_2345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___boxed(lean_object* v_00_u03b1_2346_, lean_object* v_t_2347_){
_start:
{
lean_object* v_res_2348_; 
v_res_2348_ = l_Lean_PersistentArray_toList(v_00_u03b1_2346_, v_t_2347_);
lean_dec_ref(v_t_2347_);
return v_res_2348_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0(lean_object* v_00_u03b1_2349_, lean_object* v_t_2350_, lean_object* v_init_2351_, lean_object* v_start_2352_){
_start:
{
lean_object* v___x_2353_; 
v___x_2353_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(v_t_2350_, v_init_2351_, v_start_2352_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___boxed(lean_object* v_00_u03b1_2354_, lean_object* v_t_2355_, lean_object* v_init_2356_, lean_object* v_start_2357_){
_start:
{
lean_object* v_res_2358_; 
v_res_2358_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0(v_00_u03b1_2354_, v_t_2355_, v_init_2356_, v_start_2357_);
lean_dec(v_start_2357_);
lean_dec_ref(v_t_2355_);
return v_res_2358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0(lean_object* v_00_u03b1_2359_, lean_object* v_x_2360_, size_t v_x_2361_, size_t v_x_2362_, lean_object* v_x_2363_){
_start:
{
lean_object* v___x_2364_; 
v___x_2364_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(v_x_2360_, v_x_2361_, v_x_2362_, v_x_2363_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2365_, lean_object* v_x_2366_, lean_object* v_x_2367_, lean_object* v_x_2368_, lean_object* v_x_2369_){
_start:
{
size_t v_x_794__boxed_2370_; size_t v_x_795__boxed_2371_; lean_object* v_res_2372_; 
v_x_794__boxed_2370_ = lean_unbox_usize(v_x_2367_);
lean_dec(v_x_2367_);
v_x_795__boxed_2371_ = lean_unbox_usize(v_x_2368_);
lean_dec(v_x_2368_);
v_res_2372_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0(v_00_u03b1_2365_, v_x_2366_, v_x_794__boxed_2370_, v_x_795__boxed_2371_, v_x_2369_);
lean_dec_ref(v_x_2366_);
return v_res_2372_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1(lean_object* v_00_u03b1_2373_, lean_object* v_as_2374_, size_t v_i_2375_, size_t v_stop_2376_, lean_object* v_b_2377_){
_start:
{
lean_object* v___x_2378_; 
v___x_2378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_as_2374_, v_i_2375_, v_stop_2376_, v_b_2377_);
return v___x_2378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2379_, lean_object* v_as_2380_, lean_object* v_i_2381_, lean_object* v_stop_2382_, lean_object* v_b_2383_){
_start:
{
size_t v_i_boxed_2384_; size_t v_stop_boxed_2385_; lean_object* v_res_2386_; 
v_i_boxed_2384_ = lean_unbox_usize(v_i_2381_);
lean_dec(v_i_2381_);
v_stop_boxed_2385_ = lean_unbox_usize(v_stop_2382_);
lean_dec(v_stop_2382_);
v_res_2386_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1(v_00_u03b1_2379_, v_as_2380_, v_i_boxed_2384_, v_stop_boxed_2385_, v_b_2383_);
lean_dec_ref(v_as_2380_);
return v_res_2386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2(lean_object* v_00_u03b1_2387_, lean_object* v_x_2388_, lean_object* v_x_2389_){
_start:
{
lean_object* v___x_2390_; 
v___x_2390_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(v_x_2388_, v_x_2389_);
return v___x_2390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2391_, lean_object* v_x_2392_, lean_object* v_x_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2(v_00_u03b1_2391_, v_x_2392_, v_x_2393_);
lean_dec_ref(v_x_2392_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2395_, lean_object* v_as_2396_, size_t v_i_2397_, size_t v_stop_2398_, lean_object* v_b_2399_){
_start:
{
lean_object* v___x_2400_; 
v___x_2400_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(v_as_2396_, v_i_2397_, v_stop_2398_, v_b_2399_);
return v___x_2400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2401_, lean_object* v_as_2402_, lean_object* v_i_2403_, lean_object* v_stop_2404_, lean_object* v_b_2405_){
_start:
{
size_t v_i_boxed_2406_; size_t v_stop_boxed_2407_; lean_object* v_res_2408_; 
v_i_boxed_2406_ = lean_unbox_usize(v_i_2403_);
lean_dec(v_i_2403_);
v_stop_boxed_2407_ = lean_unbox_usize(v_stop_2404_);
lean_dec(v_stop_2404_);
v_res_2408_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1(v_00_u03b1_2401_, v_as_2402_, v_i_boxed_2406_, v_stop_boxed_2407_, v_b_2405_);
lean_dec_ref(v_as_2402_);
return v_res_2408_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___redArg(lean_object* v_inst_2409_, lean_object* v_p_2410_, lean_object* v_x_2411_){
_start:
{
if (lean_ptr_tag(v_x_2411_) == 0)
{
lean_object* v_toApplicative_2412_; lean_object* v_cs_2413_; lean_object* v_toPure_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint8_t v___x_2417_; 
v_toApplicative_2412_ = lean_ctor_get(v_inst_2409_, 0);
v_cs_2413_ = lean_ctor_get(v_x_2411_, 0);
lean_inc_ref(v_cs_2413_);
lean_dec_ref_known(v_x_2411_, 1);
v_toPure_2414_ = lean_ctor_get(v_toApplicative_2412_, 1);
v___x_2415_ = lean_unsigned_to_nat(0u);
v___x_2416_ = lean_array_get_size(v_cs_2413_);
v___x_2417_ = lean_nat_dec_lt(v___x_2415_, v___x_2416_);
if (v___x_2417_ == 0)
{
lean_object* v___x_2418_; lean_object* v___x_2419_; 
lean_inc(v_toPure_2414_);
lean_dec_ref(v_cs_2413_);
lean_dec(v_p_2410_);
lean_dec_ref(v_inst_2409_);
v___x_2418_ = lean_box(v___x_2417_);
v___x_2419_ = lean_apply_2(v_toPure_2414_, lean_box(0), v___x_2418_);
return v___x_2419_;
}
else
{
if (v___x_2417_ == 0)
{
lean_object* v___x_2420_; lean_object* v___x_2421_; 
lean_inc(v_toPure_2414_);
lean_dec_ref(v_cs_2413_);
lean_dec(v_p_2410_);
lean_dec_ref(v_inst_2409_);
v___x_2420_ = lean_box(v___x_2417_);
v___x_2421_ = lean_apply_2(v_toPure_2414_, lean_box(0), v___x_2420_);
return v___x_2421_;
}
else
{
lean_object* v___f_2422_; size_t v___x_2423_; size_t v___x_2424_; lean_object* v___x_2425_; 
lean_inc_ref(v_inst_2409_);
v___f_2422_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_anyMAux___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2422_, 0, v_inst_2409_);
lean_closure_set(v___f_2422_, 1, v_p_2410_);
v___x_2423_ = ((size_t)0ULL);
v___x_2424_ = lean_usize_of_nat(v___x_2416_);
v___x_2425_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2409_, v___f_2422_, v_cs_2413_, v___x_2423_, v___x_2424_);
return v___x_2425_;
}
}
}
else
{
lean_object* v_toApplicative_2426_; lean_object* v_vs_2427_; lean_object* v_toPure_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; uint8_t v___x_2431_; 
v_toApplicative_2426_ = lean_ctor_get(v_inst_2409_, 0);
v_vs_2427_ = lean_ctor_get(v_x_2411_, 0);
lean_inc_ref(v_vs_2427_);
lean_dec_ref_known(v_x_2411_, 1);
v_toPure_2428_ = lean_ctor_get(v_toApplicative_2426_, 1);
v___x_2429_ = lean_unsigned_to_nat(0u);
v___x_2430_ = lean_array_get_size(v_vs_2427_);
v___x_2431_ = lean_nat_dec_lt(v___x_2429_, v___x_2430_);
if (v___x_2431_ == 0)
{
lean_object* v___x_2432_; lean_object* v___x_2433_; 
lean_inc(v_toPure_2428_);
lean_dec_ref(v_vs_2427_);
lean_dec(v_p_2410_);
lean_dec_ref(v_inst_2409_);
v___x_2432_ = lean_box(v___x_2431_);
v___x_2433_ = lean_apply_2(v_toPure_2428_, lean_box(0), v___x_2432_);
return v___x_2433_;
}
else
{
if (v___x_2431_ == 0)
{
lean_object* v___x_2434_; lean_object* v___x_2435_; 
lean_inc(v_toPure_2428_);
lean_dec_ref(v_vs_2427_);
lean_dec(v_p_2410_);
lean_dec_ref(v_inst_2409_);
v___x_2434_ = lean_box(v___x_2431_);
v___x_2435_ = lean_apply_2(v_toPure_2428_, lean_box(0), v___x_2434_);
return v___x_2435_;
}
else
{
size_t v___x_2436_; size_t v___x_2437_; lean_object* v___x_2438_; 
v___x_2436_ = ((size_t)0ULL);
v___x_2437_ = lean_usize_of_nat(v___x_2430_);
v___x_2438_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2409_, v_p_2410_, v_vs_2427_, v___x_2436_, v___x_2437_);
return v___x_2438_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___redArg___lam__0(lean_object* v_inst_2439_, lean_object* v_p_2440_, lean_object* v_c_2441_){
_start:
{
lean_object* v___x_2442_; 
v___x_2442_ = l_Lean_PersistentArray_anyMAux___redArg(v_inst_2439_, v_p_2440_, v_c_2441_);
return v___x_2442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux(lean_object* v_00_u03b1_2443_, lean_object* v_m_2444_, lean_object* v_inst_2445_, lean_object* v_p_2446_, lean_object* v_x_2447_){
_start:
{
lean_object* v___x_2448_; 
v___x_2448_ = l_Lean_PersistentArray_anyMAux___redArg(v_inst_2445_, v_p_2446_, v_x_2447_);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg___lam__0(lean_object* v_tail_2449_, lean_object* v_toPure_2450_, lean_object* v_inst_2451_, lean_object* v_p_2452_, uint8_t v_b_2453_){
_start:
{
if (v_b_2453_ == 0)
{
lean_object* v___x_2454_; lean_object* v___x_2455_; uint8_t v___x_2456_; 
v___x_2454_ = lean_unsigned_to_nat(0u);
v___x_2455_ = lean_array_get_size(v_tail_2449_);
v___x_2456_ = lean_nat_dec_lt(v___x_2454_, v___x_2455_);
if (v___x_2456_ == 0)
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
lean_dec(v_p_2452_);
lean_dec_ref(v_inst_2451_);
lean_dec_ref(v_tail_2449_);
v___x_2457_ = lean_box(v___x_2456_);
v___x_2458_ = lean_apply_2(v_toPure_2450_, lean_box(0), v___x_2457_);
return v___x_2458_;
}
else
{
if (v___x_2456_ == 0)
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
lean_dec(v_p_2452_);
lean_dec_ref(v_inst_2451_);
lean_dec_ref(v_tail_2449_);
v___x_2459_ = lean_box(v___x_2456_);
v___x_2460_ = lean_apply_2(v_toPure_2450_, lean_box(0), v___x_2459_);
return v___x_2460_;
}
else
{
size_t v___x_2461_; size_t v___x_2462_; lean_object* v___x_2463_; 
lean_dec(v_toPure_2450_);
v___x_2461_ = ((size_t)0ULL);
v___x_2462_ = lean_usize_of_nat(v___x_2455_);
v___x_2463_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2451_, v_p_2452_, v_tail_2449_, v___x_2461_, v___x_2462_);
return v___x_2463_;
}
}
}
else
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
lean_dec(v_p_2452_);
lean_dec_ref(v_inst_2451_);
lean_dec_ref(v_tail_2449_);
v___x_2464_ = lean_box(v_b_2453_);
v___x_2465_ = lean_apply_2(v_toPure_2450_, lean_box(0), v___x_2464_);
return v___x_2465_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg___lam__0___boxed(lean_object* v_tail_2466_, lean_object* v_toPure_2467_, lean_object* v_inst_2468_, lean_object* v_p_2469_, lean_object* v_b_2470_){
_start:
{
uint8_t v_b_boxed_2471_; lean_object* v_res_2472_; 
v_b_boxed_2471_ = lean_unbox(v_b_2470_);
v_res_2472_ = l_Lean_PersistentArray_anyM___redArg___lam__0(v_tail_2466_, v_toPure_2467_, v_inst_2468_, v_p_2469_, v_b_boxed_2471_);
return v_res_2472_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg(lean_object* v_inst_2473_, lean_object* v_t_2474_, lean_object* v_p_2475_){
_start:
{
lean_object* v_toApplicative_2476_; lean_object* v_toBind_2477_; lean_object* v_root_2478_; lean_object* v_tail_2479_; lean_object* v_toPure_2480_; lean_object* v___x_2481_; lean_object* v___f_2482_; lean_object* v___x_2483_; 
v_toApplicative_2476_ = lean_ctor_get(v_inst_2473_, 0);
v_toBind_2477_ = lean_ctor_get(v_inst_2473_, 1);
lean_inc(v_toBind_2477_);
v_root_2478_ = lean_ctor_get(v_t_2474_, 0);
lean_inc_ref(v_root_2478_);
v_tail_2479_ = lean_ctor_get(v_t_2474_, 1);
lean_inc_ref(v_tail_2479_);
lean_dec_ref(v_t_2474_);
v_toPure_2480_ = lean_ctor_get(v_toApplicative_2476_, 1);
lean_inc(v_toPure_2480_);
lean_inc(v_p_2475_);
lean_inc_ref(v_inst_2473_);
v___x_2481_ = l_Lean_PersistentArray_anyMAux___redArg(v_inst_2473_, v_p_2475_, v_root_2478_);
v___f_2482_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_anyM___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2482_, 0, v_tail_2479_);
lean_closure_set(v___f_2482_, 1, v_toPure_2480_);
lean_closure_set(v___f_2482_, 2, v_inst_2473_);
lean_closure_set(v___f_2482_, 3, v_p_2475_);
v___x_2483_ = lean_apply_4(v_toBind_2477_, lean_box(0), lean_box(0), v___x_2481_, v___f_2482_);
return v___x_2483_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM(lean_object* v_00_u03b1_2484_, lean_object* v_m_2485_, lean_object* v_inst_2486_, lean_object* v_t_2487_, lean_object* v_p_2488_){
_start:
{
lean_object* v___x_2489_; 
v___x_2489_ = l_Lean_PersistentArray_anyM___redArg(v_inst_2486_, v_t_2487_, v_p_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__0(lean_object* v_toPure_2490_, uint8_t v_b_2491_){
_start:
{
if (v_b_2491_ == 0)
{
uint8_t v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2492_ = 1;
v___x_2493_ = lean_box(v___x_2492_);
v___x_2494_ = lean_apply_2(v_toPure_2490_, lean_box(0), v___x_2493_);
return v___x_2494_;
}
else
{
uint8_t v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; 
v___x_2495_ = 0;
v___x_2496_ = lean_box(v___x_2495_);
v___x_2497_ = lean_apply_2(v_toPure_2490_, lean_box(0), v___x_2496_);
return v___x_2497_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__0___boxed(lean_object* v_toPure_2498_, lean_object* v_b_2499_){
_start:
{
uint8_t v_b_boxed_2500_; lean_object* v_res_2501_; 
v_b_boxed_2500_ = lean_unbox(v_b_2499_);
v_res_2501_ = l_Lean_PersistentArray_allM___redArg___lam__0(v_toPure_2498_, v_b_boxed_2500_);
return v_res_2501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__1(lean_object* v_p_2502_, lean_object* v_toBind_2503_, lean_object* v___f_2504_, lean_object* v_v_2505_){
_start:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2506_ = lean_apply_1(v_p_2502_, v_v_2505_);
v___x_2507_ = lean_apply_4(v_toBind_2503_, lean_box(0), lean_box(0), v___x_2506_, v___f_2504_);
return v___x_2507_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg(lean_object* v_inst_2508_, lean_object* v_a_2509_, lean_object* v_p_2510_){
_start:
{
lean_object* v_toApplicative_2511_; lean_object* v_toBind_2512_; lean_object* v_toPure_2513_; lean_object* v___f_2514_; lean_object* v___f_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; 
v_toApplicative_2511_ = lean_ctor_get(v_inst_2508_, 0);
v_toBind_2512_ = lean_ctor_get(v_inst_2508_, 1);
lean_inc_n(v_toBind_2512_, 2);
v_toPure_2513_ = lean_ctor_get(v_toApplicative_2511_, 1);
lean_inc(v_toPure_2513_);
v___f_2514_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2514_, 0, v_toPure_2513_);
lean_inc_ref(v___f_2514_);
v___f_2515_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_allM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2515_, 0, v_p_2510_);
lean_closure_set(v___f_2515_, 1, v_toBind_2512_);
lean_closure_set(v___f_2515_, 2, v___f_2514_);
v___x_2516_ = l_Lean_PersistentArray_anyM___redArg(v_inst_2508_, v_a_2509_, v___f_2515_);
v___x_2517_ = lean_apply_4(v_toBind_2512_, lean_box(0), lean_box(0), v___x_2516_, v___f_2514_);
return v___x_2517_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM(lean_object* v_00_u03b1_2518_, lean_object* v_m_2519_, lean_object* v_inst_2520_, lean_object* v_a_2521_, lean_object* v_p_2522_){
_start:
{
lean_object* v_toApplicative_2523_; lean_object* v_toBind_2524_; lean_object* v_toPure_2525_; lean_object* v___f_2526_; lean_object* v___f_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; 
v_toApplicative_2523_ = lean_ctor_get(v_inst_2520_, 0);
v_toBind_2524_ = lean_ctor_get(v_inst_2520_, 1);
lean_inc_n(v_toBind_2524_, 2);
v_toPure_2525_ = lean_ctor_get(v_toApplicative_2523_, 1);
lean_inc(v_toPure_2525_);
v___f_2526_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2526_, 0, v_toPure_2525_);
lean_inc_ref(v___f_2526_);
v___f_2527_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_allM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2527_, 0, v_p_2522_);
lean_closure_set(v___f_2527_, 1, v_toBind_2524_);
lean_closure_set(v___f_2527_, 2, v___f_2526_);
v___x_2528_ = l_Lean_PersistentArray_anyM___redArg(v_inst_2520_, v_a_2521_, v___f_2527_);
v___x_2529_ = lean_apply_4(v_toBind_2524_, lean_box(0), lean_box(0), v___x_2528_, v___f_2526_);
return v___x_2529_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_any___redArg___lam__0(lean_object* v_p_2530_, lean_object* v_x_2531_){
_start:
{
lean_object* v___x_2532_; uint8_t v___x_2533_; 
v___x_2532_ = lean_apply_1(v_p_2530_, v_x_2531_);
v___x_2533_ = lean_unbox(v___x_2532_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___redArg___lam__0___boxed(lean_object* v_p_2534_, lean_object* v_x_2535_){
_start:
{
uint8_t v_res_2536_; lean_object* v_r_2537_; 
v_res_2536_ = l_Lean_PersistentArray_any___redArg___lam__0(v_p_2534_, v_x_2535_);
v_r_2537_ = lean_box(v_res_2536_);
return v_r_2537_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___redArg(lean_object* v_a_2538_, lean_object* v_p_2539_){
_start:
{
lean_object* v___f_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___f_2540_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2540_, 0, v_p_2539_);
v___x_2541_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2542_ = l_Lean_PersistentArray_anyM___redArg(v___x_2541_, v_a_2538_, v___f_2540_);
return v___x_2542_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_any(lean_object* v_00_u03b1_2543_, lean_object* v_a_2544_, lean_object* v_p_2545_){
_start:
{
lean_object* v___f_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; uint8_t v___x_2549_; 
v___f_2546_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2546_, 0, v_p_2545_);
v___x_2547_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2548_ = l_Lean_PersistentArray_anyM___redArg(v___x_2547_, v_a_2544_, v___f_2546_);
v___x_2549_ = lean_unbox(v___x_2548_);
lean_dec(v___x_2548_);
return v___x_2549_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___boxed(lean_object* v_00_u03b1_2550_, lean_object* v_a_2551_, lean_object* v_p_2552_){
_start:
{
uint8_t v_res_2553_; lean_object* v_r_2554_; 
v_res_2553_ = l_Lean_PersistentArray_any(v_00_u03b1_2550_, v_a_2551_, v_p_2552_);
v_r_2554_ = lean_box(v_res_2553_);
return v_r_2554_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all___redArg___lam__0(lean_object* v_p_2555_, lean_object* v_x_2556_){
_start:
{
lean_object* v___x_2557_; uint8_t v___x_2558_; 
v___x_2557_ = lean_apply_1(v_p_2555_, v_x_2556_);
v___x_2558_ = lean_unbox(v___x_2557_);
if (v___x_2558_ == 0)
{
uint8_t v___x_2559_; 
v___x_2559_ = 1;
return v___x_2559_;
}
else
{
uint8_t v___x_2560_; 
v___x_2560_ = 0;
return v___x_2560_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___redArg___lam__0___boxed(lean_object* v_p_2561_, lean_object* v_x_2562_){
_start:
{
uint8_t v_res_2563_; lean_object* v_r_2564_; 
v_res_2563_ = l_Lean_PersistentArray_all___redArg___lam__0(v_p_2561_, v_x_2562_);
v_r_2564_ = lean_box(v_res_2563_);
return v_r_2564_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all___redArg(lean_object* v_a_2565_, lean_object* v_p_2566_){
_start:
{
lean_object* v___f_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; uint8_t v___x_2570_; 
v___f_2567_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_all___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2567_, 0, v_p_2566_);
v___x_2568_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2569_ = l_Lean_PersistentArray_anyM___redArg(v___x_2568_, v_a_2565_, v___f_2567_);
v___x_2570_ = lean_unbox(v___x_2569_);
lean_dec(v___x_2569_);
if (v___x_2570_ == 0)
{
uint8_t v___x_2571_; 
v___x_2571_ = 1;
return v___x_2571_;
}
else
{
uint8_t v___x_2572_; 
v___x_2572_ = 0;
return v___x_2572_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___redArg___boxed(lean_object* v_a_2573_, lean_object* v_p_2574_){
_start:
{
uint8_t v_res_2575_; lean_object* v_r_2576_; 
v_res_2575_ = l_Lean_PersistentArray_all___redArg(v_a_2573_, v_p_2574_);
v_r_2576_ = lean_box(v_res_2575_);
return v_r_2576_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all(lean_object* v_00_u03b1_2577_, lean_object* v_a_2578_, lean_object* v_p_2579_){
_start:
{
lean_object* v___f_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; uint8_t v___x_2583_; 
v___f_2580_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_all___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2580_, 0, v_p_2579_);
v___x_2581_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2582_ = l_Lean_PersistentArray_anyM___redArg(v___x_2581_, v_a_2578_, v___f_2580_);
v___x_2583_ = lean_unbox(v___x_2582_);
lean_dec(v___x_2582_);
if (v___x_2583_ == 0)
{
uint8_t v___x_2584_; 
v___x_2584_ = 1;
return v___x_2584_;
}
else
{
uint8_t v___x_2585_; 
v___x_2585_ = 0;
return v___x_2585_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___boxed(lean_object* v_00_u03b1_2586_, lean_object* v_a_2587_, lean_object* v_p_2588_){
_start:
{
uint8_t v_res_2589_; lean_object* v_r_2590_; 
v_res_2589_ = l_Lean_PersistentArray_all(v_00_u03b1_2586_, v_a_2587_, v_p_2588_);
v_r_2590_ = lean_box(v_res_2589_);
return v_r_2590_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__0(lean_object* v_cs_2591_){
_start:
{
lean_object* v___x_2592_; 
v___x_2592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2592_, 0, v_cs_2591_);
return v___x_2592_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__2(lean_object* v_vs_2593_){
_start:
{
lean_object* v___x_2594_; 
v___x_2594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2594_, 0, v_vs_2593_);
return v___x_2594_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg(lean_object* v_inst_2597_, lean_object* v_f_2598_, lean_object* v_x_2599_){
_start:
{
if (lean_ptr_tag(v_x_2599_) == 0)
{
lean_object* v_toApplicative_2600_; lean_object* v_toFunctor_2601_; lean_object* v_cs_2602_; lean_object* v_map_2603_; lean_object* v___f_2604_; lean_object* v___f_2605_; size_t v_sz_2606_; size_t v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v_toApplicative_2600_ = lean_ctor_get(v_inst_2597_, 0);
v_toFunctor_2601_ = lean_ctor_get(v_toApplicative_2600_, 0);
v_cs_2602_ = lean_ctor_get(v_x_2599_, 0);
lean_inc_ref(v_cs_2602_);
lean_dec_ref_known(v_x_2599_, 1);
v_map_2603_ = lean_ctor_get(v_toFunctor_2601_, 0);
lean_inc(v_map_2603_);
v___f_2604_ = ((lean_object*)(l_Lean_PersistentArray_mapMAux___redArg___closed__0));
lean_inc_ref(v_inst_2597_);
v___f_2605_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_mapMAux___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2605_, 0, v_inst_2597_);
lean_closure_set(v___f_2605_, 1, v_f_2598_);
v_sz_2606_ = lean_array_size(v_cs_2602_);
v___x_2607_ = ((size_t)0ULL);
v___x_2608_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2597_, v___f_2605_, v_sz_2606_, v___x_2607_, v_cs_2602_);
v___x_2609_ = lean_apply_4(v_map_2603_, lean_box(0), lean_box(0), v___f_2604_, v___x_2608_);
return v___x_2609_;
}
else
{
lean_object* v_toApplicative_2610_; lean_object* v_toFunctor_2611_; lean_object* v_vs_2612_; lean_object* v_map_2613_; lean_object* v___f_2614_; size_t v_sz_2615_; size_t v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; 
v_toApplicative_2610_ = lean_ctor_get(v_inst_2597_, 0);
v_toFunctor_2611_ = lean_ctor_get(v_toApplicative_2610_, 0);
v_vs_2612_ = lean_ctor_get(v_x_2599_, 0);
lean_inc_ref(v_vs_2612_);
lean_dec_ref_known(v_x_2599_, 1);
v_map_2613_ = lean_ctor_get(v_toFunctor_2611_, 0);
lean_inc(v_map_2613_);
v___f_2614_ = ((lean_object*)(l_Lean_PersistentArray_mapMAux___redArg___closed__1));
v_sz_2615_ = lean_array_size(v_vs_2612_);
v___x_2616_ = ((size_t)0ULL);
v___x_2617_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2597_, v_f_2598_, v_sz_2615_, v___x_2616_, v_vs_2612_);
v___x_2618_ = lean_apply_4(v_map_2613_, lean_box(0), lean_box(0), v___f_2614_, v___x_2617_);
return v___x_2618_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__1(lean_object* v_inst_2619_, lean_object* v_f_2620_, lean_object* v_c_2621_){
_start:
{
lean_object* v___x_2622_; 
v___x_2622_ = l_Lean_PersistentArray_mapMAux___redArg(v_inst_2619_, v_f_2620_, v_c_2621_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux(lean_object* v_00_u03b1_2623_, lean_object* v_m_2624_, lean_object* v_inst_2625_, lean_object* v_00_u03b2_2626_, lean_object* v_f_2627_, lean_object* v_x_2628_){
_start:
{
lean_object* v___x_2629_; 
v___x_2629_ = l_Lean_PersistentArray_mapMAux___redArg(v_inst_2625_, v_f_2627_, v_x_2628_);
return v___x_2629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__0(lean_object* v_root_2630_, lean_object* v_size_2631_, size_t v_shift_2632_, lean_object* v_tailOff_2633_, lean_object* v_toPure_2634_, lean_object* v_tail_2635_){
_start:
{
lean_object* v___x_2636_; lean_object* v___x_2637_; 
v___x_2636_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2636_, 0, v_root_2630_);
lean_ctor_set(v___x_2636_, 1, v_tail_2635_);
lean_ctor_set(v___x_2636_, 2, v_size_2631_);
lean_ctor_set(v___x_2636_, 3, v_tailOff_2633_);
lean_ctor_set_usize(v___x_2636_, 4, v_shift_2632_);
v___x_2637_ = lean_apply_2(v_toPure_2634_, lean_box(0), v___x_2636_);
return v___x_2637_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__0___boxed(lean_object* v_root_2638_, lean_object* v_size_2639_, lean_object* v_shift_2640_, lean_object* v_tailOff_2641_, lean_object* v_toPure_2642_, lean_object* v_tail_2643_){
_start:
{
size_t v_shift_boxed_2644_; lean_object* v_res_2645_; 
v_shift_boxed_2644_ = lean_unbox_usize(v_shift_2640_);
lean_dec(v_shift_2640_);
v_res_2645_ = l_Lean_PersistentArray_mapM___redArg___lam__0(v_root_2638_, v_size_2639_, v_shift_boxed_2644_, v_tailOff_2641_, v_toPure_2642_, v_tail_2643_);
return v_res_2645_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__1(lean_object* v_size_2646_, size_t v_shift_2647_, lean_object* v_tailOff_2648_, lean_object* v_toPure_2649_, lean_object* v_tail_2650_, lean_object* v_inst_2651_, lean_object* v_f_2652_, lean_object* v_toBind_2653_, lean_object* v_root_2654_){
_start:
{
lean_object* v___x_2655_; lean_object* v___f_2656_; size_t v_sz_2657_; size_t v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; 
v___x_2655_ = lean_box_usize(v_shift_2647_);
v___f_2656_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_mapM___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2656_, 0, v_root_2654_);
lean_closure_set(v___f_2656_, 1, v_size_2646_);
lean_closure_set(v___f_2656_, 2, v___x_2655_);
lean_closure_set(v___f_2656_, 3, v_tailOff_2648_);
lean_closure_set(v___f_2656_, 4, v_toPure_2649_);
v_sz_2657_ = lean_array_size(v_tail_2650_);
v___x_2658_ = ((size_t)0ULL);
v___x_2659_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2651_, v_f_2652_, v_sz_2657_, v___x_2658_, v_tail_2650_);
v___x_2660_ = lean_apply_4(v_toBind_2653_, lean_box(0), lean_box(0), v___x_2659_, v___f_2656_);
return v___x_2660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__1___boxed(lean_object* v_size_2661_, lean_object* v_shift_2662_, lean_object* v_tailOff_2663_, lean_object* v_toPure_2664_, lean_object* v_tail_2665_, lean_object* v_inst_2666_, lean_object* v_f_2667_, lean_object* v_toBind_2668_, lean_object* v_root_2669_){
_start:
{
size_t v_shift_boxed_2670_; lean_object* v_res_2671_; 
v_shift_boxed_2670_ = lean_unbox_usize(v_shift_2662_);
lean_dec(v_shift_2662_);
v_res_2671_ = l_Lean_PersistentArray_mapM___redArg___lam__1(v_size_2661_, v_shift_boxed_2670_, v_tailOff_2663_, v_toPure_2664_, v_tail_2665_, v_inst_2666_, v_f_2667_, v_toBind_2668_, v_root_2669_);
return v_res_2671_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg(lean_object* v_inst_2672_, lean_object* v_f_2673_, lean_object* v_t_2674_){
_start:
{
lean_object* v_toApplicative_2675_; lean_object* v_toBind_2676_; lean_object* v_root_2677_; lean_object* v_tail_2678_; lean_object* v_size_2679_; size_t v_shift_2680_; lean_object* v_tailOff_2681_; lean_object* v_toPure_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___f_2685_; lean_object* v___x_2686_; 
v_toApplicative_2675_ = lean_ctor_get(v_inst_2672_, 0);
v_toBind_2676_ = lean_ctor_get(v_inst_2672_, 1);
lean_inc_n(v_toBind_2676_, 2);
v_root_2677_ = lean_ctor_get(v_t_2674_, 0);
lean_inc_ref(v_root_2677_);
v_tail_2678_ = lean_ctor_get(v_t_2674_, 1);
lean_inc_ref(v_tail_2678_);
v_size_2679_ = lean_ctor_get(v_t_2674_, 2);
lean_inc(v_size_2679_);
v_shift_2680_ = lean_ctor_get_usize(v_t_2674_, 4);
v_tailOff_2681_ = lean_ctor_get(v_t_2674_, 3);
lean_inc(v_tailOff_2681_);
lean_dec_ref(v_t_2674_);
v_toPure_2682_ = lean_ctor_get(v_toApplicative_2675_, 1);
lean_inc(v_toPure_2682_);
lean_inc(v_f_2673_);
lean_inc_ref(v_inst_2672_);
v___x_2683_ = l_Lean_PersistentArray_mapMAux___redArg(v_inst_2672_, v_f_2673_, v_root_2677_);
v___x_2684_ = lean_box_usize(v_shift_2680_);
v___f_2685_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_mapM___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_2685_, 0, v_size_2679_);
lean_closure_set(v___f_2685_, 1, v___x_2684_);
lean_closure_set(v___f_2685_, 2, v_tailOff_2681_);
lean_closure_set(v___f_2685_, 3, v_toPure_2682_);
lean_closure_set(v___f_2685_, 4, v_tail_2678_);
lean_closure_set(v___f_2685_, 5, v_inst_2672_);
lean_closure_set(v___f_2685_, 6, v_f_2673_);
lean_closure_set(v___f_2685_, 7, v_toBind_2676_);
v___x_2686_ = lean_apply_4(v_toBind_2676_, lean_box(0), lean_box(0), v___x_2683_, v___f_2685_);
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM(lean_object* v_00_u03b1_2687_, lean_object* v_m_2688_, lean_object* v_inst_2689_, lean_object* v_00_u03b2_2690_, lean_object* v_f_2691_, lean_object* v_t_2692_){
_start:
{
lean_object* v___x_2693_; 
v___x_2693_ = l_Lean_PersistentArray_mapM___redArg(v_inst_2689_, v_f_2691_, v_t_2692_);
return v___x_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map___redArg___lam__0(lean_object* v_f_2694_, lean_object* v_x_2695_){
_start:
{
lean_object* v___x_2696_; 
v___x_2696_ = lean_apply_1(v_f_2694_, v_x_2695_);
return v___x_2696_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map___redArg(lean_object* v_f_2697_, lean_object* v_t_2698_){
_start:
{
lean_object* v___f_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___f_2699_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2699_, 0, v_f_2697_);
v___x_2700_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2701_ = l_Lean_PersistentArray_mapM___redArg(v___x_2700_, v___f_2699_, v_t_2698_);
return v___x_2701_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map(lean_object* v_00_u03b1_2702_, lean_object* v_00_u03b2_2703_, lean_object* v_f_2704_, lean_object* v_t_2705_){
_start:
{
lean_object* v___f_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; 
v___f_2706_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2706_, 0, v_f_2704_);
v___x_2707_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2708_ = l_Lean_PersistentArray_mapM___redArg(v___x_2707_, v___f_2706_, v_t_2705_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___redArg(lean_object* v_x_2709_, lean_object* v_x_2710_, lean_object* v_x_2711_){
_start:
{
if (lean_ptr_tag(v_x_2709_) == 0)
{
lean_object* v_cs_2712_; lean_object* v_numNodes_2713_; lean_object* v_depth_2714_; lean_object* v_tailSize_2715_; lean_object* v___x_2717_; uint8_t v_isShared_2718_; uint8_t v_isSharedCheck_2733_; 
v_cs_2712_ = lean_ctor_get(v_x_2709_, 0);
v_numNodes_2713_ = lean_ctor_get(v_x_2710_, 0);
v_depth_2714_ = lean_ctor_get(v_x_2710_, 1);
v_tailSize_2715_ = lean_ctor_get(v_x_2710_, 2);
v_isSharedCheck_2733_ = !lean_is_exclusive(v_x_2710_);
if (v_isSharedCheck_2733_ == 0)
{
v___x_2717_ = v_x_2710_;
v_isShared_2718_ = v_isSharedCheck_2733_;
goto v_resetjp_2716_;
}
else
{
lean_inc(v_tailSize_2715_);
lean_inc(v_depth_2714_);
lean_inc(v_numNodes_2713_);
lean_dec(v_x_2710_);
v___x_2717_ = lean_box(0);
v_isShared_2718_ = v_isSharedCheck_2733_;
goto v_resetjp_2716_;
}
v_resetjp_2716_:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___y_2722_; uint8_t v___x_2732_; 
v___x_2719_ = lean_unsigned_to_nat(1u);
v___x_2720_ = lean_nat_add(v_numNodes_2713_, v___x_2719_);
lean_dec(v_numNodes_2713_);
v___x_2732_ = lean_nat_dec_le(v_x_2711_, v_depth_2714_);
if (v___x_2732_ == 0)
{
lean_dec(v_depth_2714_);
lean_inc(v_x_2711_);
v___y_2722_ = v_x_2711_;
goto v___jp_2721_;
}
else
{
v___y_2722_ = v_depth_2714_;
goto v___jp_2721_;
}
v___jp_2721_:
{
lean_object* v___x_2724_; 
if (v_isShared_2718_ == 0)
{
lean_ctor_set(v___x_2717_, 1, v___y_2722_);
lean_ctor_set(v___x_2717_, 0, v___x_2720_);
v___x_2724_ = v___x_2717_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v___x_2720_);
lean_ctor_set(v_reuseFailAlloc_2731_, 1, v___y_2722_);
lean_ctor_set(v_reuseFailAlloc_2731_, 2, v_tailSize_2715_);
v___x_2724_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; uint8_t v___x_2727_; 
v___x_2725_ = lean_unsigned_to_nat(0u);
v___x_2726_ = lean_array_get_size(v_cs_2712_);
v___x_2727_ = lean_nat_dec_lt(v___x_2725_, v___x_2726_);
if (v___x_2727_ == 0)
{
lean_dec(v_x_2711_);
return v___x_2724_;
}
else
{
size_t v___x_2728_; size_t v___x_2729_; lean_object* v___x_2730_; 
v___x_2728_ = ((size_t)0ULL);
v___x_2729_ = lean_usize_of_nat(v___x_2726_);
v___x_2730_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(v_x_2711_, v_cs_2712_, v___x_2728_, v___x_2729_, v___x_2724_);
lean_dec(v_x_2711_);
return v___x_2730_;
}
}
}
}
}
else
{
lean_object* v_numNodes_2734_; lean_object* v_depth_2735_; lean_object* v_tailSize_2736_; lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2749_; 
v_numNodes_2734_ = lean_ctor_get(v_x_2710_, 0);
v_depth_2735_ = lean_ctor_get(v_x_2710_, 1);
v_tailSize_2736_ = lean_ctor_get(v_x_2710_, 2);
v_isSharedCheck_2749_ = !lean_is_exclusive(v_x_2710_);
if (v_isSharedCheck_2749_ == 0)
{
v___x_2738_ = v_x_2710_;
v_isShared_2739_ = v_isSharedCheck_2749_;
goto v_resetjp_2737_;
}
else
{
lean_inc(v_tailSize_2736_);
lean_inc(v_depth_2735_);
lean_inc(v_numNodes_2734_);
lean_dec(v_x_2710_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2749_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; uint8_t v___x_2742_; 
v___x_2740_ = lean_unsigned_to_nat(1u);
v___x_2741_ = lean_nat_add(v_numNodes_2734_, v___x_2740_);
lean_dec(v_numNodes_2734_);
v___x_2742_ = lean_nat_dec_le(v_x_2711_, v_depth_2735_);
if (v___x_2742_ == 0)
{
lean_object* v___x_2744_; 
lean_dec(v_depth_2735_);
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 1, v_x_2711_);
lean_ctor_set(v___x_2738_, 0, v___x_2741_);
v___x_2744_ = v___x_2738_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v_x_2711_);
lean_ctor_set(v_reuseFailAlloc_2745_, 2, v_tailSize_2736_);
v___x_2744_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
return v___x_2744_;
}
}
else
{
lean_object* v___x_2747_; 
lean_dec(v_x_2711_);
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 0, v___x_2741_);
v___x_2747_ = v___x_2738_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2748_, 1, v_depth_2735_);
lean_ctor_set(v_reuseFailAlloc_2748_, 2, v_tailSize_2736_);
v___x_2747_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
return v___x_2747_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(lean_object* v_x_2750_, lean_object* v_as_2751_, size_t v_i_2752_, size_t v_stop_2753_, lean_object* v_b_2754_){
_start:
{
uint8_t v___x_2755_; 
v___x_2755_ = lean_usize_dec_eq(v_i_2752_, v_stop_2753_);
if (v___x_2755_ == 0)
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; size_t v___x_2760_; size_t v___x_2761_; 
v___x_2756_ = lean_array_uget_borrowed(v_as_2751_, v_i_2752_);
v___x_2757_ = lean_unsigned_to_nat(1u);
v___x_2758_ = lean_nat_add(v_x_2750_, v___x_2757_);
v___x_2759_ = l_Lean_PersistentArray_collectStats___redArg(v___x_2756_, v_b_2754_, v___x_2758_);
v___x_2760_ = ((size_t)1ULL);
v___x_2761_ = lean_usize_add(v_i_2752_, v___x_2760_);
v_i_2752_ = v___x_2761_;
v_b_2754_ = v___x_2759_;
goto _start;
}
else
{
return v_b_2754_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg___boxed(lean_object* v_x_2763_, lean_object* v_as_2764_, lean_object* v_i_2765_, lean_object* v_stop_2766_, lean_object* v_b_2767_){
_start:
{
size_t v_i_boxed_2768_; size_t v_stop_boxed_2769_; lean_object* v_res_2770_; 
v_i_boxed_2768_ = lean_unbox_usize(v_i_2765_);
lean_dec(v_i_2765_);
v_stop_boxed_2769_ = lean_unbox_usize(v_stop_2766_);
lean_dec(v_stop_2766_);
v_res_2770_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(v_x_2763_, v_as_2764_, v_i_boxed_2768_, v_stop_boxed_2769_, v_b_2767_);
lean_dec_ref(v_as_2764_);
lean_dec(v_x_2763_);
return v_res_2770_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___redArg___boxed(lean_object* v_x_2771_, lean_object* v_x_2772_, lean_object* v_x_2773_){
_start:
{
lean_object* v_res_2774_; 
v_res_2774_ = l_Lean_PersistentArray_collectStats___redArg(v_x_2771_, v_x_2772_, v_x_2773_);
lean_dec_ref(v_x_2771_);
return v_res_2774_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats(lean_object* v_00_u03b1_2775_, lean_object* v_x_2776_, lean_object* v_x_2777_, lean_object* v_x_2778_){
_start:
{
lean_object* v___x_2779_; 
v___x_2779_ = l_Lean_PersistentArray_collectStats___redArg(v_x_2776_, v_x_2777_, v_x_2778_);
return v___x_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___boxed(lean_object* v_00_u03b1_2780_, lean_object* v_x_2781_, lean_object* v_x_2782_, lean_object* v_x_2783_){
_start:
{
lean_object* v_res_2784_; 
v_res_2784_ = l_Lean_PersistentArray_collectStats(v_00_u03b1_2780_, v_x_2781_, v_x_2782_, v_x_2783_);
lean_dec_ref(v_x_2781_);
return v_res_2784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0(lean_object* v_00_u03b1_2785_, lean_object* v_x_2786_, lean_object* v_as_2787_, size_t v_i_2788_, size_t v_stop_2789_, lean_object* v_b_2790_){
_start:
{
lean_object* v___x_2791_; 
v___x_2791_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(v_x_2786_, v_as_2787_, v_i_2788_, v_stop_2789_, v_b_2790_);
return v___x_2791_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___boxed(lean_object* v_00_u03b1_2792_, lean_object* v_x_2793_, lean_object* v_as_2794_, lean_object* v_i_2795_, lean_object* v_stop_2796_, lean_object* v_b_2797_){
_start:
{
size_t v_i_boxed_2798_; size_t v_stop_boxed_2799_; lean_object* v_res_2800_; 
v_i_boxed_2798_ = lean_unbox_usize(v_i_2795_);
lean_dec(v_i_2795_);
v_stop_boxed_2799_ = lean_unbox_usize(v_stop_2796_);
lean_dec(v_stop_2796_);
v_res_2800_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0(v_00_u03b1_2792_, v_x_2793_, v_as_2794_, v_i_boxed_2798_, v_stop_boxed_2799_, v_b_2797_);
lean_dec_ref(v_as_2794_);
lean_dec(v_x_2793_);
return v_res_2800_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___redArg(lean_object* v_r_2801_){
_start:
{
lean_object* v_root_2802_; lean_object* v_tail_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; 
v_root_2802_ = lean_ctor_get(v_r_2801_, 0);
v_tail_2803_ = lean_ctor_get(v_r_2801_, 1);
v___x_2804_ = lean_unsigned_to_nat(0u);
v___x_2805_ = lean_array_get_size(v_tail_2803_);
v___x_2806_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2806_, 0, v___x_2804_);
lean_ctor_set(v___x_2806_, 1, v___x_2804_);
lean_ctor_set(v___x_2806_, 2, v___x_2805_);
v___x_2807_ = l_Lean_PersistentArray_collectStats___redArg(v_root_2802_, v___x_2806_, v___x_2804_);
return v___x_2807_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___redArg___boxed(lean_object* v_r_2808_){
_start:
{
lean_object* v_res_2809_; 
v_res_2809_ = l_Lean_PersistentArray_stats___redArg(v_r_2808_);
lean_dec_ref(v_r_2808_);
return v_res_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats(lean_object* v_00_u03b1_2810_, lean_object* v_r_2811_){
_start:
{
lean_object* v___x_2812_; 
v___x_2812_ = l_Lean_PersistentArray_stats___redArg(v_r_2811_);
return v___x_2812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___boxed(lean_object* v_00_u03b1_2813_, lean_object* v_r_2814_){
_start:
{
lean_object* v_res_2815_; 
v_res_2815_ = l_Lean_PersistentArray_stats(v_00_u03b1_2813_, v_r_2814_);
lean_dec_ref(v_r_2814_);
return v_res_2815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_Stats_toString(lean_object* v_s_2820_){
_start:
{
lean_object* v_numNodes_2821_; lean_object* v_depth_2822_; lean_object* v_tailSize_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; 
v_numNodes_2821_ = lean_ctor_get(v_s_2820_, 0);
v_depth_2822_ = lean_ctor_get(v_s_2820_, 1);
v_tailSize_2823_ = lean_ctor_get(v_s_2820_, 2);
v___x_2824_ = ((lean_object*)(l_Lean_PersistentArray_Stats_toString___closed__0));
v___x_2825_ = l_Nat_reprFast(v_numNodes_2821_);
v___x_2826_ = lean_string_append(v___x_2824_, v___x_2825_);
lean_dec_ref(v___x_2825_);
v___x_2827_ = ((lean_object*)(l_Lean_PersistentArray_Stats_toString___closed__1));
v___x_2828_ = lean_string_append(v___x_2826_, v___x_2827_);
v___x_2829_ = l_Nat_reprFast(v_depth_2822_);
v___x_2830_ = lean_string_append(v___x_2828_, v___x_2829_);
lean_dec_ref(v___x_2829_);
v___x_2831_ = ((lean_object*)(l_Lean_PersistentArray_Stats_toString___closed__2));
v___x_2832_ = lean_string_append(v___x_2830_, v___x_2831_);
v___x_2833_ = l_Nat_reprFast(v_tailSize_2823_);
v___x_2834_ = lean_string_append(v___x_2832_, v___x_2833_);
lean_dec_ref(v___x_2833_);
v___x_2835_ = ((lean_object*)(l_Lean_PersistentArray_Stats_toString___closed__3));
v___x_2836_ = lean_string_append(v___x_2834_, v___x_2835_);
return v___x_2836_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_Stats_toString___boxed(lean_object* v_s_2837_){
_start:
{
lean_object* v_res_2838_; 
v_res_2838_ = l_Lean_PersistentArray_Stats_toString(v_s_2837_);
lean_dec_ref(v_s_2837_);
return v_res_2838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___redArg(lean_object* v_v_2841_, lean_object* v_j_2842_, lean_object* v_a_2843_){
_start:
{
lean_object* v_zero_2844_; uint8_t v_isZero_2845_; 
v_zero_2844_ = lean_unsigned_to_nat(0u);
v_isZero_2845_ = lean_nat_dec_eq(v_j_2842_, v_zero_2844_);
if (v_isZero_2845_ == 1)
{
lean_dec(v_j_2842_);
lean_dec(v_v_2841_);
return v_a_2843_;
}
else
{
lean_object* v_one_2846_; lean_object* v_n_2847_; lean_object* v___x_2848_; 
v_one_2846_ = lean_unsigned_to_nat(1u);
v_n_2847_ = lean_nat_sub(v_j_2842_, v_one_2846_);
lean_dec(v_j_2842_);
lean_inc(v_v_2841_);
v___x_2848_ = l_Lean_PersistentArray_push___redArg(v_a_2843_, v_v_2841_);
v_j_2842_ = v_n_2847_;
v_a_2843_ = v___x_2848_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkPersistentArray___redArg(lean_object* v_n_2850_, lean_object* v_v_2851_){
_start:
{
lean_object* v___x_2852_; lean_object* v___x_2853_; 
v___x_2852_ = lean_obj_once(&l_Lean_PersistentArray_empty___closed__0, &l_Lean_PersistentArray_empty___closed__0_once, _init_l_Lean_PersistentArray_empty___closed__0);
v___x_2853_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___redArg(v_v_2851_, v_n_2850_, v___x_2852_);
return v___x_2853_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPersistentArray(lean_object* v_00_u03b1_2854_, lean_object* v_n_2855_, lean_object* v_v_2856_){
_start:
{
lean_object* v___x_2857_; 
v___x_2857_ = l_Lean_mkPersistentArray___redArg(v_n_2855_, v_v_2856_);
return v___x_2857_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0(lean_object* v_00_u03b1_2858_, lean_object* v_v_2859_, lean_object* v_n_2860_, lean_object* v_j_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_){
_start:
{
lean_object* v___x_2864_; 
v___x_2864_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___redArg(v_v_2859_, v_j_2861_, v_a_2863_);
return v___x_2864_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___boxed(lean_object* v_00_u03b1_2865_, lean_object* v_v_2866_, lean_object* v_n_2867_, lean_object* v_j_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_){
_start:
{
lean_object* v_res_2871_; 
v_res_2871_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0(v_00_u03b1_2865_, v_v_2866_, v_n_2867_, v_j_2868_, v_a_2869_, v_a_2870_);
lean_dec(v_n_2867_);
return v_res_2871_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPArray___redArg(lean_object* v_n_2872_, lean_object* v_v_2873_){
_start:
{
lean_object* v___x_2874_; 
v___x_2874_ = l_Lean_mkPersistentArray___redArg(v_n_2872_, v_v_2873_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPArray(lean_object* v_00_u03b1_2875_, lean_object* v_n_2876_, lean_object* v_v_2877_){
_start:
{
lean_object* v___x_2878_; 
v___x_2878_ = l_Lean_mkPersistentArray___redArg(v_n_2876_, v_v_2877_);
return v___x_2878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop___redArg(lean_object* v_a_2879_, lean_object* v_a_2880_){
_start:
{
if (!lean_is_scalar(v_a_2879_))
{
lean_object* v_head_2881_; lean_object* v_tail_2882_; lean_object* v___x_2883_; 
v_head_2881_ = lean_ctor_get(v_a_2879_, 0);
lean_inc(v_head_2881_);
v_tail_2882_ = lean_ctor_get(v_a_2879_, 1);
lean_inc(v_tail_2882_);
lean_dec_ref_known(v_a_2879_, 2);
v___x_2883_ = l_Lean_PersistentArray_push___redArg(v_a_2880_, v_head_2881_);
v_a_2879_ = v_tail_2882_;
v_a_2880_ = v___x_2883_;
goto _start;
}
else
{
return v_a_2880_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop(lean_object* v_00_u03b1_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_){
_start:
{
lean_object* v___x_2888_; 
v___x_2888_ = l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop___redArg(v_a_2886_, v_a_2887_);
return v___x_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toPArray_x27___redArg(lean_object* v_xs_2889_){
_start:
{
lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; 
v___x_2890_ = lean_unsigned_to_nat(32u);
v___x_2891_ = lean_mk_empty_array_with_capacity(v___x_2890_);
lean_dec_ref(v___x_2891_);
v___x_2892_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___redArg___closed__1, &l_Lean_instInhabitedPersistentArray_default___redArg___closed__1_once, _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__1);
v___x_2893_ = l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop___redArg(v_xs_2889_, v___x_2892_);
return v___x_2893_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toPArray_x27(lean_object* v_00_u03b1_2894_, lean_object* v_xs_2895_){
_start:
{
lean_object* v___x_2896_; 
v___x_2896_ = l_Lean_List_toPArray_x27___redArg(v_xs_2895_);
return v___x_2896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___redArg(lean_object* v_xs_2897_){
_start:
{
lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; uint8_t v___x_2901_; 
v___x_2898_ = lean_obj_once(&l_Lean_PersistentArray_empty___closed__0, &l_Lean_PersistentArray_empty___closed__0_once, _init_l_Lean_PersistentArray_empty___closed__0);
v___x_2899_ = lean_unsigned_to_nat(0u);
v___x_2900_ = lean_array_get_size(v_xs_2897_);
v___x_2901_ = lean_nat_dec_lt(v___x_2899_, v___x_2900_);
if (v___x_2901_ == 0)
{
return v___x_2898_;
}
else
{
size_t v___x_2902_; size_t v___x_2903_; lean_object* v___x_2904_; 
v___x_2902_ = ((size_t)0ULL);
v___x_2903_ = lean_usize_of_nat(v___x_2900_);
v___x_2904_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_xs_2897_, v___x_2902_, v___x_2903_, v___x_2898_);
return v___x_2904_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___redArg___boxed(lean_object* v_xs_2905_){
_start:
{
lean_object* v_res_2906_; 
v_res_2906_ = l_Lean_Array_toPArray_x27___redArg(v_xs_2905_);
lean_dec_ref(v_xs_2905_);
return v_res_2906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27(lean_object* v_00_u03b1_2907_, lean_object* v_xs_2908_){
_start:
{
lean_object* v___x_2909_; 
v___x_2909_ = l_Lean_Array_toPArray_x27___redArg(v_xs_2908_);
return v___x_2909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___boxed(lean_object* v_00_u03b1_2910_, lean_object* v_xs_2911_){
_start:
{
lean_object* v_res_2912_; 
v_res_2912_ = l_Lean_Array_toPArray_x27(v_00_u03b1_2910_, v_xs_2911_);
lean_dec_ref(v_xs_2911_);
return v_res_2912_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Fold(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_PersistentArray(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Fold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_PersistentArray_initShift = _init_l_Lean_PersistentArray_initShift();
l_Lean_PersistentArray_branching = _init_l_Lean_PersistentArray_branching();
l_Lean_PersistentArray_tooBig = _init_l_Lean_PersistentArray_tooBig();
lean_mark_persistent(l_Lean_PersistentArray_tooBig);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_PersistentArray(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Fold(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_PersistentArray(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Fold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_PersistentArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_PersistentArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_PersistentArray(builtin);
}
#ifdef __cplusplus
}
#endif
