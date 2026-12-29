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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___boxed(lean_object*, lean_object*);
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
static const lean_array_object l_Lean_PersistentArray_map___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PersistentArray_map___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentArray_map___redArg___closed__0_value;
static const lean_ctor_object l_Lean_PersistentArray_map___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PersistentArray_map___redArg___closed__0_value)}};
static const lean_object* l_Lean_PersistentArray_map___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentArray_map___redArg___closed__1_value;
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg(lean_object* v_t_1779_){
_start:
{
lean_object* v_root_1780_; 
v_root_1780_ = lean_ctor_get(v_t_1779_, 0);
if (lean_ptr_tag(v_root_1780_) == 0)
{
lean_object* v_cs_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v___x_1784_; 
v_cs_1781_ = lean_ctor_get(v_root_1780_, 0);
v___x_1782_ = lean_array_get_size(v_cs_1781_);
v___x_1783_ = lean_unsigned_to_nat(0u);
v___x_1784_ = lean_nat_dec_eq(v___x_1782_, v___x_1783_);
return v___x_1784_;
}
else
{
uint8_t v___x_1785_; 
v___x_1785_ = 0;
return v___x_1785_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg___boxed(lean_object* v_t_1786_){
_start:
{
uint8_t v_res_1787_; lean_object* v_r_1788_; 
v_res_1787_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg(v_t_1786_);
lean_dec_ref(v_t_1786_);
v_r_1788_ = lean_box(v_res_1787_);
return v_r_1788_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_object* v_00_u03b1_1789_, lean_object* v_t_1790_){
_start:
{
uint8_t v___x_1791_; 
v___x_1791_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg(v_t_1790_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___boxed(lean_object* v_00_u03b1_1792_, lean_object* v_t_1793_){
_start:
{
uint8_t v_res_1794_; lean_object* v_r_1795_; 
v_res_1794_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(v_00_u03b1_1792_, v_t_1793_);
lean_dec_ref(v_t_1793_);
v_r_1795_ = lean_box(v_res_1794_);
return v_r_1795_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(lean_object* v_as_1796_, size_t v_i_1797_, size_t v_stop_1798_, lean_object* v_b_1799_){
_start:
{
uint8_t v___x_1800_; 
v___x_1800_ = lean_usize_dec_eq(v_i_1797_, v_stop_1798_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; lean_object* v___x_1802_; size_t v___x_1803_; size_t v___x_1804_; 
v___x_1801_ = lean_array_uget_borrowed(v_as_1796_, v_i_1797_);
lean_inc(v___x_1801_);
v___x_1802_ = lean_array_push(v_b_1799_, v___x_1801_);
v___x_1803_ = ((size_t)1ULL);
v___x_1804_ = lean_usize_add(v_i_1797_, v___x_1803_);
v_i_1797_ = v___x_1804_;
v_b_1799_ = v___x_1802_;
goto _start;
}
else
{
return v_b_1799_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg___boxed(lean_object* v_as_1806_, lean_object* v_i_1807_, lean_object* v_stop_1808_, lean_object* v_b_1809_){
_start:
{
size_t v_i_boxed_1810_; size_t v_stop_boxed_1811_; lean_object* v_res_1812_; 
v_i_boxed_1810_ = lean_unbox_usize(v_i_1807_);
lean_dec(v_i_1807_);
v_stop_boxed_1811_ = lean_unbox_usize(v_stop_1808_);
lean_dec(v_stop_1808_);
v_res_1812_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_as_1806_, v_i_boxed_1810_, v_stop_boxed_1811_, v_b_1809_);
lean_dec_ref(v_as_1806_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(lean_object* v_x_1813_, lean_object* v_x_1814_){
_start:
{
if (lean_ptr_tag(v_x_1813_) == 0)
{
lean_object* v_cs_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; uint8_t v___x_1818_; 
v_cs_1815_ = lean_ctor_get(v_x_1813_, 0);
v___x_1816_ = lean_unsigned_to_nat(0u);
v___x_1817_ = lean_array_get_size(v_cs_1815_);
v___x_1818_ = lean_nat_dec_lt(v___x_1816_, v___x_1817_);
if (v___x_1818_ == 0)
{
return v_x_1814_;
}
else
{
size_t v___x_1819_; size_t v___x_1820_; lean_object* v___x_1821_; 
v___x_1819_ = ((size_t)0ULL);
v___x_1820_ = lean_usize_of_nat(v___x_1817_);
v___x_1821_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(v_cs_1815_, v___x_1819_, v___x_1820_, v_x_1814_);
return v___x_1821_;
}
}
else
{
lean_object* v_vs_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; uint8_t v___x_1825_; 
v_vs_1822_ = lean_ctor_get(v_x_1813_, 0);
v___x_1823_ = lean_unsigned_to_nat(0u);
v___x_1824_ = lean_array_get_size(v_vs_1822_);
v___x_1825_ = lean_nat_dec_lt(v___x_1823_, v___x_1824_);
if (v___x_1825_ == 0)
{
return v_x_1814_;
}
else
{
size_t v___x_1826_; size_t v___x_1827_; lean_object* v___x_1828_; 
v___x_1826_ = ((size_t)0ULL);
v___x_1827_ = lean_usize_of_nat(v___x_1824_);
v___x_1828_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_vs_1822_, v___x_1826_, v___x_1827_, v_x_1814_);
return v___x_1828_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_as_1829_, size_t v_i_1830_, size_t v_stop_1831_, lean_object* v_b_1832_){
_start:
{
uint8_t v___x_1833_; 
v___x_1833_ = lean_usize_dec_eq(v_i_1830_, v_stop_1831_);
if (v___x_1833_ == 0)
{
lean_object* v___x_1834_; lean_object* v___x_1835_; size_t v___x_1836_; size_t v___x_1837_; 
v___x_1834_ = lean_array_uget_borrowed(v_as_1829_, v_i_1830_);
v___x_1835_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(v___x_1834_, v_b_1832_);
v___x_1836_ = ((size_t)1ULL);
v___x_1837_ = lean_usize_add(v_i_1830_, v___x_1836_);
v_i_1830_ = v___x_1837_;
v_b_1832_ = v___x_1835_;
goto _start;
}
else
{
return v_b_1832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_as_1839_, lean_object* v_i_1840_, lean_object* v_stop_1841_, lean_object* v_b_1842_){
_start:
{
size_t v_i_boxed_1843_; size_t v_stop_boxed_1844_; lean_object* v_res_1845_; 
v_i_boxed_1843_ = lean_unbox_usize(v_i_1840_);
lean_dec(v_i_1840_);
v_stop_boxed_1844_ = lean_unbox_usize(v_stop_1841_);
lean_dec(v_stop_1841_);
v_res_1845_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(v_as_1839_, v_i_boxed_1843_, v_stop_boxed_1844_, v_b_1842_);
lean_dec_ref(v_as_1839_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg___boxed(lean_object* v_x_1846_, lean_object* v_x_1847_){
_start:
{
lean_object* v_res_1848_; 
v_res_1848_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(v_x_1846_, v_x_1847_);
lean_dec_ref(v_x_1846_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(lean_object* v_x_1849_, size_t v_x_1850_, size_t v_x_1851_, lean_object* v_x_1852_){
_start:
{
if (lean_ptr_tag(v_x_1849_) == 0)
{
lean_object* v_cs_1853_; lean_object* v___x_1854_; size_t v___x_1855_; lean_object* v_j_1856_; lean_object* v___x_1857_; size_t v___x_1858_; size_t v___x_1859_; size_t v___x_1860_; size_t v___x_1861_; size_t v___x_1862_; size_t v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; uint8_t v___x_1868_; 
v_cs_1853_ = lean_ctor_get(v_x_1849_, 0);
v___x_1854_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_1855_ = lean_usize_shift_right(v_x_1850_, v_x_1851_);
v_j_1856_ = lean_usize_to_nat(v___x_1855_);
v___x_1857_ = lean_array_get_borrowed(v___x_1854_, v_cs_1853_, v_j_1856_);
v___x_1858_ = ((size_t)1ULL);
v___x_1859_ = lean_usize_shift_left(v___x_1858_, v_x_1851_);
v___x_1860_ = lean_usize_sub(v___x_1859_, v___x_1858_);
v___x_1861_ = lean_usize_land(v_x_1850_, v___x_1860_);
v___x_1862_ = ((size_t)5ULL);
v___x_1863_ = lean_usize_sub(v_x_1851_, v___x_1862_);
v___x_1864_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(v___x_1857_, v___x_1861_, v___x_1863_, v_x_1852_);
v___x_1865_ = lean_unsigned_to_nat(1u);
v___x_1866_ = lean_nat_add(v_j_1856_, v___x_1865_);
lean_dec(v_j_1856_);
v___x_1867_ = lean_array_get_size(v_cs_1853_);
v___x_1868_ = lean_nat_dec_lt(v___x_1866_, v___x_1867_);
if (v___x_1868_ == 0)
{
lean_dec(v___x_1866_);
return v___x_1864_;
}
else
{
size_t v___x_1869_; size_t v___x_1870_; lean_object* v___x_1871_; 
v___x_1869_ = lean_usize_of_nat(v___x_1866_);
lean_dec(v___x_1866_);
v___x_1870_ = lean_usize_of_nat(v___x_1867_);
v___x_1871_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(v_cs_1853_, v___x_1869_, v___x_1870_, v___x_1864_);
return v___x_1871_;
}
}
else
{
lean_object* v_vs_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; uint8_t v___x_1875_; 
v_vs_1872_ = lean_ctor_get(v_x_1849_, 0);
v___x_1873_ = lean_usize_to_nat(v_x_1850_);
v___x_1874_ = lean_array_get_size(v_vs_1872_);
v___x_1875_ = lean_nat_dec_lt(v___x_1873_, v___x_1874_);
if (v___x_1875_ == 0)
{
lean_dec(v___x_1873_);
return v_x_1852_;
}
else
{
size_t v___x_1876_; size_t v___x_1877_; lean_object* v___x_1878_; 
v___x_1876_ = lean_usize_of_nat(v___x_1873_);
lean_dec(v___x_1873_);
v___x_1877_ = lean_usize_of_nat(v___x_1874_);
v___x_1878_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_vs_1872_, v___x_1876_, v___x_1877_, v_x_1852_);
return v___x_1878_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg___boxed(lean_object* v_x_1879_, lean_object* v_x_1880_, lean_object* v_x_1881_, lean_object* v_x_1882_){
_start:
{
size_t v_x_686__boxed_1883_; size_t v_x_687__boxed_1884_; lean_object* v_res_1885_; 
v_x_686__boxed_1883_ = lean_unbox_usize(v_x_1880_);
lean_dec(v_x_1880_);
v_x_687__boxed_1884_ = lean_unbox_usize(v_x_1881_);
lean_dec(v_x_1881_);
v_res_1885_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(v_x_1879_, v_x_686__boxed_1883_, v_x_687__boxed_1884_, v_x_1882_);
lean_dec_ref(v_x_1879_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(lean_object* v_t_1886_, lean_object* v_init_1887_, lean_object* v_start_1888_){
_start:
{
lean_object* v___x_1889_; uint8_t v___x_1890_; 
v___x_1889_ = lean_unsigned_to_nat(0u);
v___x_1890_ = lean_nat_dec_eq(v_start_1888_, v___x_1889_);
if (v___x_1890_ == 0)
{
lean_object* v_root_1891_; lean_object* v_tail_1892_; size_t v_shift_1893_; lean_object* v_tailOff_1894_; uint8_t v___x_1895_; 
v_root_1891_ = lean_ctor_get(v_t_1886_, 0);
v_tail_1892_ = lean_ctor_get(v_t_1886_, 1);
v_shift_1893_ = lean_ctor_get_usize(v_t_1886_, 4);
v_tailOff_1894_ = lean_ctor_get(v_t_1886_, 3);
v___x_1895_ = lean_nat_dec_le(v_tailOff_1894_, v_start_1888_);
if (v___x_1895_ == 0)
{
size_t v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; uint8_t v___x_1899_; 
v___x_1896_ = lean_usize_of_nat(v_start_1888_);
v___x_1897_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(v_root_1891_, v___x_1896_, v_shift_1893_, v_init_1887_);
v___x_1898_ = lean_array_get_size(v_tail_1892_);
v___x_1899_ = lean_nat_dec_lt(v___x_1889_, v___x_1898_);
if (v___x_1899_ == 0)
{
return v___x_1897_;
}
else
{
size_t v___x_1900_; size_t v___x_1901_; lean_object* v___x_1902_; 
v___x_1900_ = ((size_t)0ULL);
v___x_1901_ = lean_usize_of_nat(v___x_1898_);
v___x_1902_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_tail_1892_, v___x_1900_, v___x_1901_, v___x_1897_);
return v___x_1902_;
}
}
else
{
lean_object* v___x_1903_; lean_object* v___x_1904_; uint8_t v___x_1905_; 
v___x_1903_ = lean_nat_sub(v_start_1888_, v_tailOff_1894_);
v___x_1904_ = lean_array_get_size(v_tail_1892_);
v___x_1905_ = lean_nat_dec_lt(v___x_1903_, v___x_1904_);
if (v___x_1905_ == 0)
{
lean_dec(v___x_1903_);
return v_init_1887_;
}
else
{
size_t v___x_1906_; size_t v___x_1907_; lean_object* v___x_1908_; 
v___x_1906_ = lean_usize_of_nat(v___x_1903_);
lean_dec(v___x_1903_);
v___x_1907_ = lean_usize_of_nat(v___x_1904_);
v___x_1908_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_tail_1892_, v___x_1906_, v___x_1907_, v_init_1887_);
return v___x_1908_;
}
}
}
else
{
lean_object* v_root_1909_; lean_object* v_tail_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; 
v_root_1909_ = lean_ctor_get(v_t_1886_, 0);
v_tail_1910_ = lean_ctor_get(v_t_1886_, 1);
v___x_1911_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(v_root_1909_, v_init_1887_);
v___x_1912_ = lean_array_get_size(v_tail_1910_);
v___x_1913_ = lean_nat_dec_lt(v___x_1889_, v___x_1912_);
if (v___x_1913_ == 0)
{
return v___x_1911_;
}
else
{
size_t v___x_1914_; size_t v___x_1915_; lean_object* v___x_1916_; 
v___x_1914_ = ((size_t)0ULL);
v___x_1915_ = lean_usize_of_nat(v___x_1912_);
v___x_1916_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_tail_1910_, v___x_1914_, v___x_1915_, v___x_1911_);
return v___x_1916_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg___boxed(lean_object* v_t_1917_, lean_object* v_init_1918_, lean_object* v_start_1919_){
_start:
{
lean_object* v_res_1920_; 
v_res_1920_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(v_t_1917_, v_init_1918_, v_start_1919_);
lean_dec(v_start_1919_);
lean_dec_ref(v_t_1917_);
return v_res_1920_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object* v_t_1921_){
_start:
{
uint8_t v___x_1922_; 
v___x_1922_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg(v_t_1921_);
if (v___x_1922_ == 0)
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; 
v___x_1923_ = lean_unsigned_to_nat(0u);
v___x_1924_ = ((lean_object*)(l_Lean_PersistentArray_mkNewTail___redArg___closed__0));
v___x_1925_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(v_t_1921_, v___x_1924_, v___x_1923_);
return v___x_1925_;
}
else
{
lean_object* v_tail_1926_; 
v_tail_1926_ = lean_ctor_get(v_t_1921_, 1);
lean_inc_ref(v_tail_1926_);
return v_tail_1926_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___redArg___boxed(lean_object* v_t_1927_){
_start:
{
lean_object* v_res_1928_; 
v_res_1928_ = l_Lean_PersistentArray_toArray___redArg(v_t_1927_);
lean_dec_ref(v_t_1927_);
return v_res_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray(lean_object* v_00_u03b1_1929_, lean_object* v_t_1930_){
_start:
{
lean_object* v___x_1931_; 
v___x_1931_ = l_Lean_PersistentArray_toArray___redArg(v_t_1930_);
return v___x_1931_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toArray___boxed(lean_object* v_00_u03b1_1932_, lean_object* v_t_1933_){
_start:
{
lean_object* v_res_1934_; 
v_res_1934_ = l_Lean_PersistentArray_toArray(v_00_u03b1_1932_, v_t_1933_);
lean_dec_ref(v_t_1933_);
return v_res_1934_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0(lean_object* v_00_u03b1_1935_, lean_object* v_t_1936_, lean_object* v_init_1937_, lean_object* v_start_1938_){
_start:
{
lean_object* v___x_1939_; 
v___x_1939_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___redArg(v_t_1936_, v_init_1937_, v_start_1938_);
return v___x_1939_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0___boxed(lean_object* v_00_u03b1_1940_, lean_object* v_t_1941_, lean_object* v_init_1942_, lean_object* v_start_1943_){
_start:
{
lean_object* v_res_1944_; 
v_res_1944_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0(v_00_u03b1_1940_, v_t_1941_, v_init_1942_, v_start_1943_);
lean_dec(v_start_1943_);
lean_dec_ref(v_t_1941_);
return v_res_1944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0(lean_object* v_00_u03b1_1945_, lean_object* v_x_1946_, size_t v_x_1947_, size_t v_x_1948_, lean_object* v_x_1949_){
_start:
{
lean_object* v___x_1950_; 
v___x_1950_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___redArg(v_x_1946_, v_x_1947_, v_x_1948_, v_x_1949_);
return v___x_1950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1951_, lean_object* v_x_1952_, lean_object* v_x_1953_, lean_object* v_x_1954_, lean_object* v_x_1955_){
_start:
{
size_t v_x_806__boxed_1956_; size_t v_x_807__boxed_1957_; lean_object* v_res_1958_; 
v_x_806__boxed_1956_ = lean_unbox_usize(v_x_1953_);
lean_dec(v_x_1953_);
v_x_807__boxed_1957_ = lean_unbox_usize(v_x_1954_);
lean_dec(v_x_1954_);
v_res_1958_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0(v_00_u03b1_1951_, v_x_1952_, v_x_806__boxed_1956_, v_x_807__boxed_1957_, v_x_1955_);
lean_dec_ref(v_x_1952_);
return v_res_1958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1(lean_object* v_00_u03b1_1959_, lean_object* v_as_1960_, size_t v_i_1961_, size_t v_stop_1962_, lean_object* v_b_1963_){
_start:
{
lean_object* v___x_1964_; 
v___x_1964_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___redArg(v_as_1960_, v_i_1961_, v_stop_1962_, v_b_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1965_, lean_object* v_as_1966_, lean_object* v_i_1967_, lean_object* v_stop_1968_, lean_object* v_b_1969_){
_start:
{
size_t v_i_boxed_1970_; size_t v_stop_boxed_1971_; lean_object* v_res_1972_; 
v_i_boxed_1970_ = lean_unbox_usize(v_i_1967_);
lean_dec(v_i_1967_);
v_stop_boxed_1971_ = lean_unbox_usize(v_stop_1968_);
lean_dec(v_stop_1968_);
v_res_1972_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__1(v_00_u03b1_1965_, v_as_1966_, v_i_boxed_1970_, v_stop_boxed_1971_, v_b_1969_);
lean_dec_ref(v_as_1966_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2(lean_object* v_00_u03b1_1973_, lean_object* v_x_1974_, lean_object* v_x_1975_){
_start:
{
lean_object* v___x_1976_; 
v___x_1976_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___redArg(v_x_1974_, v_x_1975_);
return v___x_1976_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1977_, lean_object* v_x_1978_, lean_object* v_x_1979_){
_start:
{
lean_object* v_res_1980_; 
v_res_1980_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__2(v_00_u03b1_1977_, v_x_1978_, v_x_1979_);
lean_dec_ref(v_x_1978_);
return v_res_1980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1981_, lean_object* v_as_1982_, size_t v_i_1983_, size_t v_stop_1984_, lean_object* v_b_1985_){
_start:
{
lean_object* v___x_1986_; 
v___x_1986_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___redArg(v_as_1982_, v_i_1983_, v_stop_1984_, v_b_1985_);
return v___x_1986_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1987_, lean_object* v_as_1988_, lean_object* v_i_1989_, lean_object* v_stop_1990_, lean_object* v_b_1991_){
_start:
{
size_t v_i_boxed_1992_; size_t v_stop_boxed_1993_; lean_object* v_res_1994_; 
v_i_boxed_1992_ = lean_unbox_usize(v_i_1989_);
lean_dec(v_i_1989_);
v_stop_boxed_1993_ = lean_unbox_usize(v_stop_1990_);
lean_dec(v_stop_1990_);
v_res_1994_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toArray_spec__0_spec__0_spec__1(v_00_u03b1_1987_, v_as_1988_, v_i_boxed_1992_, v_stop_boxed_1993_, v_b_1991_);
lean_dec_ref(v_as_1988_);
return v_res_1994_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(lean_object* v_as_1995_, size_t v_i_1996_, size_t v_stop_1997_, lean_object* v_b_1998_){
_start:
{
uint8_t v___x_1999_; 
v___x_1999_ = lean_usize_dec_eq(v_i_1996_, v_stop_1997_);
if (v___x_1999_ == 0)
{
lean_object* v___x_2000_; lean_object* v___x_2001_; size_t v___x_2002_; size_t v___x_2003_; 
v___x_2000_ = lean_array_uget_borrowed(v_as_1995_, v_i_1996_);
lean_inc(v___x_2000_);
v___x_2001_ = l_Lean_PersistentArray_push___redArg(v_b_1998_, v___x_2000_);
v___x_2002_ = ((size_t)1ULL);
v___x_2003_ = lean_usize_add(v_i_1996_, v___x_2002_);
v_i_1996_ = v___x_2003_;
v_b_1998_ = v___x_2001_;
goto _start;
}
else
{
return v_b_1998_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg___boxed(lean_object* v_as_2005_, lean_object* v_i_2006_, lean_object* v_stop_2007_, lean_object* v_b_2008_){
_start:
{
size_t v_i_boxed_2009_; size_t v_stop_boxed_2010_; lean_object* v_res_2011_; 
v_i_boxed_2009_ = lean_unbox_usize(v_i_2006_);
lean_dec(v_i_2006_);
v_stop_boxed_2010_ = lean_unbox_usize(v_stop_2007_);
lean_dec(v_stop_2007_);
v_res_2011_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_as_2005_, v_i_boxed_2009_, v_stop_boxed_2010_, v_b_2008_);
lean_dec_ref(v_as_2005_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(lean_object* v_x_2012_, lean_object* v_x_2013_){
_start:
{
if (lean_ptr_tag(v_x_2012_) == 0)
{
lean_object* v_cs_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; uint8_t v___x_2017_; 
v_cs_2014_ = lean_ctor_get(v_x_2012_, 0);
v___x_2015_ = lean_unsigned_to_nat(0u);
v___x_2016_ = lean_array_get_size(v_cs_2014_);
v___x_2017_ = lean_nat_dec_lt(v___x_2015_, v___x_2016_);
if (v___x_2017_ == 0)
{
return v_x_2013_;
}
else
{
size_t v___x_2018_; size_t v___x_2019_; lean_object* v___x_2020_; 
v___x_2018_ = ((size_t)0ULL);
v___x_2019_ = lean_usize_of_nat(v___x_2016_);
v___x_2020_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(v_cs_2014_, v___x_2018_, v___x_2019_, v_x_2013_);
return v___x_2020_;
}
}
else
{
lean_object* v_vs_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; uint8_t v___x_2024_; 
v_vs_2021_ = lean_ctor_get(v_x_2012_, 0);
v___x_2022_ = lean_unsigned_to_nat(0u);
v___x_2023_ = lean_array_get_size(v_vs_2021_);
v___x_2024_ = lean_nat_dec_lt(v___x_2022_, v___x_2023_);
if (v___x_2024_ == 0)
{
return v_x_2013_;
}
else
{
size_t v___x_2025_; size_t v___x_2026_; lean_object* v___x_2027_; 
v___x_2025_ = ((size_t)0ULL);
v___x_2026_ = lean_usize_of_nat(v___x_2023_);
v___x_2027_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_vs_2021_, v___x_2025_, v___x_2026_, v_x_2013_);
return v___x_2027_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(lean_object* v_as_2028_, size_t v_i_2029_, size_t v_stop_2030_, lean_object* v_b_2031_){
_start:
{
uint8_t v___x_2032_; 
v___x_2032_ = lean_usize_dec_eq(v_i_2029_, v_stop_2030_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; lean_object* v___x_2034_; size_t v___x_2035_; size_t v___x_2036_; 
v___x_2033_ = lean_array_uget_borrowed(v_as_2028_, v_i_2029_);
v___x_2034_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(v___x_2033_, v_b_2031_);
v___x_2035_ = ((size_t)1ULL);
v___x_2036_ = lean_usize_add(v_i_2029_, v___x_2035_);
v_i_2029_ = v___x_2036_;
v_b_2031_ = v___x_2034_;
goto _start;
}
else
{
return v_b_2031_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_as_2038_, lean_object* v_i_2039_, lean_object* v_stop_2040_, lean_object* v_b_2041_){
_start:
{
size_t v_i_boxed_2042_; size_t v_stop_boxed_2043_; lean_object* v_res_2044_; 
v_i_boxed_2042_ = lean_unbox_usize(v_i_2039_);
lean_dec(v_i_2039_);
v_stop_boxed_2043_ = lean_unbox_usize(v_stop_2040_);
lean_dec(v_stop_2040_);
v_res_2044_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(v_as_2038_, v_i_boxed_2042_, v_stop_boxed_2043_, v_b_2041_);
lean_dec_ref(v_as_2038_);
return v_res_2044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg___boxed(lean_object* v_x_2045_, lean_object* v_x_2046_){
_start:
{
lean_object* v_res_2047_; 
v_res_2047_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(v_x_2045_, v_x_2046_);
lean_dec_ref(v_x_2045_);
return v_res_2047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(lean_object* v_x_2048_, size_t v_x_2049_, size_t v_x_2050_, lean_object* v_x_2051_){
_start:
{
if (lean_ptr_tag(v_x_2048_) == 0)
{
lean_object* v_cs_2052_; lean_object* v___x_2053_; size_t v___x_2054_; lean_object* v_j_2055_; lean_object* v___x_2056_; size_t v___x_2057_; size_t v___x_2058_; size_t v___x_2059_; size_t v___x_2060_; size_t v___x_2061_; size_t v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; uint8_t v___x_2067_; 
v_cs_2052_ = lean_ctor_get(v_x_2048_, 0);
v___x_2053_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_2054_ = lean_usize_shift_right(v_x_2049_, v_x_2050_);
v_j_2055_ = lean_usize_to_nat(v___x_2054_);
v___x_2056_ = lean_array_get_borrowed(v___x_2053_, v_cs_2052_, v_j_2055_);
v___x_2057_ = ((size_t)1ULL);
v___x_2058_ = lean_usize_shift_left(v___x_2057_, v_x_2050_);
v___x_2059_ = lean_usize_sub(v___x_2058_, v___x_2057_);
v___x_2060_ = lean_usize_land(v_x_2049_, v___x_2059_);
v___x_2061_ = ((size_t)5ULL);
v___x_2062_ = lean_usize_sub(v_x_2050_, v___x_2061_);
v___x_2063_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(v___x_2056_, v___x_2060_, v___x_2062_, v_x_2051_);
v___x_2064_ = lean_unsigned_to_nat(1u);
v___x_2065_ = lean_nat_add(v_j_2055_, v___x_2064_);
lean_dec(v_j_2055_);
v___x_2066_ = lean_array_get_size(v_cs_2052_);
v___x_2067_ = lean_nat_dec_lt(v___x_2065_, v___x_2066_);
if (v___x_2067_ == 0)
{
lean_dec(v___x_2065_);
return v___x_2063_;
}
else
{
size_t v___x_2068_; size_t v___x_2069_; lean_object* v___x_2070_; 
v___x_2068_ = lean_usize_of_nat(v___x_2065_);
lean_dec(v___x_2065_);
v___x_2069_ = lean_usize_of_nat(v___x_2066_);
v___x_2070_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(v_cs_2052_, v___x_2068_, v___x_2069_, v___x_2063_);
return v___x_2070_;
}
}
else
{
lean_object* v_vs_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; uint8_t v___x_2074_; 
v_vs_2071_ = lean_ctor_get(v_x_2048_, 0);
v___x_2072_ = lean_usize_to_nat(v_x_2049_);
v___x_2073_ = lean_array_get_size(v_vs_2071_);
v___x_2074_ = lean_nat_dec_lt(v___x_2072_, v___x_2073_);
if (v___x_2074_ == 0)
{
lean_dec(v___x_2072_);
return v_x_2051_;
}
else
{
size_t v___x_2075_; size_t v___x_2076_; lean_object* v___x_2077_; 
v___x_2075_ = lean_usize_of_nat(v___x_2072_);
lean_dec(v___x_2072_);
v___x_2076_ = lean_usize_of_nat(v___x_2073_);
v___x_2077_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_vs_2071_, v___x_2075_, v___x_2076_, v_x_2051_);
return v___x_2077_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg___boxed(lean_object* v_x_2078_, lean_object* v_x_2079_, lean_object* v_x_2080_, lean_object* v_x_2081_){
_start:
{
size_t v_x_682__boxed_2082_; size_t v_x_683__boxed_2083_; lean_object* v_res_2084_; 
v_x_682__boxed_2082_ = lean_unbox_usize(v_x_2079_);
lean_dec(v_x_2079_);
v_x_683__boxed_2083_ = lean_unbox_usize(v_x_2080_);
lean_dec(v_x_2080_);
v_res_2084_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(v_x_2078_, v_x_682__boxed_2082_, v_x_683__boxed_2083_, v_x_2081_);
lean_dec_ref(v_x_2078_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(lean_object* v_t_2085_, lean_object* v_init_2086_, lean_object* v_start_2087_){
_start:
{
lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_2088_ = lean_unsigned_to_nat(0u);
v___x_2089_ = lean_nat_dec_eq(v_start_2087_, v___x_2088_);
if (v___x_2089_ == 0)
{
lean_object* v_root_2090_; lean_object* v_tail_2091_; size_t v_shift_2092_; lean_object* v_tailOff_2093_; uint8_t v___x_2094_; 
v_root_2090_ = lean_ctor_get(v_t_2085_, 0);
v_tail_2091_ = lean_ctor_get(v_t_2085_, 1);
v_shift_2092_ = lean_ctor_get_usize(v_t_2085_, 4);
v_tailOff_2093_ = lean_ctor_get(v_t_2085_, 3);
v___x_2094_ = lean_nat_dec_le(v_tailOff_2093_, v_start_2087_);
if (v___x_2094_ == 0)
{
size_t v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2095_ = lean_usize_of_nat(v_start_2087_);
v___x_2096_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(v_root_2090_, v___x_2095_, v_shift_2092_, v_init_2086_);
v___x_2097_ = lean_array_get_size(v_tail_2091_);
v___x_2098_ = lean_nat_dec_lt(v___x_2088_, v___x_2097_);
if (v___x_2098_ == 0)
{
return v___x_2096_;
}
else
{
size_t v___x_2099_; size_t v___x_2100_; lean_object* v___x_2101_; 
v___x_2099_ = ((size_t)0ULL);
v___x_2100_ = lean_usize_of_nat(v___x_2097_);
v___x_2101_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_tail_2091_, v___x_2099_, v___x_2100_, v___x_2096_);
return v___x_2101_;
}
}
else
{
lean_object* v___x_2102_; lean_object* v___x_2103_; uint8_t v___x_2104_; 
v___x_2102_ = lean_nat_sub(v_start_2087_, v_tailOff_2093_);
v___x_2103_ = lean_array_get_size(v_tail_2091_);
v___x_2104_ = lean_nat_dec_lt(v___x_2102_, v___x_2103_);
if (v___x_2104_ == 0)
{
lean_dec(v___x_2102_);
return v_init_2086_;
}
else
{
size_t v___x_2105_; size_t v___x_2106_; lean_object* v___x_2107_; 
v___x_2105_ = lean_usize_of_nat(v___x_2102_);
lean_dec(v___x_2102_);
v___x_2106_ = lean_usize_of_nat(v___x_2103_);
v___x_2107_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_tail_2091_, v___x_2105_, v___x_2106_, v_init_2086_);
return v___x_2107_;
}
}
}
else
{
lean_object* v_root_2108_; lean_object* v_tail_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; uint8_t v___x_2112_; 
v_root_2108_ = lean_ctor_get(v_t_2085_, 0);
v_tail_2109_ = lean_ctor_get(v_t_2085_, 1);
v___x_2110_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(v_root_2108_, v_init_2086_);
v___x_2111_ = lean_array_get_size(v_tail_2109_);
v___x_2112_ = lean_nat_dec_lt(v___x_2088_, v___x_2111_);
if (v___x_2112_ == 0)
{
return v___x_2110_;
}
else
{
size_t v___x_2113_; size_t v___x_2114_; lean_object* v___x_2115_; 
v___x_2113_ = ((size_t)0ULL);
v___x_2114_ = lean_usize_of_nat(v___x_2111_);
v___x_2115_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_tail_2109_, v___x_2113_, v___x_2114_, v___x_2110_);
return v___x_2115_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg___boxed(lean_object* v_t_2116_, lean_object* v_init_2117_, lean_object* v_start_2118_){
_start:
{
lean_object* v_res_2119_; 
v_res_2119_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(v_t_2116_, v_init_2117_, v_start_2118_);
lean_dec(v_start_2118_);
lean_dec_ref(v_t_2116_);
return v_res_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___redArg(lean_object* v_t_u2081_2120_, lean_object* v_t_u2082_2121_){
_start:
{
uint8_t v___x_2122_; 
v___x_2122_ = l_Lean_PersistentArray_isEmpty___redArg(v_t_u2081_2120_);
if (v___x_2122_ == 0)
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2123_ = lean_unsigned_to_nat(0u);
v___x_2124_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(v_t_u2082_2121_, v_t_u2081_2120_, v___x_2123_);
return v___x_2124_;
}
else
{
lean_dec_ref(v_t_u2081_2120_);
lean_inc_ref(v_t_u2082_2121_);
return v_t_u2082_2121_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___redArg___boxed(lean_object* v_t_u2081_2125_, lean_object* v_t_u2082_2126_){
_start:
{
lean_object* v_res_2127_; 
v_res_2127_ = l_Lean_PersistentArray_append___redArg(v_t_u2081_2125_, v_t_u2082_2126_);
lean_dec_ref(v_t_u2082_2126_);
return v_res_2127_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append(lean_object* v_00_u03b1_2128_, lean_object* v_t_u2081_2129_, lean_object* v_t_u2082_2130_){
_start:
{
lean_object* v___x_2131_; 
v___x_2131_ = l_Lean_PersistentArray_append___redArg(v_t_u2081_2129_, v_t_u2082_2130_);
return v___x_2131_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_append___boxed(lean_object* v_00_u03b1_2132_, lean_object* v_t_u2081_2133_, lean_object* v_t_u2082_2134_){
_start:
{
lean_object* v_res_2135_; 
v_res_2135_ = l_Lean_PersistentArray_append(v_00_u03b1_2132_, v_t_u2081_2133_, v_t_u2082_2134_);
lean_dec_ref(v_t_u2082_2134_);
return v_res_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0(lean_object* v_00_u03b1_2136_, lean_object* v_t_2137_, lean_object* v_init_2138_, lean_object* v_start_2139_){
_start:
{
lean_object* v___x_2140_; 
v___x_2140_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___redArg(v_t_2137_, v_init_2138_, v_start_2139_);
return v___x_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0___boxed(lean_object* v_00_u03b1_2141_, lean_object* v_t_2142_, lean_object* v_init_2143_, lean_object* v_start_2144_){
_start:
{
lean_object* v_res_2145_; 
v_res_2145_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0(v_00_u03b1_2141_, v_t_2142_, v_init_2143_, v_start_2144_);
lean_dec(v_start_2144_);
lean_dec_ref(v_t_2142_);
return v_res_2145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0(lean_object* v_00_u03b1_2146_, lean_object* v_x_2147_, size_t v_x_2148_, size_t v_x_2149_, lean_object* v_x_2150_){
_start:
{
lean_object* v___x_2151_; 
v___x_2151_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___redArg(v_x_2147_, v_x_2148_, v_x_2149_, v_x_2150_);
return v___x_2151_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2152_, lean_object* v_x_2153_, lean_object* v_x_2154_, lean_object* v_x_2155_, lean_object* v_x_2156_){
_start:
{
size_t v_x_798__boxed_2157_; size_t v_x_799__boxed_2158_; lean_object* v_res_2159_; 
v_x_798__boxed_2157_ = lean_unbox_usize(v_x_2154_);
lean_dec(v_x_2154_);
v_x_799__boxed_2158_ = lean_unbox_usize(v_x_2155_);
lean_dec(v_x_2155_);
v_res_2159_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0(v_00_u03b1_2152_, v_x_2153_, v_x_798__boxed_2157_, v_x_799__boxed_2158_, v_x_2156_);
lean_dec_ref(v_x_2153_);
return v_res_2159_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1(lean_object* v_00_u03b1_2160_, lean_object* v_as_2161_, size_t v_i_2162_, size_t v_stop_2163_, lean_object* v_b_2164_){
_start:
{
lean_object* v___x_2165_; 
v___x_2165_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_as_2161_, v_i_2162_, v_stop_2163_, v_b_2164_);
return v___x_2165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2166_, lean_object* v_as_2167_, lean_object* v_i_2168_, lean_object* v_stop_2169_, lean_object* v_b_2170_){
_start:
{
size_t v_i_boxed_2171_; size_t v_stop_boxed_2172_; lean_object* v_res_2173_; 
v_i_boxed_2171_ = lean_unbox_usize(v_i_2168_);
lean_dec(v_i_2168_);
v_stop_boxed_2172_ = lean_unbox_usize(v_stop_2169_);
lean_dec(v_stop_2169_);
v_res_2173_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1(v_00_u03b1_2166_, v_as_2167_, v_i_boxed_2171_, v_stop_boxed_2172_, v_b_2170_);
lean_dec_ref(v_as_2167_);
return v_res_2173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2(lean_object* v_00_u03b1_2174_, lean_object* v_x_2175_, lean_object* v_x_2176_){
_start:
{
lean_object* v___x_2177_; 
v___x_2177_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___redArg(v_x_2175_, v_x_2176_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2178_, lean_object* v_x_2179_, lean_object* v_x_2180_){
_start:
{
lean_object* v_res_2181_; 
v_res_2181_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__2(v_00_u03b1_2178_, v_x_2179_, v_x_2180_);
lean_dec_ref(v_x_2179_);
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2182_, lean_object* v_as_2183_, size_t v_i_2184_, size_t v_stop_2185_, lean_object* v_b_2186_){
_start:
{
lean_object* v___x_2187_; 
v___x_2187_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___redArg(v_as_2183_, v_i_2184_, v_stop_2185_, v_b_2186_);
return v___x_2187_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2188_, lean_object* v_as_2189_, lean_object* v_i_2190_, lean_object* v_stop_2191_, lean_object* v_b_2192_){
_start:
{
size_t v_i_boxed_2193_; size_t v_stop_boxed_2194_; lean_object* v_res_2195_; 
v_i_boxed_2193_ = lean_unbox_usize(v_i_2190_);
lean_dec(v_i_2190_);
v_stop_boxed_2194_ = lean_unbox_usize(v_stop_2191_);
lean_dec(v_stop_2191_);
v_res_2195_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__0_spec__1(v_00_u03b1_2188_, v_as_2189_, v_i_boxed_2193_, v_stop_boxed_2194_, v_b_2192_);
lean_dec_ref(v_as_2189_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend___redArg(){
_start:
{
lean_object* v___x_2198_; 
v___x_2198_ = ((lean_object*)(l_Lean_PersistentArray_instAppend___redArg___closed__0));
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend___redArg___boxed(lean_object* v___dummy_2199_){
_start:
{
lean_object* v_res_2200_; 
v_res_2200_ = l_Lean_PersistentArray_instAppend___redArg();
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_instAppend(lean_object* v_00_u03b1_2201_){
_start:
{
lean_object* v___x_2202_; 
v___x_2202_ = ((lean_object*)(l_Lean_PersistentArray_instAppend___redArg___closed__0));
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f___redArg___lam__0(lean_object* v_f_2203_, lean_object* v_x_2204_){
_start:
{
lean_object* v___x_2205_; 
v___x_2205_ = lean_apply_1(v_f_2203_, v_x_2204_);
return v___x_2205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f___redArg(lean_object* v_t_2206_, lean_object* v_f_2207_){
_start:
{
lean_object* v___f_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___f_2208_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSome_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2208_, 0, v_f_2207_);
v___x_2209_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2210_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v___x_2209_, v_t_2206_, v___f_2208_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSome_x3f(lean_object* v_00_u03b1_2211_, lean_object* v_00_u03b2_2212_, lean_object* v_t_2213_, lean_object* v_f_2214_){
_start:
{
lean_object* v___f_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___f_2215_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSome_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2215_, 0, v_f_2214_);
v___x_2216_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2217_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v___x_2216_, v_t_2213_, v___f_2215_);
return v___x_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRev_x3f___redArg(lean_object* v_t_2218_, lean_object* v_f_2219_){
_start:
{
lean_object* v___f_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___f_2220_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSome_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2220_, 0, v_f_2219_);
v___x_2221_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2222_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2221_, v_t_2218_, v___f_2220_);
return v___x_2222_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRev_x3f(lean_object* v_00_u03b1_2223_, lean_object* v_00_u03b2_2224_, lean_object* v_t_2225_, lean_object* v_f_2226_){
_start:
{
lean_object* v___f_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v___f_2227_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_findSome_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2227_, 0, v_f_2226_);
v___x_2228_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2229_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2228_, v_t_2225_, v___f_2227_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(lean_object* v_as_2230_, size_t v_i_2231_, size_t v_stop_2232_, lean_object* v_b_2233_){
_start:
{
uint8_t v___x_2234_; 
v___x_2234_ = lean_usize_dec_eq(v_i_2231_, v_stop_2232_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2235_; lean_object* v___x_2236_; size_t v___x_2237_; size_t v___x_2238_; 
v___x_2235_ = lean_array_uget_borrowed(v_as_2230_, v_i_2231_);
lean_inc(v___x_2235_);
v___x_2236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2235_);
lean_ctor_set(v___x_2236_, 1, v_b_2233_);
v___x_2237_ = ((size_t)1ULL);
v___x_2238_ = lean_usize_add(v_i_2231_, v___x_2237_);
v_i_2231_ = v___x_2238_;
v_b_2233_ = v___x_2236_;
goto _start;
}
else
{
return v_b_2233_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg___boxed(lean_object* v_as_2240_, lean_object* v_i_2241_, lean_object* v_stop_2242_, lean_object* v_b_2243_){
_start:
{
size_t v_i_boxed_2244_; size_t v_stop_boxed_2245_; lean_object* v_res_2246_; 
v_i_boxed_2244_ = lean_unbox_usize(v_i_2241_);
lean_dec(v_i_2241_);
v_stop_boxed_2245_ = lean_unbox_usize(v_stop_2242_);
lean_dec(v_stop_2242_);
v_res_2246_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_as_2240_, v_i_boxed_2244_, v_stop_boxed_2245_, v_b_2243_);
lean_dec_ref(v_as_2240_);
return v_res_2246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(lean_object* v_x_2247_, lean_object* v_x_2248_){
_start:
{
if (lean_ptr_tag(v_x_2247_) == 0)
{
lean_object* v_cs_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; uint8_t v___x_2252_; 
v_cs_2249_ = lean_ctor_get(v_x_2247_, 0);
v___x_2250_ = lean_unsigned_to_nat(0u);
v___x_2251_ = lean_array_get_size(v_cs_2249_);
v___x_2252_ = lean_nat_dec_lt(v___x_2250_, v___x_2251_);
if (v___x_2252_ == 0)
{
return v_x_2248_;
}
else
{
size_t v___x_2253_; size_t v___x_2254_; lean_object* v___x_2255_; 
v___x_2253_ = ((size_t)0ULL);
v___x_2254_ = lean_usize_of_nat(v___x_2251_);
v___x_2255_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(v_cs_2249_, v___x_2253_, v___x_2254_, v_x_2248_);
return v___x_2255_;
}
}
else
{
lean_object* v_vs_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; 
v_vs_2256_ = lean_ctor_get(v_x_2247_, 0);
v___x_2257_ = lean_unsigned_to_nat(0u);
v___x_2258_ = lean_array_get_size(v_vs_2256_);
v___x_2259_ = lean_nat_dec_lt(v___x_2257_, v___x_2258_);
if (v___x_2259_ == 0)
{
return v_x_2248_;
}
else
{
size_t v___x_2260_; size_t v___x_2261_; lean_object* v___x_2262_; 
v___x_2260_ = ((size_t)0ULL);
v___x_2261_ = lean_usize_of_nat(v___x_2258_);
v___x_2262_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_vs_2256_, v___x_2260_, v___x_2261_, v_x_2248_);
return v___x_2262_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(lean_object* v_as_2263_, size_t v_i_2264_, size_t v_stop_2265_, lean_object* v_b_2266_){
_start:
{
uint8_t v___x_2267_; 
v___x_2267_ = lean_usize_dec_eq(v_i_2264_, v_stop_2265_);
if (v___x_2267_ == 0)
{
lean_object* v___x_2268_; lean_object* v___x_2269_; size_t v___x_2270_; size_t v___x_2271_; 
v___x_2268_ = lean_array_uget_borrowed(v_as_2263_, v_i_2264_);
v___x_2269_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(v___x_2268_, v_b_2266_);
v___x_2270_ = ((size_t)1ULL);
v___x_2271_ = lean_usize_add(v_i_2264_, v___x_2270_);
v_i_2264_ = v___x_2271_;
v_b_2266_ = v___x_2269_;
goto _start;
}
else
{
return v_b_2266_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_as_2273_, lean_object* v_i_2274_, lean_object* v_stop_2275_, lean_object* v_b_2276_){
_start:
{
size_t v_i_boxed_2277_; size_t v_stop_boxed_2278_; lean_object* v_res_2279_; 
v_i_boxed_2277_ = lean_unbox_usize(v_i_2274_);
lean_dec(v_i_2274_);
v_stop_boxed_2278_ = lean_unbox_usize(v_stop_2275_);
lean_dec(v_stop_2275_);
v_res_2279_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(v_as_2273_, v_i_boxed_2277_, v_stop_boxed_2278_, v_b_2276_);
lean_dec_ref(v_as_2273_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg___boxed(lean_object* v_x_2280_, lean_object* v_x_2281_){
_start:
{
lean_object* v_res_2282_; 
v_res_2282_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(v_x_2280_, v_x_2281_);
lean_dec_ref(v_x_2280_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(lean_object* v_x_2283_, size_t v_x_2284_, size_t v_x_2285_, lean_object* v_x_2286_){
_start:
{
if (lean_ptr_tag(v_x_2283_) == 0)
{
lean_object* v_cs_2287_; lean_object* v___x_2288_; size_t v___x_2289_; lean_object* v_j_2290_; lean_object* v___x_2291_; size_t v___x_2292_; size_t v___x_2293_; size_t v___x_2294_; size_t v___x_2295_; size_t v___x_2296_; size_t v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; uint8_t v___x_2302_; 
v_cs_2287_ = lean_ctor_get(v_x_2283_, 0);
v___x_2288_ = lean_obj_once(&l_Lean_instInhabitedPersistentArrayNode_default___closed__0, &l_Lean_instInhabitedPersistentArrayNode_default___closed__0_once, _init_l_Lean_instInhabitedPersistentArrayNode_default___closed__0);
v___x_2289_ = lean_usize_shift_right(v_x_2284_, v_x_2285_);
v_j_2290_ = lean_usize_to_nat(v___x_2289_);
v___x_2291_ = lean_array_get_borrowed(v___x_2288_, v_cs_2287_, v_j_2290_);
v___x_2292_ = ((size_t)1ULL);
v___x_2293_ = lean_usize_shift_left(v___x_2292_, v_x_2285_);
v___x_2294_ = lean_usize_sub(v___x_2293_, v___x_2292_);
v___x_2295_ = lean_usize_land(v_x_2284_, v___x_2294_);
v___x_2296_ = ((size_t)5ULL);
v___x_2297_ = lean_usize_sub(v_x_2285_, v___x_2296_);
v___x_2298_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(v___x_2291_, v___x_2295_, v___x_2297_, v_x_2286_);
v___x_2299_ = lean_unsigned_to_nat(1u);
v___x_2300_ = lean_nat_add(v_j_2290_, v___x_2299_);
lean_dec(v_j_2290_);
v___x_2301_ = lean_array_get_size(v_cs_2287_);
v___x_2302_ = lean_nat_dec_lt(v___x_2300_, v___x_2301_);
if (v___x_2302_ == 0)
{
lean_dec(v___x_2300_);
return v___x_2298_;
}
else
{
size_t v___x_2303_; size_t v___x_2304_; lean_object* v___x_2305_; 
v___x_2303_ = lean_usize_of_nat(v___x_2300_);
lean_dec(v___x_2300_);
v___x_2304_ = lean_usize_of_nat(v___x_2301_);
v___x_2305_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(v_cs_2287_, v___x_2303_, v___x_2304_, v___x_2298_);
return v___x_2305_;
}
}
else
{
lean_object* v_vs_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; uint8_t v___x_2309_; 
v_vs_2306_ = lean_ctor_get(v_x_2283_, 0);
v___x_2307_ = lean_usize_to_nat(v_x_2284_);
v___x_2308_ = lean_array_get_size(v_vs_2306_);
v___x_2309_ = lean_nat_dec_lt(v___x_2307_, v___x_2308_);
if (v___x_2309_ == 0)
{
lean_dec(v___x_2307_);
return v_x_2286_;
}
else
{
size_t v___x_2310_; size_t v___x_2311_; lean_object* v___x_2312_; 
v___x_2310_ = lean_usize_of_nat(v___x_2307_);
lean_dec(v___x_2307_);
v___x_2311_ = lean_usize_of_nat(v___x_2308_);
v___x_2312_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_vs_2306_, v___x_2310_, v___x_2311_, v_x_2286_);
return v___x_2312_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg___boxed(lean_object* v_x_2313_, lean_object* v_x_2314_, lean_object* v_x_2315_, lean_object* v_x_2316_){
_start:
{
size_t v_x_676__boxed_2317_; size_t v_x_677__boxed_2318_; lean_object* v_res_2319_; 
v_x_676__boxed_2317_ = lean_unbox_usize(v_x_2314_);
lean_dec(v_x_2314_);
v_x_677__boxed_2318_ = lean_unbox_usize(v_x_2315_);
lean_dec(v_x_2315_);
v_res_2319_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(v_x_2313_, v_x_676__boxed_2317_, v_x_677__boxed_2318_, v_x_2316_);
lean_dec_ref(v_x_2313_);
return v_res_2319_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(lean_object* v_t_2320_, lean_object* v_init_2321_, lean_object* v_start_2322_){
_start:
{
lean_object* v___x_2323_; uint8_t v___x_2324_; 
v___x_2323_ = lean_unsigned_to_nat(0u);
v___x_2324_ = lean_nat_dec_eq(v_start_2322_, v___x_2323_);
if (v___x_2324_ == 0)
{
lean_object* v_root_2325_; lean_object* v_tail_2326_; size_t v_shift_2327_; lean_object* v_tailOff_2328_; uint8_t v___x_2329_; 
v_root_2325_ = lean_ctor_get(v_t_2320_, 0);
v_tail_2326_ = lean_ctor_get(v_t_2320_, 1);
v_shift_2327_ = lean_ctor_get_usize(v_t_2320_, 4);
v_tailOff_2328_ = lean_ctor_get(v_t_2320_, 3);
v___x_2329_ = lean_nat_dec_le(v_tailOff_2328_, v_start_2322_);
if (v___x_2329_ == 0)
{
size_t v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; uint8_t v___x_2333_; 
v___x_2330_ = lean_usize_of_nat(v_start_2322_);
v___x_2331_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(v_root_2325_, v___x_2330_, v_shift_2327_, v_init_2321_);
v___x_2332_ = lean_array_get_size(v_tail_2326_);
v___x_2333_ = lean_nat_dec_lt(v___x_2323_, v___x_2332_);
if (v___x_2333_ == 0)
{
return v___x_2331_;
}
else
{
size_t v___x_2334_; size_t v___x_2335_; lean_object* v___x_2336_; 
v___x_2334_ = ((size_t)0ULL);
v___x_2335_ = lean_usize_of_nat(v___x_2332_);
v___x_2336_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_tail_2326_, v___x_2334_, v___x_2335_, v___x_2331_);
return v___x_2336_;
}
}
else
{
lean_object* v___x_2337_; lean_object* v___x_2338_; uint8_t v___x_2339_; 
v___x_2337_ = lean_nat_sub(v_start_2322_, v_tailOff_2328_);
v___x_2338_ = lean_array_get_size(v_tail_2326_);
v___x_2339_ = lean_nat_dec_lt(v___x_2337_, v___x_2338_);
if (v___x_2339_ == 0)
{
lean_dec(v___x_2337_);
return v_init_2321_;
}
else
{
size_t v___x_2340_; size_t v___x_2341_; lean_object* v___x_2342_; 
v___x_2340_ = lean_usize_of_nat(v___x_2337_);
lean_dec(v___x_2337_);
v___x_2341_ = lean_usize_of_nat(v___x_2338_);
v___x_2342_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_tail_2326_, v___x_2340_, v___x_2341_, v_init_2321_);
return v___x_2342_;
}
}
}
else
{
lean_object* v_root_2343_; lean_object* v_tail_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; uint8_t v___x_2347_; 
v_root_2343_ = lean_ctor_get(v_t_2320_, 0);
v_tail_2344_ = lean_ctor_get(v_t_2320_, 1);
v___x_2345_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(v_root_2343_, v_init_2321_);
v___x_2346_ = lean_array_get_size(v_tail_2344_);
v___x_2347_ = lean_nat_dec_lt(v___x_2323_, v___x_2346_);
if (v___x_2347_ == 0)
{
return v___x_2345_;
}
else
{
size_t v___x_2348_; size_t v___x_2349_; lean_object* v___x_2350_; 
v___x_2348_ = ((size_t)0ULL);
v___x_2349_ = lean_usize_of_nat(v___x_2346_);
v___x_2350_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_tail_2344_, v___x_2348_, v___x_2349_, v___x_2345_);
return v___x_2350_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg___boxed(lean_object* v_t_2351_, lean_object* v_init_2352_, lean_object* v_start_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(v_t_2351_, v_init_2352_, v_start_2353_);
lean_dec(v_start_2353_);
lean_dec_ref(v_t_2351_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___redArg(lean_object* v_t_2355_){
_start:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; 
v___x_2356_ = lean_box(0);
v___x_2357_ = lean_unsigned_to_nat(0u);
v___x_2358_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(v_t_2355_, v___x_2356_, v___x_2357_);
v___x_2359_ = l_List_reverse___redArg(v___x_2358_);
return v___x_2359_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___redArg___boxed(lean_object* v_t_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_Lean_PersistentArray_toList___redArg(v_t_2360_);
lean_dec_ref(v_t_2360_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList(lean_object* v_00_u03b1_2362_, lean_object* v_t_2363_){
_start:
{
lean_object* v___x_2364_; 
v___x_2364_ = l_Lean_PersistentArray_toList___redArg(v_t_2363_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_toList___boxed(lean_object* v_00_u03b1_2365_, lean_object* v_t_2366_){
_start:
{
lean_object* v_res_2367_; 
v_res_2367_ = l_Lean_PersistentArray_toList(v_00_u03b1_2365_, v_t_2366_);
lean_dec_ref(v_t_2366_);
return v_res_2367_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0(lean_object* v_00_u03b1_2368_, lean_object* v_t_2369_, lean_object* v_init_2370_, lean_object* v_start_2371_){
_start:
{
lean_object* v___x_2372_; 
v___x_2372_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___redArg(v_t_2369_, v_init_2370_, v_start_2371_);
return v___x_2372_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0___boxed(lean_object* v_00_u03b1_2373_, lean_object* v_t_2374_, lean_object* v_init_2375_, lean_object* v_start_2376_){
_start:
{
lean_object* v_res_2377_; 
v_res_2377_ = l_Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0(v_00_u03b1_2373_, v_t_2374_, v_init_2375_, v_start_2376_);
lean_dec(v_start_2376_);
lean_dec_ref(v_t_2374_);
return v_res_2377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0(lean_object* v_00_u03b1_2378_, lean_object* v_x_2379_, size_t v_x_2380_, size_t v_x_2381_, lean_object* v_x_2382_){
_start:
{
lean_object* v___x_2383_; 
v___x_2383_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___redArg(v_x_2379_, v_x_2380_, v_x_2381_, v_x_2382_);
return v___x_2383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2384_, lean_object* v_x_2385_, lean_object* v_x_2386_, lean_object* v_x_2387_, lean_object* v_x_2388_){
_start:
{
size_t v_x_794__boxed_2389_; size_t v_x_795__boxed_2390_; lean_object* v_res_2391_; 
v_x_794__boxed_2389_ = lean_unbox_usize(v_x_2386_);
lean_dec(v_x_2386_);
v_x_795__boxed_2390_ = lean_unbox_usize(v_x_2387_);
lean_dec(v_x_2387_);
v_res_2391_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0(v_00_u03b1_2384_, v_x_2385_, v_x_794__boxed_2389_, v_x_795__boxed_2390_, v_x_2388_);
lean_dec_ref(v_x_2385_);
return v_res_2391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1(lean_object* v_00_u03b1_2392_, lean_object* v_as_2393_, size_t v_i_2394_, size_t v_stop_2395_, lean_object* v_b_2396_){
_start:
{
lean_object* v___x_2397_; 
v___x_2397_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___redArg(v_as_2393_, v_i_2394_, v_stop_2395_, v_b_2396_);
return v___x_2397_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2398_, lean_object* v_as_2399_, lean_object* v_i_2400_, lean_object* v_stop_2401_, lean_object* v_b_2402_){
_start:
{
size_t v_i_boxed_2403_; size_t v_stop_boxed_2404_; lean_object* v_res_2405_; 
v_i_boxed_2403_ = lean_unbox_usize(v_i_2400_);
lean_dec(v_i_2400_);
v_stop_boxed_2404_ = lean_unbox_usize(v_stop_2401_);
lean_dec(v_stop_2401_);
v_res_2405_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__1(v_00_u03b1_2398_, v_as_2399_, v_i_boxed_2403_, v_stop_boxed_2404_, v_b_2402_);
lean_dec_ref(v_as_2399_);
return v_res_2405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2(lean_object* v_00_u03b1_2406_, lean_object* v_x_2407_, lean_object* v_x_2408_){
_start:
{
lean_object* v___x_2409_; 
v___x_2409_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___redArg(v_x_2407_, v_x_2408_);
return v___x_2409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2410_, lean_object* v_x_2411_, lean_object* v_x_2412_){
_start:
{
lean_object* v_res_2413_; 
v_res_2413_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__2(v_00_u03b1_2410_, v_x_2411_, v_x_2412_);
lean_dec_ref(v_x_2411_);
return v_res_2413_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2414_, lean_object* v_as_2415_, size_t v_i_2416_, size_t v_stop_2417_, lean_object* v_b_2418_){
_start:
{
lean_object* v___x_2419_; 
v___x_2419_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___redArg(v_as_2415_, v_i_2416_, v_stop_2417_, v_b_2418_);
return v___x_2419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2420_, lean_object* v_as_2421_, lean_object* v_i_2422_, lean_object* v_stop_2423_, lean_object* v_b_2424_){
_start:
{
size_t v_i_boxed_2425_; size_t v_stop_boxed_2426_; lean_object* v_res_2427_; 
v_i_boxed_2425_ = lean_unbox_usize(v_i_2422_);
lean_dec(v_i_2422_);
v_stop_boxed_2426_ = lean_unbox_usize(v_stop_2423_);
lean_dec(v_stop_2423_);
v_res_2427_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_toList_spec__0_spec__0_spec__1(v_00_u03b1_2420_, v_as_2421_, v_i_boxed_2425_, v_stop_boxed_2426_, v_b_2424_);
lean_dec_ref(v_as_2421_);
return v_res_2427_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___redArg(lean_object* v_inst_2428_, lean_object* v_p_2429_, lean_object* v_x_2430_){
_start:
{
if (lean_ptr_tag(v_x_2430_) == 0)
{
lean_object* v_toApplicative_2431_; lean_object* v_cs_2432_; lean_object* v_toPure_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; uint8_t v___x_2436_; 
v_toApplicative_2431_ = lean_ctor_get(v_inst_2428_, 0);
v_cs_2432_ = lean_ctor_get(v_x_2430_, 0);
lean_inc_ref(v_cs_2432_);
lean_dec_ref_known(v_x_2430_, 1);
v_toPure_2433_ = lean_ctor_get(v_toApplicative_2431_, 1);
v___x_2434_ = lean_unsigned_to_nat(0u);
v___x_2435_ = lean_array_get_size(v_cs_2432_);
v___x_2436_ = lean_nat_dec_lt(v___x_2434_, v___x_2435_);
if (v___x_2436_ == 0)
{
lean_object* v___x_2437_; lean_object* v___x_2438_; 
lean_inc(v_toPure_2433_);
lean_dec_ref(v_cs_2432_);
lean_dec(v_p_2429_);
lean_dec_ref(v_inst_2428_);
v___x_2437_ = lean_box(v___x_2436_);
v___x_2438_ = lean_apply_2(v_toPure_2433_, lean_box(0), v___x_2437_);
return v___x_2438_;
}
else
{
if (v___x_2436_ == 0)
{
lean_object* v___x_2439_; lean_object* v___x_2440_; 
lean_inc(v_toPure_2433_);
lean_dec_ref(v_cs_2432_);
lean_dec(v_p_2429_);
lean_dec_ref(v_inst_2428_);
v___x_2439_ = lean_box(v___x_2436_);
v___x_2440_ = lean_apply_2(v_toPure_2433_, lean_box(0), v___x_2439_);
return v___x_2440_;
}
else
{
lean_object* v___f_2441_; size_t v___x_2442_; size_t v___x_2443_; lean_object* v___x_2444_; 
lean_inc_ref(v_inst_2428_);
v___f_2441_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_anyMAux___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2441_, 0, v_inst_2428_);
lean_closure_set(v___f_2441_, 1, v_p_2429_);
v___x_2442_ = ((size_t)0ULL);
v___x_2443_ = lean_usize_of_nat(v___x_2435_);
v___x_2444_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2428_, v___f_2441_, v_cs_2432_, v___x_2442_, v___x_2443_);
return v___x_2444_;
}
}
}
else
{
lean_object* v_toApplicative_2445_; lean_object* v_vs_2446_; lean_object* v_toPure_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; uint8_t v___x_2450_; 
v_toApplicative_2445_ = lean_ctor_get(v_inst_2428_, 0);
v_vs_2446_ = lean_ctor_get(v_x_2430_, 0);
lean_inc_ref(v_vs_2446_);
lean_dec_ref_known(v_x_2430_, 1);
v_toPure_2447_ = lean_ctor_get(v_toApplicative_2445_, 1);
v___x_2448_ = lean_unsigned_to_nat(0u);
v___x_2449_ = lean_array_get_size(v_vs_2446_);
v___x_2450_ = lean_nat_dec_lt(v___x_2448_, v___x_2449_);
if (v___x_2450_ == 0)
{
lean_object* v___x_2451_; lean_object* v___x_2452_; 
lean_inc(v_toPure_2447_);
lean_dec_ref(v_vs_2446_);
lean_dec(v_p_2429_);
lean_dec_ref(v_inst_2428_);
v___x_2451_ = lean_box(v___x_2450_);
v___x_2452_ = lean_apply_2(v_toPure_2447_, lean_box(0), v___x_2451_);
return v___x_2452_;
}
else
{
if (v___x_2450_ == 0)
{
lean_object* v___x_2453_; lean_object* v___x_2454_; 
lean_inc(v_toPure_2447_);
lean_dec_ref(v_vs_2446_);
lean_dec(v_p_2429_);
lean_dec_ref(v_inst_2428_);
v___x_2453_ = lean_box(v___x_2450_);
v___x_2454_ = lean_apply_2(v_toPure_2447_, lean_box(0), v___x_2453_);
return v___x_2454_;
}
else
{
size_t v___x_2455_; size_t v___x_2456_; lean_object* v___x_2457_; 
v___x_2455_ = ((size_t)0ULL);
v___x_2456_ = lean_usize_of_nat(v___x_2449_);
v___x_2457_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2428_, v_p_2429_, v_vs_2446_, v___x_2455_, v___x_2456_);
return v___x_2457_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___redArg___lam__0(lean_object* v_inst_2458_, lean_object* v_p_2459_, lean_object* v_c_2460_){
_start:
{
lean_object* v___x_2461_; 
v___x_2461_ = l_Lean_PersistentArray_anyMAux___redArg(v_inst_2458_, v_p_2459_, v_c_2460_);
return v___x_2461_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux(lean_object* v_00_u03b1_2462_, lean_object* v_m_2463_, lean_object* v_inst_2464_, lean_object* v_p_2465_, lean_object* v_x_2466_){
_start:
{
lean_object* v___x_2467_; 
v___x_2467_ = l_Lean_PersistentArray_anyMAux___redArg(v_inst_2464_, v_p_2465_, v_x_2466_);
return v___x_2467_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg___lam__0(lean_object* v_tail_2468_, lean_object* v_toPure_2469_, lean_object* v_inst_2470_, lean_object* v_p_2471_, uint8_t v_b_2472_){
_start:
{
if (v_b_2472_ == 0)
{
lean_object* v___x_2473_; lean_object* v___x_2474_; uint8_t v___x_2475_; 
v___x_2473_ = lean_unsigned_to_nat(0u);
v___x_2474_ = lean_array_get_size(v_tail_2468_);
v___x_2475_ = lean_nat_dec_lt(v___x_2473_, v___x_2474_);
if (v___x_2475_ == 0)
{
lean_object* v___x_2476_; lean_object* v___x_2477_; 
lean_dec(v_p_2471_);
lean_dec_ref(v_inst_2470_);
lean_dec_ref(v_tail_2468_);
v___x_2476_ = lean_box(v___x_2475_);
v___x_2477_ = lean_apply_2(v_toPure_2469_, lean_box(0), v___x_2476_);
return v___x_2477_;
}
else
{
if (v___x_2475_ == 0)
{
lean_object* v___x_2478_; lean_object* v___x_2479_; 
lean_dec(v_p_2471_);
lean_dec_ref(v_inst_2470_);
lean_dec_ref(v_tail_2468_);
v___x_2478_ = lean_box(v___x_2475_);
v___x_2479_ = lean_apply_2(v_toPure_2469_, lean_box(0), v___x_2478_);
return v___x_2479_;
}
else
{
size_t v___x_2480_; size_t v___x_2481_; lean_object* v___x_2482_; 
lean_dec(v_toPure_2469_);
v___x_2480_ = ((size_t)0ULL);
v___x_2481_ = lean_usize_of_nat(v___x_2474_);
v___x_2482_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_2470_, v_p_2471_, v_tail_2468_, v___x_2480_, v___x_2481_);
return v___x_2482_;
}
}
}
else
{
lean_object* v___x_2483_; lean_object* v___x_2484_; 
lean_dec(v_p_2471_);
lean_dec_ref(v_inst_2470_);
lean_dec_ref(v_tail_2468_);
v___x_2483_ = lean_box(v_b_2472_);
v___x_2484_ = lean_apply_2(v_toPure_2469_, lean_box(0), v___x_2483_);
return v___x_2484_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg___lam__0___boxed(lean_object* v_tail_2485_, lean_object* v_toPure_2486_, lean_object* v_inst_2487_, lean_object* v_p_2488_, lean_object* v_b_2489_){
_start:
{
uint8_t v_b_boxed_2490_; lean_object* v_res_2491_; 
v_b_boxed_2490_ = lean_unbox(v_b_2489_);
v_res_2491_ = l_Lean_PersistentArray_anyM___redArg___lam__0(v_tail_2485_, v_toPure_2486_, v_inst_2487_, v_p_2488_, v_b_boxed_2490_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___redArg(lean_object* v_inst_2492_, lean_object* v_t_2493_, lean_object* v_p_2494_){
_start:
{
lean_object* v_toApplicative_2495_; lean_object* v_toBind_2496_; lean_object* v_root_2497_; lean_object* v_tail_2498_; lean_object* v_toPure_2499_; lean_object* v___x_2500_; lean_object* v___f_2501_; lean_object* v___x_2502_; 
v_toApplicative_2495_ = lean_ctor_get(v_inst_2492_, 0);
v_toBind_2496_ = lean_ctor_get(v_inst_2492_, 1);
lean_inc(v_toBind_2496_);
v_root_2497_ = lean_ctor_get(v_t_2493_, 0);
lean_inc_ref(v_root_2497_);
v_tail_2498_ = lean_ctor_get(v_t_2493_, 1);
lean_inc_ref(v_tail_2498_);
lean_dec_ref(v_t_2493_);
v_toPure_2499_ = lean_ctor_get(v_toApplicative_2495_, 1);
lean_inc(v_toPure_2499_);
lean_inc(v_p_2494_);
lean_inc_ref(v_inst_2492_);
v___x_2500_ = l_Lean_PersistentArray_anyMAux___redArg(v_inst_2492_, v_p_2494_, v_root_2497_);
v___f_2501_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_anyM___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2501_, 0, v_tail_2498_);
lean_closure_set(v___f_2501_, 1, v_toPure_2499_);
lean_closure_set(v___f_2501_, 2, v_inst_2492_);
lean_closure_set(v___f_2501_, 3, v_p_2494_);
v___x_2502_ = lean_apply_4(v_toBind_2496_, lean_box(0), lean_box(0), v___x_2500_, v___f_2501_);
return v___x_2502_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM(lean_object* v_00_u03b1_2503_, lean_object* v_m_2504_, lean_object* v_inst_2505_, lean_object* v_t_2506_, lean_object* v_p_2507_){
_start:
{
lean_object* v___x_2508_; 
v___x_2508_ = l_Lean_PersistentArray_anyM___redArg(v_inst_2505_, v_t_2506_, v_p_2507_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__0(lean_object* v_toPure_2509_, uint8_t v_b_2510_){
_start:
{
if (v_b_2510_ == 0)
{
uint8_t v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2511_ = 1;
v___x_2512_ = lean_box(v___x_2511_);
v___x_2513_ = lean_apply_2(v_toPure_2509_, lean_box(0), v___x_2512_);
return v___x_2513_;
}
else
{
uint8_t v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2514_ = 0;
v___x_2515_ = lean_box(v___x_2514_);
v___x_2516_ = lean_apply_2(v_toPure_2509_, lean_box(0), v___x_2515_);
return v___x_2516_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__0___boxed(lean_object* v_toPure_2517_, lean_object* v_b_2518_){
_start:
{
uint8_t v_b_boxed_2519_; lean_object* v_res_2520_; 
v_b_boxed_2519_ = lean_unbox(v_b_2518_);
v_res_2520_ = l_Lean_PersistentArray_allM___redArg___lam__0(v_toPure_2517_, v_b_boxed_2519_);
return v_res_2520_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg___lam__1(lean_object* v_p_2521_, lean_object* v_toBind_2522_, lean_object* v___f_2523_, lean_object* v_v_2524_){
_start:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2525_ = lean_apply_1(v_p_2521_, v_v_2524_);
v___x_2526_ = lean_apply_4(v_toBind_2522_, lean_box(0), lean_box(0), v___x_2525_, v___f_2523_);
return v___x_2526_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM___redArg(lean_object* v_inst_2527_, lean_object* v_a_2528_, lean_object* v_p_2529_){
_start:
{
lean_object* v_toApplicative_2530_; lean_object* v_toBind_2531_; lean_object* v_toPure_2532_; lean_object* v___f_2533_; lean_object* v___f_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; 
v_toApplicative_2530_ = lean_ctor_get(v_inst_2527_, 0);
v_toBind_2531_ = lean_ctor_get(v_inst_2527_, 1);
lean_inc_n(v_toBind_2531_, 2);
v_toPure_2532_ = lean_ctor_get(v_toApplicative_2530_, 1);
lean_inc(v_toPure_2532_);
v___f_2533_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2533_, 0, v_toPure_2532_);
lean_inc_ref(v___f_2533_);
v___f_2534_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_allM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2534_, 0, v_p_2529_);
lean_closure_set(v___f_2534_, 1, v_toBind_2531_);
lean_closure_set(v___f_2534_, 2, v___f_2533_);
v___x_2535_ = l_Lean_PersistentArray_anyM___redArg(v_inst_2527_, v_a_2528_, v___f_2534_);
v___x_2536_ = lean_apply_4(v_toBind_2531_, lean_box(0), lean_box(0), v___x_2535_, v___f_2533_);
return v___x_2536_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_allM(lean_object* v_00_u03b1_2537_, lean_object* v_m_2538_, lean_object* v_inst_2539_, lean_object* v_a_2540_, lean_object* v_p_2541_){
_start:
{
lean_object* v_toApplicative_2542_; lean_object* v_toBind_2543_; lean_object* v_toPure_2544_; lean_object* v___f_2545_; lean_object* v___f_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v_toApplicative_2542_ = lean_ctor_get(v_inst_2539_, 0);
v_toBind_2543_ = lean_ctor_get(v_inst_2539_, 1);
lean_inc_n(v_toBind_2543_, 2);
v_toPure_2544_ = lean_ctor_get(v_toApplicative_2542_, 1);
lean_inc(v_toPure_2544_);
v___f_2545_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2545_, 0, v_toPure_2544_);
lean_inc_ref(v___f_2545_);
v___f_2546_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_allM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2546_, 0, v_p_2541_);
lean_closure_set(v___f_2546_, 1, v_toBind_2543_);
lean_closure_set(v___f_2546_, 2, v___f_2545_);
v___x_2547_ = l_Lean_PersistentArray_anyM___redArg(v_inst_2539_, v_a_2540_, v___f_2546_);
v___x_2548_ = lean_apply_4(v_toBind_2543_, lean_box(0), lean_box(0), v___x_2547_, v___f_2545_);
return v___x_2548_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_any___redArg___lam__0(lean_object* v_p_2549_, lean_object* v_x_2550_){
_start:
{
lean_object* v___x_2551_; uint8_t v___x_2552_; 
v___x_2551_ = lean_apply_1(v_p_2549_, v_x_2550_);
v___x_2552_ = lean_unbox(v___x_2551_);
return v___x_2552_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___redArg___lam__0___boxed(lean_object* v_p_2553_, lean_object* v_x_2554_){
_start:
{
uint8_t v_res_2555_; lean_object* v_r_2556_; 
v_res_2555_ = l_Lean_PersistentArray_any___redArg___lam__0(v_p_2553_, v_x_2554_);
v_r_2556_ = lean_box(v_res_2555_);
return v_r_2556_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___redArg(lean_object* v_a_2557_, lean_object* v_p_2558_){
_start:
{
lean_object* v___f_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; 
v___f_2559_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2559_, 0, v_p_2558_);
v___x_2560_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2561_ = l_Lean_PersistentArray_anyM___redArg(v___x_2560_, v_a_2557_, v___f_2559_);
return v___x_2561_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_any(lean_object* v_00_u03b1_2562_, lean_object* v_a_2563_, lean_object* v_p_2564_){
_start:
{
lean_object* v___f_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; uint8_t v___x_2568_; 
v___f_2565_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2565_, 0, v_p_2564_);
v___x_2566_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2567_ = l_Lean_PersistentArray_anyM___redArg(v___x_2566_, v_a_2563_, v___f_2565_);
v___x_2568_ = lean_unbox(v___x_2567_);
lean_dec(v___x_2567_);
return v___x_2568_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_any___boxed(lean_object* v_00_u03b1_2569_, lean_object* v_a_2570_, lean_object* v_p_2571_){
_start:
{
uint8_t v_res_2572_; lean_object* v_r_2573_; 
v_res_2572_ = l_Lean_PersistentArray_any(v_00_u03b1_2569_, v_a_2570_, v_p_2571_);
v_r_2573_ = lean_box(v_res_2572_);
return v_r_2573_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all___redArg___lam__0(lean_object* v_p_2574_, lean_object* v_x_2575_){
_start:
{
lean_object* v___x_2576_; uint8_t v___x_2577_; 
v___x_2576_ = lean_apply_1(v_p_2574_, v_x_2575_);
v___x_2577_ = lean_unbox(v___x_2576_);
if (v___x_2577_ == 0)
{
uint8_t v___x_2578_; 
v___x_2578_ = 1;
return v___x_2578_;
}
else
{
uint8_t v___x_2579_; 
v___x_2579_ = 0;
return v___x_2579_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___redArg___lam__0___boxed(lean_object* v_p_2580_, lean_object* v_x_2581_){
_start:
{
uint8_t v_res_2582_; lean_object* v_r_2583_; 
v_res_2582_ = l_Lean_PersistentArray_all___redArg___lam__0(v_p_2580_, v_x_2581_);
v_r_2583_ = lean_box(v_res_2582_);
return v_r_2583_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all___redArg(lean_object* v_a_2584_, lean_object* v_p_2585_){
_start:
{
lean_object* v___f_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v___x_2589_; 
v___f_2586_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_all___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2586_, 0, v_p_2585_);
v___x_2587_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2588_ = l_Lean_PersistentArray_anyM___redArg(v___x_2587_, v_a_2584_, v___f_2586_);
v___x_2589_ = lean_unbox(v___x_2588_);
lean_dec(v___x_2588_);
if (v___x_2589_ == 0)
{
uint8_t v___x_2590_; 
v___x_2590_ = 1;
return v___x_2590_;
}
else
{
uint8_t v___x_2591_; 
v___x_2591_ = 0;
return v___x_2591_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___redArg___boxed(lean_object* v_a_2592_, lean_object* v_p_2593_){
_start:
{
uint8_t v_res_2594_; lean_object* v_r_2595_; 
v_res_2594_ = l_Lean_PersistentArray_all___redArg(v_a_2592_, v_p_2593_);
v_r_2595_ = lean_box(v_res_2594_);
return v_r_2595_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_all(lean_object* v_00_u03b1_2596_, lean_object* v_a_2597_, lean_object* v_p_2598_){
_start:
{
lean_object* v___f_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; uint8_t v___x_2602_; 
v___f_2599_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_all___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2599_, 0, v_p_2598_);
v___x_2600_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2601_ = l_Lean_PersistentArray_anyM___redArg(v___x_2600_, v_a_2597_, v___f_2599_);
v___x_2602_ = lean_unbox(v___x_2601_);
lean_dec(v___x_2601_);
if (v___x_2602_ == 0)
{
uint8_t v___x_2603_; 
v___x_2603_ = 1;
return v___x_2603_;
}
else
{
uint8_t v___x_2604_; 
v___x_2604_ = 0;
return v___x_2604_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_all___boxed(lean_object* v_00_u03b1_2605_, lean_object* v_a_2606_, lean_object* v_p_2607_){
_start:
{
uint8_t v_res_2608_; lean_object* v_r_2609_; 
v_res_2608_ = l_Lean_PersistentArray_all(v_00_u03b1_2605_, v_a_2606_, v_p_2607_);
v_r_2609_ = lean_box(v_res_2608_);
return v_r_2609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__0(lean_object* v_cs_2610_){
_start:
{
lean_object* v___x_2611_; 
v___x_2611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2611_, 0, v_cs_2610_);
return v___x_2611_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__2(lean_object* v_vs_2612_){
_start:
{
lean_object* v___x_2613_; 
v___x_2613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2613_, 0, v_vs_2612_);
return v___x_2613_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg(lean_object* v_inst_2616_, lean_object* v_f_2617_, lean_object* v_x_2618_){
_start:
{
if (lean_ptr_tag(v_x_2618_) == 0)
{
lean_object* v_toApplicative_2619_; lean_object* v_toFunctor_2620_; lean_object* v_cs_2621_; lean_object* v_map_2622_; lean_object* v___f_2623_; lean_object* v___f_2624_; size_t v_sz_2625_; size_t v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; 
v_toApplicative_2619_ = lean_ctor_get(v_inst_2616_, 0);
v_toFunctor_2620_ = lean_ctor_get(v_toApplicative_2619_, 0);
v_cs_2621_ = lean_ctor_get(v_x_2618_, 0);
lean_inc_ref(v_cs_2621_);
lean_dec_ref_known(v_x_2618_, 1);
v_map_2622_ = lean_ctor_get(v_toFunctor_2620_, 0);
lean_inc(v_map_2622_);
v___f_2623_ = ((lean_object*)(l_Lean_PersistentArray_mapMAux___redArg___closed__0));
lean_inc_ref(v_inst_2616_);
v___f_2624_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_mapMAux___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2624_, 0, v_inst_2616_);
lean_closure_set(v___f_2624_, 1, v_f_2617_);
v_sz_2625_ = lean_array_size(v_cs_2621_);
v___x_2626_ = ((size_t)0ULL);
v___x_2627_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2616_, v___f_2624_, v_sz_2625_, v___x_2626_, v_cs_2621_);
v___x_2628_ = lean_apply_4(v_map_2622_, lean_box(0), lean_box(0), v___f_2623_, v___x_2627_);
return v___x_2628_;
}
else
{
lean_object* v_toApplicative_2629_; lean_object* v_toFunctor_2630_; lean_object* v_vs_2631_; lean_object* v_map_2632_; lean_object* v___f_2633_; size_t v_sz_2634_; size_t v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; 
v_toApplicative_2629_ = lean_ctor_get(v_inst_2616_, 0);
v_toFunctor_2630_ = lean_ctor_get(v_toApplicative_2629_, 0);
v_vs_2631_ = lean_ctor_get(v_x_2618_, 0);
lean_inc_ref(v_vs_2631_);
lean_dec_ref_known(v_x_2618_, 1);
v_map_2632_ = lean_ctor_get(v_toFunctor_2630_, 0);
lean_inc(v_map_2632_);
v___f_2633_ = ((lean_object*)(l_Lean_PersistentArray_mapMAux___redArg___closed__1));
v_sz_2634_ = lean_array_size(v_vs_2631_);
v___x_2635_ = ((size_t)0ULL);
v___x_2636_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2616_, v_f_2617_, v_sz_2634_, v___x_2635_, v_vs_2631_);
v___x_2637_ = lean_apply_4(v_map_2632_, lean_box(0), lean_box(0), v___f_2633_, v___x_2636_);
return v___x_2637_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___redArg___lam__1(lean_object* v_inst_2638_, lean_object* v_f_2639_, lean_object* v_c_2640_){
_start:
{
lean_object* v___x_2641_; 
v___x_2641_ = l_Lean_PersistentArray_mapMAux___redArg(v_inst_2638_, v_f_2639_, v_c_2640_);
return v___x_2641_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux(lean_object* v_00_u03b1_2642_, lean_object* v_m_2643_, lean_object* v_inst_2644_, lean_object* v_00_u03b2_2645_, lean_object* v_f_2646_, lean_object* v_x_2647_){
_start:
{
lean_object* v___x_2648_; 
v___x_2648_ = l_Lean_PersistentArray_mapMAux___redArg(v_inst_2644_, v_f_2646_, v_x_2647_);
return v___x_2648_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__0(lean_object* v_root_2649_, lean_object* v_size_2650_, size_t v_shift_2651_, lean_object* v_tailOff_2652_, lean_object* v_toPure_2653_, lean_object* v_tail_2654_){
_start:
{
lean_object* v___x_2655_; lean_object* v___x_2656_; 
v___x_2655_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2655_, 0, v_root_2649_);
lean_ctor_set(v___x_2655_, 1, v_tail_2654_);
lean_ctor_set(v___x_2655_, 2, v_size_2650_);
lean_ctor_set(v___x_2655_, 3, v_tailOff_2652_);
lean_ctor_set_usize(v___x_2655_, 4, v_shift_2651_);
v___x_2656_ = lean_apply_2(v_toPure_2653_, lean_box(0), v___x_2655_);
return v___x_2656_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__0___boxed(lean_object* v_root_2657_, lean_object* v_size_2658_, lean_object* v_shift_2659_, lean_object* v_tailOff_2660_, lean_object* v_toPure_2661_, lean_object* v_tail_2662_){
_start:
{
size_t v_shift_boxed_2663_; lean_object* v_res_2664_; 
v_shift_boxed_2663_ = lean_unbox_usize(v_shift_2659_);
lean_dec(v_shift_2659_);
v_res_2664_ = l_Lean_PersistentArray_mapM___redArg___lam__0(v_root_2657_, v_size_2658_, v_shift_boxed_2663_, v_tailOff_2660_, v_toPure_2661_, v_tail_2662_);
return v_res_2664_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__1(lean_object* v_size_2665_, size_t v_shift_2666_, lean_object* v_tailOff_2667_, lean_object* v_toPure_2668_, lean_object* v_tail_2669_, lean_object* v_inst_2670_, lean_object* v_f_2671_, lean_object* v_toBind_2672_, lean_object* v_root_2673_){
_start:
{
lean_object* v___x_2674_; lean_object* v___f_2675_; size_t v_sz_2676_; size_t v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; 
v___x_2674_ = lean_box_usize(v_shift_2666_);
v___f_2675_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_mapM___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2675_, 0, v_root_2673_);
lean_closure_set(v___f_2675_, 1, v_size_2665_);
lean_closure_set(v___f_2675_, 2, v___x_2674_);
lean_closure_set(v___f_2675_, 3, v_tailOff_2667_);
lean_closure_set(v___f_2675_, 4, v_toPure_2668_);
v_sz_2676_ = lean_array_size(v_tail_2669_);
v___x_2677_ = ((size_t)0ULL);
v___x_2678_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2670_, v_f_2671_, v_sz_2676_, v___x_2677_, v_tail_2669_);
v___x_2679_ = lean_apply_4(v_toBind_2672_, lean_box(0), lean_box(0), v___x_2678_, v___f_2675_);
return v___x_2679_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg___lam__1___boxed(lean_object* v_size_2680_, lean_object* v_shift_2681_, lean_object* v_tailOff_2682_, lean_object* v_toPure_2683_, lean_object* v_tail_2684_, lean_object* v_inst_2685_, lean_object* v_f_2686_, lean_object* v_toBind_2687_, lean_object* v_root_2688_){
_start:
{
size_t v_shift_boxed_2689_; lean_object* v_res_2690_; 
v_shift_boxed_2689_ = lean_unbox_usize(v_shift_2681_);
lean_dec(v_shift_2681_);
v_res_2690_ = l_Lean_PersistentArray_mapM___redArg___lam__1(v_size_2680_, v_shift_boxed_2689_, v_tailOff_2682_, v_toPure_2683_, v_tail_2684_, v_inst_2685_, v_f_2686_, v_toBind_2687_, v_root_2688_);
return v_res_2690_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___redArg(lean_object* v_inst_2691_, lean_object* v_f_2692_, lean_object* v_t_2693_){
_start:
{
lean_object* v_toApplicative_2694_; lean_object* v_toBind_2695_; lean_object* v_root_2696_; lean_object* v_tail_2697_; lean_object* v_size_2698_; size_t v_shift_2699_; lean_object* v_tailOff_2700_; lean_object* v_toPure_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___f_2704_; lean_object* v___x_2705_; 
v_toApplicative_2694_ = lean_ctor_get(v_inst_2691_, 0);
v_toBind_2695_ = lean_ctor_get(v_inst_2691_, 1);
lean_inc_n(v_toBind_2695_, 2);
v_root_2696_ = lean_ctor_get(v_t_2693_, 0);
lean_inc_ref(v_root_2696_);
v_tail_2697_ = lean_ctor_get(v_t_2693_, 1);
lean_inc_ref(v_tail_2697_);
v_size_2698_ = lean_ctor_get(v_t_2693_, 2);
lean_inc(v_size_2698_);
v_shift_2699_ = lean_ctor_get_usize(v_t_2693_, 4);
v_tailOff_2700_ = lean_ctor_get(v_t_2693_, 3);
lean_inc(v_tailOff_2700_);
lean_dec_ref(v_t_2693_);
v_toPure_2701_ = lean_ctor_get(v_toApplicative_2694_, 1);
lean_inc(v_toPure_2701_);
lean_inc(v_f_2692_);
lean_inc_ref(v_inst_2691_);
v___x_2702_ = l_Lean_PersistentArray_mapMAux___redArg(v_inst_2691_, v_f_2692_, v_root_2696_);
v___x_2703_ = lean_box_usize(v_shift_2699_);
v___f_2704_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_mapM___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_2704_, 0, v_size_2698_);
lean_closure_set(v___f_2704_, 1, v___x_2703_);
lean_closure_set(v___f_2704_, 2, v_tailOff_2700_);
lean_closure_set(v___f_2704_, 3, v_toPure_2701_);
lean_closure_set(v___f_2704_, 4, v_tail_2697_);
lean_closure_set(v___f_2704_, 5, v_inst_2691_);
lean_closure_set(v___f_2704_, 6, v_f_2692_);
lean_closure_set(v___f_2704_, 7, v_toBind_2695_);
v___x_2705_ = lean_apply_4(v_toBind_2695_, lean_box(0), lean_box(0), v___x_2702_, v___f_2704_);
return v___x_2705_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM(lean_object* v_00_u03b1_2706_, lean_object* v_m_2707_, lean_object* v_inst_2708_, lean_object* v_00_u03b2_2709_, lean_object* v_f_2710_, lean_object* v_t_2711_){
_start:
{
lean_object* v___x_2712_; 
v___x_2712_ = l_Lean_PersistentArray_mapM___redArg(v_inst_2708_, v_f_2710_, v_t_2711_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map___redArg___lam__0(lean_object* v_f_2713_, lean_object* v_x_2714_){
_start:
{
lean_object* v___x_2715_; 
v___x_2715_ = lean_apply_1(v_f_2713_, v_x_2714_);
return v___x_2715_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map___redArg(lean_object* v_f_2720_, lean_object* v_t_2721_){
_start:
{
lean_object* v___f_2722_; lean_object* v___y_2724_; lean_object* v___x_2741_; uint8_t v___x_2742_; 
v___f_2722_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2722_, 0, v_f_2720_);
v___x_2741_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2742_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg(v_t_2721_);
if (v___x_2742_ == 0)
{
lean_object* v_root_2743_; lean_object* v___x_2744_; 
v_root_2743_ = lean_ctor_get(v_t_2721_, 0);
lean_inc_ref(v_root_2743_);
lean_inc_ref(v___f_2722_);
v___x_2744_ = l_Lean_PersistentArray_mapMAux___redArg(v___x_2741_, v___f_2722_, v_root_2743_);
v___y_2724_ = v___x_2744_;
goto v___jp_2723_;
}
else
{
lean_object* v___x_2745_; 
v___x_2745_ = ((lean_object*)(l_Lean_PersistentArray_map___redArg___closed__1));
v___y_2724_ = v___x_2745_;
goto v___jp_2723_;
}
v___jp_2723_:
{
lean_object* v_tail_2725_; lean_object* v_size_2726_; size_t v_shift_2727_; lean_object* v_tailOff_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2739_; 
v_tail_2725_ = lean_ctor_get(v_t_2721_, 1);
v_size_2726_ = lean_ctor_get(v_t_2721_, 2);
v_shift_2727_ = lean_ctor_get_usize(v_t_2721_, 4);
v_tailOff_2728_ = lean_ctor_get(v_t_2721_, 3);
v_isSharedCheck_2739_ = !lean_is_exclusive(v_t_2721_);
if (v_isSharedCheck_2739_ == 0)
{
lean_object* v_unused_2740_; 
v_unused_2740_ = lean_ctor_get(v_t_2721_, 0);
lean_dec(v_unused_2740_);
v___x_2730_ = v_t_2721_;
v_isShared_2731_ = v_isSharedCheck_2739_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_tailOff_2728_);
lean_inc(v_size_2726_);
lean_inc(v_tail_2725_);
lean_dec(v_t_2721_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2739_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
lean_object* v___x_2732_; size_t v_sz_2733_; size_t v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2737_; 
v___x_2732_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v_sz_2733_ = lean_array_size(v_tail_2725_);
v___x_2734_ = ((size_t)0ULL);
v___x_2735_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2732_, v___f_2722_, v_sz_2733_, v___x_2734_, v_tail_2725_);
if (v_isShared_2731_ == 0)
{
lean_ctor_set(v___x_2730_, 1, v___x_2735_);
lean_ctor_set(v___x_2730_, 0, v___y_2724_);
v___x_2737_ = v___x_2730_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___y_2724_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_2738_, 2, v_size_2726_);
lean_ctor_set(v_reuseFailAlloc_2738_, 3, v_tailOff_2728_);
lean_ctor_set_usize(v_reuseFailAlloc_2738_, 4, v_shift_2727_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
return v___x_2737_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_map(lean_object* v_00_u03b1_2746_, lean_object* v_00_u03b2_2747_, lean_object* v_f_2748_, lean_object* v_t_2749_){
_start:
{
lean_object* v___f_2750_; lean_object* v___y_2752_; lean_object* v___x_2769_; uint8_t v___x_2770_; 
v___f_2750_ = lean_alloc_closure((void*)(l_Lean_PersistentArray_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2750_, 0, v_f_2748_);
v___x_2769_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v___x_2770_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot___redArg(v_t_2749_);
if (v___x_2770_ == 0)
{
lean_object* v_root_2771_; lean_object* v___x_2772_; 
v_root_2771_ = lean_ctor_get(v_t_2749_, 0);
lean_inc_ref(v_root_2771_);
lean_inc_ref(v___f_2750_);
v___x_2772_ = l_Lean_PersistentArray_mapMAux___redArg(v___x_2769_, v___f_2750_, v_root_2771_);
v___y_2752_ = v___x_2772_;
goto v___jp_2751_;
}
else
{
lean_object* v___x_2773_; 
v___x_2773_ = ((lean_object*)(l_Lean_PersistentArray_map___redArg___closed__1));
v___y_2752_ = v___x_2773_;
goto v___jp_2751_;
}
v___jp_2751_:
{
lean_object* v_tail_2753_; lean_object* v_size_2754_; size_t v_shift_2755_; lean_object* v_tailOff_2756_; lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2767_; 
v_tail_2753_ = lean_ctor_get(v_t_2749_, 1);
v_size_2754_ = lean_ctor_get(v_t_2749_, 2);
v_shift_2755_ = lean_ctor_get_usize(v_t_2749_, 4);
v_tailOff_2756_ = lean_ctor_get(v_t_2749_, 3);
v_isSharedCheck_2767_ = !lean_is_exclusive(v_t_2749_);
if (v_isSharedCheck_2767_ == 0)
{
lean_object* v_unused_2768_; 
v_unused_2768_ = lean_ctor_get(v_t_2749_, 0);
lean_dec(v_unused_2768_);
v___x_2758_ = v_t_2749_;
v_isShared_2759_ = v_isSharedCheck_2767_;
goto v_resetjp_2757_;
}
else
{
lean_inc(v_tailOff_2756_);
lean_inc(v_size_2754_);
lean_inc(v_tail_2753_);
lean_dec(v_t_2749_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2767_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v___x_2760_; size_t v_sz_2761_; size_t v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2765_; 
v___x_2760_ = ((lean_object*)(l_Lean_PersistentArray_foldl___redArg___closed__9));
v_sz_2761_ = lean_array_size(v_tail_2753_);
v___x_2762_ = ((size_t)0ULL);
v___x_2763_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2760_, v___f_2750_, v_sz_2761_, v___x_2762_, v_tail_2753_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 1, v___x_2763_);
lean_ctor_set(v___x_2758_, 0, v___y_2752_);
v___x_2765_ = v___x_2758_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v___y_2752_);
lean_ctor_set(v_reuseFailAlloc_2766_, 1, v___x_2763_);
lean_ctor_set(v_reuseFailAlloc_2766_, 2, v_size_2754_);
lean_ctor_set(v_reuseFailAlloc_2766_, 3, v_tailOff_2756_);
lean_ctor_set_usize(v_reuseFailAlloc_2766_, 4, v_shift_2755_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
return v___x_2765_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___redArg(lean_object* v_x_2774_, lean_object* v_x_2775_, lean_object* v_x_2776_){
_start:
{
if (lean_ptr_tag(v_x_2774_) == 0)
{
lean_object* v_cs_2777_; lean_object* v_numNodes_2778_; lean_object* v_depth_2779_; lean_object* v_tailSize_2780_; lean_object* v___x_2782_; uint8_t v_isShared_2783_; uint8_t v_isSharedCheck_2798_; 
v_cs_2777_ = lean_ctor_get(v_x_2774_, 0);
v_numNodes_2778_ = lean_ctor_get(v_x_2775_, 0);
v_depth_2779_ = lean_ctor_get(v_x_2775_, 1);
v_tailSize_2780_ = lean_ctor_get(v_x_2775_, 2);
v_isSharedCheck_2798_ = !lean_is_exclusive(v_x_2775_);
if (v_isSharedCheck_2798_ == 0)
{
v___x_2782_ = v_x_2775_;
v_isShared_2783_ = v_isSharedCheck_2798_;
goto v_resetjp_2781_;
}
else
{
lean_inc(v_tailSize_2780_);
lean_inc(v_depth_2779_);
lean_inc(v_numNodes_2778_);
lean_dec(v_x_2775_);
v___x_2782_ = lean_box(0);
v_isShared_2783_ = v_isSharedCheck_2798_;
goto v_resetjp_2781_;
}
v_resetjp_2781_:
{
lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___y_2787_; uint8_t v___x_2797_; 
v___x_2784_ = lean_unsigned_to_nat(1u);
v___x_2785_ = lean_nat_add(v_numNodes_2778_, v___x_2784_);
lean_dec(v_numNodes_2778_);
v___x_2797_ = lean_nat_dec_le(v_x_2776_, v_depth_2779_);
if (v___x_2797_ == 0)
{
lean_dec(v_depth_2779_);
lean_inc(v_x_2776_);
v___y_2787_ = v_x_2776_;
goto v___jp_2786_;
}
else
{
v___y_2787_ = v_depth_2779_;
goto v___jp_2786_;
}
v___jp_2786_:
{
lean_object* v___x_2789_; 
if (v_isShared_2783_ == 0)
{
lean_ctor_set(v___x_2782_, 1, v___y_2787_);
lean_ctor_set(v___x_2782_, 0, v___x_2785_);
v___x_2789_ = v___x_2782_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v___x_2785_);
lean_ctor_set(v_reuseFailAlloc_2796_, 1, v___y_2787_);
lean_ctor_set(v_reuseFailAlloc_2796_, 2, v_tailSize_2780_);
v___x_2789_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; uint8_t v___x_2792_; 
v___x_2790_ = lean_unsigned_to_nat(0u);
v___x_2791_ = lean_array_get_size(v_cs_2777_);
v___x_2792_ = lean_nat_dec_lt(v___x_2790_, v___x_2791_);
if (v___x_2792_ == 0)
{
lean_dec(v_x_2776_);
return v___x_2789_;
}
else
{
size_t v___x_2793_; size_t v___x_2794_; lean_object* v___x_2795_; 
v___x_2793_ = ((size_t)0ULL);
v___x_2794_ = lean_usize_of_nat(v___x_2791_);
v___x_2795_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(v_x_2776_, v_cs_2777_, v___x_2793_, v___x_2794_, v___x_2789_);
lean_dec(v_x_2776_);
return v___x_2795_;
}
}
}
}
}
else
{
lean_object* v_numNodes_2799_; lean_object* v_depth_2800_; lean_object* v_tailSize_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2814_; 
v_numNodes_2799_ = lean_ctor_get(v_x_2775_, 0);
v_depth_2800_ = lean_ctor_get(v_x_2775_, 1);
v_tailSize_2801_ = lean_ctor_get(v_x_2775_, 2);
v_isSharedCheck_2814_ = !lean_is_exclusive(v_x_2775_);
if (v_isSharedCheck_2814_ == 0)
{
v___x_2803_ = v_x_2775_;
v_isShared_2804_ = v_isSharedCheck_2814_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_tailSize_2801_);
lean_inc(v_depth_2800_);
lean_inc(v_numNodes_2799_);
lean_dec(v_x_2775_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2814_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
lean_object* v___x_2805_; lean_object* v___x_2806_; uint8_t v___x_2807_; 
v___x_2805_ = lean_unsigned_to_nat(1u);
v___x_2806_ = lean_nat_add(v_numNodes_2799_, v___x_2805_);
lean_dec(v_numNodes_2799_);
v___x_2807_ = lean_nat_dec_le(v_x_2776_, v_depth_2800_);
if (v___x_2807_ == 0)
{
lean_object* v___x_2809_; 
lean_dec(v_depth_2800_);
if (v_isShared_2804_ == 0)
{
lean_ctor_set(v___x_2803_, 1, v_x_2776_);
lean_ctor_set(v___x_2803_, 0, v___x_2806_);
v___x_2809_ = v___x_2803_;
goto v_reusejp_2808_;
}
else
{
lean_object* v_reuseFailAlloc_2810_; 
v_reuseFailAlloc_2810_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2810_, 0, v___x_2806_);
lean_ctor_set(v_reuseFailAlloc_2810_, 1, v_x_2776_);
lean_ctor_set(v_reuseFailAlloc_2810_, 2, v_tailSize_2801_);
v___x_2809_ = v_reuseFailAlloc_2810_;
goto v_reusejp_2808_;
}
v_reusejp_2808_:
{
return v___x_2809_;
}
}
else
{
lean_object* v___x_2812_; 
lean_dec(v_x_2776_);
if (v_isShared_2804_ == 0)
{
lean_ctor_set(v___x_2803_, 0, v___x_2806_);
v___x_2812_ = v___x_2803_;
goto v_reusejp_2811_;
}
else
{
lean_object* v_reuseFailAlloc_2813_; 
v_reuseFailAlloc_2813_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2813_, 0, v___x_2806_);
lean_ctor_set(v_reuseFailAlloc_2813_, 1, v_depth_2800_);
lean_ctor_set(v_reuseFailAlloc_2813_, 2, v_tailSize_2801_);
v___x_2812_ = v_reuseFailAlloc_2813_;
goto v_reusejp_2811_;
}
v_reusejp_2811_:
{
return v___x_2812_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(lean_object* v_x_2815_, lean_object* v_as_2816_, size_t v_i_2817_, size_t v_stop_2818_, lean_object* v_b_2819_){
_start:
{
uint8_t v___x_2820_; 
v___x_2820_ = lean_usize_dec_eq(v_i_2817_, v_stop_2818_);
if (v___x_2820_ == 0)
{
lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; size_t v___x_2825_; size_t v___x_2826_; 
v___x_2821_ = lean_array_uget_borrowed(v_as_2816_, v_i_2817_);
v___x_2822_ = lean_unsigned_to_nat(1u);
v___x_2823_ = lean_nat_add(v_x_2815_, v___x_2822_);
v___x_2824_ = l_Lean_PersistentArray_collectStats___redArg(v___x_2821_, v_b_2819_, v___x_2823_);
v___x_2825_ = ((size_t)1ULL);
v___x_2826_ = lean_usize_add(v_i_2817_, v___x_2825_);
v_i_2817_ = v___x_2826_;
v_b_2819_ = v___x_2824_;
goto _start;
}
else
{
return v_b_2819_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg___boxed(lean_object* v_x_2828_, lean_object* v_as_2829_, lean_object* v_i_2830_, lean_object* v_stop_2831_, lean_object* v_b_2832_){
_start:
{
size_t v_i_boxed_2833_; size_t v_stop_boxed_2834_; lean_object* v_res_2835_; 
v_i_boxed_2833_ = lean_unbox_usize(v_i_2830_);
lean_dec(v_i_2830_);
v_stop_boxed_2834_ = lean_unbox_usize(v_stop_2831_);
lean_dec(v_stop_2831_);
v_res_2835_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(v_x_2828_, v_as_2829_, v_i_boxed_2833_, v_stop_boxed_2834_, v_b_2832_);
lean_dec_ref(v_as_2829_);
lean_dec(v_x_2828_);
return v_res_2835_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___redArg___boxed(lean_object* v_x_2836_, lean_object* v_x_2837_, lean_object* v_x_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_Lean_PersistentArray_collectStats___redArg(v_x_2836_, v_x_2837_, v_x_2838_);
lean_dec_ref(v_x_2836_);
return v_res_2839_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats(lean_object* v_00_u03b1_2840_, lean_object* v_x_2841_, lean_object* v_x_2842_, lean_object* v_x_2843_){
_start:
{
lean_object* v___x_2844_; 
v___x_2844_ = l_Lean_PersistentArray_collectStats___redArg(v_x_2841_, v_x_2842_, v_x_2843_);
return v___x_2844_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_collectStats___boxed(lean_object* v_00_u03b1_2845_, lean_object* v_x_2846_, lean_object* v_x_2847_, lean_object* v_x_2848_){
_start:
{
lean_object* v_res_2849_; 
v_res_2849_ = l_Lean_PersistentArray_collectStats(v_00_u03b1_2845_, v_x_2846_, v_x_2847_, v_x_2848_);
lean_dec_ref(v_x_2846_);
return v_res_2849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0(lean_object* v_00_u03b1_2850_, lean_object* v_x_2851_, lean_object* v_as_2852_, size_t v_i_2853_, size_t v_stop_2854_, lean_object* v_b_2855_){
_start:
{
lean_object* v___x_2856_; 
v___x_2856_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___redArg(v_x_2851_, v_as_2852_, v_i_2853_, v_stop_2854_, v_b_2855_);
return v___x_2856_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0___boxed(lean_object* v_00_u03b1_2857_, lean_object* v_x_2858_, lean_object* v_as_2859_, lean_object* v_i_2860_, lean_object* v_stop_2861_, lean_object* v_b_2862_){
_start:
{
size_t v_i_boxed_2863_; size_t v_stop_boxed_2864_; lean_object* v_res_2865_; 
v_i_boxed_2863_ = lean_unbox_usize(v_i_2860_);
lean_dec(v_i_2860_);
v_stop_boxed_2864_ = lean_unbox_usize(v_stop_2861_);
lean_dec(v_stop_2861_);
v_res_2865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_collectStats_spec__0(v_00_u03b1_2857_, v_x_2858_, v_as_2859_, v_i_boxed_2863_, v_stop_boxed_2864_, v_b_2862_);
lean_dec_ref(v_as_2859_);
lean_dec(v_x_2858_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___redArg(lean_object* v_r_2866_){
_start:
{
lean_object* v_root_2867_; lean_object* v_tail_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; 
v_root_2867_ = lean_ctor_get(v_r_2866_, 0);
v_tail_2868_ = lean_ctor_get(v_r_2866_, 1);
v___x_2869_ = lean_unsigned_to_nat(0u);
v___x_2870_ = lean_array_get_size(v_tail_2868_);
v___x_2871_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2871_, 0, v___x_2869_);
lean_ctor_set(v___x_2871_, 1, v___x_2869_);
lean_ctor_set(v___x_2871_, 2, v___x_2870_);
v___x_2872_ = l_Lean_PersistentArray_collectStats___redArg(v_root_2867_, v___x_2871_, v___x_2869_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___redArg___boxed(lean_object* v_r_2873_){
_start:
{
lean_object* v_res_2874_; 
v_res_2874_ = l_Lean_PersistentArray_stats___redArg(v_r_2873_);
lean_dec_ref(v_r_2873_);
return v_res_2874_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats(lean_object* v_00_u03b1_2875_, lean_object* v_r_2876_){
_start:
{
lean_object* v___x_2877_; 
v___x_2877_ = l_Lean_PersistentArray_stats___redArg(v_r_2876_);
return v___x_2877_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_stats___boxed(lean_object* v_00_u03b1_2878_, lean_object* v_r_2879_){
_start:
{
lean_object* v_res_2880_; 
v_res_2880_ = l_Lean_PersistentArray_stats(v_00_u03b1_2878_, v_r_2879_);
lean_dec_ref(v_r_2879_);
return v_res_2880_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_Stats_toString(lean_object* v_s_2885_){
_start:
{
lean_object* v_numNodes_2886_; lean_object* v_depth_2887_; lean_object* v_tailSize_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; 
v_numNodes_2886_ = lean_ctor_get(v_s_2885_, 0);
v_depth_2887_ = lean_ctor_get(v_s_2885_, 1);
v_tailSize_2888_ = lean_ctor_get(v_s_2885_, 2);
v___x_2889_ = ((lean_object*)(l_Lean_PersistentArray_Stats_toString___closed__0));
v___x_2890_ = l_Nat_reprFast(v_numNodes_2886_);
v___x_2891_ = lean_string_append(v___x_2889_, v___x_2890_);
lean_dec_ref(v___x_2890_);
v___x_2892_ = ((lean_object*)(l_Lean_PersistentArray_Stats_toString___closed__1));
v___x_2893_ = lean_string_append(v___x_2891_, v___x_2892_);
v___x_2894_ = l_Nat_reprFast(v_depth_2887_);
v___x_2895_ = lean_string_append(v___x_2893_, v___x_2894_);
lean_dec_ref(v___x_2894_);
v___x_2896_ = ((lean_object*)(l_Lean_PersistentArray_Stats_toString___closed__2));
v___x_2897_ = lean_string_append(v___x_2895_, v___x_2896_);
v___x_2898_ = l_Nat_reprFast(v_tailSize_2888_);
v___x_2899_ = lean_string_append(v___x_2897_, v___x_2898_);
lean_dec_ref(v___x_2898_);
v___x_2900_ = ((lean_object*)(l_Lean_PersistentArray_Stats_toString___closed__3));
v___x_2901_ = lean_string_append(v___x_2899_, v___x_2900_);
return v___x_2901_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_Stats_toString___boxed(lean_object* v_s_2902_){
_start:
{
lean_object* v_res_2903_; 
v_res_2903_ = l_Lean_PersistentArray_Stats_toString(v_s_2902_);
lean_dec_ref(v_s_2902_);
return v_res_2903_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___redArg(lean_object* v_v_2906_, lean_object* v_j_2907_, lean_object* v_a_2908_){
_start:
{
lean_object* v_zero_2909_; uint8_t v_isZero_2910_; 
v_zero_2909_ = lean_unsigned_to_nat(0u);
v_isZero_2910_ = lean_nat_dec_eq(v_j_2907_, v_zero_2909_);
if (v_isZero_2910_ == 1)
{
lean_dec(v_j_2907_);
lean_dec(v_v_2906_);
return v_a_2908_;
}
else
{
lean_object* v_one_2911_; lean_object* v_n_2912_; lean_object* v___x_2913_; 
v_one_2911_ = lean_unsigned_to_nat(1u);
v_n_2912_ = lean_nat_sub(v_j_2907_, v_one_2911_);
lean_dec(v_j_2907_);
lean_inc(v_v_2906_);
v___x_2913_ = l_Lean_PersistentArray_push___redArg(v_a_2908_, v_v_2906_);
v_j_2907_ = v_n_2912_;
v_a_2908_ = v___x_2913_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkPersistentArray___redArg(lean_object* v_n_2915_, lean_object* v_v_2916_){
_start:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; 
v___x_2917_ = lean_obj_once(&l_Lean_PersistentArray_empty___closed__0, &l_Lean_PersistentArray_empty___closed__0_once, _init_l_Lean_PersistentArray_empty___closed__0);
v___x_2918_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___redArg(v_v_2916_, v_n_2915_, v___x_2917_);
return v___x_2918_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPersistentArray(lean_object* v_00_u03b1_2919_, lean_object* v_n_2920_, lean_object* v_v_2921_){
_start:
{
lean_object* v___x_2922_; 
v___x_2922_ = l_Lean_mkPersistentArray___redArg(v_n_2920_, v_v_2921_);
return v___x_2922_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0(lean_object* v_00_u03b1_2923_, lean_object* v_v_2924_, lean_object* v_n_2925_, lean_object* v_j_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_){
_start:
{
lean_object* v___x_2929_; 
v___x_2929_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___redArg(v_v_2924_, v_j_2926_, v_a_2928_);
return v___x_2929_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0___boxed(lean_object* v_00_u03b1_2930_, lean_object* v_v_2931_, lean_object* v_n_2932_, lean_object* v_j_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_){
_start:
{
lean_object* v_res_2936_; 
v_res_2936_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_mkPersistentArray_spec__0(v_00_u03b1_2930_, v_v_2931_, v_n_2932_, v_j_2933_, v_a_2934_, v_a_2935_);
lean_dec(v_n_2932_);
return v_res_2936_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPArray___redArg(lean_object* v_n_2937_, lean_object* v_v_2938_){
_start:
{
lean_object* v___x_2939_; 
v___x_2939_ = l_Lean_mkPersistentArray___redArg(v_n_2937_, v_v_2938_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPArray(lean_object* v_00_u03b1_2940_, lean_object* v_n_2941_, lean_object* v_v_2942_){
_start:
{
lean_object* v___x_2943_; 
v___x_2943_ = l_Lean_mkPersistentArray___redArg(v_n_2941_, v_v_2942_);
return v___x_2943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop___redArg(lean_object* v_a_2944_, lean_object* v_a_2945_){
_start:
{
if (!lean_is_scalar(v_a_2944_))
{
lean_object* v_head_2946_; lean_object* v_tail_2947_; lean_object* v___x_2948_; 
v_head_2946_ = lean_ctor_get(v_a_2944_, 0);
lean_inc(v_head_2946_);
v_tail_2947_ = lean_ctor_get(v_a_2944_, 1);
lean_inc(v_tail_2947_);
lean_dec_ref_known(v_a_2944_, 2);
v___x_2948_ = l_Lean_PersistentArray_push___redArg(v_a_2945_, v_head_2946_);
v_a_2944_ = v_tail_2947_;
v_a_2945_ = v___x_2948_;
goto _start;
}
else
{
return v_a_2945_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop(lean_object* v_00_u03b1_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_){
_start:
{
lean_object* v___x_2953_; 
v___x_2953_ = l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop___redArg(v_a_2951_, v_a_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toPArray_x27___redArg(lean_object* v_xs_2954_){
_start:
{
lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___x_2955_ = lean_unsigned_to_nat(32u);
v___x_2956_ = lean_mk_empty_array_with_capacity(v___x_2955_);
lean_dec_ref(v___x_2956_);
v___x_2957_ = lean_obj_once(&l_Lean_instInhabitedPersistentArray_default___redArg___closed__1, &l_Lean_instInhabitedPersistentArray_default___redArg___closed__1_once, _init_l_Lean_instInhabitedPersistentArray_default___redArg___closed__1);
v___x_2958_ = l___private_Lean_Data_PersistentArray_0__Lean_List_toPArray_x27_loop___redArg(v_xs_2954_, v___x_2957_);
return v___x_2958_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toPArray_x27(lean_object* v_00_u03b1_2959_, lean_object* v_xs_2960_){
_start:
{
lean_object* v___x_2961_; 
v___x_2961_ = l_Lean_List_toPArray_x27___redArg(v_xs_2960_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___redArg(lean_object* v_xs_2962_){
_start:
{
lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; uint8_t v___x_2966_; 
v___x_2963_ = lean_obj_once(&l_Lean_PersistentArray_empty___closed__0, &l_Lean_PersistentArray_empty___closed__0_once, _init_l_Lean_PersistentArray_empty___closed__0);
v___x_2964_ = lean_unsigned_to_nat(0u);
v___x_2965_ = lean_array_get_size(v_xs_2962_);
v___x_2966_ = lean_nat_dec_lt(v___x_2964_, v___x_2965_);
if (v___x_2966_ == 0)
{
return v___x_2963_;
}
else
{
size_t v___x_2967_; size_t v___x_2968_; lean_object* v___x_2969_; 
v___x_2967_ = ((size_t)0ULL);
v___x_2968_ = lean_usize_of_nat(v___x_2965_);
v___x_2969_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_PersistentArray_append_spec__0_spec__1___redArg(v_xs_2962_, v___x_2967_, v___x_2968_, v___x_2963_);
return v___x_2969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___redArg___boxed(lean_object* v_xs_2970_){
_start:
{
lean_object* v_res_2971_; 
v_res_2971_ = l_Lean_Array_toPArray_x27___redArg(v_xs_2970_);
lean_dec_ref(v_xs_2970_);
return v_res_2971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27(lean_object* v_00_u03b1_2972_, lean_object* v_xs_2973_){
_start:
{
lean_object* v___x_2974_; 
v___x_2974_ = l_Lean_Array_toPArray_x27___redArg(v_xs_2973_);
return v___x_2974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toPArray_x27___boxed(lean_object* v_00_u03b1_2975_, lean_object* v_xs_2976_){
_start:
{
lean_object* v_res_2977_; 
v_res_2977_ = l_Lean_Array_toPArray_x27(v_00_u03b1_2975_, v_xs_2976_);
lean_dec_ref(v_xs_2976_);
return v_res_2977_;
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
