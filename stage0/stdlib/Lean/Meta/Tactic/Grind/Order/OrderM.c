// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Order.OrderM
// Imports: public import Lean.Meta.Tactic.Grind.Order.Types public import Lean.Meta.Sym.Arith.Types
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Order_get_x27___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_rightpad___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getIntExpr___redArg(lean_object*);
extern lean_object* l_Lean_Meta_Grind_Order_orderExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_OrderM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_OrderM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_OrderM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_OrderM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getStructId___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getStructId___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getStructId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getStructId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_getOrder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "`grind` internal error, invalid order structure id"};
static const lean_object* l_Lean_Meta_Grind_Order_getOrder___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_getOrder___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_getOrder___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getOrder___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getOrder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Order_getStruct___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getStruct___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_Order_getStruct___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getStruct___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getStruct___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getStruct___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getStruct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_modifyStruct___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_modifyStruct___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_modifyStruct___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_modifyStruct___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_modifyStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_modifyStruct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getTableDist_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getTableDist_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getProof_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getProof_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getProof_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "internal `grind` error, term has not been internalized by order module"};
static const lean_object* l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getNodeId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getNodeId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getNodeId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getNodeId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_getProof___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "internal `grind` error, failed to construct proof for"};
static const lean_object* l_Lean_Meta_Grind_Order_getProof___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_getProof___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_getProof___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getProof___redArg___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Order_getProof___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\nand"};
static const lean_object* l_Lean_Meta_Grind_Order_getProof___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Order_getProof___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_getProof___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getProof___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getProof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getProof___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getCnstr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getCnstr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isPartialOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPartialOrder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isLinearPreorder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isLinearPreorder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_hasLt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_hasLt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_OrderM_run___redArg(lean_object* v_structId_1_, lean_object* v_x_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; 
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc(v_a_3_);
v___x_14_ = lean_apply_12(v_x_2_, v_structId_1_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_OrderM_run___redArg___boxed(lean_object* v_structId_15_, lean_object* v_x_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_OrderM_run___redArg(v_structId_15_, v_x_16_, v_a_17_, v_a_18_, v_a_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_, v_a_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
lean_dec(v_a_20_);
lean_dec_ref(v_a_19_);
lean_dec(v_a_18_);
lean_dec(v_a_17_);
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_OrderM_run(lean_object* v_00_u03b1_29_, lean_object* v_structId_30_, lean_object* v_x_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___x_43_; 
lean_inc(v_a_41_);
lean_inc_ref(v_a_40_);
lean_inc(v_a_39_);
lean_inc_ref(v_a_38_);
lean_inc(v_a_37_);
lean_inc_ref(v_a_36_);
lean_inc(v_a_35_);
lean_inc_ref(v_a_34_);
lean_inc(v_a_33_);
lean_inc(v_a_32_);
v___x_43_ = lean_apply_12(v_x_31_, v_structId_30_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_43_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_43_);
lean_dec_ref(v___x_43_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_OrderM_run___boxed(lean_object* v_00_u03b1_44_, lean_object* v_structId_45_, lean_object* v_x_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_OrderM_run(v_00_u03b1_44_, v_structId_45_, v_x_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec(v_a_47_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getStructId___redArg(lean_object* v_a_59_){
_start:
{
uint8_t v_tag_61_; 
v_tag_61_ = 0;
lean_inc(v_a_59_);
struct lean_results_1 _res = {v_a_59_, v_tag_61_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getStructId___redArg___boxed(lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStructId___redArg(v_a_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v_a_62_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getStructId(lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
uint8_t v_tag_77_; 
v_tag_77_ = 0;
lean_inc(v_a_65_);
struct lean_results_1 _res = {v_a_65_, v_tag_77_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getStructId___boxed(lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStructId(v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
lean_dec(v_a_80_);
lean_dec(v_a_79_);
lean_dec(v_a_78_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0_spec__0(lean_object* v_msgData_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
uint32_t v_idx_97_; lean_object* v_env_98_; uint8_t v___x_99_; lean_object* v_env_100_; lean_object* v___x_101_; lean_object* v_toCold_102_; lean_object* v_mctx_103_; lean_object* v_lctx_104_; lean_object* v_options_105_; lean_object* v___x_106_; lean_object* v___x_107_; uint8_t v_tag_108_; 
v_idx_97_ = 0;
v_env_98_ = lean_st_ref_get_field(v___y_95_, v_idx_97_);
v___x_99_ = 0;
v_env_100_ = l_Lean_Environment_setRecordingDeps(v_env_98_, v___x_99_);
v___x_101_ = lean_st_ref_get(v___y_93_);
v_toCold_102_ = lean_ctor_get(v___y_94_, 0);
v_mctx_103_ = lean_ctor_get(v___x_101_, 0);
lean_inc_ref(v_mctx_103_);
lean_dec(v___x_101_);
v_lctx_104_ = lean_ctor_get(v___y_92_, 2);
v_options_105_ = lean_ctor_get(v_toCold_102_, 2);
lean_inc_ref(v_options_105_);
lean_inc_ref(v_lctx_104_);
v___x_106_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_106_, 0, v_env_100_);
lean_ctor_set(v___x_106_, 1, v_mctx_103_);
lean_ctor_set(v___x_106_, 2, v_lctx_104_);
lean_ctor_set(v___x_106_, 3, v_options_105_);
v___x_107_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_107_, 0, v___x_106_);
lean_ctor_set(v___x_107_, 1, v_msgData_91_);
v_tag_108_ = 0;
struct lean_results_1 _res = {v___x_107_, v_tag_108_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0_spec__0___boxed(lean_object* v_msgData_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_){
_start:
{
lean_object* v_res_115_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0_spec__0(v_msgData_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_);
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
return v_res_115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg(lean_object* v_msg_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v_ref_122_; lean_object* v___y_123_; uint8_t v___y_124_; lean_object* v___x_125_; uint8_t v_tag_126_; 
v_ref_122_ = lean_ctor_get(v___y_119_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0_spec__0(v_msg_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_);
v___y_123_ = _res.v0;
v___y_124_ = _res.v1;
}
lean_inc(v_ref_122_);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v_ref_122_);
lean_ctor_set(v___x_125_, 1, v___y_123_);
v_tag_126_ = 1;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg___boxed(lean_object* v_msg_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
lean_object* v_res_133_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg(v_msg_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_);
v_res_133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_133_, 0, _res.v0);
}
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
return v_res_133_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getOrder___closed__1(void){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_135_ = ((lean_object*)(l_Lean_Meta_Grind_Order_getOrder___closed__0));
v___x_136_ = l_Lean_stringToMessageData(v___x_135_);
return v___x_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getOrder(lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
lean_object* v___y_149_; uint8_t v___y_150_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_143_, v_a_146_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
lean_object* v_orders_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v_orders_151_ = lean_ctor_get(v___y_149_, 6);
lean_inc_ref(v_orders_151_);
lean_dec(v___y_149_);
v___x_152_ = lean_array_get_size(v_orders_151_);
v___x_153_ = lean_nat_dec_lt(v_a_137_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; 
lean_dec_ref(v_orders_151_);
v___x_154_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getOrder___closed__1, &l_Lean_Meta_Grind_Order_getOrder___closed__1_once, _init_l_Lean_Meta_Grind_Order_getOrder___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg(v___x_154_, v_a_144_, v_a_145_, v_a_146_, v_a_147_);
}
else
{
lean_object* v___x_157_; uint8_t v_tag_158_; 
v___x_157_ = lean_array_fget(v_orders_151_, v_a_137_);
lean_dec_ref(v_orders_151_);
v_tag_158_ = 0;
struct lean_results_1 _res = {v___x_157_, v_tag_158_};
return _res;
}
}
else
{
uint8_t v_tag_159_; 
v_tag_159_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_159_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getOrder___boxed(lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_res_172_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getOrder(v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_);
v_res_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_172_, 0, _res.v0);
}
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec(v_a_161_);
lean_dec(v_a_160_);
return v_res_172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0(lean_object* v_00_u03b1_173_, lean_object* v_msg_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg(v_msg_174_, v___y_182_, v___y_183_, v___y_184_, v___y_185_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___boxed(lean_object* v_00_u03b1_189_, lean_object* v_msg_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0(v_00_u03b1_189_, v_msg_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
lean_dec(v___y_199_);
lean_dec_ref(v___y_198_);
lean_dec(v___y_197_);
lean_dec_ref(v___y_196_);
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec(v___y_193_);
lean_dec(v___y_192_);
lean_dec(v___y_191_);
return v_res_203_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__0(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = lean_unsigned_to_nat(32u);
v___x_205_ = lean_mk_empty_array_with_capacity(v___x_204_);
v___x_206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
return v___x_206_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1(void){
_start:
{
size_t v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_207_ = ((size_t)5ULL);
v___x_208_ = lean_unsigned_to_nat(0u);
v___x_209_ = lean_unsigned_to_nat(32u);
v___x_210_ = lean_mk_empty_array_with_capacity(v___x_209_);
v___x_211_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getStruct___redArg___closed__0, &l_Lean_Meta_Grind_Order_getStruct___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__0);
v___x_212_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_212_, 0, v___x_211_);
lean_ctor_set(v___x_212_, 1, v___x_210_);
lean_ctor_set(v___x_212_, 2, v___x_208_);
lean_ctor_set(v___x_212_, 3, v___x_208_);
lean_ctor_set_usize(v___x_212_, 4, v___x_207_);
return v___x_212_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__2(void){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_213_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getStruct___redArg___closed__2, &l_Lean_Meta_Grind_Order_getStruct___redArg___closed__2_once, _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__2);
v___x_215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_215_, 0, v___x_214_);
return v___x_215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getStruct___redArg(lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
lean_object* v___y_220_; uint8_t v___y_221_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_217_, v_a_218_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
lean_object* v_structs_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; 
v_structs_222_ = lean_ctor_get(v___y_220_, 0);
lean_inc_ref(v_structs_222_);
lean_dec(v___y_220_);
v___x_223_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1, &l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1);
v___x_224_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3, &l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3);
v___x_225_ = lean_box(0);
v___x_226_ = lean_box(0);
lean_inc(v_a_216_);
v___x_227_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_227_, 0, v_a_216_);
lean_ctor_set(v___x_227_, 1, v___x_223_);
lean_ctor_set(v___x_227_, 2, v___x_224_);
lean_ctor_set(v___x_227_, 3, v___x_224_);
lean_ctor_set(v___x_227_, 4, v___x_224_);
lean_ctor_set(v___x_227_, 5, v___x_223_);
lean_ctor_set(v___x_227_, 6, v___x_225_);
lean_ctor_set(v___x_227_, 7, v___x_224_);
lean_ctor_set(v___x_227_, 8, v___x_223_);
lean_ctor_set(v___x_227_, 9, v___x_223_);
lean_ctor_set(v___x_227_, 10, v___x_223_);
lean_ctor_set(v___x_227_, 11, v___x_226_);
v___x_228_ = lean_array_get_size(v_structs_222_);
v___x_229_ = lean_nat_dec_lt(v_a_216_, v___x_228_);
if (v___x_229_ == 0)
{
uint8_t v_tag_230_; 
lean_dec_ref(v_structs_222_);
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_230_};
return _res;
}
else
{
lean_object* v___x_231_; uint8_t v_tag_232_; 
lean_dec_ref_known(v___x_227_, 12);
v___x_231_ = lean_array_fget(v_structs_222_, v_a_216_);
lean_dec_ref(v_structs_222_);
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
}
else
{
uint8_t v_tag_233_; 
v_tag_233_ = 1;
struct lean_results_1 _res = {v___y_220_, v_tag_233_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getStruct___redArg___boxed(lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_res_238_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_234_, v_a_235_, v_a_236_);
v_res_238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_238_, 0, _res.v0);
}
lean_dec_ref(v_a_236_);
lean_dec(v_a_235_);
lean_dec(v_a_234_);
return v_res_238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getStruct(lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_){
_start:
{
return l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_239_, v_a_240_, v_a_248_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getStruct___boxed(lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_){
_start:
{
lean_object* v_res_265_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct(v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_);
v_res_265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_265_, 0, _res.v0);
}
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
lean_dec(v_a_261_);
lean_dec_ref(v_a_260_);
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
lean_dec(v_a_254_);
lean_dec(v_a_253_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_modifyStruct___redArg___lam__0(lean_object* v_a_266_, lean_object* v_f_267_, lean_object* v_s_268_){
_start:
{
lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v_structs_278_; lean_object* v_typeIdOf_279_; lean_object* v_exprToStructId_280_; lean_object* v_termMap_281_; lean_object* v_termMapInv_282_; lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_301_; 
v___x_269_ = lean_unsigned_to_nat(1u);
v___x_270_ = lean_nat_add(v_a_266_, v___x_269_);
v___x_271_ = lean_unsigned_to_nat(32u);
v___x_272_ = lean_mk_empty_array_with_capacity(v___x_271_);
lean_dec_ref(v___x_272_);
v___x_273_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1, &l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__1);
v___x_274_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3, &l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_getStruct___redArg___closed__3);
v___x_275_ = lean_box(0);
v___x_276_ = lean_box(0);
lean_inc(v_a_266_);
v___x_277_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_277_, 0, v_a_266_);
lean_ctor_set(v___x_277_, 1, v___x_273_);
lean_ctor_set(v___x_277_, 2, v___x_274_);
lean_ctor_set(v___x_277_, 3, v___x_274_);
lean_ctor_set(v___x_277_, 4, v___x_274_);
lean_ctor_set(v___x_277_, 5, v___x_273_);
lean_ctor_set(v___x_277_, 6, v___x_275_);
lean_ctor_set(v___x_277_, 7, v___x_274_);
lean_ctor_set(v___x_277_, 8, v___x_273_);
lean_ctor_set(v___x_277_, 9, v___x_273_);
lean_ctor_set(v___x_277_, 10, v___x_273_);
lean_ctor_set(v___x_277_, 11, v___x_276_);
v_structs_278_ = lean_ctor_get(v_s_268_, 0);
v_typeIdOf_279_ = lean_ctor_get(v_s_268_, 1);
v_exprToStructId_280_ = lean_ctor_get(v_s_268_, 2);
v_termMap_281_ = lean_ctor_get(v_s_268_, 3);
v_termMapInv_282_ = lean_ctor_get(v_s_268_, 4);
v_isSharedCheck_301_ = !lean_is_exclusive(v_s_268_);
if (v_isSharedCheck_301_ == 0)
{
v___x_284_ = v_s_268_;
v_isShared_285_ = v_isSharedCheck_301_;
goto v_resetjp_283_;
}
else
{
lean_inc(v_termMapInv_282_);
lean_inc(v_termMap_281_);
lean_inc(v_exprToStructId_280_);
lean_inc(v_typeIdOf_279_);
lean_inc(v_structs_278_);
lean_dec(v_s_268_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_301_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v___x_286_; lean_object* v___x_287_; uint8_t v___x_288_; 
v___x_286_ = l_Array_rightpad___redArg(v___x_270_, v___x_277_, v_structs_278_);
lean_dec(v___x_270_);
v___x_287_ = lean_array_get_size(v___x_286_);
v___x_288_ = lean_nat_dec_lt(v_a_266_, v___x_287_);
if (v___x_288_ == 0)
{
lean_object* v___x_290_; 
lean_dec_ref(v_f_267_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 0, v___x_286_);
v___x_290_ = v___x_284_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_286_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v_typeIdOf_279_);
lean_ctor_set(v_reuseFailAlloc_291_, 2, v_exprToStructId_280_);
lean_ctor_set(v_reuseFailAlloc_291_, 3, v_termMap_281_);
lean_ctor_set(v_reuseFailAlloc_291_, 4, v_termMapInv_282_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
else
{
lean_object* v_xs_292_; lean_object* v_v_293_; lean_object* v___x_294_; lean_object* v_xs_x27_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_299_; 
v_xs_292_ = lean_ensure_exclusive_array(v___x_286_);
v_v_293_ = lean_array_fget_borrowed(v_xs_292_, v_a_266_);
v___x_294_ = lean_box(0);
v_xs_x27_295_ = lean_array_fset_exclusive_no_dec(v_xs_292_, v_a_266_, v___x_294_);
v___x_296_ = lean_apply_1(v_f_267_, v_v_293_);
v___x_297_ = lean_array_fset(v_xs_x27_295_, v_a_266_, v___x_296_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 0, v___x_297_);
v___x_299_ = v___x_284_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_typeIdOf_279_);
lean_ctor_set(v_reuseFailAlloc_300_, 2, v_exprToStructId_280_);
lean_ctor_set(v_reuseFailAlloc_300_, 3, v_termMap_281_);
lean_ctor_set(v_reuseFailAlloc_300_, 4, v_termMapInv_282_);
v___x_299_ = v_reuseFailAlloc_300_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
return v___x_299_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_modifyStruct___redArg___lam__0___boxed(lean_object* v_a_302_, lean_object* v_f_303_, lean_object* v_s_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg___lam__0(v_a_302_, v_f_303_, v_s_304_);
lean_dec(v_a_302_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_modifyStruct___redArg(lean_object* v_f_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v___f_310_; lean_object* v___x_311_; 
lean_inc(v_a_307_);
v___f_310_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Order_modifyStruct___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_310_, 0, v_a_307_);
lean_closure_set(v___f_310_, 1, v_f_306_);
v___x_311_ = l_Lean_Meta_Grind_Order_orderExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_311_, v___f_310_, v_a_308_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_modifyStruct___redArg___boxed(lean_object* v_f_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_){
_start:
{
lean_object* v_res_318_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v_f_314_, v_a_315_, v_a_316_);
v_res_318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_318_, 0, _res.v0);
}
lean_dec(v_a_316_);
lean_dec(v_a_315_);
return v_res_318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_modifyStruct(lean_object* v_f_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_){
_start:
{
return l_Lean_Meta_Grind_Order_modifyStruct___redArg(v_f_319_, v_a_320_, v_a_321_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_modifyStruct___boxed(lean_object* v_f_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_modifyStruct(v_f_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
lean_dec(v_a_339_);
lean_dec_ref(v_a_338_);
lean_dec(v_a_337_);
lean_dec(v_a_336_);
lean_dec(v_a_335_);
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getExpr___redArg(lean_object* v_u_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
lean_object* v___x_353_; lean_object* v___y_354_; uint8_t v___y_355_; 
v___x_353_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_349_, v_a_350_, v_a_351_);
v___y_354_ = _res.v0;
v___y_355_ = _res.v1;
}
if (v___y_355_ == 0)
{
lean_object* v_nodes_356_; lean_object* v_size_357_; uint8_t v___x_358_; 
v_nodes_356_ = lean_ctor_get(v___y_354_, 1);
lean_inc_ref(v_nodes_356_);
lean_dec(v___y_354_);
v_size_357_ = lean_ctor_get(v_nodes_356_, 2);
v___x_358_ = lean_nat_dec_lt(v_u_348_, v_size_357_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; uint8_t v_tag_360_; 
lean_dec_ref(v_nodes_356_);
v___x_359_ = l_outOfBounds___redArg(v___x_353_);
v_tag_360_ = 0;
struct lean_results_1 _res = {v___x_359_, v_tag_360_};
return _res;
}
else
{
lean_object* v___x_361_; uint8_t v_tag_362_; 
v___x_361_ = l_Lean_PersistentArray_get_x21___redArg(v___x_353_, v_nodes_356_, v_u_348_);
lean_dec_ref(v_nodes_356_);
v_tag_362_ = 0;
struct lean_results_1 _res = {v___x_361_, v_tag_362_};
return _res;
}
}
else
{
uint8_t v_tag_363_; 
v_tag_363_ = 1;
struct lean_results_1 _res = {v___y_354_, v_tag_363_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getExpr___redArg___boxed(lean_object* v_u_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_res_369_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_364_, v_a_365_, v_a_366_, v_a_367_);
v_res_369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_369_, 0, _res.v0);
}
lean_dec_ref(v_a_367_);
lean_dec(v_a_366_);
lean_dec(v_a_365_);
lean_dec(v_u_364_);
return v_res_369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getExpr(lean_object* v_u_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
return l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_370_, v_a_371_, v_a_372_, v_a_380_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getExpr___boxed(lean_object* v_u_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_){
_start:
{
lean_object* v_res_398_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr(v_u_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_);
v_res_398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_398_, 0, _res.v0);
}
lean_dec(v_a_396_);
lean_dec_ref(v_a_395_);
lean_dec(v_a_394_);
lean_dec_ref(v_a_393_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_a_388_);
lean_dec(v_a_387_);
lean_dec(v_a_386_);
lean_dec(v_u_385_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_399_, lean_object* v_vals_400_, lean_object* v_k_401_, lean_object* v_miss_402_, size_t v_i_403_){
_start:
{
size_t v___x_404_; uint8_t v___x_405_; 
v___x_404_ = lean_array_size(v_keys_399_);
v___x_405_ = lean_usize_dec_lt(v_i_403_, v___x_404_);
if (v___x_405_ == 0)
{
lean_inc(v_miss_402_);
return v_miss_402_;
}
else
{
lean_object* v_key_406_; uint8_t v___x_407_; 
v_key_406_ = lean_array_uget_borrowed(v_keys_399_, v_i_403_);
v___x_407_ = lean_nat_dec_eq(v_k_401_, v_key_406_);
if (v___x_407_ == 0)
{
size_t v___x_408_; size_t v___x_409_; 
v___x_408_ = ((size_t)1ULL);
v___x_409_ = lean_usize_add(v_i_403_, v___x_408_);
v_i_403_ = v___x_409_;
goto _start;
}
else
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = lean_array_uget_borrowed(v_vals_400_, v_i_403_);
lean_inc(v___x_411_);
v___x_412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
return v___x_412_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_413_, lean_object* v_vals_414_, lean_object* v_k_415_, lean_object* v_miss_416_, lean_object* v_i_417_){
_start:
{
size_t v_i_boxed_418_; lean_object* v_res_419_; 
v_i_boxed_418_ = lean_unbox_usize(v_i_417_);
lean_dec(v_i_417_);
v_res_419_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___redArg(v_keys_413_, v_vals_414_, v_k_415_, v_miss_416_, v_i_boxed_418_);
lean_dec(v_miss_416_);
lean_dec(v_k_415_);
lean_dec_ref(v_vals_414_);
lean_dec_ref(v_keys_413_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___redArg(lean_object* v_x_420_, size_t v_x_421_, lean_object* v_x_422_){
_start:
{
if (lean_ptr_tag(v_x_420_) == 0)
{
lean_object* v_es_423_; lean_object* v___x_424_; size_t v___x_425_; size_t v___x_426_; lean_object* v_j_427_; lean_object* v___x_428_; 
v_es_423_ = lean_ctor_get(v_x_420_, 0);
v___x_424_ = lean_box(2);
v___x_425_ = ((size_t)31ULL);
v___x_426_ = lean_usize_land(v_x_421_, v___x_425_);
v_j_427_ = lean_usize_to_nat(v___x_426_);
v___x_428_ = lean_array_get_borrowed(v___x_424_, v_es_423_, v_j_427_);
lean_dec(v_j_427_);
switch(lean_obj_tag(v___x_428_))
{
case 0:
{
lean_object* v_key_429_; lean_object* v_val_430_; uint8_t v___x_431_; 
v_key_429_ = lean_ctor_get(v___x_428_, 0);
v_val_430_ = lean_ctor_get(v___x_428_, 1);
v___x_431_ = lean_nat_dec_eq(v_x_422_, v_key_429_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; 
v___x_432_ = lean_box(0);
return v___x_432_;
}
else
{
lean_object* v___x_433_; 
lean_inc(v_val_430_);
v___x_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_433_, 0, v_val_430_);
return v___x_433_;
}
}
case 1:
{
lean_object* v_node_434_; size_t v___x_435_; size_t v___x_436_; 
v_node_434_ = lean_ctor_get(v___x_428_, 0);
v___x_435_ = ((size_t)5ULL);
v___x_436_ = lean_usize_shift_right(v_x_421_, v___x_435_);
v_x_420_ = v_node_434_;
v_x_421_ = v___x_436_;
goto _start;
}
case 2:
{
lean_object* v___x_438_; 
v___x_438_ = lean_box(0);
return v___x_438_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_439_; lean_object* v_vs_440_; lean_object* v___x_441_; size_t v_i_442_; lean_object* v___x_443_; 
v_ks_439_ = lean_ctor_get(v_x_420_, 0);
v_vs_440_ = lean_ctor_get(v_x_420_, 1);
v___x_441_ = lean_box(0);
v_i_442_ = ((size_t)0ULL);
v___x_443_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___redArg(v_ks_439_, v_vs_440_, v_x_422_, v___x_441_, v_i_442_);
return v___x_443_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_444_, lean_object* v_x_445_, lean_object* v_x_446_){
_start:
{
size_t v_x_1113__boxed_447_; lean_object* v_res_448_; 
v_x_1113__boxed_447_ = lean_unbox_usize(v_x_445_);
lean_dec(v_x_445_);
v_res_448_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___redArg(v_x_444_, v_x_1113__boxed_447_, v_x_446_);
lean_dec(v_x_446_);
lean_dec_ref(v_x_444_);
return v_res_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___redArg(lean_object* v_x_449_, lean_object* v_x_450_){
_start:
{
uint64_t v___x_451_; size_t v___x_452_; lean_object* v___x_453_; 
v___x_451_ = lean_uint64_of_nat(v_x_450_);
v___x_452_ = lean_uint64_to_usize(v___x_451_);
v___x_453_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___redArg(v_x_449_, v___x_452_, v_x_450_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___redArg___boxed(lean_object* v_x_454_, lean_object* v_x_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___redArg(v_x_454_, v_x_455_);
lean_dec(v_x_455_);
lean_dec_ref(v_x_454_);
return v_res_456_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_457_; 
v___x_457_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(lean_object* v_u_458_, lean_object* v_v_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v___y_464_; uint8_t v___y_465_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_460_, v_a_461_, v_a_462_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
if (v___y_465_ == 0)
{
lean_object* v___y_467_; lean_object* v_targets_470_; lean_object* v_size_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v_targets_470_ = lean_ctor_get(v___y_464_, 9);
lean_inc_ref(v_targets_470_);
lean_dec(v___y_464_);
v_size_471_ = lean_ctor_get(v_targets_470_, 2);
v___x_472_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0, &l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0);
v___x_473_ = lean_nat_dec_lt(v_u_458_, v_size_471_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; 
lean_dec_ref(v_targets_470_);
v___x_474_ = l_outOfBounds___redArg(v___x_472_);
v___y_467_ = v___x_474_;
goto v___jp_466_;
}
else
{
lean_object* v___x_475_; 
v___x_475_ = l_Lean_PersistentArray_get_x21___redArg(v___x_472_, v_targets_470_, v_u_458_);
lean_dec_ref(v_targets_470_);
v___y_467_ = v___x_475_;
goto v___jp_466_;
}
v___jp_466_:
{
lean_object* v___x_468_; uint8_t v_tag_469_; 
v___x_468_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___redArg(v___y_467_, v_v_459_);
lean_dec_ref(v___y_467_);
v_tag_469_ = 0;
struct lean_results_1 _res = {v___x_468_, v_tag_469_};
return _res;
}
}
else
{
uint8_t v_tag_476_; 
v_tag_476_ = 1;
struct lean_results_1 _res = {v___y_464_, v_tag_476_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___boxed(lean_object* v_u_477_, lean_object* v_v_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_){
_start:
{
lean_object* v_res_483_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_477_, v_v_478_, v_a_479_, v_a_480_, v_a_481_);
v_res_483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_483_, 0, _res.v0);
}
lean_dec_ref(v_a_481_);
lean_dec(v_a_480_);
lean_dec(v_a_479_);
lean_dec(v_v_478_);
lean_dec(v_u_477_);
return v_res_483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getTableDist_x3f(lean_object* v_u_484_, lean_object* v_v_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
return l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_484_, v_v_485_, v_a_486_, v_a_487_, v_a_495_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getTableDist_x3f___boxed(lean_object* v_u_500_, lean_object* v_v_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_){
_start:
{
lean_object* v_res_514_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getTableDist_x3f(v_u_500_, v_v_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_, v_a_512_);
v_res_514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_514_, 0, _res.v0);
}
lean_dec(v_a_512_);
lean_dec_ref(v_a_511_);
lean_dec(v_a_510_);
lean_dec_ref(v_a_509_);
lean_dec(v_a_508_);
lean_dec_ref(v_a_507_);
lean_dec(v_a_506_);
lean_dec_ref(v_a_505_);
lean_dec(v_a_504_);
lean_dec(v_a_503_);
lean_dec(v_a_502_);
lean_dec(v_v_501_);
lean_dec(v_u_500_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0(lean_object* v_00_u03b2_515_, lean_object* v_x_516_, lean_object* v_x_517_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___redArg(v_x_516_, v_x_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___boxed(lean_object* v_00_u03b2_519_, lean_object* v_x_520_, lean_object* v_x_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0(v_00_u03b2_519_, v_x_520_, v_x_521_);
lean_dec(v_x_521_);
lean_dec_ref(v_x_520_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0(lean_object* v_00_u03b2_523_, lean_object* v_x_524_, size_t v_x_525_, lean_object* v_x_526_){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___redArg(v_x_524_, v_x_525_, v_x_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_528_, lean_object* v_x_529_, lean_object* v_x_530_, lean_object* v_x_531_){
_start:
{
size_t v_x_1221__boxed_532_; lean_object* v_res_533_; 
v_x_1221__boxed_532_ = lean_unbox_usize(v_x_530_);
lean_dec(v_x_530_);
v_res_533_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0(v_00_u03b2_528_, v_x_529_, v_x_1221__boxed_532_, v_x_531_);
lean_dec(v_x_531_);
lean_dec_ref(v_x_529_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_534_, lean_object* v_keys_535_, lean_object* v_vals_536_, lean_object* v_heq_537_, lean_object* v_k_538_, lean_object* v_miss_539_, size_t v_i_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___redArg(v_keys_535_, v_vals_536_, v_k_538_, v_miss_539_, v_i_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_542_, lean_object* v_keys_543_, lean_object* v_vals_544_, lean_object* v_heq_545_, lean_object* v_k_546_, lean_object* v_miss_547_, lean_object* v_i_548_){
_start:
{
size_t v_i_boxed_549_; lean_object* v_res_550_; 
v_i_boxed_549_ = lean_unbox_usize(v_i_548_);
lean_dec(v_i_548_);
v_res_550_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0_spec__0_spec__1(v_00_u03b2_542_, v_keys_543_, v_vals_544_, v_heq_545_, v_k_546_, v_miss_547_, v_i_boxed_549_);
lean_dec(v_miss_547_);
lean_dec(v_k_546_);
lean_dec_ref(v_vals_544_);
lean_dec_ref(v_keys_543_);
return v_res_550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getProof_x3f___redArg(lean_object* v_u_551_, lean_object* v_v_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_){
_start:
{
lean_object* v___y_557_; uint8_t v___y_558_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_553_, v_a_554_, v_a_555_);
v___y_557_ = _res.v0;
v___y_558_ = _res.v1;
}
if (v___y_558_ == 0)
{
lean_object* v___y_560_; lean_object* v_proofs_563_; lean_object* v_size_564_; lean_object* v___x_565_; uint8_t v___x_566_; 
v_proofs_563_ = lean_ctor_get(v___y_557_, 10);
lean_inc_ref(v_proofs_563_);
lean_dec(v___y_557_);
v_size_564_ = lean_ctor_get(v_proofs_563_, 2);
v___x_565_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0, &l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg___closed__0);
v___x_566_ = lean_nat_dec_lt(v_u_551_, v_size_564_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; 
lean_dec_ref(v_proofs_563_);
v___x_567_ = l_outOfBounds___redArg(v___x_565_);
v___y_560_ = v___x_567_;
goto v___jp_559_;
}
else
{
lean_object* v___x_568_; 
v___x_568_ = l_Lean_PersistentArray_get_x21___redArg(v___x_565_, v_proofs_563_, v_u_551_);
lean_dec_ref(v_proofs_563_);
v___y_560_ = v___x_568_;
goto v___jp_559_;
}
v___jp_559_:
{
lean_object* v___x_561_; uint8_t v_tag_562_; 
v___x_561_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getTableDist_x3f_spec__0___redArg(v___y_560_, v_v_552_);
lean_dec_ref(v___y_560_);
v_tag_562_ = 0;
struct lean_results_1 _res = {v___x_561_, v_tag_562_};
return _res;
}
}
else
{
uint8_t v_tag_569_; 
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_557_, v_tag_569_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getProof_x3f___redArg___boxed(lean_object* v_u_570_, lean_object* v_v_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_){
_start:
{
lean_object* v_res_576_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof_x3f___redArg(v_u_570_, v_v_571_, v_a_572_, v_a_573_, v_a_574_);
v_res_576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_576_, 0, _res.v0);
}
lean_dec_ref(v_a_574_);
lean_dec(v_a_573_);
lean_dec(v_a_572_);
lean_dec(v_v_571_);
lean_dec(v_u_570_);
return v_res_576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getProof_x3f(lean_object* v_u_577_, lean_object* v_v_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
return l_Lean_Meta_Grind_Order_getProof_x3f___redArg(v_u_577_, v_v_578_, v_a_579_, v_a_580_, v_a_588_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getProof_x3f___boxed(lean_object* v_u_593_, lean_object* v_v_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof_x3f(v_u_593_, v_v_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec(v_a_603_);
lean_dec_ref(v_a_602_);
lean_dec(v_a_601_);
lean_dec_ref(v_a_600_);
lean_dec(v_a_599_);
lean_dec_ref(v_a_598_);
lean_dec(v_a_597_);
lean_dec(v_a_596_);
lean_dec(v_a_595_);
lean_dec(v_v_594_);
lean_dec(v_u_593_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_608_, lean_object* v_vals_609_, lean_object* v_k_610_, lean_object* v_miss_611_, size_t v_i_612_){
_start:
{
size_t v___x_613_; uint8_t v___x_614_; 
v___x_613_ = lean_array_size(v_keys_608_);
v___x_614_ = lean_usize_dec_lt(v_i_612_, v___x_613_);
if (v___x_614_ == 0)
{
lean_inc(v_miss_611_);
return v_miss_611_;
}
else
{
lean_object* v_key_615_; size_t v___x_616_; size_t v___x_617_; uint8_t v___x_618_; 
v_key_615_ = lean_array_uget_borrowed(v_keys_608_, v_i_612_);
v___x_616_ = lean_ptr_addr(v_k_610_);
v___x_617_ = lean_ptr_addr(v_key_615_);
v___x_618_ = lean_usize_dec_eq(v___x_616_, v___x_617_);
if (v___x_618_ == 0)
{
size_t v___x_619_; size_t v___x_620_; 
v___x_619_ = ((size_t)1ULL);
v___x_620_ = lean_usize_add(v_i_612_, v___x_619_);
v_i_612_ = v___x_620_;
goto _start;
}
else
{
lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_622_ = lean_array_uget_borrowed(v_vals_609_, v_i_612_);
lean_inc(v___x_622_);
v___x_623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
return v___x_623_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_624_, lean_object* v_vals_625_, lean_object* v_k_626_, lean_object* v_miss_627_, lean_object* v_i_628_){
_start:
{
size_t v_i_boxed_629_; lean_object* v_res_630_; 
v_i_boxed_629_ = lean_unbox_usize(v_i_628_);
lean_dec(v_i_628_);
v_res_630_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___redArg(v_keys_624_, v_vals_625_, v_k_626_, v_miss_627_, v_i_boxed_629_);
lean_dec(v_miss_627_);
lean_dec_ref(v_k_626_);
lean_dec_ref(v_vals_625_);
lean_dec_ref(v_keys_624_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___redArg(lean_object* v_x_631_, size_t v_x_632_, lean_object* v_x_633_){
_start:
{
if (lean_ptr_tag(v_x_631_) == 0)
{
lean_object* v_es_634_; lean_object* v___x_635_; size_t v___x_636_; size_t v___x_637_; lean_object* v_j_638_; lean_object* v___x_639_; 
v_es_634_ = lean_ctor_get(v_x_631_, 0);
v___x_635_ = lean_box(2);
v___x_636_ = ((size_t)31ULL);
v___x_637_ = lean_usize_land(v_x_632_, v___x_636_);
v_j_638_ = lean_usize_to_nat(v___x_637_);
v___x_639_ = lean_array_get_borrowed(v___x_635_, v_es_634_, v_j_638_);
lean_dec(v_j_638_);
switch(lean_obj_tag(v___x_639_))
{
case 0:
{
lean_object* v_key_640_; lean_object* v_val_641_; size_t v___x_642_; size_t v___x_643_; uint8_t v___x_644_; 
v_key_640_ = lean_ctor_get(v___x_639_, 0);
v_val_641_ = lean_ctor_get(v___x_639_, 1);
v___x_642_ = lean_ptr_addr(v_x_633_);
v___x_643_ = lean_ptr_addr(v_key_640_);
v___x_644_ = lean_usize_dec_eq(v___x_642_, v___x_643_);
if (v___x_644_ == 0)
{
lean_object* v___x_645_; 
v___x_645_ = lean_box(0);
return v___x_645_;
}
else
{
lean_object* v___x_646_; 
lean_inc(v_val_641_);
v___x_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_646_, 0, v_val_641_);
return v___x_646_;
}
}
case 1:
{
lean_object* v_node_647_; size_t v___x_648_; size_t v___x_649_; 
v_node_647_ = lean_ctor_get(v___x_639_, 0);
v___x_648_ = ((size_t)5ULL);
v___x_649_ = lean_usize_shift_right(v_x_632_, v___x_648_);
v_x_631_ = v_node_647_;
v_x_632_ = v___x_649_;
goto _start;
}
case 2:
{
lean_object* v___x_651_; 
v___x_651_ = lean_box(0);
return v___x_651_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_652_; lean_object* v_vs_653_; lean_object* v___x_654_; size_t v_i_655_; lean_object* v___x_656_; 
v_ks_652_ = lean_ctor_get(v_x_631_, 0);
v_vs_653_ = lean_ctor_get(v_x_631_, 1);
v___x_654_ = lean_box(0);
v_i_655_ = ((size_t)0ULL);
v___x_656_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___redArg(v_ks_652_, v_vs_653_, v_x_633_, v___x_654_, v_i_655_);
return v___x_656_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___redArg___boxed(lean_object* v_x_657_, lean_object* v_x_658_, lean_object* v_x_659_){
_start:
{
size_t v_x_1027__boxed_660_; lean_object* v_res_661_; 
v_x_1027__boxed_660_ = lean_unbox_usize(v_x_658_);
lean_dec(v_x_658_);
v_res_661_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___redArg(v_x_657_, v_x_1027__boxed_660_, v_x_659_);
lean_dec_ref(v_x_659_);
lean_dec_ref(v_x_657_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___redArg(lean_object* v_x_662_, lean_object* v_x_663_){
_start:
{
size_t v___x_664_; size_t v___x_665_; size_t v___x_666_; uint64_t v___x_667_; size_t v___x_668_; lean_object* v___x_669_; 
v___x_664_ = lean_ptr_addr(v_x_663_);
v___x_665_ = ((size_t)3ULL);
v___x_666_ = lean_usize_shift_right(v___x_664_, v___x_665_);
v___x_667_ = lean_usize_to_uint64(v___x_666_);
v___x_668_ = lean_uint64_to_usize(v___x_667_);
v___x_669_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___redArg(v_x_662_, v___x_668_, v_x_663_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___redArg___boxed(lean_object* v_x_670_, lean_object* v_x_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___redArg(v_x_670_, v_x_671_);
lean_dec_ref(v_x_671_);
lean_dec_ref(v_x_670_);
return v_res_672_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__1(void){
_start:
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = ((lean_object*)(l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__0));
v___x_675_ = l_Lean_stringToMessageData(v___x_674_);
return v___x_675_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getNodeId___redArg(lean_object* v_e_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_){
_start:
{
lean_object* v___y_684_; uint8_t v___y_685_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_677_, v_a_678_, v_a_681_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
if (v___y_685_ == 0)
{
lean_object* v_nodeMap_686_; lean_object* v___x_687_; 
v_nodeMap_686_ = lean_ctor_get(v___y_684_, 2);
lean_inc_ref(v_nodeMap_686_);
lean_dec(v___y_684_);
v___x_687_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___redArg(v_nodeMap_686_, v_e_676_);
lean_dec_ref(v_nodeMap_686_);
if (lean_obj_tag(v___x_687_) == 1)
{
lean_object* v_val_688_; uint8_t v_tag_689_; 
lean_dec_ref(v_e_676_);
v_val_688_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_val_688_);
lean_dec_ref_known(v___x_687_, 1);
v_tag_689_ = 0;
struct lean_results_1 _res = {v_val_688_, v_tag_689_};
return _res;
}
else
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
lean_dec(v___x_687_);
v___x_690_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__1, &l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Order_getNodeId___redArg___closed__1);
v___x_691_ = l_Lean_indentExpr(v_e_676_);
v___x_692_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_692_, 0, v___x_690_);
lean_ctor_set(v___x_692_, 1, v___x_691_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg(v___x_692_, v_a_679_, v_a_680_, v_a_681_, v_a_682_);
}
}
else
{
uint8_t v_tag_695_; 
lean_dec_ref(v_e_676_);
v_tag_695_ = 1;
struct lean_results_1 _res = {v___y_684_, v_tag_695_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getNodeId___redArg___boxed(lean_object* v_e_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
lean_object* v_res_704_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_e_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_);
v_res_704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_704_, 0, _res.v0);
}
lean_dec(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
lean_dec(v_a_697_);
return v_res_704_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getNodeId(lean_object* v_e_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_){
_start:
{
return l_Lean_Meta_Grind_Order_getNodeId___redArg(v_e_705_, v_a_706_, v_a_707_, v_a_713_, v_a_714_, v_a_715_, v_a_716_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getNodeId___boxed(lean_object* v_e_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v_res_733_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getNodeId(v_e_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_);
v_res_733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_733_, 0, _res.v0);
}
lean_dec(v_a_731_);
lean_dec_ref(v_a_730_);
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
lean_dec(v_a_727_);
lean_dec_ref(v_a_726_);
lean_dec(v_a_725_);
lean_dec_ref(v_a_724_);
lean_dec(v_a_723_);
lean_dec(v_a_722_);
lean_dec(v_a_721_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0(lean_object* v_00_u03b2_734_, lean_object* v_x_735_, lean_object* v_x_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___redArg(v_x_735_, v_x_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___boxed(lean_object* v_00_u03b2_738_, lean_object* v_x_739_, lean_object* v_x_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0(v_00_u03b2_738_, v_x_739_, v_x_740_);
lean_dec_ref(v_x_740_);
lean_dec_ref(v_x_739_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0(lean_object* v_00_u03b2_742_, lean_object* v_x_743_, size_t v_x_744_, lean_object* v_x_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___redArg(v_x_743_, v_x_744_, v_x_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_747_, lean_object* v_x_748_, lean_object* v_x_749_, lean_object* v_x_750_){
_start:
{
size_t v_x_1153__boxed_751_; lean_object* v_res_752_; 
v_x_1153__boxed_751_ = lean_unbox_usize(v_x_749_);
lean_dec(v_x_749_);
v_res_752_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0(v_00_u03b2_747_, v_x_748_, v_x_1153__boxed_751_, v_x_750_);
lean_dec_ref(v_x_750_);
lean_dec_ref(v_x_748_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_753_, lean_object* v_keys_754_, lean_object* v_vals_755_, lean_object* v_heq_756_, lean_object* v_k_757_, lean_object* v_miss_758_, size_t v_i_759_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___redArg(v_keys_754_, v_vals_755_, v_k_757_, v_miss_758_, v_i_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_761_, lean_object* v_keys_762_, lean_object* v_vals_763_, lean_object* v_heq_764_, lean_object* v_k_765_, lean_object* v_miss_766_, lean_object* v_i_767_){
_start:
{
size_t v_i_boxed_768_; lean_object* v_res_769_; 
v_i_boxed_768_ = lean_unbox_usize(v_i_767_);
lean_dec(v_i_767_);
v_res_769_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0_spec__0_spec__1(v_00_u03b2_761_, v_keys_762_, v_vals_763_, v_heq_764_, v_k_765_, v_miss_766_, v_i_boxed_768_);
lean_dec(v_miss_766_);
lean_dec_ref(v_k_765_);
lean_dec_ref(v_vals_763_);
lean_dec_ref(v_keys_762_);
return v_res_769_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getProof___redArg___closed__1(void){
_start:
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = ((lean_object*)(l_Lean_Meta_Grind_Order_getProof___redArg___closed__0));
v___x_772_ = l_Lean_stringToMessageData(v___x_771_);
return v___x_772_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getProof___redArg___closed__3(void){
_start:
{
lean_object* v___x_774_; lean_object* v___x_775_; 
v___x_774_ = ((lean_object*)(l_Lean_Meta_Grind_Order_getProof___redArg___closed__2));
v___x_775_ = l_Lean_stringToMessageData(v___x_774_);
return v___x_775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getProof___redArg(lean_object* v_u_776_, lean_object* v_v_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v___y_785_; uint8_t v___y_786_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof_x3f___redArg(v_u_776_, v_v_777_, v_a_778_, v_a_779_, v_a_782_);
v___y_785_ = _res.v0;
v___y_786_ = _res.v1;
}
if (v___y_786_ == 0)
{
if (lean_obj_tag(v___y_785_) == 1)
{
lean_object* v_val_787_; uint8_t v_tag_788_; 
v_val_787_ = lean_ctor_get(v___y_785_, 0);
lean_inc(v_val_787_);
lean_dec_ref_known(v___y_785_, 1);
v_tag_788_ = 0;
struct lean_results_1 _res = {v_val_787_, v_tag_788_};
return _res;
}
else
{
lean_object* v___y_789_; uint8_t v___y_790_; 
lean_dec(v___y_785_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_776_, v_a_778_, v_a_779_, v_a_782_);
v___y_789_ = _res.v0;
v___y_790_ = _res.v1;
}
if (v___y_790_ == 0)
{
lean_object* v___y_791_; uint8_t v___y_792_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_777_, v_a_778_, v_a_779_, v_a_782_);
v___y_791_ = _res.v0;
v___y_792_ = _res.v1;
}
if (v___y_792_ == 0)
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_793_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getProof___redArg___closed__1, &l_Lean_Meta_Grind_Order_getProof___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Order_getProof___redArg___closed__1);
v___x_794_ = l_Lean_indentExpr(v___y_789_);
v___x_795_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_795_, 0, v___x_793_);
lean_ctor_set(v___x_795_, 1, v___x_794_);
v___x_796_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getProof___redArg___closed__3, &l_Lean_Meta_Grind_Order_getProof___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_getProof___redArg___closed__3);
v___x_797_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_797_, 0, v___x_795_);
lean_ctor_set(v___x_797_, 1, v___x_796_);
v___x_798_ = l_Lean_indentExpr(v___y_791_);
v___x_799_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_799_, 0, v___x_797_);
lean_ctor_set(v___x_799_, 1, v___x_798_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Order_getOrder_spec__0___redArg(v___x_799_, v_a_780_, v_a_781_, v_a_782_, v_a_783_);
}
else
{
uint8_t v_tag_802_; 
lean_dec(v___y_789_);
v_tag_802_ = 1;
struct lean_results_1 _res = {v___y_791_, v_tag_802_};
return _res;
}
}
else
{
uint8_t v_tag_803_; 
v_tag_803_ = 1;
struct lean_results_1 _res = {v___y_789_, v_tag_803_};
return _res;
}
}
}
else
{
uint8_t v_tag_804_; 
v_tag_804_ = 1;
struct lean_results_1 _res = {v___y_785_, v_tag_804_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getProof___redArg___boxed(lean_object* v_u_805_, lean_object* v_v_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_){
_start:
{
lean_object* v_res_814_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof___redArg(v_u_805_, v_v_806_, v_a_807_, v_a_808_, v_a_809_, v_a_810_, v_a_811_, v_a_812_);
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
lean_dec(v_a_812_);
lean_dec_ref(v_a_811_);
lean_dec(v_a_810_);
lean_dec_ref(v_a_809_);
lean_dec(v_a_808_);
lean_dec(v_a_807_);
lean_dec(v_v_806_);
lean_dec(v_u_805_);
return v_res_814_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getProof(lean_object* v_u_815_, lean_object* v_v_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
return l_Lean_Meta_Grind_Order_getProof___redArg(v_u_815_, v_v_816_, v_a_817_, v_a_818_, v_a_824_, v_a_825_, v_a_826_, v_a_827_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getProof___boxed(lean_object* v_u_831_, lean_object* v_v_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_){
_start:
{
lean_object* v_res_845_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof(v_u_831_, v_v_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_);
v_res_845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_845_, 0, _res.v0);
}
lean_dec(v_a_843_);
lean_dec_ref(v_a_842_);
lean_dec(v_a_841_);
lean_dec_ref(v_a_840_);
lean_dec(v_a_839_);
lean_dec_ref(v_a_838_);
lean_dec(v_a_837_);
lean_dec_ref(v_a_836_);
lean_dec(v_a_835_);
lean_dec(v_a_834_);
lean_dec(v_a_833_);
lean_dec(v_v_832_);
lean_dec(v_u_831_);
return v_res_845_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(lean_object* v_e_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_){
_start:
{
lean_object* v___y_851_; uint8_t v___y_852_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_847_, v_a_848_, v_a_849_);
v___y_851_ = _res.v0;
v___y_852_ = _res.v1;
}
if (v___y_852_ == 0)
{
lean_object* v_cnstrs_853_; lean_object* v___x_854_; uint8_t v_tag_855_; 
v_cnstrs_853_ = lean_ctor_get(v___y_851_, 3);
lean_inc_ref(v_cnstrs_853_);
lean_dec(v___y_851_);
v___x_854_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getNodeId_spec__0___redArg(v_cnstrs_853_, v_e_846_);
lean_dec_ref(v_cnstrs_853_);
v_tag_855_ = 0;
struct lean_results_1 _res = {v___x_854_, v_tag_855_};
return _res;
}
else
{
uint8_t v_tag_856_; 
v_tag_856_ = 1;
struct lean_results_1 _res = {v___y_851_, v_tag_856_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg___boxed(lean_object* v_e_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_){
_start:
{
lean_object* v_res_862_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(v_e_857_, v_a_858_, v_a_859_, v_a_860_);
v_res_862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_862_, 0, _res.v0);
}
lean_dec_ref(v_a_860_);
lean_dec(v_a_859_);
lean_dec(v_a_858_);
lean_dec_ref(v_e_857_);
return v_res_862_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getCnstr_x3f(lean_object* v_e_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
return l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(v_e_863_, v_a_864_, v_a_865_, v_a_873_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getCnstr_x3f___boxed(lean_object* v_e_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_){
_start:
{
lean_object* v_res_891_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getCnstr_x3f(v_e_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, v_a_889_);
v_res_891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_891_, 0, _res.v0);
}
lean_dec(v_a_889_);
lean_dec_ref(v_a_888_);
lean_dec(v_a_887_);
lean_dec_ref(v_a_886_);
lean_dec(v_a_885_);
lean_dec_ref(v_a_884_);
lean_dec(v_a_883_);
lean_dec_ref(v_a_882_);
lean_dec(v_a_881_);
lean_dec(v_a_880_);
lean_dec(v_a_879_);
lean_dec_ref(v_e_878_);
return v_res_891_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isRing(lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v___y_904_; uint8_t v___y_905_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getOrder(v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
v___y_904_ = _res.v0;
v___y_905_ = _res.v1;
}
if (v___y_905_ == 0)
{
lean_object* v_ringId_x3f_906_; 
v_ringId_x3f_906_ = lean_ctor_get(v___y_904_, 9);
lean_inc(v_ringId_x3f_906_);
lean_dec(v___y_904_);
if (!lean_is_scalar(v_ringId_x3f_906_))
{
uint8_t v___x_910_; uint8_t v_tag_911_; lean_object* v___x_912_; 
lean_dec_ref_known(v_ringId_x3f_906_, 1);
v___x_910_ = 1;
v_tag_911_ = 0;
v___x_912_ = lean_box(v___x_910_);
struct lean_results_1 _res = {v___x_912_, v_tag_911_};
return _res;
}
else
{
uint8_t v___x_907_; uint8_t v_tag_908_; lean_object* v___x_909_; 
v___x_907_ = 0;
v_tag_908_ = 0;
v___x_909_ = lean_box(v___x_907_);
struct lean_results_1 _res = {v___x_909_, v_tag_908_};
return _res;
}
}
else
{
uint8_t v_tag_913_; 
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_904_, v_tag_913_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isRing___boxed(lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_){
_start:
{
lean_object* v_res_926_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isRing(v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v_a_924_);
lean_dec_ref(v_a_923_);
lean_dec(v_a_922_);
lean_dec_ref(v_a_921_);
lean_dec(v_a_920_);
lean_dec_ref(v_a_919_);
lean_dec(v_a_918_);
lean_dec_ref(v_a_917_);
lean_dec(v_a_916_);
lean_dec(v_a_915_);
lean_dec(v_a_914_);
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isPartialOrder(lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
lean_object* v___y_939_; uint8_t v___y_940_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getOrder(v_a_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_);
v___y_939_ = _res.v0;
v___y_940_ = _res.v1;
}
if (v___y_940_ == 0)
{
lean_object* v_isPartialInst_x3f_941_; 
v_isPartialInst_x3f_941_ = lean_ctor_get(v___y_939_, 6);
lean_inc(v_isPartialInst_x3f_941_);
lean_dec(v___y_939_);
if (!lean_is_scalar(v_isPartialInst_x3f_941_))
{
uint8_t v___x_945_; uint8_t v_tag_946_; lean_object* v___x_947_; 
lean_dec_ref_known(v_isPartialInst_x3f_941_, 1);
v___x_945_ = 1;
v_tag_946_ = 0;
v___x_947_ = lean_box(v___x_945_);
struct lean_results_1 _res = {v___x_947_, v_tag_946_};
return _res;
}
else
{
uint8_t v___x_942_; uint8_t v_tag_943_; lean_object* v___x_944_; 
v___x_942_ = 0;
v_tag_943_ = 0;
v___x_944_ = lean_box(v___x_942_);
struct lean_results_1 _res = {v___x_944_, v_tag_943_};
return _res;
}
}
else
{
uint8_t v_tag_948_; 
v_tag_948_ = 1;
struct lean_results_1 _res = {v___y_939_, v_tag_948_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPartialOrder___boxed(lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
lean_object* v_res_961_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_);
v_res_961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_961_, 0, _res.v0);
}
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
lean_dec(v_a_951_);
lean_dec(v_a_950_);
lean_dec(v_a_949_);
return v_res_961_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isLinearPreorder(lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_){
_start:
{
lean_object* v___y_974_; uint8_t v___y_975_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getOrder(v_a_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_);
v___y_974_ = _res.v0;
v___y_975_ = _res.v1;
}
if (v___y_975_ == 0)
{
lean_object* v_isLinearPreInst_x3f_976_; 
v_isLinearPreInst_x3f_976_ = lean_ctor_get(v___y_974_, 7);
lean_inc(v_isLinearPreInst_x3f_976_);
lean_dec(v___y_974_);
if (!lean_is_scalar(v_isLinearPreInst_x3f_976_))
{
uint8_t v___x_980_; uint8_t v_tag_981_; lean_object* v___x_982_; 
lean_dec_ref_known(v_isLinearPreInst_x3f_976_, 1);
v___x_980_ = 1;
v_tag_981_ = 0;
v___x_982_ = lean_box(v___x_980_);
struct lean_results_1 _res = {v___x_982_, v_tag_981_};
return _res;
}
else
{
uint8_t v___x_977_; uint8_t v_tag_978_; lean_object* v___x_979_; 
v___x_977_ = 0;
v_tag_978_ = 0;
v___x_979_ = lean_box(v___x_977_);
struct lean_results_1 _res = {v___x_979_, v_tag_978_};
return _res;
}
}
else
{
uint8_t v_tag_983_; 
v_tag_983_ = 1;
struct lean_results_1 _res = {v___y_974_, v_tag_983_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isLinearPreorder___boxed(lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_){
_start:
{
lean_object* v_res_996_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isLinearPreorder(v_a_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_);
v_res_996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_996_, 0, _res.v0);
}
lean_dec(v_a_994_);
lean_dec_ref(v_a_993_);
lean_dec(v_a_992_);
lean_dec_ref(v_a_991_);
lean_dec(v_a_990_);
lean_dec_ref(v_a_989_);
lean_dec(v_a_988_);
lean_dec_ref(v_a_987_);
lean_dec(v_a_986_);
lean_dec(v_a_985_);
lean_dec(v_a_984_);
return v_res_996_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_hasLt(lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_){
_start:
{
lean_object* v___y_1009_; uint8_t v___y_1010_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getOrder(v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_, v_a_1007_);
v___y_1009_ = _res.v0;
v___y_1010_ = _res.v1;
}
if (v___y_1010_ == 0)
{
lean_object* v_lawfulOrderLTInst_x3f_1011_; 
v_lawfulOrderLTInst_x3f_1011_ = lean_ctor_get(v___y_1009_, 8);
lean_inc(v_lawfulOrderLTInst_x3f_1011_);
lean_dec(v___y_1009_);
if (!lean_is_scalar(v_lawfulOrderLTInst_x3f_1011_))
{
uint8_t v___x_1015_; uint8_t v_tag_1016_; lean_object* v___x_1017_; 
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_1011_, 1);
v___x_1015_ = 1;
v_tag_1016_ = 0;
v___x_1017_ = lean_box(v___x_1015_);
struct lean_results_1 _res = {v___x_1017_, v_tag_1016_};
return _res;
}
else
{
uint8_t v___x_1012_; uint8_t v_tag_1013_; lean_object* v___x_1014_; 
v___x_1012_ = 0;
v_tag_1013_ = 0;
v___x_1014_ = lean_box(v___x_1012_);
struct lean_results_1 _res = {v___x_1014_, v_tag_1013_};
return _res;
}
}
else
{
uint8_t v_tag_1018_; 
v_tag_1018_ = 1;
struct lean_results_1 _res = {v___y_1009_, v_tag_1018_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_hasLt___boxed(lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_){
_start:
{
lean_object* v_res_1031_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_hasLt(v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
v_res_1031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1031_, 0, _res.v0);
}
lean_dec(v_a_1029_);
lean_dec_ref(v_a_1028_);
lean_dec(v_a_1027_);
lean_dec_ref(v_a_1026_);
lean_dec(v_a_1025_);
lean_dec_ref(v_a_1024_);
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
lean_dec(v_a_1021_);
lean_dec(v_a_1020_);
lean_dec(v_a_1019_);
return v_res_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isInt(lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_){
_start:
{
lean_object* v___y_1044_; uint8_t v___y_1045_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getOrder(v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_, v_a_1042_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
if (v___y_1045_ == 0)
{
lean_object* v___y_1046_; uint8_t v___y_1047_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getIntExpr___redArg(v_a_1037_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
if (v___y_1047_ == 0)
{
lean_object* v_type_1048_; size_t v___x_1049_; size_t v___x_1050_; uint8_t v___x_1051_; uint8_t v_tag_1052_; lean_object* v___x_1053_; 
v_type_1048_ = lean_ctor_get(v___y_1044_, 1);
lean_inc_ref(v_type_1048_);
lean_dec(v___y_1044_);
v___x_1049_ = lean_ptr_addr(v_type_1048_);
lean_dec_ref(v_type_1048_);
v___x_1050_ = lean_ptr_addr(v___y_1046_);
lean_dec(v___y_1046_);
v___x_1051_ = lean_usize_dec_eq(v___x_1049_, v___x_1050_);
v_tag_1052_ = 0;
v___x_1053_ = lean_box(v___x_1051_);
struct lean_results_1 _res = {v___x_1053_, v_tag_1052_};
return _res;
}
else
{
uint8_t v_tag_1054_; 
lean_dec(v___y_1044_);
v_tag_1054_ = 1;
struct lean_results_1 _res = {v___y_1046_, v_tag_1054_};
return _res;
}
}
else
{
uint8_t v_tag_1055_; 
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1044_, v_tag_1055_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isInt___boxed(lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_){
_start:
{
lean_object* v_res_1068_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isInt(v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec(v_a_1066_);
lean_dec_ref(v_a_1065_);
lean_dec(v_a_1064_);
lean_dec_ref(v_a_1063_);
lean_dec(v_a_1062_);
lean_dec_ref(v_a_1061_);
lean_dec(v_a_1060_);
lean_dec_ref(v_a_1059_);
lean_dec(v_a_1058_);
lean_dec(v_a_1057_);
lean_dec(v_a_1056_);
return v_res_1068_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Order_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Order_OrderM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Order_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Order_OrderM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Order_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Order_OrderM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Order_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Order_OrderM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Order_OrderM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Order_OrderM(builtin);
}
#ifdef __cplusplus
}
#endif
