// Lean compiler output
// Module: Std.Data.DTreeMap.Internal.Model
// Imports: public import Std.Data.DTreeMap.Internal.WF.Defs public import Std.Data.DTreeMap.Internal.Cell import Init.Data.Nat.Internal.Linear import Init.Omega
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
lean_object* l_List_head_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_toListModel___redArg(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Cell_ofEq___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Cell_getKey_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Cell_getEntry_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Cell_Const_get_x3f___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Std_DTreeMap_Internal_Cell_contains___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Cell_get_x3f___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_x27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyCell_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyCell_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyCell_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_explore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_explore___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_explore___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0_value;
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_reverse___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_reverse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getKey_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getKey_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getKey_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntry_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntry_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntryD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntryD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntry_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntry_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntry_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntry_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntryD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntryD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntry_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntry_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minKeyD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minKeyD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxKeyD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxKeyD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntry_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntry_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntryD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntryD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntry_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntry_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntryD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntryD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntry_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntry_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_x21_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_x21_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_erase_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_erase_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_erase_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_x21_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_x21_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_size_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_size_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_link2_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_link2_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdxD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdxD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_keyAtIdxD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_keyAtIdxD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGE_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGE_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGE_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLE_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLE_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLE_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdx_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdx_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdxD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdxD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGE_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGE_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGE_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGT_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGT_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGT_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLE_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLE_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLE_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLT_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLT_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLT_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_x27___redArg(lean_object* v_k_1_, lean_object* v_l_2_){
_start:
{
if (lean_obj_tag(v_l_2_) == 0)
{
lean_object* v_k_3_; lean_object* v_l_4_; lean_object* v_r_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v_k_3_ = lean_ctor_get(v_l_2_, 1);
lean_inc(v_k_3_);
v_l_4_ = lean_ctor_get(v_l_2_, 3);
lean_inc(v_l_4_);
v_r_5_ = lean_ctor_get(v_l_2_, 4);
lean_inc(v_r_5_);
lean_dec_ref_known(v_l_2_, 5);
lean_inc_ref(v_k_1_);
v___x_6_ = lean_apply_1(v_k_1_, v_k_3_);
v___x_7_ = lean_unbox(v___x_6_);
switch(v___x_7_)
{
case 0:
{
lean_dec(v_r_5_);
v_l_2_ = v_l_4_;
goto _start;
}
case 1:
{
uint8_t v___x_9_; 
lean_dec(v_r_5_);
lean_dec(v_l_4_);
lean_dec_ref(v_k_1_);
v___x_9_ = 1;
return v___x_9_;
}
default: 
{
lean_dec(v_l_4_);
v_l_2_ = v_r_5_;
goto _start;
}
}
}
else
{
uint8_t v___x_11_; 
lean_dec_ref(v_k_1_);
v___x_11_ = 0;
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_x27___redArg___boxed(lean_object* v_k_12_, lean_object* v_l_13_){
_start:
{
uint8_t v_res_14_; lean_object* v_r_15_; 
v_res_14_ = l_Std_DTreeMap_Internal_Impl_contains_x27___redArg(v_k_12_, v_l_13_);
v_r_15_ = lean_box(v_res_14_);
return v_r_15_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_x27(lean_object* v_00_u03b1_16_, lean_object* v_00_u03b2_17_, lean_object* v_inst_18_, lean_object* v_k_19_, lean_object* v_l_20_){
_start:
{
uint8_t v___x_21_; 
v___x_21_ = l_Std_DTreeMap_Internal_Impl_contains_x27___redArg(v_k_19_, v_l_20_);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_x27___boxed(lean_object* v_00_u03b1_22_, lean_object* v_00_u03b2_23_, lean_object* v_inst_24_, lean_object* v_k_25_, lean_object* v_l_26_){
_start:
{
uint8_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = l_Std_DTreeMap_Internal_Impl_contains_x27(v_00_u03b1_22_, v_00_u03b2_23_, v_inst_24_, v_k_25_, v_l_26_);
lean_dec_ref(v_inst_24_);
v_r_28_ = lean_box(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__3_splitter___redArg(lean_object* v_l_29_, lean_object* v_h__1_30_, lean_object* v_h__2_31_){
_start:
{
if (lean_obj_tag(v_l_29_) == 0)
{
lean_object* v_size_32_; lean_object* v_k_33_; lean_object* v_v_34_; lean_object* v_l_35_; lean_object* v_r_36_; lean_object* v___x_37_; 
lean_dec(v_h__1_30_);
v_size_32_ = lean_ctor_get(v_l_29_, 0);
lean_inc(v_size_32_);
v_k_33_ = lean_ctor_get(v_l_29_, 1);
lean_inc(v_k_33_);
v_v_34_ = lean_ctor_get(v_l_29_, 2);
lean_inc(v_v_34_);
v_l_35_ = lean_ctor_get(v_l_29_, 3);
lean_inc(v_l_35_);
v_r_36_ = lean_ctor_get(v_l_29_, 4);
lean_inc(v_r_36_);
lean_dec_ref_known(v_l_29_, 5);
v___x_37_ = lean_apply_5(v_h__2_31_, v_size_32_, v_k_33_, v_v_34_, v_l_35_, v_r_36_);
return v___x_37_;
}
else
{
lean_object* v___x_38_; lean_object* v___x_39_; 
lean_dec(v_h__2_31_);
v___x_38_ = lean_box(0);
v___x_39_ = lean_apply_1(v_h__1_30_, v___x_38_);
return v___x_39_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__3_splitter(lean_object* v_00_u03b1_40_, lean_object* v_00_u03b2_41_, lean_object* v_motive_42_, lean_object* v_l_43_, lean_object* v_h__1_44_, lean_object* v_h__2_45_){
_start:
{
if (lean_obj_tag(v_l_43_) == 0)
{
lean_object* v_size_46_; lean_object* v_k_47_; lean_object* v_v_48_; lean_object* v_l_49_; lean_object* v_r_50_; lean_object* v___x_51_; 
lean_dec(v_h__1_44_);
v_size_46_ = lean_ctor_get(v_l_43_, 0);
lean_inc(v_size_46_);
v_k_47_ = lean_ctor_get(v_l_43_, 1);
lean_inc(v_k_47_);
v_v_48_ = lean_ctor_get(v_l_43_, 2);
lean_inc(v_v_48_);
v_l_49_ = lean_ctor_get(v_l_43_, 3);
lean_inc(v_l_49_);
v_r_50_ = lean_ctor_get(v_l_43_, 4);
lean_inc(v_r_50_);
lean_dec_ref_known(v_l_43_, 5);
v___x_51_ = lean_apply_5(v_h__2_45_, v_size_46_, v_k_47_, v_v_48_, v_l_49_, v_r_50_);
return v___x_51_;
}
else
{
lean_object* v___x_52_; lean_object* v___x_53_; 
lean_dec(v_h__2_45_);
v___x_52_ = lean_box(0);
v___x_53_ = lean_apply_1(v_h__1_44_, v___x_52_);
return v___x_53_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(lean_object* v_k_54_, lean_object* v_f_55_, lean_object* v_ll_56_, lean_object* v_m_57_, lean_object* v_rr_58_){
_start:
{
if (lean_obj_tag(v_m_57_) == 0)
{
lean_object* v_k_59_; lean_object* v_v_60_; lean_object* v_l_61_; lean_object* v_r_62_; lean_object* v___x_63_; uint8_t v___x_64_; 
v_k_59_ = lean_ctor_get(v_m_57_, 1);
lean_inc_n(v_k_59_, 2);
v_v_60_ = lean_ctor_get(v_m_57_, 2);
lean_inc(v_v_60_);
v_l_61_ = lean_ctor_get(v_m_57_, 3);
lean_inc(v_l_61_);
v_r_62_ = lean_ctor_get(v_m_57_, 4);
lean_inc(v_r_62_);
lean_dec_ref_known(v_m_57_, 5);
lean_inc_ref(v_k_54_);
v___x_63_ = lean_apply_1(v_k_54_, v_k_59_);
v___x_64_ = lean_unbox(v___x_63_);
switch(v___x_64_)
{
case 0:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_65_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_65_, 0, v_k_59_);
lean_ctor_set(v___x_65_, 1, v_v_60_);
v___x_66_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_62_);
lean_dec(v_r_62_);
v___x_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_65_);
lean_ctor_set(v___x_67_, 1, v___x_66_);
v___x_68_ = l_List_appendTR___redArg(v___x_67_, v_rr_58_);
v_m_57_ = v_l_61_;
v_rr_58_ = v___x_68_;
goto _start;
}
case 1:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
lean_dec_ref(v_k_54_);
v___x_70_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_61_);
lean_dec(v_l_61_);
v___x_71_ = l_List_appendTR___redArg(v_ll_56_, v___x_70_);
v___x_72_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_59_, v_v_60_);
v___x_73_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_62_);
lean_dec(v_r_62_);
v___x_74_ = l_List_appendTR___redArg(v___x_73_, v_rr_58_);
v___x_75_ = lean_apply_4(v_f_55_, v___x_71_, v___x_72_, lean_box(0), v___x_74_);
return v___x_75_;
}
default: 
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_76_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_61_);
lean_dec(v_l_61_);
v___x_77_ = l_List_appendTR___redArg(v_ll_56_, v___x_76_);
v___x_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_78_, 0, v_k_59_);
lean_ctor_set(v___x_78_, 1, v_v_60_);
v___x_79_ = lean_box(0);
v___x_80_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_78_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
v___x_81_ = l_List_appendTR___redArg(v___x_77_, v___x_80_);
v_ll_56_ = v___x_81_;
v_m_57_ = v_r_62_;
goto _start;
}
}
}
else
{
lean_object* v___x_83_; lean_object* v___x_84_; 
lean_dec_ref(v_k_54_);
v___x_83_ = lean_box(0);
v___x_84_ = lean_apply_4(v_f_55_, v_ll_56_, v___x_83_, lean_box(0), v_rr_58_);
return v___x_84_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go(lean_object* v_00_u03b1_85_, lean_object* v_00_u03b2_86_, lean_object* v_00_u03b4_87_, lean_object* v_inst_88_, lean_object* v_k_89_, lean_object* v_l_90_, lean_object* v_f_91_, lean_object* v_ll_92_, lean_object* v_m_93_, lean_object* v_hm_94_, lean_object* v_rr_95_){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(v_k_89_, v_f_91_, v_ll_92_, v_m_93_, v_rr_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___boxed(lean_object* v_00_u03b1_97_, lean_object* v_00_u03b2_98_, lean_object* v_00_u03b4_99_, lean_object* v_inst_100_, lean_object* v_k_101_, lean_object* v_l_102_, lean_object* v_f_103_, lean_object* v_ll_104_, lean_object* v_m_105_, lean_object* v_hm_106_, lean_object* v_rr_107_){
_start:
{
lean_object* v_res_108_; 
v_res_108_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go(v_00_u03b1_97_, v_00_u03b2_98_, v_00_u03b4_99_, v_inst_100_, v_k_101_, v_l_102_, v_f_103_, v_ll_104_, v_m_105_, v_hm_106_, v_rr_107_);
lean_dec(v_l_102_);
lean_dec_ref(v_inst_100_);
return v_res_108_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(lean_object* v_k_109_, lean_object* v_l_110_, lean_object* v_f_111_){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_112_ = lean_box(0);
v___x_113_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(v_k_109_, v_f_111_, v___x_112_, v_l_110_, v___x_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition(lean_object* v_00_u03b1_114_, lean_object* v_00_u03b2_115_, lean_object* v_00_u03b4_116_, lean_object* v_inst_117_, lean_object* v_k_118_, lean_object* v_l_119_, lean_object* v_f_120_){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v_k_118_, v_l_119_, v_f_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___boxed(lean_object* v_00_u03b1_122_, lean_object* v_00_u03b2_123_, lean_object* v_00_u03b4_124_, lean_object* v_inst_125_, lean_object* v_k_126_, lean_object* v_l_127_, lean_object* v_f_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = l_Std_DTreeMap_Internal_Impl_applyPartition(v_00_u03b1_122_, v_00_u03b2_123_, v_00_u03b4_124_, v_inst_125_, v_k_126_, v_l_127_, v_f_128_);
lean_dec_ref(v_inst_125_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0(lean_object* v_f_130_, lean_object* v_c_131_, lean_object* v_h_132_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = lean_apply_2(v_f_130_, v_c_131_, lean_box(0));
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg(lean_object* v_inst_134_, lean_object* v_k_135_, lean_object* v_l_136_, lean_object* v_f_137_){
_start:
{
if (lean_obj_tag(v_l_136_) == 0)
{
lean_object* v_k_138_; lean_object* v_v_139_; lean_object* v_l_140_; lean_object* v_r_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
v_k_138_ = lean_ctor_get(v_l_136_, 1);
lean_inc_n(v_k_138_, 2);
v_v_139_ = lean_ctor_get(v_l_136_, 2);
lean_inc(v_v_139_);
v_l_140_ = lean_ctor_get(v_l_136_, 3);
lean_inc(v_l_140_);
v_r_141_ = lean_ctor_get(v_l_136_, 4);
lean_inc(v_r_141_);
lean_dec_ref_known(v_l_136_, 5);
lean_inc_ref(v_inst_134_);
lean_inc(v_k_135_);
v___x_142_ = lean_apply_2(v_inst_134_, v_k_135_, v_k_138_);
v___x_143_ = lean_unbox(v___x_142_);
switch(v___x_143_)
{
case 0:
{
lean_object* v___f_144_; 
lean_dec(v_r_141_);
lean_dec(v_v_139_);
lean_dec(v_k_138_);
v___f_144_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0), 3, 1);
lean_closure_set(v___f_144_, 0, v_f_137_);
v_l_136_ = v_l_140_;
v_f_137_ = v___f_144_;
goto _start;
}
case 1:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
lean_dec(v_r_141_);
lean_dec(v_l_140_);
lean_dec(v_k_135_);
lean_dec_ref(v_inst_134_);
v___x_146_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_138_, v_v_139_);
v___x_147_ = lean_apply_2(v_f_137_, v___x_146_, lean_box(0));
return v___x_147_;
}
default: 
{
lean_object* v___f_148_; 
lean_dec(v_l_140_);
lean_dec(v_v_139_);
lean_dec(v_k_138_);
v___f_148_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0), 3, 1);
lean_closure_set(v___f_148_, 0, v_f_137_);
v_l_136_ = v_r_141_;
v_f_137_ = v___f_148_;
goto _start;
}
}
}
else
{
lean_object* v___x_150_; lean_object* v___x_151_; 
lean_dec(v_k_135_);
lean_dec_ref(v_inst_134_);
v___x_150_ = lean_box(0);
v___x_151_ = lean_apply_2(v_f_137_, v___x_150_, lean_box(0));
return v___x_151_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell(lean_object* v_00_u03b1_152_, lean_object* v_00_u03b2_153_, lean_object* v_00_u03b4_154_, lean_object* v_inst_155_, lean_object* v_k_156_, lean_object* v_l_157_, lean_object* v_f_158_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_155_, v_k_156_, v_l_157_, v_f_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyCell_match__1_splitter___redArg(lean_object* v_l_160_, lean_object* v_f_161_, lean_object* v_h__1_162_, lean_object* v_h__2_163_){
_start:
{
if (lean_obj_tag(v_l_160_) == 0)
{
lean_object* v_size_164_; lean_object* v_k_165_; lean_object* v_v_166_; lean_object* v_l_167_; lean_object* v_r_168_; lean_object* v___x_169_; 
lean_dec(v_h__1_162_);
v_size_164_ = lean_ctor_get(v_l_160_, 0);
lean_inc(v_size_164_);
v_k_165_ = lean_ctor_get(v_l_160_, 1);
lean_inc(v_k_165_);
v_v_166_ = lean_ctor_get(v_l_160_, 2);
lean_inc(v_v_166_);
v_l_167_ = lean_ctor_get(v_l_160_, 3);
lean_inc(v_l_167_);
v_r_168_ = lean_ctor_get(v_l_160_, 4);
lean_inc(v_r_168_);
lean_dec_ref_known(v_l_160_, 5);
v___x_169_ = lean_apply_6(v_h__2_163_, v_size_164_, v_k_165_, v_v_166_, v_l_167_, v_r_168_, v_f_161_);
return v___x_169_;
}
else
{
lean_object* v___x_170_; 
lean_dec(v_h__2_163_);
v___x_170_ = lean_apply_1(v_h__1_162_, v_f_161_);
return v___x_170_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyCell_match__1_splitter(lean_object* v_00_u03b1_171_, lean_object* v_00_u03b2_172_, lean_object* v_00_u03b4_173_, lean_object* v_inst_174_, lean_object* v_k_175_, lean_object* v_motive_176_, lean_object* v_l_177_, lean_object* v_f_178_, lean_object* v_h__1_179_, lean_object* v_h__2_180_){
_start:
{
if (lean_obj_tag(v_l_177_) == 0)
{
lean_object* v_size_181_; lean_object* v_k_182_; lean_object* v_v_183_; lean_object* v_l_184_; lean_object* v_r_185_; lean_object* v___x_186_; 
lean_dec(v_h__1_179_);
v_size_181_ = lean_ctor_get(v_l_177_, 0);
lean_inc(v_size_181_);
v_k_182_ = lean_ctor_get(v_l_177_, 1);
lean_inc(v_k_182_);
v_v_183_ = lean_ctor_get(v_l_177_, 2);
lean_inc(v_v_183_);
v_l_184_ = lean_ctor_get(v_l_177_, 3);
lean_inc(v_l_184_);
v_r_185_ = lean_ctor_get(v_l_177_, 4);
lean_inc(v_r_185_);
lean_dec_ref_known(v_l_177_, 5);
v___x_186_ = lean_apply_6(v_h__2_180_, v_size_181_, v_k_182_, v_v_183_, v_l_184_, v_r_185_, v_f_178_);
return v___x_186_;
}
else
{
lean_object* v___x_187_; 
lean_dec(v_h__2_180_);
v___x_187_ = lean_apply_1(v_h__1_179_, v_f_178_);
return v___x_187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyCell_match__1_splitter___boxed(lean_object* v_00_u03b1_188_, lean_object* v_00_u03b2_189_, lean_object* v_00_u03b4_190_, lean_object* v_inst_191_, lean_object* v_k_192_, lean_object* v_motive_193_, lean_object* v_l_194_, lean_object* v_f_195_, lean_object* v_h__1_196_, lean_object* v_h__2_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyCell_match__1_splitter(v_00_u03b1_188_, v_00_u03b2_189_, v_00_u03b4_190_, v_inst_191_, v_k_192_, v_motive_193_, v_l_194_, v_f_195_, v_h__1_196_, v_h__2_197_);
lean_dec(v_k_192_);
lean_dec_ref(v_inst_191_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter___redArg(lean_object* v_m_199_, lean_object* v_h__1_200_, lean_object* v_h__2_201_){
_start:
{
if (lean_obj_tag(v_m_199_) == 0)
{
lean_object* v_size_202_; lean_object* v_k_203_; lean_object* v_v_204_; lean_object* v_l_205_; lean_object* v_r_206_; lean_object* v___x_207_; 
lean_dec(v_h__1_200_);
v_size_202_ = lean_ctor_get(v_m_199_, 0);
lean_inc(v_size_202_);
v_k_203_ = lean_ctor_get(v_m_199_, 1);
lean_inc(v_k_203_);
v_v_204_ = lean_ctor_get(v_m_199_, 2);
lean_inc(v_v_204_);
v_l_205_ = lean_ctor_get(v_m_199_, 3);
lean_inc(v_l_205_);
v_r_206_ = lean_ctor_get(v_m_199_, 4);
lean_inc(v_r_206_);
lean_dec_ref_known(v_m_199_, 5);
v___x_207_ = lean_apply_6(v_h__2_201_, v_size_202_, v_k_203_, v_v_204_, v_l_205_, v_r_206_, lean_box(0));
return v___x_207_;
}
else
{
lean_object* v___x_208_; 
lean_dec(v_h__2_201_);
v___x_208_ = lean_apply_1(v_h__1_200_, lean_box(0));
return v___x_208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter(lean_object* v_00_u03b1_209_, lean_object* v_00_u03b2_210_, lean_object* v_inst_211_, lean_object* v_k_212_, lean_object* v_l_213_, lean_object* v_motive_214_, lean_object* v_m_215_, lean_object* v_hm_216_, lean_object* v_h__1_217_, lean_object* v_h__2_218_){
_start:
{
if (lean_obj_tag(v_m_215_) == 0)
{
lean_object* v_size_219_; lean_object* v_k_220_; lean_object* v_v_221_; lean_object* v_l_222_; lean_object* v_r_223_; lean_object* v___x_224_; 
lean_dec(v_h__1_217_);
v_size_219_ = lean_ctor_get(v_m_215_, 0);
lean_inc(v_size_219_);
v_k_220_ = lean_ctor_get(v_m_215_, 1);
lean_inc(v_k_220_);
v_v_221_ = lean_ctor_get(v_m_215_, 2);
lean_inc(v_v_221_);
v_l_222_ = lean_ctor_get(v_m_215_, 3);
lean_inc(v_l_222_);
v_r_223_ = lean_ctor_get(v_m_215_, 4);
lean_inc(v_r_223_);
lean_dec_ref_known(v_m_215_, 5);
v___x_224_ = lean_apply_6(v_h__2_218_, v_size_219_, v_k_220_, v_v_221_, v_l_222_, v_r_223_, lean_box(0));
return v___x_224_;
}
else
{
lean_object* v___x_225_; 
lean_dec(v_h__2_218_);
v___x_225_ = lean_apply_1(v_h__1_217_, lean_box(0));
return v___x_225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter___boxed(lean_object* v_00_u03b1_226_, lean_object* v_00_u03b2_227_, lean_object* v_inst_228_, lean_object* v_k_229_, lean_object* v_l_230_, lean_object* v_motive_231_, lean_object* v_m_232_, lean_object* v_hm_233_, lean_object* v_h__1_234_, lean_object* v_h__2_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter(v_00_u03b1_226_, v_00_u03b2_227_, v_inst_228_, v_k_229_, v_l_230_, v_motive_231_, v_m_232_, v_hm_233_, v_h__1_234_, v_h__2_235_);
lean_dec(v_l_230_);
lean_dec_ref(v_k_229_);
lean_dec_ref(v_inst_228_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg(uint8_t v_x_237_, lean_object* v_h__1_238_, lean_object* v_h__2_239_, lean_object* v_h__3_240_){
_start:
{
switch(v_x_237_)
{
case 0:
{
lean_object* v___x_241_; 
lean_dec(v_h__3_240_);
lean_dec(v_h__2_239_);
v___x_241_ = lean_apply_1(v_h__1_238_, lean_box(0));
return v___x_241_;
}
case 1:
{
lean_object* v___x_242_; 
lean_dec(v_h__3_240_);
lean_dec(v_h__1_238_);
v___x_242_ = lean_apply_1(v_h__2_239_, lean_box(0));
return v___x_242_;
}
default: 
{
lean_object* v___x_243_; 
lean_dec(v_h__2_239_);
lean_dec(v_h__1_238_);
v___x_243_ = lean_apply_1(v_h__3_240_, lean_box(0));
return v___x_243_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg___boxed(lean_object* v_x_244_, lean_object* v_h__1_245_, lean_object* v_h__2_246_, lean_object* v_h__3_247_){
_start:
{
uint8_t v_x_33__boxed_248_; lean_object* v_res_249_; 
v_x_33__boxed_248_ = lean_unbox(v_x_244_);
v_res_249_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg(v_x_33__boxed_248_, v_h__1_245_, v_h__2_246_, v_h__3_247_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter(lean_object* v_motive_250_, uint8_t v_x_251_, lean_object* v_h__1_252_, lean_object* v_h__2_253_, lean_object* v_h__3_254_){
_start:
{
switch(v_x_251_)
{
case 0:
{
lean_object* v___x_255_; 
lean_dec(v_h__3_254_);
lean_dec(v_h__2_253_);
v___x_255_ = lean_apply_1(v_h__1_252_, lean_box(0));
return v___x_255_;
}
case 1:
{
lean_object* v___x_256_; 
lean_dec(v_h__3_254_);
lean_dec(v_h__1_252_);
v___x_256_ = lean_apply_1(v_h__2_253_, lean_box(0));
return v___x_256_;
}
default: 
{
lean_object* v___x_257_; 
lean_dec(v_h__2_253_);
lean_dec(v_h__1_252_);
v___x_257_ = lean_apply_1(v_h__3_254_, lean_box(0));
return v___x_257_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___boxed(lean_object* v_motive_258_, lean_object* v_x_259_, lean_object* v_h__1_260_, lean_object* v_h__2_261_, lean_object* v_h__3_262_){
_start:
{
uint8_t v_x_42__boxed_263_; lean_object* v_res_264_; 
v_x_42__boxed_263_ = lean_unbox(v_x_259_);
v_res_264_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter(v_motive_258_, v_x_42__boxed_263_, v_h__1_260_, v_h__2_261_, v_h__3_262_);
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg(lean_object* v_x_265_){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = lean_obj_tag_nat(v_x_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg___boxed(lean_object* v_x_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg(v_x_267_);
lean_dec_ref(v_x_267_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl(lean_object* v_00_u03b1_269_, lean_object* v_00_u03b2_270_, lean_object* v_inst_271_, lean_object* v_k_272_, lean_object* v_x_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = lean_obj_tag_nat(v_x_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___boxed(lean_object* v_00_u03b1_275_, lean_object* v_00_u03b2_276_, lean_object* v_inst_277_, lean_object* v_k_278_, lean_object* v_x_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl(v_00_u03b1_275_, v_00_u03b2_276_, v_inst_277_, v_k_278_, v_x_279_);
lean_dec_ref(v_x_279_);
lean_dec_ref(v_k_278_);
lean_dec_ref(v_inst_277_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(lean_object* v_t_281_, lean_object* v_k_282_){
_start:
{
switch(lean_obj_tag(v_t_281_))
{
case 0:
{
lean_object* v_a_283_; lean_object* v_a_284_; lean_object* v_a_285_; lean_object* v___x_286_; 
v_a_283_ = lean_ctor_get(v_t_281_, 0);
lean_inc(v_a_283_);
v_a_284_ = lean_ctor_get(v_t_281_, 1);
lean_inc(v_a_284_);
v_a_285_ = lean_ctor_get(v_t_281_, 2);
lean_inc(v_a_285_);
lean_dec_ref_known(v_t_281_, 3);
v___x_286_ = lean_apply_4(v_k_282_, v_a_283_, lean_box(0), v_a_284_, v_a_285_);
return v___x_286_;
}
case 1:
{
lean_object* v_a_287_; lean_object* v_a_288_; lean_object* v_a_289_; lean_object* v___x_290_; 
v_a_287_ = lean_ctor_get(v_t_281_, 0);
lean_inc(v_a_287_);
v_a_288_ = lean_ctor_get(v_t_281_, 1);
lean_inc(v_a_288_);
v_a_289_ = lean_ctor_get(v_t_281_, 2);
lean_inc(v_a_289_);
lean_dec_ref_known(v_t_281_, 3);
v___x_290_ = lean_apply_3(v_k_282_, v_a_287_, v_a_288_, v_a_289_);
return v___x_290_;
}
default: 
{
lean_object* v_a_291_; lean_object* v_a_292_; lean_object* v_a_293_; lean_object* v___x_294_; 
v_a_291_ = lean_ctor_get(v_t_281_, 0);
lean_inc(v_a_291_);
v_a_292_ = lean_ctor_get(v_t_281_, 1);
lean_inc(v_a_292_);
v_a_293_ = lean_ctor_get(v_t_281_, 2);
lean_inc(v_a_293_);
lean_dec_ref_known(v_t_281_, 3);
v___x_294_ = lean_apply_4(v_k_282_, v_a_291_, v_a_292_, lean_box(0), v_a_293_);
return v___x_294_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim(lean_object* v_00_u03b1_295_, lean_object* v_00_u03b2_296_, lean_object* v_inst_297_, lean_object* v_k_298_, lean_object* v_motive_299_, lean_object* v_ctorIdx_300_, lean_object* v_t_301_, lean_object* v_h_302_, lean_object* v_k_303_){
_start:
{
lean_object* v___x_304_; 
v___x_304_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_301_, v_k_303_);
return v___x_304_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___boxed(lean_object* v_00_u03b1_305_, lean_object* v_00_u03b2_306_, lean_object* v_inst_307_, lean_object* v_k_308_, lean_object* v_motive_309_, lean_object* v_ctorIdx_310_, lean_object* v_t_311_, lean_object* v_h_312_, lean_object* v_k_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim(v_00_u03b1_305_, v_00_u03b2_306_, v_inst_307_, v_k_308_, v_motive_309_, v_ctorIdx_310_, v_t_311_, v_h_312_, v_k_313_);
lean_dec(v_ctorIdx_310_);
lean_dec_ref(v_k_308_);
lean_dec_ref(v_inst_307_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim___redArg(lean_object* v_t_315_, lean_object* v_lt_316_){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_315_, v_lt_316_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim(lean_object* v_00_u03b1_318_, lean_object* v_00_u03b2_319_, lean_object* v_inst_320_, lean_object* v_k_321_, lean_object* v_motive_322_, lean_object* v_t_323_, lean_object* v_h_324_, lean_object* v_lt_325_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_323_, v_lt_325_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim___boxed(lean_object* v_00_u03b1_327_, lean_object* v_00_u03b2_328_, lean_object* v_inst_329_, lean_object* v_k_330_, lean_object* v_motive_331_, lean_object* v_t_332_, lean_object* v_h_333_, lean_object* v_lt_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim(v_00_u03b1_327_, v_00_u03b2_328_, v_inst_329_, v_k_330_, v_motive_331_, v_t_332_, v_h_333_, v_lt_334_);
lean_dec_ref(v_k_330_);
lean_dec_ref(v_inst_329_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim___redArg(lean_object* v_t_336_, lean_object* v_eq_337_){
_start:
{
lean_object* v___x_338_; 
v___x_338_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_336_, v_eq_337_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim(lean_object* v_00_u03b1_339_, lean_object* v_00_u03b2_340_, lean_object* v_inst_341_, lean_object* v_k_342_, lean_object* v_motive_343_, lean_object* v_t_344_, lean_object* v_h_345_, lean_object* v_eq_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_344_, v_eq_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim___boxed(lean_object* v_00_u03b1_348_, lean_object* v_00_u03b2_349_, lean_object* v_inst_350_, lean_object* v_k_351_, lean_object* v_motive_352_, lean_object* v_t_353_, lean_object* v_h_354_, lean_object* v_eq_355_){
_start:
{
lean_object* v_res_356_; 
v_res_356_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim(v_00_u03b1_348_, v_00_u03b2_349_, v_inst_350_, v_k_351_, v_motive_352_, v_t_353_, v_h_354_, v_eq_355_);
lean_dec_ref(v_k_351_);
lean_dec_ref(v_inst_350_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim___redArg(lean_object* v_t_357_, lean_object* v_gt_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_357_, v_gt_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim(lean_object* v_00_u03b1_360_, lean_object* v_00_u03b2_361_, lean_object* v_inst_362_, lean_object* v_k_363_, lean_object* v_motive_364_, lean_object* v_t_365_, lean_object* v_h_366_, lean_object* v_gt_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_365_, v_gt_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim___boxed(lean_object* v_00_u03b1_369_, lean_object* v_00_u03b2_370_, lean_object* v_inst_371_, lean_object* v_k_372_, lean_object* v_motive_373_, lean_object* v_t_374_, lean_object* v_h_375_, lean_object* v_gt_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim(v_00_u03b1_369_, v_00_u03b2_370_, v_inst_371_, v_k_372_, v_motive_373_, v_t_374_, v_h_375_, v_gt_376_);
lean_dec_ref(v_k_372_);
lean_dec_ref(v_inst_371_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore___redArg(lean_object* v_k_381_, lean_object* v_init_382_, lean_object* v_inner_383_, lean_object* v_l_384_){
_start:
{
if (lean_obj_tag(v_l_384_) == 0)
{
lean_object* v_k_385_; lean_object* v_v_386_; lean_object* v_l_387_; lean_object* v_r_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v_k_385_ = lean_ctor_get(v_l_384_, 1);
lean_inc_n(v_k_385_, 2);
v_v_386_ = lean_ctor_get(v_l_384_, 2);
lean_inc(v_v_386_);
v_l_387_ = lean_ctor_get(v_l_384_, 3);
lean_inc(v_l_387_);
v_r_388_ = lean_ctor_get(v_l_384_, 4);
lean_inc(v_r_388_);
lean_dec_ref_known(v_l_384_, 5);
lean_inc_ref(v_k_381_);
v___x_389_ = lean_apply_1(v_k_381_, v_k_385_);
v___x_390_ = lean_unbox(v___x_389_);
switch(v___x_390_)
{
case 0:
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_391_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_388_);
lean_dec(v_r_388_);
v___x_392_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_392_, 0, v_k_385_);
lean_ctor_set(v___x_392_, 1, v_v_386_);
lean_ctor_set(v___x_392_, 2, v___x_391_);
lean_inc(v_inner_383_);
v___x_393_ = lean_apply_2(v_inner_383_, v_init_382_, v___x_392_);
v_init_382_ = v___x_393_;
v_l_384_ = v_l_387_;
goto _start;
}
case 1:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
lean_dec_ref(v_k_381_);
v___x_395_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_387_);
lean_dec(v_l_387_);
v___x_396_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_385_, v_v_386_);
v___x_397_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_388_);
lean_dec(v_r_388_);
v___x_398_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_398_, 0, v___x_395_);
lean_ctor_set(v___x_398_, 1, v___x_396_);
lean_ctor_set(v___x_398_, 2, v___x_397_);
v___x_399_ = lean_apply_2(v_inner_383_, v_init_382_, v___x_398_);
return v___x_399_;
}
default: 
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_400_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_387_);
lean_dec(v_l_387_);
v___x_401_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
lean_ctor_set(v___x_401_, 1, v_k_385_);
lean_ctor_set(v___x_401_, 2, v_v_386_);
lean_inc(v_inner_383_);
v___x_402_ = lean_apply_2(v_inner_383_, v_init_382_, v___x_401_);
v_init_382_ = v___x_402_;
v_l_384_ = v_r_388_;
goto _start;
}
}
}
else
{
lean_object* v___x_404_; lean_object* v___x_405_; 
lean_dec_ref(v_k_381_);
v___x_404_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_explore___redArg___closed__0));
v___x_405_ = lean_apply_2(v_inner_383_, v_init_382_, v___x_404_);
return v___x_405_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore(lean_object* v_00_u03b1_406_, lean_object* v_00_u03b2_407_, lean_object* v_00_u03b3_408_, lean_object* v_inst_409_, lean_object* v_k_410_, lean_object* v_init_411_, lean_object* v_inner_412_, lean_object* v_l_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v_k_410_, v_init_411_, v_inner_412_, v_l_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore___boxed(lean_object* v_00_u03b1_415_, lean_object* v_00_u03b2_416_, lean_object* v_00_u03b3_417_, lean_object* v_inst_418_, lean_object* v_k_419_, lean_object* v_init_420_, lean_object* v_inner_421_, lean_object* v_l_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l_Std_DTreeMap_Internal_Impl_explore(v_00_u03b1_415_, v_00_u03b2_416_, v_00_u03b3_417_, v_inst_418_, v_k_419_, v_init_420_, v_inner_421_, v_l_422_);
lean_dec_ref(v_inst_418_);
return v_res_423_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0(lean_object* v_c_424_, lean_object* v_x_425_){
_start:
{
uint8_t v___x_426_; 
v___x_426_ = l_Std_DTreeMap_Internal_Cell_contains___redArg(v_c_424_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0___boxed(lean_object* v_c_427_, lean_object* v_x_428_){
_start:
{
uint8_t v_res_429_; lean_object* v_r_430_; 
v_res_429_ = l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0(v_c_427_, v_x_428_);
lean_dec(v_c_427_);
v_r_430_ = lean_box(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg(lean_object* v_inst_432_, lean_object* v_l_433_, lean_object* v_k_434_){
_start:
{
lean_object* v___f_435_; lean_object* v___x_436_; 
v___f_435_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___closed__0));
v___x_436_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_432_, v_k_434_, v_l_433_, v___f_435_);
return v___x_436_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_u2098(lean_object* v_00_u03b1_437_, lean_object* v_00_u03b2_438_, lean_object* v_inst_439_, lean_object* v_l_440_, lean_object* v_k_441_){
_start:
{
lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_442_ = l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg(v_inst_439_, v_l_440_, v_k_441_);
v___x_443_ = lean_unbox(v___x_442_);
lean_dec(v___x_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___boxed(lean_object* v_00_u03b1_444_, lean_object* v_00_u03b2_445_, lean_object* v_inst_446_, lean_object* v_l_447_, lean_object* v_k_448_){
_start:
{
uint8_t v_res_449_; lean_object* v_r_450_; 
v_res_449_ = l_Std_DTreeMap_Internal_Impl_contains_u2098(v_00_u03b1_444_, v_00_u03b2_445_, v_inst_446_, v_l_447_, v_k_448_);
v_r_450_ = lean_box(v_res_449_);
return v_r_450_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___lam__0(lean_object* v_c_451_, lean_object* v_x_452_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = l_Std_DTreeMap_Internal_Cell_get_x3f___redArg(v_c_451_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(lean_object* v_inst_455_, lean_object* v_l_456_, lean_object* v_k_457_){
_start:
{
lean_object* v___f_458_; lean_object* v___x_459_; 
v___f_458_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___closed__0));
v___x_459_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_455_, v_k_457_, v_l_456_, v___f_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098(lean_object* v_00_u03b1_460_, lean_object* v_00_u03b2_461_, lean_object* v_inst_462_, lean_object* v_inst_463_, lean_object* v_inst_464_, lean_object* v_l_465_, lean_object* v_k_466_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_462_, v_l_465_, v_k_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_u2098___redArg(lean_object* v_inst_468_, lean_object* v_l_469_, lean_object* v_k_470_){
_start:
{
lean_object* v___x_471_; lean_object* v_val_472_; 
v___x_471_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_468_, v_l_469_, v_k_470_);
v_val_472_ = lean_ctor_get(v___x_471_, 0);
lean_inc(v_val_472_);
lean_dec(v___x_471_);
return v_val_472_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_u2098(lean_object* v_00_u03b1_473_, lean_object* v_00_u03b2_474_, lean_object* v_inst_475_, lean_object* v_inst_476_, lean_object* v_inst_477_, lean_object* v_l_478_, lean_object* v_k_479_, lean_object* v_h_480_){
_start:
{
lean_object* v___x_481_; 
v___x_481_ = l_Std_DTreeMap_Internal_Impl_get_u2098___redArg(v_inst_475_, v_l_478_, v_k_479_);
return v___x_481_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3(void){
_start:
{
lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_485_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__2));
v___x_486_ = lean_unsigned_to_nat(14u);
v___x_487_ = lean_unsigned_to_nat(22u);
v___x_488_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__1));
v___x_489_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__0));
v___x_490_ = l_mkPanicMessageWithDecl(v___x_489_, v___x_488_, v___x_487_, v___x_486_, v___x_485_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(lean_object* v_inst_491_, lean_object* v_l_492_, lean_object* v_k_493_, lean_object* v_inst_494_){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_491_, v_l_492_, v_k_493_);
if (lean_obj_tag(v___x_495_) == 0)
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_497_ = l_panic___redArg(v_inst_494_, v___x_496_);
return v___x_497_;
}
else
{
lean_object* v_val_498_; 
v_val_498_ = lean_ctor_get(v___x_495_, 0);
lean_inc(v_val_498_);
lean_dec_ref_known(v___x_495_, 1);
return v_val_498_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___boxed(lean_object* v_inst_499_, lean_object* v_l_500_, lean_object* v_k_501_, lean_object* v_inst_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(v_inst_499_, v_l_500_, v_k_501_, v_inst_502_);
lean_dec(v_inst_502_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098(lean_object* v_00_u03b1_504_, lean_object* v_00_u03b2_505_, lean_object* v_inst_506_, lean_object* v_inst_507_, lean_object* v_inst_508_, lean_object* v_l_509_, lean_object* v_k_510_, lean_object* v_inst_511_){
_start:
{
lean_object* v___x_512_; 
v___x_512_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(v_inst_506_, v_l_509_, v_k_510_, v_inst_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___boxed(lean_object* v_00_u03b1_513_, lean_object* v_00_u03b2_514_, lean_object* v_inst_515_, lean_object* v_inst_516_, lean_object* v_inst_517_, lean_object* v_l_518_, lean_object* v_k_519_, lean_object* v_inst_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098(v_00_u03b1_513_, v_00_u03b2_514_, v_inst_515_, v_inst_516_, v_inst_517_, v_l_518_, v_k_519_, v_inst_520_);
lean_dec(v_inst_520_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(lean_object* v_inst_522_, lean_object* v_k_523_, lean_object* v_l_524_, lean_object* v_fallback_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_522_, v_l_524_, v_k_523_);
if (lean_obj_tag(v___x_526_) == 0)
{
lean_inc(v_fallback_525_);
return v_fallback_525_;
}
else
{
lean_object* v_val_527_; 
v_val_527_ = lean_ctor_get(v___x_526_, 0);
lean_inc(v_val_527_);
lean_dec_ref_known(v___x_526_, 1);
return v_val_527_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg___boxed(lean_object* v_inst_528_, lean_object* v_k_529_, lean_object* v_l_530_, lean_object* v_fallback_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(v_inst_528_, v_k_529_, v_l_530_, v_fallback_531_);
lean_dec(v_fallback_531_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098(lean_object* v_00_u03b1_533_, lean_object* v_00_u03b2_534_, lean_object* v_inst_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_k_538_, lean_object* v_l_539_, lean_object* v_fallback_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(v_inst_535_, v_k_538_, v_l_539_, v_fallback_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___boxed(lean_object* v_00_u03b1_542_, lean_object* v_00_u03b2_543_, lean_object* v_inst_544_, lean_object* v_inst_545_, lean_object* v_inst_546_, lean_object* v_k_547_, lean_object* v_l_548_, lean_object* v_fallback_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l_Std_DTreeMap_Internal_Impl_getD_u2098(v_00_u03b1_542_, v_00_u03b2_543_, v_inst_544_, v_inst_545_, v_inst_546_, v_k_547_, v_l_548_, v_fallback_549_);
lean_dec(v_fallback_549_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___lam__0(lean_object* v_c_551_, lean_object* v_x_552_){
_start:
{
lean_object* v___x_553_; 
v___x_553_ = l_Std_DTreeMap_Internal_Cell_getEntry_x3f___redArg(v_c_551_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(lean_object* v_inst_555_, lean_object* v_l_556_, lean_object* v_k_557_){
_start:
{
lean_object* v___f_558_; lean_object* v___x_559_; 
v___f_558_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___closed__0));
v___x_559_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_555_, v_k_557_, v_l_556_, v___f_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098(lean_object* v_00_u03b1_560_, lean_object* v_00_u03b2_561_, lean_object* v_inst_562_, lean_object* v_l_563_, lean_object* v_k_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_562_, v_l_563_, v_k_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_u2098___redArg(lean_object* v_inst_566_, lean_object* v_l_567_, lean_object* v_k_568_){
_start:
{
lean_object* v___x_569_; lean_object* v_val_570_; 
v___x_569_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_566_, v_l_567_, v_k_568_);
v_val_570_ = lean_ctor_get(v___x_569_, 0);
lean_inc(v_val_570_);
lean_dec(v___x_569_);
return v_val_570_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_u2098(lean_object* v_00_u03b1_571_, lean_object* v_00_u03b2_572_, lean_object* v_inst_573_, lean_object* v_l_574_, lean_object* v_k_575_, lean_object* v_h_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Std_DTreeMap_Internal_Impl_getEntry_u2098___redArg(v_inst_573_, v_l_574_, v_k_575_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(lean_object* v_inst_578_, lean_object* v_inst_579_, lean_object* v_l_580_, lean_object* v_k_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_578_, v_l_580_, v_k_581_);
if (lean_obj_tag(v___x_582_) == 0)
{
lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_583_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_584_ = l_panic___redArg(v_inst_579_, v___x_583_);
return v___x_584_;
}
else
{
lean_object* v_val_585_; 
v_val_585_ = lean_ctor_get(v___x_582_, 0);
lean_inc(v_val_585_);
lean_dec_ref_known(v___x_582_, 1);
return v_val_585_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg___boxed(lean_object* v_inst_586_, lean_object* v_inst_587_, lean_object* v_l_588_, lean_object* v_k_589_){
_start:
{
lean_object* v_res_590_; 
v_res_590_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(v_inst_586_, v_inst_587_, v_l_588_, v_k_589_);
lean_dec_ref(v_inst_587_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098(lean_object* v_00_u03b1_591_, lean_object* v_00_u03b2_592_, lean_object* v_inst_593_, lean_object* v_inst_594_, lean_object* v_l_595_, lean_object* v_k_596_){
_start:
{
lean_object* v___x_597_; 
v___x_597_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(v_inst_593_, v_inst_594_, v_l_595_, v_k_596_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___boxed(lean_object* v_00_u03b1_598_, lean_object* v_00_u03b2_599_, lean_object* v_inst_600_, lean_object* v_inst_601_, lean_object* v_l_602_, lean_object* v_k_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098(v_00_u03b1_598_, v_00_u03b2_599_, v_inst_600_, v_inst_601_, v_l_602_, v_k_603_);
lean_dec_ref(v_inst_601_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(lean_object* v_inst_605_, lean_object* v_k_606_, lean_object* v_l_607_, lean_object* v_fallback_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_605_, v_l_607_, v_k_606_);
if (lean_obj_tag(v___x_609_) == 0)
{
lean_inc_ref(v_fallback_608_);
return v_fallback_608_;
}
else
{
lean_object* v_val_610_; 
v_val_610_ = lean_ctor_get(v___x_609_, 0);
lean_inc(v_val_610_);
lean_dec_ref_known(v___x_609_, 1);
return v_val_610_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg___boxed(lean_object* v_inst_611_, lean_object* v_k_612_, lean_object* v_l_613_, lean_object* v_fallback_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(v_inst_611_, v_k_612_, v_l_613_, v_fallback_614_);
lean_dec_ref(v_fallback_614_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098(lean_object* v_00_u03b1_616_, lean_object* v_00_u03b2_617_, lean_object* v_inst_618_, lean_object* v_k_619_, lean_object* v_l_620_, lean_object* v_fallback_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(v_inst_618_, v_k_619_, v_l_620_, v_fallback_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___boxed(lean_object* v_00_u03b1_623_, lean_object* v_00_u03b2_624_, lean_object* v_inst_625_, lean_object* v_k_626_, lean_object* v_l_627_, lean_object* v_fallback_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098(v_00_u03b1_623_, v_00_u03b2_624_, v_inst_625_, v_k_626_, v_l_627_, v_fallback_628_);
lean_dec_ref(v_fallback_628_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___lam__0(lean_object* v_c_630_, lean_object* v_x_631_){
_start:
{
lean_object* v___x_632_; 
v___x_632_ = l_Std_DTreeMap_Internal_Cell_getKey_x3f___redArg(v_c_630_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(lean_object* v_inst_634_, lean_object* v_l_635_, lean_object* v_k_636_){
_start:
{
lean_object* v___f_637_; lean_object* v___x_638_; 
v___f_637_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___closed__0));
v___x_638_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_634_, v_k_636_, v_l_635_, v___f_637_);
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098(lean_object* v_00_u03b1_639_, lean_object* v_00_u03b2_640_, lean_object* v_inst_641_, lean_object* v_l_642_, lean_object* v_k_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_641_, v_l_642_, v_k_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_u2098___redArg(lean_object* v_inst_645_, lean_object* v_l_646_, lean_object* v_k_647_){
_start:
{
lean_object* v___x_648_; lean_object* v_val_649_; 
v___x_648_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_645_, v_l_646_, v_k_647_);
v_val_649_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_val_649_);
lean_dec(v___x_648_);
return v_val_649_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_u2098(lean_object* v_00_u03b1_650_, lean_object* v_00_u03b2_651_, lean_object* v_inst_652_, lean_object* v_l_653_, lean_object* v_k_654_, lean_object* v_h_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Std_DTreeMap_Internal_Impl_getKey_u2098___redArg(v_inst_652_, v_l_653_, v_k_654_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(lean_object* v_inst_657_, lean_object* v_l_658_, lean_object* v_k_659_, lean_object* v_inst_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_657_, v_l_658_, v_k_659_);
if (lean_obj_tag(v___x_661_) == 0)
{
lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_662_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_663_ = l_panic___redArg(v_inst_660_, v___x_662_);
return v___x_663_;
}
else
{
lean_object* v_val_664_; 
v_val_664_ = lean_ctor_get(v___x_661_, 0);
lean_inc(v_val_664_);
lean_dec_ref_known(v___x_661_, 1);
return v_val_664_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg___boxed(lean_object* v_inst_665_, lean_object* v_l_666_, lean_object* v_k_667_, lean_object* v_inst_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(v_inst_665_, v_l_666_, v_k_667_, v_inst_668_);
lean_dec(v_inst_668_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098(lean_object* v_00_u03b1_670_, lean_object* v_00_u03b2_671_, lean_object* v_inst_672_, lean_object* v_l_673_, lean_object* v_k_674_, lean_object* v_inst_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(v_inst_672_, v_l_673_, v_k_674_, v_inst_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___boxed(lean_object* v_00_u03b1_677_, lean_object* v_00_u03b2_678_, lean_object* v_inst_679_, lean_object* v_l_680_, lean_object* v_k_681_, lean_object* v_inst_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098(v_00_u03b1_677_, v_00_u03b2_678_, v_inst_679_, v_l_680_, v_k_681_, v_inst_682_);
lean_dec(v_inst_682_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(lean_object* v_inst_684_, lean_object* v_k_685_, lean_object* v_l_686_, lean_object* v_fallback_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_684_, v_l_686_, v_k_685_);
if (lean_obj_tag(v___x_688_) == 0)
{
lean_inc(v_fallback_687_);
return v_fallback_687_;
}
else
{
lean_object* v_val_689_; 
v_val_689_ = lean_ctor_get(v___x_688_, 0);
lean_inc(v_val_689_);
lean_dec_ref_known(v___x_688_, 1);
return v_val_689_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg___boxed(lean_object* v_inst_690_, lean_object* v_k_691_, lean_object* v_l_692_, lean_object* v_fallback_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(v_inst_690_, v_k_691_, v_l_692_, v_fallback_693_);
lean_dec(v_fallback_693_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098(lean_object* v_00_u03b1_695_, lean_object* v_00_u03b2_696_, lean_object* v_inst_697_, lean_object* v_k_698_, lean_object* v_l_699_, lean_object* v_fallback_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(v_inst_697_, v_k_698_, v_l_699_, v_fallback_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___boxed(lean_object* v_00_u03b1_702_, lean_object* v_00_u03b2_703_, lean_object* v_inst_704_, lean_object* v_k_705_, lean_object* v_l_706_, lean_object* v_fallback_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098(v_00_u03b1_702_, v_00_u03b2_703_, v_inst_704_, v_k_705_, v_l_706_, v_fallback_707_);
lean_dec(v_fallback_707_);
return v_res_708_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0(lean_object* v_x_709_){
_start:
{
uint8_t v___x_710_; 
v___x_710_ = 0;
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0___boxed(lean_object* v_x_711_){
_start:
{
uint8_t v_res_712_; lean_object* v_r_713_; 
v_res_712_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0(v_x_711_);
lean_dec(v_x_711_);
v_r_713_ = lean_box(v_res_712_);
return v_r_713_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1(lean_object* v_sofar_714_, lean_object* v_step_715_){
_start:
{
if (lean_obj_tag(v_step_715_) == 0)
{
lean_object* v_a_716_; lean_object* v_a_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v_a_716_ = lean_ctor_get(v_step_715_, 0);
v_a_717_ = lean_ctor_get(v_step_715_, 1);
lean_inc(v_a_717_);
lean_inc(v_a_716_);
v___x_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_718_, 0, v_a_716_);
lean_ctor_set(v___x_718_, 1, v_a_717_);
v___x_719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_719_, 0, v___x_718_);
return v___x_719_;
}
else
{
lean_object* v_a_720_; lean_object* v___x_721_; 
v_a_720_ = lean_ctor_get(v_step_715_, 2);
v___x_721_ = l_List_head_x3f___redArg(v_a_720_);
if (lean_obj_tag(v___x_721_) == 0)
{
lean_inc(v_sofar_714_);
return v_sofar_714_;
}
else
{
return v___x_721_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1___boxed(lean_object* v_sofar_722_, lean_object* v_step_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1(v_sofar_722_, v_step_723_);
lean_dec_ref(v_step_723_);
lean_dec(v_sofar_722_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg(lean_object* v_l_727_){
_start:
{
lean_object* v___f_728_; lean_object* v___f_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v___f_728_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0));
v___f_729_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__1));
v___x_730_ = lean_box(0);
v___x_731_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___f_728_, v___x_730_, v___f_729_, v_l_727_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27(lean_object* v_00_u03b1_732_, lean_object* v_00_u03b2_733_, lean_object* v_inst_734_, lean_object* v_l_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg(v_l_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___boxed(lean_object* v_00_u03b1_737_, lean_object* v_00_u03b2_738_, lean_object* v_inst_739_, lean_object* v_l_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27(v_00_u03b1_737_, v_00_u03b2_738_, v_inst_739_, v_l_740_);
lean_dec_ref(v_inst_739_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1(lean_object* v_x_742_, lean_object* v_x_743_, lean_object* v_x_744_, lean_object* v_r_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_List_head_x3f___redArg(v_r_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1___boxed(lean_object* v_x_747_, lean_object* v_x_748_, lean_object* v_x_749_, lean_object* v_r_750_){
_start:
{
lean_object* v_res_751_; 
v_res_751_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1(v_x_747_, v_x_748_, v_x_749_, v_r_750_);
lean_dec(v_r_750_);
lean_dec(v_x_748_);
lean_dec(v_x_747_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg(lean_object* v_l_753_){
_start:
{
lean_object* v___f_754_; lean_object* v___f_755_; lean_object* v___x_756_; 
v___f_754_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0));
v___f_755_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0));
v___x_756_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___f_754_, v_l_753_, v___f_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098(lean_object* v_00_u03b1_757_, lean_object* v_00_u03b2_758_, lean_object* v_inst_759_, lean_object* v_l_760_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg(v_l_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___boxed(lean_object* v_00_u03b1_762_, lean_object* v_00_u03b2_763_, lean_object* v_inst_764_, lean_object* v_l_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098(v_00_u03b1_762_, v_00_u03b2_763_, v_inst_764_, v_l_765_);
lean_dec_ref(v_inst_764_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_reverse___redArg(lean_object* v_x_767_){
_start:
{
if (lean_obj_tag(v_x_767_) == 0)
{
lean_object* v_size_768_; lean_object* v_k_769_; lean_object* v_v_770_; lean_object* v_l_771_; lean_object* v_r_772_; lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_781_; 
v_size_768_ = lean_ctor_get(v_x_767_, 0);
v_k_769_ = lean_ctor_get(v_x_767_, 1);
v_v_770_ = lean_ctor_get(v_x_767_, 2);
v_l_771_ = lean_ctor_get(v_x_767_, 3);
v_r_772_ = lean_ctor_get(v_x_767_, 4);
v_isSharedCheck_781_ = !lean_is_exclusive(v_x_767_);
if (v_isSharedCheck_781_ == 0)
{
v___x_774_ = v_x_767_;
v_isShared_775_ = v_isSharedCheck_781_;
goto v_resetjp_773_;
}
else
{
lean_inc(v_r_772_);
lean_inc(v_l_771_);
lean_inc(v_v_770_);
lean_inc(v_k_769_);
lean_inc(v_size_768_);
lean_dec(v_x_767_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_781_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_779_; 
v___x_776_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_r_772_);
v___x_777_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_l_771_);
if (v_isShared_775_ == 0)
{
lean_ctor_set(v___x_774_, 4, v___x_777_);
lean_ctor_set(v___x_774_, 3, v___x_776_);
v___x_779_ = v___x_774_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_size_768_);
lean_ctor_set(v_reuseFailAlloc_780_, 1, v_k_769_);
lean_ctor_set(v_reuseFailAlloc_780_, 2, v_v_770_);
lean_ctor_set(v_reuseFailAlloc_780_, 3, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_780_, 4, v___x_777_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
}
else
{
return v_x_767_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_reverse(lean_object* v_00_u03b1_782_, lean_object* v_00_u03b2_783_, lean_object* v_x_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___lam__0(lean_object* v_c_786_, lean_object* v_x_787_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l_Std_DTreeMap_Internal_Cell_Const_get_x3f___redArg(v_c_786_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(lean_object* v_inst_790_, lean_object* v_l_791_, lean_object* v_k_792_){
_start:
{
lean_object* v___f_793_; lean_object* v___x_794_; 
v___f_793_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___closed__0));
v___x_794_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_790_, v_k_792_, v_l_791_, v___f_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098(lean_object* v_00_u03b1_795_, lean_object* v_00_u03b2_796_, lean_object* v_inst_797_, lean_object* v_l_798_, lean_object* v_k_799_){
_start:
{
lean_object* v___x_800_; 
v___x_800_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_797_, v_l_798_, v_k_799_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_u2098___redArg(lean_object* v_inst_801_, lean_object* v_l_802_, lean_object* v_k_803_){
_start:
{
lean_object* v___x_804_; lean_object* v_val_805_; 
v___x_804_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_801_, v_l_802_, v_k_803_);
v_val_805_ = lean_ctor_get(v___x_804_, 0);
lean_inc(v_val_805_);
lean_dec(v___x_804_);
return v_val_805_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_u2098(lean_object* v_00_u03b1_806_, lean_object* v_00_u03b2_807_, lean_object* v_inst_808_, lean_object* v_l_809_, lean_object* v_k_810_, lean_object* v_h_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Std_DTreeMap_Internal_Impl_Const_get_u2098___redArg(v_inst_808_, v_l_809_, v_k_810_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(lean_object* v_inst_813_, lean_object* v_l_814_, lean_object* v_k_815_, lean_object* v_inst_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_813_, v_l_814_, v_k_815_);
if (lean_obj_tag(v___x_817_) == 0)
{
lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_818_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_819_ = l_panic___redArg(v_inst_816_, v___x_818_);
return v___x_819_;
}
else
{
lean_object* v_val_820_; 
v_val_820_ = lean_ctor_get(v___x_817_, 0);
lean_inc(v_val_820_);
lean_dec_ref_known(v___x_817_, 1);
return v_val_820_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg___boxed(lean_object* v_inst_821_, lean_object* v_l_822_, lean_object* v_k_823_, lean_object* v_inst_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(v_inst_821_, v_l_822_, v_k_823_, v_inst_824_);
lean_dec(v_inst_824_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098(lean_object* v_00_u03b1_826_, lean_object* v_00_u03b2_827_, lean_object* v_inst_828_, lean_object* v_l_829_, lean_object* v_k_830_, lean_object* v_inst_831_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(v_inst_828_, v_l_829_, v_k_830_, v_inst_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___boxed(lean_object* v_00_u03b1_833_, lean_object* v_00_u03b2_834_, lean_object* v_inst_835_, lean_object* v_l_836_, lean_object* v_k_837_, lean_object* v_inst_838_){
_start:
{
lean_object* v_res_839_; 
v_res_839_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098(v_00_u03b1_833_, v_00_u03b2_834_, v_inst_835_, v_l_836_, v_k_837_, v_inst_838_);
lean_dec(v_inst_838_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(lean_object* v_inst_840_, lean_object* v_l_841_, lean_object* v_k_842_, lean_object* v_fallback_843_){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_840_, v_l_841_, v_k_842_);
if (lean_obj_tag(v___x_844_) == 0)
{
lean_inc(v_fallback_843_);
return v_fallback_843_;
}
else
{
lean_object* v_val_845_; 
v_val_845_ = lean_ctor_get(v___x_844_, 0);
lean_inc(v_val_845_);
lean_dec_ref_known(v___x_844_, 1);
return v_val_845_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg___boxed(lean_object* v_inst_846_, lean_object* v_l_847_, lean_object* v_k_848_, lean_object* v_fallback_849_){
_start:
{
lean_object* v_res_850_; 
v_res_850_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(v_inst_846_, v_l_847_, v_k_848_, v_fallback_849_);
lean_dec(v_fallback_849_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098(lean_object* v_00_u03b1_851_, lean_object* v_00_u03b2_852_, lean_object* v_inst_853_, lean_object* v_l_854_, lean_object* v_k_855_, lean_object* v_fallback_856_){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(v_inst_853_, v_l_854_, v_k_855_, v_fallback_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___boxed(lean_object* v_00_u03b1_858_, lean_object* v_00_u03b2_859_, lean_object* v_inst_860_, lean_object* v_l_861_, lean_object* v_k_862_, lean_object* v_fallback_863_){
_start:
{
lean_object* v_res_864_; 
v_res_864_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098(v_00_u03b1_858_, v_00_u03b2_859_, v_inst_860_, v_l_861_, v_k_862_, v_fallback_863_);
lean_dec(v_fallback_863_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter___redArg(uint8_t v_x_865_, lean_object* v_h__1_866_, lean_object* v_h__2_867_, lean_object* v_h__3_868_){
_start:
{
switch(v_x_865_)
{
case 0:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
lean_dec(v_h__3_868_);
lean_dec(v_h__2_867_);
v___x_869_ = lean_box(0);
v___x_870_ = lean_apply_1(v_h__1_866_, v___x_869_);
return v___x_870_;
}
case 1:
{
lean_object* v___x_871_; lean_object* v___x_872_; 
lean_dec(v_h__2_867_);
lean_dec(v_h__1_866_);
v___x_871_ = lean_box(0);
v___x_872_ = lean_apply_1(v_h__3_868_, v___x_871_);
return v___x_872_;
}
default: 
{
lean_object* v___x_873_; lean_object* v___x_874_; 
lean_dec(v_h__3_868_);
lean_dec(v_h__1_866_);
v___x_873_ = lean_box(0);
v___x_874_ = lean_apply_1(v_h__2_867_, v___x_873_);
return v___x_874_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter___redArg___boxed(lean_object* v_x_875_, lean_object* v_h__1_876_, lean_object* v_h__2_877_, lean_object* v_h__3_878_){
_start:
{
uint8_t v_x_33__boxed_879_; lean_object* v_res_880_; 
v_x_33__boxed_879_ = lean_unbox(v_x_875_);
v_res_880_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter___redArg(v_x_33__boxed_879_, v_h__1_876_, v_h__2_877_, v_h__3_878_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter(lean_object* v_motive_881_, uint8_t v_x_882_, lean_object* v_h__1_883_, lean_object* v_h__2_884_, lean_object* v_h__3_885_){
_start:
{
switch(v_x_882_)
{
case 0:
{
lean_object* v___x_886_; lean_object* v___x_887_; 
lean_dec(v_h__3_885_);
lean_dec(v_h__2_884_);
v___x_886_ = lean_box(0);
v___x_887_ = lean_apply_1(v_h__1_883_, v___x_886_);
return v___x_887_;
}
case 1:
{
lean_object* v___x_888_; lean_object* v___x_889_; 
lean_dec(v_h__2_884_);
lean_dec(v_h__1_883_);
v___x_888_ = lean_box(0);
v___x_889_ = lean_apply_1(v_h__3_885_, v___x_888_);
return v___x_889_;
}
default: 
{
lean_object* v___x_890_; lean_object* v___x_891_; 
lean_dec(v_h__3_885_);
lean_dec(v_h__1_883_);
v___x_890_ = lean_box(0);
v___x_891_ = lean_apply_1(v_h__2_884_, v___x_890_);
return v___x_891_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter___boxed(lean_object* v_motive_892_, lean_object* v_x_893_, lean_object* v_h__1_894_, lean_object* v_h__2_895_, lean_object* v_h__3_896_){
_start:
{
uint8_t v_x_48__boxed_897_; lean_object* v_res_898_; 
v_x_48__boxed_897_ = lean_unbox(v_x_893_);
v_res_898_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__1_splitter(v_motive_892_, v_x_48__boxed_897_, v_h__1_894_, v_h__2_895_, v_h__3_896_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__3_splitter___redArg(lean_object* v_t_899_, lean_object* v_h__1_900_, lean_object* v_h__2_901_){
_start:
{
if (lean_obj_tag(v_t_899_) == 0)
{
lean_object* v_size_902_; lean_object* v_k_903_; lean_object* v_v_904_; lean_object* v_l_905_; lean_object* v_r_906_; lean_object* v___x_907_; 
lean_dec(v_h__1_900_);
v_size_902_ = lean_ctor_get(v_t_899_, 0);
lean_inc(v_size_902_);
v_k_903_ = lean_ctor_get(v_t_899_, 1);
lean_inc(v_k_903_);
v_v_904_ = lean_ctor_get(v_t_899_, 2);
lean_inc(v_v_904_);
v_l_905_ = lean_ctor_get(v_t_899_, 3);
lean_inc(v_l_905_);
v_r_906_ = lean_ctor_get(v_t_899_, 4);
lean_inc(v_r_906_);
lean_dec_ref_known(v_t_899_, 5);
v___x_907_ = lean_apply_5(v_h__2_901_, v_size_902_, v_k_903_, v_v_904_, v_l_905_, v_r_906_);
return v___x_907_;
}
else
{
lean_object* v___x_908_; lean_object* v___x_909_; 
lean_dec(v_h__2_901_);
v___x_908_ = lean_box(0);
v___x_909_ = lean_apply_1(v_h__1_900_, v___x_908_);
return v___x_909_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_match__3_splitter(lean_object* v_00_u03b1_910_, lean_object* v_00_u03b2_911_, lean_object* v_motive_912_, lean_object* v_t_913_, lean_object* v_h__1_914_, lean_object* v_h__2_915_){
_start:
{
if (lean_obj_tag(v_t_913_) == 0)
{
lean_object* v_size_916_; lean_object* v_k_917_; lean_object* v_v_918_; lean_object* v_l_919_; lean_object* v_r_920_; lean_object* v___x_921_; 
lean_dec(v_h__1_914_);
v_size_916_ = lean_ctor_get(v_t_913_, 0);
lean_inc(v_size_916_);
v_k_917_ = lean_ctor_get(v_t_913_, 1);
lean_inc(v_k_917_);
v_v_918_ = lean_ctor_get(v_t_913_, 2);
lean_inc(v_v_918_);
v_l_919_ = lean_ctor_get(v_t_913_, 3);
lean_inc(v_l_919_);
v_r_920_ = lean_ctor_get(v_t_913_, 4);
lean_inc(v_r_920_);
lean_dec_ref_known(v_t_913_, 5);
v___x_921_ = lean_apply_5(v_h__2_915_, v_size_916_, v_k_917_, v_v_918_, v_l_919_, v_r_920_);
return v___x_921_;
}
else
{
lean_object* v___x_922_; lean_object* v___x_923_; 
lean_dec(v_h__2_915_);
v___x_922_ = lean_box(0);
v___x_923_ = lean_apply_1(v_h__1_914_, v___x_922_);
return v___x_923_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter___redArg(uint8_t v_x_924_, lean_object* v_h__1_925_, lean_object* v_h__2_926_, lean_object* v_h__3_927_){
_start:
{
switch(v_x_924_)
{
case 0:
{
lean_object* v___x_928_; 
lean_dec(v_h__3_927_);
lean_dec(v_h__2_926_);
v___x_928_ = lean_apply_1(v_h__1_925_, lean_box(0));
return v___x_928_;
}
case 1:
{
lean_object* v___x_929_; 
lean_dec(v_h__2_926_);
lean_dec(v_h__1_925_);
v___x_929_ = lean_apply_1(v_h__3_927_, lean_box(0));
return v___x_929_;
}
default: 
{
lean_object* v___x_930_; 
lean_dec(v_h__3_927_);
lean_dec(v_h__1_925_);
v___x_930_ = lean_apply_1(v_h__2_926_, lean_box(0));
return v___x_930_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter___redArg___boxed(lean_object* v_x_931_, lean_object* v_h__1_932_, lean_object* v_h__2_933_, lean_object* v_h__3_934_){
_start:
{
uint8_t v_x_33__boxed_935_; lean_object* v_res_936_; 
v_x_33__boxed_935_ = lean_unbox(v_x_931_);
v_res_936_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter___redArg(v_x_33__boxed_935_, v_h__1_932_, v_h__2_933_, v_h__3_934_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter(lean_object* v_motive_937_, uint8_t v_x_938_, lean_object* v_h__1_939_, lean_object* v_h__2_940_, lean_object* v_h__3_941_){
_start:
{
switch(v_x_938_)
{
case 0:
{
lean_object* v___x_942_; 
lean_dec(v_h__3_941_);
lean_dec(v_h__2_940_);
v___x_942_ = lean_apply_1(v_h__1_939_, lean_box(0));
return v___x_942_;
}
case 1:
{
lean_object* v___x_943_; 
lean_dec(v_h__2_940_);
lean_dec(v_h__1_939_);
v___x_943_ = lean_apply_1(v_h__3_941_, lean_box(0));
return v___x_943_;
}
default: 
{
lean_object* v___x_944_; 
lean_dec(v_h__3_941_);
lean_dec(v_h__1_939_);
v___x_944_ = lean_apply_1(v_h__2_940_, lean_box(0));
return v___x_944_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter___boxed(lean_object* v_motive_945_, lean_object* v_x_946_, lean_object* v_h__1_947_, lean_object* v_h__2_948_, lean_object* v_h__3_949_){
_start:
{
uint8_t v_x_42__boxed_950_; lean_object* v_res_951_; 
v_x_42__boxed_950_ = lean_unbox(v_x_946_);
v_res_951_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_x3f_match__1_splitter(v_motive_945_, v_x_42__boxed_950_, v_h__1_947_, v_h__2_948_, v_h__3_949_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_match__1_splitter___redArg(lean_object* v_t_952_, lean_object* v_h__1_953_){
_start:
{
lean_object* v_size_954_; lean_object* v_k_955_; lean_object* v_v_956_; lean_object* v_l_957_; lean_object* v_r_958_; lean_object* v___x_959_; 
v_size_954_ = lean_ctor_get(v_t_952_, 0);
lean_inc(v_size_954_);
v_k_955_ = lean_ctor_get(v_t_952_, 1);
lean_inc(v_k_955_);
v_v_956_ = lean_ctor_get(v_t_952_, 2);
lean_inc(v_v_956_);
v_l_957_ = lean_ctor_get(v_t_952_, 3);
lean_inc(v_l_957_);
v_r_958_ = lean_ctor_get(v_t_952_, 4);
lean_inc(v_r_958_);
lean_dec(v_t_952_);
v___x_959_ = lean_apply_6(v_h__1_953_, v_size_954_, v_k_955_, v_v_956_, v_l_957_, v_r_958_, lean_box(0));
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_match__1_splitter(lean_object* v_00_u03b1_960_, lean_object* v_00_u03b2_961_, lean_object* v_inst_962_, lean_object* v_k_963_, lean_object* v_motive_964_, lean_object* v_t_965_, lean_object* v_hlk_966_, lean_object* v_h__1_967_){
_start:
{
lean_object* v_size_968_; lean_object* v_k_969_; lean_object* v_v_970_; lean_object* v_l_971_; lean_object* v_r_972_; lean_object* v___x_973_; 
v_size_968_ = lean_ctor_get(v_t_965_, 0);
lean_inc(v_size_968_);
v_k_969_ = lean_ctor_get(v_t_965_, 1);
lean_inc(v_k_969_);
v_v_970_ = lean_ctor_get(v_t_965_, 2);
lean_inc(v_v_970_);
v_l_971_ = lean_ctor_get(v_t_965_, 3);
lean_inc(v_l_971_);
v_r_972_ = lean_ctor_get(v_t_965_, 4);
lean_inc(v_r_972_);
lean_dec(v_t_965_);
v___x_973_ = lean_apply_6(v_h__1_967_, v_size_968_, v_k_969_, v_v_970_, v_l_971_, v_r_972_, lean_box(0));
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_match__1_splitter___boxed(lean_object* v_00_u03b1_974_, lean_object* v_00_u03b2_975_, lean_object* v_inst_976_, lean_object* v_k_977_, lean_object* v_motive_978_, lean_object* v_t_979_, lean_object* v_hlk_980_, lean_object* v_h__1_981_){
_start:
{
lean_object* v_res_982_; 
v_res_982_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_get_match__1_splitter(v_00_u03b1_974_, v_00_u03b2_975_, v_inst_976_, v_k_977_, v_motive_978_, v_t_979_, v_hlk_980_, v_h__1_981_);
lean_dec(v_k_977_);
lean_dec_ref(v_inst_976_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getKey_match__1_splitter___redArg(lean_object* v_t_983_, lean_object* v_h__1_984_){
_start:
{
lean_object* v_size_985_; lean_object* v_k_986_; lean_object* v_v_987_; lean_object* v_l_988_; lean_object* v_r_989_; lean_object* v___x_990_; 
v_size_985_ = lean_ctor_get(v_t_983_, 0);
lean_inc(v_size_985_);
v_k_986_ = lean_ctor_get(v_t_983_, 1);
lean_inc(v_k_986_);
v_v_987_ = lean_ctor_get(v_t_983_, 2);
lean_inc(v_v_987_);
v_l_988_ = lean_ctor_get(v_t_983_, 3);
lean_inc(v_l_988_);
v_r_989_ = lean_ctor_get(v_t_983_, 4);
lean_inc(v_r_989_);
lean_dec(v_t_983_);
v___x_990_ = lean_apply_6(v_h__1_984_, v_size_985_, v_k_986_, v_v_987_, v_l_988_, v_r_989_, lean_box(0));
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getKey_match__1_splitter(lean_object* v_00_u03b1_991_, lean_object* v_00_u03b2_992_, lean_object* v_inst_993_, lean_object* v_k_994_, lean_object* v_motive_995_, lean_object* v_t_996_, lean_object* v_hlk_997_, lean_object* v_h__1_998_){
_start:
{
lean_object* v_size_999_; lean_object* v_k_1000_; lean_object* v_v_1001_; lean_object* v_l_1002_; lean_object* v_r_1003_; lean_object* v___x_1004_; 
v_size_999_ = lean_ctor_get(v_t_996_, 0);
lean_inc(v_size_999_);
v_k_1000_ = lean_ctor_get(v_t_996_, 1);
lean_inc(v_k_1000_);
v_v_1001_ = lean_ctor_get(v_t_996_, 2);
lean_inc(v_v_1001_);
v_l_1002_ = lean_ctor_get(v_t_996_, 3);
lean_inc(v_l_1002_);
v_r_1003_ = lean_ctor_get(v_t_996_, 4);
lean_inc(v_r_1003_);
lean_dec(v_t_996_);
v___x_1004_ = lean_apply_6(v_h__1_998_, v_size_999_, v_k_1000_, v_v_1001_, v_l_1002_, v_r_1003_, lean_box(0));
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getKey_match__1_splitter___boxed(lean_object* v_00_u03b1_1005_, lean_object* v_00_u03b2_1006_, lean_object* v_inst_1007_, lean_object* v_k_1008_, lean_object* v_motive_1009_, lean_object* v_t_1010_, lean_object* v_hlk_1011_, lean_object* v_h__1_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getKey_match__1_splitter(v_00_u03b1_1005_, v_00_u03b2_1006_, v_inst_1007_, v_k_1008_, v_motive_1009_, v_t_1010_, v_hlk_1011_, v_h__1_1012_);
lean_dec(v_k_1008_);
lean_dec_ref(v_inst_1007_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntry_x3f_match__1_splitter___redArg(lean_object* v_x_1014_, lean_object* v_h__1_1015_, lean_object* v_h__2_1016_, lean_object* v_h__3_1017_){
_start:
{
if (lean_obj_tag(v_x_1014_) == 0)
{
lean_object* v_l_1018_; 
lean_dec(v_h__1_1015_);
v_l_1018_ = lean_ctor_get(v_x_1014_, 3);
if (lean_obj_tag(v_l_1018_) == 0)
{
lean_object* v_size_1019_; lean_object* v_k_1020_; lean_object* v_v_1021_; lean_object* v_r_1022_; lean_object* v_size_1023_; lean_object* v_k_1024_; lean_object* v_v_1025_; lean_object* v_l_1026_; lean_object* v_r_1027_; lean_object* v___x_1028_; 
lean_inc_ref(v_l_1018_);
lean_dec(v_h__2_1016_);
v_size_1019_ = lean_ctor_get(v_x_1014_, 0);
lean_inc(v_size_1019_);
v_k_1020_ = lean_ctor_get(v_x_1014_, 1);
lean_inc(v_k_1020_);
v_v_1021_ = lean_ctor_get(v_x_1014_, 2);
lean_inc(v_v_1021_);
v_r_1022_ = lean_ctor_get(v_x_1014_, 4);
lean_inc(v_r_1022_);
lean_dec_ref_known(v_x_1014_, 5);
v_size_1023_ = lean_ctor_get(v_l_1018_, 0);
lean_inc(v_size_1023_);
v_k_1024_ = lean_ctor_get(v_l_1018_, 1);
lean_inc(v_k_1024_);
v_v_1025_ = lean_ctor_get(v_l_1018_, 2);
lean_inc(v_v_1025_);
v_l_1026_ = lean_ctor_get(v_l_1018_, 3);
lean_inc(v_l_1026_);
v_r_1027_ = lean_ctor_get(v_l_1018_, 4);
lean_inc(v_r_1027_);
lean_dec_ref_known(v_l_1018_, 5);
v___x_1028_ = lean_apply_9(v_h__3_1017_, v_size_1019_, v_k_1020_, v_v_1021_, v_size_1023_, v_k_1024_, v_v_1025_, v_l_1026_, v_r_1027_, v_r_1022_);
return v___x_1028_;
}
else
{
lean_object* v_size_1029_; lean_object* v_k_1030_; lean_object* v_v_1031_; lean_object* v_r_1032_; lean_object* v___x_1033_; 
lean_dec(v_h__3_1017_);
v_size_1029_ = lean_ctor_get(v_x_1014_, 0);
lean_inc(v_size_1029_);
v_k_1030_ = lean_ctor_get(v_x_1014_, 1);
lean_inc(v_k_1030_);
v_v_1031_ = lean_ctor_get(v_x_1014_, 2);
lean_inc(v_v_1031_);
v_r_1032_ = lean_ctor_get(v_x_1014_, 4);
lean_inc(v_r_1032_);
lean_dec_ref_known(v_x_1014_, 5);
v___x_1033_ = lean_apply_4(v_h__2_1016_, v_size_1029_, v_k_1030_, v_v_1031_, v_r_1032_);
return v___x_1033_;
}
}
else
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
lean_dec(v_h__3_1017_);
lean_dec(v_h__2_1016_);
v___x_1034_ = lean_box(0);
v___x_1035_ = lean_apply_1(v_h__1_1015_, v___x_1034_);
return v___x_1035_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntry_x3f_match__1_splitter(lean_object* v_00_u03b1_1036_, lean_object* v_00_u03b2_1037_, lean_object* v_motive_1038_, lean_object* v_x_1039_, lean_object* v_h__1_1040_, lean_object* v_h__2_1041_, lean_object* v_h__3_1042_){
_start:
{
if (lean_obj_tag(v_x_1039_) == 0)
{
lean_object* v_l_1043_; 
lean_dec(v_h__1_1040_);
v_l_1043_ = lean_ctor_get(v_x_1039_, 3);
if (lean_obj_tag(v_l_1043_) == 0)
{
lean_object* v_size_1044_; lean_object* v_k_1045_; lean_object* v_v_1046_; lean_object* v_r_1047_; lean_object* v_size_1048_; lean_object* v_k_1049_; lean_object* v_v_1050_; lean_object* v_l_1051_; lean_object* v_r_1052_; lean_object* v___x_1053_; 
lean_inc_ref(v_l_1043_);
lean_dec(v_h__2_1041_);
v_size_1044_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_size_1044_);
v_k_1045_ = lean_ctor_get(v_x_1039_, 1);
lean_inc(v_k_1045_);
v_v_1046_ = lean_ctor_get(v_x_1039_, 2);
lean_inc(v_v_1046_);
v_r_1047_ = lean_ctor_get(v_x_1039_, 4);
lean_inc(v_r_1047_);
lean_dec_ref_known(v_x_1039_, 5);
v_size_1048_ = lean_ctor_get(v_l_1043_, 0);
lean_inc(v_size_1048_);
v_k_1049_ = lean_ctor_get(v_l_1043_, 1);
lean_inc(v_k_1049_);
v_v_1050_ = lean_ctor_get(v_l_1043_, 2);
lean_inc(v_v_1050_);
v_l_1051_ = lean_ctor_get(v_l_1043_, 3);
lean_inc(v_l_1051_);
v_r_1052_ = lean_ctor_get(v_l_1043_, 4);
lean_inc(v_r_1052_);
lean_dec_ref_known(v_l_1043_, 5);
v___x_1053_ = lean_apply_9(v_h__3_1042_, v_size_1044_, v_k_1045_, v_v_1046_, v_size_1048_, v_k_1049_, v_v_1050_, v_l_1051_, v_r_1052_, v_r_1047_);
return v___x_1053_;
}
else
{
lean_object* v_size_1054_; lean_object* v_k_1055_; lean_object* v_v_1056_; lean_object* v_r_1057_; lean_object* v___x_1058_; 
lean_dec(v_h__3_1042_);
v_size_1054_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_size_1054_);
v_k_1055_ = lean_ctor_get(v_x_1039_, 1);
lean_inc(v_k_1055_);
v_v_1056_ = lean_ctor_get(v_x_1039_, 2);
lean_inc(v_v_1056_);
v_r_1057_ = lean_ctor_get(v_x_1039_, 4);
lean_inc(v_r_1057_);
lean_dec_ref_known(v_x_1039_, 5);
v___x_1058_ = lean_apply_4(v_h__2_1041_, v_size_1054_, v_k_1055_, v_v_1056_, v_r_1057_);
return v___x_1058_;
}
}
else
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
lean_dec(v_h__3_1042_);
lean_dec(v_h__2_1041_);
v___x_1059_ = lean_box(0);
v___x_1060_ = lean_apply_1(v_h__1_1040_, v___x_1059_);
return v___x_1060_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntryD_match__1_splitter___redArg(lean_object* v_x_1061_, lean_object* v_x_1062_, lean_object* v_h__1_1063_, lean_object* v_h__2_1064_, lean_object* v_h__3_1065_){
_start:
{
if (lean_obj_tag(v_x_1061_) == 0)
{
lean_object* v_l_1066_; 
lean_dec(v_h__1_1063_);
v_l_1066_ = lean_ctor_get(v_x_1061_, 3);
if (lean_obj_tag(v_l_1066_) == 0)
{
lean_object* v_size_1067_; lean_object* v_k_1068_; lean_object* v_v_1069_; lean_object* v_r_1070_; lean_object* v_size_1071_; lean_object* v_k_1072_; lean_object* v_v_1073_; lean_object* v_l_1074_; lean_object* v_r_1075_; lean_object* v___x_1076_; 
lean_inc_ref(v_l_1066_);
lean_dec(v_h__2_1064_);
v_size_1067_ = lean_ctor_get(v_x_1061_, 0);
lean_inc(v_size_1067_);
v_k_1068_ = lean_ctor_get(v_x_1061_, 1);
lean_inc(v_k_1068_);
v_v_1069_ = lean_ctor_get(v_x_1061_, 2);
lean_inc(v_v_1069_);
v_r_1070_ = lean_ctor_get(v_x_1061_, 4);
lean_inc(v_r_1070_);
lean_dec_ref_known(v_x_1061_, 5);
v_size_1071_ = lean_ctor_get(v_l_1066_, 0);
lean_inc(v_size_1071_);
v_k_1072_ = lean_ctor_get(v_l_1066_, 1);
lean_inc(v_k_1072_);
v_v_1073_ = lean_ctor_get(v_l_1066_, 2);
lean_inc(v_v_1073_);
v_l_1074_ = lean_ctor_get(v_l_1066_, 3);
lean_inc(v_l_1074_);
v_r_1075_ = lean_ctor_get(v_l_1066_, 4);
lean_inc(v_r_1075_);
lean_dec_ref_known(v_l_1066_, 5);
v___x_1076_ = lean_apply_10(v_h__3_1065_, v_size_1067_, v_k_1068_, v_v_1069_, v_size_1071_, v_k_1072_, v_v_1073_, v_l_1074_, v_r_1075_, v_r_1070_, v_x_1062_);
return v___x_1076_;
}
else
{
lean_object* v_size_1077_; lean_object* v_k_1078_; lean_object* v_v_1079_; lean_object* v_r_1080_; lean_object* v___x_1081_; 
lean_dec(v_h__3_1065_);
v_size_1077_ = lean_ctor_get(v_x_1061_, 0);
lean_inc(v_size_1077_);
v_k_1078_ = lean_ctor_get(v_x_1061_, 1);
lean_inc(v_k_1078_);
v_v_1079_ = lean_ctor_get(v_x_1061_, 2);
lean_inc(v_v_1079_);
v_r_1080_ = lean_ctor_get(v_x_1061_, 4);
lean_inc(v_r_1080_);
lean_dec_ref_known(v_x_1061_, 5);
v___x_1081_ = lean_apply_5(v_h__2_1064_, v_size_1077_, v_k_1078_, v_v_1079_, v_r_1080_, v_x_1062_);
return v___x_1081_;
}
}
else
{
lean_object* v___x_1082_; 
lean_dec(v_h__3_1065_);
lean_dec(v_h__2_1064_);
v___x_1082_ = lean_apply_1(v_h__1_1063_, v_x_1062_);
return v___x_1082_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntryD_match__1_splitter(lean_object* v_00_u03b1_1083_, lean_object* v_00_u03b2_1084_, lean_object* v_motive_1085_, lean_object* v_x_1086_, lean_object* v_x_1087_, lean_object* v_h__1_1088_, lean_object* v_h__2_1089_, lean_object* v_h__3_1090_){
_start:
{
if (lean_obj_tag(v_x_1086_) == 0)
{
lean_object* v_l_1091_; 
lean_dec(v_h__1_1088_);
v_l_1091_ = lean_ctor_get(v_x_1086_, 3);
if (lean_obj_tag(v_l_1091_) == 0)
{
lean_object* v_size_1092_; lean_object* v_k_1093_; lean_object* v_v_1094_; lean_object* v_r_1095_; lean_object* v_size_1096_; lean_object* v_k_1097_; lean_object* v_v_1098_; lean_object* v_l_1099_; lean_object* v_r_1100_; lean_object* v___x_1101_; 
lean_inc_ref(v_l_1091_);
lean_dec(v_h__2_1089_);
v_size_1092_ = lean_ctor_get(v_x_1086_, 0);
lean_inc(v_size_1092_);
v_k_1093_ = lean_ctor_get(v_x_1086_, 1);
lean_inc(v_k_1093_);
v_v_1094_ = lean_ctor_get(v_x_1086_, 2);
lean_inc(v_v_1094_);
v_r_1095_ = lean_ctor_get(v_x_1086_, 4);
lean_inc(v_r_1095_);
lean_dec_ref_known(v_x_1086_, 5);
v_size_1096_ = lean_ctor_get(v_l_1091_, 0);
lean_inc(v_size_1096_);
v_k_1097_ = lean_ctor_get(v_l_1091_, 1);
lean_inc(v_k_1097_);
v_v_1098_ = lean_ctor_get(v_l_1091_, 2);
lean_inc(v_v_1098_);
v_l_1099_ = lean_ctor_get(v_l_1091_, 3);
lean_inc(v_l_1099_);
v_r_1100_ = lean_ctor_get(v_l_1091_, 4);
lean_inc(v_r_1100_);
lean_dec_ref_known(v_l_1091_, 5);
v___x_1101_ = lean_apply_10(v_h__3_1090_, v_size_1092_, v_k_1093_, v_v_1094_, v_size_1096_, v_k_1097_, v_v_1098_, v_l_1099_, v_r_1100_, v_r_1095_, v_x_1087_);
return v___x_1101_;
}
else
{
lean_object* v_size_1102_; lean_object* v_k_1103_; lean_object* v_v_1104_; lean_object* v_r_1105_; lean_object* v___x_1106_; 
lean_dec(v_h__3_1090_);
v_size_1102_ = lean_ctor_get(v_x_1086_, 0);
lean_inc(v_size_1102_);
v_k_1103_ = lean_ctor_get(v_x_1086_, 1);
lean_inc(v_k_1103_);
v_v_1104_ = lean_ctor_get(v_x_1086_, 2);
lean_inc(v_v_1104_);
v_r_1105_ = lean_ctor_get(v_x_1086_, 4);
lean_inc(v_r_1105_);
lean_dec_ref_known(v_x_1086_, 5);
v___x_1106_ = lean_apply_5(v_h__2_1089_, v_size_1102_, v_k_1103_, v_v_1104_, v_r_1105_, v_x_1087_);
return v___x_1106_;
}
}
else
{
lean_object* v___x_1107_; 
lean_dec(v_h__3_1090_);
lean_dec(v_h__2_1089_);
v___x_1107_ = lean_apply_1(v_h__1_1088_, v_x_1087_);
return v___x_1107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntry_match__1_splitter___redArg(lean_object* v_x_1108_, lean_object* v_h__1_1109_, lean_object* v_h__2_1110_){
_start:
{
lean_object* v_l_1111_; 
v_l_1111_ = lean_ctor_get(v_x_1108_, 3);
if (lean_obj_tag(v_l_1111_) == 0)
{
lean_object* v_size_1112_; lean_object* v_k_1113_; lean_object* v_v_1114_; lean_object* v_r_1115_; lean_object* v_size_1116_; lean_object* v_k_1117_; lean_object* v_v_1118_; lean_object* v_l_1119_; lean_object* v_r_1120_; lean_object* v___x_1121_; 
lean_inc_ref(v_l_1111_);
lean_dec(v_h__1_1109_);
v_size_1112_ = lean_ctor_get(v_x_1108_, 0);
lean_inc(v_size_1112_);
v_k_1113_ = lean_ctor_get(v_x_1108_, 1);
lean_inc(v_k_1113_);
v_v_1114_ = lean_ctor_get(v_x_1108_, 2);
lean_inc(v_v_1114_);
v_r_1115_ = lean_ctor_get(v_x_1108_, 4);
lean_inc(v_r_1115_);
lean_dec(v_x_1108_);
v_size_1116_ = lean_ctor_get(v_l_1111_, 0);
lean_inc(v_size_1116_);
v_k_1117_ = lean_ctor_get(v_l_1111_, 1);
lean_inc(v_k_1117_);
v_v_1118_ = lean_ctor_get(v_l_1111_, 2);
lean_inc(v_v_1118_);
v_l_1119_ = lean_ctor_get(v_l_1111_, 3);
lean_inc(v_l_1119_);
v_r_1120_ = lean_ctor_get(v_l_1111_, 4);
lean_inc(v_r_1120_);
lean_dec_ref_known(v_l_1111_, 5);
v___x_1121_ = lean_apply_10(v_h__2_1110_, v_size_1112_, v_k_1113_, v_v_1114_, v_size_1116_, v_k_1117_, v_v_1118_, v_l_1119_, v_r_1120_, v_r_1115_, lean_box(0));
return v___x_1121_;
}
else
{
lean_object* v_size_1122_; lean_object* v_k_1123_; lean_object* v_v_1124_; lean_object* v_r_1125_; lean_object* v___x_1126_; 
lean_dec(v_h__2_1110_);
v_size_1122_ = lean_ctor_get(v_x_1108_, 0);
lean_inc(v_size_1122_);
v_k_1123_ = lean_ctor_get(v_x_1108_, 1);
lean_inc(v_k_1123_);
v_v_1124_ = lean_ctor_get(v_x_1108_, 2);
lean_inc(v_v_1124_);
v_r_1125_ = lean_ctor_get(v_x_1108_, 4);
lean_inc(v_r_1125_);
lean_dec(v_x_1108_);
v___x_1126_ = lean_apply_5(v_h__1_1109_, v_size_1122_, v_k_1123_, v_v_1124_, v_r_1125_, lean_box(0));
return v___x_1126_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minEntry_match__1_splitter(lean_object* v_00_u03b1_1127_, lean_object* v_00_u03b2_1128_, lean_object* v_motive_1129_, lean_object* v_x_1130_, lean_object* v_x_1131_, lean_object* v_h__1_1132_, lean_object* v_h__2_1133_){
_start:
{
lean_object* v_l_1134_; 
v_l_1134_ = lean_ctor_get(v_x_1130_, 3);
if (lean_obj_tag(v_l_1134_) == 0)
{
lean_object* v_size_1135_; lean_object* v_k_1136_; lean_object* v_v_1137_; lean_object* v_r_1138_; lean_object* v_size_1139_; lean_object* v_k_1140_; lean_object* v_v_1141_; lean_object* v_l_1142_; lean_object* v_r_1143_; lean_object* v___x_1144_; 
lean_inc_ref(v_l_1134_);
lean_dec(v_h__1_1132_);
v_size_1135_ = lean_ctor_get(v_x_1130_, 0);
lean_inc(v_size_1135_);
v_k_1136_ = lean_ctor_get(v_x_1130_, 1);
lean_inc(v_k_1136_);
v_v_1137_ = lean_ctor_get(v_x_1130_, 2);
lean_inc(v_v_1137_);
v_r_1138_ = lean_ctor_get(v_x_1130_, 4);
lean_inc(v_r_1138_);
lean_dec(v_x_1130_);
v_size_1139_ = lean_ctor_get(v_l_1134_, 0);
lean_inc(v_size_1139_);
v_k_1140_ = lean_ctor_get(v_l_1134_, 1);
lean_inc(v_k_1140_);
v_v_1141_ = lean_ctor_get(v_l_1134_, 2);
lean_inc(v_v_1141_);
v_l_1142_ = lean_ctor_get(v_l_1134_, 3);
lean_inc(v_l_1142_);
v_r_1143_ = lean_ctor_get(v_l_1134_, 4);
lean_inc(v_r_1143_);
lean_dec_ref_known(v_l_1134_, 5);
v___x_1144_ = lean_apply_10(v_h__2_1133_, v_size_1135_, v_k_1136_, v_v_1137_, v_size_1139_, v_k_1140_, v_v_1141_, v_l_1142_, v_r_1143_, v_r_1138_, lean_box(0));
return v___x_1144_;
}
else
{
lean_object* v_size_1145_; lean_object* v_k_1146_; lean_object* v_v_1147_; lean_object* v_r_1148_; lean_object* v___x_1149_; 
lean_dec(v_h__2_1133_);
v_size_1145_ = lean_ctor_get(v_x_1130_, 0);
lean_inc(v_size_1145_);
v_k_1146_ = lean_ctor_get(v_x_1130_, 1);
lean_inc(v_k_1146_);
v_v_1147_ = lean_ctor_get(v_x_1130_, 2);
lean_inc(v_v_1147_);
v_r_1148_ = lean_ctor_get(v_x_1130_, 4);
lean_inc(v_r_1148_);
lean_dec(v_x_1130_);
v___x_1149_ = lean_apply_5(v_h__1_1132_, v_size_1145_, v_k_1146_, v_v_1147_, v_r_1148_, lean_box(0));
return v___x_1149_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntry_x3f_match__1_splitter___redArg(lean_object* v_x_1150_, lean_object* v_h__1_1151_, lean_object* v_h__2_1152_, lean_object* v_h__3_1153_){
_start:
{
if (lean_obj_tag(v_x_1150_) == 0)
{
lean_object* v_r_1154_; 
lean_dec(v_h__1_1151_);
v_r_1154_ = lean_ctor_get(v_x_1150_, 4);
if (lean_obj_tag(v_r_1154_) == 0)
{
lean_object* v_size_1155_; lean_object* v_k_1156_; lean_object* v_v_1157_; lean_object* v_l_1158_; lean_object* v_size_1159_; lean_object* v_k_1160_; lean_object* v_v_1161_; lean_object* v_l_1162_; lean_object* v_r_1163_; lean_object* v___x_1164_; 
lean_inc_ref(v_r_1154_);
lean_dec(v_h__2_1152_);
v_size_1155_ = lean_ctor_get(v_x_1150_, 0);
lean_inc(v_size_1155_);
v_k_1156_ = lean_ctor_get(v_x_1150_, 1);
lean_inc(v_k_1156_);
v_v_1157_ = lean_ctor_get(v_x_1150_, 2);
lean_inc(v_v_1157_);
v_l_1158_ = lean_ctor_get(v_x_1150_, 3);
lean_inc(v_l_1158_);
lean_dec_ref_known(v_x_1150_, 5);
v_size_1159_ = lean_ctor_get(v_r_1154_, 0);
lean_inc(v_size_1159_);
v_k_1160_ = lean_ctor_get(v_r_1154_, 1);
lean_inc(v_k_1160_);
v_v_1161_ = lean_ctor_get(v_r_1154_, 2);
lean_inc(v_v_1161_);
v_l_1162_ = lean_ctor_get(v_r_1154_, 3);
lean_inc(v_l_1162_);
v_r_1163_ = lean_ctor_get(v_r_1154_, 4);
lean_inc(v_r_1163_);
lean_dec_ref_known(v_r_1154_, 5);
v___x_1164_ = lean_apply_9(v_h__3_1153_, v_size_1155_, v_k_1156_, v_v_1157_, v_l_1158_, v_size_1159_, v_k_1160_, v_v_1161_, v_l_1162_, v_r_1163_);
return v___x_1164_;
}
else
{
lean_object* v_size_1165_; lean_object* v_k_1166_; lean_object* v_v_1167_; lean_object* v_l_1168_; lean_object* v___x_1169_; 
lean_dec(v_h__3_1153_);
v_size_1165_ = lean_ctor_get(v_x_1150_, 0);
lean_inc(v_size_1165_);
v_k_1166_ = lean_ctor_get(v_x_1150_, 1);
lean_inc(v_k_1166_);
v_v_1167_ = lean_ctor_get(v_x_1150_, 2);
lean_inc(v_v_1167_);
v_l_1168_ = lean_ctor_get(v_x_1150_, 3);
lean_inc(v_l_1168_);
lean_dec_ref_known(v_x_1150_, 5);
v___x_1169_ = lean_apply_4(v_h__2_1152_, v_size_1165_, v_k_1166_, v_v_1167_, v_l_1168_);
return v___x_1169_;
}
}
else
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
lean_dec(v_h__3_1153_);
lean_dec(v_h__2_1152_);
v___x_1170_ = lean_box(0);
v___x_1171_ = lean_apply_1(v_h__1_1151_, v___x_1170_);
return v___x_1171_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntry_x3f_match__1_splitter(lean_object* v_00_u03b1_1172_, lean_object* v_00_u03b2_1173_, lean_object* v_motive_1174_, lean_object* v_x_1175_, lean_object* v_h__1_1176_, lean_object* v_h__2_1177_, lean_object* v_h__3_1178_){
_start:
{
if (lean_obj_tag(v_x_1175_) == 0)
{
lean_object* v_r_1179_; 
lean_dec(v_h__1_1176_);
v_r_1179_ = lean_ctor_get(v_x_1175_, 4);
if (lean_obj_tag(v_r_1179_) == 0)
{
lean_object* v_size_1180_; lean_object* v_k_1181_; lean_object* v_v_1182_; lean_object* v_l_1183_; lean_object* v_size_1184_; lean_object* v_k_1185_; lean_object* v_v_1186_; lean_object* v_l_1187_; lean_object* v_r_1188_; lean_object* v___x_1189_; 
lean_inc_ref(v_r_1179_);
lean_dec(v_h__2_1177_);
v_size_1180_ = lean_ctor_get(v_x_1175_, 0);
lean_inc(v_size_1180_);
v_k_1181_ = lean_ctor_get(v_x_1175_, 1);
lean_inc(v_k_1181_);
v_v_1182_ = lean_ctor_get(v_x_1175_, 2);
lean_inc(v_v_1182_);
v_l_1183_ = lean_ctor_get(v_x_1175_, 3);
lean_inc(v_l_1183_);
lean_dec_ref_known(v_x_1175_, 5);
v_size_1184_ = lean_ctor_get(v_r_1179_, 0);
lean_inc(v_size_1184_);
v_k_1185_ = lean_ctor_get(v_r_1179_, 1);
lean_inc(v_k_1185_);
v_v_1186_ = lean_ctor_get(v_r_1179_, 2);
lean_inc(v_v_1186_);
v_l_1187_ = lean_ctor_get(v_r_1179_, 3);
lean_inc(v_l_1187_);
v_r_1188_ = lean_ctor_get(v_r_1179_, 4);
lean_inc(v_r_1188_);
lean_dec_ref_known(v_r_1179_, 5);
v___x_1189_ = lean_apply_9(v_h__3_1178_, v_size_1180_, v_k_1181_, v_v_1182_, v_l_1183_, v_size_1184_, v_k_1185_, v_v_1186_, v_l_1187_, v_r_1188_);
return v___x_1189_;
}
else
{
lean_object* v_size_1190_; lean_object* v_k_1191_; lean_object* v_v_1192_; lean_object* v_l_1193_; lean_object* v___x_1194_; 
lean_dec(v_h__3_1178_);
v_size_1190_ = lean_ctor_get(v_x_1175_, 0);
lean_inc(v_size_1190_);
v_k_1191_ = lean_ctor_get(v_x_1175_, 1);
lean_inc(v_k_1191_);
v_v_1192_ = lean_ctor_get(v_x_1175_, 2);
lean_inc(v_v_1192_);
v_l_1193_ = lean_ctor_get(v_x_1175_, 3);
lean_inc(v_l_1193_);
lean_dec_ref_known(v_x_1175_, 5);
v___x_1194_ = lean_apply_4(v_h__2_1177_, v_size_1190_, v_k_1191_, v_v_1192_, v_l_1193_);
return v___x_1194_;
}
}
else
{
lean_object* v___x_1195_; lean_object* v___x_1196_; 
lean_dec(v_h__3_1178_);
lean_dec(v_h__2_1177_);
v___x_1195_ = lean_box(0);
v___x_1196_ = lean_apply_1(v_h__1_1176_, v___x_1195_);
return v___x_1196_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntryD_match__1_splitter___redArg(lean_object* v_x_1197_, lean_object* v_x_1198_, lean_object* v_h__1_1199_, lean_object* v_h__2_1200_, lean_object* v_h__3_1201_){
_start:
{
if (lean_obj_tag(v_x_1197_) == 0)
{
lean_object* v_r_1202_; 
lean_dec(v_h__1_1199_);
v_r_1202_ = lean_ctor_get(v_x_1197_, 4);
if (lean_obj_tag(v_r_1202_) == 0)
{
lean_object* v_size_1203_; lean_object* v_k_1204_; lean_object* v_v_1205_; lean_object* v_l_1206_; lean_object* v_size_1207_; lean_object* v_k_1208_; lean_object* v_v_1209_; lean_object* v_l_1210_; lean_object* v_r_1211_; lean_object* v___x_1212_; 
lean_inc_ref(v_r_1202_);
lean_dec(v_h__2_1200_);
v_size_1203_ = lean_ctor_get(v_x_1197_, 0);
lean_inc(v_size_1203_);
v_k_1204_ = lean_ctor_get(v_x_1197_, 1);
lean_inc(v_k_1204_);
v_v_1205_ = lean_ctor_get(v_x_1197_, 2);
lean_inc(v_v_1205_);
v_l_1206_ = lean_ctor_get(v_x_1197_, 3);
lean_inc(v_l_1206_);
lean_dec_ref_known(v_x_1197_, 5);
v_size_1207_ = lean_ctor_get(v_r_1202_, 0);
lean_inc(v_size_1207_);
v_k_1208_ = lean_ctor_get(v_r_1202_, 1);
lean_inc(v_k_1208_);
v_v_1209_ = lean_ctor_get(v_r_1202_, 2);
lean_inc(v_v_1209_);
v_l_1210_ = lean_ctor_get(v_r_1202_, 3);
lean_inc(v_l_1210_);
v_r_1211_ = lean_ctor_get(v_r_1202_, 4);
lean_inc(v_r_1211_);
lean_dec_ref_known(v_r_1202_, 5);
v___x_1212_ = lean_apply_10(v_h__3_1201_, v_size_1203_, v_k_1204_, v_v_1205_, v_l_1206_, v_size_1207_, v_k_1208_, v_v_1209_, v_l_1210_, v_r_1211_, v_x_1198_);
return v___x_1212_;
}
else
{
lean_object* v_size_1213_; lean_object* v_k_1214_; lean_object* v_v_1215_; lean_object* v_l_1216_; lean_object* v___x_1217_; 
lean_dec(v_h__3_1201_);
v_size_1213_ = lean_ctor_get(v_x_1197_, 0);
lean_inc(v_size_1213_);
v_k_1214_ = lean_ctor_get(v_x_1197_, 1);
lean_inc(v_k_1214_);
v_v_1215_ = lean_ctor_get(v_x_1197_, 2);
lean_inc(v_v_1215_);
v_l_1216_ = lean_ctor_get(v_x_1197_, 3);
lean_inc(v_l_1216_);
lean_dec_ref_known(v_x_1197_, 5);
v___x_1217_ = lean_apply_5(v_h__2_1200_, v_size_1213_, v_k_1214_, v_v_1215_, v_l_1216_, v_x_1198_);
return v___x_1217_;
}
}
else
{
lean_object* v___x_1218_; 
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
v___x_1218_ = lean_apply_1(v_h__1_1199_, v_x_1198_);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntryD_match__1_splitter(lean_object* v_00_u03b1_1219_, lean_object* v_00_u03b2_1220_, lean_object* v_motive_1221_, lean_object* v_x_1222_, lean_object* v_x_1223_, lean_object* v_h__1_1224_, lean_object* v_h__2_1225_, lean_object* v_h__3_1226_){
_start:
{
if (lean_obj_tag(v_x_1222_) == 0)
{
lean_object* v_r_1227_; 
lean_dec(v_h__1_1224_);
v_r_1227_ = lean_ctor_get(v_x_1222_, 4);
if (lean_obj_tag(v_r_1227_) == 0)
{
lean_object* v_size_1228_; lean_object* v_k_1229_; lean_object* v_v_1230_; lean_object* v_l_1231_; lean_object* v_size_1232_; lean_object* v_k_1233_; lean_object* v_v_1234_; lean_object* v_l_1235_; lean_object* v_r_1236_; lean_object* v___x_1237_; 
lean_inc_ref(v_r_1227_);
lean_dec(v_h__2_1225_);
v_size_1228_ = lean_ctor_get(v_x_1222_, 0);
lean_inc(v_size_1228_);
v_k_1229_ = lean_ctor_get(v_x_1222_, 1);
lean_inc(v_k_1229_);
v_v_1230_ = lean_ctor_get(v_x_1222_, 2);
lean_inc(v_v_1230_);
v_l_1231_ = lean_ctor_get(v_x_1222_, 3);
lean_inc(v_l_1231_);
lean_dec_ref_known(v_x_1222_, 5);
v_size_1232_ = lean_ctor_get(v_r_1227_, 0);
lean_inc(v_size_1232_);
v_k_1233_ = lean_ctor_get(v_r_1227_, 1);
lean_inc(v_k_1233_);
v_v_1234_ = lean_ctor_get(v_r_1227_, 2);
lean_inc(v_v_1234_);
v_l_1235_ = lean_ctor_get(v_r_1227_, 3);
lean_inc(v_l_1235_);
v_r_1236_ = lean_ctor_get(v_r_1227_, 4);
lean_inc(v_r_1236_);
lean_dec_ref_known(v_r_1227_, 5);
v___x_1237_ = lean_apply_10(v_h__3_1226_, v_size_1228_, v_k_1229_, v_v_1230_, v_l_1231_, v_size_1232_, v_k_1233_, v_v_1234_, v_l_1235_, v_r_1236_, v_x_1223_);
return v___x_1237_;
}
else
{
lean_object* v_size_1238_; lean_object* v_k_1239_; lean_object* v_v_1240_; lean_object* v_l_1241_; lean_object* v___x_1242_; 
lean_dec(v_h__3_1226_);
v_size_1238_ = lean_ctor_get(v_x_1222_, 0);
lean_inc(v_size_1238_);
v_k_1239_ = lean_ctor_get(v_x_1222_, 1);
lean_inc(v_k_1239_);
v_v_1240_ = lean_ctor_get(v_x_1222_, 2);
lean_inc(v_v_1240_);
v_l_1241_ = lean_ctor_get(v_x_1222_, 3);
lean_inc(v_l_1241_);
lean_dec_ref_known(v_x_1222_, 5);
v___x_1242_ = lean_apply_5(v_h__2_1225_, v_size_1238_, v_k_1239_, v_v_1240_, v_l_1241_, v_x_1223_);
return v___x_1242_;
}
}
else
{
lean_object* v___x_1243_; 
lean_dec(v_h__3_1226_);
lean_dec(v_h__2_1225_);
v___x_1243_ = lean_apply_1(v_h__1_1224_, v_x_1223_);
return v___x_1243_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntry_match__1_splitter___redArg(lean_object* v_x_1244_, lean_object* v_h__1_1245_, lean_object* v_h__2_1246_){
_start:
{
lean_object* v_r_1247_; 
v_r_1247_ = lean_ctor_get(v_x_1244_, 4);
if (lean_obj_tag(v_r_1247_) == 0)
{
lean_object* v_size_1248_; lean_object* v_k_1249_; lean_object* v_v_1250_; lean_object* v_l_1251_; lean_object* v_size_1252_; lean_object* v_k_1253_; lean_object* v_v_1254_; lean_object* v_l_1255_; lean_object* v_r_1256_; lean_object* v___x_1257_; 
lean_inc_ref(v_r_1247_);
lean_dec(v_h__1_1245_);
v_size_1248_ = lean_ctor_get(v_x_1244_, 0);
lean_inc(v_size_1248_);
v_k_1249_ = lean_ctor_get(v_x_1244_, 1);
lean_inc(v_k_1249_);
v_v_1250_ = lean_ctor_get(v_x_1244_, 2);
lean_inc(v_v_1250_);
v_l_1251_ = lean_ctor_get(v_x_1244_, 3);
lean_inc(v_l_1251_);
lean_dec(v_x_1244_);
v_size_1252_ = lean_ctor_get(v_r_1247_, 0);
lean_inc(v_size_1252_);
v_k_1253_ = lean_ctor_get(v_r_1247_, 1);
lean_inc(v_k_1253_);
v_v_1254_ = lean_ctor_get(v_r_1247_, 2);
lean_inc(v_v_1254_);
v_l_1255_ = lean_ctor_get(v_r_1247_, 3);
lean_inc(v_l_1255_);
v_r_1256_ = lean_ctor_get(v_r_1247_, 4);
lean_inc(v_r_1256_);
lean_dec_ref_known(v_r_1247_, 5);
v___x_1257_ = lean_apply_10(v_h__2_1246_, v_size_1248_, v_k_1249_, v_v_1250_, v_l_1251_, v_size_1252_, v_k_1253_, v_v_1254_, v_l_1255_, v_r_1256_, lean_box(0));
return v___x_1257_;
}
else
{
lean_object* v_size_1258_; lean_object* v_k_1259_; lean_object* v_v_1260_; lean_object* v_l_1261_; lean_object* v___x_1262_; 
lean_dec(v_h__2_1246_);
v_size_1258_ = lean_ctor_get(v_x_1244_, 0);
lean_inc(v_size_1258_);
v_k_1259_ = lean_ctor_get(v_x_1244_, 1);
lean_inc(v_k_1259_);
v_v_1260_ = lean_ctor_get(v_x_1244_, 2);
lean_inc(v_v_1260_);
v_l_1261_ = lean_ctor_get(v_x_1244_, 3);
lean_inc(v_l_1261_);
lean_dec(v_x_1244_);
v___x_1262_ = lean_apply_5(v_h__1_1245_, v_size_1258_, v_k_1259_, v_v_1260_, v_l_1261_, lean_box(0));
return v___x_1262_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxEntry_match__1_splitter(lean_object* v_00_u03b1_1263_, lean_object* v_00_u03b2_1264_, lean_object* v_motive_1265_, lean_object* v_x_1266_, lean_object* v_x_1267_, lean_object* v_h__1_1268_, lean_object* v_h__2_1269_){
_start:
{
lean_object* v_r_1270_; 
v_r_1270_ = lean_ctor_get(v_x_1266_, 4);
if (lean_obj_tag(v_r_1270_) == 0)
{
lean_object* v_size_1271_; lean_object* v_k_1272_; lean_object* v_v_1273_; lean_object* v_l_1274_; lean_object* v_size_1275_; lean_object* v_k_1276_; lean_object* v_v_1277_; lean_object* v_l_1278_; lean_object* v_r_1279_; lean_object* v___x_1280_; 
lean_inc_ref(v_r_1270_);
lean_dec(v_h__1_1268_);
v_size_1271_ = lean_ctor_get(v_x_1266_, 0);
lean_inc(v_size_1271_);
v_k_1272_ = lean_ctor_get(v_x_1266_, 1);
lean_inc(v_k_1272_);
v_v_1273_ = lean_ctor_get(v_x_1266_, 2);
lean_inc(v_v_1273_);
v_l_1274_ = lean_ctor_get(v_x_1266_, 3);
lean_inc(v_l_1274_);
lean_dec(v_x_1266_);
v_size_1275_ = lean_ctor_get(v_r_1270_, 0);
lean_inc(v_size_1275_);
v_k_1276_ = lean_ctor_get(v_r_1270_, 1);
lean_inc(v_k_1276_);
v_v_1277_ = lean_ctor_get(v_r_1270_, 2);
lean_inc(v_v_1277_);
v_l_1278_ = lean_ctor_get(v_r_1270_, 3);
lean_inc(v_l_1278_);
v_r_1279_ = lean_ctor_get(v_r_1270_, 4);
lean_inc(v_r_1279_);
lean_dec_ref_known(v_r_1270_, 5);
v___x_1280_ = lean_apply_10(v_h__2_1269_, v_size_1271_, v_k_1272_, v_v_1273_, v_l_1274_, v_size_1275_, v_k_1276_, v_v_1277_, v_l_1278_, v_r_1279_, lean_box(0));
return v___x_1280_;
}
else
{
lean_object* v_size_1281_; lean_object* v_k_1282_; lean_object* v_v_1283_; lean_object* v_l_1284_; lean_object* v___x_1285_; 
lean_dec(v_h__2_1269_);
v_size_1281_ = lean_ctor_get(v_x_1266_, 0);
lean_inc(v_size_1281_);
v_k_1282_ = lean_ctor_get(v_x_1266_, 1);
lean_inc(v_k_1282_);
v_v_1283_ = lean_ctor_get(v_x_1266_, 2);
lean_inc(v_v_1283_);
v_l_1284_ = lean_ctor_get(v_x_1266_, 3);
lean_inc(v_l_1284_);
lean_dec(v_x_1266_);
v___x_1285_ = lean_apply_5(v_h__1_1268_, v_size_1281_, v_k_1282_, v_v_1283_, v_l_1284_, lean_box(0));
return v___x_1285_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minKeyD_match__1_splitter___redArg(lean_object* v_x_1286_, lean_object* v_x_1287_, lean_object* v_h__1_1288_, lean_object* v_h__2_1289_, lean_object* v_h__3_1290_){
_start:
{
if (lean_obj_tag(v_x_1286_) == 0)
{
lean_object* v_l_1291_; 
lean_dec(v_h__1_1288_);
v_l_1291_ = lean_ctor_get(v_x_1286_, 3);
if (lean_obj_tag(v_l_1291_) == 0)
{
lean_object* v_size_1292_; lean_object* v_k_1293_; lean_object* v_v_1294_; lean_object* v_r_1295_; lean_object* v_size_1296_; lean_object* v_k_1297_; lean_object* v_v_1298_; lean_object* v_l_1299_; lean_object* v_r_1300_; lean_object* v___x_1301_; 
lean_inc_ref(v_l_1291_);
lean_dec(v_h__2_1289_);
v_size_1292_ = lean_ctor_get(v_x_1286_, 0);
lean_inc(v_size_1292_);
v_k_1293_ = lean_ctor_get(v_x_1286_, 1);
lean_inc(v_k_1293_);
v_v_1294_ = lean_ctor_get(v_x_1286_, 2);
lean_inc(v_v_1294_);
v_r_1295_ = lean_ctor_get(v_x_1286_, 4);
lean_inc(v_r_1295_);
lean_dec_ref_known(v_x_1286_, 5);
v_size_1296_ = lean_ctor_get(v_l_1291_, 0);
lean_inc(v_size_1296_);
v_k_1297_ = lean_ctor_get(v_l_1291_, 1);
lean_inc(v_k_1297_);
v_v_1298_ = lean_ctor_get(v_l_1291_, 2);
lean_inc(v_v_1298_);
v_l_1299_ = lean_ctor_get(v_l_1291_, 3);
lean_inc(v_l_1299_);
v_r_1300_ = lean_ctor_get(v_l_1291_, 4);
lean_inc(v_r_1300_);
lean_dec_ref_known(v_l_1291_, 5);
v___x_1301_ = lean_apply_10(v_h__3_1290_, v_size_1292_, v_k_1293_, v_v_1294_, v_size_1296_, v_k_1297_, v_v_1298_, v_l_1299_, v_r_1300_, v_r_1295_, v_x_1287_);
return v___x_1301_;
}
else
{
lean_object* v_size_1302_; lean_object* v_k_1303_; lean_object* v_v_1304_; lean_object* v_r_1305_; lean_object* v___x_1306_; 
lean_dec(v_h__3_1290_);
v_size_1302_ = lean_ctor_get(v_x_1286_, 0);
lean_inc(v_size_1302_);
v_k_1303_ = lean_ctor_get(v_x_1286_, 1);
lean_inc(v_k_1303_);
v_v_1304_ = lean_ctor_get(v_x_1286_, 2);
lean_inc(v_v_1304_);
v_r_1305_ = lean_ctor_get(v_x_1286_, 4);
lean_inc(v_r_1305_);
lean_dec_ref_known(v_x_1286_, 5);
v___x_1306_ = lean_apply_5(v_h__2_1289_, v_size_1302_, v_k_1303_, v_v_1304_, v_r_1305_, v_x_1287_);
return v___x_1306_;
}
}
else
{
lean_object* v___x_1307_; 
lean_dec(v_h__3_1290_);
lean_dec(v_h__2_1289_);
v___x_1307_ = lean_apply_1(v_h__1_1288_, v_x_1287_);
return v___x_1307_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minKeyD_match__1_splitter(lean_object* v_00_u03b1_1308_, lean_object* v_00_u03b2_1309_, lean_object* v_motive_1310_, lean_object* v_x_1311_, lean_object* v_x_1312_, lean_object* v_h__1_1313_, lean_object* v_h__2_1314_, lean_object* v_h__3_1315_){
_start:
{
if (lean_obj_tag(v_x_1311_) == 0)
{
lean_object* v_l_1316_; 
lean_dec(v_h__1_1313_);
v_l_1316_ = lean_ctor_get(v_x_1311_, 3);
if (lean_obj_tag(v_l_1316_) == 0)
{
lean_object* v_size_1317_; lean_object* v_k_1318_; lean_object* v_v_1319_; lean_object* v_r_1320_; lean_object* v_size_1321_; lean_object* v_k_1322_; lean_object* v_v_1323_; lean_object* v_l_1324_; lean_object* v_r_1325_; lean_object* v___x_1326_; 
lean_inc_ref(v_l_1316_);
lean_dec(v_h__2_1314_);
v_size_1317_ = lean_ctor_get(v_x_1311_, 0);
lean_inc(v_size_1317_);
v_k_1318_ = lean_ctor_get(v_x_1311_, 1);
lean_inc(v_k_1318_);
v_v_1319_ = lean_ctor_get(v_x_1311_, 2);
lean_inc(v_v_1319_);
v_r_1320_ = lean_ctor_get(v_x_1311_, 4);
lean_inc(v_r_1320_);
lean_dec_ref_known(v_x_1311_, 5);
v_size_1321_ = lean_ctor_get(v_l_1316_, 0);
lean_inc(v_size_1321_);
v_k_1322_ = lean_ctor_get(v_l_1316_, 1);
lean_inc(v_k_1322_);
v_v_1323_ = lean_ctor_get(v_l_1316_, 2);
lean_inc(v_v_1323_);
v_l_1324_ = lean_ctor_get(v_l_1316_, 3);
lean_inc(v_l_1324_);
v_r_1325_ = lean_ctor_get(v_l_1316_, 4);
lean_inc(v_r_1325_);
lean_dec_ref_known(v_l_1316_, 5);
v___x_1326_ = lean_apply_10(v_h__3_1315_, v_size_1317_, v_k_1318_, v_v_1319_, v_size_1321_, v_k_1322_, v_v_1323_, v_l_1324_, v_r_1325_, v_r_1320_, v_x_1312_);
return v___x_1326_;
}
else
{
lean_object* v_size_1327_; lean_object* v_k_1328_; lean_object* v_v_1329_; lean_object* v_r_1330_; lean_object* v___x_1331_; 
lean_dec(v_h__3_1315_);
v_size_1327_ = lean_ctor_get(v_x_1311_, 0);
lean_inc(v_size_1327_);
v_k_1328_ = lean_ctor_get(v_x_1311_, 1);
lean_inc(v_k_1328_);
v_v_1329_ = lean_ctor_get(v_x_1311_, 2);
lean_inc(v_v_1329_);
v_r_1330_ = lean_ctor_get(v_x_1311_, 4);
lean_inc(v_r_1330_);
lean_dec_ref_known(v_x_1311_, 5);
v___x_1331_ = lean_apply_5(v_h__2_1314_, v_size_1327_, v_k_1328_, v_v_1329_, v_r_1330_, v_x_1312_);
return v___x_1331_;
}
}
else
{
lean_object* v___x_1332_; 
lean_dec(v_h__3_1315_);
lean_dec(v_h__2_1314_);
v___x_1332_ = lean_apply_1(v_h__1_1313_, v_x_1312_);
return v___x_1332_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxKeyD_match__1_splitter___redArg(lean_object* v_x_1333_, lean_object* v_x_1334_, lean_object* v_h__1_1335_, lean_object* v_h__2_1336_, lean_object* v_h__3_1337_){
_start:
{
if (lean_obj_tag(v_x_1333_) == 0)
{
lean_object* v_r_1338_; 
lean_dec(v_h__1_1335_);
v_r_1338_ = lean_ctor_get(v_x_1333_, 4);
if (lean_obj_tag(v_r_1338_) == 0)
{
lean_object* v_size_1339_; lean_object* v_k_1340_; lean_object* v_v_1341_; lean_object* v_l_1342_; lean_object* v_size_1343_; lean_object* v_k_1344_; lean_object* v_v_1345_; lean_object* v_l_1346_; lean_object* v_r_1347_; lean_object* v___x_1348_; 
lean_inc_ref(v_r_1338_);
lean_dec(v_h__2_1336_);
v_size_1339_ = lean_ctor_get(v_x_1333_, 0);
lean_inc(v_size_1339_);
v_k_1340_ = lean_ctor_get(v_x_1333_, 1);
lean_inc(v_k_1340_);
v_v_1341_ = lean_ctor_get(v_x_1333_, 2);
lean_inc(v_v_1341_);
v_l_1342_ = lean_ctor_get(v_x_1333_, 3);
lean_inc(v_l_1342_);
lean_dec_ref_known(v_x_1333_, 5);
v_size_1343_ = lean_ctor_get(v_r_1338_, 0);
lean_inc(v_size_1343_);
v_k_1344_ = lean_ctor_get(v_r_1338_, 1);
lean_inc(v_k_1344_);
v_v_1345_ = lean_ctor_get(v_r_1338_, 2);
lean_inc(v_v_1345_);
v_l_1346_ = lean_ctor_get(v_r_1338_, 3);
lean_inc(v_l_1346_);
v_r_1347_ = lean_ctor_get(v_r_1338_, 4);
lean_inc(v_r_1347_);
lean_dec_ref_known(v_r_1338_, 5);
v___x_1348_ = lean_apply_10(v_h__3_1337_, v_size_1339_, v_k_1340_, v_v_1341_, v_l_1342_, v_size_1343_, v_k_1344_, v_v_1345_, v_l_1346_, v_r_1347_, v_x_1334_);
return v___x_1348_;
}
else
{
lean_object* v_size_1349_; lean_object* v_k_1350_; lean_object* v_v_1351_; lean_object* v_l_1352_; lean_object* v___x_1353_; 
lean_dec(v_h__3_1337_);
v_size_1349_ = lean_ctor_get(v_x_1333_, 0);
lean_inc(v_size_1349_);
v_k_1350_ = lean_ctor_get(v_x_1333_, 1);
lean_inc(v_k_1350_);
v_v_1351_ = lean_ctor_get(v_x_1333_, 2);
lean_inc(v_v_1351_);
v_l_1352_ = lean_ctor_get(v_x_1333_, 3);
lean_inc(v_l_1352_);
lean_dec_ref_known(v_x_1333_, 5);
v___x_1353_ = lean_apply_5(v_h__2_1336_, v_size_1349_, v_k_1350_, v_v_1351_, v_l_1352_, v_x_1334_);
return v___x_1353_;
}
}
else
{
lean_object* v___x_1354_; 
lean_dec(v_h__3_1337_);
lean_dec(v_h__2_1336_);
v___x_1354_ = lean_apply_1(v_h__1_1335_, v_x_1334_);
return v___x_1354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxKeyD_match__1_splitter(lean_object* v_00_u03b1_1355_, lean_object* v_00_u03b2_1356_, lean_object* v_motive_1357_, lean_object* v_x_1358_, lean_object* v_x_1359_, lean_object* v_h__1_1360_, lean_object* v_h__2_1361_, lean_object* v_h__3_1362_){
_start:
{
if (lean_obj_tag(v_x_1358_) == 0)
{
lean_object* v_r_1363_; 
lean_dec(v_h__1_1360_);
v_r_1363_ = lean_ctor_get(v_x_1358_, 4);
if (lean_obj_tag(v_r_1363_) == 0)
{
lean_object* v_size_1364_; lean_object* v_k_1365_; lean_object* v_v_1366_; lean_object* v_l_1367_; lean_object* v_size_1368_; lean_object* v_k_1369_; lean_object* v_v_1370_; lean_object* v_l_1371_; lean_object* v_r_1372_; lean_object* v___x_1373_; 
lean_inc_ref(v_r_1363_);
lean_dec(v_h__2_1361_);
v_size_1364_ = lean_ctor_get(v_x_1358_, 0);
lean_inc(v_size_1364_);
v_k_1365_ = lean_ctor_get(v_x_1358_, 1);
lean_inc(v_k_1365_);
v_v_1366_ = lean_ctor_get(v_x_1358_, 2);
lean_inc(v_v_1366_);
v_l_1367_ = lean_ctor_get(v_x_1358_, 3);
lean_inc(v_l_1367_);
lean_dec_ref_known(v_x_1358_, 5);
v_size_1368_ = lean_ctor_get(v_r_1363_, 0);
lean_inc(v_size_1368_);
v_k_1369_ = lean_ctor_get(v_r_1363_, 1);
lean_inc(v_k_1369_);
v_v_1370_ = lean_ctor_get(v_r_1363_, 2);
lean_inc(v_v_1370_);
v_l_1371_ = lean_ctor_get(v_r_1363_, 3);
lean_inc(v_l_1371_);
v_r_1372_ = lean_ctor_get(v_r_1363_, 4);
lean_inc(v_r_1372_);
lean_dec_ref_known(v_r_1363_, 5);
v___x_1373_ = lean_apply_10(v_h__3_1362_, v_size_1364_, v_k_1365_, v_v_1366_, v_l_1367_, v_size_1368_, v_k_1369_, v_v_1370_, v_l_1371_, v_r_1372_, v_x_1359_);
return v___x_1373_;
}
else
{
lean_object* v_size_1374_; lean_object* v_k_1375_; lean_object* v_v_1376_; lean_object* v_l_1377_; lean_object* v___x_1378_; 
lean_dec(v_h__3_1362_);
v_size_1374_ = lean_ctor_get(v_x_1358_, 0);
lean_inc(v_size_1374_);
v_k_1375_ = lean_ctor_get(v_x_1358_, 1);
lean_inc(v_k_1375_);
v_v_1376_ = lean_ctor_get(v_x_1358_, 2);
lean_inc(v_v_1376_);
v_l_1377_ = lean_ctor_get(v_x_1358_, 3);
lean_inc(v_l_1377_);
lean_dec_ref_known(v_x_1358_, 5);
v___x_1378_ = lean_apply_5(v_h__2_1361_, v_size_1374_, v_k_1375_, v_v_1376_, v_l_1377_, v_x_1359_);
return v___x_1378_;
}
}
else
{
lean_object* v___x_1379_; 
lean_dec(v_h__3_1362_);
lean_dec(v_h__2_1361_);
v___x_1379_ = lean_apply_1(v_h__1_1360_, v_x_1359_);
return v___x_1379_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntry_x3f_match__1_splitter___redArg(lean_object* v_x_1380_, lean_object* v_h__1_1381_, lean_object* v_h__2_1382_, lean_object* v_h__3_1383_){
_start:
{
if (lean_obj_tag(v_x_1380_) == 0)
{
lean_object* v_l_1384_; 
lean_dec(v_h__1_1381_);
v_l_1384_ = lean_ctor_get(v_x_1380_, 3);
if (lean_obj_tag(v_l_1384_) == 0)
{
lean_object* v_size_1385_; lean_object* v_k_1386_; lean_object* v_v_1387_; lean_object* v_r_1388_; lean_object* v_size_1389_; lean_object* v_k_1390_; lean_object* v_v_1391_; lean_object* v_l_1392_; lean_object* v_r_1393_; lean_object* v___x_1394_; 
lean_inc_ref(v_l_1384_);
lean_dec(v_h__2_1382_);
v_size_1385_ = lean_ctor_get(v_x_1380_, 0);
lean_inc(v_size_1385_);
v_k_1386_ = lean_ctor_get(v_x_1380_, 1);
lean_inc(v_k_1386_);
v_v_1387_ = lean_ctor_get(v_x_1380_, 2);
lean_inc(v_v_1387_);
v_r_1388_ = lean_ctor_get(v_x_1380_, 4);
lean_inc(v_r_1388_);
lean_dec_ref_known(v_x_1380_, 5);
v_size_1389_ = lean_ctor_get(v_l_1384_, 0);
lean_inc(v_size_1389_);
v_k_1390_ = lean_ctor_get(v_l_1384_, 1);
lean_inc(v_k_1390_);
v_v_1391_ = lean_ctor_get(v_l_1384_, 2);
lean_inc(v_v_1391_);
v_l_1392_ = lean_ctor_get(v_l_1384_, 3);
lean_inc(v_l_1392_);
v_r_1393_ = lean_ctor_get(v_l_1384_, 4);
lean_inc(v_r_1393_);
lean_dec_ref_known(v_l_1384_, 5);
v___x_1394_ = lean_apply_9(v_h__3_1383_, v_size_1385_, v_k_1386_, v_v_1387_, v_size_1389_, v_k_1390_, v_v_1391_, v_l_1392_, v_r_1393_, v_r_1388_);
return v___x_1394_;
}
else
{
lean_object* v_size_1395_; lean_object* v_k_1396_; lean_object* v_v_1397_; lean_object* v_r_1398_; lean_object* v___x_1399_; 
lean_dec(v_h__3_1383_);
v_size_1395_ = lean_ctor_get(v_x_1380_, 0);
lean_inc(v_size_1395_);
v_k_1396_ = lean_ctor_get(v_x_1380_, 1);
lean_inc(v_k_1396_);
v_v_1397_ = lean_ctor_get(v_x_1380_, 2);
lean_inc(v_v_1397_);
v_r_1398_ = lean_ctor_get(v_x_1380_, 4);
lean_inc(v_r_1398_);
lean_dec_ref_known(v_x_1380_, 5);
v___x_1399_ = lean_apply_4(v_h__2_1382_, v_size_1395_, v_k_1396_, v_v_1397_, v_r_1398_);
return v___x_1399_;
}
}
else
{
lean_object* v___x_1400_; lean_object* v___x_1401_; 
lean_dec(v_h__3_1383_);
lean_dec(v_h__2_1382_);
v___x_1400_ = lean_box(0);
v___x_1401_ = lean_apply_1(v_h__1_1381_, v___x_1400_);
return v___x_1401_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntry_x3f_match__1_splitter(lean_object* v_00_u03b1_1402_, lean_object* v_00_u03b2_1403_, lean_object* v_motive_1404_, lean_object* v_x_1405_, lean_object* v_h__1_1406_, lean_object* v_h__2_1407_, lean_object* v_h__3_1408_){
_start:
{
if (lean_obj_tag(v_x_1405_) == 0)
{
lean_object* v_l_1409_; 
lean_dec(v_h__1_1406_);
v_l_1409_ = lean_ctor_get(v_x_1405_, 3);
if (lean_obj_tag(v_l_1409_) == 0)
{
lean_object* v_size_1410_; lean_object* v_k_1411_; lean_object* v_v_1412_; lean_object* v_r_1413_; lean_object* v_size_1414_; lean_object* v_k_1415_; lean_object* v_v_1416_; lean_object* v_l_1417_; lean_object* v_r_1418_; lean_object* v___x_1419_; 
lean_inc_ref(v_l_1409_);
lean_dec(v_h__2_1407_);
v_size_1410_ = lean_ctor_get(v_x_1405_, 0);
lean_inc(v_size_1410_);
v_k_1411_ = lean_ctor_get(v_x_1405_, 1);
lean_inc(v_k_1411_);
v_v_1412_ = lean_ctor_get(v_x_1405_, 2);
lean_inc(v_v_1412_);
v_r_1413_ = lean_ctor_get(v_x_1405_, 4);
lean_inc(v_r_1413_);
lean_dec_ref_known(v_x_1405_, 5);
v_size_1414_ = lean_ctor_get(v_l_1409_, 0);
lean_inc(v_size_1414_);
v_k_1415_ = lean_ctor_get(v_l_1409_, 1);
lean_inc(v_k_1415_);
v_v_1416_ = lean_ctor_get(v_l_1409_, 2);
lean_inc(v_v_1416_);
v_l_1417_ = lean_ctor_get(v_l_1409_, 3);
lean_inc(v_l_1417_);
v_r_1418_ = lean_ctor_get(v_l_1409_, 4);
lean_inc(v_r_1418_);
lean_dec_ref_known(v_l_1409_, 5);
v___x_1419_ = lean_apply_9(v_h__3_1408_, v_size_1410_, v_k_1411_, v_v_1412_, v_size_1414_, v_k_1415_, v_v_1416_, v_l_1417_, v_r_1418_, v_r_1413_);
return v___x_1419_;
}
else
{
lean_object* v_size_1420_; lean_object* v_k_1421_; lean_object* v_v_1422_; lean_object* v_r_1423_; lean_object* v___x_1424_; 
lean_dec(v_h__3_1408_);
v_size_1420_ = lean_ctor_get(v_x_1405_, 0);
lean_inc(v_size_1420_);
v_k_1421_ = lean_ctor_get(v_x_1405_, 1);
lean_inc(v_k_1421_);
v_v_1422_ = lean_ctor_get(v_x_1405_, 2);
lean_inc(v_v_1422_);
v_r_1423_ = lean_ctor_get(v_x_1405_, 4);
lean_inc(v_r_1423_);
lean_dec_ref_known(v_x_1405_, 5);
v___x_1424_ = lean_apply_4(v_h__2_1407_, v_size_1420_, v_k_1421_, v_v_1422_, v_r_1423_);
return v___x_1424_;
}
}
else
{
lean_object* v___x_1425_; lean_object* v___x_1426_; 
lean_dec(v_h__3_1408_);
lean_dec(v_h__2_1407_);
v___x_1425_ = lean_box(0);
v___x_1426_ = lean_apply_1(v_h__1_1406_, v___x_1425_);
return v___x_1426_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntryD_match__1_splitter___redArg(lean_object* v_x_1427_, lean_object* v_x_1428_, lean_object* v_h__1_1429_, lean_object* v_h__2_1430_, lean_object* v_h__3_1431_){
_start:
{
if (lean_obj_tag(v_x_1427_) == 0)
{
lean_object* v_l_1432_; 
lean_dec(v_h__1_1429_);
v_l_1432_ = lean_ctor_get(v_x_1427_, 3);
if (lean_obj_tag(v_l_1432_) == 0)
{
lean_object* v_size_1433_; lean_object* v_k_1434_; lean_object* v_v_1435_; lean_object* v_r_1436_; lean_object* v_size_1437_; lean_object* v_k_1438_; lean_object* v_v_1439_; lean_object* v_l_1440_; lean_object* v_r_1441_; lean_object* v___x_1442_; 
lean_inc_ref(v_l_1432_);
lean_dec(v_h__2_1430_);
v_size_1433_ = lean_ctor_get(v_x_1427_, 0);
lean_inc(v_size_1433_);
v_k_1434_ = lean_ctor_get(v_x_1427_, 1);
lean_inc(v_k_1434_);
v_v_1435_ = lean_ctor_get(v_x_1427_, 2);
lean_inc(v_v_1435_);
v_r_1436_ = lean_ctor_get(v_x_1427_, 4);
lean_inc(v_r_1436_);
lean_dec_ref_known(v_x_1427_, 5);
v_size_1437_ = lean_ctor_get(v_l_1432_, 0);
lean_inc(v_size_1437_);
v_k_1438_ = lean_ctor_get(v_l_1432_, 1);
lean_inc(v_k_1438_);
v_v_1439_ = lean_ctor_get(v_l_1432_, 2);
lean_inc(v_v_1439_);
v_l_1440_ = lean_ctor_get(v_l_1432_, 3);
lean_inc(v_l_1440_);
v_r_1441_ = lean_ctor_get(v_l_1432_, 4);
lean_inc(v_r_1441_);
lean_dec_ref_known(v_l_1432_, 5);
v___x_1442_ = lean_apply_10(v_h__3_1431_, v_size_1433_, v_k_1434_, v_v_1435_, v_size_1437_, v_k_1438_, v_v_1439_, v_l_1440_, v_r_1441_, v_r_1436_, v_x_1428_);
return v___x_1442_;
}
else
{
lean_object* v_size_1443_; lean_object* v_k_1444_; lean_object* v_v_1445_; lean_object* v_r_1446_; lean_object* v___x_1447_; 
lean_dec(v_h__3_1431_);
v_size_1443_ = lean_ctor_get(v_x_1427_, 0);
lean_inc(v_size_1443_);
v_k_1444_ = lean_ctor_get(v_x_1427_, 1);
lean_inc(v_k_1444_);
v_v_1445_ = lean_ctor_get(v_x_1427_, 2);
lean_inc(v_v_1445_);
v_r_1446_ = lean_ctor_get(v_x_1427_, 4);
lean_inc(v_r_1446_);
lean_dec_ref_known(v_x_1427_, 5);
v___x_1447_ = lean_apply_5(v_h__2_1430_, v_size_1443_, v_k_1444_, v_v_1445_, v_r_1446_, v_x_1428_);
return v___x_1447_;
}
}
else
{
lean_object* v___x_1448_; 
lean_dec(v_h__3_1431_);
lean_dec(v_h__2_1430_);
v___x_1448_ = lean_apply_1(v_h__1_1429_, v_x_1428_);
return v___x_1448_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntryD_match__1_splitter(lean_object* v_00_u03b1_1449_, lean_object* v_00_u03b2_1450_, lean_object* v_motive_1451_, lean_object* v_x_1452_, lean_object* v_x_1453_, lean_object* v_h__1_1454_, lean_object* v_h__2_1455_, lean_object* v_h__3_1456_){
_start:
{
if (lean_obj_tag(v_x_1452_) == 0)
{
lean_object* v_l_1457_; 
lean_dec(v_h__1_1454_);
v_l_1457_ = lean_ctor_get(v_x_1452_, 3);
if (lean_obj_tag(v_l_1457_) == 0)
{
lean_object* v_size_1458_; lean_object* v_k_1459_; lean_object* v_v_1460_; lean_object* v_r_1461_; lean_object* v_size_1462_; lean_object* v_k_1463_; lean_object* v_v_1464_; lean_object* v_l_1465_; lean_object* v_r_1466_; lean_object* v___x_1467_; 
lean_inc_ref(v_l_1457_);
lean_dec(v_h__2_1455_);
v_size_1458_ = lean_ctor_get(v_x_1452_, 0);
lean_inc(v_size_1458_);
v_k_1459_ = lean_ctor_get(v_x_1452_, 1);
lean_inc(v_k_1459_);
v_v_1460_ = lean_ctor_get(v_x_1452_, 2);
lean_inc(v_v_1460_);
v_r_1461_ = lean_ctor_get(v_x_1452_, 4);
lean_inc(v_r_1461_);
lean_dec_ref_known(v_x_1452_, 5);
v_size_1462_ = lean_ctor_get(v_l_1457_, 0);
lean_inc(v_size_1462_);
v_k_1463_ = lean_ctor_get(v_l_1457_, 1);
lean_inc(v_k_1463_);
v_v_1464_ = lean_ctor_get(v_l_1457_, 2);
lean_inc(v_v_1464_);
v_l_1465_ = lean_ctor_get(v_l_1457_, 3);
lean_inc(v_l_1465_);
v_r_1466_ = lean_ctor_get(v_l_1457_, 4);
lean_inc(v_r_1466_);
lean_dec_ref_known(v_l_1457_, 5);
v___x_1467_ = lean_apply_10(v_h__3_1456_, v_size_1458_, v_k_1459_, v_v_1460_, v_size_1462_, v_k_1463_, v_v_1464_, v_l_1465_, v_r_1466_, v_r_1461_, v_x_1453_);
return v___x_1467_;
}
else
{
lean_object* v_size_1468_; lean_object* v_k_1469_; lean_object* v_v_1470_; lean_object* v_r_1471_; lean_object* v___x_1472_; 
lean_dec(v_h__3_1456_);
v_size_1468_ = lean_ctor_get(v_x_1452_, 0);
lean_inc(v_size_1468_);
v_k_1469_ = lean_ctor_get(v_x_1452_, 1);
lean_inc(v_k_1469_);
v_v_1470_ = lean_ctor_get(v_x_1452_, 2);
lean_inc(v_v_1470_);
v_r_1471_ = lean_ctor_get(v_x_1452_, 4);
lean_inc(v_r_1471_);
lean_dec_ref_known(v_x_1452_, 5);
v___x_1472_ = lean_apply_5(v_h__2_1455_, v_size_1468_, v_k_1469_, v_v_1470_, v_r_1471_, v_x_1453_);
return v___x_1472_;
}
}
else
{
lean_object* v___x_1473_; 
lean_dec(v_h__3_1456_);
lean_dec(v_h__2_1455_);
v___x_1473_ = lean_apply_1(v_h__1_1454_, v_x_1453_);
return v___x_1473_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntry_match__1_splitter___redArg(lean_object* v_x_1474_, lean_object* v_h__1_1475_, lean_object* v_h__2_1476_){
_start:
{
lean_object* v_l_1477_; 
v_l_1477_ = lean_ctor_get(v_x_1474_, 3);
if (lean_obj_tag(v_l_1477_) == 0)
{
lean_object* v_size_1478_; lean_object* v_k_1479_; lean_object* v_v_1480_; lean_object* v_r_1481_; lean_object* v_size_1482_; lean_object* v_k_1483_; lean_object* v_v_1484_; lean_object* v_l_1485_; lean_object* v_r_1486_; lean_object* v___x_1487_; 
lean_inc_ref(v_l_1477_);
lean_dec(v_h__1_1475_);
v_size_1478_ = lean_ctor_get(v_x_1474_, 0);
lean_inc(v_size_1478_);
v_k_1479_ = lean_ctor_get(v_x_1474_, 1);
lean_inc(v_k_1479_);
v_v_1480_ = lean_ctor_get(v_x_1474_, 2);
lean_inc(v_v_1480_);
v_r_1481_ = lean_ctor_get(v_x_1474_, 4);
lean_inc(v_r_1481_);
lean_dec(v_x_1474_);
v_size_1482_ = lean_ctor_get(v_l_1477_, 0);
lean_inc(v_size_1482_);
v_k_1483_ = lean_ctor_get(v_l_1477_, 1);
lean_inc(v_k_1483_);
v_v_1484_ = lean_ctor_get(v_l_1477_, 2);
lean_inc(v_v_1484_);
v_l_1485_ = lean_ctor_get(v_l_1477_, 3);
lean_inc(v_l_1485_);
v_r_1486_ = lean_ctor_get(v_l_1477_, 4);
lean_inc(v_r_1486_);
lean_dec_ref_known(v_l_1477_, 5);
v___x_1487_ = lean_apply_10(v_h__2_1476_, v_size_1478_, v_k_1479_, v_v_1480_, v_size_1482_, v_k_1483_, v_v_1484_, v_l_1485_, v_r_1486_, v_r_1481_, lean_box(0));
return v___x_1487_;
}
else
{
lean_object* v_size_1488_; lean_object* v_k_1489_; lean_object* v_v_1490_; lean_object* v_r_1491_; lean_object* v___x_1492_; 
lean_dec(v_h__2_1476_);
v_size_1488_ = lean_ctor_get(v_x_1474_, 0);
lean_inc(v_size_1488_);
v_k_1489_ = lean_ctor_get(v_x_1474_, 1);
lean_inc(v_k_1489_);
v_v_1490_ = lean_ctor_get(v_x_1474_, 2);
lean_inc(v_v_1490_);
v_r_1491_ = lean_ctor_get(v_x_1474_, 4);
lean_inc(v_r_1491_);
lean_dec(v_x_1474_);
v___x_1492_ = lean_apply_5(v_h__1_1475_, v_size_1488_, v_k_1489_, v_v_1490_, v_r_1491_, lean_box(0));
return v___x_1492_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_minEntry_match__1_splitter(lean_object* v_00_u03b1_1493_, lean_object* v_00_u03b2_1494_, lean_object* v_motive_1495_, lean_object* v_x_1496_, lean_object* v_x_1497_, lean_object* v_h__1_1498_, lean_object* v_h__2_1499_){
_start:
{
lean_object* v_l_1500_; 
v_l_1500_ = lean_ctor_get(v_x_1496_, 3);
if (lean_obj_tag(v_l_1500_) == 0)
{
lean_object* v_size_1501_; lean_object* v_k_1502_; lean_object* v_v_1503_; lean_object* v_r_1504_; lean_object* v_size_1505_; lean_object* v_k_1506_; lean_object* v_v_1507_; lean_object* v_l_1508_; lean_object* v_r_1509_; lean_object* v___x_1510_; 
lean_inc_ref(v_l_1500_);
lean_dec(v_h__1_1498_);
v_size_1501_ = lean_ctor_get(v_x_1496_, 0);
lean_inc(v_size_1501_);
v_k_1502_ = lean_ctor_get(v_x_1496_, 1);
lean_inc(v_k_1502_);
v_v_1503_ = lean_ctor_get(v_x_1496_, 2);
lean_inc(v_v_1503_);
v_r_1504_ = lean_ctor_get(v_x_1496_, 4);
lean_inc(v_r_1504_);
lean_dec(v_x_1496_);
v_size_1505_ = lean_ctor_get(v_l_1500_, 0);
lean_inc(v_size_1505_);
v_k_1506_ = lean_ctor_get(v_l_1500_, 1);
lean_inc(v_k_1506_);
v_v_1507_ = lean_ctor_get(v_l_1500_, 2);
lean_inc(v_v_1507_);
v_l_1508_ = lean_ctor_get(v_l_1500_, 3);
lean_inc(v_l_1508_);
v_r_1509_ = lean_ctor_get(v_l_1500_, 4);
lean_inc(v_r_1509_);
lean_dec_ref_known(v_l_1500_, 5);
v___x_1510_ = lean_apply_10(v_h__2_1499_, v_size_1501_, v_k_1502_, v_v_1503_, v_size_1505_, v_k_1506_, v_v_1507_, v_l_1508_, v_r_1509_, v_r_1504_, lean_box(0));
return v___x_1510_;
}
else
{
lean_object* v_size_1511_; lean_object* v_k_1512_; lean_object* v_v_1513_; lean_object* v_r_1514_; lean_object* v___x_1515_; 
lean_dec(v_h__2_1499_);
v_size_1511_ = lean_ctor_get(v_x_1496_, 0);
lean_inc(v_size_1511_);
v_k_1512_ = lean_ctor_get(v_x_1496_, 1);
lean_inc(v_k_1512_);
v_v_1513_ = lean_ctor_get(v_x_1496_, 2);
lean_inc(v_v_1513_);
v_r_1514_ = lean_ctor_get(v_x_1496_, 4);
lean_inc(v_r_1514_);
lean_dec(v_x_1496_);
v___x_1515_ = lean_apply_5(v_h__1_1498_, v_size_1511_, v_k_1512_, v_v_1513_, v_r_1514_, lean_box(0));
return v___x_1515_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f_match__1_splitter___redArg(lean_object* v_x_1516_, lean_object* v_h__1_1517_, lean_object* v_h__2_1518_, lean_object* v_h__3_1519_){
_start:
{
if (lean_obj_tag(v_x_1516_) == 0)
{
lean_object* v_r_1520_; 
lean_dec(v_h__1_1517_);
v_r_1520_ = lean_ctor_get(v_x_1516_, 4);
if (lean_obj_tag(v_r_1520_) == 0)
{
lean_object* v_size_1521_; lean_object* v_k_1522_; lean_object* v_v_1523_; lean_object* v_l_1524_; lean_object* v_size_1525_; lean_object* v_k_1526_; lean_object* v_v_1527_; lean_object* v_l_1528_; lean_object* v_r_1529_; lean_object* v___x_1530_; 
lean_inc_ref(v_r_1520_);
lean_dec(v_h__2_1518_);
v_size_1521_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_size_1521_);
v_k_1522_ = lean_ctor_get(v_x_1516_, 1);
lean_inc(v_k_1522_);
v_v_1523_ = lean_ctor_get(v_x_1516_, 2);
lean_inc(v_v_1523_);
v_l_1524_ = lean_ctor_get(v_x_1516_, 3);
lean_inc(v_l_1524_);
lean_dec_ref_known(v_x_1516_, 5);
v_size_1525_ = lean_ctor_get(v_r_1520_, 0);
lean_inc(v_size_1525_);
v_k_1526_ = lean_ctor_get(v_r_1520_, 1);
lean_inc(v_k_1526_);
v_v_1527_ = lean_ctor_get(v_r_1520_, 2);
lean_inc(v_v_1527_);
v_l_1528_ = lean_ctor_get(v_r_1520_, 3);
lean_inc(v_l_1528_);
v_r_1529_ = lean_ctor_get(v_r_1520_, 4);
lean_inc(v_r_1529_);
lean_dec_ref_known(v_r_1520_, 5);
v___x_1530_ = lean_apply_9(v_h__3_1519_, v_size_1521_, v_k_1522_, v_v_1523_, v_l_1524_, v_size_1525_, v_k_1526_, v_v_1527_, v_l_1528_, v_r_1529_);
return v___x_1530_;
}
else
{
lean_object* v_size_1531_; lean_object* v_k_1532_; lean_object* v_v_1533_; lean_object* v_l_1534_; lean_object* v___x_1535_; 
lean_dec(v_h__3_1519_);
v_size_1531_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_size_1531_);
v_k_1532_ = lean_ctor_get(v_x_1516_, 1);
lean_inc(v_k_1532_);
v_v_1533_ = lean_ctor_get(v_x_1516_, 2);
lean_inc(v_v_1533_);
v_l_1534_ = lean_ctor_get(v_x_1516_, 3);
lean_inc(v_l_1534_);
lean_dec_ref_known(v_x_1516_, 5);
v___x_1535_ = lean_apply_4(v_h__2_1518_, v_size_1531_, v_k_1532_, v_v_1533_, v_l_1534_);
return v___x_1535_;
}
}
else
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
v___x_1536_ = lean_box(0);
v___x_1537_ = lean_apply_1(v_h__1_1517_, v___x_1536_);
return v___x_1537_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f_match__1_splitter(lean_object* v_00_u03b1_1538_, lean_object* v_00_u03b2_1539_, lean_object* v_motive_1540_, lean_object* v_x_1541_, lean_object* v_h__1_1542_, lean_object* v_h__2_1543_, lean_object* v_h__3_1544_){
_start:
{
if (lean_obj_tag(v_x_1541_) == 0)
{
lean_object* v_r_1545_; 
lean_dec(v_h__1_1542_);
v_r_1545_ = lean_ctor_get(v_x_1541_, 4);
if (lean_obj_tag(v_r_1545_) == 0)
{
lean_object* v_size_1546_; lean_object* v_k_1547_; lean_object* v_v_1548_; lean_object* v_l_1549_; lean_object* v_size_1550_; lean_object* v_k_1551_; lean_object* v_v_1552_; lean_object* v_l_1553_; lean_object* v_r_1554_; lean_object* v___x_1555_; 
lean_inc_ref(v_r_1545_);
lean_dec(v_h__2_1543_);
v_size_1546_ = lean_ctor_get(v_x_1541_, 0);
lean_inc(v_size_1546_);
v_k_1547_ = lean_ctor_get(v_x_1541_, 1);
lean_inc(v_k_1547_);
v_v_1548_ = lean_ctor_get(v_x_1541_, 2);
lean_inc(v_v_1548_);
v_l_1549_ = lean_ctor_get(v_x_1541_, 3);
lean_inc(v_l_1549_);
lean_dec_ref_known(v_x_1541_, 5);
v_size_1550_ = lean_ctor_get(v_r_1545_, 0);
lean_inc(v_size_1550_);
v_k_1551_ = lean_ctor_get(v_r_1545_, 1);
lean_inc(v_k_1551_);
v_v_1552_ = lean_ctor_get(v_r_1545_, 2);
lean_inc(v_v_1552_);
v_l_1553_ = lean_ctor_get(v_r_1545_, 3);
lean_inc(v_l_1553_);
v_r_1554_ = lean_ctor_get(v_r_1545_, 4);
lean_inc(v_r_1554_);
lean_dec_ref_known(v_r_1545_, 5);
v___x_1555_ = lean_apply_9(v_h__3_1544_, v_size_1546_, v_k_1547_, v_v_1548_, v_l_1549_, v_size_1550_, v_k_1551_, v_v_1552_, v_l_1553_, v_r_1554_);
return v___x_1555_;
}
else
{
lean_object* v_size_1556_; lean_object* v_k_1557_; lean_object* v_v_1558_; lean_object* v_l_1559_; lean_object* v___x_1560_; 
lean_dec(v_h__3_1544_);
v_size_1556_ = lean_ctor_get(v_x_1541_, 0);
lean_inc(v_size_1556_);
v_k_1557_ = lean_ctor_get(v_x_1541_, 1);
lean_inc(v_k_1557_);
v_v_1558_ = lean_ctor_get(v_x_1541_, 2);
lean_inc(v_v_1558_);
v_l_1559_ = lean_ctor_get(v_x_1541_, 3);
lean_inc(v_l_1559_);
lean_dec_ref_known(v_x_1541_, 5);
v___x_1560_ = lean_apply_4(v_h__2_1543_, v_size_1556_, v_k_1557_, v_v_1558_, v_l_1559_);
return v___x_1560_;
}
}
else
{
lean_object* v___x_1561_; lean_object* v___x_1562_; 
lean_dec(v_h__3_1544_);
lean_dec(v_h__2_1543_);
v___x_1561_ = lean_box(0);
v___x_1562_ = lean_apply_1(v_h__1_1542_, v___x_1561_);
return v___x_1562_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntryD_match__1_splitter___redArg(lean_object* v_x_1563_, lean_object* v_x_1564_, lean_object* v_h__1_1565_, lean_object* v_h__2_1566_, lean_object* v_h__3_1567_){
_start:
{
if (lean_obj_tag(v_x_1563_) == 0)
{
lean_object* v_r_1568_; 
lean_dec(v_h__1_1565_);
v_r_1568_ = lean_ctor_get(v_x_1563_, 4);
if (lean_obj_tag(v_r_1568_) == 0)
{
lean_object* v_size_1569_; lean_object* v_k_1570_; lean_object* v_v_1571_; lean_object* v_l_1572_; lean_object* v_size_1573_; lean_object* v_k_1574_; lean_object* v_v_1575_; lean_object* v_l_1576_; lean_object* v_r_1577_; lean_object* v___x_1578_; 
lean_inc_ref(v_r_1568_);
lean_dec(v_h__2_1566_);
v_size_1569_ = lean_ctor_get(v_x_1563_, 0);
lean_inc(v_size_1569_);
v_k_1570_ = lean_ctor_get(v_x_1563_, 1);
lean_inc(v_k_1570_);
v_v_1571_ = lean_ctor_get(v_x_1563_, 2);
lean_inc(v_v_1571_);
v_l_1572_ = lean_ctor_get(v_x_1563_, 3);
lean_inc(v_l_1572_);
lean_dec_ref_known(v_x_1563_, 5);
v_size_1573_ = lean_ctor_get(v_r_1568_, 0);
lean_inc(v_size_1573_);
v_k_1574_ = lean_ctor_get(v_r_1568_, 1);
lean_inc(v_k_1574_);
v_v_1575_ = lean_ctor_get(v_r_1568_, 2);
lean_inc(v_v_1575_);
v_l_1576_ = lean_ctor_get(v_r_1568_, 3);
lean_inc(v_l_1576_);
v_r_1577_ = lean_ctor_get(v_r_1568_, 4);
lean_inc(v_r_1577_);
lean_dec_ref_known(v_r_1568_, 5);
v___x_1578_ = lean_apply_10(v_h__3_1567_, v_size_1569_, v_k_1570_, v_v_1571_, v_l_1572_, v_size_1573_, v_k_1574_, v_v_1575_, v_l_1576_, v_r_1577_, v_x_1564_);
return v___x_1578_;
}
else
{
lean_object* v_size_1579_; lean_object* v_k_1580_; lean_object* v_v_1581_; lean_object* v_l_1582_; lean_object* v___x_1583_; 
lean_dec(v_h__3_1567_);
v_size_1579_ = lean_ctor_get(v_x_1563_, 0);
lean_inc(v_size_1579_);
v_k_1580_ = lean_ctor_get(v_x_1563_, 1);
lean_inc(v_k_1580_);
v_v_1581_ = lean_ctor_get(v_x_1563_, 2);
lean_inc(v_v_1581_);
v_l_1582_ = lean_ctor_get(v_x_1563_, 3);
lean_inc(v_l_1582_);
lean_dec_ref_known(v_x_1563_, 5);
v___x_1583_ = lean_apply_5(v_h__2_1566_, v_size_1579_, v_k_1580_, v_v_1581_, v_l_1582_, v_x_1564_);
return v___x_1583_;
}
}
else
{
lean_object* v___x_1584_; 
lean_dec(v_h__3_1567_);
lean_dec(v_h__2_1566_);
v___x_1584_ = lean_apply_1(v_h__1_1565_, v_x_1564_);
return v___x_1584_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntryD_match__1_splitter(lean_object* v_00_u03b1_1585_, lean_object* v_00_u03b2_1586_, lean_object* v_motive_1587_, lean_object* v_x_1588_, lean_object* v_x_1589_, lean_object* v_h__1_1590_, lean_object* v_h__2_1591_, lean_object* v_h__3_1592_){
_start:
{
if (lean_obj_tag(v_x_1588_) == 0)
{
lean_object* v_r_1593_; 
lean_dec(v_h__1_1590_);
v_r_1593_ = lean_ctor_get(v_x_1588_, 4);
if (lean_obj_tag(v_r_1593_) == 0)
{
lean_object* v_size_1594_; lean_object* v_k_1595_; lean_object* v_v_1596_; lean_object* v_l_1597_; lean_object* v_size_1598_; lean_object* v_k_1599_; lean_object* v_v_1600_; lean_object* v_l_1601_; lean_object* v_r_1602_; lean_object* v___x_1603_; 
lean_inc_ref(v_r_1593_);
lean_dec(v_h__2_1591_);
v_size_1594_ = lean_ctor_get(v_x_1588_, 0);
lean_inc(v_size_1594_);
v_k_1595_ = lean_ctor_get(v_x_1588_, 1);
lean_inc(v_k_1595_);
v_v_1596_ = lean_ctor_get(v_x_1588_, 2);
lean_inc(v_v_1596_);
v_l_1597_ = lean_ctor_get(v_x_1588_, 3);
lean_inc(v_l_1597_);
lean_dec_ref_known(v_x_1588_, 5);
v_size_1598_ = lean_ctor_get(v_r_1593_, 0);
lean_inc(v_size_1598_);
v_k_1599_ = lean_ctor_get(v_r_1593_, 1);
lean_inc(v_k_1599_);
v_v_1600_ = lean_ctor_get(v_r_1593_, 2);
lean_inc(v_v_1600_);
v_l_1601_ = lean_ctor_get(v_r_1593_, 3);
lean_inc(v_l_1601_);
v_r_1602_ = lean_ctor_get(v_r_1593_, 4);
lean_inc(v_r_1602_);
lean_dec_ref_known(v_r_1593_, 5);
v___x_1603_ = lean_apply_10(v_h__3_1592_, v_size_1594_, v_k_1595_, v_v_1596_, v_l_1597_, v_size_1598_, v_k_1599_, v_v_1600_, v_l_1601_, v_r_1602_, v_x_1589_);
return v___x_1603_;
}
else
{
lean_object* v_size_1604_; lean_object* v_k_1605_; lean_object* v_v_1606_; lean_object* v_l_1607_; lean_object* v___x_1608_; 
lean_dec(v_h__3_1592_);
v_size_1604_ = lean_ctor_get(v_x_1588_, 0);
lean_inc(v_size_1604_);
v_k_1605_ = lean_ctor_get(v_x_1588_, 1);
lean_inc(v_k_1605_);
v_v_1606_ = lean_ctor_get(v_x_1588_, 2);
lean_inc(v_v_1606_);
v_l_1607_ = lean_ctor_get(v_x_1588_, 3);
lean_inc(v_l_1607_);
lean_dec_ref_known(v_x_1588_, 5);
v___x_1608_ = lean_apply_5(v_h__2_1591_, v_size_1604_, v_k_1605_, v_v_1606_, v_l_1607_, v_x_1589_);
return v___x_1608_;
}
}
else
{
lean_object* v___x_1609_; 
lean_dec(v_h__3_1592_);
lean_dec(v_h__2_1591_);
v___x_1609_ = lean_apply_1(v_h__1_1590_, v_x_1589_);
return v___x_1609_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntry_match__1_splitter___redArg(lean_object* v_x_1610_, lean_object* v_h__1_1611_, lean_object* v_h__2_1612_){
_start:
{
lean_object* v_r_1613_; 
v_r_1613_ = lean_ctor_get(v_x_1610_, 4);
if (lean_obj_tag(v_r_1613_) == 0)
{
lean_object* v_size_1614_; lean_object* v_k_1615_; lean_object* v_v_1616_; lean_object* v_l_1617_; lean_object* v_size_1618_; lean_object* v_k_1619_; lean_object* v_v_1620_; lean_object* v_l_1621_; lean_object* v_r_1622_; lean_object* v___x_1623_; 
lean_inc_ref(v_r_1613_);
lean_dec(v_h__1_1611_);
v_size_1614_ = lean_ctor_get(v_x_1610_, 0);
lean_inc(v_size_1614_);
v_k_1615_ = lean_ctor_get(v_x_1610_, 1);
lean_inc(v_k_1615_);
v_v_1616_ = lean_ctor_get(v_x_1610_, 2);
lean_inc(v_v_1616_);
v_l_1617_ = lean_ctor_get(v_x_1610_, 3);
lean_inc(v_l_1617_);
lean_dec(v_x_1610_);
v_size_1618_ = lean_ctor_get(v_r_1613_, 0);
lean_inc(v_size_1618_);
v_k_1619_ = lean_ctor_get(v_r_1613_, 1);
lean_inc(v_k_1619_);
v_v_1620_ = lean_ctor_get(v_r_1613_, 2);
lean_inc(v_v_1620_);
v_l_1621_ = lean_ctor_get(v_r_1613_, 3);
lean_inc(v_l_1621_);
v_r_1622_ = lean_ctor_get(v_r_1613_, 4);
lean_inc(v_r_1622_);
lean_dec_ref_known(v_r_1613_, 5);
v___x_1623_ = lean_apply_10(v_h__2_1612_, v_size_1614_, v_k_1615_, v_v_1616_, v_l_1617_, v_size_1618_, v_k_1619_, v_v_1620_, v_l_1621_, v_r_1622_, lean_box(0));
return v___x_1623_;
}
else
{
lean_object* v_size_1624_; lean_object* v_k_1625_; lean_object* v_v_1626_; lean_object* v_l_1627_; lean_object* v___x_1628_; 
lean_dec(v_h__2_1612_);
v_size_1624_ = lean_ctor_get(v_x_1610_, 0);
lean_inc(v_size_1624_);
v_k_1625_ = lean_ctor_get(v_x_1610_, 1);
lean_inc(v_k_1625_);
v_v_1626_ = lean_ctor_get(v_x_1610_, 2);
lean_inc(v_v_1626_);
v_l_1627_ = lean_ctor_get(v_x_1610_, 3);
lean_inc(v_l_1627_);
lean_dec(v_x_1610_);
v___x_1628_ = lean_apply_5(v_h__1_1611_, v_size_1624_, v_k_1625_, v_v_1626_, v_l_1627_, lean_box(0));
return v___x_1628_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_maxEntry_match__1_splitter(lean_object* v_00_u03b1_1629_, lean_object* v_00_u03b2_1630_, lean_object* v_motive_1631_, lean_object* v_x_1632_, lean_object* v_x_1633_, lean_object* v_h__1_1634_, lean_object* v_h__2_1635_){
_start:
{
lean_object* v_r_1636_; 
v_r_1636_ = lean_ctor_get(v_x_1632_, 4);
if (lean_obj_tag(v_r_1636_) == 0)
{
lean_object* v_size_1637_; lean_object* v_k_1638_; lean_object* v_v_1639_; lean_object* v_l_1640_; lean_object* v_size_1641_; lean_object* v_k_1642_; lean_object* v_v_1643_; lean_object* v_l_1644_; lean_object* v_r_1645_; lean_object* v___x_1646_; 
lean_inc_ref(v_r_1636_);
lean_dec(v_h__1_1634_);
v_size_1637_ = lean_ctor_get(v_x_1632_, 0);
lean_inc(v_size_1637_);
v_k_1638_ = lean_ctor_get(v_x_1632_, 1);
lean_inc(v_k_1638_);
v_v_1639_ = lean_ctor_get(v_x_1632_, 2);
lean_inc(v_v_1639_);
v_l_1640_ = lean_ctor_get(v_x_1632_, 3);
lean_inc(v_l_1640_);
lean_dec(v_x_1632_);
v_size_1641_ = lean_ctor_get(v_r_1636_, 0);
lean_inc(v_size_1641_);
v_k_1642_ = lean_ctor_get(v_r_1636_, 1);
lean_inc(v_k_1642_);
v_v_1643_ = lean_ctor_get(v_r_1636_, 2);
lean_inc(v_v_1643_);
v_l_1644_ = lean_ctor_get(v_r_1636_, 3);
lean_inc(v_l_1644_);
v_r_1645_ = lean_ctor_get(v_r_1636_, 4);
lean_inc(v_r_1645_);
lean_dec_ref_known(v_r_1636_, 5);
v___x_1646_ = lean_apply_10(v_h__2_1635_, v_size_1637_, v_k_1638_, v_v_1639_, v_l_1640_, v_size_1641_, v_k_1642_, v_v_1643_, v_l_1644_, v_r_1645_, lean_box(0));
return v___x_1646_;
}
else
{
lean_object* v_size_1647_; lean_object* v_k_1648_; lean_object* v_v_1649_; lean_object* v_l_1650_; lean_object* v___x_1651_; 
lean_dec(v_h__2_1635_);
v_size_1647_ = lean_ctor_get(v_x_1632_, 0);
lean_inc(v_size_1647_);
v_k_1648_ = lean_ctor_get(v_x_1632_, 1);
lean_inc(v_k_1648_);
v_v_1649_ = lean_ctor_get(v_x_1632_, 2);
lean_inc(v_v_1649_);
v_l_1650_ = lean_ctor_get(v_x_1632_, 3);
lean_inc(v_l_1650_);
lean_dec(v_x_1632_);
v___x_1651_ = lean_apply_5(v_h__1_1634_, v_size_1647_, v_k_1648_, v_v_1649_, v_l_1650_, lean_box(0));
return v___x_1651_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter___redArg(lean_object* v_l_1652_, lean_object* v_h__1_1653_, lean_object* v_h__2_1654_){
_start:
{
if (lean_obj_tag(v_l_1652_) == 0)
{
lean_object* v_size_1655_; lean_object* v_k_1656_; lean_object* v_v_1657_; lean_object* v_l_1658_; lean_object* v_r_1659_; lean_object* v___x_1660_; 
lean_dec(v_h__1_1653_);
v_size_1655_ = lean_ctor_get(v_l_1652_, 0);
lean_inc(v_size_1655_);
v_k_1656_ = lean_ctor_get(v_l_1652_, 1);
lean_inc(v_k_1656_);
v_v_1657_ = lean_ctor_get(v_l_1652_, 2);
lean_inc(v_v_1657_);
v_l_1658_ = lean_ctor_get(v_l_1652_, 3);
lean_inc(v_l_1658_);
v_r_1659_ = lean_ctor_get(v_l_1652_, 4);
lean_inc(v_r_1659_);
lean_dec_ref_known(v_l_1652_, 5);
v___x_1660_ = lean_apply_7(v_h__2_1654_, v_size_1655_, v_k_1656_, v_v_1657_, v_l_1658_, v_r_1659_, lean_box(0), lean_box(0));
return v___x_1660_;
}
else
{
lean_object* v___x_1661_; 
lean_dec(v_h__2_1654_);
v___x_1661_ = lean_apply_2(v_h__1_1653_, lean_box(0), lean_box(0));
return v___x_1661_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter(lean_object* v_00_u03b1_1662_, lean_object* v_00_u03b2_1663_, lean_object* v_r_1664_, lean_object* v_motive_1665_, lean_object* v_l_1666_, lean_object* v_hl_1667_, lean_object* v_hlr_1668_, lean_object* v_h__1_1669_, lean_object* v_h__2_1670_){
_start:
{
if (lean_obj_tag(v_l_1666_) == 0)
{
lean_object* v_size_1671_; lean_object* v_k_1672_; lean_object* v_v_1673_; lean_object* v_l_1674_; lean_object* v_r_1675_; lean_object* v___x_1676_; 
lean_dec(v_h__1_1669_);
v_size_1671_ = lean_ctor_get(v_l_1666_, 0);
lean_inc(v_size_1671_);
v_k_1672_ = lean_ctor_get(v_l_1666_, 1);
lean_inc(v_k_1672_);
v_v_1673_ = lean_ctor_get(v_l_1666_, 2);
lean_inc(v_v_1673_);
v_l_1674_ = lean_ctor_get(v_l_1666_, 3);
lean_inc(v_l_1674_);
v_r_1675_ = lean_ctor_get(v_l_1666_, 4);
lean_inc(v_r_1675_);
lean_dec_ref_known(v_l_1666_, 5);
v___x_1676_ = lean_apply_7(v_h__2_1670_, v_size_1671_, v_k_1672_, v_v_1673_, v_l_1674_, v_r_1675_, lean_box(0), lean_box(0));
return v___x_1676_;
}
else
{
lean_object* v___x_1677_; 
lean_dec(v_h__2_1670_);
v___x_1677_ = lean_apply_2(v_h__1_1669_, lean_box(0), lean_box(0));
return v___x_1677_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter___boxed(lean_object* v_00_u03b1_1678_, lean_object* v_00_u03b2_1679_, lean_object* v_r_1680_, lean_object* v_motive_1681_, lean_object* v_l_1682_, lean_object* v_hl_1683_, lean_object* v_hlr_1684_, lean_object* v_h__1_1685_, lean_object* v_h__2_1686_){
_start:
{
lean_object* v_res_1687_; 
v_res_1687_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter(v_00_u03b1_1678_, v_00_u03b2_1679_, v_r_1680_, v_motive_1681_, v_l_1682_, v_hl_1683_, v_hlr_1684_, v_h__1_1685_, v_h__2_1686_);
lean_dec(v_r_1680_);
return v_res_1687_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter___redArg(lean_object* v_x_1688_, lean_object* v_h__1_1689_){
_start:
{
lean_object* v_k_1690_; lean_object* v_v_1691_; lean_object* v_tree_1692_; lean_object* v___x_1693_; 
v_k_1690_ = lean_ctor_get(v_x_1688_, 0);
lean_inc(v_k_1690_);
v_v_1691_ = lean_ctor_get(v_x_1688_, 1);
lean_inc(v_v_1691_);
v_tree_1692_ = lean_ctor_get(v_x_1688_, 2);
lean_inc(v_tree_1692_);
lean_dec_ref(v_x_1688_);
v___x_1693_ = lean_apply_5(v_h__1_1689_, v_k_1690_, v_v_1691_, v_tree_1692_, lean_box(0), lean_box(0));
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter(lean_object* v_00_u03b1_1694_, lean_object* v_00_u03b2_1695_, lean_object* v_l_x27_1696_, lean_object* v_r_x27_1697_, lean_object* v_motive_1698_, lean_object* v_x_1699_, lean_object* v_h__1_1700_){
_start:
{
lean_object* v_k_1701_; lean_object* v_v_1702_; lean_object* v_tree_1703_; lean_object* v___x_1704_; 
v_k_1701_ = lean_ctor_get(v_x_1699_, 0);
lean_inc(v_k_1701_);
v_v_1702_ = lean_ctor_get(v_x_1699_, 1);
lean_inc(v_v_1702_);
v_tree_1703_ = lean_ctor_get(v_x_1699_, 2);
lean_inc(v_tree_1703_);
lean_dec_ref(v_x_1699_);
v___x_1704_ = lean_apply_5(v_h__1_1700_, v_k_1701_, v_v_1702_, v_tree_1703_, lean_box(0), lean_box(0));
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter___boxed(lean_object* v_00_u03b1_1705_, lean_object* v_00_u03b2_1706_, lean_object* v_l_x27_1707_, lean_object* v_r_x27_1708_, lean_object* v_motive_1709_, lean_object* v_x_1710_, lean_object* v_h__1_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter(v_00_u03b1_1705_, v_00_u03b2_1706_, v_l_x27_1707_, v_r_x27_1708_, v_motive_1709_, v_x_1710_, v_h__1_1711_);
lean_dec(v_r_x27_1708_);
lean_dec(v_l_x27_1707_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_x21_match__1_splitter___redArg(lean_object* v_l_1713_, lean_object* v_h__1_1714_, lean_object* v_h__2_1715_){
_start:
{
if (lean_obj_tag(v_l_1713_) == 0)
{
lean_object* v_size_1716_; lean_object* v_k_1717_; lean_object* v_v_1718_; lean_object* v_l_1719_; lean_object* v_r_1720_; lean_object* v___x_1721_; 
lean_dec(v_h__1_1714_);
v_size_1716_ = lean_ctor_get(v_l_1713_, 0);
lean_inc(v_size_1716_);
v_k_1717_ = lean_ctor_get(v_l_1713_, 1);
lean_inc(v_k_1717_);
v_v_1718_ = lean_ctor_get(v_l_1713_, 2);
lean_inc(v_v_1718_);
v_l_1719_ = lean_ctor_get(v_l_1713_, 3);
lean_inc(v_l_1719_);
v_r_1720_ = lean_ctor_get(v_l_1713_, 4);
lean_inc(v_r_1720_);
lean_dec_ref_known(v_l_1713_, 5);
v___x_1721_ = lean_apply_5(v_h__2_1715_, v_size_1716_, v_k_1717_, v_v_1718_, v_l_1719_, v_r_1720_);
return v___x_1721_;
}
else
{
lean_object* v___x_1722_; lean_object* v___x_1723_; 
lean_dec(v_h__2_1715_);
v___x_1722_ = lean_box(0);
v___x_1723_ = lean_apply_1(v_h__1_1714_, v___x_1722_);
return v___x_1723_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_minView_x21_match__1_splitter(lean_object* v_00_u03b1_1724_, lean_object* v_00_u03b2_1725_, lean_object* v_motive_1726_, lean_object* v_l_1727_, lean_object* v_h__1_1728_, lean_object* v_h__2_1729_){
_start:
{
if (lean_obj_tag(v_l_1727_) == 0)
{
lean_object* v_size_1730_; lean_object* v_k_1731_; lean_object* v_v_1732_; lean_object* v_l_1733_; lean_object* v_r_1734_; lean_object* v___x_1735_; 
lean_dec(v_h__1_1728_);
v_size_1730_ = lean_ctor_get(v_l_1727_, 0);
lean_inc(v_size_1730_);
v_k_1731_ = lean_ctor_get(v_l_1727_, 1);
lean_inc(v_k_1731_);
v_v_1732_ = lean_ctor_get(v_l_1727_, 2);
lean_inc(v_v_1732_);
v_l_1733_ = lean_ctor_get(v_l_1727_, 3);
lean_inc(v_l_1733_);
v_r_1734_ = lean_ctor_get(v_l_1727_, 4);
lean_inc(v_r_1734_);
lean_dec_ref_known(v_l_1727_, 5);
v___x_1735_ = lean_apply_5(v_h__2_1729_, v_size_1730_, v_k_1731_, v_v_1732_, v_l_1733_, v_r_1734_);
return v___x_1735_;
}
else
{
lean_object* v___x_1736_; lean_object* v___x_1737_; 
lean_dec(v_h__2_1729_);
v___x_1736_ = lean_box(0);
v___x_1737_ = lean_apply_1(v_h__1_1728_, v___x_1736_);
return v___x_1737_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter___redArg(lean_object* v_r_1738_, lean_object* v_h__1_1739_, lean_object* v_h__2_1740_){
_start:
{
if (lean_obj_tag(v_r_1738_) == 0)
{
lean_object* v_size_1741_; lean_object* v_k_1742_; lean_object* v_v_1743_; lean_object* v_l_1744_; lean_object* v_r_1745_; lean_object* v___x_1746_; 
lean_dec(v_h__1_1739_);
v_size_1741_ = lean_ctor_get(v_r_1738_, 0);
lean_inc(v_size_1741_);
v_k_1742_ = lean_ctor_get(v_r_1738_, 1);
lean_inc(v_k_1742_);
v_v_1743_ = lean_ctor_get(v_r_1738_, 2);
lean_inc(v_v_1743_);
v_l_1744_ = lean_ctor_get(v_r_1738_, 3);
lean_inc(v_l_1744_);
v_r_1745_ = lean_ctor_get(v_r_1738_, 4);
lean_inc(v_r_1745_);
lean_dec_ref_known(v_r_1738_, 5);
v___x_1746_ = lean_apply_7(v_h__2_1740_, v_size_1741_, v_k_1742_, v_v_1743_, v_l_1744_, v_r_1745_, lean_box(0), lean_box(0));
return v___x_1746_;
}
else
{
lean_object* v___x_1747_; 
lean_dec(v_h__2_1740_);
v___x_1747_ = lean_apply_2(v_h__1_1739_, lean_box(0), lean_box(0));
return v___x_1747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter(lean_object* v_00_u03b1_1748_, lean_object* v_00_u03b2_1749_, lean_object* v_l_1750_, lean_object* v_motive_1751_, lean_object* v_r_1752_, lean_object* v_hr_1753_, lean_object* v_hlr_1754_, lean_object* v_h__1_1755_, lean_object* v_h__2_1756_){
_start:
{
if (lean_obj_tag(v_r_1752_) == 0)
{
lean_object* v_size_1757_; lean_object* v_k_1758_; lean_object* v_v_1759_; lean_object* v_l_1760_; lean_object* v_r_1761_; lean_object* v___x_1762_; 
lean_dec(v_h__1_1755_);
v_size_1757_ = lean_ctor_get(v_r_1752_, 0);
lean_inc(v_size_1757_);
v_k_1758_ = lean_ctor_get(v_r_1752_, 1);
lean_inc(v_k_1758_);
v_v_1759_ = lean_ctor_get(v_r_1752_, 2);
lean_inc(v_v_1759_);
v_l_1760_ = lean_ctor_get(v_r_1752_, 3);
lean_inc(v_l_1760_);
v_r_1761_ = lean_ctor_get(v_r_1752_, 4);
lean_inc(v_r_1761_);
lean_dec_ref_known(v_r_1752_, 5);
v___x_1762_ = lean_apply_7(v_h__2_1756_, v_size_1757_, v_k_1758_, v_v_1759_, v_l_1760_, v_r_1761_, lean_box(0), lean_box(0));
return v___x_1762_;
}
else
{
lean_object* v___x_1763_; 
lean_dec(v_h__2_1756_);
v___x_1763_ = lean_apply_2(v_h__1_1755_, lean_box(0), lean_box(0));
return v___x_1763_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter___boxed(lean_object* v_00_u03b1_1764_, lean_object* v_00_u03b2_1765_, lean_object* v_l_1766_, lean_object* v_motive_1767_, lean_object* v_r_1768_, lean_object* v_hr_1769_, lean_object* v_hlr_1770_, lean_object* v_h__1_1771_, lean_object* v_h__2_1772_){
_start:
{
lean_object* v_res_1773_; 
v_res_1773_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter(v_00_u03b1_1764_, v_00_u03b2_1765_, v_l_1766_, v_motive_1767_, v_r_1768_, v_hr_1769_, v_hlr_1770_, v_h__1_1771_, v_h__2_1772_);
lean_dec(v_l_1766_);
return v_res_1773_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter___redArg(lean_object* v_r_1774_, lean_object* v_h__1_1775_, lean_object* v_h__2_1776_){
_start:
{
if (lean_obj_tag(v_r_1774_) == 0)
{
lean_object* v_size_1777_; lean_object* v_k_1778_; lean_object* v_v_1779_; lean_object* v_l_1780_; lean_object* v_r_1781_; lean_object* v___x_1782_; 
lean_dec(v_h__1_1775_);
v_size_1777_ = lean_ctor_get(v_r_1774_, 0);
lean_inc(v_size_1777_);
v_k_1778_ = lean_ctor_get(v_r_1774_, 1);
lean_inc(v_k_1778_);
v_v_1779_ = lean_ctor_get(v_r_1774_, 2);
lean_inc(v_v_1779_);
v_l_1780_ = lean_ctor_get(v_r_1774_, 3);
lean_inc(v_l_1780_);
v_r_1781_ = lean_ctor_get(v_r_1774_, 4);
lean_inc(v_r_1781_);
lean_dec_ref_known(v_r_1774_, 5);
v___x_1782_ = lean_apply_7(v_h__2_1776_, v_size_1777_, v_k_1778_, v_v_1779_, v_l_1780_, v_r_1781_, lean_box(0), lean_box(0));
return v___x_1782_;
}
else
{
lean_object* v___x_1783_; 
lean_dec(v_h__2_1776_);
v___x_1783_ = lean_apply_2(v_h__1_1775_, lean_box(0), lean_box(0));
return v___x_1783_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter(lean_object* v_00_u03b1_1784_, lean_object* v_00_u03b2_1785_, lean_object* v_sz_1786_, lean_object* v_k_1787_, lean_object* v_v_1788_, lean_object* v_l_x27_1789_, lean_object* v_r_x27_1790_, lean_object* v_motive_1791_, lean_object* v_r_1792_, lean_object* v_hr_1793_, lean_object* v_hlr_1794_, lean_object* v_h__1_1795_, lean_object* v_h__2_1796_){
_start:
{
if (lean_obj_tag(v_r_1792_) == 0)
{
lean_object* v_size_1797_; lean_object* v_k_1798_; lean_object* v_v_1799_; lean_object* v_l_1800_; lean_object* v_r_1801_; lean_object* v___x_1802_; 
lean_dec(v_h__1_1795_);
v_size_1797_ = lean_ctor_get(v_r_1792_, 0);
lean_inc(v_size_1797_);
v_k_1798_ = lean_ctor_get(v_r_1792_, 1);
lean_inc(v_k_1798_);
v_v_1799_ = lean_ctor_get(v_r_1792_, 2);
lean_inc(v_v_1799_);
v_l_1800_ = lean_ctor_get(v_r_1792_, 3);
lean_inc(v_l_1800_);
v_r_1801_ = lean_ctor_get(v_r_1792_, 4);
lean_inc(v_r_1801_);
lean_dec_ref_known(v_r_1792_, 5);
v___x_1802_ = lean_apply_7(v_h__2_1796_, v_size_1797_, v_k_1798_, v_v_1799_, v_l_1800_, v_r_1801_, lean_box(0), lean_box(0));
return v___x_1802_;
}
else
{
lean_object* v___x_1803_; 
lean_dec(v_h__2_1796_);
v___x_1803_ = lean_apply_2(v_h__1_1795_, lean_box(0), lean_box(0));
return v___x_1803_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter___boxed(lean_object* v_00_u03b1_1804_, lean_object* v_00_u03b2_1805_, lean_object* v_sz_1806_, lean_object* v_k_1807_, lean_object* v_v_1808_, lean_object* v_l_x27_1809_, lean_object* v_r_x27_1810_, lean_object* v_motive_1811_, lean_object* v_r_1812_, lean_object* v_hr_1813_, lean_object* v_hlr_1814_, lean_object* v_h__1_1815_, lean_object* v_h__2_1816_){
_start:
{
lean_object* v_res_1817_; 
v_res_1817_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter(v_00_u03b1_1804_, v_00_u03b2_1805_, v_sz_1806_, v_k_1807_, v_v_1808_, v_l_x27_1809_, v_r_x27_1810_, v_motive_1811_, v_r_1812_, v_hr_1813_, v_hlr_1814_, v_h__1_1815_, v_h__2_1816_);
lean_dec(v_r_x27_1810_);
lean_dec(v_l_x27_1809_);
lean_dec(v_v_1808_);
lean_dec(v_k_1807_);
lean_dec(v_sz_1806_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__3_splitter___redArg(lean_object* v_t_1818_, lean_object* v_h__1_1819_, lean_object* v_h__2_1820_){
_start:
{
if (lean_obj_tag(v_t_1818_) == 0)
{
lean_object* v_size_1821_; lean_object* v_k_1822_; lean_object* v_v_1823_; lean_object* v_l_1824_; lean_object* v_r_1825_; lean_object* v___x_1826_; 
lean_dec(v_h__1_1819_);
v_size_1821_ = lean_ctor_get(v_t_1818_, 0);
lean_inc(v_size_1821_);
v_k_1822_ = lean_ctor_get(v_t_1818_, 1);
lean_inc(v_k_1822_);
v_v_1823_ = lean_ctor_get(v_t_1818_, 2);
lean_inc(v_v_1823_);
v_l_1824_ = lean_ctor_get(v_t_1818_, 3);
lean_inc(v_l_1824_);
v_r_1825_ = lean_ctor_get(v_t_1818_, 4);
lean_inc(v_r_1825_);
lean_dec_ref_known(v_t_1818_, 5);
v___x_1826_ = lean_apply_6(v_h__2_1820_, v_size_1821_, v_k_1822_, v_v_1823_, v_l_1824_, v_r_1825_, lean_box(0));
return v___x_1826_;
}
else
{
lean_object* v___x_1827_; 
lean_dec(v_h__2_1820_);
v___x_1827_ = lean_apply_1(v_h__1_1819_, lean_box(0));
return v___x_1827_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__3_splitter(lean_object* v_00_u03b1_1828_, lean_object* v_00_u03b2_1829_, lean_object* v_motive_1830_, lean_object* v_t_1831_, lean_object* v_hr_1832_, lean_object* v_h__1_1833_, lean_object* v_h__2_1834_){
_start:
{
if (lean_obj_tag(v_t_1831_) == 0)
{
lean_object* v_size_1835_; lean_object* v_k_1836_; lean_object* v_v_1837_; lean_object* v_l_1838_; lean_object* v_r_1839_; lean_object* v___x_1840_; 
lean_dec(v_h__1_1833_);
v_size_1835_ = lean_ctor_get(v_t_1831_, 0);
lean_inc(v_size_1835_);
v_k_1836_ = lean_ctor_get(v_t_1831_, 1);
lean_inc(v_k_1836_);
v_v_1837_ = lean_ctor_get(v_t_1831_, 2);
lean_inc(v_v_1837_);
v_l_1838_ = lean_ctor_get(v_t_1831_, 3);
lean_inc(v_l_1838_);
v_r_1839_ = lean_ctor_get(v_t_1831_, 4);
lean_inc(v_r_1839_);
lean_dec_ref_known(v_t_1831_, 5);
v___x_1840_ = lean_apply_6(v_h__2_1834_, v_size_1835_, v_k_1836_, v_v_1837_, v_l_1838_, v_r_1839_, lean_box(0));
return v___x_1840_;
}
else
{
lean_object* v___x_1841_; 
lean_dec(v_h__2_1834_);
v___x_1841_ = lean_apply_1(v_h__1_1833_, lean_box(0));
return v___x_1841_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg(uint8_t v_x_1842_, lean_object* v_h__1_1843_, lean_object* v_h__2_1844_, lean_object* v_h__3_1845_){
_start:
{
switch(v_x_1842_)
{
case 0:
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
lean_dec(v_h__3_1845_);
lean_dec(v_h__2_1844_);
v___x_1846_ = lean_box(0);
v___x_1847_ = lean_apply_1(v_h__1_1843_, v___x_1846_);
return v___x_1847_;
}
case 1:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
lean_dec(v_h__2_1844_);
lean_dec(v_h__1_1843_);
v___x_1848_ = lean_box(0);
v___x_1849_ = lean_apply_1(v_h__3_1845_, v___x_1848_);
return v___x_1849_;
}
default: 
{
lean_object* v___x_1850_; lean_object* v___x_1851_; 
lean_dec(v_h__3_1845_);
lean_dec(v_h__1_1843_);
v___x_1850_ = lean_box(0);
v___x_1851_ = lean_apply_1(v_h__2_1844_, v___x_1850_);
return v___x_1851_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg___boxed(lean_object* v_x_1852_, lean_object* v_h__1_1853_, lean_object* v_h__2_1854_, lean_object* v_h__3_1855_){
_start:
{
uint8_t v_x_33__boxed_1856_; lean_object* v_res_1857_; 
v_x_33__boxed_1856_ = lean_unbox(v_x_1852_);
v_res_1857_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg(v_x_33__boxed_1856_, v_h__1_1853_, v_h__2_1854_, v_h__3_1855_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter(lean_object* v_motive_1858_, uint8_t v_x_1859_, lean_object* v_h__1_1860_, lean_object* v_h__2_1861_, lean_object* v_h__3_1862_){
_start:
{
switch(v_x_1859_)
{
case 0:
{
lean_object* v___x_1863_; lean_object* v___x_1864_; 
lean_dec(v_h__3_1862_);
lean_dec(v_h__2_1861_);
v___x_1863_ = lean_box(0);
v___x_1864_ = lean_apply_1(v_h__1_1860_, v___x_1863_);
return v___x_1864_;
}
case 1:
{
lean_object* v___x_1865_; lean_object* v___x_1866_; 
lean_dec(v_h__2_1861_);
lean_dec(v_h__1_1860_);
v___x_1865_ = lean_box(0);
v___x_1866_ = lean_apply_1(v_h__3_1862_, v___x_1865_);
return v___x_1866_;
}
default: 
{
lean_object* v___x_1867_; lean_object* v___x_1868_; 
lean_dec(v_h__3_1862_);
lean_dec(v_h__1_1860_);
v___x_1867_ = lean_box(0);
v___x_1868_ = lean_apply_1(v_h__2_1861_, v___x_1867_);
return v___x_1868_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___boxed(lean_object* v_motive_1869_, lean_object* v_x_1870_, lean_object* v_h__1_1871_, lean_object* v_h__2_1872_, lean_object* v_h__3_1873_){
_start:
{
uint8_t v_x_48__boxed_1874_; lean_object* v_res_1875_; 
v_x_48__boxed_1874_ = lean_unbox(v_x_1870_);
v_res_1875_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter(v_motive_1869_, v_x_48__boxed_1874_, v_h__1_1871_, v_h__2_1872_, v_h__3_1873_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__1_splitter___redArg(lean_object* v_x_1876_, lean_object* v_h__1_1877_){
_start:
{
lean_object* v___x_1878_; 
v___x_1878_ = lean_apply_4(v_h__1_1877_, v_x_1876_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__1_splitter(lean_object* v_00_u03b1_1879_, lean_object* v_00_u03b2_1880_, lean_object* v_l_x27_1881_, lean_object* v_motive_1882_, lean_object* v_x_1883_, lean_object* v_h__1_1884_){
_start:
{
lean_object* v___x_1885_; 
v___x_1885_ = lean_apply_4(v_h__1_1884_, v_x_1883_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__1_splitter___boxed(lean_object* v_00_u03b1_1886_, lean_object* v_00_u03b2_1887_, lean_object* v_l_x27_1888_, lean_object* v_motive_1889_, lean_object* v_x_1890_, lean_object* v_h__1_1891_){
_start:
{
lean_object* v_res_1892_; 
v_res_1892_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insert_match__1_splitter(v_00_u03b1_1886_, v_00_u03b2_1887_, v_l_x27_1888_, v_motive_1889_, v_x_1890_, v_h__1_1891_);
lean_dec(v_l_x27_1888_);
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter___redArg(lean_object* v_x_1893_, lean_object* v_h__1_1894_){
_start:
{
lean_object* v___x_1895_; 
v___x_1895_ = lean_apply_4(v_h__1_1894_, v_x_1893_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1895_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter(lean_object* v_00_u03b1_1896_, lean_object* v_00_u03b2_1897_, lean_object* v_l_1898_, lean_object* v_motive_1899_, lean_object* v_x_1900_, lean_object* v_h__1_1901_){
_start:
{
lean_object* v___x_1902_; 
v___x_1902_ = lean_apply_4(v_h__1_1901_, v_x_1900_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter___boxed(lean_object* v_00_u03b1_1903_, lean_object* v_00_u03b2_1904_, lean_object* v_l_1905_, lean_object* v_motive_1906_, lean_object* v_x_1907_, lean_object* v_h__1_1908_){
_start:
{
lean_object* v_res_1909_; 
v_res_1909_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter(v_00_u03b1_1903_, v_00_u03b2_1904_, v_l_1905_, v_motive_1906_, v_x_1907_, v_h__1_1908_);
lean_dec(v_l_1905_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__5_splitter___redArg(lean_object* v_l_1910_, lean_object* v_h__1_1911_, lean_object* v_h__2_1912_){
_start:
{
if (lean_obj_tag(v_l_1910_) == 0)
{
lean_object* v_size_1913_; lean_object* v_k_1914_; lean_object* v_v_1915_; lean_object* v_l_1916_; lean_object* v_r_1917_; lean_object* v___x_1918_; 
lean_dec(v_h__1_1911_);
v_size_1913_ = lean_ctor_get(v_l_1910_, 0);
lean_inc(v_size_1913_);
v_k_1914_ = lean_ctor_get(v_l_1910_, 1);
lean_inc(v_k_1914_);
v_v_1915_ = lean_ctor_get(v_l_1910_, 2);
lean_inc(v_v_1915_);
v_l_1916_ = lean_ctor_get(v_l_1910_, 3);
lean_inc(v_l_1916_);
v_r_1917_ = lean_ctor_get(v_l_1910_, 4);
lean_inc(v_r_1917_);
lean_dec_ref_known(v_l_1910_, 5);
v___x_1918_ = lean_apply_6(v_h__2_1912_, v_size_1913_, v_k_1914_, v_v_1915_, v_l_1916_, v_r_1917_, lean_box(0));
return v___x_1918_;
}
else
{
lean_object* v___x_1919_; 
lean_dec(v_h__2_1912_);
v___x_1919_ = lean_apply_1(v_h__1_1911_, lean_box(0));
return v___x_1919_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_updateCell_match__5_splitter(lean_object* v_00_u03b1_1920_, lean_object* v_00_u03b2_1921_, lean_object* v_motive_1922_, lean_object* v_l_1923_, lean_object* v_hl_1924_, lean_object* v_h__1_1925_, lean_object* v_h__2_1926_){
_start:
{
if (lean_obj_tag(v_l_1923_) == 0)
{
lean_object* v_size_1927_; lean_object* v_k_1928_; lean_object* v_v_1929_; lean_object* v_l_1930_; lean_object* v_r_1931_; lean_object* v___x_1932_; 
lean_dec(v_h__1_1925_);
v_size_1927_ = lean_ctor_get(v_l_1923_, 0);
lean_inc(v_size_1927_);
v_k_1928_ = lean_ctor_get(v_l_1923_, 1);
lean_inc(v_k_1928_);
v_v_1929_ = lean_ctor_get(v_l_1923_, 2);
lean_inc(v_v_1929_);
v_l_1930_ = lean_ctor_get(v_l_1923_, 3);
lean_inc(v_l_1930_);
v_r_1931_ = lean_ctor_get(v_l_1923_, 4);
lean_inc(v_r_1931_);
lean_dec_ref_known(v_l_1923_, 5);
v___x_1932_ = lean_apply_6(v_h__2_1926_, v_size_1927_, v_k_1928_, v_v_1929_, v_l_1930_, v_r_1931_, lean_box(0));
return v___x_1932_;
}
else
{
lean_object* v___x_1933_; 
lean_dec(v_h__2_1926_);
v___x_1933_ = lean_apply_1(v_h__1_1925_, lean_box(0));
return v___x_1933_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_erase_match__1_splitter___redArg(lean_object* v_x_1934_, lean_object* v_h__1_1935_){
_start:
{
lean_object* v___x_1936_; 
v___x_1936_ = lean_apply_4(v_h__1_1935_, v_x_1934_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1936_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_erase_match__1_splitter(lean_object* v_00_u03b1_1937_, lean_object* v_00_u03b2_1938_, lean_object* v_l_1939_, lean_object* v_motive_1940_, lean_object* v_x_1941_, lean_object* v_h__1_1942_){
_start:
{
lean_object* v___x_1943_; 
v___x_1943_ = lean_apply_4(v_h__1_1942_, v_x_1941_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_erase_match__1_splitter___boxed(lean_object* v_00_u03b1_1944_, lean_object* v_00_u03b2_1945_, lean_object* v_l_1946_, lean_object* v_motive_1947_, lean_object* v_x_1948_, lean_object* v_h__1_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_erase_match__1_splitter(v_00_u03b1_1944_, v_00_u03b2_1945_, v_l_1946_, v_motive_1947_, v_x_1948_, v_h__1_1949_);
lean_dec(v_l_1946_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter___redArg(lean_object* v_x_1951_, lean_object* v_h__1_1952_){
_start:
{
lean_object* v___x_1953_; 
v___x_1953_ = lean_apply_3(v_h__1_1952_, v_x_1951_, lean_box(0), lean_box(0));
return v___x_1953_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter(lean_object* v_00_u03b1_1954_, lean_object* v_00_u03b2_1955_, lean_object* v_l_x27_1956_, lean_object* v_motive_1957_, lean_object* v_x_1958_, lean_object* v_h__1_1959_){
_start:
{
lean_object* v___x_1960_; 
v___x_1960_ = lean_apply_3(v_h__1_1959_, v_x_1958_, lean_box(0), lean_box(0));
return v___x_1960_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter___boxed(lean_object* v_00_u03b1_1961_, lean_object* v_00_u03b2_1962_, lean_object* v_l_x27_1963_, lean_object* v_motive_1964_, lean_object* v_x_1965_, lean_object* v_h__1_1966_){
_start:
{
lean_object* v_res_1967_; 
v_res_1967_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter(v_00_u03b1_1961_, v_00_u03b2_1962_, v_l_x27_1963_, v_motive_1964_, v_x_1965_, v_h__1_1966_);
lean_dec(v_l_x27_1963_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter___redArg(lean_object* v_x_1968_, lean_object* v_h__1_1969_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = lean_apply_3(v_h__1_1969_, v_x_1968_, lean_box(0), lean_box(0));
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter(lean_object* v_00_u03b1_1971_, lean_object* v_00_u03b2_1972_, lean_object* v_r_x27_1973_, lean_object* v_motive_1974_, lean_object* v_x_1975_, lean_object* v_h__1_1976_){
_start:
{
lean_object* v___x_1977_; 
v___x_1977_ = lean_apply_3(v_h__1_1976_, v_x_1975_, lean_box(0), lean_box(0));
return v___x_1977_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter___boxed(lean_object* v_00_u03b1_1978_, lean_object* v_00_u03b2_1979_, lean_object* v_r_x27_1980_, lean_object* v_motive_1981_, lean_object* v_x_1982_, lean_object* v_h__1_1983_){
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter(v_00_u03b1_1978_, v_00_u03b2_1979_, v_r_x27_1980_, v_motive_1981_, v_x_1982_, v_h__1_1983_);
lean_dec(v_r_x27_1980_);
return v_res_1984_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_x21_match__1_splitter___redArg(lean_object* v_r_1985_, lean_object* v_h__1_1986_, lean_object* v_h__2_1987_){
_start:
{
if (lean_obj_tag(v_r_1985_) == 0)
{
lean_object* v_size_1988_; lean_object* v_k_1989_; lean_object* v_v_1990_; lean_object* v_l_1991_; lean_object* v_r_1992_; lean_object* v___x_1993_; 
lean_dec(v_h__1_1986_);
v_size_1988_ = lean_ctor_get(v_r_1985_, 0);
lean_inc(v_size_1988_);
v_k_1989_ = lean_ctor_get(v_r_1985_, 1);
lean_inc(v_k_1989_);
v_v_1990_ = lean_ctor_get(v_r_1985_, 2);
lean_inc(v_v_1990_);
v_l_1991_ = lean_ctor_get(v_r_1985_, 3);
lean_inc(v_l_1991_);
v_r_1992_ = lean_ctor_get(v_r_1985_, 4);
lean_inc(v_r_1992_);
lean_dec_ref_known(v_r_1985_, 5);
v___x_1993_ = lean_apply_5(v_h__2_1987_, v_size_1988_, v_k_1989_, v_v_1990_, v_l_1991_, v_r_1992_);
return v___x_1993_;
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
lean_dec(v_h__2_1987_);
v___x_1994_ = lean_box(0);
v___x_1995_ = lean_apply_1(v_h__1_1986_, v___x_1994_);
return v___x_1995_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_glue_x21_match__1_splitter(lean_object* v_00_u03b1_1996_, lean_object* v_00_u03b2_1997_, lean_object* v_motive_1998_, lean_object* v_r_1999_, lean_object* v_h__1_2000_, lean_object* v_h__2_2001_){
_start:
{
if (lean_obj_tag(v_r_1999_) == 0)
{
lean_object* v_size_2002_; lean_object* v_k_2003_; lean_object* v_v_2004_; lean_object* v_l_2005_; lean_object* v_r_2006_; lean_object* v___x_2007_; 
lean_dec(v_h__1_2000_);
v_size_2002_ = lean_ctor_get(v_r_1999_, 0);
lean_inc(v_size_2002_);
v_k_2003_ = lean_ctor_get(v_r_1999_, 1);
lean_inc(v_k_2003_);
v_v_2004_ = lean_ctor_get(v_r_1999_, 2);
lean_inc(v_v_2004_);
v_l_2005_ = lean_ctor_get(v_r_1999_, 3);
lean_inc(v_l_2005_);
v_r_2006_ = lean_ctor_get(v_r_1999_, 4);
lean_inc(v_r_2006_);
lean_dec_ref_known(v_r_1999_, 5);
v___x_2007_ = lean_apply_5(v_h__2_2001_, v_size_2002_, v_k_2003_, v_v_2004_, v_l_2005_, v_r_2006_);
return v___x_2007_;
}
else
{
lean_object* v___x_2008_; lean_object* v___x_2009_; 
lean_dec(v_h__2_2001_);
v___x_2008_ = lean_box(0);
v___x_2009_ = lean_apply_1(v_h__1_2000_, v___x_2008_);
return v___x_2009_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_size_match__1_splitter___redArg(lean_object* v_x_2010_, lean_object* v_h__1_2011_, lean_object* v_h__2_2012_){
_start:
{
if (lean_obj_tag(v_x_2010_) == 0)
{
lean_object* v_size_2013_; lean_object* v_k_2014_; lean_object* v_v_2015_; lean_object* v_l_2016_; lean_object* v_r_2017_; lean_object* v___x_2018_; 
lean_dec(v_h__2_2012_);
v_size_2013_ = lean_ctor_get(v_x_2010_, 0);
lean_inc(v_size_2013_);
v_k_2014_ = lean_ctor_get(v_x_2010_, 1);
lean_inc(v_k_2014_);
v_v_2015_ = lean_ctor_get(v_x_2010_, 2);
lean_inc(v_v_2015_);
v_l_2016_ = lean_ctor_get(v_x_2010_, 3);
lean_inc(v_l_2016_);
v_r_2017_ = lean_ctor_get(v_x_2010_, 4);
lean_inc(v_r_2017_);
lean_dec_ref_known(v_x_2010_, 5);
v___x_2018_ = lean_apply_5(v_h__1_2011_, v_size_2013_, v_k_2014_, v_v_2015_, v_l_2016_, v_r_2017_);
return v___x_2018_;
}
else
{
lean_object* v___x_2019_; lean_object* v___x_2020_; 
lean_dec(v_h__1_2011_);
v___x_2019_ = lean_box(0);
v___x_2020_ = lean_apply_1(v_h__2_2012_, v___x_2019_);
return v___x_2020_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_size_match__1_splitter(lean_object* v_00_u03b1_2021_, lean_object* v_00_u03b2_2022_, lean_object* v_motive_2023_, lean_object* v_x_2024_, lean_object* v_h__1_2025_, lean_object* v_h__2_2026_){
_start:
{
if (lean_obj_tag(v_x_2024_) == 0)
{
lean_object* v_size_2027_; lean_object* v_k_2028_; lean_object* v_v_2029_; lean_object* v_l_2030_; lean_object* v_r_2031_; lean_object* v___x_2032_; 
lean_dec(v_h__2_2026_);
v_size_2027_ = lean_ctor_get(v_x_2024_, 0);
lean_inc(v_size_2027_);
v_k_2028_ = lean_ctor_get(v_x_2024_, 1);
lean_inc(v_k_2028_);
v_v_2029_ = lean_ctor_get(v_x_2024_, 2);
lean_inc(v_v_2029_);
v_l_2030_ = lean_ctor_get(v_x_2024_, 3);
lean_inc(v_l_2030_);
v_r_2031_ = lean_ctor_get(v_x_2024_, 4);
lean_inc(v_r_2031_);
lean_dec_ref_known(v_x_2024_, 5);
v___x_2032_ = lean_apply_5(v_h__1_2025_, v_size_2027_, v_k_2028_, v_v_2029_, v_l_2030_, v_r_2031_);
return v___x_2032_;
}
else
{
lean_object* v___x_2033_; lean_object* v___x_2034_; 
lean_dec(v_h__1_2025_);
v___x_2033_ = lean_box(0);
v___x_2034_ = lean_apply_1(v_h__2_2026_, v___x_2033_);
return v___x_2034_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_link2_match__5_splitter___redArg(lean_object* v_r_2035_, lean_object* v_h__1_2036_, lean_object* v_h__2_2037_){
_start:
{
if (lean_obj_tag(v_r_2035_) == 0)
{
lean_object* v_size_2038_; lean_object* v_k_2039_; lean_object* v_v_2040_; lean_object* v_l_2041_; lean_object* v_r_2042_; lean_object* v___x_2043_; 
lean_dec(v_h__1_2036_);
v_size_2038_ = lean_ctor_get(v_r_2035_, 0);
lean_inc(v_size_2038_);
v_k_2039_ = lean_ctor_get(v_r_2035_, 1);
lean_inc(v_k_2039_);
v_v_2040_ = lean_ctor_get(v_r_2035_, 2);
lean_inc(v_v_2040_);
v_l_2041_ = lean_ctor_get(v_r_2035_, 3);
lean_inc(v_l_2041_);
v_r_2042_ = lean_ctor_get(v_r_2035_, 4);
lean_inc(v_r_2042_);
lean_dec_ref_known(v_r_2035_, 5);
v___x_2043_ = lean_apply_7(v_h__2_2037_, v_size_2038_, v_k_2039_, v_v_2040_, v_l_2041_, v_r_2042_, lean_box(0), lean_box(0));
return v___x_2043_;
}
else
{
lean_object* v___x_2044_; 
lean_dec(v_h__2_2037_);
v___x_2044_ = lean_apply_2(v_h__1_2036_, lean_box(0), lean_box(0));
return v___x_2044_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_link2_match__5_splitter(lean_object* v_00_u03b1_2045_, lean_object* v_00_u03b2_2046_, lean_object* v_motive_2047_, lean_object* v_r_2048_, lean_object* v_hr_2049_, lean_object* v_h__1_2050_, lean_object* v_h__2_2051_){
_start:
{
if (lean_obj_tag(v_r_2048_) == 0)
{
lean_object* v_size_2052_; lean_object* v_k_2053_; lean_object* v_v_2054_; lean_object* v_l_2055_; lean_object* v_r_2056_; lean_object* v___x_2057_; 
lean_dec(v_h__1_2050_);
v_size_2052_ = lean_ctor_get(v_r_2048_, 0);
lean_inc(v_size_2052_);
v_k_2053_ = lean_ctor_get(v_r_2048_, 1);
lean_inc(v_k_2053_);
v_v_2054_ = lean_ctor_get(v_r_2048_, 2);
lean_inc(v_v_2054_);
v_l_2055_ = lean_ctor_get(v_r_2048_, 3);
lean_inc(v_l_2055_);
v_r_2056_ = lean_ctor_get(v_r_2048_, 4);
lean_inc(v_r_2056_);
lean_dec_ref_known(v_r_2048_, 5);
v___x_2057_ = lean_apply_7(v_h__2_2051_, v_size_2052_, v_k_2053_, v_v_2054_, v_l_2055_, v_r_2056_, lean_box(0), lean_box(0));
return v___x_2057_;
}
else
{
lean_object* v___x_2058_; 
lean_dec(v_h__2_2051_);
v___x_2058_ = lean_apply_2(v_h__1_2050_, lean_box(0), lean_box(0));
return v___x_2058_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_x3f_match__1_splitter___redArg(lean_object* v_t_2059_, lean_object* v_h__1_2060_, lean_object* v_h__2_2061_){
_start:
{
if (lean_obj_tag(v_t_2059_) == 0)
{
lean_object* v_size_2062_; lean_object* v_k_2063_; lean_object* v_v_2064_; lean_object* v_l_2065_; lean_object* v_r_2066_; lean_object* v___x_2067_; 
lean_dec(v_h__1_2060_);
v_size_2062_ = lean_ctor_get(v_t_2059_, 0);
lean_inc(v_size_2062_);
v_k_2063_ = lean_ctor_get(v_t_2059_, 1);
lean_inc(v_k_2063_);
v_v_2064_ = lean_ctor_get(v_t_2059_, 2);
lean_inc(v_v_2064_);
v_l_2065_ = lean_ctor_get(v_t_2059_, 3);
lean_inc(v_l_2065_);
v_r_2066_ = lean_ctor_get(v_t_2059_, 4);
lean_inc(v_r_2066_);
lean_dec_ref_known(v_t_2059_, 5);
v___x_2067_ = lean_apply_5(v_h__2_2061_, v_size_2062_, v_k_2063_, v_v_2064_, v_l_2065_, v_r_2066_);
return v___x_2067_;
}
else
{
lean_object* v___x_2068_; lean_object* v___x_2069_; 
lean_dec(v_h__2_2061_);
v___x_2068_ = lean_box(0);
v___x_2069_ = lean_apply_1(v_h__1_2060_, v___x_2068_);
return v___x_2069_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_x3f_match__1_splitter(lean_object* v_00_u03b1_2070_, lean_object* v_00_u03b4_2071_, lean_object* v_motive_2072_, lean_object* v_t_2073_, lean_object* v_h__1_2074_, lean_object* v_h__2_2075_){
_start:
{
if (lean_obj_tag(v_t_2073_) == 0)
{
lean_object* v_size_2076_; lean_object* v_k_2077_; lean_object* v_v_2078_; lean_object* v_l_2079_; lean_object* v_r_2080_; lean_object* v___x_2081_; 
lean_dec(v_h__1_2074_);
v_size_2076_ = lean_ctor_get(v_t_2073_, 0);
lean_inc(v_size_2076_);
v_k_2077_ = lean_ctor_get(v_t_2073_, 1);
lean_inc(v_k_2077_);
v_v_2078_ = lean_ctor_get(v_t_2073_, 2);
lean_inc(v_v_2078_);
v_l_2079_ = lean_ctor_get(v_t_2073_, 3);
lean_inc(v_l_2079_);
v_r_2080_ = lean_ctor_get(v_t_2073_, 4);
lean_inc(v_r_2080_);
lean_dec_ref_known(v_t_2073_, 5);
v___x_2081_ = lean_apply_5(v_h__2_2075_, v_size_2076_, v_k_2077_, v_v_2078_, v_l_2079_, v_r_2080_);
return v___x_2081_;
}
else
{
lean_object* v___x_2082_; lean_object* v___x_2083_; 
lean_dec(v_h__2_2075_);
v___x_2082_ = lean_box(0);
v___x_2083_ = lean_apply_1(v_h__1_2074_, v___x_2082_);
return v___x_2083_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_match__1_splitter___redArg(lean_object* v_t_2084_, lean_object* v_h__1_2085_){
_start:
{
lean_object* v_size_2086_; lean_object* v_k_2087_; lean_object* v_v_2088_; lean_object* v_l_2089_; lean_object* v_r_2090_; lean_object* v___x_2091_; 
v_size_2086_ = lean_ctor_get(v_t_2084_, 0);
lean_inc(v_size_2086_);
v_k_2087_ = lean_ctor_get(v_t_2084_, 1);
lean_inc(v_k_2087_);
v_v_2088_ = lean_ctor_get(v_t_2084_, 2);
lean_inc(v_v_2088_);
v_l_2089_ = lean_ctor_get(v_t_2084_, 3);
lean_inc(v_l_2089_);
v_r_2090_ = lean_ctor_get(v_t_2084_, 4);
lean_inc(v_r_2090_);
lean_dec(v_t_2084_);
v___x_2091_ = lean_apply_6(v_h__1_2085_, v_size_2086_, v_k_2087_, v_v_2088_, v_l_2089_, v_r_2090_, lean_box(0));
return v___x_2091_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_match__1_splitter(lean_object* v_00_u03b1_2092_, lean_object* v_00_u03b4_2093_, lean_object* v_inst_2094_, lean_object* v_k_2095_, lean_object* v_motive_2096_, lean_object* v_t_2097_, lean_object* v_hlk_2098_, lean_object* v_h__1_2099_){
_start:
{
lean_object* v_size_2100_; lean_object* v_k_2101_; lean_object* v_v_2102_; lean_object* v_l_2103_; lean_object* v_r_2104_; lean_object* v___x_2105_; 
v_size_2100_ = lean_ctor_get(v_t_2097_, 0);
lean_inc(v_size_2100_);
v_k_2101_ = lean_ctor_get(v_t_2097_, 1);
lean_inc(v_k_2101_);
v_v_2102_ = lean_ctor_get(v_t_2097_, 2);
lean_inc(v_v_2102_);
v_l_2103_ = lean_ctor_get(v_t_2097_, 3);
lean_inc(v_l_2103_);
v_r_2104_ = lean_ctor_get(v_t_2097_, 4);
lean_inc(v_r_2104_);
lean_dec(v_t_2097_);
v___x_2105_ = lean_apply_6(v_h__1_2099_, v_size_2100_, v_k_2101_, v_v_2102_, v_l_2103_, v_r_2104_, lean_box(0));
return v___x_2105_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_match__1_splitter___boxed(lean_object* v_00_u03b1_2106_, lean_object* v_00_u03b4_2107_, lean_object* v_inst_2108_, lean_object* v_k_2109_, lean_object* v_motive_2110_, lean_object* v_t_2111_, lean_object* v_hlk_2112_, lean_object* v_h__1_2113_){
_start:
{
lean_object* v_res_2114_; 
v_res_2114_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_get_match__1_splitter(v_00_u03b1_2106_, v_00_u03b4_2107_, v_inst_2108_, v_k_2109_, v_motive_2110_, v_t_2111_, v_hlk_2112_, v_h__1_2113_);
lean_dec(v_k_2109_);
lean_dec_ref(v_inst_2108_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__3_splitter___redArg(lean_object* v_x_2115_, lean_object* v_x_2116_, lean_object* v_h__1_2117_){
_start:
{
lean_object* v_size_2118_; lean_object* v_k_2119_; lean_object* v_v_2120_; lean_object* v_l_2121_; lean_object* v_r_2122_; lean_object* v___x_2123_; 
v_size_2118_ = lean_ctor_get(v_x_2115_, 0);
lean_inc(v_size_2118_);
v_k_2119_ = lean_ctor_get(v_x_2115_, 1);
lean_inc(v_k_2119_);
v_v_2120_ = lean_ctor_get(v_x_2115_, 2);
lean_inc(v_v_2120_);
v_l_2121_ = lean_ctor_get(v_x_2115_, 3);
lean_inc(v_l_2121_);
v_r_2122_ = lean_ctor_get(v_x_2115_, 4);
lean_inc(v_r_2122_);
lean_dec(v_x_2115_);
v___x_2123_ = lean_apply_8(v_h__1_2117_, v_size_2118_, v_k_2119_, v_v_2120_, v_l_2121_, v_r_2122_, lean_box(0), v_x_2116_, lean_box(0));
return v___x_2123_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__3_splitter(lean_object* v_00_u03b1_2124_, lean_object* v_00_u03b2_2125_, lean_object* v_motive_2126_, lean_object* v_x_2127_, lean_object* v_x_2128_, lean_object* v_x_2129_, lean_object* v_x_2130_, lean_object* v_h__1_2131_){
_start:
{
lean_object* v_size_2132_; lean_object* v_k_2133_; lean_object* v_v_2134_; lean_object* v_l_2135_; lean_object* v_r_2136_; lean_object* v___x_2137_; 
v_size_2132_ = lean_ctor_get(v_x_2127_, 0);
lean_inc(v_size_2132_);
v_k_2133_ = lean_ctor_get(v_x_2127_, 1);
lean_inc(v_k_2133_);
v_v_2134_ = lean_ctor_get(v_x_2127_, 2);
lean_inc(v_v_2134_);
v_l_2135_ = lean_ctor_get(v_x_2127_, 3);
lean_inc(v_l_2135_);
v_r_2136_ = lean_ctor_get(v_x_2127_, 4);
lean_inc(v_r_2136_);
lean_dec(v_x_2127_);
v___x_2137_ = lean_apply_8(v_h__1_2131_, v_size_2132_, v_k_2133_, v_v_2134_, v_l_2135_, v_r_2136_, lean_box(0), v_x_2129_, lean_box(0));
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter___redArg(uint8_t v_x_2138_, lean_object* v_h__1_2139_, lean_object* v_h__2_2140_, lean_object* v_h__3_2141_){
_start:
{
switch(v_x_2138_)
{
case 0:
{
lean_object* v___x_2142_; 
lean_dec(v_h__3_2141_);
lean_dec(v_h__2_2140_);
v___x_2142_ = lean_apply_1(v_h__1_2139_, lean_box(0));
return v___x_2142_;
}
case 1:
{
lean_object* v___x_2143_; 
lean_dec(v_h__3_2141_);
lean_dec(v_h__1_2139_);
v___x_2143_ = lean_apply_1(v_h__2_2140_, lean_box(0));
return v___x_2143_;
}
default: 
{
lean_object* v___x_2144_; 
lean_dec(v_h__2_2140_);
lean_dec(v_h__1_2139_);
v___x_2144_ = lean_apply_1(v_h__3_2141_, lean_box(0));
return v___x_2144_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter___redArg___boxed(lean_object* v_x_2145_, lean_object* v_h__1_2146_, lean_object* v_h__2_2147_, lean_object* v_h__3_2148_){
_start:
{
uint8_t v_x_33__boxed_2149_; lean_object* v_res_2150_; 
v_x_33__boxed_2149_ = lean_unbox(v_x_2145_);
v_res_2150_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter___redArg(v_x_33__boxed_2149_, v_h__1_2146_, v_h__2_2147_, v_h__3_2148_);
return v_res_2150_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter(lean_object* v_motive_2151_, uint8_t v_x_2152_, lean_object* v_h__1_2153_, lean_object* v_h__2_2154_, lean_object* v_h__3_2155_){
_start:
{
switch(v_x_2152_)
{
case 0:
{
lean_object* v___x_2156_; 
lean_dec(v_h__3_2155_);
lean_dec(v_h__2_2154_);
v___x_2156_ = lean_apply_1(v_h__1_2153_, lean_box(0));
return v___x_2156_;
}
case 1:
{
lean_object* v___x_2157_; 
lean_dec(v_h__3_2155_);
lean_dec(v_h__1_2153_);
v___x_2157_ = lean_apply_1(v_h__2_2154_, lean_box(0));
return v___x_2157_;
}
default: 
{
lean_object* v___x_2158_; 
lean_dec(v_h__2_2154_);
lean_dec(v_h__1_2153_);
v___x_2158_ = lean_apply_1(v_h__3_2155_, lean_box(0));
return v___x_2158_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter___boxed(lean_object* v_motive_2159_, lean_object* v_x_2160_, lean_object* v_h__1_2161_, lean_object* v_h__2_2162_, lean_object* v_h__3_2163_){
_start:
{
uint8_t v_x_42__boxed_2164_; lean_object* v_res_2165_; 
v_x_42__boxed_2164_ = lean_unbox(v_x_2160_);
v_res_2165_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_match__1_splitter(v_motive_2159_, v_x_42__boxed_2164_, v_h__1_2161_, v_h__2_2162_, v_h__3_2163_);
return v_res_2165_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__3_splitter___redArg(lean_object* v_x_2166_, lean_object* v_x_2167_, lean_object* v_h__1_2168_, lean_object* v_h__2_2169_){
_start:
{
if (lean_obj_tag(v_x_2166_) == 0)
{
lean_object* v_size_2170_; lean_object* v_k_2171_; lean_object* v_v_2172_; lean_object* v_l_2173_; lean_object* v_r_2174_; lean_object* v___x_2175_; 
lean_dec(v_h__1_2168_);
v_size_2170_ = lean_ctor_get(v_x_2166_, 0);
lean_inc(v_size_2170_);
v_k_2171_ = lean_ctor_get(v_x_2166_, 1);
lean_inc(v_k_2171_);
v_v_2172_ = lean_ctor_get(v_x_2166_, 2);
lean_inc(v_v_2172_);
v_l_2173_ = lean_ctor_get(v_x_2166_, 3);
lean_inc(v_l_2173_);
v_r_2174_ = lean_ctor_get(v_x_2166_, 4);
lean_inc(v_r_2174_);
lean_dec_ref_known(v_x_2166_, 5);
v___x_2175_ = lean_apply_6(v_h__2_2169_, v_size_2170_, v_k_2171_, v_v_2172_, v_l_2173_, v_r_2174_, v_x_2167_);
return v___x_2175_;
}
else
{
lean_object* v___x_2176_; 
lean_dec(v_h__2_2169_);
v___x_2176_ = lean_apply_1(v_h__1_2168_, v_x_2167_);
return v___x_2176_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__3_splitter(lean_object* v_00_u03b1_2177_, lean_object* v_00_u03b2_2178_, lean_object* v_motive_2179_, lean_object* v_x_2180_, lean_object* v_x_2181_, lean_object* v_h__1_2182_, lean_object* v_h__2_2183_){
_start:
{
if (lean_obj_tag(v_x_2180_) == 0)
{
lean_object* v_size_2184_; lean_object* v_k_2185_; lean_object* v_v_2186_; lean_object* v_l_2187_; lean_object* v_r_2188_; lean_object* v___x_2189_; 
lean_dec(v_h__1_2182_);
v_size_2184_ = lean_ctor_get(v_x_2180_, 0);
lean_inc(v_size_2184_);
v_k_2185_ = lean_ctor_get(v_x_2180_, 1);
lean_inc(v_k_2185_);
v_v_2186_ = lean_ctor_get(v_x_2180_, 2);
lean_inc(v_v_2186_);
v_l_2187_ = lean_ctor_get(v_x_2180_, 3);
lean_inc(v_l_2187_);
v_r_2188_ = lean_ctor_get(v_x_2180_, 4);
lean_inc(v_r_2188_);
lean_dec_ref_known(v_x_2180_, 5);
v___x_2189_ = lean_apply_6(v_h__2_2183_, v_size_2184_, v_k_2185_, v_v_2186_, v_l_2187_, v_r_2188_, v_x_2181_);
return v___x_2189_;
}
else
{
lean_object* v___x_2190_; 
lean_dec(v_h__2_2183_);
v___x_2190_ = lean_apply_1(v_h__1_2182_, v_x_2181_);
return v___x_2190_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg(uint8_t v_x_2191_, lean_object* v_h__1_2192_, lean_object* v_h__2_2193_, lean_object* v_h__3_2194_){
_start:
{
switch(v_x_2191_)
{
case 0:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; 
lean_dec(v_h__3_2194_);
lean_dec(v_h__2_2193_);
v___x_2195_ = lean_box(0);
v___x_2196_ = lean_apply_1(v_h__1_2192_, v___x_2195_);
return v___x_2196_;
}
case 1:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; 
lean_dec(v_h__3_2194_);
lean_dec(v_h__1_2192_);
v___x_2197_ = lean_box(0);
v___x_2198_ = lean_apply_1(v_h__2_2193_, v___x_2197_);
return v___x_2198_;
}
default: 
{
lean_object* v___x_2199_; lean_object* v___x_2200_; 
lean_dec(v_h__2_2193_);
lean_dec(v_h__1_2192_);
v___x_2199_ = lean_box(0);
v___x_2200_ = lean_apply_1(v_h__3_2194_, v___x_2199_);
return v___x_2200_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg___boxed(lean_object* v_x_2201_, lean_object* v_h__1_2202_, lean_object* v_h__2_2203_, lean_object* v_h__3_2204_){
_start:
{
uint8_t v_x_33__boxed_2205_; lean_object* v_res_2206_; 
v_x_33__boxed_2205_ = lean_unbox(v_x_2201_);
v_res_2206_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg(v_x_33__boxed_2205_, v_h__1_2202_, v_h__2_2203_, v_h__3_2204_);
return v_res_2206_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter(lean_object* v_motive_2207_, uint8_t v_x_2208_, lean_object* v_h__1_2209_, lean_object* v_h__2_2210_, lean_object* v_h__3_2211_){
_start:
{
switch(v_x_2208_)
{
case 0:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
lean_dec(v_h__3_2211_);
lean_dec(v_h__2_2210_);
v___x_2212_ = lean_box(0);
v___x_2213_ = lean_apply_1(v_h__1_2209_, v___x_2212_);
return v___x_2213_;
}
case 1:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
lean_dec(v_h__3_2211_);
lean_dec(v_h__1_2209_);
v___x_2214_ = lean_box(0);
v___x_2215_ = lean_apply_1(v_h__2_2210_, v___x_2214_);
return v___x_2215_;
}
default: 
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
lean_dec(v_h__2_2210_);
lean_dec(v_h__1_2209_);
v___x_2216_ = lean_box(0);
v___x_2217_ = lean_apply_1(v_h__3_2211_, v___x_2216_);
return v___x_2217_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___boxed(lean_object* v_motive_2218_, lean_object* v_x_2219_, lean_object* v_h__1_2220_, lean_object* v_h__2_2221_, lean_object* v_h__3_2222_){
_start:
{
uint8_t v_x_48__boxed_2223_; lean_object* v_res_2224_; 
v_x_48__boxed_2223_ = lean_unbox(v_x_2219_);
v_res_2224_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter(v_motive_2218_, v_x_48__boxed_2223_, v_h__1_2220_, v_h__2_2221_, v_h__3_2222_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdxD_match__1_splitter___redArg(lean_object* v_x_2225_, lean_object* v_x_2226_, lean_object* v_x_2227_, lean_object* v_h__1_2228_, lean_object* v_h__2_2229_){
_start:
{
if (lean_obj_tag(v_x_2225_) == 0)
{
lean_object* v_size_2230_; lean_object* v_k_2231_; lean_object* v_v_2232_; lean_object* v_l_2233_; lean_object* v_r_2234_; lean_object* v___x_2235_; 
lean_dec(v_h__1_2228_);
v_size_2230_ = lean_ctor_get(v_x_2225_, 0);
lean_inc(v_size_2230_);
v_k_2231_ = lean_ctor_get(v_x_2225_, 1);
lean_inc(v_k_2231_);
v_v_2232_ = lean_ctor_get(v_x_2225_, 2);
lean_inc(v_v_2232_);
v_l_2233_ = lean_ctor_get(v_x_2225_, 3);
lean_inc(v_l_2233_);
v_r_2234_ = lean_ctor_get(v_x_2225_, 4);
lean_inc(v_r_2234_);
lean_dec_ref_known(v_x_2225_, 5);
v___x_2235_ = lean_apply_7(v_h__2_2229_, v_size_2230_, v_k_2231_, v_v_2232_, v_l_2233_, v_r_2234_, v_x_2226_, v_x_2227_);
return v___x_2235_;
}
else
{
lean_object* v___x_2236_; 
lean_dec(v_h__2_2229_);
v___x_2236_ = lean_apply_2(v_h__1_2228_, v_x_2226_, v_x_2227_);
return v___x_2236_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_entryAtIdxD_match__1_splitter(lean_object* v_00_u03b1_2237_, lean_object* v_00_u03b2_2238_, lean_object* v_motive_2239_, lean_object* v_x_2240_, lean_object* v_x_2241_, lean_object* v_x_2242_, lean_object* v_h__1_2243_, lean_object* v_h__2_2244_){
_start:
{
if (lean_obj_tag(v_x_2240_) == 0)
{
lean_object* v_size_2245_; lean_object* v_k_2246_; lean_object* v_v_2247_; lean_object* v_l_2248_; lean_object* v_r_2249_; lean_object* v___x_2250_; 
lean_dec(v_h__1_2243_);
v_size_2245_ = lean_ctor_get(v_x_2240_, 0);
lean_inc(v_size_2245_);
v_k_2246_ = lean_ctor_get(v_x_2240_, 1);
lean_inc(v_k_2246_);
v_v_2247_ = lean_ctor_get(v_x_2240_, 2);
lean_inc(v_v_2247_);
v_l_2248_ = lean_ctor_get(v_x_2240_, 3);
lean_inc(v_l_2248_);
v_r_2249_ = lean_ctor_get(v_x_2240_, 4);
lean_inc(v_r_2249_);
lean_dec_ref_known(v_x_2240_, 5);
v___x_2250_ = lean_apply_7(v_h__2_2244_, v_size_2245_, v_k_2246_, v_v_2247_, v_l_2248_, v_r_2249_, v_x_2241_, v_x_2242_);
return v___x_2250_;
}
else
{
lean_object* v___x_2251_; 
lean_dec(v_h__2_2244_);
v___x_2251_ = lean_apply_2(v_h__1_2243_, v_x_2241_, v_x_2242_);
return v___x_2251_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_keyAtIdxD_match__1_splitter___redArg(lean_object* v_x_2252_, lean_object* v_x_2253_, lean_object* v_x_2254_, lean_object* v_h__1_2255_, lean_object* v_h__2_2256_){
_start:
{
if (lean_obj_tag(v_x_2252_) == 0)
{
lean_object* v_size_2257_; lean_object* v_k_2258_; lean_object* v_v_2259_; lean_object* v_l_2260_; lean_object* v_r_2261_; lean_object* v___x_2262_; 
lean_dec(v_h__1_2255_);
v_size_2257_ = lean_ctor_get(v_x_2252_, 0);
lean_inc(v_size_2257_);
v_k_2258_ = lean_ctor_get(v_x_2252_, 1);
lean_inc(v_k_2258_);
v_v_2259_ = lean_ctor_get(v_x_2252_, 2);
lean_inc(v_v_2259_);
v_l_2260_ = lean_ctor_get(v_x_2252_, 3);
lean_inc(v_l_2260_);
v_r_2261_ = lean_ctor_get(v_x_2252_, 4);
lean_inc(v_r_2261_);
lean_dec_ref_known(v_x_2252_, 5);
v___x_2262_ = lean_apply_7(v_h__2_2256_, v_size_2257_, v_k_2258_, v_v_2259_, v_l_2260_, v_r_2261_, v_x_2253_, v_x_2254_);
return v___x_2262_;
}
else
{
lean_object* v___x_2263_; 
lean_dec(v_h__2_2256_);
v___x_2263_ = lean_apply_2(v_h__1_2255_, v_x_2253_, v_x_2254_);
return v___x_2263_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_keyAtIdxD_match__1_splitter(lean_object* v_00_u03b1_2264_, lean_object* v_00_u03b2_2265_, lean_object* v_motive_2266_, lean_object* v_x_2267_, lean_object* v_x_2268_, lean_object* v_x_2269_, lean_object* v_h__1_2270_, lean_object* v_h__2_2271_){
_start:
{
if (lean_obj_tag(v_x_2267_) == 0)
{
lean_object* v_size_2272_; lean_object* v_k_2273_; lean_object* v_v_2274_; lean_object* v_l_2275_; lean_object* v_r_2276_; lean_object* v___x_2277_; 
lean_dec(v_h__1_2270_);
v_size_2272_ = lean_ctor_get(v_x_2267_, 0);
lean_inc(v_size_2272_);
v_k_2273_ = lean_ctor_get(v_x_2267_, 1);
lean_inc(v_k_2273_);
v_v_2274_ = lean_ctor_get(v_x_2267_, 2);
lean_inc(v_v_2274_);
v_l_2275_ = lean_ctor_get(v_x_2267_, 3);
lean_inc(v_l_2275_);
v_r_2276_ = lean_ctor_get(v_x_2267_, 4);
lean_inc(v_r_2276_);
lean_dec_ref_known(v_x_2267_, 5);
v___x_2277_ = lean_apply_7(v_h__2_2271_, v_size_2272_, v_k_2273_, v_v_2274_, v_l_2275_, v_r_2276_, v_x_2268_, v_x_2269_);
return v___x_2277_;
}
else
{
lean_object* v___x_2278_; 
lean_dec(v_h__2_2271_);
v___x_2278_ = lean_apply_2(v_h__1_2270_, v_x_2268_, v_x_2269_);
return v___x_2278_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0(lean_object* v_x_2279_, lean_object* v_c_2280_, lean_object* v_x_2281_, lean_object* v_r_2282_){
_start:
{
if (lean_obj_tag(v_c_2280_) == 0)
{
lean_object* v___x_2283_; 
v___x_2283_ = l_List_head_x3f___redArg(v_r_2282_);
return v___x_2283_;
}
else
{
lean_object* v_val_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2291_; 
v_val_2284_ = lean_ctor_get(v_c_2280_, 0);
v_isSharedCheck_2291_ = !lean_is_exclusive(v_c_2280_);
if (v_isSharedCheck_2291_ == 0)
{
v___x_2286_ = v_c_2280_;
v_isShared_2287_ = v_isSharedCheck_2291_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_val_2284_);
lean_dec(v_c_2280_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2291_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2289_; 
if (v_isShared_2287_ == 0)
{
v___x_2289_ = v___x_2286_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_val_2284_);
v___x_2289_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
return v___x_2289_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0___boxed(lean_object* v_x_2292_, lean_object* v_c_2293_, lean_object* v_x_2294_, lean_object* v_r_2295_){
_start:
{
lean_object* v_res_2296_; 
v_res_2296_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0(v_x_2292_, v_c_2293_, v_x_2294_, v_r_2295_);
lean_dec(v_r_2295_);
lean_dec(v_x_2292_);
return v_res_2296_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg(lean_object* v_inst_2298_, lean_object* v_k_2299_, lean_object* v_t_2300_){
_start:
{
lean_object* v___f_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___f_2301_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___closed__0));
v___x_2302_ = lean_apply_1(v_inst_2298_, v_k_2299_);
v___x_2303_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___x_2302_, v_t_2300_, v___f_2301_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098(lean_object* v_00_u03b1_2304_, lean_object* v_00_u03b2_2305_, lean_object* v_inst_2306_, lean_object* v_k_2307_, lean_object* v_t_2308_){
_start:
{
lean_object* v___x_2309_; 
v___x_2309_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg(v_inst_2306_, v_k_2307_, v_t_2308_);
return v___x_2309_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0(lean_object* v_x_2310_, lean_object* v_x_2311_){
_start:
{
switch(lean_obj_tag(v_x_2311_))
{
case 0:
{
lean_object* v_a_2312_; lean_object* v_a_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; 
v_a_2312_ = lean_ctor_get(v_x_2311_, 0);
lean_inc(v_a_2312_);
v_a_2313_ = lean_ctor_get(v_x_2311_, 1);
lean_inc(v_a_2313_);
lean_dec_ref_known(v_x_2311_, 3);
v___x_2314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2314_, 0, v_a_2312_);
lean_ctor_set(v___x_2314_, 1, v_a_2313_);
v___x_2315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2314_);
return v___x_2315_;
}
case 1:
{
lean_object* v_a_2316_; 
v_a_2316_ = lean_ctor_get(v_x_2311_, 1);
lean_inc(v_a_2316_);
if (lean_obj_tag(v_a_2316_) == 0)
{
lean_object* v_a_2317_; lean_object* v___x_2318_; 
v_a_2317_ = lean_ctor_get(v_x_2311_, 2);
lean_inc(v_a_2317_);
lean_dec_ref_known(v_x_2311_, 3);
v___x_2318_ = l_List_head_x3f___redArg(v_a_2317_);
lean_dec(v_a_2317_);
if (lean_obj_tag(v___x_2318_) == 0)
{
lean_inc(v_x_2310_);
return v_x_2310_;
}
else
{
return v___x_2318_;
}
}
else
{
lean_object* v_val_2319_; lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2326_; 
lean_dec_ref_known(v_x_2311_, 3);
v_val_2319_ = lean_ctor_get(v_a_2316_, 0);
v_isSharedCheck_2326_ = !lean_is_exclusive(v_a_2316_);
if (v_isSharedCheck_2326_ == 0)
{
v___x_2321_ = v_a_2316_;
v_isShared_2322_ = v_isSharedCheck_2326_;
goto v_resetjp_2320_;
}
else
{
lean_inc(v_val_2319_);
lean_dec(v_a_2316_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2326_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v___x_2324_; 
if (v_isShared_2322_ == 0)
{
v___x_2324_ = v___x_2321_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v_val_2319_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
return v___x_2324_;
}
}
}
}
default: 
{
lean_dec_ref_known(v_x_2311_, 3);
lean_inc(v_x_2310_);
return v_x_2310_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0___boxed(lean_object* v_x_2327_, lean_object* v_x_2328_){
_start:
{
lean_object* v_res_2329_; 
v_res_2329_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0(v_x_2327_, v_x_2328_);
lean_dec(v_x_2327_);
return v_res_2329_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg(lean_object* v_inst_2331_, lean_object* v_k_2332_, lean_object* v_t_2333_){
_start:
{
lean_object* v___f_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___f_2334_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___closed__0));
v___x_2335_ = lean_apply_1(v_inst_2331_, v_k_2332_);
v___x_2336_ = lean_box(0);
v___x_2337_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___x_2335_, v___x_2336_, v___f_2334_, v_t_2333_);
return v___x_2337_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27(lean_object* v_00_u03b1_2338_, lean_object* v_00_u03b2_2339_, lean_object* v_inst_2340_, lean_object* v_k_2341_, lean_object* v_t_2342_){
_start:
{
lean_object* v___x_2343_; 
v___x_2343_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg(v_inst_2340_, v_k_2341_, v_t_2342_);
return v___x_2343_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0(lean_object* v_inst_2344_, lean_object* v_k_2345_, lean_object* v_k_x27_2346_){
_start:
{
lean_object* v___x_2347_; uint8_t v___x_2348_; 
v___x_2347_ = lean_apply_2(v_inst_2344_, v_k_2345_, v_k_x27_2346_);
v___x_2348_ = lean_unbox(v___x_2347_);
if (v___x_2348_ == 1)
{
uint8_t v___x_2349_; 
v___x_2349_ = 2;
return v___x_2349_;
}
else
{
uint8_t v___x_2350_; 
v___x_2350_ = lean_unbox(v___x_2347_);
return v___x_2350_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed(lean_object* v_inst_2351_, lean_object* v_k_2352_, lean_object* v_k_x27_2353_){
_start:
{
uint8_t v_res_2354_; lean_object* v_r_2355_; 
v_res_2354_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0(v_inst_2351_, v_k_2352_, v_k_x27_2353_);
v_r_2355_ = lean_box(v_res_2354_);
return v_r_2355_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg(lean_object* v_inst_2356_, lean_object* v_k_2357_, lean_object* v_t_2358_){
_start:
{
lean_object* v___f_2359_; lean_object* v___f_2360_; lean_object* v___x_2361_; 
v___f_2359_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2359_, 0, v_inst_2356_);
lean_closure_set(v___f_2359_, 1, v_k_2357_);
v___f_2360_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0));
v___x_2361_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___f_2359_, v_t_2358_, v___f_2360_);
return v___x_2361_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098(lean_object* v_00_u03b1_2362_, lean_object* v_00_u03b2_2363_, lean_object* v_inst_2364_, lean_object* v_k_2365_, lean_object* v_t_2366_){
_start:
{
lean_object* v___x_2367_; 
v___x_2367_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg(v_inst_2364_, v_k_2365_, v_t_2366_);
return v___x_2367_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1(lean_object* v_x_2368_, lean_object* v_x_2369_){
_start:
{
switch(lean_obj_tag(v_x_2369_))
{
case 0:
{
lean_object* v_a_2370_; lean_object* v_a_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; 
v_a_2370_ = lean_ctor_get(v_x_2369_, 0);
v_a_2371_ = lean_ctor_get(v_x_2369_, 1);
lean_inc(v_a_2371_);
lean_inc(v_a_2370_);
v___x_2372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2372_, 0, v_a_2370_);
lean_ctor_set(v___x_2372_, 1, v_a_2371_);
v___x_2373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2373_, 0, v___x_2372_);
return v___x_2373_;
}
case 1:
{
lean_object* v_a_2374_; lean_object* v___x_2375_; 
v_a_2374_ = lean_ctor_get(v_x_2369_, 2);
v___x_2375_ = l_List_head_x3f___redArg(v_a_2374_);
if (lean_obj_tag(v___x_2375_) == 0)
{
lean_inc(v_x_2368_);
return v_x_2368_;
}
else
{
return v___x_2375_;
}
}
default: 
{
lean_inc(v_x_2368_);
return v_x_2368_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1___boxed(lean_object* v_x_2376_, lean_object* v_x_2377_){
_start:
{
lean_object* v_res_2378_; 
v_res_2378_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1(v_x_2376_, v_x_2377_);
lean_dec_ref(v_x_2377_);
lean_dec(v_x_2376_);
return v_res_2378_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg(lean_object* v_inst_2380_, lean_object* v_k_2381_, lean_object* v_t_2382_){
_start:
{
lean_object* v___f_2383_; lean_object* v___f_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; 
v___f_2383_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2383_, 0, v_inst_2380_);
lean_closure_set(v___f_2383_, 1, v_k_2381_);
v___f_2384_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___closed__0));
v___x_2385_ = lean_box(0);
v___x_2386_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___f_2383_, v___x_2385_, v___f_2384_, v_t_2382_);
return v___x_2386_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27(lean_object* v_00_u03b1_2387_, lean_object* v_00_u03b2_2388_, lean_object* v_inst_2389_, lean_object* v_k_2390_, lean_object* v_t_2391_){
_start:
{
lean_object* v___x_2392_; 
v___x_2392_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg(v_inst_2389_, v_k_2390_, v_t_2391_);
return v___x_2392_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter___redArg(uint8_t v_x_2393_, lean_object* v_h__1_2394_, lean_object* v_h__2_2395_){
_start:
{
if (v_x_2393_ == 0)
{
lean_object* v___x_2396_; lean_object* v___x_2397_; 
lean_dec(v_h__2_2395_);
v___x_2396_ = lean_box(0);
v___x_2397_ = lean_apply_1(v_h__1_2394_, v___x_2396_);
return v___x_2397_;
}
else
{
lean_object* v___x_2398_; lean_object* v___x_2399_; 
lean_dec(v_h__1_2394_);
v___x_2398_ = lean_box(v_x_2393_);
v___x_2399_ = lean_apply_2(v_h__2_2395_, v___x_2398_, lean_box(0));
return v___x_2399_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter___redArg___boxed(lean_object* v_x_2400_, lean_object* v_h__1_2401_, lean_object* v_h__2_2402_){
_start:
{
uint8_t v_x_17__boxed_2403_; lean_object* v_res_2404_; 
v_x_17__boxed_2403_ = lean_unbox(v_x_2400_);
v_res_2404_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter___redArg(v_x_17__boxed_2403_, v_h__1_2401_, v_h__2_2402_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter(lean_object* v_motive_2405_, uint8_t v_x_2406_, lean_object* v_h__1_2407_, lean_object* v_h__2_2408_){
_start:
{
if (v_x_2406_ == 0)
{
lean_object* v___x_2409_; lean_object* v___x_2410_; 
lean_dec(v_h__2_2408_);
v___x_2409_ = lean_box(0);
v___x_2410_ = lean_apply_1(v_h__1_2407_, v___x_2409_);
return v___x_2410_;
}
else
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
lean_dec(v_h__1_2407_);
v___x_2411_ = lean_box(v_x_2406_);
v___x_2412_ = lean_apply_2(v_h__2_2408_, v___x_2411_, lean_box(0));
return v___x_2412_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter___boxed(lean_object* v_motive_2413_, lean_object* v_x_2414_, lean_object* v_h__1_2415_, lean_object* v_h__2_2416_){
_start:
{
uint8_t v_x_29__boxed_2417_; lean_object* v_res_2418_; 
v_x_29__boxed_2417_ = lean_unbox(v_x_2414_);
v_res_2418_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go_match__1_splitter(v_motive_2413_, v_x_29__boxed_2417_, v_h__1_2415_, v_h__2_2416_);
return v_res_2418_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter___redArg(uint8_t v_x_2419_, lean_object* v_h__1_2420_, lean_object* v_h__2_2421_){
_start:
{
if (v_x_2419_ == 2)
{
lean_object* v___x_2422_; lean_object* v___x_2423_; 
lean_dec(v_h__2_2421_);
v___x_2422_ = lean_box(0);
v___x_2423_ = lean_apply_1(v_h__1_2420_, v___x_2422_);
return v___x_2423_;
}
else
{
lean_object* v___x_2424_; lean_object* v___x_2425_; 
lean_dec(v_h__1_2420_);
v___x_2424_ = lean_box(v_x_2419_);
v___x_2425_ = lean_apply_2(v_h__2_2421_, v___x_2424_, lean_box(0));
return v___x_2425_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter___redArg___boxed(lean_object* v_x_2426_, lean_object* v_h__1_2427_, lean_object* v_h__2_2428_){
_start:
{
uint8_t v_x_16__boxed_2429_; lean_object* v_res_2430_; 
v_x_16__boxed_2429_ = lean_unbox(v_x_2426_);
v_res_2430_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter___redArg(v_x_16__boxed_2429_, v_h__1_2427_, v_h__2_2428_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter(lean_object* v_motive_2431_, uint8_t v_x_2432_, lean_object* v_h__1_2433_, lean_object* v_h__2_2434_){
_start:
{
if (v_x_2432_ == 2)
{
lean_object* v___x_2435_; lean_object* v___x_2436_; 
lean_dec(v_h__2_2434_);
v___x_2435_ = lean_box(0);
v___x_2436_ = lean_apply_1(v_h__1_2433_, v___x_2435_);
return v___x_2436_;
}
else
{
lean_object* v___x_2437_; lean_object* v___x_2438_; 
lean_dec(v_h__1_2433_);
v___x_2437_ = lean_box(v_x_2432_);
v___x_2438_ = lean_apply_2(v_h__2_2434_, v___x_2437_, lean_box(0));
return v___x_2438_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter___boxed(lean_object* v_motive_2439_, lean_object* v_x_2440_, lean_object* v_h__1_2441_, lean_object* v_h__2_2442_){
_start:
{
uint8_t v_x_27__boxed_2443_; lean_object* v_res_2444_; 
v_x_27__boxed_2443_ = lean_unbox(v_x_2440_);
v_res_2444_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go_match__1_splitter(v_motive_2439_, v_x_27__boxed_2443_, v_h__1_2441_, v_h__2_2442_);
return v_res_2444_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter___redArg(uint8_t v_x_2445_, lean_object* v_h__1_2446_, lean_object* v_h__2_2447_, lean_object* v_h__3_2448_){
_start:
{
switch(v_x_2445_)
{
case 0:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; 
lean_dec(v_h__3_2448_);
lean_dec(v_h__2_2447_);
v___x_2449_ = lean_box(0);
v___x_2450_ = lean_apply_1(v_h__1_2446_, v___x_2449_);
return v___x_2450_;
}
case 1:
{
lean_object* v___x_2451_; lean_object* v___x_2452_; 
lean_dec(v_h__3_2448_);
lean_dec(v_h__1_2446_);
v___x_2451_ = lean_box(0);
v___x_2452_ = lean_apply_1(v_h__2_2447_, v___x_2451_);
return v___x_2452_;
}
default: 
{
lean_object* v___x_2453_; lean_object* v___x_2454_; 
lean_dec(v_h__2_2447_);
lean_dec(v_h__1_2446_);
v___x_2453_ = lean_box(0);
v___x_2454_ = lean_apply_1(v_h__3_2448_, v___x_2453_);
return v___x_2454_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter___redArg___boxed(lean_object* v_x_2455_, lean_object* v_h__1_2456_, lean_object* v_h__2_2457_, lean_object* v_h__3_2458_){
_start:
{
uint8_t v_x_33__boxed_2459_; lean_object* v_res_2460_; 
v_x_33__boxed_2459_ = lean_unbox(v_x_2455_);
v_res_2460_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter___redArg(v_x_33__boxed_2459_, v_h__1_2456_, v_h__2_2457_, v_h__3_2458_);
return v_res_2460_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter(lean_object* v_motive_2461_, uint8_t v_x_2462_, lean_object* v_h__1_2463_, lean_object* v_h__2_2464_, lean_object* v_h__3_2465_){
_start:
{
switch(v_x_2462_)
{
case 0:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; 
lean_dec(v_h__3_2465_);
lean_dec(v_h__2_2464_);
v___x_2466_ = lean_box(0);
v___x_2467_ = lean_apply_1(v_h__1_2463_, v___x_2466_);
return v___x_2467_;
}
case 1:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; 
lean_dec(v_h__3_2465_);
lean_dec(v_h__1_2463_);
v___x_2468_ = lean_box(0);
v___x_2469_ = lean_apply_1(v_h__2_2464_, v___x_2468_);
return v___x_2469_;
}
default: 
{
lean_object* v___x_2470_; lean_object* v___x_2471_; 
lean_dec(v_h__2_2464_);
lean_dec(v_h__1_2463_);
v___x_2470_ = lean_box(0);
v___x_2471_ = lean_apply_1(v_h__3_2465_, v___x_2470_);
return v___x_2471_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter___boxed(lean_object* v_motive_2472_, lean_object* v_x_2473_, lean_object* v_h__1_2474_, lean_object* v_h__2_2475_, lean_object* v_h__3_2476_){
_start:
{
uint8_t v_x_48__boxed_2477_; lean_object* v_res_2478_; 
v_x_48__boxed_2477_ = lean_unbox(v_x_2473_);
v_res_2478_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Ordering_swap_match__1_splitter(v_motive_2472_, v_x_48__boxed_2477_, v_h__1_2474_, v_h__2_2475_, v_h__3_2476_);
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGE_match__1_splitter___redArg(lean_object* v_x_2479_, lean_object* v_h__1_2480_, lean_object* v_h__2_2481_){
_start:
{
if (lean_obj_tag(v_x_2479_) == 0)
{
lean_object* v_size_2482_; lean_object* v_k_2483_; lean_object* v_v_2484_; lean_object* v_l_2485_; lean_object* v_r_2486_; lean_object* v___x_2487_; 
lean_dec(v_h__1_2480_);
v_size_2482_ = lean_ctor_get(v_x_2479_, 0);
lean_inc(v_size_2482_);
v_k_2483_ = lean_ctor_get(v_x_2479_, 1);
lean_inc(v_k_2483_);
v_v_2484_ = lean_ctor_get(v_x_2479_, 2);
lean_inc(v_v_2484_);
v_l_2485_ = lean_ctor_get(v_x_2479_, 3);
lean_inc(v_l_2485_);
v_r_2486_ = lean_ctor_get(v_x_2479_, 4);
lean_inc(v_r_2486_);
lean_dec_ref_known(v_x_2479_, 5);
v___x_2487_ = lean_apply_7(v_h__2_2481_, v_size_2482_, v_k_2483_, v_v_2484_, v_l_2485_, v_r_2486_, lean_box(0), lean_box(0));
return v___x_2487_;
}
else
{
lean_object* v___x_2488_; 
lean_dec(v_h__2_2481_);
v___x_2488_ = lean_apply_2(v_h__1_2480_, lean_box(0), lean_box(0));
return v___x_2488_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGE_match__1_splitter(lean_object* v_00_u03b1_2489_, lean_object* v_00_u03b2_2490_, lean_object* v_inst_2491_, lean_object* v_k_2492_, lean_object* v_motive_2493_, lean_object* v_x_2494_, lean_object* v_x_2495_, lean_object* v_x_2496_, lean_object* v_h__1_2497_, lean_object* v_h__2_2498_){
_start:
{
if (lean_obj_tag(v_x_2494_) == 0)
{
lean_object* v_size_2499_; lean_object* v_k_2500_; lean_object* v_v_2501_; lean_object* v_l_2502_; lean_object* v_r_2503_; lean_object* v___x_2504_; 
lean_dec(v_h__1_2497_);
v_size_2499_ = lean_ctor_get(v_x_2494_, 0);
lean_inc(v_size_2499_);
v_k_2500_ = lean_ctor_get(v_x_2494_, 1);
lean_inc(v_k_2500_);
v_v_2501_ = lean_ctor_get(v_x_2494_, 2);
lean_inc(v_v_2501_);
v_l_2502_ = lean_ctor_get(v_x_2494_, 3);
lean_inc(v_l_2502_);
v_r_2503_ = lean_ctor_get(v_x_2494_, 4);
lean_inc(v_r_2503_);
lean_dec_ref_known(v_x_2494_, 5);
v___x_2504_ = lean_apply_7(v_h__2_2498_, v_size_2499_, v_k_2500_, v_v_2501_, v_l_2502_, v_r_2503_, lean_box(0), lean_box(0));
return v___x_2504_;
}
else
{
lean_object* v___x_2505_; 
lean_dec(v_h__2_2498_);
v___x_2505_ = lean_apply_2(v_h__1_2497_, lean_box(0), lean_box(0));
return v___x_2505_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGE_match__1_splitter___boxed(lean_object* v_00_u03b1_2506_, lean_object* v_00_u03b2_2507_, lean_object* v_inst_2508_, lean_object* v_k_2509_, lean_object* v_motive_2510_, lean_object* v_x_2511_, lean_object* v_x_2512_, lean_object* v_x_2513_, lean_object* v_h__1_2514_, lean_object* v_h__2_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGE_match__1_splitter(v_00_u03b1_2506_, v_00_u03b2_2507_, v_inst_2508_, v_k_2509_, v_motive_2510_, v_x_2511_, v_x_2512_, v_x_2513_, v_h__1_2514_, v_h__2_2515_);
lean_dec(v_k_2509_);
lean_dec_ref(v_inst_2508_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_match__1_splitter___redArg(lean_object* v_x_2517_, lean_object* v_h__1_2518_, lean_object* v_h__2_2519_){
_start:
{
if (lean_obj_tag(v_x_2517_) == 0)
{
lean_object* v_size_2520_; lean_object* v_k_2521_; lean_object* v_v_2522_; lean_object* v_l_2523_; lean_object* v_r_2524_; lean_object* v___x_2525_; 
lean_dec(v_h__1_2518_);
v_size_2520_ = lean_ctor_get(v_x_2517_, 0);
lean_inc(v_size_2520_);
v_k_2521_ = lean_ctor_get(v_x_2517_, 1);
lean_inc(v_k_2521_);
v_v_2522_ = lean_ctor_get(v_x_2517_, 2);
lean_inc(v_v_2522_);
v_l_2523_ = lean_ctor_get(v_x_2517_, 3);
lean_inc(v_l_2523_);
v_r_2524_ = lean_ctor_get(v_x_2517_, 4);
lean_inc(v_r_2524_);
lean_dec_ref_known(v_x_2517_, 5);
v___x_2525_ = lean_apply_7(v_h__2_2519_, v_size_2520_, v_k_2521_, v_v_2522_, v_l_2523_, v_r_2524_, lean_box(0), lean_box(0));
return v___x_2525_;
}
else
{
lean_object* v___x_2526_; 
lean_dec(v_h__2_2519_);
v___x_2526_ = lean_apply_2(v_h__1_2518_, lean_box(0), lean_box(0));
return v___x_2526_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_match__1_splitter(lean_object* v_00_u03b1_2527_, lean_object* v_00_u03b2_2528_, lean_object* v_inst_2529_, lean_object* v_k_2530_, lean_object* v_motive_2531_, lean_object* v_x_2532_, lean_object* v_x_2533_, lean_object* v_x_2534_, lean_object* v_h__1_2535_, lean_object* v_h__2_2536_){
_start:
{
if (lean_obj_tag(v_x_2532_) == 0)
{
lean_object* v_size_2537_; lean_object* v_k_2538_; lean_object* v_v_2539_; lean_object* v_l_2540_; lean_object* v_r_2541_; lean_object* v___x_2542_; 
lean_dec(v_h__1_2535_);
v_size_2537_ = lean_ctor_get(v_x_2532_, 0);
lean_inc(v_size_2537_);
v_k_2538_ = lean_ctor_get(v_x_2532_, 1);
lean_inc(v_k_2538_);
v_v_2539_ = lean_ctor_get(v_x_2532_, 2);
lean_inc(v_v_2539_);
v_l_2540_ = lean_ctor_get(v_x_2532_, 3);
lean_inc(v_l_2540_);
v_r_2541_ = lean_ctor_get(v_x_2532_, 4);
lean_inc(v_r_2541_);
lean_dec_ref_known(v_x_2532_, 5);
v___x_2542_ = lean_apply_7(v_h__2_2536_, v_size_2537_, v_k_2538_, v_v_2539_, v_l_2540_, v_r_2541_, lean_box(0), lean_box(0));
return v___x_2542_;
}
else
{
lean_object* v___x_2543_; 
lean_dec(v_h__2_2536_);
v___x_2543_ = lean_apply_2(v_h__1_2535_, lean_box(0), lean_box(0));
return v___x_2543_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_match__1_splitter___boxed(lean_object* v_00_u03b1_2544_, lean_object* v_00_u03b2_2545_, lean_object* v_inst_2546_, lean_object* v_k_2547_, lean_object* v_motive_2548_, lean_object* v_x_2549_, lean_object* v_x_2550_, lean_object* v_x_2551_, lean_object* v_h__1_2552_, lean_object* v_h__2_2553_){
_start:
{
lean_object* v_res_2554_; 
v_res_2554_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryGT_match__1_splitter(v_00_u03b1_2544_, v_00_u03b2_2545_, v_inst_2546_, v_k_2547_, v_motive_2548_, v_x_2549_, v_x_2550_, v_x_2551_, v_h__1_2552_, v_h__2_2553_);
lean_dec(v_k_2547_);
lean_dec_ref(v_inst_2546_);
return v_res_2554_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLE_match__3_splitter___redArg(lean_object* v_x_2555_, lean_object* v_h__1_2556_, lean_object* v_h__2_2557_){
_start:
{
if (lean_obj_tag(v_x_2555_) == 0)
{
lean_object* v_size_2558_; lean_object* v_k_2559_; lean_object* v_v_2560_; lean_object* v_l_2561_; lean_object* v_r_2562_; lean_object* v___x_2563_; 
lean_dec(v_h__1_2556_);
v_size_2558_ = lean_ctor_get(v_x_2555_, 0);
lean_inc(v_size_2558_);
v_k_2559_ = lean_ctor_get(v_x_2555_, 1);
lean_inc(v_k_2559_);
v_v_2560_ = lean_ctor_get(v_x_2555_, 2);
lean_inc(v_v_2560_);
v_l_2561_ = lean_ctor_get(v_x_2555_, 3);
lean_inc(v_l_2561_);
v_r_2562_ = lean_ctor_get(v_x_2555_, 4);
lean_inc(v_r_2562_);
lean_dec_ref_known(v_x_2555_, 5);
v___x_2563_ = lean_apply_7(v_h__2_2557_, v_size_2558_, v_k_2559_, v_v_2560_, v_l_2561_, v_r_2562_, lean_box(0), lean_box(0));
return v___x_2563_;
}
else
{
lean_object* v___x_2564_; 
lean_dec(v_h__2_2557_);
v___x_2564_ = lean_apply_2(v_h__1_2556_, lean_box(0), lean_box(0));
return v___x_2564_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLE_match__3_splitter(lean_object* v_00_u03b1_2565_, lean_object* v_00_u03b2_2566_, lean_object* v_inst_2567_, lean_object* v_k_2568_, lean_object* v_motive_2569_, lean_object* v_x_2570_, lean_object* v_x_2571_, lean_object* v_x_2572_, lean_object* v_h__1_2573_, lean_object* v_h__2_2574_){
_start:
{
if (lean_obj_tag(v_x_2570_) == 0)
{
lean_object* v_size_2575_; lean_object* v_k_2576_; lean_object* v_v_2577_; lean_object* v_l_2578_; lean_object* v_r_2579_; lean_object* v___x_2580_; 
lean_dec(v_h__1_2573_);
v_size_2575_ = lean_ctor_get(v_x_2570_, 0);
lean_inc(v_size_2575_);
v_k_2576_ = lean_ctor_get(v_x_2570_, 1);
lean_inc(v_k_2576_);
v_v_2577_ = lean_ctor_get(v_x_2570_, 2);
lean_inc(v_v_2577_);
v_l_2578_ = lean_ctor_get(v_x_2570_, 3);
lean_inc(v_l_2578_);
v_r_2579_ = lean_ctor_get(v_x_2570_, 4);
lean_inc(v_r_2579_);
lean_dec_ref_known(v_x_2570_, 5);
v___x_2580_ = lean_apply_7(v_h__2_2574_, v_size_2575_, v_k_2576_, v_v_2577_, v_l_2578_, v_r_2579_, lean_box(0), lean_box(0));
return v___x_2580_;
}
else
{
lean_object* v___x_2581_; 
lean_dec(v_h__2_2574_);
v___x_2581_ = lean_apply_2(v_h__1_2573_, lean_box(0), lean_box(0));
return v___x_2581_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLE_match__3_splitter___boxed(lean_object* v_00_u03b1_2582_, lean_object* v_00_u03b2_2583_, lean_object* v_inst_2584_, lean_object* v_k_2585_, lean_object* v_motive_2586_, lean_object* v_x_2587_, lean_object* v_x_2588_, lean_object* v_x_2589_, lean_object* v_h__1_2590_, lean_object* v_h__2_2591_){
_start:
{
lean_object* v_res_2592_; 
v_res_2592_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLE_match__3_splitter(v_00_u03b1_2582_, v_00_u03b2_2583_, v_inst_2584_, v_k_2585_, v_motive_2586_, v_x_2587_, v_x_2588_, v_x_2589_, v_h__1_2590_, v_h__2_2591_);
lean_dec(v_k_2585_);
lean_dec_ref(v_inst_2584_);
return v_res_2592_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_match__1_splitter___redArg(lean_object* v_x_2593_, lean_object* v_h__1_2594_, lean_object* v_h__2_2595_){
_start:
{
if (lean_obj_tag(v_x_2593_) == 0)
{
lean_object* v_size_2596_; lean_object* v_k_2597_; lean_object* v_v_2598_; lean_object* v_l_2599_; lean_object* v_r_2600_; lean_object* v___x_2601_; 
lean_dec(v_h__1_2594_);
v_size_2596_ = lean_ctor_get(v_x_2593_, 0);
lean_inc(v_size_2596_);
v_k_2597_ = lean_ctor_get(v_x_2593_, 1);
lean_inc(v_k_2597_);
v_v_2598_ = lean_ctor_get(v_x_2593_, 2);
lean_inc(v_v_2598_);
v_l_2599_ = lean_ctor_get(v_x_2593_, 3);
lean_inc(v_l_2599_);
v_r_2600_ = lean_ctor_get(v_x_2593_, 4);
lean_inc(v_r_2600_);
lean_dec_ref_known(v_x_2593_, 5);
v___x_2601_ = lean_apply_7(v_h__2_2595_, v_size_2596_, v_k_2597_, v_v_2598_, v_l_2599_, v_r_2600_, lean_box(0), lean_box(0));
return v___x_2601_;
}
else
{
lean_object* v___x_2602_; 
lean_dec(v_h__2_2595_);
v___x_2602_ = lean_apply_2(v_h__1_2594_, lean_box(0), lean_box(0));
return v___x_2602_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_match__1_splitter(lean_object* v_00_u03b1_2603_, lean_object* v_00_u03b2_2604_, lean_object* v_inst_2605_, lean_object* v_k_2606_, lean_object* v_motive_2607_, lean_object* v_x_2608_, lean_object* v_x_2609_, lean_object* v_x_2610_, lean_object* v_h__1_2611_, lean_object* v_h__2_2612_){
_start:
{
if (lean_obj_tag(v_x_2608_) == 0)
{
lean_object* v_size_2613_; lean_object* v_k_2614_; lean_object* v_v_2615_; lean_object* v_l_2616_; lean_object* v_r_2617_; lean_object* v___x_2618_; 
lean_dec(v_h__1_2611_);
v_size_2613_ = lean_ctor_get(v_x_2608_, 0);
lean_inc(v_size_2613_);
v_k_2614_ = lean_ctor_get(v_x_2608_, 1);
lean_inc(v_k_2614_);
v_v_2615_ = lean_ctor_get(v_x_2608_, 2);
lean_inc(v_v_2615_);
v_l_2616_ = lean_ctor_get(v_x_2608_, 3);
lean_inc(v_l_2616_);
v_r_2617_ = lean_ctor_get(v_x_2608_, 4);
lean_inc(v_r_2617_);
lean_dec_ref_known(v_x_2608_, 5);
v___x_2618_ = lean_apply_7(v_h__2_2612_, v_size_2613_, v_k_2614_, v_v_2615_, v_l_2616_, v_r_2617_, lean_box(0), lean_box(0));
return v___x_2618_;
}
else
{
lean_object* v___x_2619_; 
lean_dec(v_h__2_2612_);
v___x_2619_ = lean_apply_2(v_h__1_2611_, lean_box(0), lean_box(0));
return v___x_2619_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_match__1_splitter___boxed(lean_object* v_00_u03b1_2620_, lean_object* v_00_u03b2_2621_, lean_object* v_inst_2622_, lean_object* v_k_2623_, lean_object* v_motive_2624_, lean_object* v_x_2625_, lean_object* v_x_2626_, lean_object* v_x_2627_, lean_object* v_h__1_2628_, lean_object* v_h__2_2629_){
_start:
{
lean_object* v_res_2630_; 
v_res_2630_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_getEntryLT_match__1_splitter(v_00_u03b1_2620_, v_00_u03b2_2621_, v_inst_2622_, v_k_2623_, v_motive_2624_, v_x_2625_, v_x_2626_, v_x_2627_, v_h__1_2628_, v_h__2_2629_);
lean_dec(v_k_2623_);
lean_dec_ref(v_inst_2622_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f_match__1_splitter___redArg(lean_object* v_x_2631_, lean_object* v_x_2632_, lean_object* v_h__1_2633_, lean_object* v_h__2_2634_){
_start:
{
if (lean_obj_tag(v_x_2631_) == 0)
{
lean_object* v_size_2635_; lean_object* v_k_2636_; lean_object* v_v_2637_; lean_object* v_l_2638_; lean_object* v_r_2639_; lean_object* v___x_2640_; 
lean_dec(v_h__1_2633_);
v_size_2635_ = lean_ctor_get(v_x_2631_, 0);
lean_inc(v_size_2635_);
v_k_2636_ = lean_ctor_get(v_x_2631_, 1);
lean_inc(v_k_2636_);
v_v_2637_ = lean_ctor_get(v_x_2631_, 2);
lean_inc(v_v_2637_);
v_l_2638_ = lean_ctor_get(v_x_2631_, 3);
lean_inc(v_l_2638_);
v_r_2639_ = lean_ctor_get(v_x_2631_, 4);
lean_inc(v_r_2639_);
lean_dec_ref_known(v_x_2631_, 5);
v___x_2640_ = lean_apply_6(v_h__2_2634_, v_size_2635_, v_k_2636_, v_v_2637_, v_l_2638_, v_r_2639_, v_x_2632_);
return v___x_2640_;
}
else
{
lean_object* v___x_2641_; 
lean_dec(v_h__2_2634_);
v___x_2641_ = lean_apply_1(v_h__1_2633_, v_x_2632_);
return v___x_2641_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f_match__1_splitter(lean_object* v_00_u03b1_2642_, lean_object* v_00_u03b2_2643_, lean_object* v_motive_2644_, lean_object* v_x_2645_, lean_object* v_x_2646_, lean_object* v_h__1_2647_, lean_object* v_h__2_2648_){
_start:
{
if (lean_obj_tag(v_x_2645_) == 0)
{
lean_object* v_size_2649_; lean_object* v_k_2650_; lean_object* v_v_2651_; lean_object* v_l_2652_; lean_object* v_r_2653_; lean_object* v___x_2654_; 
lean_dec(v_h__1_2647_);
v_size_2649_ = lean_ctor_get(v_x_2645_, 0);
lean_inc(v_size_2649_);
v_k_2650_ = lean_ctor_get(v_x_2645_, 1);
lean_inc(v_k_2650_);
v_v_2651_ = lean_ctor_get(v_x_2645_, 2);
lean_inc(v_v_2651_);
v_l_2652_ = lean_ctor_get(v_x_2645_, 3);
lean_inc(v_l_2652_);
v_r_2653_ = lean_ctor_get(v_x_2645_, 4);
lean_inc(v_r_2653_);
lean_dec_ref_known(v_x_2645_, 5);
v___x_2654_ = lean_apply_6(v_h__2_2648_, v_size_2649_, v_k_2650_, v_v_2651_, v_l_2652_, v_r_2653_, v_x_2646_);
return v___x_2654_;
}
else
{
lean_object* v___x_2655_; 
lean_dec(v_h__2_2648_);
v___x_2655_ = lean_apply_1(v_h__1_2647_, v_x_2646_);
return v___x_2655_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdx_match__1_splitter___redArg(lean_object* v_x_2656_, lean_object* v_x_2657_, lean_object* v_h__1_2658_){
_start:
{
lean_object* v_size_2659_; lean_object* v_k_2660_; lean_object* v_v_2661_; lean_object* v_l_2662_; lean_object* v_r_2663_; lean_object* v___x_2664_; 
v_size_2659_ = lean_ctor_get(v_x_2656_, 0);
lean_inc(v_size_2659_);
v_k_2660_ = lean_ctor_get(v_x_2656_, 1);
lean_inc(v_k_2660_);
v_v_2661_ = lean_ctor_get(v_x_2656_, 2);
lean_inc(v_v_2661_);
v_l_2662_ = lean_ctor_get(v_x_2656_, 3);
lean_inc(v_l_2662_);
v_r_2663_ = lean_ctor_get(v_x_2656_, 4);
lean_inc(v_r_2663_);
lean_dec(v_x_2656_);
v___x_2664_ = lean_apply_8(v_h__1_2658_, v_size_2659_, v_k_2660_, v_v_2661_, v_l_2662_, v_r_2663_, lean_box(0), v_x_2657_, lean_box(0));
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdx_match__1_splitter(lean_object* v_00_u03b1_2665_, lean_object* v_00_u03b2_2666_, lean_object* v_motive_2667_, lean_object* v_x_2668_, lean_object* v_x_2669_, lean_object* v_x_2670_, lean_object* v_x_2671_, lean_object* v_h__1_2672_){
_start:
{
lean_object* v_size_2673_; lean_object* v_k_2674_; lean_object* v_v_2675_; lean_object* v_l_2676_; lean_object* v_r_2677_; lean_object* v___x_2678_; 
v_size_2673_ = lean_ctor_get(v_x_2668_, 0);
lean_inc(v_size_2673_);
v_k_2674_ = lean_ctor_get(v_x_2668_, 1);
lean_inc(v_k_2674_);
v_v_2675_ = lean_ctor_get(v_x_2668_, 2);
lean_inc(v_v_2675_);
v_l_2676_ = lean_ctor_get(v_x_2668_, 3);
lean_inc(v_l_2676_);
v_r_2677_ = lean_ctor_get(v_x_2668_, 4);
lean_inc(v_r_2677_);
lean_dec(v_x_2668_);
v___x_2678_ = lean_apply_8(v_h__1_2672_, v_size_2673_, v_k_2674_, v_v_2675_, v_l_2676_, v_r_2677_, lean_box(0), v_x_2670_, lean_box(0));
return v___x_2678_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdxD_match__1_splitter___redArg(lean_object* v_x_2679_, lean_object* v_x_2680_, lean_object* v_x_2681_, lean_object* v_h__1_2682_, lean_object* v_h__2_2683_){
_start:
{
if (lean_obj_tag(v_x_2679_) == 0)
{
lean_object* v_size_2684_; lean_object* v_k_2685_; lean_object* v_v_2686_; lean_object* v_l_2687_; lean_object* v_r_2688_; lean_object* v___x_2689_; 
lean_dec(v_h__1_2682_);
v_size_2684_ = lean_ctor_get(v_x_2679_, 0);
lean_inc(v_size_2684_);
v_k_2685_ = lean_ctor_get(v_x_2679_, 1);
lean_inc(v_k_2685_);
v_v_2686_ = lean_ctor_get(v_x_2679_, 2);
lean_inc(v_v_2686_);
v_l_2687_ = lean_ctor_get(v_x_2679_, 3);
lean_inc(v_l_2687_);
v_r_2688_ = lean_ctor_get(v_x_2679_, 4);
lean_inc(v_r_2688_);
lean_dec_ref_known(v_x_2679_, 5);
v___x_2689_ = lean_apply_7(v_h__2_2683_, v_size_2684_, v_k_2685_, v_v_2686_, v_l_2687_, v_r_2688_, v_x_2680_, v_x_2681_);
return v___x_2689_;
}
else
{
lean_object* v___x_2690_; 
lean_dec(v_h__2_2683_);
v___x_2690_ = lean_apply_2(v_h__1_2682_, v_x_2680_, v_x_2681_);
return v___x_2690_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_entryAtIdxD_match__1_splitter(lean_object* v_00_u03b1_2691_, lean_object* v_00_u03b2_2692_, lean_object* v_motive_2693_, lean_object* v_x_2694_, lean_object* v_x_2695_, lean_object* v_x_2696_, lean_object* v_h__1_2697_, lean_object* v_h__2_2698_){
_start:
{
if (lean_obj_tag(v_x_2694_) == 0)
{
lean_object* v_size_2699_; lean_object* v_k_2700_; lean_object* v_v_2701_; lean_object* v_l_2702_; lean_object* v_r_2703_; lean_object* v___x_2704_; 
lean_dec(v_h__1_2697_);
v_size_2699_ = lean_ctor_get(v_x_2694_, 0);
lean_inc(v_size_2699_);
v_k_2700_ = lean_ctor_get(v_x_2694_, 1);
lean_inc(v_k_2700_);
v_v_2701_ = lean_ctor_get(v_x_2694_, 2);
lean_inc(v_v_2701_);
v_l_2702_ = lean_ctor_get(v_x_2694_, 3);
lean_inc(v_l_2702_);
v_r_2703_ = lean_ctor_get(v_x_2694_, 4);
lean_inc(v_r_2703_);
lean_dec_ref_known(v_x_2694_, 5);
v___x_2704_ = lean_apply_7(v_h__2_2698_, v_size_2699_, v_k_2700_, v_v_2701_, v_l_2702_, v_r_2703_, v_x_2695_, v_x_2696_);
return v___x_2704_;
}
else
{
lean_object* v___x_2705_; 
lean_dec(v_h__2_2698_);
v___x_2705_ = lean_apply_2(v_h__1_2697_, v_x_2695_, v_x_2696_);
return v___x_2705_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGE_match__1_splitter___redArg(lean_object* v_x_2706_, lean_object* v_h__1_2707_, lean_object* v_h__2_2708_){
_start:
{
if (lean_obj_tag(v_x_2706_) == 0)
{
lean_object* v_size_2709_; lean_object* v_k_2710_; lean_object* v_v_2711_; lean_object* v_l_2712_; lean_object* v_r_2713_; lean_object* v___x_2714_; 
lean_dec(v_h__1_2707_);
v_size_2709_ = lean_ctor_get(v_x_2706_, 0);
lean_inc(v_size_2709_);
v_k_2710_ = lean_ctor_get(v_x_2706_, 1);
lean_inc(v_k_2710_);
v_v_2711_ = lean_ctor_get(v_x_2706_, 2);
lean_inc(v_v_2711_);
v_l_2712_ = lean_ctor_get(v_x_2706_, 3);
lean_inc(v_l_2712_);
v_r_2713_ = lean_ctor_get(v_x_2706_, 4);
lean_inc(v_r_2713_);
lean_dec_ref_known(v_x_2706_, 5);
v___x_2714_ = lean_apply_7(v_h__2_2708_, v_size_2709_, v_k_2710_, v_v_2711_, v_l_2712_, v_r_2713_, lean_box(0), lean_box(0));
return v___x_2714_;
}
else
{
lean_object* v___x_2715_; 
lean_dec(v_h__2_2708_);
v___x_2715_ = lean_apply_2(v_h__1_2707_, lean_box(0), lean_box(0));
return v___x_2715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGE_match__1_splitter(lean_object* v_00_u03b1_2716_, lean_object* v_00_u03b2_2717_, lean_object* v_inst_2718_, lean_object* v_k_2719_, lean_object* v_motive_2720_, lean_object* v_x_2721_, lean_object* v_x_2722_, lean_object* v_x_2723_, lean_object* v_h__1_2724_, lean_object* v_h__2_2725_){
_start:
{
if (lean_obj_tag(v_x_2721_) == 0)
{
lean_object* v_size_2726_; lean_object* v_k_2727_; lean_object* v_v_2728_; lean_object* v_l_2729_; lean_object* v_r_2730_; lean_object* v___x_2731_; 
lean_dec(v_h__1_2724_);
v_size_2726_ = lean_ctor_get(v_x_2721_, 0);
lean_inc(v_size_2726_);
v_k_2727_ = lean_ctor_get(v_x_2721_, 1);
lean_inc(v_k_2727_);
v_v_2728_ = lean_ctor_get(v_x_2721_, 2);
lean_inc(v_v_2728_);
v_l_2729_ = lean_ctor_get(v_x_2721_, 3);
lean_inc(v_l_2729_);
v_r_2730_ = lean_ctor_get(v_x_2721_, 4);
lean_inc(v_r_2730_);
lean_dec_ref_known(v_x_2721_, 5);
v___x_2731_ = lean_apply_7(v_h__2_2725_, v_size_2726_, v_k_2727_, v_v_2728_, v_l_2729_, v_r_2730_, lean_box(0), lean_box(0));
return v___x_2731_;
}
else
{
lean_object* v___x_2732_; 
lean_dec(v_h__2_2725_);
v___x_2732_ = lean_apply_2(v_h__1_2724_, lean_box(0), lean_box(0));
return v___x_2732_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGE_match__1_splitter___boxed(lean_object* v_00_u03b1_2733_, lean_object* v_00_u03b2_2734_, lean_object* v_inst_2735_, lean_object* v_k_2736_, lean_object* v_motive_2737_, lean_object* v_x_2738_, lean_object* v_x_2739_, lean_object* v_x_2740_, lean_object* v_h__1_2741_, lean_object* v_h__2_2742_){
_start:
{
lean_object* v_res_2743_; 
v_res_2743_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGE_match__1_splitter(v_00_u03b1_2733_, v_00_u03b2_2734_, v_inst_2735_, v_k_2736_, v_motive_2737_, v_x_2738_, v_x_2739_, v_x_2740_, v_h__1_2741_, v_h__2_2742_);
lean_dec(v_k_2736_);
lean_dec_ref(v_inst_2735_);
return v_res_2743_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGT_match__1_splitter___redArg(lean_object* v_x_2744_, lean_object* v_h__1_2745_, lean_object* v_h__2_2746_){
_start:
{
if (lean_obj_tag(v_x_2744_) == 0)
{
lean_object* v_size_2747_; lean_object* v_k_2748_; lean_object* v_v_2749_; lean_object* v_l_2750_; lean_object* v_r_2751_; lean_object* v___x_2752_; 
lean_dec(v_h__1_2745_);
v_size_2747_ = lean_ctor_get(v_x_2744_, 0);
lean_inc(v_size_2747_);
v_k_2748_ = lean_ctor_get(v_x_2744_, 1);
lean_inc(v_k_2748_);
v_v_2749_ = lean_ctor_get(v_x_2744_, 2);
lean_inc(v_v_2749_);
v_l_2750_ = lean_ctor_get(v_x_2744_, 3);
lean_inc(v_l_2750_);
v_r_2751_ = lean_ctor_get(v_x_2744_, 4);
lean_inc(v_r_2751_);
lean_dec_ref_known(v_x_2744_, 5);
v___x_2752_ = lean_apply_7(v_h__2_2746_, v_size_2747_, v_k_2748_, v_v_2749_, v_l_2750_, v_r_2751_, lean_box(0), lean_box(0));
return v___x_2752_;
}
else
{
lean_object* v___x_2753_; 
lean_dec(v_h__2_2746_);
v___x_2753_ = lean_apply_2(v_h__1_2745_, lean_box(0), lean_box(0));
return v___x_2753_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGT_match__1_splitter(lean_object* v_00_u03b1_2754_, lean_object* v_00_u03b2_2755_, lean_object* v_inst_2756_, lean_object* v_k_2757_, lean_object* v_motive_2758_, lean_object* v_x_2759_, lean_object* v_x_2760_, lean_object* v_x_2761_, lean_object* v_h__1_2762_, lean_object* v_h__2_2763_){
_start:
{
if (lean_obj_tag(v_x_2759_) == 0)
{
lean_object* v_size_2764_; lean_object* v_k_2765_; lean_object* v_v_2766_; lean_object* v_l_2767_; lean_object* v_r_2768_; lean_object* v___x_2769_; 
lean_dec(v_h__1_2762_);
v_size_2764_ = lean_ctor_get(v_x_2759_, 0);
lean_inc(v_size_2764_);
v_k_2765_ = lean_ctor_get(v_x_2759_, 1);
lean_inc(v_k_2765_);
v_v_2766_ = lean_ctor_get(v_x_2759_, 2);
lean_inc(v_v_2766_);
v_l_2767_ = lean_ctor_get(v_x_2759_, 3);
lean_inc(v_l_2767_);
v_r_2768_ = lean_ctor_get(v_x_2759_, 4);
lean_inc(v_r_2768_);
lean_dec_ref_known(v_x_2759_, 5);
v___x_2769_ = lean_apply_7(v_h__2_2763_, v_size_2764_, v_k_2765_, v_v_2766_, v_l_2767_, v_r_2768_, lean_box(0), lean_box(0));
return v___x_2769_;
}
else
{
lean_object* v___x_2770_; 
lean_dec(v_h__2_2763_);
v___x_2770_ = lean_apply_2(v_h__1_2762_, lean_box(0), lean_box(0));
return v___x_2770_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGT_match__1_splitter___boxed(lean_object* v_00_u03b1_2771_, lean_object* v_00_u03b2_2772_, lean_object* v_inst_2773_, lean_object* v_k_2774_, lean_object* v_motive_2775_, lean_object* v_x_2776_, lean_object* v_x_2777_, lean_object* v_x_2778_, lean_object* v_h__1_2779_, lean_object* v_h__2_2780_){
_start:
{
lean_object* v_res_2781_; 
v_res_2781_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryGT_match__1_splitter(v_00_u03b1_2771_, v_00_u03b2_2772_, v_inst_2773_, v_k_2774_, v_motive_2775_, v_x_2776_, v_x_2777_, v_x_2778_, v_h__1_2779_, v_h__2_2780_);
lean_dec(v_k_2774_);
lean_dec_ref(v_inst_2773_);
return v_res_2781_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLE_match__1_splitter___redArg(lean_object* v_x_2782_, lean_object* v_h__1_2783_, lean_object* v_h__2_2784_){
_start:
{
if (lean_obj_tag(v_x_2782_) == 0)
{
lean_object* v_size_2785_; lean_object* v_k_2786_; lean_object* v_v_2787_; lean_object* v_l_2788_; lean_object* v_r_2789_; lean_object* v___x_2790_; 
lean_dec(v_h__1_2783_);
v_size_2785_ = lean_ctor_get(v_x_2782_, 0);
lean_inc(v_size_2785_);
v_k_2786_ = lean_ctor_get(v_x_2782_, 1);
lean_inc(v_k_2786_);
v_v_2787_ = lean_ctor_get(v_x_2782_, 2);
lean_inc(v_v_2787_);
v_l_2788_ = lean_ctor_get(v_x_2782_, 3);
lean_inc(v_l_2788_);
v_r_2789_ = lean_ctor_get(v_x_2782_, 4);
lean_inc(v_r_2789_);
lean_dec_ref_known(v_x_2782_, 5);
v___x_2790_ = lean_apply_7(v_h__2_2784_, v_size_2785_, v_k_2786_, v_v_2787_, v_l_2788_, v_r_2789_, lean_box(0), lean_box(0));
return v___x_2790_;
}
else
{
lean_object* v___x_2791_; 
lean_dec(v_h__2_2784_);
v___x_2791_ = lean_apply_2(v_h__1_2783_, lean_box(0), lean_box(0));
return v___x_2791_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLE_match__1_splitter(lean_object* v_00_u03b1_2792_, lean_object* v_00_u03b2_2793_, lean_object* v_inst_2794_, lean_object* v_k_2795_, lean_object* v_motive_2796_, lean_object* v_x_2797_, lean_object* v_x_2798_, lean_object* v_x_2799_, lean_object* v_h__1_2800_, lean_object* v_h__2_2801_){
_start:
{
if (lean_obj_tag(v_x_2797_) == 0)
{
lean_object* v_size_2802_; lean_object* v_k_2803_; lean_object* v_v_2804_; lean_object* v_l_2805_; lean_object* v_r_2806_; lean_object* v___x_2807_; 
lean_dec(v_h__1_2800_);
v_size_2802_ = lean_ctor_get(v_x_2797_, 0);
lean_inc(v_size_2802_);
v_k_2803_ = lean_ctor_get(v_x_2797_, 1);
lean_inc(v_k_2803_);
v_v_2804_ = lean_ctor_get(v_x_2797_, 2);
lean_inc(v_v_2804_);
v_l_2805_ = lean_ctor_get(v_x_2797_, 3);
lean_inc(v_l_2805_);
v_r_2806_ = lean_ctor_get(v_x_2797_, 4);
lean_inc(v_r_2806_);
lean_dec_ref_known(v_x_2797_, 5);
v___x_2807_ = lean_apply_7(v_h__2_2801_, v_size_2802_, v_k_2803_, v_v_2804_, v_l_2805_, v_r_2806_, lean_box(0), lean_box(0));
return v___x_2807_;
}
else
{
lean_object* v___x_2808_; 
lean_dec(v_h__2_2801_);
v___x_2808_ = lean_apply_2(v_h__1_2800_, lean_box(0), lean_box(0));
return v___x_2808_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLE_match__1_splitter___boxed(lean_object* v_00_u03b1_2809_, lean_object* v_00_u03b2_2810_, lean_object* v_inst_2811_, lean_object* v_k_2812_, lean_object* v_motive_2813_, lean_object* v_x_2814_, lean_object* v_x_2815_, lean_object* v_x_2816_, lean_object* v_h__1_2817_, lean_object* v_h__2_2818_){
_start:
{
lean_object* v_res_2819_; 
v_res_2819_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLE_match__1_splitter(v_00_u03b1_2809_, v_00_u03b2_2810_, v_inst_2811_, v_k_2812_, v_motive_2813_, v_x_2814_, v_x_2815_, v_x_2816_, v_h__1_2817_, v_h__2_2818_);
lean_dec(v_k_2812_);
lean_dec_ref(v_inst_2811_);
return v_res_2819_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLT_match__1_splitter___redArg(lean_object* v_x_2820_, lean_object* v_h__1_2821_, lean_object* v_h__2_2822_){
_start:
{
if (lean_obj_tag(v_x_2820_) == 0)
{
lean_object* v_size_2823_; lean_object* v_k_2824_; lean_object* v_v_2825_; lean_object* v_l_2826_; lean_object* v_r_2827_; lean_object* v___x_2828_; 
lean_dec(v_h__1_2821_);
v_size_2823_ = lean_ctor_get(v_x_2820_, 0);
lean_inc(v_size_2823_);
v_k_2824_ = lean_ctor_get(v_x_2820_, 1);
lean_inc(v_k_2824_);
v_v_2825_ = lean_ctor_get(v_x_2820_, 2);
lean_inc(v_v_2825_);
v_l_2826_ = lean_ctor_get(v_x_2820_, 3);
lean_inc(v_l_2826_);
v_r_2827_ = lean_ctor_get(v_x_2820_, 4);
lean_inc(v_r_2827_);
lean_dec_ref_known(v_x_2820_, 5);
v___x_2828_ = lean_apply_7(v_h__2_2822_, v_size_2823_, v_k_2824_, v_v_2825_, v_l_2826_, v_r_2827_, lean_box(0), lean_box(0));
return v___x_2828_;
}
else
{
lean_object* v___x_2829_; 
lean_dec(v_h__2_2822_);
v___x_2829_ = lean_apply_2(v_h__1_2821_, lean_box(0), lean_box(0));
return v___x_2829_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLT_match__1_splitter(lean_object* v_00_u03b1_2830_, lean_object* v_00_u03b2_2831_, lean_object* v_inst_2832_, lean_object* v_k_2833_, lean_object* v_motive_2834_, lean_object* v_x_2835_, lean_object* v_x_2836_, lean_object* v_x_2837_, lean_object* v_h__1_2838_, lean_object* v_h__2_2839_){
_start:
{
if (lean_obj_tag(v_x_2835_) == 0)
{
lean_object* v_size_2840_; lean_object* v_k_2841_; lean_object* v_v_2842_; lean_object* v_l_2843_; lean_object* v_r_2844_; lean_object* v___x_2845_; 
lean_dec(v_h__1_2838_);
v_size_2840_ = lean_ctor_get(v_x_2835_, 0);
lean_inc(v_size_2840_);
v_k_2841_ = lean_ctor_get(v_x_2835_, 1);
lean_inc(v_k_2841_);
v_v_2842_ = lean_ctor_get(v_x_2835_, 2);
lean_inc(v_v_2842_);
v_l_2843_ = lean_ctor_get(v_x_2835_, 3);
lean_inc(v_l_2843_);
v_r_2844_ = lean_ctor_get(v_x_2835_, 4);
lean_inc(v_r_2844_);
lean_dec_ref_known(v_x_2835_, 5);
v___x_2845_ = lean_apply_7(v_h__2_2839_, v_size_2840_, v_k_2841_, v_v_2842_, v_l_2843_, v_r_2844_, lean_box(0), lean_box(0));
return v___x_2845_;
}
else
{
lean_object* v___x_2846_; 
lean_dec(v_h__2_2839_);
v___x_2846_ = lean_apply_2(v_h__1_2838_, lean_box(0), lean_box(0));
return v___x_2846_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLT_match__1_splitter___boxed(lean_object* v_00_u03b1_2847_, lean_object* v_00_u03b2_2848_, lean_object* v_inst_2849_, lean_object* v_k_2850_, lean_object* v_motive_2851_, lean_object* v_x_2852_, lean_object* v_x_2853_, lean_object* v_x_2854_, lean_object* v_h__1_2855_, lean_object* v_h__2_2856_){
_start:
{
lean_object* v_res_2857_; 
v_res_2857_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_Const_getEntryLT_match__1_splitter(v_00_u03b1_2847_, v_00_u03b2_2848_, v_inst_2849_, v_k_2850_, v_motive_2851_, v_x_2852_, v_x_2853_, v_x_2854_, v_h__1_2855_, v_h__2_2856_);
lean_dec(v_k_2850_);
lean_dec_ref(v_inst_2849_);
return v_res_2857_;
}
}
lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_WF_Defs(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_Cell(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_Model(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_DTreeMap_Internal_WF_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Internal_Cell(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_DTreeMap_Internal_Model(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_DTreeMap_Internal_WF_Defs(uint8_t builtin);
lean_object* initialize_Std_Data_DTreeMap_Internal_Cell(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_DTreeMap_Internal_Model(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_DTreeMap_Internal_WF_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DTreeMap_Internal_Cell(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Internal_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_DTreeMap_Internal_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_DTreeMap_Internal_Model(builtin);
}
#ifdef __cplusplus
}
#endif
