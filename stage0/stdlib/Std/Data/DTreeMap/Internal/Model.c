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
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg(uint8_t v_x_54_, lean_object* v_h__1_55_, lean_object* v_h__2_56_, lean_object* v_h__3_57_){
_start:
{
switch(v_x_54_)
{
case 0:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
lean_dec(v_h__3_57_);
lean_dec(v_h__2_56_);
v___x_58_ = lean_box(0);
v___x_59_ = lean_apply_1(v_h__1_55_, v___x_58_);
return v___x_59_;
}
case 1:
{
lean_object* v___x_60_; lean_object* v___x_61_; 
lean_dec(v_h__2_56_);
lean_dec(v_h__1_55_);
v___x_60_ = lean_box(0);
v___x_61_ = lean_apply_1(v_h__3_57_, v___x_60_);
return v___x_61_;
}
default: 
{
lean_object* v___x_62_; lean_object* v___x_63_; 
lean_dec(v_h__3_57_);
lean_dec(v_h__1_55_);
v___x_62_ = lean_box(0);
v___x_63_ = lean_apply_1(v_h__2_56_, v___x_62_);
return v___x_63_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg___boxed(lean_object* v_x_64_, lean_object* v_h__1_65_, lean_object* v_h__2_66_, lean_object* v_h__3_67_){
_start:
{
uint8_t v_x_33__boxed_68_; lean_object* v_res_69_; 
v_x_33__boxed_68_ = lean_unbox(v_x_64_);
v_res_69_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg(v_x_33__boxed_68_, v_h__1_65_, v_h__2_66_, v_h__3_67_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter(lean_object* v_motive_70_, uint8_t v_x_71_, lean_object* v_h__1_72_, lean_object* v_h__2_73_, lean_object* v_h__3_74_){
_start:
{
switch(v_x_71_)
{
case 0:
{
lean_object* v___x_75_; lean_object* v___x_76_; 
lean_dec(v_h__3_74_);
lean_dec(v_h__2_73_);
v___x_75_ = lean_box(0);
v___x_76_ = lean_apply_1(v_h__1_72_, v___x_75_);
return v___x_76_;
}
case 1:
{
lean_object* v___x_77_; lean_object* v___x_78_; 
lean_dec(v_h__2_73_);
lean_dec(v_h__1_72_);
v___x_77_ = lean_box(0);
v___x_78_ = lean_apply_1(v_h__3_74_, v___x_77_);
return v___x_78_;
}
default: 
{
lean_object* v___x_79_; lean_object* v___x_80_; 
lean_dec(v_h__3_74_);
lean_dec(v_h__1_72_);
v___x_79_ = lean_box(0);
v___x_80_ = lean_apply_1(v_h__2_73_, v___x_79_);
return v___x_80_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___boxed(lean_object* v_motive_81_, lean_object* v_x_82_, lean_object* v_h__1_83_, lean_object* v_h__2_84_, lean_object* v_h__3_85_){
_start:
{
uint8_t v_x_48__boxed_86_; lean_object* v_res_87_; 
v_x_48__boxed_86_ = lean_unbox(v_x_82_);
v_res_87_ = l___private_Std_Data_DTreeMap_Internal_Model_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter(v_motive_81_, v_x_48__boxed_86_, v_h__1_83_, v_h__2_84_, v_h__3_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(lean_object* v_k_88_, lean_object* v_f_89_, lean_object* v_ll_90_, lean_object* v_m_91_, lean_object* v_rr_92_){
_start:
{
if (lean_obj_tag(v_m_91_) == 0)
{
lean_object* v_k_93_; lean_object* v_v_94_; lean_object* v_l_95_; lean_object* v_r_96_; lean_object* v___x_97_; uint8_t v___x_98_; 
v_k_93_ = lean_ctor_get(v_m_91_, 1);
lean_inc_n(v_k_93_, 2);
v_v_94_ = lean_ctor_get(v_m_91_, 2);
lean_inc(v_v_94_);
v_l_95_ = lean_ctor_get(v_m_91_, 3);
lean_inc(v_l_95_);
v_r_96_ = lean_ctor_get(v_m_91_, 4);
lean_inc(v_r_96_);
lean_dec_ref_known(v_m_91_, 5);
lean_inc_ref(v_k_88_);
v___x_97_ = lean_apply_1(v_k_88_, v_k_93_);
v___x_98_ = lean_unbox(v___x_97_);
switch(v___x_98_)
{
case 0:
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v_k_93_);
lean_ctor_set(v___x_99_, 1, v_v_94_);
v___x_100_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_96_);
lean_dec(v_r_96_);
v___x_101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_101_, 0, v___x_99_);
lean_ctor_set(v___x_101_, 1, v___x_100_);
v___x_102_ = l_List_appendTR___redArg(v___x_101_, v_rr_92_);
v_m_91_ = v_l_95_;
v_rr_92_ = v___x_102_;
goto _start;
}
case 1:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
lean_dec_ref(v_k_88_);
v___x_104_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_95_);
lean_dec(v_l_95_);
v___x_105_ = l_List_appendTR___redArg(v_ll_90_, v___x_104_);
v___x_106_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_93_, v_v_94_);
v___x_107_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_96_);
lean_dec(v_r_96_);
v___x_108_ = l_List_appendTR___redArg(v___x_107_, v_rr_92_);
v___x_109_ = lean_apply_4(v_f_89_, v___x_105_, v___x_106_, lean_box(0), v___x_108_);
return v___x_109_;
}
default: 
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_110_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_95_);
lean_dec(v_l_95_);
v___x_111_ = l_List_appendTR___redArg(v_ll_90_, v___x_110_);
v___x_112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_112_, 0, v_k_93_);
lean_ctor_set(v___x_112_, 1, v_v_94_);
v___x_113_ = lean_box(0);
v___x_114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_112_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
v___x_115_ = l_List_appendTR___redArg(v___x_111_, v___x_114_);
v_ll_90_ = v___x_115_;
v_m_91_ = v_r_96_;
goto _start;
}
}
}
else
{
lean_object* v___x_117_; lean_object* v___x_118_; 
lean_dec_ref(v_k_88_);
v___x_117_ = lean_box(0);
v___x_118_ = lean_apply_4(v_f_89_, v_ll_90_, v___x_117_, lean_box(0), v_rr_92_);
return v___x_118_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go(lean_object* v_00_u03b1_119_, lean_object* v_00_u03b2_120_, lean_object* v_00_u03b4_121_, lean_object* v_inst_122_, lean_object* v_k_123_, lean_object* v_l_124_, lean_object* v_f_125_, lean_object* v_ll_126_, lean_object* v_m_127_, lean_object* v_hm_128_, lean_object* v_rr_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(v_k_123_, v_f_125_, v_ll_126_, v_m_127_, v_rr_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___boxed(lean_object* v_00_u03b1_131_, lean_object* v_00_u03b2_132_, lean_object* v_00_u03b4_133_, lean_object* v_inst_134_, lean_object* v_k_135_, lean_object* v_l_136_, lean_object* v_f_137_, lean_object* v_ll_138_, lean_object* v_m_139_, lean_object* v_hm_140_, lean_object* v_rr_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go(v_00_u03b1_131_, v_00_u03b2_132_, v_00_u03b4_133_, v_inst_134_, v_k_135_, v_l_136_, v_f_137_, v_ll_138_, v_m_139_, v_hm_140_, v_rr_141_);
lean_dec(v_l_136_);
lean_dec_ref(v_inst_134_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(lean_object* v_k_143_, lean_object* v_l_144_, lean_object* v_f_145_){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = lean_box(0);
v___x_147_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(v_k_143_, v_f_145_, v___x_146_, v_l_144_, v___x_146_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition(lean_object* v_00_u03b1_148_, lean_object* v_00_u03b2_149_, lean_object* v_00_u03b4_150_, lean_object* v_inst_151_, lean_object* v_k_152_, lean_object* v_l_153_, lean_object* v_f_154_){
_start:
{
lean_object* v___x_155_; 
v___x_155_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v_k_152_, v_l_153_, v_f_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___boxed(lean_object* v_00_u03b1_156_, lean_object* v_00_u03b2_157_, lean_object* v_00_u03b4_158_, lean_object* v_inst_159_, lean_object* v_k_160_, lean_object* v_l_161_, lean_object* v_f_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Std_DTreeMap_Internal_Impl_applyPartition(v_00_u03b1_156_, v_00_u03b2_157_, v_00_u03b4_158_, v_inst_159_, v_k_160_, v_l_161_, v_f_162_);
lean_dec_ref(v_inst_159_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0(lean_object* v_f_164_, lean_object* v_c_165_, lean_object* v_h_166_){
_start:
{
lean_object* v___x_167_; 
v___x_167_ = lean_apply_2(v_f_164_, v_c_165_, lean_box(0));
return v___x_167_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg(lean_object* v_inst_168_, lean_object* v_k_169_, lean_object* v_l_170_, lean_object* v_f_171_){
_start:
{
if (lean_obj_tag(v_l_170_) == 0)
{
lean_object* v_k_172_; lean_object* v_v_173_; lean_object* v_l_174_; lean_object* v_r_175_; lean_object* v___x_176_; uint8_t v___x_177_; 
v_k_172_ = lean_ctor_get(v_l_170_, 1);
lean_inc_n(v_k_172_, 2);
v_v_173_ = lean_ctor_get(v_l_170_, 2);
lean_inc(v_v_173_);
v_l_174_ = lean_ctor_get(v_l_170_, 3);
lean_inc(v_l_174_);
v_r_175_ = lean_ctor_get(v_l_170_, 4);
lean_inc(v_r_175_);
lean_dec_ref_known(v_l_170_, 5);
lean_inc_ref(v_inst_168_);
lean_inc(v_k_169_);
v___x_176_ = lean_apply_2(v_inst_168_, v_k_169_, v_k_172_);
v___x_177_ = lean_unbox(v___x_176_);
switch(v___x_177_)
{
case 0:
{
lean_object* v___f_178_; 
lean_dec(v_r_175_);
lean_dec(v_v_173_);
lean_dec(v_k_172_);
v___f_178_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0), 3, 1);
lean_closure_set(v___f_178_, 0, v_f_171_);
v_l_170_ = v_l_174_;
v_f_171_ = v___f_178_;
goto _start;
}
case 1:
{
lean_object* v___x_180_; lean_object* v___x_181_; 
lean_dec(v_r_175_);
lean_dec(v_l_174_);
lean_dec(v_k_169_);
lean_dec_ref(v_inst_168_);
v___x_180_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_172_, v_v_173_);
v___x_181_ = lean_apply_2(v_f_171_, v___x_180_, lean_box(0));
return v___x_181_;
}
default: 
{
lean_object* v___f_182_; 
lean_dec(v_l_174_);
lean_dec(v_v_173_);
lean_dec(v_k_172_);
v___f_182_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0), 3, 1);
lean_closure_set(v___f_182_, 0, v_f_171_);
v_l_170_ = v_r_175_;
v_f_171_ = v___f_182_;
goto _start;
}
}
}
else
{
lean_object* v___x_184_; lean_object* v___x_185_; 
lean_dec(v_k_169_);
lean_dec_ref(v_inst_168_);
v___x_184_ = lean_box(0);
v___x_185_ = lean_apply_2(v_f_171_, v___x_184_, lean_box(0));
return v___x_185_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell(lean_object* v_00_u03b1_186_, lean_object* v_00_u03b2_187_, lean_object* v_00_u03b4_188_, lean_object* v_inst_189_, lean_object* v_k_190_, lean_object* v_l_191_, lean_object* v_f_192_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_189_, v_k_190_, v_l_191_, v_f_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg(lean_object* v_x_194_){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = lean_obj_tag_nat(v_x_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg___boxed(lean_object* v_x_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg(v_x_196_);
lean_dec_ref(v_x_196_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl(lean_object* v_00_u03b1_198_, lean_object* v_00_u03b2_199_, lean_object* v_inst_200_, lean_object* v_k_201_, lean_object* v_x_202_){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = lean_obj_tag_nat(v_x_202_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___boxed(lean_object* v_00_u03b1_204_, lean_object* v_00_u03b2_205_, lean_object* v_inst_206_, lean_object* v_k_207_, lean_object* v_x_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl(v_00_u03b1_204_, v_00_u03b2_205_, v_inst_206_, v_k_207_, v_x_208_);
lean_dec_ref(v_x_208_);
lean_dec_ref(v_k_207_);
lean_dec_ref(v_inst_206_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(lean_object* v_t_210_, lean_object* v_k_211_){
_start:
{
switch(lean_obj_tag(v_t_210_))
{
case 0:
{
lean_object* v_a_212_; lean_object* v_a_213_; lean_object* v_a_214_; lean_object* v___x_215_; 
v_a_212_ = lean_ctor_get(v_t_210_, 0);
lean_inc(v_a_212_);
v_a_213_ = lean_ctor_get(v_t_210_, 1);
lean_inc(v_a_213_);
v_a_214_ = lean_ctor_get(v_t_210_, 2);
lean_inc(v_a_214_);
lean_dec_ref_known(v_t_210_, 3);
v___x_215_ = lean_apply_4(v_k_211_, v_a_212_, lean_box(0), v_a_213_, v_a_214_);
return v___x_215_;
}
case 1:
{
lean_object* v_a_216_; lean_object* v_a_217_; lean_object* v_a_218_; lean_object* v___x_219_; 
v_a_216_ = lean_ctor_get(v_t_210_, 0);
lean_inc(v_a_216_);
v_a_217_ = lean_ctor_get(v_t_210_, 1);
lean_inc(v_a_217_);
v_a_218_ = lean_ctor_get(v_t_210_, 2);
lean_inc(v_a_218_);
lean_dec_ref_known(v_t_210_, 3);
v___x_219_ = lean_apply_3(v_k_211_, v_a_216_, v_a_217_, v_a_218_);
return v___x_219_;
}
default: 
{
lean_object* v_a_220_; lean_object* v_a_221_; lean_object* v_a_222_; lean_object* v___x_223_; 
v_a_220_ = lean_ctor_get(v_t_210_, 0);
lean_inc(v_a_220_);
v_a_221_ = lean_ctor_get(v_t_210_, 1);
lean_inc(v_a_221_);
v_a_222_ = lean_ctor_get(v_t_210_, 2);
lean_inc(v_a_222_);
lean_dec_ref_known(v_t_210_, 3);
v___x_223_ = lean_apply_4(v_k_211_, v_a_220_, v_a_221_, lean_box(0), v_a_222_);
return v___x_223_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim(lean_object* v_00_u03b1_224_, lean_object* v_00_u03b2_225_, lean_object* v_inst_226_, lean_object* v_k_227_, lean_object* v_motive_228_, lean_object* v_ctorIdx_229_, lean_object* v_t_230_, lean_object* v_h_231_, lean_object* v_k_232_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_230_, v_k_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___boxed(lean_object* v_00_u03b1_234_, lean_object* v_00_u03b2_235_, lean_object* v_inst_236_, lean_object* v_k_237_, lean_object* v_motive_238_, lean_object* v_ctorIdx_239_, lean_object* v_t_240_, lean_object* v_h_241_, lean_object* v_k_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim(v_00_u03b1_234_, v_00_u03b2_235_, v_inst_236_, v_k_237_, v_motive_238_, v_ctorIdx_239_, v_t_240_, v_h_241_, v_k_242_);
lean_dec(v_ctorIdx_239_);
lean_dec_ref(v_k_237_);
lean_dec_ref(v_inst_236_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim___redArg(lean_object* v_t_244_, lean_object* v_lt_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_244_, v_lt_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim(lean_object* v_00_u03b1_247_, lean_object* v_00_u03b2_248_, lean_object* v_inst_249_, lean_object* v_k_250_, lean_object* v_motive_251_, lean_object* v_t_252_, lean_object* v_h_253_, lean_object* v_lt_254_){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_252_, v_lt_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim___boxed(lean_object* v_00_u03b1_256_, lean_object* v_00_u03b2_257_, lean_object* v_inst_258_, lean_object* v_k_259_, lean_object* v_motive_260_, lean_object* v_t_261_, lean_object* v_h_262_, lean_object* v_lt_263_){
_start:
{
lean_object* v_res_264_; 
v_res_264_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim(v_00_u03b1_256_, v_00_u03b2_257_, v_inst_258_, v_k_259_, v_motive_260_, v_t_261_, v_h_262_, v_lt_263_);
lean_dec_ref(v_k_259_);
lean_dec_ref(v_inst_258_);
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim___redArg(lean_object* v_t_265_, lean_object* v_eq_266_){
_start:
{
lean_object* v___x_267_; 
v___x_267_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_265_, v_eq_266_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim(lean_object* v_00_u03b1_268_, lean_object* v_00_u03b2_269_, lean_object* v_inst_270_, lean_object* v_k_271_, lean_object* v_motive_272_, lean_object* v_t_273_, lean_object* v_h_274_, lean_object* v_eq_275_){
_start:
{
lean_object* v___x_276_; 
v___x_276_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_273_, v_eq_275_);
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim___boxed(lean_object* v_00_u03b1_277_, lean_object* v_00_u03b2_278_, lean_object* v_inst_279_, lean_object* v_k_280_, lean_object* v_motive_281_, lean_object* v_t_282_, lean_object* v_h_283_, lean_object* v_eq_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim(v_00_u03b1_277_, v_00_u03b2_278_, v_inst_279_, v_k_280_, v_motive_281_, v_t_282_, v_h_283_, v_eq_284_);
lean_dec_ref(v_k_280_);
lean_dec_ref(v_inst_279_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim___redArg(lean_object* v_t_286_, lean_object* v_gt_287_){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_286_, v_gt_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim(lean_object* v_00_u03b1_289_, lean_object* v_00_u03b2_290_, lean_object* v_inst_291_, lean_object* v_k_292_, lean_object* v_motive_293_, lean_object* v_t_294_, lean_object* v_h_295_, lean_object* v_gt_296_){
_start:
{
lean_object* v___x_297_; 
v___x_297_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_294_, v_gt_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim___boxed(lean_object* v_00_u03b1_298_, lean_object* v_00_u03b2_299_, lean_object* v_inst_300_, lean_object* v_k_301_, lean_object* v_motive_302_, lean_object* v_t_303_, lean_object* v_h_304_, lean_object* v_gt_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim(v_00_u03b1_298_, v_00_u03b2_299_, v_inst_300_, v_k_301_, v_motive_302_, v_t_303_, v_h_304_, v_gt_305_);
lean_dec_ref(v_k_301_);
lean_dec_ref(v_inst_300_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore___redArg(lean_object* v_k_310_, lean_object* v_init_311_, lean_object* v_inner_312_, lean_object* v_l_313_){
_start:
{
if (lean_obj_tag(v_l_313_) == 0)
{
lean_object* v_k_314_; lean_object* v_v_315_; lean_object* v_l_316_; lean_object* v_r_317_; lean_object* v___x_318_; uint8_t v___x_319_; 
v_k_314_ = lean_ctor_get(v_l_313_, 1);
lean_inc_n(v_k_314_, 2);
v_v_315_ = lean_ctor_get(v_l_313_, 2);
lean_inc(v_v_315_);
v_l_316_ = lean_ctor_get(v_l_313_, 3);
lean_inc(v_l_316_);
v_r_317_ = lean_ctor_get(v_l_313_, 4);
lean_inc(v_r_317_);
lean_dec_ref_known(v_l_313_, 5);
lean_inc_ref(v_k_310_);
v___x_318_ = lean_apply_1(v_k_310_, v_k_314_);
v___x_319_ = lean_unbox(v___x_318_);
switch(v___x_319_)
{
case 0:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_320_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_317_);
lean_dec(v_r_317_);
v___x_321_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_321_, 0, v_k_314_);
lean_ctor_set(v___x_321_, 1, v_v_315_);
lean_ctor_set(v___x_321_, 2, v___x_320_);
lean_inc(v_inner_312_);
v___x_322_ = lean_apply_2(v_inner_312_, v_init_311_, v___x_321_);
v_init_311_ = v___x_322_;
v_l_313_ = v_l_316_;
goto _start;
}
case 1:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
lean_dec_ref(v_k_310_);
v___x_324_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_316_);
lean_dec(v_l_316_);
v___x_325_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_314_, v_v_315_);
v___x_326_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_317_);
lean_dec(v_r_317_);
v___x_327_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_327_, 0, v___x_324_);
lean_ctor_set(v___x_327_, 1, v___x_325_);
lean_ctor_set(v___x_327_, 2, v___x_326_);
v___x_328_ = lean_apply_2(v_inner_312_, v_init_311_, v___x_327_);
return v___x_328_;
}
default: 
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_329_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_316_);
lean_dec(v_l_316_);
v___x_330_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
lean_ctor_set(v___x_330_, 1, v_k_314_);
lean_ctor_set(v___x_330_, 2, v_v_315_);
lean_inc(v_inner_312_);
v___x_331_ = lean_apply_2(v_inner_312_, v_init_311_, v___x_330_);
v_init_311_ = v___x_331_;
v_l_313_ = v_r_317_;
goto _start;
}
}
}
else
{
lean_object* v___x_333_; lean_object* v___x_334_; 
lean_dec_ref(v_k_310_);
v___x_333_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_explore___redArg___closed__0));
v___x_334_ = lean_apply_2(v_inner_312_, v_init_311_, v___x_333_);
return v___x_334_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore(lean_object* v_00_u03b1_335_, lean_object* v_00_u03b2_336_, lean_object* v_00_u03b3_337_, lean_object* v_inst_338_, lean_object* v_k_339_, lean_object* v_init_340_, lean_object* v_inner_341_, lean_object* v_l_342_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v_k_339_, v_init_340_, v_inner_341_, v_l_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore___boxed(lean_object* v_00_u03b1_344_, lean_object* v_00_u03b2_345_, lean_object* v_00_u03b3_346_, lean_object* v_inst_347_, lean_object* v_k_348_, lean_object* v_init_349_, lean_object* v_inner_350_, lean_object* v_l_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l_Std_DTreeMap_Internal_Impl_explore(v_00_u03b1_344_, v_00_u03b2_345_, v_00_u03b3_346_, v_inst_347_, v_k_348_, v_init_349_, v_inner_350_, v_l_351_);
lean_dec_ref(v_inst_347_);
return v_res_352_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0(lean_object* v_c_353_, lean_object* v_x_354_){
_start:
{
uint8_t v___x_355_; 
v___x_355_ = l_Std_DTreeMap_Internal_Cell_contains___redArg(v_c_353_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0___boxed(lean_object* v_c_356_, lean_object* v_x_357_){
_start:
{
uint8_t v_res_358_; lean_object* v_r_359_; 
v_res_358_ = l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0(v_c_356_, v_x_357_);
lean_dec(v_c_356_);
v_r_359_ = lean_box(v_res_358_);
return v_r_359_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg(lean_object* v_inst_361_, lean_object* v_l_362_, lean_object* v_k_363_){
_start:
{
lean_object* v___f_364_; lean_object* v___x_365_; 
v___f_364_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___closed__0));
v___x_365_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_361_, v_k_363_, v_l_362_, v___f_364_);
return v___x_365_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_u2098(lean_object* v_00_u03b1_366_, lean_object* v_00_u03b2_367_, lean_object* v_inst_368_, lean_object* v_l_369_, lean_object* v_k_370_){
_start:
{
lean_object* v___x_371_; uint8_t v___x_372_; 
v___x_371_ = l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg(v_inst_368_, v_l_369_, v_k_370_);
v___x_372_ = lean_unbox(v___x_371_);
lean_dec(v___x_371_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___boxed(lean_object* v_00_u03b1_373_, lean_object* v_00_u03b2_374_, lean_object* v_inst_375_, lean_object* v_l_376_, lean_object* v_k_377_){
_start:
{
uint8_t v_res_378_; lean_object* v_r_379_; 
v_res_378_ = l_Std_DTreeMap_Internal_Impl_contains_u2098(v_00_u03b1_373_, v_00_u03b2_374_, v_inst_375_, v_l_376_, v_k_377_);
v_r_379_ = lean_box(v_res_378_);
return v_r_379_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___lam__0(lean_object* v_c_380_, lean_object* v_x_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Std_DTreeMap_Internal_Cell_get_x3f___redArg(v_c_380_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(lean_object* v_inst_384_, lean_object* v_l_385_, lean_object* v_k_386_){
_start:
{
lean_object* v___f_387_; lean_object* v___x_388_; 
v___f_387_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___closed__0));
v___x_388_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_384_, v_k_386_, v_l_385_, v___f_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098(lean_object* v_00_u03b1_389_, lean_object* v_00_u03b2_390_, lean_object* v_inst_391_, lean_object* v_inst_392_, lean_object* v_inst_393_, lean_object* v_l_394_, lean_object* v_k_395_){
_start:
{
lean_object* v___x_396_; 
v___x_396_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_391_, v_l_394_, v_k_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_u2098___redArg(lean_object* v_inst_397_, lean_object* v_l_398_, lean_object* v_k_399_){
_start:
{
lean_object* v___x_400_; lean_object* v_val_401_; 
v___x_400_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_397_, v_l_398_, v_k_399_);
v_val_401_ = lean_ctor_get(v___x_400_, 0);
lean_inc(v_val_401_);
lean_dec(v___x_400_);
return v_val_401_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_u2098(lean_object* v_00_u03b1_402_, lean_object* v_00_u03b2_403_, lean_object* v_inst_404_, lean_object* v_inst_405_, lean_object* v_inst_406_, lean_object* v_l_407_, lean_object* v_k_408_, lean_object* v_h_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_Std_DTreeMap_Internal_Impl_get_u2098___redArg(v_inst_404_, v_l_407_, v_k_408_);
return v___x_410_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_414_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__2));
v___x_415_ = lean_unsigned_to_nat(14u);
v___x_416_ = lean_unsigned_to_nat(22u);
v___x_417_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__1));
v___x_418_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__0));
v___x_419_ = l_mkPanicMessageWithDecl(v___x_418_, v___x_417_, v___x_416_, v___x_415_, v___x_414_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(lean_object* v_inst_420_, lean_object* v_l_421_, lean_object* v_k_422_, lean_object* v_inst_423_){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_420_, v_l_421_, v_k_422_);
if (lean_obj_tag(v___x_424_) == 0)
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_426_ = l_panic___redArg(v_inst_423_, v___x_425_);
return v___x_426_;
}
else
{
lean_object* v_val_427_; 
v_val_427_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_val_427_);
lean_dec_ref_known(v___x_424_, 1);
return v_val_427_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___boxed(lean_object* v_inst_428_, lean_object* v_l_429_, lean_object* v_k_430_, lean_object* v_inst_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(v_inst_428_, v_l_429_, v_k_430_, v_inst_431_);
lean_dec(v_inst_431_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098(lean_object* v_00_u03b1_433_, lean_object* v_00_u03b2_434_, lean_object* v_inst_435_, lean_object* v_inst_436_, lean_object* v_inst_437_, lean_object* v_l_438_, lean_object* v_k_439_, lean_object* v_inst_440_){
_start:
{
lean_object* v___x_441_; 
v___x_441_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(v_inst_435_, v_l_438_, v_k_439_, v_inst_440_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___boxed(lean_object* v_00_u03b1_442_, lean_object* v_00_u03b2_443_, lean_object* v_inst_444_, lean_object* v_inst_445_, lean_object* v_inst_446_, lean_object* v_l_447_, lean_object* v_k_448_, lean_object* v_inst_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098(v_00_u03b1_442_, v_00_u03b2_443_, v_inst_444_, v_inst_445_, v_inst_446_, v_l_447_, v_k_448_, v_inst_449_);
lean_dec(v_inst_449_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(lean_object* v_inst_451_, lean_object* v_k_452_, lean_object* v_l_453_, lean_object* v_fallback_454_){
_start:
{
lean_object* v___x_455_; 
v___x_455_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_451_, v_l_453_, v_k_452_);
if (lean_obj_tag(v___x_455_) == 0)
{
lean_inc(v_fallback_454_);
return v_fallback_454_;
}
else
{
lean_object* v_val_456_; 
v_val_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_val_456_);
lean_dec_ref_known(v___x_455_, 1);
return v_val_456_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg___boxed(lean_object* v_inst_457_, lean_object* v_k_458_, lean_object* v_l_459_, lean_object* v_fallback_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(v_inst_457_, v_k_458_, v_l_459_, v_fallback_460_);
lean_dec(v_fallback_460_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098(lean_object* v_00_u03b1_462_, lean_object* v_00_u03b2_463_, lean_object* v_inst_464_, lean_object* v_inst_465_, lean_object* v_inst_466_, lean_object* v_k_467_, lean_object* v_l_468_, lean_object* v_fallback_469_){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(v_inst_464_, v_k_467_, v_l_468_, v_fallback_469_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___boxed(lean_object* v_00_u03b1_471_, lean_object* v_00_u03b2_472_, lean_object* v_inst_473_, lean_object* v_inst_474_, lean_object* v_inst_475_, lean_object* v_k_476_, lean_object* v_l_477_, lean_object* v_fallback_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l_Std_DTreeMap_Internal_Impl_getD_u2098(v_00_u03b1_471_, v_00_u03b2_472_, v_inst_473_, v_inst_474_, v_inst_475_, v_k_476_, v_l_477_, v_fallback_478_);
lean_dec(v_fallback_478_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___lam__0(lean_object* v_c_480_, lean_object* v_x_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_Std_DTreeMap_Internal_Cell_getEntry_x3f___redArg(v_c_480_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(lean_object* v_inst_484_, lean_object* v_l_485_, lean_object* v_k_486_){
_start:
{
lean_object* v___f_487_; lean_object* v___x_488_; 
v___f_487_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___closed__0));
v___x_488_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_484_, v_k_486_, v_l_485_, v___f_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098(lean_object* v_00_u03b1_489_, lean_object* v_00_u03b2_490_, lean_object* v_inst_491_, lean_object* v_l_492_, lean_object* v_k_493_){
_start:
{
lean_object* v___x_494_; 
v___x_494_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_491_, v_l_492_, v_k_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_u2098___redArg(lean_object* v_inst_495_, lean_object* v_l_496_, lean_object* v_k_497_){
_start:
{
lean_object* v___x_498_; lean_object* v_val_499_; 
v___x_498_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_495_, v_l_496_, v_k_497_);
v_val_499_ = lean_ctor_get(v___x_498_, 0);
lean_inc(v_val_499_);
lean_dec(v___x_498_);
return v_val_499_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_u2098(lean_object* v_00_u03b1_500_, lean_object* v_00_u03b2_501_, lean_object* v_inst_502_, lean_object* v_l_503_, lean_object* v_k_504_, lean_object* v_h_505_){
_start:
{
lean_object* v___x_506_; 
v___x_506_ = l_Std_DTreeMap_Internal_Impl_getEntry_u2098___redArg(v_inst_502_, v_l_503_, v_k_504_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(lean_object* v_inst_507_, lean_object* v_inst_508_, lean_object* v_l_509_, lean_object* v_k_510_){
_start:
{
lean_object* v___x_511_; 
v___x_511_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_507_, v_l_509_, v_k_510_);
if (lean_obj_tag(v___x_511_) == 0)
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_513_ = l_panic___redArg(v_inst_508_, v___x_512_);
return v___x_513_;
}
else
{
lean_object* v_val_514_; 
v_val_514_ = lean_ctor_get(v___x_511_, 0);
lean_inc(v_val_514_);
lean_dec_ref_known(v___x_511_, 1);
return v_val_514_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg___boxed(lean_object* v_inst_515_, lean_object* v_inst_516_, lean_object* v_l_517_, lean_object* v_k_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(v_inst_515_, v_inst_516_, v_l_517_, v_k_518_);
lean_dec_ref(v_inst_516_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098(lean_object* v_00_u03b1_520_, lean_object* v_00_u03b2_521_, lean_object* v_inst_522_, lean_object* v_inst_523_, lean_object* v_l_524_, lean_object* v_k_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(v_inst_522_, v_inst_523_, v_l_524_, v_k_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___boxed(lean_object* v_00_u03b1_527_, lean_object* v_00_u03b2_528_, lean_object* v_inst_529_, lean_object* v_inst_530_, lean_object* v_l_531_, lean_object* v_k_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098(v_00_u03b1_527_, v_00_u03b2_528_, v_inst_529_, v_inst_530_, v_l_531_, v_k_532_);
lean_dec_ref(v_inst_530_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(lean_object* v_inst_534_, lean_object* v_k_535_, lean_object* v_l_536_, lean_object* v_fallback_537_){
_start:
{
lean_object* v___x_538_; 
v___x_538_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_534_, v_l_536_, v_k_535_);
if (lean_obj_tag(v___x_538_) == 0)
{
lean_inc_ref(v_fallback_537_);
return v_fallback_537_;
}
else
{
lean_object* v_val_539_; 
v_val_539_ = lean_ctor_get(v___x_538_, 0);
lean_inc(v_val_539_);
lean_dec_ref_known(v___x_538_, 1);
return v_val_539_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg___boxed(lean_object* v_inst_540_, lean_object* v_k_541_, lean_object* v_l_542_, lean_object* v_fallback_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(v_inst_540_, v_k_541_, v_l_542_, v_fallback_543_);
lean_dec_ref(v_fallback_543_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098(lean_object* v_00_u03b1_545_, lean_object* v_00_u03b2_546_, lean_object* v_inst_547_, lean_object* v_k_548_, lean_object* v_l_549_, lean_object* v_fallback_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(v_inst_547_, v_k_548_, v_l_549_, v_fallback_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___boxed(lean_object* v_00_u03b1_552_, lean_object* v_00_u03b2_553_, lean_object* v_inst_554_, lean_object* v_k_555_, lean_object* v_l_556_, lean_object* v_fallback_557_){
_start:
{
lean_object* v_res_558_; 
v_res_558_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098(v_00_u03b1_552_, v_00_u03b2_553_, v_inst_554_, v_k_555_, v_l_556_, v_fallback_557_);
lean_dec_ref(v_fallback_557_);
return v_res_558_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___lam__0(lean_object* v_c_559_, lean_object* v_x_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l_Std_DTreeMap_Internal_Cell_getKey_x3f___redArg(v_c_559_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(lean_object* v_inst_563_, lean_object* v_l_564_, lean_object* v_k_565_){
_start:
{
lean_object* v___f_566_; lean_object* v___x_567_; 
v___f_566_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___closed__0));
v___x_567_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_563_, v_k_565_, v_l_564_, v___f_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098(lean_object* v_00_u03b1_568_, lean_object* v_00_u03b2_569_, lean_object* v_inst_570_, lean_object* v_l_571_, lean_object* v_k_572_){
_start:
{
lean_object* v___x_573_; 
v___x_573_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_570_, v_l_571_, v_k_572_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_u2098___redArg(lean_object* v_inst_574_, lean_object* v_l_575_, lean_object* v_k_576_){
_start:
{
lean_object* v___x_577_; lean_object* v_val_578_; 
v___x_577_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_574_, v_l_575_, v_k_576_);
v_val_578_ = lean_ctor_get(v___x_577_, 0);
lean_inc(v_val_578_);
lean_dec(v___x_577_);
return v_val_578_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_u2098(lean_object* v_00_u03b1_579_, lean_object* v_00_u03b2_580_, lean_object* v_inst_581_, lean_object* v_l_582_, lean_object* v_k_583_, lean_object* v_h_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = l_Std_DTreeMap_Internal_Impl_getKey_u2098___redArg(v_inst_581_, v_l_582_, v_k_583_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(lean_object* v_inst_586_, lean_object* v_l_587_, lean_object* v_k_588_, lean_object* v_inst_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_586_, v_l_587_, v_k_588_);
if (lean_obj_tag(v___x_590_) == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_591_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_592_ = l_panic___redArg(v_inst_589_, v___x_591_);
return v___x_592_;
}
else
{
lean_object* v_val_593_; 
v_val_593_ = lean_ctor_get(v___x_590_, 0);
lean_inc(v_val_593_);
lean_dec_ref_known(v___x_590_, 1);
return v_val_593_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg___boxed(lean_object* v_inst_594_, lean_object* v_l_595_, lean_object* v_k_596_, lean_object* v_inst_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(v_inst_594_, v_l_595_, v_k_596_, v_inst_597_);
lean_dec(v_inst_597_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098(lean_object* v_00_u03b1_599_, lean_object* v_00_u03b2_600_, lean_object* v_inst_601_, lean_object* v_l_602_, lean_object* v_k_603_, lean_object* v_inst_604_){
_start:
{
lean_object* v___x_605_; 
v___x_605_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(v_inst_601_, v_l_602_, v_k_603_, v_inst_604_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___boxed(lean_object* v_00_u03b1_606_, lean_object* v_00_u03b2_607_, lean_object* v_inst_608_, lean_object* v_l_609_, lean_object* v_k_610_, lean_object* v_inst_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098(v_00_u03b1_606_, v_00_u03b2_607_, v_inst_608_, v_l_609_, v_k_610_, v_inst_611_);
lean_dec(v_inst_611_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(lean_object* v_inst_613_, lean_object* v_k_614_, lean_object* v_l_615_, lean_object* v_fallback_616_){
_start:
{
lean_object* v___x_617_; 
v___x_617_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_613_, v_l_615_, v_k_614_);
if (lean_obj_tag(v___x_617_) == 0)
{
lean_inc(v_fallback_616_);
return v_fallback_616_;
}
else
{
lean_object* v_val_618_; 
v_val_618_ = lean_ctor_get(v___x_617_, 0);
lean_inc(v_val_618_);
lean_dec_ref_known(v___x_617_, 1);
return v_val_618_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg___boxed(lean_object* v_inst_619_, lean_object* v_k_620_, lean_object* v_l_621_, lean_object* v_fallback_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(v_inst_619_, v_k_620_, v_l_621_, v_fallback_622_);
lean_dec(v_fallback_622_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098(lean_object* v_00_u03b1_624_, lean_object* v_00_u03b2_625_, lean_object* v_inst_626_, lean_object* v_k_627_, lean_object* v_l_628_, lean_object* v_fallback_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(v_inst_626_, v_k_627_, v_l_628_, v_fallback_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___boxed(lean_object* v_00_u03b1_631_, lean_object* v_00_u03b2_632_, lean_object* v_inst_633_, lean_object* v_k_634_, lean_object* v_l_635_, lean_object* v_fallback_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098(v_00_u03b1_631_, v_00_u03b2_632_, v_inst_633_, v_k_634_, v_l_635_, v_fallback_636_);
lean_dec(v_fallback_636_);
return v_res_637_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0(lean_object* v_x_638_){
_start:
{
uint8_t v___x_639_; 
v___x_639_ = 0;
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0___boxed(lean_object* v_x_640_){
_start:
{
uint8_t v_res_641_; lean_object* v_r_642_; 
v_res_641_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0(v_x_640_);
lean_dec(v_x_640_);
v_r_642_ = lean_box(v_res_641_);
return v_r_642_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1(lean_object* v_sofar_643_, lean_object* v_step_644_){
_start:
{
if (lean_obj_tag(v_step_644_) == 0)
{
lean_object* v_a_645_; lean_object* v_a_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v_a_645_ = lean_ctor_get(v_step_644_, 0);
v_a_646_ = lean_ctor_get(v_step_644_, 1);
lean_inc(v_a_646_);
lean_inc(v_a_645_);
v___x_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_647_, 0, v_a_645_);
lean_ctor_set(v___x_647_, 1, v_a_646_);
v___x_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_648_, 0, v___x_647_);
return v___x_648_;
}
else
{
lean_object* v_a_649_; lean_object* v___x_650_; 
v_a_649_ = lean_ctor_get(v_step_644_, 2);
v___x_650_ = l_List_head_x3f___redArg(v_a_649_);
if (lean_obj_tag(v___x_650_) == 0)
{
lean_inc(v_sofar_643_);
return v_sofar_643_;
}
else
{
return v___x_650_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1___boxed(lean_object* v_sofar_651_, lean_object* v_step_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1(v_sofar_651_, v_step_652_);
lean_dec_ref(v_step_652_);
lean_dec(v_sofar_651_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg(lean_object* v_l_656_){
_start:
{
lean_object* v___f_657_; lean_object* v___f_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___f_657_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0));
v___f_658_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__1));
v___x_659_ = lean_box(0);
v___x_660_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___f_657_, v___x_659_, v___f_658_, v_l_656_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27(lean_object* v_00_u03b1_661_, lean_object* v_00_u03b2_662_, lean_object* v_inst_663_, lean_object* v_l_664_){
_start:
{
lean_object* v___x_665_; 
v___x_665_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg(v_l_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___boxed(lean_object* v_00_u03b1_666_, lean_object* v_00_u03b2_667_, lean_object* v_inst_668_, lean_object* v_l_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27(v_00_u03b1_666_, v_00_u03b2_667_, v_inst_668_, v_l_669_);
lean_dec_ref(v_inst_668_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1(lean_object* v_x_671_, lean_object* v_x_672_, lean_object* v_x_673_, lean_object* v_r_674_){
_start:
{
lean_object* v___x_675_; 
v___x_675_ = l_List_head_x3f___redArg(v_r_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1___boxed(lean_object* v_x_676_, lean_object* v_x_677_, lean_object* v_x_678_, lean_object* v_r_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1(v_x_676_, v_x_677_, v_x_678_, v_r_679_);
lean_dec(v_r_679_);
lean_dec(v_x_677_);
lean_dec(v_x_676_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg(lean_object* v_l_682_){
_start:
{
lean_object* v___f_683_; lean_object* v___f_684_; lean_object* v___x_685_; 
v___f_683_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0));
v___f_684_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0));
v___x_685_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___f_683_, v_l_682_, v___f_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098(lean_object* v_00_u03b1_686_, lean_object* v_00_u03b2_687_, lean_object* v_inst_688_, lean_object* v_l_689_){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg(v_l_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___boxed(lean_object* v_00_u03b1_691_, lean_object* v_00_u03b2_692_, lean_object* v_inst_693_, lean_object* v_l_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098(v_00_u03b1_691_, v_00_u03b2_692_, v_inst_693_, v_l_694_);
lean_dec_ref(v_inst_693_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_reverse___redArg(lean_object* v_x_696_){
_start:
{
if (lean_obj_tag(v_x_696_) == 0)
{
lean_object* v_size_697_; lean_object* v_k_698_; lean_object* v_v_699_; lean_object* v_l_700_; lean_object* v_r_701_; lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_710_; 
v_size_697_ = lean_ctor_get(v_x_696_, 0);
v_k_698_ = lean_ctor_get(v_x_696_, 1);
v_v_699_ = lean_ctor_get(v_x_696_, 2);
v_l_700_ = lean_ctor_get(v_x_696_, 3);
v_r_701_ = lean_ctor_get(v_x_696_, 4);
v_isSharedCheck_710_ = !lean_is_exclusive(v_x_696_);
if (v_isSharedCheck_710_ == 0)
{
v___x_703_ = v_x_696_;
v_isShared_704_ = v_isSharedCheck_710_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_r_701_);
lean_inc(v_l_700_);
lean_inc(v_v_699_);
lean_inc(v_k_698_);
lean_inc(v_size_697_);
lean_dec(v_x_696_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_710_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_708_; 
v___x_705_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_r_701_);
v___x_706_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_l_700_);
if (v_isShared_704_ == 0)
{
lean_ctor_set(v___x_703_, 4, v___x_706_);
lean_ctor_set(v___x_703_, 3, v___x_705_);
v___x_708_ = v___x_703_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_size_697_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v_k_698_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_v_699_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v___x_705_);
lean_ctor_set(v_reuseFailAlloc_709_, 4, v___x_706_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
}
else
{
return v_x_696_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_reverse(lean_object* v_00_u03b1_711_, lean_object* v_00_u03b2_712_, lean_object* v_x_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_x_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___lam__0(lean_object* v_c_715_, lean_object* v_x_716_){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = l_Std_DTreeMap_Internal_Cell_Const_get_x3f___redArg(v_c_715_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(lean_object* v_inst_719_, lean_object* v_l_720_, lean_object* v_k_721_){
_start:
{
lean_object* v___f_722_; lean_object* v___x_723_; 
v___f_722_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___closed__0));
v___x_723_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_719_, v_k_721_, v_l_720_, v___f_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098(lean_object* v_00_u03b1_724_, lean_object* v_00_u03b2_725_, lean_object* v_inst_726_, lean_object* v_l_727_, lean_object* v_k_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_726_, v_l_727_, v_k_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_u2098___redArg(lean_object* v_inst_730_, lean_object* v_l_731_, lean_object* v_k_732_){
_start:
{
lean_object* v___x_733_; lean_object* v_val_734_; 
v___x_733_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_730_, v_l_731_, v_k_732_);
v_val_734_ = lean_ctor_get(v___x_733_, 0);
lean_inc(v_val_734_);
lean_dec(v___x_733_);
return v_val_734_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_u2098(lean_object* v_00_u03b1_735_, lean_object* v_00_u03b2_736_, lean_object* v_inst_737_, lean_object* v_l_738_, lean_object* v_k_739_, lean_object* v_h_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l_Std_DTreeMap_Internal_Impl_Const_get_u2098___redArg(v_inst_737_, v_l_738_, v_k_739_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(lean_object* v_inst_742_, lean_object* v_l_743_, lean_object* v_k_744_, lean_object* v_inst_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_742_, v_l_743_, v_k_744_);
if (lean_obj_tag(v___x_746_) == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_748_ = l_panic___redArg(v_inst_745_, v___x_747_);
return v___x_748_;
}
else
{
lean_object* v_val_749_; 
v_val_749_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_val_749_);
lean_dec_ref_known(v___x_746_, 1);
return v_val_749_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg___boxed(lean_object* v_inst_750_, lean_object* v_l_751_, lean_object* v_k_752_, lean_object* v_inst_753_){
_start:
{
lean_object* v_res_754_; 
v_res_754_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(v_inst_750_, v_l_751_, v_k_752_, v_inst_753_);
lean_dec(v_inst_753_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098(lean_object* v_00_u03b1_755_, lean_object* v_00_u03b2_756_, lean_object* v_inst_757_, lean_object* v_l_758_, lean_object* v_k_759_, lean_object* v_inst_760_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(v_inst_757_, v_l_758_, v_k_759_, v_inst_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___boxed(lean_object* v_00_u03b1_762_, lean_object* v_00_u03b2_763_, lean_object* v_inst_764_, lean_object* v_l_765_, lean_object* v_k_766_, lean_object* v_inst_767_){
_start:
{
lean_object* v_res_768_; 
v_res_768_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098(v_00_u03b1_762_, v_00_u03b2_763_, v_inst_764_, v_l_765_, v_k_766_, v_inst_767_);
lean_dec(v_inst_767_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(lean_object* v_inst_769_, lean_object* v_l_770_, lean_object* v_k_771_, lean_object* v_fallback_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_769_, v_l_770_, v_k_771_);
if (lean_obj_tag(v___x_773_) == 0)
{
lean_inc(v_fallback_772_);
return v_fallback_772_;
}
else
{
lean_object* v_val_774_; 
v_val_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_val_774_);
lean_dec_ref_known(v___x_773_, 1);
return v_val_774_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg___boxed(lean_object* v_inst_775_, lean_object* v_l_776_, lean_object* v_k_777_, lean_object* v_fallback_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(v_inst_775_, v_l_776_, v_k_777_, v_fallback_778_);
lean_dec(v_fallback_778_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098(lean_object* v_00_u03b1_780_, lean_object* v_00_u03b2_781_, lean_object* v_inst_782_, lean_object* v_l_783_, lean_object* v_k_784_, lean_object* v_fallback_785_){
_start:
{
lean_object* v___x_786_; 
v___x_786_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(v_inst_782_, v_l_783_, v_k_784_, v_fallback_785_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___boxed(lean_object* v_00_u03b1_787_, lean_object* v_00_u03b2_788_, lean_object* v_inst_789_, lean_object* v_l_790_, lean_object* v_k_791_, lean_object* v_fallback_792_){
_start:
{
lean_object* v_res_793_; 
v_res_793_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098(v_00_u03b1_787_, v_00_u03b2_788_, v_inst_789_, v_l_790_, v_k_791_, v_fallback_792_);
lean_dec(v_fallback_792_);
return v_res_793_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0(lean_object* v_x_794_, lean_object* v_c_795_, lean_object* v_x_796_, lean_object* v_r_797_){
_start:
{
if (lean_obj_tag(v_c_795_) == 0)
{
lean_object* v___x_798_; 
v___x_798_ = l_List_head_x3f___redArg(v_r_797_);
return v___x_798_;
}
else
{
lean_object* v_val_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_806_; 
v_val_799_ = lean_ctor_get(v_c_795_, 0);
v_isSharedCheck_806_ = !lean_is_exclusive(v_c_795_);
if (v_isSharedCheck_806_ == 0)
{
v___x_801_ = v_c_795_;
v_isShared_802_ = v_isSharedCheck_806_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_val_799_);
lean_dec(v_c_795_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_806_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v___x_804_; 
if (v_isShared_802_ == 0)
{
v___x_804_ = v___x_801_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_val_799_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
return v___x_804_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0___boxed(lean_object* v_x_807_, lean_object* v_c_808_, lean_object* v_x_809_, lean_object* v_r_810_){
_start:
{
lean_object* v_res_811_; 
v_res_811_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0(v_x_807_, v_c_808_, v_x_809_, v_r_810_);
lean_dec(v_r_810_);
lean_dec(v_x_807_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg(lean_object* v_inst_813_, lean_object* v_k_814_, lean_object* v_t_815_){
_start:
{
lean_object* v___f_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v___f_816_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___closed__0));
v___x_817_ = lean_apply_1(v_inst_813_, v_k_814_);
v___x_818_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___x_817_, v_t_815_, v___f_816_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098(lean_object* v_00_u03b1_819_, lean_object* v_00_u03b2_820_, lean_object* v_inst_821_, lean_object* v_k_822_, lean_object* v_t_823_){
_start:
{
lean_object* v___x_824_; 
v___x_824_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg(v_inst_821_, v_k_822_, v_t_823_);
return v___x_824_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0(lean_object* v_x_825_, lean_object* v_x_826_){
_start:
{
switch(lean_obj_tag(v_x_826_))
{
case 0:
{
lean_object* v_a_827_; lean_object* v_a_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v_a_827_ = lean_ctor_get(v_x_826_, 0);
lean_inc(v_a_827_);
v_a_828_ = lean_ctor_get(v_x_826_, 1);
lean_inc(v_a_828_);
lean_dec_ref_known(v_x_826_, 3);
v___x_829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_829_, 0, v_a_827_);
lean_ctor_set(v___x_829_, 1, v_a_828_);
v___x_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
return v___x_830_;
}
case 1:
{
lean_object* v_a_831_; 
v_a_831_ = lean_ctor_get(v_x_826_, 1);
lean_inc(v_a_831_);
if (lean_obj_tag(v_a_831_) == 0)
{
lean_object* v_a_832_; lean_object* v___x_833_; 
v_a_832_ = lean_ctor_get(v_x_826_, 2);
lean_inc(v_a_832_);
lean_dec_ref_known(v_x_826_, 3);
v___x_833_ = l_List_head_x3f___redArg(v_a_832_);
lean_dec(v_a_832_);
if (lean_obj_tag(v___x_833_) == 0)
{
lean_inc(v_x_825_);
return v_x_825_;
}
else
{
return v___x_833_;
}
}
else
{
lean_object* v_val_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_841_; 
lean_dec_ref_known(v_x_826_, 3);
v_val_834_ = lean_ctor_get(v_a_831_, 0);
v_isSharedCheck_841_ = !lean_is_exclusive(v_a_831_);
if (v_isSharedCheck_841_ == 0)
{
v___x_836_ = v_a_831_;
v_isShared_837_ = v_isSharedCheck_841_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_val_834_);
lean_dec(v_a_831_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_841_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_839_; 
if (v_isShared_837_ == 0)
{
v___x_839_ = v___x_836_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v_val_834_);
v___x_839_ = v_reuseFailAlloc_840_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
return v___x_839_;
}
}
}
}
default: 
{
lean_dec_ref_known(v_x_826_, 3);
lean_inc(v_x_825_);
return v_x_825_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0___boxed(lean_object* v_x_842_, lean_object* v_x_843_){
_start:
{
lean_object* v_res_844_; 
v_res_844_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0(v_x_842_, v_x_843_);
lean_dec(v_x_842_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg(lean_object* v_inst_846_, lean_object* v_k_847_, lean_object* v_t_848_){
_start:
{
lean_object* v___f_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v___f_849_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___closed__0));
v___x_850_ = lean_apply_1(v_inst_846_, v_k_847_);
v___x_851_ = lean_box(0);
v___x_852_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___x_850_, v___x_851_, v___f_849_, v_t_848_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27(lean_object* v_00_u03b1_853_, lean_object* v_00_u03b2_854_, lean_object* v_inst_855_, lean_object* v_k_856_, lean_object* v_t_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg(v_inst_855_, v_k_856_, v_t_857_);
return v___x_858_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0(lean_object* v_inst_859_, lean_object* v_k_860_, lean_object* v_k_x27_861_){
_start:
{
lean_object* v___x_862_; uint8_t v___x_863_; 
v___x_862_ = lean_apply_2(v_inst_859_, v_k_860_, v_k_x27_861_);
v___x_863_ = lean_unbox(v___x_862_);
if (v___x_863_ == 1)
{
uint8_t v___x_864_; 
v___x_864_ = 2;
return v___x_864_;
}
else
{
uint8_t v___x_865_; 
v___x_865_ = lean_unbox(v___x_862_);
return v___x_865_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed(lean_object* v_inst_866_, lean_object* v_k_867_, lean_object* v_k_x27_868_){
_start:
{
uint8_t v_res_869_; lean_object* v_r_870_; 
v_res_869_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0(v_inst_866_, v_k_867_, v_k_x27_868_);
v_r_870_ = lean_box(v_res_869_);
return v_r_870_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg(lean_object* v_inst_871_, lean_object* v_k_872_, lean_object* v_t_873_){
_start:
{
lean_object* v___f_874_; lean_object* v___f_875_; lean_object* v___x_876_; 
v___f_874_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_874_, 0, v_inst_871_);
lean_closure_set(v___f_874_, 1, v_k_872_);
v___f_875_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0));
v___x_876_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___f_874_, v_t_873_, v___f_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098(lean_object* v_00_u03b1_877_, lean_object* v_00_u03b2_878_, lean_object* v_inst_879_, lean_object* v_k_880_, lean_object* v_t_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg(v_inst_879_, v_k_880_, v_t_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1(lean_object* v_x_883_, lean_object* v_x_884_){
_start:
{
switch(lean_obj_tag(v_x_884_))
{
case 0:
{
lean_object* v_a_885_; lean_object* v_a_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v_a_885_ = lean_ctor_get(v_x_884_, 0);
v_a_886_ = lean_ctor_get(v_x_884_, 1);
lean_inc(v_a_886_);
lean_inc(v_a_885_);
v___x_887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_887_, 0, v_a_885_);
lean_ctor_set(v___x_887_, 1, v_a_886_);
v___x_888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
return v___x_888_;
}
case 1:
{
lean_object* v_a_889_; lean_object* v___x_890_; 
v_a_889_ = lean_ctor_get(v_x_884_, 2);
v___x_890_ = l_List_head_x3f___redArg(v_a_889_);
if (lean_obj_tag(v___x_890_) == 0)
{
lean_inc(v_x_883_);
return v_x_883_;
}
else
{
return v___x_890_;
}
}
default: 
{
lean_inc(v_x_883_);
return v_x_883_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1___boxed(lean_object* v_x_891_, lean_object* v_x_892_){
_start:
{
lean_object* v_res_893_; 
v_res_893_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1(v_x_891_, v_x_892_);
lean_dec_ref(v_x_892_);
lean_dec(v_x_891_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg(lean_object* v_inst_895_, lean_object* v_k_896_, lean_object* v_t_897_){
_start:
{
lean_object* v___f_898_; lean_object* v___f_899_; lean_object* v___x_900_; lean_object* v___x_901_; 
v___f_898_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_898_, 0, v_inst_895_);
lean_closure_set(v___f_898_, 1, v_k_896_);
v___f_899_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___closed__0));
v___x_900_ = lean_box(0);
v___x_901_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___f_898_, v___x_900_, v___f_899_, v_t_897_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27(lean_object* v_00_u03b1_902_, lean_object* v_00_u03b2_903_, lean_object* v_inst_904_, lean_object* v_k_905_, lean_object* v_t_906_){
_start:
{
lean_object* v___x_907_; 
v___x_907_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg(v_inst_904_, v_k_905_, v_t_906_);
return v___x_907_;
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
