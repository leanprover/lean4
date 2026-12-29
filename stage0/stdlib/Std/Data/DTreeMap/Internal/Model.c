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
if (!lean_is_scalar(v_l_2_))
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
case 2:
{
lean_dec(v_l_4_);
v_l_2_ = v_r_5_;
goto _start;
}
default: LEAN_UNREACHABLE();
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(lean_object* v_k_29_, lean_object* v_f_30_, lean_object* v_ll_31_, lean_object* v_m_32_, lean_object* v_rr_33_){
_start:
{
if (!lean_is_scalar(v_m_32_))
{
lean_object* v_k_34_; lean_object* v_v_35_; lean_object* v_l_36_; lean_object* v_r_37_; lean_object* v___x_38_; uint8_t v___x_39_; 
v_k_34_ = lean_ctor_get(v_m_32_, 1);
lean_inc_n(v_k_34_, 2);
v_v_35_ = lean_ctor_get(v_m_32_, 2);
lean_inc(v_v_35_);
v_l_36_ = lean_ctor_get(v_m_32_, 3);
lean_inc(v_l_36_);
v_r_37_ = lean_ctor_get(v_m_32_, 4);
lean_inc(v_r_37_);
lean_dec_ref_known(v_m_32_, 5);
lean_inc_ref(v_k_29_);
v___x_38_ = lean_apply_1(v_k_29_, v_k_34_);
v___x_39_ = lean_unbox(v___x_38_);
switch(v___x_39_)
{
case 0:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_40_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_40_, 0, v_k_34_);
lean_ctor_set(v___x_40_, 1, v_v_35_);
v___x_41_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_37_);
lean_dec(v_r_37_);
v___x_42_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_42_, 0, v___x_40_);
lean_ctor_set(v___x_42_, 1, v___x_41_);
v___x_43_ = l_List_appendTR___redArg(v___x_42_, v_rr_33_);
v_m_32_ = v_l_36_;
v_rr_33_ = v___x_43_;
goto _start;
}
case 1:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
lean_dec_ref(v_k_29_);
v___x_45_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_36_);
lean_dec(v_l_36_);
v___x_46_ = l_List_appendTR___redArg(v_ll_31_, v___x_45_);
v___x_47_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_34_, v_v_35_);
v___x_48_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_37_);
lean_dec(v_r_37_);
v___x_49_ = l_List_appendTR___redArg(v___x_48_, v_rr_33_);
v___x_50_ = lean_apply_4(v_f_30_, v___x_46_, v___x_47_, lean_box(0), v___x_49_);
return v___x_50_;
}
case 2:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_51_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_36_);
lean_dec(v_l_36_);
v___x_52_ = l_List_appendTR___redArg(v_ll_31_, v___x_51_);
v___x_53_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_53_, 0, v_k_34_);
lean_ctor_set(v___x_53_, 1, v_v_35_);
v___x_54_ = lean_box(0);
v___x_55_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_53_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
v___x_56_ = l_List_appendTR___redArg(v___x_52_, v___x_55_);
v_ll_31_ = v___x_56_;
v_m_32_ = v_r_37_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_58_; lean_object* v___x_59_; 
lean_dec_ref(v_k_29_);
v___x_58_ = lean_box(0);
v___x_59_ = lean_apply_4(v_f_30_, v_ll_31_, v___x_58_, lean_box(0), v_rr_33_);
return v___x_59_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go(lean_object* v_00_u03b1_60_, lean_object* v_00_u03b2_61_, lean_object* v_00_u03b4_62_, lean_object* v_inst_63_, lean_object* v_k_64_, lean_object* v_l_65_, lean_object* v_f_66_, lean_object* v_ll_67_, lean_object* v_m_68_, lean_object* v_hm_69_, lean_object* v_rr_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(v_k_64_, v_f_66_, v_ll_67_, v_m_68_, v_rr_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition_go___boxed(lean_object* v_00_u03b1_72_, lean_object* v_00_u03b2_73_, lean_object* v_00_u03b4_74_, lean_object* v_inst_75_, lean_object* v_k_76_, lean_object* v_l_77_, lean_object* v_f_78_, lean_object* v_ll_79_, lean_object* v_m_80_, lean_object* v_hm_81_, lean_object* v_rr_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go(v_00_u03b1_72_, v_00_u03b2_73_, v_00_u03b4_74_, v_inst_75_, v_k_76_, v_l_77_, v_f_78_, v_ll_79_, v_m_80_, v_hm_81_, v_rr_82_);
lean_dec(v_l_77_);
lean_dec_ref(v_inst_75_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(lean_object* v_k_84_, lean_object* v_l_85_, lean_object* v_f_86_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_box(0);
v___x_88_ = l_Std_DTreeMap_Internal_Impl_applyPartition_go___redArg(v_k_84_, v_f_86_, v___x_87_, v_l_85_, v___x_87_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition(lean_object* v_00_u03b1_89_, lean_object* v_00_u03b2_90_, lean_object* v_00_u03b4_91_, lean_object* v_inst_92_, lean_object* v_k_93_, lean_object* v_l_94_, lean_object* v_f_95_){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v_k_93_, v_l_94_, v_f_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyPartition___boxed(lean_object* v_00_u03b1_97_, lean_object* v_00_u03b2_98_, lean_object* v_00_u03b4_99_, lean_object* v_inst_100_, lean_object* v_k_101_, lean_object* v_l_102_, lean_object* v_f_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_Std_DTreeMap_Internal_Impl_applyPartition(v_00_u03b1_97_, v_00_u03b2_98_, v_00_u03b4_99_, v_inst_100_, v_k_101_, v_l_102_, v_f_103_);
lean_dec_ref(v_inst_100_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0(lean_object* v_f_105_, lean_object* v_c_106_, lean_object* v_h_107_){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = lean_apply_2(v_f_105_, v_c_106_, lean_box(0));
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell___redArg(lean_object* v_inst_109_, lean_object* v_k_110_, lean_object* v_l_111_, lean_object* v_f_112_){
_start:
{
if (!lean_is_scalar(v_l_111_))
{
lean_object* v_k_113_; lean_object* v_v_114_; lean_object* v_l_115_; lean_object* v_r_116_; lean_object* v___x_117_; uint8_t v___x_118_; 
v_k_113_ = lean_ctor_get(v_l_111_, 1);
lean_inc_n(v_k_113_, 2);
v_v_114_ = lean_ctor_get(v_l_111_, 2);
lean_inc(v_v_114_);
v_l_115_ = lean_ctor_get(v_l_111_, 3);
lean_inc(v_l_115_);
v_r_116_ = lean_ctor_get(v_l_111_, 4);
lean_inc(v_r_116_);
lean_dec_ref_known(v_l_111_, 5);
lean_inc_ref(v_inst_109_);
lean_inc(v_k_110_);
v___x_117_ = lean_apply_2(v_inst_109_, v_k_110_, v_k_113_);
v___x_118_ = lean_unbox(v___x_117_);
switch(v___x_118_)
{
case 0:
{
lean_object* v___f_119_; 
lean_dec(v_r_116_);
lean_dec(v_v_114_);
lean_dec(v_k_113_);
v___f_119_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0), 3, 1);
lean_closure_set(v___f_119_, 0, v_f_112_);
v_l_111_ = v_l_115_;
v_f_112_ = v___f_119_;
goto _start;
}
case 1:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
lean_dec(v_r_116_);
lean_dec(v_l_115_);
lean_dec(v_k_110_);
lean_dec_ref(v_inst_109_);
v___x_121_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_113_, v_v_114_);
v___x_122_ = lean_apply_2(v_f_112_, v___x_121_, lean_box(0));
return v___x_122_;
}
case 2:
{
lean_object* v___f_123_; 
lean_dec(v_l_115_);
lean_dec(v_v_114_);
lean_dec(v_k_113_);
v___f_123_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_applyCell___redArg___lam__0), 3, 1);
lean_closure_set(v___f_123_, 0, v_f_112_);
v_l_111_ = v_r_116_;
v_f_112_ = v___f_123_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_125_; lean_object* v___x_126_; 
lean_dec(v_k_110_);
lean_dec_ref(v_inst_109_);
v___x_125_ = lean_box(0);
v___x_126_ = lean_apply_2(v_f_112_, v___x_125_, lean_box(0));
return v___x_126_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_applyCell(lean_object* v_00_u03b1_127_, lean_object* v_00_u03b2_128_, lean_object* v_00_u03b4_129_, lean_object* v_inst_130_, lean_object* v_k_131_, lean_object* v_l_132_, lean_object* v_f_133_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_130_, v_k_131_, v_l_132_, v_f_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg(lean_object* v_x_135_){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = lean_obj_tag_nat(v_x_135_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg___boxed(lean_object* v_x_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___redArg(v_x_137_);
lean_dec_ref(v_x_137_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl(lean_object* v_00_u03b1_139_, lean_object* v_00_u03b2_140_, lean_object* v_inst_141_, lean_object* v_k_142_, lean_object* v_x_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = lean_obj_tag_nat(v_x_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl___boxed(lean_object* v_00_u03b1_145_, lean_object* v_00_u03b2_146_, lean_object* v_inst_147_, lean_object* v_k_148_, lean_object* v_x_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorIdx___impl(v_00_u03b1_145_, v_00_u03b2_146_, v_inst_147_, v_k_148_, v_x_149_);
lean_dec_ref(v_x_149_);
lean_dec_ref(v_k_148_);
lean_dec_ref(v_inst_147_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(lean_object* v_t_151_, lean_object* v_k_152_){
_start:
{
switch(lean_ptr_tag(v_t_151_))
{
case 0:
{
lean_object* v_a_153_; lean_object* v_a_154_; lean_object* v_a_155_; lean_object* v___x_156_; 
v_a_153_ = lean_ctor_get(v_t_151_, 0);
lean_inc(v_a_153_);
v_a_154_ = lean_ctor_get(v_t_151_, 1);
lean_inc(v_a_154_);
v_a_155_ = lean_ctor_get(v_t_151_, 2);
lean_inc(v_a_155_);
lean_dec_ref_known(v_t_151_, 3);
v___x_156_ = lean_apply_4(v_k_152_, v_a_153_, lean_box(0), v_a_154_, v_a_155_);
return v___x_156_;
}
case 1:
{
lean_object* v_a_157_; lean_object* v_a_158_; lean_object* v_a_159_; lean_object* v___x_160_; 
v_a_157_ = lean_ctor_get(v_t_151_, 0);
lean_inc(v_a_157_);
v_a_158_ = lean_ctor_get(v_t_151_, 1);
lean_inc(v_a_158_);
v_a_159_ = lean_ctor_get(v_t_151_, 2);
lean_inc(v_a_159_);
lean_dec_ref_known(v_t_151_, 3);
v___x_160_ = lean_apply_3(v_k_152_, v_a_157_, v_a_158_, v_a_159_);
return v___x_160_;
}
case 2:
{
lean_object* v_a_161_; lean_object* v_a_162_; lean_object* v_a_163_; lean_object* v___x_164_; 
v_a_161_ = lean_ctor_get(v_t_151_, 0);
lean_inc(v_a_161_);
v_a_162_ = lean_ctor_get(v_t_151_, 1);
lean_inc(v_a_162_);
v_a_163_ = lean_ctor_get(v_t_151_, 2);
lean_inc(v_a_163_);
lean_dec_ref_known(v_t_151_, 3);
v___x_164_ = lean_apply_4(v_k_152_, v_a_161_, v_a_162_, lean_box(0), v_a_163_);
return v___x_164_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim(lean_object* v_00_u03b1_165_, lean_object* v_00_u03b2_166_, lean_object* v_inst_167_, lean_object* v_k_168_, lean_object* v_motive_169_, lean_object* v_ctorIdx_170_, lean_object* v_t_171_, lean_object* v_h_172_, lean_object* v_k_173_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_171_, v_k_173_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___boxed(lean_object* v_00_u03b1_175_, lean_object* v_00_u03b2_176_, lean_object* v_inst_177_, lean_object* v_k_178_, lean_object* v_motive_179_, lean_object* v_ctorIdx_180_, lean_object* v_t_181_, lean_object* v_h_182_, lean_object* v_k_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim(v_00_u03b1_175_, v_00_u03b2_176_, v_inst_177_, v_k_178_, v_motive_179_, v_ctorIdx_180_, v_t_181_, v_h_182_, v_k_183_);
lean_dec(v_ctorIdx_180_);
lean_dec_ref(v_k_178_);
lean_dec_ref(v_inst_177_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim___redArg(lean_object* v_t_185_, lean_object* v_lt_186_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_185_, v_lt_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim(lean_object* v_00_u03b1_188_, lean_object* v_00_u03b2_189_, lean_object* v_inst_190_, lean_object* v_k_191_, lean_object* v_motive_192_, lean_object* v_t_193_, lean_object* v_h_194_, lean_object* v_lt_195_){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_193_, v_lt_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim___boxed(lean_object* v_00_u03b1_197_, lean_object* v_00_u03b2_198_, lean_object* v_inst_199_, lean_object* v_k_200_, lean_object* v_motive_201_, lean_object* v_t_202_, lean_object* v_h_203_, lean_object* v_lt_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_lt_elim(v_00_u03b1_197_, v_00_u03b2_198_, v_inst_199_, v_k_200_, v_motive_201_, v_t_202_, v_h_203_, v_lt_204_);
lean_dec_ref(v_k_200_);
lean_dec_ref(v_inst_199_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim___redArg(lean_object* v_t_206_, lean_object* v_eq_207_){
_start:
{
lean_object* v___x_208_; 
v___x_208_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_206_, v_eq_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim(lean_object* v_00_u03b1_209_, lean_object* v_00_u03b2_210_, lean_object* v_inst_211_, lean_object* v_k_212_, lean_object* v_motive_213_, lean_object* v_t_214_, lean_object* v_h_215_, lean_object* v_eq_216_){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_214_, v_eq_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim___boxed(lean_object* v_00_u03b1_218_, lean_object* v_00_u03b2_219_, lean_object* v_inst_220_, lean_object* v_k_221_, lean_object* v_motive_222_, lean_object* v_t_223_, lean_object* v_h_224_, lean_object* v_eq_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_eq_elim(v_00_u03b1_218_, v_00_u03b2_219_, v_inst_220_, v_k_221_, v_motive_222_, v_t_223_, v_h_224_, v_eq_225_);
lean_dec_ref(v_k_221_);
lean_dec_ref(v_inst_220_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim___redArg(lean_object* v_t_227_, lean_object* v_gt_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_227_, v_gt_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim(lean_object* v_00_u03b1_230_, lean_object* v_00_u03b2_231_, lean_object* v_inst_232_, lean_object* v_k_233_, lean_object* v_motive_234_, lean_object* v_t_235_, lean_object* v_h_236_, lean_object* v_gt_237_){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_ctorElim___redArg(v_t_235_, v_gt_237_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim___boxed(lean_object* v_00_u03b1_239_, lean_object* v_00_u03b2_240_, lean_object* v_inst_241_, lean_object* v_k_242_, lean_object* v_motive_243_, lean_object* v_t_244_, lean_object* v_h_245_, lean_object* v_gt_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Std_DTreeMap_Internal_Impl_ExplorationStep_gt_elim(v_00_u03b1_239_, v_00_u03b2_240_, v_inst_241_, v_k_242_, v_motive_243_, v_t_244_, v_h_245_, v_gt_246_);
lean_dec_ref(v_k_242_);
lean_dec_ref(v_inst_241_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore___redArg(lean_object* v_k_251_, lean_object* v_init_252_, lean_object* v_inner_253_, lean_object* v_l_254_){
_start:
{
if (!lean_is_scalar(v_l_254_))
{
lean_object* v_k_255_; lean_object* v_v_256_; lean_object* v_l_257_; lean_object* v_r_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v_k_255_ = lean_ctor_get(v_l_254_, 1);
lean_inc_n(v_k_255_, 2);
v_v_256_ = lean_ctor_get(v_l_254_, 2);
lean_inc(v_v_256_);
v_l_257_ = lean_ctor_get(v_l_254_, 3);
lean_inc(v_l_257_);
v_r_258_ = lean_ctor_get(v_l_254_, 4);
lean_inc(v_r_258_);
lean_dec_ref_known(v_l_254_, 5);
lean_inc_ref(v_k_251_);
v___x_259_ = lean_apply_1(v_k_251_, v_k_255_);
v___x_260_ = lean_unbox(v___x_259_);
switch(v___x_260_)
{
case 0:
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_261_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_258_);
lean_dec(v_r_258_);
v___x_262_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_262_, 0, v_k_255_);
lean_ctor_set(v___x_262_, 1, v_v_256_);
lean_ctor_set(v___x_262_, 2, v___x_261_);
lean_inc(v_inner_253_);
v___x_263_ = lean_apply_2(v_inner_253_, v_init_252_, v___x_262_);
v_init_252_ = v___x_263_;
v_l_254_ = v_l_257_;
goto _start;
}
case 1:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
lean_dec_ref(v_k_251_);
v___x_265_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_257_);
lean_dec(v_l_257_);
v___x_266_ = l_Std_DTreeMap_Internal_Cell_ofEq___redArg(v_k_255_, v_v_256_);
v___x_267_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_r_258_);
lean_dec(v_r_258_);
v___x_268_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_268_, 0, v___x_265_);
lean_ctor_set(v___x_268_, 1, v___x_266_);
lean_ctor_set(v___x_268_, 2, v___x_267_);
v___x_269_ = lean_apply_2(v_inner_253_, v_init_252_, v___x_268_);
return v___x_269_;
}
case 2:
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_270_ = l_Std_DTreeMap_Internal_Impl_toListModel___redArg(v_l_257_);
lean_dec(v_l_257_);
v___x_271_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_271_, 0, v___x_270_);
lean_ctor_set(v___x_271_, 1, v_k_255_);
lean_ctor_set(v___x_271_, 2, v_v_256_);
lean_inc(v_inner_253_);
v___x_272_ = lean_apply_2(v_inner_253_, v_init_252_, v___x_271_);
v_init_252_ = v___x_272_;
v_l_254_ = v_r_258_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_274_; lean_object* v___x_275_; 
lean_dec_ref(v_k_251_);
v___x_274_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_explore___redArg___closed__0));
v___x_275_ = lean_apply_2(v_inner_253_, v_init_252_, v___x_274_);
return v___x_275_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore(lean_object* v_00_u03b1_276_, lean_object* v_00_u03b2_277_, lean_object* v_00_u03b3_278_, lean_object* v_inst_279_, lean_object* v_k_280_, lean_object* v_init_281_, lean_object* v_inner_282_, lean_object* v_l_283_){
_start:
{
lean_object* v___x_284_; 
v___x_284_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v_k_280_, v_init_281_, v_inner_282_, v_l_283_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_explore___boxed(lean_object* v_00_u03b1_285_, lean_object* v_00_u03b2_286_, lean_object* v_00_u03b3_287_, lean_object* v_inst_288_, lean_object* v_k_289_, lean_object* v_init_290_, lean_object* v_inner_291_, lean_object* v_l_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Std_DTreeMap_Internal_Impl_explore(v_00_u03b1_285_, v_00_u03b2_286_, v_00_u03b3_287_, v_inst_288_, v_k_289_, v_init_290_, v_inner_291_, v_l_292_);
lean_dec_ref(v_inst_288_);
return v_res_293_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0(lean_object* v_c_294_, lean_object* v_x_295_){
_start:
{
uint8_t v___x_296_; 
v___x_296_ = l_Std_DTreeMap_Internal_Cell_contains___redArg(v_c_294_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0___boxed(lean_object* v_c_297_, lean_object* v_x_298_){
_start:
{
uint8_t v_res_299_; lean_object* v_r_300_; 
v_res_299_ = l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___lam__0(v_c_297_, v_x_298_);
lean_dec(v_c_297_);
v_r_300_ = lean_box(v_res_299_);
return v_r_300_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg(lean_object* v_inst_302_, lean_object* v_l_303_, lean_object* v_k_304_){
_start:
{
lean_object* v___f_305_; lean_object* v___x_306_; 
v___f_305_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg___closed__0));
v___x_306_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_302_, v_k_304_, v_l_303_, v___f_305_);
return v___x_306_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains_u2098(lean_object* v_00_u03b1_307_, lean_object* v_00_u03b2_308_, lean_object* v_inst_309_, lean_object* v_l_310_, lean_object* v_k_311_){
_start:
{
lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_312_ = l_Std_DTreeMap_Internal_Impl_contains_u2098___redArg(v_inst_309_, v_l_310_, v_k_311_);
v___x_313_ = lean_unbox(v___x_312_);
lean_dec(v___x_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains_u2098___boxed(lean_object* v_00_u03b1_314_, lean_object* v_00_u03b2_315_, lean_object* v_inst_316_, lean_object* v_l_317_, lean_object* v_k_318_){
_start:
{
uint8_t v_res_319_; lean_object* v_r_320_; 
v_res_319_ = l_Std_DTreeMap_Internal_Impl_contains_u2098(v_00_u03b1_314_, v_00_u03b2_315_, v_inst_316_, v_l_317_, v_k_318_);
v_r_320_ = lean_box(v_res_319_);
return v_r_320_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___lam__0(lean_object* v_c_321_, lean_object* v_x_322_){
_start:
{
lean_object* v___x_323_; 
v___x_323_ = l_Std_DTreeMap_Internal_Cell_get_x3f___redArg(v_c_321_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(lean_object* v_inst_325_, lean_object* v_l_326_, lean_object* v_k_327_){
_start:
{
lean_object* v___f_328_; lean_object* v___x_329_; 
v___f_328_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg___closed__0));
v___x_329_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_325_, v_k_327_, v_l_326_, v___f_328_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f_u2098(lean_object* v_00_u03b1_330_, lean_object* v_00_u03b2_331_, lean_object* v_inst_332_, lean_object* v_inst_333_, lean_object* v_inst_334_, lean_object* v_l_335_, lean_object* v_k_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_332_, v_l_335_, v_k_336_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_u2098___redArg(lean_object* v_inst_338_, lean_object* v_l_339_, lean_object* v_k_340_){
_start:
{
lean_object* v___x_341_; lean_object* v_val_342_; 
v___x_341_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_338_, v_l_339_, v_k_340_);
v_val_342_ = lean_ctor_get(v___x_341_, 0);
lean_inc(v_val_342_);
lean_dec(v___x_341_);
return v_val_342_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_u2098(lean_object* v_00_u03b1_343_, lean_object* v_00_u03b2_344_, lean_object* v_inst_345_, lean_object* v_inst_346_, lean_object* v_inst_347_, lean_object* v_l_348_, lean_object* v_k_349_, lean_object* v_h_350_){
_start:
{
lean_object* v___x_351_; 
v___x_351_ = l_Std_DTreeMap_Internal_Impl_get_u2098___redArg(v_inst_345_, v_l_348_, v_k_349_);
return v___x_351_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3(void){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_355_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__2));
v___x_356_ = lean_unsigned_to_nat(14u);
v___x_357_ = lean_unsigned_to_nat(22u);
v___x_358_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__1));
v___x_359_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__0));
v___x_360_ = l_mkPanicMessageWithDecl(v___x_359_, v___x_358_, v___x_357_, v___x_356_, v___x_355_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(lean_object* v_inst_361_, lean_object* v_l_362_, lean_object* v_k_363_, lean_object* v_inst_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_361_, v_l_362_, v_k_363_);
if (!lean_is_scalar(v___x_365_))
{
lean_object* v_val_368_; 
v_val_368_ = lean_ctor_get(v___x_365_, 0);
lean_inc(v_val_368_);
lean_dec_ref_known(v___x_365_, 1);
return v_val_368_;
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_367_ = l_panic___redArg(v_inst_364_, v___x_366_);
return v___x_367_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___boxed(lean_object* v_inst_369_, lean_object* v_l_370_, lean_object* v_k_371_, lean_object* v_inst_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(v_inst_369_, v_l_370_, v_k_371_, v_inst_372_);
lean_dec(v_inst_372_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098(lean_object* v_00_u03b1_374_, lean_object* v_00_u03b2_375_, lean_object* v_inst_376_, lean_object* v_inst_377_, lean_object* v_inst_378_, lean_object* v_l_379_, lean_object* v_k_380_, lean_object* v_inst_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg(v_inst_376_, v_l_379_, v_k_380_, v_inst_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21_u2098___boxed(lean_object* v_00_u03b1_383_, lean_object* v_00_u03b2_384_, lean_object* v_inst_385_, lean_object* v_inst_386_, lean_object* v_inst_387_, lean_object* v_l_388_, lean_object* v_k_389_, lean_object* v_inst_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Std_DTreeMap_Internal_Impl_get_x21_u2098(v_00_u03b1_383_, v_00_u03b2_384_, v_inst_385_, v_inst_386_, v_inst_387_, v_l_388_, v_k_389_, v_inst_390_);
lean_dec(v_inst_390_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(lean_object* v_inst_392_, lean_object* v_k_393_, lean_object* v_l_394_, lean_object* v_fallback_395_){
_start:
{
lean_object* v___x_396_; 
v___x_396_ = l_Std_DTreeMap_Internal_Impl_get_x3f_u2098___redArg(v_inst_392_, v_l_394_, v_k_393_);
if (!lean_is_scalar(v___x_396_))
{
lean_object* v_val_397_; 
v_val_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_val_397_);
lean_dec_ref_known(v___x_396_, 1);
return v_val_397_;
}
else
{
lean_inc(v_fallback_395_);
return v_fallback_395_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg___boxed(lean_object* v_inst_398_, lean_object* v_k_399_, lean_object* v_l_400_, lean_object* v_fallback_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(v_inst_398_, v_k_399_, v_l_400_, v_fallback_401_);
lean_dec(v_fallback_401_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098(lean_object* v_00_u03b1_403_, lean_object* v_00_u03b2_404_, lean_object* v_inst_405_, lean_object* v_inst_406_, lean_object* v_inst_407_, lean_object* v_k_408_, lean_object* v_l_409_, lean_object* v_fallback_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = l_Std_DTreeMap_Internal_Impl_getD_u2098___redArg(v_inst_405_, v_k_408_, v_l_409_, v_fallback_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD_u2098___boxed(lean_object* v_00_u03b1_412_, lean_object* v_00_u03b2_413_, lean_object* v_inst_414_, lean_object* v_inst_415_, lean_object* v_inst_416_, lean_object* v_k_417_, lean_object* v_l_418_, lean_object* v_fallback_419_){
_start:
{
lean_object* v_res_420_; 
v_res_420_ = l_Std_DTreeMap_Internal_Impl_getD_u2098(v_00_u03b1_412_, v_00_u03b2_413_, v_inst_414_, v_inst_415_, v_inst_416_, v_k_417_, v_l_418_, v_fallback_419_);
lean_dec(v_fallback_419_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___lam__0(lean_object* v_c_421_, lean_object* v_x_422_){
_start:
{
lean_object* v___x_423_; 
v___x_423_ = l_Std_DTreeMap_Internal_Cell_getEntry_x3f___redArg(v_c_421_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(lean_object* v_inst_425_, lean_object* v_l_426_, lean_object* v_k_427_){
_start:
{
lean_object* v___f_428_; lean_object* v___x_429_; 
v___f_428_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg___closed__0));
v___x_429_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_425_, v_k_427_, v_l_426_, v___f_428_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098(lean_object* v_00_u03b1_430_, lean_object* v_00_u03b2_431_, lean_object* v_inst_432_, lean_object* v_l_433_, lean_object* v_k_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_432_, v_l_433_, v_k_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_u2098___redArg(lean_object* v_inst_436_, lean_object* v_l_437_, lean_object* v_k_438_){
_start:
{
lean_object* v___x_439_; lean_object* v_val_440_; 
v___x_439_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_436_, v_l_437_, v_k_438_);
v_val_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_val_440_);
lean_dec(v___x_439_);
return v_val_440_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_u2098(lean_object* v_00_u03b1_441_, lean_object* v_00_u03b2_442_, lean_object* v_inst_443_, lean_object* v_l_444_, lean_object* v_k_445_, lean_object* v_h_446_){
_start:
{
lean_object* v___x_447_; 
v___x_447_ = l_Std_DTreeMap_Internal_Impl_getEntry_u2098___redArg(v_inst_443_, v_l_444_, v_k_445_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(lean_object* v_inst_448_, lean_object* v_inst_449_, lean_object* v_l_450_, lean_object* v_k_451_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_448_, v_l_450_, v_k_451_);
if (!lean_is_scalar(v___x_452_))
{
lean_object* v_val_455_; 
v_val_455_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_val_455_);
lean_dec_ref_known(v___x_452_, 1);
return v_val_455_;
}
else
{
lean_object* v___x_453_; lean_object* v___x_454_; 
v___x_453_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_454_ = l_panic___redArg(v_inst_449_, v___x_453_);
return v___x_454_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg___boxed(lean_object* v_inst_456_, lean_object* v_inst_457_, lean_object* v_l_458_, lean_object* v_k_459_){
_start:
{
lean_object* v_res_460_; 
v_res_460_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(v_inst_456_, v_inst_457_, v_l_458_, v_k_459_);
lean_dec_ref(v_inst_457_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098(lean_object* v_00_u03b1_461_, lean_object* v_00_u03b2_462_, lean_object* v_inst_463_, lean_object* v_inst_464_, lean_object* v_l_465_, lean_object* v_k_466_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___redArg(v_inst_463_, v_inst_464_, v_l_465_, v_k_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098___boxed(lean_object* v_00_u03b1_468_, lean_object* v_00_u03b2_469_, lean_object* v_inst_470_, lean_object* v_inst_471_, lean_object* v_l_472_, lean_object* v_k_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21_u2098(v_00_u03b1_468_, v_00_u03b2_469_, v_inst_470_, v_inst_471_, v_l_472_, v_k_473_);
lean_dec_ref(v_inst_471_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(lean_object* v_inst_475_, lean_object* v_k_476_, lean_object* v_l_477_, lean_object* v_fallback_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f_u2098___redArg(v_inst_475_, v_l_477_, v_k_476_);
if (!lean_is_scalar(v___x_479_))
{
lean_object* v_val_480_; 
v_val_480_ = lean_ctor_get(v___x_479_, 0);
lean_inc(v_val_480_);
lean_dec_ref_known(v___x_479_, 1);
return v_val_480_;
}
else
{
lean_inc_ref(v_fallback_478_);
return v_fallback_478_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg___boxed(lean_object* v_inst_481_, lean_object* v_k_482_, lean_object* v_l_483_, lean_object* v_fallback_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(v_inst_481_, v_k_482_, v_l_483_, v_fallback_484_);
lean_dec_ref(v_fallback_484_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098(lean_object* v_00_u03b1_486_, lean_object* v_00_u03b2_487_, lean_object* v_inst_488_, lean_object* v_k_489_, lean_object* v_l_490_, lean_object* v_fallback_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___redArg(v_inst_488_, v_k_489_, v_l_490_, v_fallback_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD_u2098___boxed(lean_object* v_00_u03b1_493_, lean_object* v_00_u03b2_494_, lean_object* v_inst_495_, lean_object* v_k_496_, lean_object* v_l_497_, lean_object* v_fallback_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l_Std_DTreeMap_Internal_Impl_getEntryD_u2098(v_00_u03b1_493_, v_00_u03b2_494_, v_inst_495_, v_k_496_, v_l_497_, v_fallback_498_);
lean_dec_ref(v_fallback_498_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___lam__0(lean_object* v_c_500_, lean_object* v_x_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Std_DTreeMap_Internal_Cell_getKey_x3f___redArg(v_c_500_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(lean_object* v_inst_504_, lean_object* v_l_505_, lean_object* v_k_506_){
_start:
{
lean_object* v___f_507_; lean_object* v___x_508_; 
v___f_507_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg___closed__0));
v___x_508_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_504_, v_k_506_, v_l_505_, v___f_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098(lean_object* v_00_u03b1_509_, lean_object* v_00_u03b2_510_, lean_object* v_inst_511_, lean_object* v_l_512_, lean_object* v_k_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_511_, v_l_512_, v_k_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_u2098___redArg(lean_object* v_inst_515_, lean_object* v_l_516_, lean_object* v_k_517_){
_start:
{
lean_object* v___x_518_; lean_object* v_val_519_; 
v___x_518_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_515_, v_l_516_, v_k_517_);
v_val_519_ = lean_ctor_get(v___x_518_, 0);
lean_inc(v_val_519_);
lean_dec(v___x_518_);
return v_val_519_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_u2098(lean_object* v_00_u03b1_520_, lean_object* v_00_u03b2_521_, lean_object* v_inst_522_, lean_object* v_l_523_, lean_object* v_k_524_, lean_object* v_h_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Std_DTreeMap_Internal_Impl_getKey_u2098___redArg(v_inst_522_, v_l_523_, v_k_524_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(lean_object* v_inst_527_, lean_object* v_l_528_, lean_object* v_k_529_, lean_object* v_inst_530_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_527_, v_l_528_, v_k_529_);
if (!lean_is_scalar(v___x_531_))
{
lean_object* v_val_534_; 
v_val_534_ = lean_ctor_get(v___x_531_, 0);
lean_inc(v_val_534_);
lean_dec_ref_known(v___x_531_, 1);
return v_val_534_;
}
else
{
lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_532_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_533_ = l_panic___redArg(v_inst_530_, v___x_532_);
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg___boxed(lean_object* v_inst_535_, lean_object* v_l_536_, lean_object* v_k_537_, lean_object* v_inst_538_){
_start:
{
lean_object* v_res_539_; 
v_res_539_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(v_inst_535_, v_l_536_, v_k_537_, v_inst_538_);
lean_dec(v_inst_538_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098(lean_object* v_00_u03b1_540_, lean_object* v_00_u03b2_541_, lean_object* v_inst_542_, lean_object* v_l_543_, lean_object* v_k_544_, lean_object* v_inst_545_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___redArg(v_inst_542_, v_l_543_, v_k_544_, v_inst_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098___boxed(lean_object* v_00_u03b1_547_, lean_object* v_00_u03b2_548_, lean_object* v_inst_549_, lean_object* v_l_550_, lean_object* v_k_551_, lean_object* v_inst_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Std_DTreeMap_Internal_Impl_getKey_x21_u2098(v_00_u03b1_547_, v_00_u03b2_548_, v_inst_549_, v_l_550_, v_k_551_, v_inst_552_);
lean_dec(v_inst_552_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(lean_object* v_inst_554_, lean_object* v_k_555_, lean_object* v_l_556_, lean_object* v_fallback_557_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f_u2098___redArg(v_inst_554_, v_l_556_, v_k_555_);
if (!lean_is_scalar(v___x_558_))
{
lean_object* v_val_559_; 
v_val_559_ = lean_ctor_get(v___x_558_, 0);
lean_inc(v_val_559_);
lean_dec_ref_known(v___x_558_, 1);
return v_val_559_;
}
else
{
lean_inc(v_fallback_557_);
return v_fallback_557_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg___boxed(lean_object* v_inst_560_, lean_object* v_k_561_, lean_object* v_l_562_, lean_object* v_fallback_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(v_inst_560_, v_k_561_, v_l_562_, v_fallback_563_);
lean_dec(v_fallback_563_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098(lean_object* v_00_u03b1_565_, lean_object* v_00_u03b2_566_, lean_object* v_inst_567_, lean_object* v_k_568_, lean_object* v_l_569_, lean_object* v_fallback_570_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___redArg(v_inst_567_, v_k_568_, v_l_569_, v_fallback_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD_u2098___boxed(lean_object* v_00_u03b1_572_, lean_object* v_00_u03b2_573_, lean_object* v_inst_574_, lean_object* v_k_575_, lean_object* v_l_576_, lean_object* v_fallback_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l_Std_DTreeMap_Internal_Impl_getKeyD_u2098(v_00_u03b1_572_, v_00_u03b2_573_, v_inst_574_, v_k_575_, v_l_576_, v_fallback_577_);
lean_dec(v_fallback_577_);
return v_res_578_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0(lean_object* v_x_579_){
_start:
{
uint8_t v___x_580_; 
v___x_580_ = 0;
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0___boxed(lean_object* v_x_581_){
_start:
{
uint8_t v_res_582_; lean_object* v_r_583_; 
v_res_582_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__0(v_x_581_);
lean_dec(v_x_581_);
v_r_583_ = lean_box(v_res_582_);
return v_r_583_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1(lean_object* v_sofar_584_, lean_object* v_step_585_){
_start:
{
if (lean_ptr_tag(v_step_585_) == 0)
{
lean_object* v_a_586_; lean_object* v_a_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v_a_586_ = lean_ctor_get(v_step_585_, 0);
v_a_587_ = lean_ctor_get(v_step_585_, 1);
lean_inc(v_a_587_);
lean_inc(v_a_586_);
v___x_588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_588_, 0, v_a_586_);
lean_ctor_set(v___x_588_, 1, v_a_587_);
v___x_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_589_, 0, v___x_588_);
return v___x_589_;
}
else
{
lean_object* v_a_590_; lean_object* v___x_591_; 
v_a_590_ = lean_ctor_get(v_step_585_, 2);
v___x_591_ = l_List_head_x3f___redArg(v_a_590_);
if (!lean_is_scalar(v___x_591_))
{
return v___x_591_;
}
else
{
lean_inc(v_sofar_584_);
return v_sofar_584_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1___boxed(lean_object* v_sofar_592_, lean_object* v_step_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___lam__1(v_sofar_592_, v_step_593_);
lean_dec_ref(v_step_593_);
lean_dec(v_sofar_592_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg(lean_object* v_l_597_){
_start:
{
lean_object* v___f_598_; lean_object* v___f_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v___f_598_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0));
v___f_599_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__1));
v___x_600_ = lean_box(0);
v___x_601_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___f_598_, v___x_600_, v___f_599_, v_l_597_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27(lean_object* v_00_u03b1_602_, lean_object* v_00_u03b2_603_, lean_object* v_inst_604_, lean_object* v_l_605_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg(v_l_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___boxed(lean_object* v_00_u03b1_607_, lean_object* v_00_u03b2_608_, lean_object* v_inst_609_, lean_object* v_l_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27(v_00_u03b1_607_, v_00_u03b2_608_, v_inst_609_, v_l_610_);
lean_dec_ref(v_inst_609_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1(lean_object* v_x_612_, lean_object* v_x_613_, lean_object* v_x_614_, lean_object* v_r_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_List_head_x3f___redArg(v_r_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1___boxed(lean_object* v_x_617_, lean_object* v_x_618_, lean_object* v_x_619_, lean_object* v_r_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___lam__1(v_x_617_, v_x_618_, v_x_619_, v_r_620_);
lean_dec(v_r_620_);
lean_dec(v_x_618_);
lean_dec(v_x_617_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg(lean_object* v_l_623_){
_start:
{
lean_object* v___f_624_; lean_object* v___f_625_; lean_object* v___x_626_; 
v___f_624_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098_x27___redArg___closed__0));
v___f_625_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0));
v___x_626_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___f_624_, v_l_623_, v___f_625_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098(lean_object* v_00_u03b1_627_, lean_object* v_00_u03b2_628_, lean_object* v_inst_629_, lean_object* v_l_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg(v_l_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___boxed(lean_object* v_00_u03b1_632_, lean_object* v_00_u03b2_633_, lean_object* v_inst_634_, lean_object* v_l_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098(v_00_u03b1_632_, v_00_u03b2_633_, v_inst_634_, v_l_635_);
lean_dec_ref(v_inst_634_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_reverse___redArg(lean_object* v_x_637_){
_start:
{
if (!lean_is_scalar(v_x_637_))
{
lean_object* v_size_638_; lean_object* v_k_639_; lean_object* v_v_640_; lean_object* v_l_641_; lean_object* v_r_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_651_; 
v_size_638_ = lean_ctor_get(v_x_637_, 0);
v_k_639_ = lean_ctor_get(v_x_637_, 1);
v_v_640_ = lean_ctor_get(v_x_637_, 2);
v_l_641_ = lean_ctor_get(v_x_637_, 3);
v_r_642_ = lean_ctor_get(v_x_637_, 4);
v_isSharedCheck_651_ = !lean_is_exclusive(v_x_637_);
if (v_isSharedCheck_651_ == 0)
{
v___x_644_ = v_x_637_;
v_isShared_645_ = v_isSharedCheck_651_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_r_642_);
lean_inc(v_l_641_);
lean_inc(v_v_640_);
lean_inc(v_k_639_);
lean_inc(v_size_638_);
lean_dec(v_x_637_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_651_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_649_; 
v___x_646_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_r_642_);
v___x_647_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_l_641_);
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 4, v___x_647_);
lean_ctor_set(v___x_644_, 3, v___x_646_);
v___x_649_ = v___x_644_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v_size_638_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_k_639_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_v_640_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v___x_646_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v___x_647_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
}
else
{
return v_x_637_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_reverse(lean_object* v_00_u03b1_652_, lean_object* v_00_u03b2_653_, lean_object* v_x_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = l_Std_DTreeMap_Internal_Impl_reverse___redArg(v_x_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___lam__0(lean_object* v_c_656_, lean_object* v_x_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Std_DTreeMap_Internal_Cell_Const_get_x3f___redArg(v_c_656_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(lean_object* v_inst_660_, lean_object* v_l_661_, lean_object* v_k_662_){
_start:
{
lean_object* v___f_663_; lean_object* v___x_664_; 
v___f_663_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg___closed__0));
v___x_664_ = l_Std_DTreeMap_Internal_Impl_applyCell___redArg(v_inst_660_, v_k_662_, v_l_661_, v___f_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098(lean_object* v_00_u03b1_665_, lean_object* v_00_u03b2_666_, lean_object* v_inst_667_, lean_object* v_l_668_, lean_object* v_k_669_){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_667_, v_l_668_, v_k_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_u2098___redArg(lean_object* v_inst_671_, lean_object* v_l_672_, lean_object* v_k_673_){
_start:
{
lean_object* v___x_674_; lean_object* v_val_675_; 
v___x_674_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_671_, v_l_672_, v_k_673_);
v_val_675_ = lean_ctor_get(v___x_674_, 0);
lean_inc(v_val_675_);
lean_dec(v___x_674_);
return v_val_675_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_u2098(lean_object* v_00_u03b1_676_, lean_object* v_00_u03b2_677_, lean_object* v_inst_678_, lean_object* v_l_679_, lean_object* v_k_680_, lean_object* v_h_681_){
_start:
{
lean_object* v___x_682_; 
v___x_682_ = l_Std_DTreeMap_Internal_Impl_Const_get_u2098___redArg(v_inst_678_, v_l_679_, v_k_680_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(lean_object* v_inst_683_, lean_object* v_l_684_, lean_object* v_k_685_, lean_object* v_inst_686_){
_start:
{
lean_object* v___x_687_; 
v___x_687_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_683_, v_l_684_, v_k_685_);
if (!lean_is_scalar(v___x_687_))
{
lean_object* v_val_690_; 
v_val_690_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_val_690_);
lean_dec_ref_known(v___x_687_, 1);
return v_val_690_;
}
else
{
lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_688_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21_u2098___redArg___closed__3);
v___x_689_ = l_panic___redArg(v_inst_686_, v___x_688_);
return v___x_689_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg___boxed(lean_object* v_inst_691_, lean_object* v_l_692_, lean_object* v_k_693_, lean_object* v_inst_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(v_inst_691_, v_l_692_, v_k_693_, v_inst_694_);
lean_dec(v_inst_694_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098(lean_object* v_00_u03b1_696_, lean_object* v_00_u03b2_697_, lean_object* v_inst_698_, lean_object* v_l_699_, lean_object* v_k_700_, lean_object* v_inst_701_){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___redArg(v_inst_698_, v_l_699_, v_k_700_, v_inst_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098___boxed(lean_object* v_00_u03b1_703_, lean_object* v_00_u03b2_704_, lean_object* v_inst_705_, lean_object* v_l_706_, lean_object* v_k_707_, lean_object* v_inst_708_){
_start:
{
lean_object* v_res_709_; 
v_res_709_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21_u2098(v_00_u03b1_703_, v_00_u03b2_704_, v_inst_705_, v_l_706_, v_k_707_, v_inst_708_);
lean_dec(v_inst_708_);
return v_res_709_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(lean_object* v_inst_710_, lean_object* v_l_711_, lean_object* v_k_712_, lean_object* v_fallback_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f_u2098___redArg(v_inst_710_, v_l_711_, v_k_712_);
if (!lean_is_scalar(v___x_714_))
{
lean_object* v_val_715_; 
v_val_715_ = lean_ctor_get(v___x_714_, 0);
lean_inc(v_val_715_);
lean_dec_ref_known(v___x_714_, 1);
return v_val_715_;
}
else
{
lean_inc(v_fallback_713_);
return v_fallback_713_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg___boxed(lean_object* v_inst_716_, lean_object* v_l_717_, lean_object* v_k_718_, lean_object* v_fallback_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(v_inst_716_, v_l_717_, v_k_718_, v_fallback_719_);
lean_dec(v_fallback_719_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098(lean_object* v_00_u03b1_721_, lean_object* v_00_u03b2_722_, lean_object* v_inst_723_, lean_object* v_l_724_, lean_object* v_k_725_, lean_object* v_fallback_726_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___redArg(v_inst_723_, v_l_724_, v_k_725_, v_fallback_726_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD_u2098___boxed(lean_object* v_00_u03b1_728_, lean_object* v_00_u03b2_729_, lean_object* v_inst_730_, lean_object* v_l_731_, lean_object* v_k_732_, lean_object* v_fallback_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Std_DTreeMap_Internal_Impl_Const_getD_u2098(v_00_u03b1_728_, v_00_u03b2_729_, v_inst_730_, v_l_731_, v_k_732_, v_fallback_733_);
lean_dec(v_fallback_733_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0(lean_object* v_x_735_, lean_object* v_c_736_, lean_object* v_x_737_, lean_object* v_r_738_){
_start:
{
if (!lean_is_scalar(v_c_736_))
{
lean_object* v_val_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_747_; 
v_val_740_ = lean_ctor_get(v_c_736_, 0);
v_isSharedCheck_747_ = !lean_is_exclusive(v_c_736_);
if (v_isSharedCheck_747_ == 0)
{
v___x_742_ = v_c_736_;
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_val_740_);
lean_dec(v_c_736_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_745_; 
if (v_isShared_743_ == 0)
{
v___x_745_ = v___x_742_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_val_740_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
else
{
lean_object* v___x_739_; 
v___x_739_ = l_List_head_x3f___redArg(v_r_738_);
return v___x_739_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0___boxed(lean_object* v_x_748_, lean_object* v_c_749_, lean_object* v_x_750_, lean_object* v_r_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___lam__0(v_x_748_, v_c_749_, v_x_750_, v_r_751_);
lean_dec(v_r_751_);
lean_dec(v_x_748_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg(lean_object* v_inst_754_, lean_object* v_k_755_, lean_object* v_t_756_){
_start:
{
lean_object* v___f_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___f_757_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg___closed__0));
v___x_758_ = lean_apply_1(v_inst_754_, v_k_755_);
v___x_759_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___x_758_, v_t_756_, v___f_757_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098(lean_object* v_00_u03b1_760_, lean_object* v_00_u03b2_761_, lean_object* v_inst_762_, lean_object* v_k_763_, lean_object* v_t_764_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098___redArg(v_inst_762_, v_k_763_, v_t_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0(lean_object* v_x_766_, lean_object* v_x_767_){
_start:
{
switch(lean_ptr_tag(v_x_767_))
{
case 0:
{
lean_object* v_a_768_; lean_object* v_a_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v_a_768_ = lean_ctor_get(v_x_767_, 0);
lean_inc(v_a_768_);
v_a_769_ = lean_ctor_get(v_x_767_, 1);
lean_inc(v_a_769_);
lean_dec_ref_known(v_x_767_, 3);
v___x_770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_770_, 0, v_a_768_);
lean_ctor_set(v___x_770_, 1, v_a_769_);
v___x_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_771_, 0, v___x_770_);
return v___x_771_;
}
case 1:
{
lean_object* v_a_772_; 
v_a_772_ = lean_ctor_get(v_x_767_, 1);
lean_inc(v_a_772_);
if (!lean_is_scalar(v_a_772_))
{
lean_object* v_val_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_782_; 
lean_dec_ref_known(v_x_767_, 3);
v_val_775_ = lean_ctor_get(v_a_772_, 0);
v_isSharedCheck_782_ = !lean_is_exclusive(v_a_772_);
if (v_isSharedCheck_782_ == 0)
{
v___x_777_ = v_a_772_;
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_val_775_);
lean_dec(v_a_772_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_780_; 
if (v_isShared_778_ == 0)
{
v___x_780_ = v___x_777_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_val_775_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
else
{
lean_object* v_a_773_; lean_object* v___x_774_; 
v_a_773_ = lean_ctor_get(v_x_767_, 2);
lean_inc(v_a_773_);
lean_dec_ref_known(v_x_767_, 3);
v___x_774_ = l_List_head_x3f___redArg(v_a_773_);
lean_dec(v_a_773_);
if (!lean_is_scalar(v___x_774_))
{
return v___x_774_;
}
else
{
lean_inc(v_x_766_);
return v_x_766_;
}
}
}
case 2:
{
lean_dec_ref_known(v_x_767_, 3);
lean_inc(v_x_766_);
return v_x_766_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0___boxed(lean_object* v_x_783_, lean_object* v_x_784_){
_start:
{
lean_object* v_res_785_; 
v_res_785_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___lam__0(v_x_783_, v_x_784_);
lean_dec(v_x_783_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg(lean_object* v_inst_787_, lean_object* v_k_788_, lean_object* v_t_789_){
_start:
{
lean_object* v___f_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___f_790_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg___closed__0));
v___x_791_ = lean_apply_1(v_inst_787_, v_k_788_);
v___x_792_ = lean_box(0);
v___x_793_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___x_791_, v___x_792_, v___f_790_, v_t_789_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27(lean_object* v_00_u03b1_794_, lean_object* v_00_u03b2_795_, lean_object* v_inst_796_, lean_object* v_k_797_, lean_object* v_t_798_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_u2098_x27___redArg(v_inst_796_, v_k_797_, v_t_798_);
return v___x_799_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0(lean_object* v_inst_800_, lean_object* v_k_801_, lean_object* v_k_x27_802_){
_start:
{
lean_object* v___x_803_; uint8_t v___x_804_; 
v___x_803_ = lean_apply_2(v_inst_800_, v_k_801_, v_k_x27_802_);
v___x_804_ = lean_unbox(v___x_803_);
if (v___x_804_ == 1)
{
uint8_t v___x_805_; 
v___x_805_ = 2;
return v___x_805_;
}
else
{
uint8_t v___x_806_; 
v___x_806_ = lean_unbox(v___x_803_);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed(lean_object* v_inst_807_, lean_object* v_k_808_, lean_object* v_k_x27_809_){
_start:
{
uint8_t v_res_810_; lean_object* v_r_811_; 
v_res_810_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0(v_inst_807_, v_k_808_, v_k_x27_809_);
v_r_811_ = lean_box(v_res_810_);
return v_r_811_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg(lean_object* v_inst_812_, lean_object* v_k_813_, lean_object* v_t_814_){
_start:
{
lean_object* v___f_815_; lean_object* v___f_816_; lean_object* v___x_817_; 
v___f_815_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_815_, 0, v_inst_812_);
lean_closure_set(v___f_815_, 1, v_k_813_);
v___f_816_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x3f_u2098___redArg___closed__0));
v___x_817_ = l_Std_DTreeMap_Internal_Impl_applyPartition___redArg(v___f_815_, v_t_814_, v___f_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098(lean_object* v_00_u03b1_818_, lean_object* v_00_u03b2_819_, lean_object* v_inst_820_, lean_object* v_k_821_, lean_object* v_t_822_){
_start:
{
lean_object* v___x_823_; 
v___x_823_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg(v_inst_820_, v_k_821_, v_t_822_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1(lean_object* v_x_824_, lean_object* v_x_825_){
_start:
{
switch(lean_ptr_tag(v_x_825_))
{
case 0:
{
lean_object* v_a_826_; lean_object* v_a_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v_a_826_ = lean_ctor_get(v_x_825_, 0);
v_a_827_ = lean_ctor_get(v_x_825_, 1);
lean_inc(v_a_827_);
lean_inc(v_a_826_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v_a_826_);
lean_ctor_set(v___x_828_, 1, v_a_827_);
v___x_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
return v___x_829_;
}
case 1:
{
lean_object* v_a_830_; lean_object* v___x_831_; 
v_a_830_ = lean_ctor_get(v_x_825_, 2);
v___x_831_ = l_List_head_x3f___redArg(v_a_830_);
if (!lean_is_scalar(v___x_831_))
{
return v___x_831_;
}
else
{
lean_inc(v_x_824_);
return v_x_824_;
}
}
case 2:
{
lean_inc(v_x_824_);
return v_x_824_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1___boxed(lean_object* v_x_832_, lean_object* v_x_833_){
_start:
{
lean_object* v_res_834_; 
v_res_834_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___lam__1(v_x_832_, v_x_833_);
lean_dec_ref(v_x_833_);
lean_dec(v_x_832_);
return v_res_834_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg(lean_object* v_inst_836_, lean_object* v_k_837_, lean_object* v_t_838_){
_start:
{
lean_object* v___f_839_; lean_object* v___f_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___f_839_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_839_, 0, v_inst_836_);
lean_closure_set(v___f_839_, 1, v_k_837_);
v___f_840_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg___closed__0));
v___x_841_ = lean_box(0);
v___x_842_ = l_Std_DTreeMap_Internal_Impl_explore___redArg(v___f_839_, v___x_841_, v___f_840_, v_t_838_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27(lean_object* v_00_u03b1_843_, lean_object* v_00_u03b2_844_, lean_object* v_inst_845_, lean_object* v_k_846_, lean_object* v_t_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_u2098_x27___redArg(v_inst_845_, v_k_846_, v_t_847_);
return v___x_848_;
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
