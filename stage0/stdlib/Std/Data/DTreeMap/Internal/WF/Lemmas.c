// Lean compiler output
// Module: Std.Data.DTreeMap.Internal.WF.Lemmas
// Imports: public import Std.Data.DTreeMap.Internal.Model import all Std.Data.Internal.List.Associative import Init.Data.List.Impl import Init.Data.Nat.Internal.Linear import Init.Data.Option.List import Init.Data.Subtype.Basic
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall__1___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balanceL_x21_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balanceL_x21_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_size_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_size_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_Internal_List_getEntry_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_Internal_List_getEntry_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filterMap_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filterMap_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Cell_ofOption_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Cell_ofOption_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Cell_ofOption_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_x21_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_x21_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_x21_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_x21_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_interSmallerFn_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_interSmallerFn_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall__1___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(0);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall__1___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_DTreeMap_Internal_Impl_instCoeTypeForall__1___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall__1(lean_object* v_00_u03b1_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_box(0);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balanceL_x21_match__5_splitter___redArg(lean_object* v_l_7_, lean_object* v_h__1_8_, lean_object* v_h__2_9_){
_start:
{
if (lean_obj_tag(v_l_7_) == 0)
{
lean_object* v_size_10_; lean_object* v_k_11_; lean_object* v_v_12_; lean_object* v_l_13_; lean_object* v_r_14_; lean_object* v___x_15_; 
lean_dec(v_h__1_8_);
v_size_10_ = lean_ctor_get(v_l_7_, 0);
lean_inc(v_size_10_);
v_k_11_ = lean_ctor_get(v_l_7_, 1);
lean_inc(v_k_11_);
v_v_12_ = lean_ctor_get(v_l_7_, 2);
lean_inc(v_v_12_);
v_l_13_ = lean_ctor_get(v_l_7_, 3);
lean_inc(v_l_13_);
v_r_14_ = lean_ctor_get(v_l_7_, 4);
lean_inc(v_r_14_);
lean_dec_ref_known(v_l_7_, 5);
v___x_15_ = lean_apply_5(v_h__2_9_, v_size_10_, v_k_11_, v_v_12_, v_l_13_, v_r_14_);
return v___x_15_;
}
else
{
lean_object* v___x_16_; lean_object* v___x_17_; 
lean_dec(v_h__2_9_);
v___x_16_ = lean_box(0);
v___x_17_ = lean_apply_1(v_h__1_8_, v___x_16_);
return v___x_17_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balanceL_x21_match__5_splitter(lean_object* v_00_u03b1_18_, lean_object* v_00_u03b2_19_, lean_object* v_motive_20_, lean_object* v_l_21_, lean_object* v_h__1_22_, lean_object* v_h__2_23_){
_start:
{
if (lean_obj_tag(v_l_21_) == 0)
{
lean_object* v_size_24_; lean_object* v_k_25_; lean_object* v_v_26_; lean_object* v_l_27_; lean_object* v_r_28_; lean_object* v___x_29_; 
lean_dec(v_h__1_22_);
v_size_24_ = lean_ctor_get(v_l_21_, 0);
lean_inc(v_size_24_);
v_k_25_ = lean_ctor_get(v_l_21_, 1);
lean_inc(v_k_25_);
v_v_26_ = lean_ctor_get(v_l_21_, 2);
lean_inc(v_v_26_);
v_l_27_ = lean_ctor_get(v_l_21_, 3);
lean_inc(v_l_27_);
v_r_28_ = lean_ctor_get(v_l_21_, 4);
lean_inc(v_r_28_);
lean_dec_ref_known(v_l_21_, 5);
v___x_29_ = lean_apply_5(v_h__2_23_, v_size_24_, v_k_25_, v_v_26_, v_l_27_, v_r_28_);
return v___x_29_;
}
else
{
lean_object* v___x_30_; lean_object* v___x_31_; 
lean_dec(v_h__2_23_);
v___x_30_ = lean_box(0);
v___x_31_ = lean_apply_1(v_h__1_22_, v___x_30_);
return v___x_31_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__1_splitter___redArg(lean_object* v_r_32_, lean_object* v_h__1_33_, lean_object* v_h__2_34_){
_start:
{
if (lean_obj_tag(v_r_32_) == 0)
{
lean_object* v_size_35_; lean_object* v_k_36_; lean_object* v_v_37_; lean_object* v_l_38_; lean_object* v_r_39_; lean_object* v___x_40_; 
lean_dec(v_h__1_33_);
v_size_35_ = lean_ctor_get(v_r_32_, 0);
lean_inc(v_size_35_);
v_k_36_ = lean_ctor_get(v_r_32_, 1);
lean_inc(v_k_36_);
v_v_37_ = lean_ctor_get(v_r_32_, 2);
lean_inc(v_v_37_);
v_l_38_ = lean_ctor_get(v_r_32_, 3);
lean_inc(v_l_38_);
v_r_39_ = lean_ctor_get(v_r_32_, 4);
lean_inc(v_r_39_);
lean_dec_ref_known(v_r_32_, 5);
v___x_40_ = lean_apply_6(v_h__2_34_, v_size_35_, v_k_36_, v_v_37_, v_l_38_, v_r_39_, lean_box(0));
return v___x_40_;
}
else
{
lean_object* v___x_41_; 
lean_dec(v_h__2_34_);
v___x_41_ = lean_apply_1(v_h__1_33_, lean_box(0));
return v___x_41_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__1_splitter(lean_object* v_00_u03b1_42_, lean_object* v_00_u03b2_43_, lean_object* v_l_44_, lean_object* v_motive_45_, lean_object* v_r_46_, lean_object* v_h_47_, lean_object* v_h__1_48_, lean_object* v_h__2_49_){
_start:
{
if (lean_obj_tag(v_r_46_) == 0)
{
lean_object* v_size_50_; lean_object* v_k_51_; lean_object* v_v_52_; lean_object* v_l_53_; lean_object* v_r_54_; lean_object* v___x_55_; 
lean_dec(v_h__1_48_);
v_size_50_ = lean_ctor_get(v_r_46_, 0);
lean_inc(v_size_50_);
v_k_51_ = lean_ctor_get(v_r_46_, 1);
lean_inc(v_k_51_);
v_v_52_ = lean_ctor_get(v_r_46_, 2);
lean_inc(v_v_52_);
v_l_53_ = lean_ctor_get(v_r_46_, 3);
lean_inc(v_l_53_);
v_r_54_ = lean_ctor_get(v_r_46_, 4);
lean_inc(v_r_54_);
lean_dec_ref_known(v_r_46_, 5);
v___x_55_ = lean_apply_6(v_h__2_49_, v_size_50_, v_k_51_, v_v_52_, v_l_53_, v_r_54_, lean_box(0));
return v___x_55_;
}
else
{
lean_object* v___x_56_; 
lean_dec(v_h__2_49_);
v___x_56_ = lean_apply_1(v_h__1_48_, lean_box(0));
return v___x_56_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__1_splitter___boxed(lean_object* v_00_u03b1_57_, lean_object* v_00_u03b2_58_, lean_object* v_l_59_, lean_object* v_motive_60_, lean_object* v_r_61_, lean_object* v_h_62_, lean_object* v_h__1_63_, lean_object* v_h__2_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__1_splitter(v_00_u03b1_57_, v_00_u03b2_58_, v_l_59_, v_motive_60_, v_r_61_, v_h_62_, v_h__1_63_, v_h__2_64_);
lean_dec(v_l_59_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__3_splitter___redArg(lean_object* v_l_66_, lean_object* v_h__1_67_, lean_object* v_h__2_68_){
_start:
{
if (lean_obj_tag(v_l_66_) == 0)
{
lean_object* v_size_69_; lean_object* v_k_70_; lean_object* v_v_71_; lean_object* v_l_72_; lean_object* v_r_73_; lean_object* v___x_74_; 
lean_dec(v_h__1_67_);
v_size_69_ = lean_ctor_get(v_l_66_, 0);
lean_inc(v_size_69_);
v_k_70_ = lean_ctor_get(v_l_66_, 1);
lean_inc(v_k_70_);
v_v_71_ = lean_ctor_get(v_l_66_, 2);
lean_inc(v_v_71_);
v_l_72_ = lean_ctor_get(v_l_66_, 3);
lean_inc(v_l_72_);
v_r_73_ = lean_ctor_get(v_l_66_, 4);
lean_inc(v_r_73_);
lean_dec_ref_known(v_l_66_, 5);
v___x_74_ = lean_apply_7(v_h__2_68_, v_size_69_, v_k_70_, v_v_71_, v_l_72_, v_r_73_, lean_box(0), lean_box(0));
return v___x_74_;
}
else
{
lean_object* v___x_75_; 
lean_dec(v_h__2_68_);
v___x_75_ = lean_apply_2(v_h__1_67_, lean_box(0), lean_box(0));
return v___x_75_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__3_splitter(lean_object* v_00_u03b1_76_, lean_object* v_00_u03b2_77_, lean_object* v_r_78_, lean_object* v_motive_79_, lean_object* v_l_80_, lean_object* v_h_81_, lean_object* v_h_82_, lean_object* v_h__1_83_, lean_object* v_h__2_84_){
_start:
{
if (lean_obj_tag(v_l_80_) == 0)
{
lean_object* v_size_85_; lean_object* v_k_86_; lean_object* v_v_87_; lean_object* v_l_88_; lean_object* v_r_89_; lean_object* v___x_90_; 
lean_dec(v_h__1_83_);
v_size_85_ = lean_ctor_get(v_l_80_, 0);
lean_inc(v_size_85_);
v_k_86_ = lean_ctor_get(v_l_80_, 1);
lean_inc(v_k_86_);
v_v_87_ = lean_ctor_get(v_l_80_, 2);
lean_inc(v_v_87_);
v_l_88_ = lean_ctor_get(v_l_80_, 3);
lean_inc(v_l_88_);
v_r_89_ = lean_ctor_get(v_l_80_, 4);
lean_inc(v_r_89_);
lean_dec_ref_known(v_l_80_, 5);
v___x_90_ = lean_apply_7(v_h__2_84_, v_size_85_, v_k_86_, v_v_87_, v_l_88_, v_r_89_, lean_box(0), lean_box(0));
return v___x_90_;
}
else
{
lean_object* v___x_91_; 
lean_dec(v_h__2_84_);
v___x_91_ = lean_apply_2(v_h__1_83_, lean_box(0), lean_box(0));
return v___x_91_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__3_splitter___boxed(lean_object* v_00_u03b1_92_, lean_object* v_00_u03b2_93_, lean_object* v_r_94_, lean_object* v_motive_95_, lean_object* v_l_96_, lean_object* v_h_97_, lean_object* v_h_98_, lean_object* v_h__1_99_, lean_object* v_h__2_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_balance_u2098_match__3_splitter(v_00_u03b1_92_, v_00_u03b2_93_, v_r_94_, v_motive_95_, v_l_96_, v_h_97_, v_h_98_, v_h__1_99_, v_h__2_100_);
lean_dec(v_r_94_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter___redArg(lean_object* v_l_102_, lean_object* v_h__1_103_, lean_object* v_h__2_104_){
_start:
{
if (lean_obj_tag(v_l_102_) == 0)
{
lean_object* v_size_105_; lean_object* v_k_106_; lean_object* v_v_107_; lean_object* v_l_108_; lean_object* v_r_109_; lean_object* v___x_110_; 
lean_dec(v_h__1_103_);
v_size_105_ = lean_ctor_get(v_l_102_, 0);
lean_inc(v_size_105_);
v_k_106_ = lean_ctor_get(v_l_102_, 1);
lean_inc(v_k_106_);
v_v_107_ = lean_ctor_get(v_l_102_, 2);
lean_inc(v_v_107_);
v_l_108_ = lean_ctor_get(v_l_102_, 3);
lean_inc(v_l_108_);
v_r_109_ = lean_ctor_get(v_l_102_, 4);
lean_inc(v_r_109_);
lean_dec_ref_known(v_l_102_, 5);
v___x_110_ = lean_apply_7(v_h__2_104_, v_size_105_, v_k_106_, v_v_107_, v_l_108_, v_r_109_, lean_box(0), lean_box(0));
return v___x_110_;
}
else
{
lean_object* v___x_111_; 
lean_dec(v_h__2_104_);
v___x_111_ = lean_apply_2(v_h__1_103_, lean_box(0), lean_box(0));
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter(lean_object* v_00_u03b1_112_, lean_object* v_00_u03b2_113_, lean_object* v_r_114_, lean_object* v_motive_115_, lean_object* v_l_116_, lean_object* v_hl_117_, lean_object* v_hlr_118_, lean_object* v_h__1_119_, lean_object* v_h__2_120_){
_start:
{
if (lean_obj_tag(v_l_116_) == 0)
{
lean_object* v_size_121_; lean_object* v_k_122_; lean_object* v_v_123_; lean_object* v_l_124_; lean_object* v_r_125_; lean_object* v___x_126_; 
lean_dec(v_h__1_119_);
v_size_121_ = lean_ctor_get(v_l_116_, 0);
lean_inc(v_size_121_);
v_k_122_ = lean_ctor_get(v_l_116_, 1);
lean_inc(v_k_122_);
v_v_123_ = lean_ctor_get(v_l_116_, 2);
lean_inc(v_v_123_);
v_l_124_ = lean_ctor_get(v_l_116_, 3);
lean_inc(v_l_124_);
v_r_125_ = lean_ctor_get(v_l_116_, 4);
lean_inc(v_r_125_);
lean_dec_ref_known(v_l_116_, 5);
v___x_126_ = lean_apply_7(v_h__2_120_, v_size_121_, v_k_122_, v_v_123_, v_l_124_, v_r_125_, lean_box(0), lean_box(0));
return v___x_126_;
}
else
{
lean_object* v___x_127_; 
lean_dec(v_h__2_120_);
v___x_127_ = lean_apply_2(v_h__1_119_, lean_box(0), lean_box(0));
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter___boxed(lean_object* v_00_u03b1_128_, lean_object* v_00_u03b2_129_, lean_object* v_r_130_, lean_object* v_motive_131_, lean_object* v_l_132_, lean_object* v_hl_133_, lean_object* v_hlr_134_, lean_object* v_h__1_135_, lean_object* v_h__2_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__3_splitter(v_00_u03b1_128_, v_00_u03b2_129_, v_r_130_, v_motive_131_, v_l_132_, v_hl_133_, v_hlr_134_, v_h__1_135_, v_h__2_136_);
lean_dec(v_r_130_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter___redArg(lean_object* v_x_138_, lean_object* v_h__1_139_){
_start:
{
lean_object* v_k_140_; lean_object* v_v_141_; lean_object* v_tree_142_; lean_object* v___x_143_; 
v_k_140_ = lean_ctor_get(v_x_138_, 0);
lean_inc(v_k_140_);
v_v_141_ = lean_ctor_get(v_x_138_, 1);
lean_inc(v_v_141_);
v_tree_142_ = lean_ctor_get(v_x_138_, 2);
lean_inc(v_tree_142_);
lean_dec_ref(v_x_138_);
v___x_143_ = lean_apply_5(v_h__1_139_, v_k_140_, v_v_141_, v_tree_142_, lean_box(0), lean_box(0));
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter(lean_object* v_00_u03b1_144_, lean_object* v_00_u03b2_145_, lean_object* v_l_x27_146_, lean_object* v_r_x27_147_, lean_object* v_motive_148_, lean_object* v_x_149_, lean_object* v_h__1_150_){
_start:
{
lean_object* v_k_151_; lean_object* v_v_152_; lean_object* v_tree_153_; lean_object* v___x_154_; 
v_k_151_ = lean_ctor_get(v_x_149_, 0);
lean_inc(v_k_151_);
v_v_152_ = lean_ctor_get(v_x_149_, 1);
lean_inc(v_v_152_);
v_tree_153_ = lean_ctor_get(v_x_149_, 2);
lean_inc(v_tree_153_);
lean_dec_ref(v_x_149_);
v___x_154_ = lean_apply_5(v_h__1_150_, v_k_151_, v_v_152_, v_tree_153_, lean_box(0), lean_box(0));
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter___boxed(lean_object* v_00_u03b1_155_, lean_object* v_00_u03b2_156_, lean_object* v_l_x27_157_, lean_object* v_r_x27_158_, lean_object* v_motive_159_, lean_object* v_x_160_, lean_object* v_h__1_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_match__1_splitter(v_00_u03b1_155_, v_00_u03b2_156_, v_l_x27_157_, v_r_x27_158_, v_motive_159_, v_x_160_, v_h__1_161_);
lean_dec(v_r_x27_158_);
lean_dec(v_l_x27_157_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter___redArg(lean_object* v_r_163_, lean_object* v_h__1_164_, lean_object* v_h__2_165_){
_start:
{
if (lean_obj_tag(v_r_163_) == 0)
{
lean_object* v_size_166_; lean_object* v_k_167_; lean_object* v_v_168_; lean_object* v_l_169_; lean_object* v_r_170_; lean_object* v___x_171_; 
lean_dec(v_h__1_164_);
v_size_166_ = lean_ctor_get(v_r_163_, 0);
lean_inc(v_size_166_);
v_k_167_ = lean_ctor_get(v_r_163_, 1);
lean_inc(v_k_167_);
v_v_168_ = lean_ctor_get(v_r_163_, 2);
lean_inc(v_v_168_);
v_l_169_ = lean_ctor_get(v_r_163_, 3);
lean_inc(v_l_169_);
v_r_170_ = lean_ctor_get(v_r_163_, 4);
lean_inc(v_r_170_);
lean_dec_ref_known(v_r_163_, 5);
v___x_171_ = lean_apply_7(v_h__2_165_, v_size_166_, v_k_167_, v_v_168_, v_l_169_, v_r_170_, lean_box(0), lean_box(0));
return v___x_171_;
}
else
{
lean_object* v___x_172_; 
lean_dec(v_h__2_165_);
v___x_172_ = lean_apply_2(v_h__1_164_, lean_box(0), lean_box(0));
return v___x_172_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter(lean_object* v_00_u03b1_173_, lean_object* v_00_u03b2_174_, lean_object* v_l_175_, lean_object* v_motive_176_, lean_object* v_r_177_, lean_object* v_hr_178_, lean_object* v_hlr_179_, lean_object* v_h__1_180_, lean_object* v_h__2_181_){
_start:
{
if (lean_obj_tag(v_r_177_) == 0)
{
lean_object* v_size_182_; lean_object* v_k_183_; lean_object* v_v_184_; lean_object* v_l_185_; lean_object* v_r_186_; lean_object* v___x_187_; 
lean_dec(v_h__1_180_);
v_size_182_ = lean_ctor_get(v_r_177_, 0);
lean_inc(v_size_182_);
v_k_183_ = lean_ctor_get(v_r_177_, 1);
lean_inc(v_k_183_);
v_v_184_ = lean_ctor_get(v_r_177_, 2);
lean_inc(v_v_184_);
v_l_185_ = lean_ctor_get(v_r_177_, 3);
lean_inc(v_l_185_);
v_r_186_ = lean_ctor_get(v_r_177_, 4);
lean_inc(v_r_186_);
lean_dec_ref_known(v_r_177_, 5);
v___x_187_ = lean_apply_7(v_h__2_181_, v_size_182_, v_k_183_, v_v_184_, v_l_185_, v_r_186_, lean_box(0), lean_box(0));
return v___x_187_;
}
else
{
lean_object* v___x_188_; 
lean_dec(v_h__2_181_);
v___x_188_ = lean_apply_2(v_h__1_180_, lean_box(0), lean_box(0));
return v___x_188_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter___boxed(lean_object* v_00_u03b1_189_, lean_object* v_00_u03b2_190_, lean_object* v_l_191_, lean_object* v_motive_192_, lean_object* v_r_193_, lean_object* v_hr_194_, lean_object* v_hlr_195_, lean_object* v_h__1_196_, lean_object* v_h__2_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_maxView_match__1_splitter(v_00_u03b1_189_, v_00_u03b2_190_, v_l_191_, v_motive_192_, v_r_193_, v_hr_194_, v_hlr_195_, v_h__1_196_, v_h__2_197_);
lean_dec(v_l_191_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter___redArg(lean_object* v_r_199_, lean_object* v_h__1_200_, lean_object* v_h__2_201_){
_start:
{
if (lean_obj_tag(v_r_199_) == 0)
{
lean_object* v_size_202_; lean_object* v_k_203_; lean_object* v_v_204_; lean_object* v_l_205_; lean_object* v_r_206_; lean_object* v___x_207_; 
lean_dec(v_h__1_200_);
v_size_202_ = lean_ctor_get(v_r_199_, 0);
lean_inc(v_size_202_);
v_k_203_ = lean_ctor_get(v_r_199_, 1);
lean_inc(v_k_203_);
v_v_204_ = lean_ctor_get(v_r_199_, 2);
lean_inc(v_v_204_);
v_l_205_ = lean_ctor_get(v_r_199_, 3);
lean_inc(v_l_205_);
v_r_206_ = lean_ctor_get(v_r_199_, 4);
lean_inc(v_r_206_);
lean_dec_ref_known(v_r_199_, 5);
v___x_207_ = lean_apply_7(v_h__2_201_, v_size_202_, v_k_203_, v_v_204_, v_l_205_, v_r_206_, lean_box(0), lean_box(0));
return v___x_207_;
}
else
{
lean_object* v___x_208_; 
lean_dec(v_h__2_201_);
v___x_208_ = lean_apply_2(v_h__1_200_, lean_box(0), lean_box(0));
return v___x_208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter(lean_object* v_00_u03b1_209_, lean_object* v_00_u03b2_210_, lean_object* v_sz_211_, lean_object* v_k_212_, lean_object* v_v_213_, lean_object* v_l_x27_214_, lean_object* v_r_x27_215_, lean_object* v_motive_216_, lean_object* v_r_217_, lean_object* v_hr_218_, lean_object* v_hlr_219_, lean_object* v_h__1_220_, lean_object* v_h__2_221_){
_start:
{
if (lean_obj_tag(v_r_217_) == 0)
{
lean_object* v_size_222_; lean_object* v_k_223_; lean_object* v_v_224_; lean_object* v_l_225_; lean_object* v_r_226_; lean_object* v___x_227_; 
lean_dec(v_h__1_220_);
v_size_222_ = lean_ctor_get(v_r_217_, 0);
lean_inc(v_size_222_);
v_k_223_ = lean_ctor_get(v_r_217_, 1);
lean_inc(v_k_223_);
v_v_224_ = lean_ctor_get(v_r_217_, 2);
lean_inc(v_v_224_);
v_l_225_ = lean_ctor_get(v_r_217_, 3);
lean_inc(v_l_225_);
v_r_226_ = lean_ctor_get(v_r_217_, 4);
lean_inc(v_r_226_);
lean_dec_ref_known(v_r_217_, 5);
v___x_227_ = lean_apply_7(v_h__2_221_, v_size_222_, v_k_223_, v_v_224_, v_l_225_, v_r_226_, lean_box(0), lean_box(0));
return v___x_227_;
}
else
{
lean_object* v___x_228_; 
lean_dec(v_h__2_221_);
v___x_228_ = lean_apply_2(v_h__1_220_, lean_box(0), lean_box(0));
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter___boxed(lean_object* v_00_u03b1_229_, lean_object* v_00_u03b2_230_, lean_object* v_sz_231_, lean_object* v_k_232_, lean_object* v_v_233_, lean_object* v_l_x27_234_, lean_object* v_r_x27_235_, lean_object* v_motive_236_, lean_object* v_r_237_, lean_object* v_hr_238_, lean_object* v_hlr_239_, lean_object* v_h__1_240_, lean_object* v_h__2_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_glue_match__1_splitter(v_00_u03b1_229_, v_00_u03b2_230_, v_sz_231_, v_k_232_, v_v_233_, v_l_x27_234_, v_r_x27_235_, v_motive_236_, v_r_237_, v_hr_238_, v_hlr_239_, v_h__1_240_, v_h__2_241_);
lean_dec(v_r_x27_235_);
lean_dec(v_l_x27_234_);
lean_dec(v_v_233_);
lean_dec(v_k_232_);
lean_dec(v_sz_231_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__5_splitter___redArg(lean_object* v_r_243_, lean_object* v_h__1_244_, lean_object* v_h__2_245_){
_start:
{
if (lean_obj_tag(v_r_243_) == 0)
{
lean_object* v_size_246_; lean_object* v_k_247_; lean_object* v_v_248_; lean_object* v_l_249_; lean_object* v_r_250_; lean_object* v___x_251_; 
lean_dec(v_h__1_244_);
v_size_246_ = lean_ctor_get(v_r_243_, 0);
lean_inc(v_size_246_);
v_k_247_ = lean_ctor_get(v_r_243_, 1);
lean_inc(v_k_247_);
v_v_248_ = lean_ctor_get(v_r_243_, 2);
lean_inc(v_v_248_);
v_l_249_ = lean_ctor_get(v_r_243_, 3);
lean_inc(v_l_249_);
v_r_250_ = lean_ctor_get(v_r_243_, 4);
lean_inc(v_r_250_);
lean_dec_ref_known(v_r_243_, 5);
v___x_251_ = lean_apply_7(v_h__2_245_, v_size_246_, v_k_247_, v_v_248_, v_l_249_, v_r_250_, lean_box(0), lean_box(0));
return v___x_251_;
}
else
{
lean_object* v___x_252_; 
lean_dec(v_h__2_245_);
v___x_252_ = lean_apply_2(v_h__1_244_, lean_box(0), lean_box(0));
return v___x_252_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__5_splitter(lean_object* v_00_u03b1_253_, lean_object* v_00_u03b2_254_, lean_object* v_motive_255_, lean_object* v_r_256_, lean_object* v_hr_257_, lean_object* v_h__1_258_, lean_object* v_h__2_259_){
_start:
{
if (lean_obj_tag(v_r_256_) == 0)
{
lean_object* v_size_260_; lean_object* v_k_261_; lean_object* v_v_262_; lean_object* v_l_263_; lean_object* v_r_264_; lean_object* v___x_265_; 
lean_dec(v_h__1_258_);
v_size_260_ = lean_ctor_get(v_r_256_, 0);
lean_inc(v_size_260_);
v_k_261_ = lean_ctor_get(v_r_256_, 1);
lean_inc(v_k_261_);
v_v_262_ = lean_ctor_get(v_r_256_, 2);
lean_inc(v_v_262_);
v_l_263_ = lean_ctor_get(v_r_256_, 3);
lean_inc(v_l_263_);
v_r_264_ = lean_ctor_get(v_r_256_, 4);
lean_inc(v_r_264_);
lean_dec_ref_known(v_r_256_, 5);
v___x_265_ = lean_apply_7(v_h__2_259_, v_size_260_, v_k_261_, v_v_262_, v_l_263_, v_r_264_, lean_box(0), lean_box(0));
return v___x_265_;
}
else
{
lean_object* v___x_266_; 
lean_dec(v_h__2_259_);
v___x_266_ = lean_apply_2(v_h__1_258_, lean_box(0), lean_box(0));
return v___x_266_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__1_splitter___redArg(lean_object* v_x_267_, lean_object* v_h__1_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = lean_apply_3(v_h__1_268_, v_x_267_, lean_box(0), lean_box(0));
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__1_splitter(lean_object* v_00_u03b1_270_, lean_object* v_00_u03b2_271_, lean_object* v_l_272_, lean_object* v_l_x27_x27_273_, lean_object* v_motive_274_, lean_object* v_x_275_, lean_object* v_h__1_276_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = lean_apply_3(v_h__1_276_, v_x_275_, lean_box(0), lean_box(0));
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__1_splitter___boxed(lean_object* v_00_u03b1_278_, lean_object* v_00_u03b2_279_, lean_object* v_l_280_, lean_object* v_l_x27_x27_281_, lean_object* v_motive_282_, lean_object* v_x_283_, lean_object* v_h__1_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__1_splitter(v_00_u03b1_278_, v_00_u03b2_279_, v_l_280_, v_l_x27_x27_281_, v_motive_282_, v_x_283_, v_h__1_284_);
lean_dec(v_l_x27_x27_281_);
lean_dec(v_l_280_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__3_splitter___redArg(lean_object* v_x_286_, lean_object* v_h__1_287_){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = lean_apply_3(v_h__1_287_, v_x_286_, lean_box(0), lean_box(0));
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__3_splitter(lean_object* v_00_u03b1_289_, lean_object* v_00_u03b2_290_, lean_object* v_r_291_, lean_object* v_r_x27_292_, lean_object* v_motive_293_, lean_object* v_x_294_, lean_object* v_h__1_295_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = lean_apply_3(v_h__1_295_, v_x_294_, lean_box(0), lean_box(0));
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__3_splitter___boxed(lean_object* v_00_u03b1_297_, lean_object* v_00_u03b2_298_, lean_object* v_r_299_, lean_object* v_r_x27_300_, lean_object* v_motive_301_, lean_object* v_x_302_, lean_object* v_h__1_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link2_match__3_splitter(v_00_u03b1_297_, v_00_u03b2_298_, v_r_299_, v_r_x27_300_, v_motive_301_, v_x_302_, v_h__1_303_);
lean_dec(v_r_x27_300_);
lean_dec(v_r_299_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter___redArg(lean_object* v_x_305_, lean_object* v_h__1_306_){
_start:
{
lean_object* v___x_307_; 
v___x_307_ = lean_apply_3(v_h__1_306_, v_x_305_, lean_box(0), lean_box(0));
return v___x_307_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter(lean_object* v_00_u03b1_308_, lean_object* v_00_u03b2_309_, lean_object* v_l_x27_310_, lean_object* v_motive_311_, lean_object* v_x_312_, lean_object* v_h__1_313_){
_start:
{
lean_object* v___x_314_; 
v___x_314_ = lean_apply_3(v_h__1_313_, v_x_312_, lean_box(0), lean_box(0));
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter___boxed(lean_object* v_00_u03b1_315_, lean_object* v_00_u03b2_316_, lean_object* v_l_x27_317_, lean_object* v_motive_318_, lean_object* v_x_319_, lean_object* v_h__1_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__1_splitter(v_00_u03b1_315_, v_00_u03b2_316_, v_l_x27_317_, v_motive_318_, v_x_319_, v_h__1_320_);
lean_dec(v_l_x27_317_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__3_splitter___redArg(lean_object* v_t_322_, lean_object* v_h__1_323_, lean_object* v_h__2_324_){
_start:
{
if (lean_obj_tag(v_t_322_) == 0)
{
lean_object* v_size_325_; lean_object* v_k_326_; lean_object* v_v_327_; lean_object* v_l_328_; lean_object* v_r_329_; lean_object* v___x_330_; 
lean_dec(v_h__1_323_);
v_size_325_ = lean_ctor_get(v_t_322_, 0);
lean_inc(v_size_325_);
v_k_326_ = lean_ctor_get(v_t_322_, 1);
lean_inc(v_k_326_);
v_v_327_ = lean_ctor_get(v_t_322_, 2);
lean_inc(v_v_327_);
v_l_328_ = lean_ctor_get(v_t_322_, 3);
lean_inc(v_l_328_);
v_r_329_ = lean_ctor_get(v_t_322_, 4);
lean_inc(v_r_329_);
lean_dec_ref_known(v_t_322_, 5);
v___x_330_ = lean_apply_6(v_h__2_324_, v_size_325_, v_k_326_, v_v_327_, v_l_328_, v_r_329_, lean_box(0));
return v___x_330_;
}
else
{
lean_object* v___x_331_; 
lean_dec(v_h__2_324_);
v___x_331_ = lean_apply_1(v_h__1_323_, lean_box(0));
return v___x_331_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMin_match__3_splitter(lean_object* v_00_u03b1_332_, lean_object* v_00_u03b2_333_, lean_object* v_motive_334_, lean_object* v_t_335_, lean_object* v_hr_336_, lean_object* v_h__1_337_, lean_object* v_h__2_338_){
_start:
{
if (lean_obj_tag(v_t_335_) == 0)
{
lean_object* v_size_339_; lean_object* v_k_340_; lean_object* v_v_341_; lean_object* v_l_342_; lean_object* v_r_343_; lean_object* v___x_344_; 
lean_dec(v_h__1_337_);
v_size_339_ = lean_ctor_get(v_t_335_, 0);
lean_inc(v_size_339_);
v_k_340_ = lean_ctor_get(v_t_335_, 1);
lean_inc(v_k_340_);
v_v_341_ = lean_ctor_get(v_t_335_, 2);
lean_inc(v_v_341_);
v_l_342_ = lean_ctor_get(v_t_335_, 3);
lean_inc(v_l_342_);
v_r_343_ = lean_ctor_get(v_t_335_, 4);
lean_inc(v_r_343_);
lean_dec_ref_known(v_t_335_, 5);
v___x_344_ = lean_apply_6(v_h__2_338_, v_size_339_, v_k_340_, v_v_341_, v_l_342_, v_r_343_, lean_box(0));
return v___x_344_;
}
else
{
lean_object* v___x_345_; 
lean_dec(v_h__2_338_);
v___x_345_ = lean_apply_1(v_h__1_337_, lean_box(0));
return v___x_345_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter___redArg(lean_object* v_x_346_, lean_object* v_h__1_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = lean_apply_3(v_h__1_347_, v_x_346_, lean_box(0), lean_box(0));
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter(lean_object* v_00_u03b1_349_, lean_object* v_00_u03b2_350_, lean_object* v_r_x27_351_, lean_object* v_motive_352_, lean_object* v_x_353_, lean_object* v_h__1_354_){
_start:
{
lean_object* v___x_355_; 
v___x_355_ = lean_apply_3(v_h__1_354_, v_x_353_, lean_box(0), lean_box(0));
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter___boxed(lean_object* v_00_u03b1_356_, lean_object* v_00_u03b2_357_, lean_object* v_r_x27_358_, lean_object* v_motive_359_, lean_object* v_x_360_, lean_object* v_h__1_361_){
_start:
{
lean_object* v_res_362_; 
v_res_362_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insertMax_match__1_splitter(v_00_u03b1_356_, v_00_u03b2_357_, v_r_x27_358_, v_motive_359_, v_x_360_, v_h__1_361_);
lean_dec(v_r_x27_358_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__1_splitter___redArg(lean_object* v_x_363_, lean_object* v_h__1_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = lean_apply_3(v_h__1_364_, v_x_363_, lean_box(0), lean_box(0));
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__1_splitter(lean_object* v_00_u03b1_366_, lean_object* v_00_u03b2_367_, lean_object* v_szl_368_, lean_object* v_k_x27_369_, lean_object* v_v_x27_370_, lean_object* v_l_x27_371_, lean_object* v_r_x27_372_, lean_object* v_l_x27_x27_373_, lean_object* v_motive_374_, lean_object* v_x_375_, lean_object* v_h__1_376_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = lean_apply_3(v_h__1_376_, v_x_375_, lean_box(0), lean_box(0));
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__1_splitter___boxed(lean_object* v_00_u03b1_378_, lean_object* v_00_u03b2_379_, lean_object* v_szl_380_, lean_object* v_k_x27_381_, lean_object* v_v_x27_382_, lean_object* v_l_x27_383_, lean_object* v_r_x27_384_, lean_object* v_l_x27_x27_385_, lean_object* v_motive_386_, lean_object* v_x_387_, lean_object* v_h__1_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__1_splitter(v_00_u03b1_378_, v_00_u03b2_379_, v_szl_380_, v_k_x27_381_, v_v_x27_382_, v_l_x27_383_, v_r_x27_384_, v_l_x27_x27_385_, v_motive_386_, v_x_387_, v_h__1_388_);
lean_dec(v_l_x27_x27_385_);
lean_dec(v_r_x27_384_);
lean_dec(v_l_x27_383_);
lean_dec(v_v_x27_382_);
lean_dec(v_k_x27_381_);
lean_dec(v_szl_380_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__3_splitter___redArg(lean_object* v_x_390_, lean_object* v_h__1_391_){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = lean_apply_3(v_h__1_391_, v_x_390_, lean_box(0), lean_box(0));
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__3_splitter(lean_object* v_00_u03b1_393_, lean_object* v_00_u03b2_394_, lean_object* v_r_x27_395_, lean_object* v_szr_396_, lean_object* v_k_x27_x27_397_, lean_object* v_v_x27_x27_398_, lean_object* v_l_x27_x27_399_, lean_object* v_r_x27_x27_400_, lean_object* v_motive_401_, lean_object* v_x_402_, lean_object* v_h__1_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = lean_apply_3(v_h__1_403_, v_x_402_, lean_box(0), lean_box(0));
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__3_splitter___boxed(lean_object* v_00_u03b1_405_, lean_object* v_00_u03b2_406_, lean_object* v_r_x27_407_, lean_object* v_szr_408_, lean_object* v_k_x27_x27_409_, lean_object* v_v_x27_x27_410_, lean_object* v_l_x27_x27_411_, lean_object* v_r_x27_x27_412_, lean_object* v_motive_413_, lean_object* v_x_414_, lean_object* v_h__1_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_link_match__3_splitter(v_00_u03b1_405_, v_00_u03b2_406_, v_r_x27_407_, v_szr_408_, v_k_x27_x27_409_, v_v_x27_x27_410_, v_l_x27_x27_411_, v_r_x27_x27_412_, v_motive_413_, v_x_414_, v_h__1_415_);
lean_dec(v_r_x27_x27_412_);
lean_dec(v_l_x27_x27_411_);
lean_dec(v_v_x27_x27_410_);
lean_dec(v_k_x27_x27_409_);
lean_dec(v_szr_408_);
lean_dec(v_r_x27_407_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__5_splitter___redArg(lean_object* v_l_417_, lean_object* v_h__1_418_, lean_object* v_h__2_419_){
_start:
{
if (lean_obj_tag(v_l_417_) == 0)
{
lean_object* v_size_420_; lean_object* v_k_421_; lean_object* v_v_422_; lean_object* v_l_423_; lean_object* v_r_424_; lean_object* v___x_425_; 
lean_dec(v_h__1_418_);
v_size_420_ = lean_ctor_get(v_l_417_, 0);
lean_inc(v_size_420_);
v_k_421_ = lean_ctor_get(v_l_417_, 1);
lean_inc(v_k_421_);
v_v_422_ = lean_ctor_get(v_l_417_, 2);
lean_inc(v_v_422_);
v_l_423_ = lean_ctor_get(v_l_417_, 3);
lean_inc(v_l_423_);
v_r_424_ = lean_ctor_get(v_l_417_, 4);
lean_inc(v_r_424_);
lean_dec_ref_known(v_l_417_, 5);
v___x_425_ = lean_apply_6(v_h__2_419_, v_size_420_, v_k_421_, v_v_422_, v_l_423_, v_r_424_, lean_box(0));
return v___x_425_;
}
else
{
lean_object* v___x_426_; 
lean_dec(v_h__2_419_);
v___x_426_ = lean_apply_1(v_h__1_418_, lean_box(0));
return v___x_426_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__5_splitter(lean_object* v_00_u03b1_427_, lean_object* v_00_u03b2_428_, lean_object* v_motive_429_, lean_object* v_l_430_, lean_object* v_hl_431_, lean_object* v_h__1_432_, lean_object* v_h__2_433_){
_start:
{
if (lean_obj_tag(v_l_430_) == 0)
{
lean_object* v_size_434_; lean_object* v_k_435_; lean_object* v_v_436_; lean_object* v_l_437_; lean_object* v_r_438_; lean_object* v___x_439_; 
lean_dec(v_h__1_432_);
v_size_434_ = lean_ctor_get(v_l_430_, 0);
lean_inc(v_size_434_);
v_k_435_ = lean_ctor_get(v_l_430_, 1);
lean_inc(v_k_435_);
v_v_436_ = lean_ctor_get(v_l_430_, 2);
lean_inc(v_v_436_);
v_l_437_ = lean_ctor_get(v_l_430_, 3);
lean_inc(v_l_437_);
v_r_438_ = lean_ctor_get(v_l_430_, 4);
lean_inc(v_r_438_);
lean_dec_ref_known(v_l_430_, 5);
v___x_439_ = lean_apply_6(v_h__2_433_, v_size_434_, v_k_435_, v_v_436_, v_l_437_, v_r_438_, lean_box(0));
return v___x_439_;
}
else
{
lean_object* v___x_440_; 
lean_dec(v_h__2_433_);
v___x_440_ = lean_apply_1(v_h__1_432_, lean_box(0));
return v___x_440_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__1_splitter___redArg(lean_object* v_x_441_, lean_object* v_h__1_442_, lean_object* v_h__2_443_){
_start:
{
if (lean_obj_tag(v_x_441_) == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; 
lean_dec(v_h__2_443_);
v___x_444_ = lean_box(0);
v___x_445_ = lean_apply_1(v_h__1_442_, v___x_444_);
return v___x_445_;
}
else
{
lean_object* v_val_446_; lean_object* v_fst_447_; lean_object* v_snd_448_; lean_object* v___x_449_; 
lean_dec(v_h__1_442_);
v_val_446_ = lean_ctor_get(v_x_441_, 0);
lean_inc(v_val_446_);
lean_dec_ref_known(v_x_441_, 1);
v_fst_447_ = lean_ctor_get(v_val_446_, 0);
lean_inc(v_fst_447_);
v_snd_448_ = lean_ctor_get(v_val_446_, 1);
lean_inc(v_snd_448_);
lean_dec(v_val_446_);
v___x_449_ = lean_apply_2(v_h__2_443_, v_fst_447_, v_snd_448_);
return v___x_449_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__1_splitter(lean_object* v_00_u03b1_450_, lean_object* v_00_u03b2_451_, lean_object* v_motive_452_, lean_object* v_x_453_, lean_object* v_h__1_454_, lean_object* v_h__2_455_){
_start:
{
if (lean_obj_tag(v_x_453_) == 0)
{
lean_object* v___x_456_; lean_object* v___x_457_; 
lean_dec(v_h__2_455_);
v___x_456_ = lean_box(0);
v___x_457_ = lean_apply_1(v_h__1_454_, v___x_456_);
return v___x_457_;
}
else
{
lean_object* v_val_458_; lean_object* v_fst_459_; lean_object* v_snd_460_; lean_object* v___x_461_; 
lean_dec(v_h__1_454_);
v_val_458_ = lean_ctor_get(v_x_453_, 0);
lean_inc(v_val_458_);
lean_dec_ref_known(v_x_453_, 1);
v_fst_459_ = lean_ctor_get(v_val_458_, 0);
lean_inc(v_fst_459_);
v_snd_460_ = lean_ctor_get(v_val_458_, 1);
lean_inc(v_snd_460_);
lean_dec(v_val_458_);
v___x_461_ = lean_apply_2(v_h__2_455_, v_fst_459_, v_snd_460_);
return v___x_461_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg(uint8_t v_x_462_, lean_object* v_h__1_463_, lean_object* v_h__2_464_, lean_object* v_h__3_465_){
_start:
{
switch(v_x_462_)
{
case 0:
{
lean_object* v___x_466_; 
lean_dec(v_h__3_465_);
lean_dec(v_h__2_464_);
v___x_466_ = lean_apply_1(v_h__1_463_, lean_box(0));
return v___x_466_;
}
case 1:
{
lean_object* v___x_467_; 
lean_dec(v_h__3_465_);
lean_dec(v_h__1_463_);
v___x_467_ = lean_apply_1(v_h__2_464_, lean_box(0));
return v___x_467_;
}
default: 
{
lean_object* v___x_468_; 
lean_dec(v_h__2_464_);
lean_dec(v_h__1_463_);
v___x_468_ = lean_apply_1(v_h__3_465_, lean_box(0));
return v___x_468_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg___boxed(lean_object* v_x_469_, lean_object* v_h__1_470_, lean_object* v_h__2_471_, lean_object* v_h__3_472_){
_start:
{
uint8_t v_x_33__boxed_473_; lean_object* v_res_474_; 
v_x_33__boxed_473_ = lean_unbox(v_x_469_);
v_res_474_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___redArg(v_x_33__boxed_473_, v_h__1_470_, v_h__2_471_, v_h__3_472_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter(lean_object* v_motive_475_, uint8_t v_x_476_, lean_object* v_h__1_477_, lean_object* v_h__2_478_, lean_object* v_h__3_479_){
_start:
{
switch(v_x_476_)
{
case 0:
{
lean_object* v___x_480_; 
lean_dec(v_h__3_479_);
lean_dec(v_h__2_478_);
v___x_480_ = lean_apply_1(v_h__1_477_, lean_box(0));
return v___x_480_;
}
case 1:
{
lean_object* v___x_481_; 
lean_dec(v_h__3_479_);
lean_dec(v_h__1_477_);
v___x_481_ = lean_apply_1(v_h__2_478_, lean_box(0));
return v___x_481_;
}
default: 
{
lean_object* v___x_482_; 
lean_dec(v_h__2_478_);
lean_dec(v_h__1_477_);
v___x_482_ = lean_apply_1(v_h__3_479_, lean_box(0));
return v___x_482_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter___boxed(lean_object* v_motive_483_, lean_object* v_x_484_, lean_object* v_h__1_485_, lean_object* v_h__2_486_, lean_object* v_h__3_487_){
_start:
{
uint8_t v_x_42__boxed_488_; lean_object* v_res_489_; 
v_x_42__boxed_488_ = lean_unbox(v_x_484_);
v_res_489_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__1_splitter(v_motive_483_, v_x_42__boxed_488_, v_h__1_485_, v_h__2_486_, v_h__3_487_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter___redArg(lean_object* v_x_490_, lean_object* v_h__1_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = lean_apply_4(v_h__1_491_, v_x_490_, lean_box(0), lean_box(0), lean_box(0));
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter(lean_object* v_00_u03b1_493_, lean_object* v_00_u03b2_494_, lean_object* v_l_495_, lean_object* v_motive_496_, lean_object* v_x_497_, lean_object* v_h__1_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = lean_apply_4(v_h__1_498_, v_x_497_, lean_box(0), lean_box(0), lean_box(0));
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter___boxed(lean_object* v_00_u03b1_500_, lean_object* v_00_u03b2_501_, lean_object* v_l_502_, lean_object* v_motive_503_, lean_object* v_x_504_, lean_object* v_h__1_505_){
_start:
{
lean_object* v_res_506_; 
v_res_506_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_updateCell_match__3_splitter(v_00_u03b1_500_, v_00_u03b2_501_, v_l_502_, v_motive_503_, v_x_504_, v_h__1_505_);
lean_dec(v_l_502_);
return v_res_506_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter___redArg(lean_object* v_m_507_, lean_object* v_h__1_508_, lean_object* v_h__2_509_){
_start:
{
if (lean_obj_tag(v_m_507_) == 0)
{
lean_object* v_size_510_; lean_object* v_k_511_; lean_object* v_v_512_; lean_object* v_l_513_; lean_object* v_r_514_; lean_object* v___x_515_; 
lean_dec(v_h__1_508_);
v_size_510_ = lean_ctor_get(v_m_507_, 0);
lean_inc(v_size_510_);
v_k_511_ = lean_ctor_get(v_m_507_, 1);
lean_inc(v_k_511_);
v_v_512_ = lean_ctor_get(v_m_507_, 2);
lean_inc(v_v_512_);
v_l_513_ = lean_ctor_get(v_m_507_, 3);
lean_inc(v_l_513_);
v_r_514_ = lean_ctor_get(v_m_507_, 4);
lean_inc(v_r_514_);
lean_dec_ref_known(v_m_507_, 5);
v___x_515_ = lean_apply_6(v_h__2_509_, v_size_510_, v_k_511_, v_v_512_, v_l_513_, v_r_514_, lean_box(0));
return v___x_515_;
}
else
{
lean_object* v___x_516_; 
lean_dec(v_h__2_509_);
v___x_516_ = lean_apply_1(v_h__1_508_, lean_box(0));
return v___x_516_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter(lean_object* v_00_u03b1_517_, lean_object* v_00_u03b2_518_, lean_object* v_inst_519_, lean_object* v_k_520_, lean_object* v_l_521_, lean_object* v_motive_522_, lean_object* v_m_523_, lean_object* v_hm_524_, lean_object* v_h__1_525_, lean_object* v_h__2_526_){
_start:
{
if (lean_obj_tag(v_m_523_) == 0)
{
lean_object* v_size_527_; lean_object* v_k_528_; lean_object* v_v_529_; lean_object* v_l_530_; lean_object* v_r_531_; lean_object* v___x_532_; 
lean_dec(v_h__1_525_);
v_size_527_ = lean_ctor_get(v_m_523_, 0);
lean_inc(v_size_527_);
v_k_528_ = lean_ctor_get(v_m_523_, 1);
lean_inc(v_k_528_);
v_v_529_ = lean_ctor_get(v_m_523_, 2);
lean_inc(v_v_529_);
v_l_530_ = lean_ctor_get(v_m_523_, 3);
lean_inc(v_l_530_);
v_r_531_ = lean_ctor_get(v_m_523_, 4);
lean_inc(v_r_531_);
lean_dec_ref_known(v_m_523_, 5);
v___x_532_ = lean_apply_6(v_h__2_526_, v_size_527_, v_k_528_, v_v_529_, v_l_530_, v_r_531_, lean_box(0));
return v___x_532_;
}
else
{
lean_object* v___x_533_; 
lean_dec(v_h__2_526_);
v___x_533_ = lean_apply_1(v_h__1_525_, lean_box(0));
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter___boxed(lean_object* v_00_u03b1_534_, lean_object* v_00_u03b2_535_, lean_object* v_inst_536_, lean_object* v_k_537_, lean_object* v_l_538_, lean_object* v_motive_539_, lean_object* v_m_540_, lean_object* v_hm_541_, lean_object* v_h__1_542_, lean_object* v_h__2_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_applyPartition_go_match__3_splitter(v_00_u03b1_534_, v_00_u03b2_535_, v_inst_536_, v_k_537_, v_l_538_, v_motive_539_, v_m_540_, v_hm_541_, v_h__1_542_, v_h__2_543_);
lean_dec(v_l_538_);
lean_dec_ref(v_k_537_);
lean_dec_ref(v_inst_536_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg(uint8_t v_x_545_, lean_object* v_h__1_546_, lean_object* v_h__2_547_, lean_object* v_h__3_548_){
_start:
{
switch(v_x_545_)
{
case 0:
{
lean_object* v___x_549_; lean_object* v___x_550_; 
lean_dec(v_h__3_548_);
lean_dec(v_h__2_547_);
v___x_549_ = lean_box(0);
v___x_550_ = lean_apply_1(v_h__1_546_, v___x_549_);
return v___x_550_;
}
case 1:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
lean_dec(v_h__2_547_);
lean_dec(v_h__1_546_);
v___x_551_ = lean_box(0);
v___x_552_ = lean_apply_1(v_h__3_548_, v___x_551_);
return v___x_552_;
}
default: 
{
lean_object* v___x_553_; lean_object* v___x_554_; 
lean_dec(v_h__3_548_);
lean_dec(v_h__1_546_);
v___x_553_ = lean_box(0);
v___x_554_ = lean_apply_1(v_h__2_547_, v___x_553_);
return v___x_554_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg___boxed(lean_object* v_x_555_, lean_object* v_h__1_556_, lean_object* v_h__2_557_, lean_object* v_h__3_558_){
_start:
{
uint8_t v_x_33__boxed_559_; lean_object* v_res_560_; 
v_x_33__boxed_559_ = lean_unbox(v_x_555_);
v_res_560_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___redArg(v_x_33__boxed_559_, v_h__1_556_, v_h__2_557_, v_h__3_558_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter(lean_object* v_motive_561_, uint8_t v_x_562_, lean_object* v_h__1_563_, lean_object* v_h__2_564_, lean_object* v_h__3_565_){
_start:
{
switch(v_x_562_)
{
case 0:
{
lean_object* v___x_566_; lean_object* v___x_567_; 
lean_dec(v_h__3_565_);
lean_dec(v_h__2_564_);
v___x_566_ = lean_box(0);
v___x_567_ = lean_apply_1(v_h__1_563_, v___x_566_);
return v___x_567_;
}
case 1:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
lean_dec(v_h__2_564_);
lean_dec(v_h__1_563_);
v___x_568_ = lean_box(0);
v___x_569_ = lean_apply_1(v_h__3_565_, v___x_568_);
return v___x_569_;
}
default: 
{
lean_object* v___x_570_; lean_object* v___x_571_; 
lean_dec(v_h__3_565_);
lean_dec(v_h__1_563_);
v___x_570_ = lean_box(0);
v___x_571_ = lean_apply_1(v_h__2_564_, v___x_570_);
return v___x_571_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter___boxed(lean_object* v_motive_572_, lean_object* v_x_573_, lean_object* v_h__1_574_, lean_object* v_h__2_575_, lean_object* v_h__3_576_){
_start:
{
uint8_t v_x_48__boxed_577_; lean_object* v_res_578_; 
v_x_48__boxed_577_ = lean_unbox(v_x_573_);
v_res_578_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__1_splitter(v_motive_572_, v_x_48__boxed_577_, v_h__1_574_, v_h__2_575_, v_h__3_576_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_size_match__1_splitter___redArg(lean_object* v_x_579_, lean_object* v_h__1_580_, lean_object* v_h__2_581_){
_start:
{
if (lean_obj_tag(v_x_579_) == 0)
{
lean_object* v_size_582_; lean_object* v_k_583_; lean_object* v_v_584_; lean_object* v_l_585_; lean_object* v_r_586_; lean_object* v___x_587_; 
lean_dec(v_h__2_581_);
v_size_582_ = lean_ctor_get(v_x_579_, 0);
lean_inc(v_size_582_);
v_k_583_ = lean_ctor_get(v_x_579_, 1);
lean_inc(v_k_583_);
v_v_584_ = lean_ctor_get(v_x_579_, 2);
lean_inc(v_v_584_);
v_l_585_ = lean_ctor_get(v_x_579_, 3);
lean_inc(v_l_585_);
v_r_586_ = lean_ctor_get(v_x_579_, 4);
lean_inc(v_r_586_);
lean_dec_ref_known(v_x_579_, 5);
v___x_587_ = lean_apply_5(v_h__1_580_, v_size_582_, v_k_583_, v_v_584_, v_l_585_, v_r_586_);
return v___x_587_;
}
else
{
lean_object* v___x_588_; lean_object* v___x_589_; 
lean_dec(v_h__1_580_);
v___x_588_ = lean_box(0);
v___x_589_ = lean_apply_1(v_h__2_581_, v___x_588_);
return v___x_589_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_size_match__1_splitter(lean_object* v_00_u03b1_590_, lean_object* v_00_u03b2_591_, lean_object* v_motive_592_, lean_object* v_x_593_, lean_object* v_h__1_594_, lean_object* v_h__2_595_){
_start:
{
if (lean_obj_tag(v_x_593_) == 0)
{
lean_object* v_size_596_; lean_object* v_k_597_; lean_object* v_v_598_; lean_object* v_l_599_; lean_object* v_r_600_; lean_object* v___x_601_; 
lean_dec(v_h__2_595_);
v_size_596_ = lean_ctor_get(v_x_593_, 0);
lean_inc(v_size_596_);
v_k_597_ = lean_ctor_get(v_x_593_, 1);
lean_inc(v_k_597_);
v_v_598_ = lean_ctor_get(v_x_593_, 2);
lean_inc(v_v_598_);
v_l_599_ = lean_ctor_get(v_x_593_, 3);
lean_inc(v_l_599_);
v_r_600_ = lean_ctor_get(v_x_593_, 4);
lean_inc(v_r_600_);
lean_dec_ref_known(v_x_593_, 5);
v___x_601_ = lean_apply_5(v_h__1_594_, v_size_596_, v_k_597_, v_v_598_, v_l_599_, v_r_600_);
return v___x_601_;
}
else
{
lean_object* v___x_602_; lean_object* v___x_603_; 
lean_dec(v_h__1_594_);
v___x_602_ = lean_box(0);
v___x_603_ = lean_apply_1(v_h__2_595_, v___x_602_);
return v___x_603_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_Internal_List_getEntry_x3f_match__1_splitter___redArg(lean_object* v_x_604_, lean_object* v_h__1_605_, lean_object* v_h__2_606_){
_start:
{
if (lean_obj_tag(v_x_604_) == 0)
{
lean_object* v___x_607_; lean_object* v___x_608_; 
lean_dec(v_h__2_606_);
v___x_607_ = lean_box(0);
v___x_608_ = lean_apply_1(v_h__1_605_, v___x_607_);
return v___x_608_;
}
else
{
lean_object* v_head_609_; lean_object* v_tail_610_; lean_object* v_fst_611_; lean_object* v_snd_612_; lean_object* v___x_613_; 
lean_dec(v_h__1_605_);
v_head_609_ = lean_ctor_get(v_x_604_, 0);
lean_inc(v_head_609_);
v_tail_610_ = lean_ctor_get(v_x_604_, 1);
lean_inc(v_tail_610_);
lean_dec_ref_known(v_x_604_, 2);
v_fst_611_ = lean_ctor_get(v_head_609_, 0);
lean_inc(v_fst_611_);
v_snd_612_ = lean_ctor_get(v_head_609_, 1);
lean_inc(v_snd_612_);
lean_dec(v_head_609_);
v___x_613_ = lean_apply_3(v_h__2_606_, v_fst_611_, v_snd_612_, v_tail_610_);
return v___x_613_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_Internal_List_getEntry_x3f_match__1_splitter(lean_object* v_00_u03b1_614_, lean_object* v_00_u03b2_615_, lean_object* v_motive_616_, lean_object* v_x_617_, lean_object* v_h__1_618_, lean_object* v_h__2_619_){
_start:
{
if (lean_obj_tag(v_x_617_) == 0)
{
lean_object* v___x_620_; lean_object* v___x_621_; 
lean_dec(v_h__2_619_);
v___x_620_ = lean_box(0);
v___x_621_ = lean_apply_1(v_h__1_618_, v___x_620_);
return v___x_621_;
}
else
{
lean_object* v_head_622_; lean_object* v_tail_623_; lean_object* v_fst_624_; lean_object* v_snd_625_; lean_object* v___x_626_; 
lean_dec(v_h__1_618_);
v_head_622_ = lean_ctor_get(v_x_617_, 0);
lean_inc(v_head_622_);
v_tail_623_ = lean_ctor_get(v_x_617_, 1);
lean_inc(v_tail_623_);
lean_dec_ref_known(v_x_617_, 2);
v_fst_624_ = lean_ctor_get(v_head_622_, 0);
lean_inc(v_fst_624_);
v_snd_625_ = lean_ctor_get(v_head_622_, 1);
lean_inc(v_snd_625_);
lean_dec(v_head_622_);
v___x_626_ = lean_apply_3(v_h__2_619_, v_fst_624_, v_snd_625_, v_tail_623_);
return v___x_626_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filterMap_match__1_splitter___redArg(lean_object* v_x_627_, lean_object* v_h__1_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = lean_apply_2(v_h__1_628_, v_x_627_, lean_box(0));
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filterMap_match__1_splitter(lean_object* v_00_u03b1_630_, lean_object* v_00_u03b3_631_, lean_object* v_motive_632_, lean_object* v_x_633_, lean_object* v_h__1_634_){
_start:
{
lean_object* v___x_635_; 
v___x_635_ = lean_apply_2(v_h__1_634_, v_x_633_, lean_box(0));
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Cell_ofOption_match__1_splitter___redArg(lean_object* v_v_x3f_636_, lean_object* v_h__1_637_, lean_object* v_h__2_638_){
_start:
{
if (lean_obj_tag(v_v_x3f_636_) == 0)
{
lean_object* v___x_639_; lean_object* v___x_640_; 
lean_dec(v_h__2_638_);
v___x_639_ = lean_box(0);
v___x_640_ = lean_apply_1(v_h__1_637_, v___x_639_);
return v___x_640_;
}
else
{
lean_object* v_val_641_; lean_object* v___x_642_; 
lean_dec(v_h__1_637_);
v_val_641_ = lean_ctor_get(v_v_x3f_636_, 0);
lean_inc(v_val_641_);
lean_dec_ref_known(v_v_x3f_636_, 1);
v___x_642_ = lean_apply_1(v_h__2_638_, v_val_641_);
return v___x_642_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Cell_ofOption_match__1_splitter(lean_object* v_00_u03b1_643_, lean_object* v_00_u03b2_644_, lean_object* v_k_645_, lean_object* v_motive_646_, lean_object* v_v_x3f_647_, lean_object* v_h__1_648_, lean_object* v_h__2_649_){
_start:
{
if (lean_obj_tag(v_v_x3f_647_) == 0)
{
lean_object* v___x_650_; lean_object* v___x_651_; 
lean_dec(v_h__2_649_);
v___x_650_ = lean_box(0);
v___x_651_ = lean_apply_1(v_h__1_648_, v___x_650_);
return v___x_651_;
}
else
{
lean_object* v_val_652_; lean_object* v___x_653_; 
lean_dec(v_h__1_648_);
v_val_652_ = lean_ctor_get(v_v_x3f_647_, 0);
lean_inc(v_val_652_);
lean_dec_ref_known(v_v_x3f_647_, 1);
v___x_653_ = lean_apply_1(v_h__2_649_, v_val_652_);
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Cell_ofOption_match__1_splitter___boxed(lean_object* v_00_u03b1_654_, lean_object* v_00_u03b2_655_, lean_object* v_k_656_, lean_object* v_motive_657_, lean_object* v_v_x3f_658_, lean_object* v_h__1_659_, lean_object* v_h__2_660_){
_start:
{
lean_object* v_res_661_; 
v_res_661_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Cell_ofOption_match__1_splitter(v_00_u03b1_654_, v_00_u03b2_655_, v_k_656_, v_motive_657_, v_v_x3f_658_, v_h__1_659_, v_h__2_660_);
lean_dec(v_k_656_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__1_splitter___redArg(lean_object* v_x_662_, lean_object* v_h__1_663_){
_start:
{
lean_object* v___x_664_; 
v___x_664_ = lean_apply_4(v_h__1_663_, v_x_662_, lean_box(0), lean_box(0), lean_box(0));
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__1_splitter(lean_object* v_00_u03b1_665_, lean_object* v_00_u03b2_666_, lean_object* v_l_x27_667_, lean_object* v_motive_668_, lean_object* v_x_669_, lean_object* v_h__1_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = lean_apply_4(v_h__1_670_, v_x_669_, lean_box(0), lean_box(0), lean_box(0));
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__1_splitter___boxed(lean_object* v_00_u03b1_672_, lean_object* v_00_u03b2_673_, lean_object* v_l_x27_674_, lean_object* v_motive_675_, lean_object* v_x_676_, lean_object* v_h__1_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__1_splitter(v_00_u03b1_672_, v_00_u03b2_673_, v_l_x27_674_, v_motive_675_, v_x_676_, v_h__1_677_);
lean_dec(v_l_x27_674_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter___redArg(uint8_t v_x_679_, lean_object* v_h__1_680_, lean_object* v_h__2_681_, lean_object* v_h__3_682_){
_start:
{
switch(v_x_679_)
{
case 0:
{
lean_object* v___x_683_; 
lean_dec(v_h__3_682_);
lean_dec(v_h__2_681_);
v___x_683_ = lean_apply_1(v_h__1_680_, lean_box(0));
return v___x_683_;
}
case 1:
{
lean_object* v___x_684_; 
lean_dec(v_h__2_681_);
lean_dec(v_h__1_680_);
v___x_684_ = lean_apply_1(v_h__3_682_, lean_box(0));
return v___x_684_;
}
default: 
{
lean_object* v___x_685_; 
lean_dec(v_h__3_682_);
lean_dec(v_h__1_680_);
v___x_685_ = lean_apply_1(v_h__2_681_, lean_box(0));
return v___x_685_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter___redArg___boxed(lean_object* v_x_686_, lean_object* v_h__1_687_, lean_object* v_h__2_688_, lean_object* v_h__3_689_){
_start:
{
uint8_t v_x_33__boxed_690_; lean_object* v_res_691_; 
v_x_33__boxed_690_ = lean_unbox(v_x_686_);
v_res_691_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter___redArg(v_x_33__boxed_690_, v_h__1_687_, v_h__2_688_, v_h__3_689_);
return v_res_691_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter(lean_object* v_motive_692_, uint8_t v_x_693_, lean_object* v_h__1_694_, lean_object* v_h__2_695_, lean_object* v_h__3_696_){
_start:
{
switch(v_x_693_)
{
case 0:
{
lean_object* v___x_697_; 
lean_dec(v_h__3_696_);
lean_dec(v_h__2_695_);
v___x_697_ = lean_apply_1(v_h__1_694_, lean_box(0));
return v___x_697_;
}
case 1:
{
lean_object* v___x_698_; 
lean_dec(v_h__2_695_);
lean_dec(v_h__1_694_);
v___x_698_ = lean_apply_1(v_h__3_696_, lean_box(0));
return v___x_698_;
}
default: 
{
lean_object* v___x_699_; 
lean_dec(v_h__3_696_);
lean_dec(v_h__1_694_);
v___x_699_ = lean_apply_1(v_h__2_695_, lean_box(0));
return v___x_699_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter___boxed(lean_object* v_motive_700_, lean_object* v_x_701_, lean_object* v_h__1_702_, lean_object* v_h__2_703_, lean_object* v_h__3_704_){
_start:
{
uint8_t v_x_42__boxed_705_; lean_object* v_res_706_; 
v_x_42__boxed_705_ = lean_unbox(v_x_701_);
v_res_706_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_alter_match__3_splitter(v_motive_700_, v_x_42__boxed_705_, v_h__1_702_, v_h__2_703_, v_h__3_704_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_x21_match__1_splitter___redArg(lean_object* v_l_707_, lean_object* v_h__1_708_, lean_object* v_h__2_709_){
_start:
{
if (lean_obj_tag(v_l_707_) == 0)
{
lean_object* v_size_710_; lean_object* v_k_711_; lean_object* v_v_712_; lean_object* v_l_713_; lean_object* v_r_714_; lean_object* v___x_715_; 
lean_dec(v_h__1_708_);
v_size_710_ = lean_ctor_get(v_l_707_, 0);
lean_inc(v_size_710_);
v_k_711_ = lean_ctor_get(v_l_707_, 1);
lean_inc(v_k_711_);
v_v_712_ = lean_ctor_get(v_l_707_, 2);
lean_inc(v_v_712_);
v_l_713_ = lean_ctor_get(v_l_707_, 3);
lean_inc(v_l_713_);
v_r_714_ = lean_ctor_get(v_l_707_, 4);
lean_inc(v_r_714_);
lean_dec_ref_known(v_l_707_, 5);
v___x_715_ = lean_apply_5(v_h__2_709_, v_size_710_, v_k_711_, v_v_712_, v_l_713_, v_r_714_);
return v___x_715_;
}
else
{
lean_object* v___x_716_; lean_object* v___x_717_; 
lean_dec(v_h__2_709_);
v___x_716_ = lean_box(0);
v___x_717_ = lean_apply_1(v_h__1_708_, v___x_716_);
return v___x_717_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_minView_x21_match__1_splitter(lean_object* v_00_u03b1_718_, lean_object* v_00_u03b2_719_, lean_object* v_motive_720_, lean_object* v_l_721_, lean_object* v_h__1_722_, lean_object* v_h__2_723_){
_start:
{
if (lean_obj_tag(v_l_721_) == 0)
{
lean_object* v_size_724_; lean_object* v_k_725_; lean_object* v_v_726_; lean_object* v_l_727_; lean_object* v_r_728_; lean_object* v___x_729_; 
lean_dec(v_h__1_722_);
v_size_724_ = lean_ctor_get(v_l_721_, 0);
lean_inc(v_size_724_);
v_k_725_ = lean_ctor_get(v_l_721_, 1);
lean_inc(v_k_725_);
v_v_726_ = lean_ctor_get(v_l_721_, 2);
lean_inc(v_v_726_);
v_l_727_ = lean_ctor_get(v_l_721_, 3);
lean_inc(v_l_727_);
v_r_728_ = lean_ctor_get(v_l_721_, 4);
lean_inc(v_r_728_);
lean_dec_ref_known(v_l_721_, 5);
v___x_729_ = lean_apply_5(v_h__2_723_, v_size_724_, v_k_725_, v_v_726_, v_l_727_, v_r_728_);
return v___x_729_;
}
else
{
lean_object* v___x_730_; lean_object* v___x_731_; 
lean_dec(v_h__2_723_);
v___x_730_ = lean_box(0);
v___x_731_ = lean_apply_1(v_h__1_722_, v___x_730_);
return v___x_731_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_match__3_splitter___redArg(lean_object* v_t_732_, lean_object* v_h__1_733_, lean_object* v_h__2_734_){
_start:
{
if (lean_obj_tag(v_t_732_) == 0)
{
lean_object* v_size_735_; lean_object* v_k_736_; lean_object* v_v_737_; lean_object* v_l_738_; lean_object* v_r_739_; lean_object* v___x_740_; 
lean_dec(v_h__1_733_);
v_size_735_ = lean_ctor_get(v_t_732_, 0);
lean_inc(v_size_735_);
v_k_736_ = lean_ctor_get(v_t_732_, 1);
lean_inc(v_k_736_);
v_v_737_ = lean_ctor_get(v_t_732_, 2);
lean_inc(v_v_737_);
v_l_738_ = lean_ctor_get(v_t_732_, 3);
lean_inc(v_l_738_);
v_r_739_ = lean_ctor_get(v_t_732_, 4);
lean_inc(v_r_739_);
lean_dec_ref_known(v_t_732_, 5);
v___x_740_ = lean_apply_5(v_h__2_734_, v_size_735_, v_k_736_, v_v_737_, v_l_738_, v_r_739_);
return v___x_740_;
}
else
{
lean_object* v___x_741_; lean_object* v___x_742_; 
lean_dec(v_h__2_734_);
v___x_741_ = lean_box(0);
v___x_742_ = lean_apply_1(v_h__1_733_, v___x_741_);
return v___x_742_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_match__3_splitter(lean_object* v_00_u03b1_743_, lean_object* v_00_u03b2_744_, lean_object* v_motive_745_, lean_object* v_t_746_, lean_object* v_h__1_747_, lean_object* v_h__2_748_){
_start:
{
if (lean_obj_tag(v_t_746_) == 0)
{
lean_object* v_size_749_; lean_object* v_k_750_; lean_object* v_v_751_; lean_object* v_l_752_; lean_object* v_r_753_; lean_object* v___x_754_; 
lean_dec(v_h__1_747_);
v_size_749_ = lean_ctor_get(v_t_746_, 0);
lean_inc(v_size_749_);
v_k_750_ = lean_ctor_get(v_t_746_, 1);
lean_inc(v_k_750_);
v_v_751_ = lean_ctor_get(v_t_746_, 2);
lean_inc(v_v_751_);
v_l_752_ = lean_ctor_get(v_t_746_, 3);
lean_inc(v_l_752_);
v_r_753_ = lean_ctor_get(v_t_746_, 4);
lean_inc(v_r_753_);
lean_dec_ref_known(v_t_746_, 5);
v___x_754_ = lean_apply_5(v_h__2_748_, v_size_749_, v_k_750_, v_v_751_, v_l_752_, v_r_753_);
return v___x_754_;
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; 
lean_dec(v_h__2_748_);
v___x_755_ = lean_box(0);
v___x_756_ = lean_apply_1(v_h__1_747_, v___x_755_);
return v___x_756_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__1_splitter___redArg(lean_object* v_x_757_, lean_object* v_h__1_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = lean_apply_4(v_h__1_758_, v_x_757_, lean_box(0), lean_box(0), lean_box(0));
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__1_splitter(lean_object* v_00_u03b1_760_, lean_object* v_00_u03b2_761_, lean_object* v_l_x27_762_, lean_object* v_motive_763_, lean_object* v_x_764_, lean_object* v_h__1_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = lean_apply_4(v_h__1_765_, v_x_764_, lean_box(0), lean_box(0), lean_box(0));
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__1_splitter___boxed(lean_object* v_00_u03b1_767_, lean_object* v_00_u03b2_768_, lean_object* v_l_x27_769_, lean_object* v_motive_770_, lean_object* v_x_771_, lean_object* v_h__1_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__1_splitter(v_00_u03b1_767_, v_00_u03b2_768_, v_l_x27_769_, v_motive_770_, v_x_771_, v_h__1_772_);
lean_dec(v_l_x27_769_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__3_splitter___redArg(lean_object* v_t_774_, lean_object* v_h__1_775_, lean_object* v_h__2_776_){
_start:
{
if (lean_obj_tag(v_t_774_) == 0)
{
lean_object* v_size_777_; lean_object* v_k_778_; lean_object* v_v_779_; lean_object* v_l_780_; lean_object* v_r_781_; lean_object* v___x_782_; 
lean_dec(v_h__1_775_);
v_size_777_ = lean_ctor_get(v_t_774_, 0);
lean_inc(v_size_777_);
v_k_778_ = lean_ctor_get(v_t_774_, 1);
lean_inc(v_k_778_);
v_v_779_ = lean_ctor_get(v_t_774_, 2);
lean_inc(v_v_779_);
v_l_780_ = lean_ctor_get(v_t_774_, 3);
lean_inc(v_l_780_);
v_r_781_ = lean_ctor_get(v_t_774_, 4);
lean_inc(v_r_781_);
lean_dec_ref_known(v_t_774_, 5);
v___x_782_ = lean_apply_6(v_h__2_776_, v_size_777_, v_k_778_, v_v_779_, v_l_780_, v_r_781_, lean_box(0));
return v___x_782_;
}
else
{
lean_object* v___x_783_; 
lean_dec(v_h__2_776_);
v___x_783_ = lean_apply_1(v_h__1_775_, lean_box(0));
return v___x_783_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_match__3_splitter(lean_object* v_00_u03b1_784_, lean_object* v_00_u03b2_785_, lean_object* v_motive_786_, lean_object* v_t_787_, lean_object* v_hl_788_, lean_object* v_h__1_789_, lean_object* v_h__2_790_){
_start:
{
if (lean_obj_tag(v_t_787_) == 0)
{
lean_object* v_size_791_; lean_object* v_k_792_; lean_object* v_v_793_; lean_object* v_l_794_; lean_object* v_r_795_; lean_object* v___x_796_; 
lean_dec(v_h__1_789_);
v_size_791_ = lean_ctor_get(v_t_787_, 0);
lean_inc(v_size_791_);
v_k_792_ = lean_ctor_get(v_t_787_, 1);
lean_inc(v_k_792_);
v_v_793_ = lean_ctor_get(v_t_787_, 2);
lean_inc(v_v_793_);
v_l_794_ = lean_ctor_get(v_t_787_, 3);
lean_inc(v_l_794_);
v_r_795_ = lean_ctor_get(v_t_787_, 4);
lean_inc(v_r_795_);
lean_dec_ref_known(v_t_787_, 5);
v___x_796_ = lean_apply_6(v_h__2_790_, v_size_791_, v_k_792_, v_v_793_, v_l_794_, v_r_795_, lean_box(0));
return v___x_796_;
}
else
{
lean_object* v___x_797_; 
lean_dec(v_h__2_790_);
v___x_797_ = lean_apply_1(v_h__1_789_, lean_box(0));
return v___x_797_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg(uint8_t v_x_798_, lean_object* v_h__1_799_, lean_object* v_h__2_800_, lean_object* v_h__3_801_){
_start:
{
switch(v_x_798_)
{
case 0:
{
lean_object* v___x_802_; lean_object* v___x_803_; 
lean_dec(v_h__3_801_);
lean_dec(v_h__2_800_);
v___x_802_ = lean_box(0);
v___x_803_ = lean_apply_1(v_h__1_799_, v___x_802_);
return v___x_803_;
}
case 1:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
lean_dec(v_h__2_800_);
lean_dec(v_h__1_799_);
v___x_804_ = lean_box(0);
v___x_805_ = lean_apply_1(v_h__3_801_, v___x_804_);
return v___x_805_;
}
default: 
{
lean_object* v___x_806_; lean_object* v___x_807_; 
lean_dec(v_h__3_801_);
lean_dec(v_h__1_799_);
v___x_806_ = lean_box(0);
v___x_807_ = lean_apply_1(v_h__2_800_, v___x_806_);
return v___x_807_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg___boxed(lean_object* v_x_808_, lean_object* v_h__1_809_, lean_object* v_h__2_810_, lean_object* v_h__3_811_){
_start:
{
uint8_t v_x_33__boxed_812_; lean_object* v_res_813_; 
v_x_33__boxed_812_ = lean_unbox(v_x_808_);
v_res_813_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___redArg(v_x_33__boxed_812_, v_h__1_809_, v_h__2_810_, v_h__3_811_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter(lean_object* v_motive_814_, uint8_t v_x_815_, lean_object* v_h__1_816_, lean_object* v_h__2_817_, lean_object* v_h__3_818_){
_start:
{
switch(v_x_815_)
{
case 0:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
lean_dec(v_h__3_818_);
lean_dec(v_h__2_817_);
v___x_819_ = lean_box(0);
v___x_820_ = lean_apply_1(v_h__1_816_, v___x_819_);
return v___x_820_;
}
case 1:
{
lean_object* v___x_821_; lean_object* v___x_822_; 
lean_dec(v_h__2_817_);
lean_dec(v_h__1_816_);
v___x_821_ = lean_box(0);
v___x_822_ = lean_apply_1(v_h__3_818_, v___x_821_);
return v___x_822_;
}
default: 
{
lean_object* v___x_823_; lean_object* v___x_824_; 
lean_dec(v_h__3_818_);
lean_dec(v_h__1_816_);
v___x_823_ = lean_box(0);
v___x_824_ = lean_apply_1(v_h__2_817_, v___x_823_);
return v___x_824_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter___boxed(lean_object* v_motive_825_, lean_object* v_x_826_, lean_object* v_h__1_827_, lean_object* v_h__2_828_, lean_object* v_h__3_829_){
_start:
{
uint8_t v_x_48__boxed_830_; lean_object* v_res_831_; 
v_x_48__boxed_830_ = lean_unbox(v_x_826_);
v_res_831_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_insert_match__3_splitter(v_motive_825_, v_x_48__boxed_830_, v_h__1_827_, v_h__2_828_, v_h__3_829_);
return v_res_831_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_x21_match__1_splitter___redArg(lean_object* v_t_832_, lean_object* v_h__1_833_, lean_object* v_h__2_834_){
_start:
{
if (lean_obj_tag(v_t_832_) == 0)
{
lean_object* v_size_835_; lean_object* v_k_836_; lean_object* v_v_837_; lean_object* v_l_838_; lean_object* v_r_839_; lean_object* v___x_840_; 
lean_dec(v_h__1_833_);
v_size_835_ = lean_ctor_get(v_t_832_, 0);
lean_inc(v_size_835_);
v_k_836_ = lean_ctor_get(v_t_832_, 1);
lean_inc(v_k_836_);
v_v_837_ = lean_ctor_get(v_t_832_, 2);
lean_inc(v_v_837_);
v_l_838_ = lean_ctor_get(v_t_832_, 3);
lean_inc(v_l_838_);
v_r_839_ = lean_ctor_get(v_t_832_, 4);
lean_inc(v_r_839_);
lean_dec_ref_known(v_t_832_, 5);
v___x_840_ = lean_apply_5(v_h__2_834_, v_size_835_, v_k_836_, v_v_837_, v_l_838_, v_r_839_);
return v___x_840_;
}
else
{
lean_object* v___x_841_; lean_object* v___x_842_; 
lean_dec(v_h__2_834_);
v___x_841_ = lean_box(0);
v___x_842_ = lean_apply_1(v_h__1_833_, v___x_841_);
return v___x_842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_Const_alter_x21_match__1_splitter(lean_object* v_00_u03b1_843_, lean_object* v_00_u03b2_844_, lean_object* v_motive_845_, lean_object* v_t_846_, lean_object* v_h__1_847_, lean_object* v_h__2_848_){
_start:
{
if (lean_obj_tag(v_t_846_) == 0)
{
lean_object* v_size_849_; lean_object* v_k_850_; lean_object* v_v_851_; lean_object* v_l_852_; lean_object* v_r_853_; lean_object* v___x_854_; 
lean_dec(v_h__1_847_);
v_size_849_ = lean_ctor_get(v_t_846_, 0);
lean_inc(v_size_849_);
v_k_850_ = lean_ctor_get(v_t_846_, 1);
lean_inc(v_k_850_);
v_v_851_ = lean_ctor_get(v_t_846_, 2);
lean_inc(v_v_851_);
v_l_852_ = lean_ctor_get(v_t_846_, 3);
lean_inc(v_l_852_);
v_r_853_ = lean_ctor_get(v_t_846_, 4);
lean_inc(v_r_853_);
lean_dec_ref_known(v_t_846_, 5);
v___x_854_ = lean_apply_5(v_h__2_848_, v_size_849_, v_k_850_, v_v_851_, v_l_852_, v_r_853_);
return v___x_854_;
}
else
{
lean_object* v___x_855_; lean_object* v___x_856_; 
lean_dec(v_h__2_848_);
v___x_855_ = lean_box(0);
v___x_856_ = lean_apply_1(v_h__1_847_, v___x_855_);
return v___x_856_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_interSmallerFn_match__3_splitter___redArg(lean_object* v_x_857_, lean_object* v_h__1_858_, lean_object* v_h__2_859_){
_start:
{
if (lean_obj_tag(v_x_857_) == 0)
{
lean_object* v___x_860_; lean_object* v___x_861_; 
lean_dec(v_h__1_858_);
v___x_860_ = lean_box(0);
v___x_861_ = lean_apply_1(v_h__2_859_, v___x_860_);
return v___x_861_;
}
else
{
lean_object* v_val_862_; lean_object* v___x_863_; 
lean_dec(v_h__2_859_);
v_val_862_ = lean_ctor_get(v_x_857_, 0);
lean_inc(v_val_862_);
lean_dec_ref_known(v_x_857_, 1);
v___x_863_ = lean_apply_1(v_h__1_858_, v_val_862_);
return v___x_863_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_interSmallerFn_match__3_splitter(lean_object* v_00_u03b1_864_, lean_object* v_00_u03b2_865_, lean_object* v_motive_866_, lean_object* v_x_867_, lean_object* v_h__1_868_, lean_object* v_h__2_869_){
_start:
{
if (lean_obj_tag(v_x_867_) == 0)
{
lean_object* v___x_870_; lean_object* v___x_871_; 
lean_dec(v_h__1_868_);
v___x_870_ = lean_box(0);
v___x_871_ = lean_apply_1(v_h__2_869_, v___x_870_);
return v___x_871_;
}
else
{
lean_object* v_val_872_; lean_object* v___x_873_; 
lean_dec(v_h__2_869_);
v_val_872_ = lean_ctor_get(v_x_867_, 0);
lean_inc(v_val_872_);
lean_dec_ref_known(v_x_867_, 1);
v___x_873_ = lean_apply_1(v_h__1_868_, v_val_872_);
return v___x_873_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter___redArg(uint8_t v_x_874_, lean_object* v_h__1_875_, lean_object* v_h__2_876_){
_start:
{
if (v_x_874_ == 0)
{
lean_object* v___x_877_; lean_object* v___x_878_; 
lean_dec(v_h__2_876_);
v___x_877_ = lean_box(0);
v___x_878_ = lean_apply_1(v_h__1_875_, v___x_877_);
return v___x_878_;
}
else
{
lean_object* v___x_879_; lean_object* v___x_880_; 
lean_dec(v_h__1_875_);
v___x_879_ = lean_box(0);
v___x_880_ = lean_apply_1(v_h__2_876_, v___x_879_);
return v___x_880_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter___redArg___boxed(lean_object* v_x_881_, lean_object* v_h__1_882_, lean_object* v_h__2_883_){
_start:
{
uint8_t v_x_24__boxed_884_; lean_object* v_res_885_; 
v_x_24__boxed_884_ = lean_unbox(v_x_881_);
v_res_885_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter___redArg(v_x_24__boxed_884_, v_h__1_882_, v_h__2_883_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter(lean_object* v_motive_886_, uint8_t v_x_887_, lean_object* v_h__1_888_, lean_object* v_h__2_889_){
_start:
{
if (v_x_887_ == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; 
lean_dec(v_h__2_889_);
v___x_890_ = lean_box(0);
v___x_891_ = lean_apply_1(v_h__1_888_, v___x_890_);
return v___x_891_;
}
else
{
lean_object* v___x_892_; lean_object* v___x_893_; 
lean_dec(v_h__1_888_);
v___x_892_ = lean_box(0);
v___x_893_ = lean_apply_1(v_h__2_889_, v___x_892_);
return v___x_893_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter___boxed(lean_object* v_motive_894_, lean_object* v_x_895_, lean_object* v_h__1_896_, lean_object* v_h__2_897_){
_start:
{
uint8_t v_x_35__boxed_898_; lean_object* v_res_899_; 
v_x_35__boxed_898_ = lean_unbox(v_x_895_);
v_res_899_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_filter_match__1_splitter(v_motive_894_, v_x_35__boxed_898_, v_h__1_896_, v_h__2_897_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__3_splitter___redArg(lean_object* v_l_900_, lean_object* v_h__1_901_, lean_object* v_h__2_902_){
_start:
{
if (lean_obj_tag(v_l_900_) == 0)
{
lean_object* v_size_903_; lean_object* v_k_904_; lean_object* v_v_905_; lean_object* v_l_906_; lean_object* v_r_907_; lean_object* v___x_908_; 
lean_dec(v_h__1_901_);
v_size_903_ = lean_ctor_get(v_l_900_, 0);
lean_inc(v_size_903_);
v_k_904_ = lean_ctor_get(v_l_900_, 1);
lean_inc(v_k_904_);
v_v_905_ = lean_ctor_get(v_l_900_, 2);
lean_inc(v_v_905_);
v_l_906_ = lean_ctor_get(v_l_900_, 3);
lean_inc(v_l_906_);
v_r_907_ = lean_ctor_get(v_l_900_, 4);
lean_inc(v_r_907_);
lean_dec_ref_known(v_l_900_, 5);
v___x_908_ = lean_apply_5(v_h__2_902_, v_size_903_, v_k_904_, v_v_905_, v_l_906_, v_r_907_);
return v___x_908_;
}
else
{
lean_object* v___x_909_; lean_object* v___x_910_; 
lean_dec(v_h__2_902_);
v___x_909_ = lean_box(0);
v___x_910_ = lean_apply_1(v_h__1_901_, v___x_909_);
return v___x_910_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_contains_x27_match__3_splitter(lean_object* v_00_u03b1_911_, lean_object* v_00_u03b2_912_, lean_object* v_motive_913_, lean_object* v_l_914_, lean_object* v_h__1_915_, lean_object* v_h__2_916_){
_start:
{
if (lean_obj_tag(v_l_914_) == 0)
{
lean_object* v_size_917_; lean_object* v_k_918_; lean_object* v_v_919_; lean_object* v_l_920_; lean_object* v_r_921_; lean_object* v___x_922_; 
lean_dec(v_h__1_915_);
v_size_917_ = lean_ctor_get(v_l_914_, 0);
lean_inc(v_size_917_);
v_k_918_ = lean_ctor_get(v_l_914_, 1);
lean_inc(v_k_918_);
v_v_919_ = lean_ctor_get(v_l_914_, 2);
lean_inc(v_v_919_);
v_l_920_ = lean_ctor_get(v_l_914_, 3);
lean_inc(v_l_920_);
v_r_921_ = lean_ctor_get(v_l_914_, 4);
lean_inc(v_r_921_);
lean_dec_ref_known(v_l_914_, 5);
v___x_922_ = lean_apply_5(v_h__2_916_, v_size_917_, v_k_918_, v_v_919_, v_l_920_, v_r_921_);
return v___x_922_;
}
else
{
lean_object* v___x_923_; lean_object* v___x_924_; 
lean_dec(v_h__2_916_);
v___x_923_ = lean_box(0);
v___x_924_ = lean_apply_1(v_h__1_915_, v___x_923_);
return v___x_924_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__3_splitter___redArg(lean_object* v_x_925_, lean_object* v_x_926_, lean_object* v_h__1_927_, lean_object* v_h__2_928_){
_start:
{
if (lean_obj_tag(v_x_925_) == 0)
{
lean_object* v_size_929_; lean_object* v_k_930_; lean_object* v_v_931_; lean_object* v_l_932_; lean_object* v_r_933_; lean_object* v___x_934_; 
lean_dec(v_h__1_927_);
v_size_929_ = lean_ctor_get(v_x_925_, 0);
lean_inc(v_size_929_);
v_k_930_ = lean_ctor_get(v_x_925_, 1);
lean_inc(v_k_930_);
v_v_931_ = lean_ctor_get(v_x_925_, 2);
lean_inc(v_v_931_);
v_l_932_ = lean_ctor_get(v_x_925_, 3);
lean_inc(v_l_932_);
v_r_933_ = lean_ctor_get(v_x_925_, 4);
lean_inc(v_r_933_);
lean_dec_ref_known(v_x_925_, 5);
v___x_934_ = lean_apply_6(v_h__2_928_, v_size_929_, v_k_930_, v_v_931_, v_l_932_, v_r_933_, v_x_926_);
return v___x_934_;
}
else
{
lean_object* v___x_935_; 
lean_dec(v_h__2_928_);
v___x_935_ = lean_apply_1(v_h__1_927_, v_x_926_);
return v___x_935_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__3_splitter(lean_object* v_00_u03b1_936_, lean_object* v_00_u03b2_937_, lean_object* v_motive_938_, lean_object* v_x_939_, lean_object* v_x_940_, lean_object* v_h__1_941_, lean_object* v_h__2_942_){
_start:
{
if (lean_obj_tag(v_x_939_) == 0)
{
lean_object* v_size_943_; lean_object* v_k_944_; lean_object* v_v_945_; lean_object* v_l_946_; lean_object* v_r_947_; lean_object* v___x_948_; 
lean_dec(v_h__1_941_);
v_size_943_ = lean_ctor_get(v_x_939_, 0);
lean_inc(v_size_943_);
v_k_944_ = lean_ctor_get(v_x_939_, 1);
lean_inc(v_k_944_);
v_v_945_ = lean_ctor_get(v_x_939_, 2);
lean_inc(v_v_945_);
v_l_946_ = lean_ctor_get(v_x_939_, 3);
lean_inc(v_l_946_);
v_r_947_ = lean_ctor_get(v_x_939_, 4);
lean_inc(v_r_947_);
lean_dec_ref_known(v_x_939_, 5);
v___x_948_ = lean_apply_6(v_h__2_942_, v_size_943_, v_k_944_, v_v_945_, v_l_946_, v_r_947_, v_x_940_);
return v___x_948_;
}
else
{
lean_object* v___x_949_; 
lean_dec(v_h__2_942_);
v___x_949_ = lean_apply_1(v_h__1_941_, v_x_940_);
return v___x_949_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg(uint8_t v_x_950_, lean_object* v_h__1_951_, lean_object* v_h__2_952_, lean_object* v_h__3_953_){
_start:
{
switch(v_x_950_)
{
case 0:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
lean_dec(v_h__3_953_);
lean_dec(v_h__2_952_);
v___x_954_ = lean_box(0);
v___x_955_ = lean_apply_1(v_h__1_951_, v___x_954_);
return v___x_955_;
}
case 1:
{
lean_object* v___x_956_; lean_object* v___x_957_; 
lean_dec(v_h__3_953_);
lean_dec(v_h__1_951_);
v___x_956_ = lean_box(0);
v___x_957_ = lean_apply_1(v_h__2_952_, v___x_956_);
return v___x_957_;
}
default: 
{
lean_object* v___x_958_; lean_object* v___x_959_; 
lean_dec(v_h__2_952_);
lean_dec(v_h__1_951_);
v___x_958_ = lean_box(0);
v___x_959_ = lean_apply_1(v_h__3_953_, v___x_958_);
return v___x_959_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg___boxed(lean_object* v_x_960_, lean_object* v_h__1_961_, lean_object* v_h__2_962_, lean_object* v_h__3_963_){
_start:
{
uint8_t v_x_33__boxed_964_; lean_object* v_res_965_; 
v_x_33__boxed_964_ = lean_unbox(v_x_960_);
v_res_965_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___redArg(v_x_33__boxed_964_, v_h__1_961_, v_h__2_962_, v_h__3_963_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter(lean_object* v_motive_966_, uint8_t v_x_967_, lean_object* v_h__1_968_, lean_object* v_h__2_969_, lean_object* v_h__3_970_){
_start:
{
switch(v_x_967_)
{
case 0:
{
lean_object* v___x_971_; lean_object* v___x_972_; 
lean_dec(v_h__3_970_);
lean_dec(v_h__2_969_);
v___x_971_ = lean_box(0);
v___x_972_ = lean_apply_1(v_h__1_968_, v___x_971_);
return v___x_972_;
}
case 1:
{
lean_object* v___x_973_; lean_object* v___x_974_; 
lean_dec(v_h__3_970_);
lean_dec(v_h__1_968_);
v___x_973_ = lean_box(0);
v___x_974_ = lean_apply_1(v_h__2_969_, v___x_973_);
return v___x_974_;
}
default: 
{
lean_object* v___x_975_; lean_object* v___x_976_; 
lean_dec(v_h__2_969_);
lean_dec(v_h__1_968_);
v___x_975_ = lean_box(0);
v___x_976_ = lean_apply_1(v_h__3_970_, v___x_975_);
return v___x_976_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter___boxed(lean_object* v_motive_977_, lean_object* v_x_978_, lean_object* v_h__1_979_, lean_object* v_h__2_980_, lean_object* v_h__3_981_){
_start:
{
uint8_t v_x_48__boxed_982_; lean_object* v_res_983_; 
v_x_48__boxed_982_ = lean_unbox(v_x_978_);
v_res_983_ = l___private_Std_Data_DTreeMap_Internal_WF_Lemmas_0__Std_DTreeMap_Internal_Impl_entryAtIdx_x3f_match__1_splitter(v_motive_977_, v_x_48__boxed_982_, v_h__1_979_, v_h__2_980_, v_h__3_981_);
return v_res_983_;
}
}
lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_Model(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_Internal_List_Associative(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_List(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Subtype_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_WF_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_DTreeMap_Internal_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Internal_List_Associative(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_List(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Subtype_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_DTreeMap_Internal_WF_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_DTreeMap_Internal_Model(uint8_t builtin);
lean_object* initialize_Std_Data_Internal_List_Associative(uint8_t builtin);
lean_object* initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Data_Option_List(uint8_t builtin);
lean_object* initialize_Init_Data_Subtype_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_DTreeMap_Internal_WF_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_DTreeMap_Internal_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_Internal_List_Associative(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_List(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Subtype_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Internal_WF_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_DTreeMap_Internal_WF_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_DTreeMap_Internal_WF_Lemmas(builtin);
}
#ifdef __cplusplus
}
#endif
