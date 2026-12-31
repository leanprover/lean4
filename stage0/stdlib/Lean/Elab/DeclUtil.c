// Lean compiler output
// Module: Lean.Elab.DeclUtil
// Imports: public import Lean.Meta.Check public import Lean.Parser.Command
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
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_lt___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 81, .m_capacity = 81, .m_length = 80, .m_data = "Internal error: Mismatched number of parameters when checking type compatibility"};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__2_value;
static const lean_string_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Parameter `"};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__4;
static const lean_string_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "` "};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__6;
static const lean_string_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Parameter names `"};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__7_value;
static lean_once_cell_t l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__8;
static const lean_string_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "` and `"};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__9_value;
static lean_once_cell_t l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__10;
static const lean_string_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "` differ but were expected to match"};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__12;
static const lean_string_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Binder annotations for parameter `"};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__13_value;
static lean_once_cell_t l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__14;
static const lean_string_object l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "` must match"};
static const lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__15_value;
static lean_once_cell_t l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__16;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatibleAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatibleAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatibleAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatible___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatible___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatible___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatible___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatible___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDeclSig(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDeclSig___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclSig(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclSig___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Elab_sortDeclLevelParams_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Elab_sortDeclLevelParams_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_sortDeclLevelParams_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_sortDeclLevelParams_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_sortDeclLevelParams_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_sortDeclLevelParams_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Elab_sortDeclLevelParams_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Elab_sortDeclLevelParams_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_sortDeclLevelParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_sortDeclLevelParams___closed__0 = (const lean_object*)&l_Lean_Elab_sortDeclLevelParams___closed__0_value;
static const lean_array_object l_Lean_Elab_sortDeclLevelParams___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_sortDeclLevelParams___closed__1 = (const lean_object*)&l_Lean_Elab_sortDeclLevelParams___closed__1_value;
static const lean_string_object l_Lean_Elab_sortDeclLevelParams___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unused universe parameter '"};
static const lean_object* l_Lean_Elab_sortDeclLevelParams___closed__2 = (const lean_object*)&l_Lean_Elab_sortDeclLevelParams___closed__2_value;
static const lean_string_object l_Lean_Elab_sortDeclLevelParams___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Elab_sortDeclLevelParams___closed__3 = (const lean_object*)&l_Lean_Elab_sortDeclLevelParams___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_sortDeclLevelParams(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_sortDeclLevelParams___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___x_8_; 
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
v___x_8_ = lean_apply_6(v_k_1_, v_b_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_8_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_8_);
lean_dec_ref(v___x_8_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg___lam__0___boxed(lean_object* v_k_9_, lean_object* v_b_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_){
_start:
{
lean_object* v_res_16_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg___lam__0(v_k_9_, v_b_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_);
v_res_16_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_16_, 0, _res.v0);
}
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
lean_dec(v___y_12_);
lean_dec_ref(v___y_11_);
return v_res_16_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg(lean_object* v_name_17_, uint8_t v_bi_18_, lean_object* v_type_19_, lean_object* v_k_20_, uint8_t v_kind_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___f_27_; lean_object* v___y_28_; uint8_t v___y_29_; 
v___f_27_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_27_, 0, v_k_20_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_17_, v_bi_18_, v_type_19_, v___f_27_, v_kind_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v___y_28_ = _res.v0;
v___y_29_ = _res.v1;
}
if (v___y_29_ == 0)
{
uint8_t v_tag_30_; 
v_tag_30_ = 0;
struct lean_results_1 _res = {v___y_28_, v_tag_30_};
return _res;
}
else
{
uint8_t v_tag_31_; 
v_tag_31_ = 1;
struct lean_results_1 _res = {v___y_28_, v_tag_31_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg___boxed(lean_object* v_name_32_, lean_object* v_bi_33_, lean_object* v_type_34_, lean_object* v_k_35_, lean_object* v_kind_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
uint8_t v_bi_boxed_42_; uint8_t v_kind_boxed_43_; lean_object* v_res_44_; 
v_bi_boxed_42_ = lean_unbox(v_bi_33_);
v_kind_boxed_43_ = lean_unbox(v_kind_36_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg(v_name_32_, v_bi_boxed_42_, v_type_34_, v_k_35_, v_kind_boxed_43_, v___y_37_, v___y_38_, v___y_39_, v___y_40_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1(lean_object* v_00_u03b1_45_, lean_object* v_name_46_, uint8_t v_bi_47_, lean_object* v_type_48_, lean_object* v_k_49_, uint8_t v_kind_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg(v_name_46_, v_bi_47_, v_type_48_, v_k_49_, v_kind_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___boxed(lean_object* v_00_u03b1_58_, lean_object* v_name_59_, lean_object* v_bi_60_, lean_object* v_type_61_, lean_object* v_k_62_, lean_object* v_kind_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
uint8_t v_bi_boxed_69_; uint8_t v_kind_boxed_70_; lean_object* v_res_71_; 
v_bi_boxed_69_ = lean_unbox(v_bi_60_);
v_kind_boxed_70_ = lean_unbox(v_kind_63_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1(v_00_u03b1_58_, v_name_59_, v_bi_boxed_69_, v_type_61_, v_k_62_, v_kind_boxed_70_, v___y_64_, v___y_65_, v___y_66_, v___y_67_);
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
return v_res_71_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0_spec__0(lean_object* v_msgData_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
uint32_t v_idx_78_; lean_object* v_env_79_; uint8_t v___x_80_; lean_object* v_env_81_; lean_object* v___x_82_; lean_object* v_toCold_83_; lean_object* v_mctx_84_; lean_object* v_lctx_85_; lean_object* v_options_86_; lean_object* v___x_87_; lean_object* v___x_88_; uint8_t v_tag_89_; 
v_idx_78_ = 0;
v_env_79_ = lean_st_ref_get_field(v___y_76_, v_idx_78_);
v___x_80_ = 0;
v_env_81_ = l_Lean_Environment_setRecordingDeps(v_env_79_, v___x_80_);
v___x_82_ = lean_st_ref_get(v___y_74_);
v_toCold_83_ = lean_ctor_get(v___y_75_, 0);
v_mctx_84_ = lean_ctor_get(v___x_82_, 0);
lean_inc_ref(v_mctx_84_);
lean_dec(v___x_82_);
v_lctx_85_ = lean_ctor_get(v___y_73_, 2);
v_options_86_ = lean_ctor_get(v_toCold_83_, 2);
lean_inc_ref(v_options_86_);
lean_inc_ref(v_lctx_85_);
v___x_87_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_87_, 0, v_env_81_);
lean_ctor_set(v___x_87_, 1, v_mctx_84_);
lean_ctor_set(v___x_87_, 2, v_lctx_85_);
lean_ctor_set(v___x_87_, 3, v_options_86_);
v___x_88_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
lean_ctor_set(v___x_88_, 1, v_msgData_72_);
v_tag_89_ = 0;
struct lean_results_1 _res = {v___x_88_, v_tag_89_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0_spec__0___boxed(lean_object* v_msgData_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0_spec__0(v_msgData_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_);
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg(lean_object* v_msg_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_ref_103_; lean_object* v___y_104_; uint8_t v___y_105_; lean_object* v___x_106_; uint8_t v_tag_107_; 
v_ref_103_ = lean_ctor_get(v___y_100_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0_spec__0(v_msg_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
v___y_104_ = _res.v0;
v___y_105_ = _res.v1;
}
lean_inc(v_ref_103_);
v___x_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_106_, 0, v_ref_103_);
lean_ctor_set(v___x_106_, 1, v___y_104_);
v_tag_107_ = 1;
struct lean_results_1 _res = {v___x_106_, v_tag_107_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg___boxed(lean_object* v_msg_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg(v_msg_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
return v_res_114_;
}
}
static lean_object* _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__1(void){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__0));
v___x_117_ = l_Lean_stringToMessageData(v___x_116_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___lam__0___boxed(lean_object* v_body_118_, lean_object* v_body_119_, lean_object* v_x_120_, lean_object* v_k_121_, lean_object* v_n_122_, lean_object* v_x_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeCompatibleAux___redArg___lam__0(v_body_118_, v_body_119_, v_x_120_, v_k_121_, v_n_122_, v_x_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v_n_122_);
lean_dec_ref(v_body_119_);
lean_dec_ref(v_body_118_);
return v_res_129_;
}
}
static lean_object* _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__4(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__3));
v___x_134_ = l_Lean_stringToMessageData(v___x_133_);
return v___x_134_;
}
}
static lean_object* _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__6(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__5));
v___x_137_ = l_Lean_stringToMessageData(v___x_136_);
return v___x_137_;
}
}
static lean_object* _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__8(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__7));
v___x_140_ = l_Lean_stringToMessageData(v___x_139_);
return v___x_140_;
}
}
static lean_object* _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__10(void){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; 
v___x_142_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__9));
v___x_143_ = l_Lean_stringToMessageData(v___x_142_);
return v___x_143_;
}
}
static lean_object* _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__12(void){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_145_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__11));
v___x_146_ = l_Lean_stringToMessageData(v___x_145_);
return v___x_146_;
}
}
static lean_object* _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__14(void){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_148_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__13));
v___x_149_ = l_Lean_stringToMessageData(v___x_148_);
return v___x_149_;
}
}
static lean_object* _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__16(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__15));
v___x_152_ = l_Lean_stringToMessageData(v___x_151_);
return v___x_152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatibleAux___redArg(lean_object* v_k_153_, lean_object* v_x_154_, lean_object* v_x_155_, lean_object* v_x_156_, lean_object* v_x_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_166_; lean_object* v___y_167_; lean_object* v_zero_171_; uint8_t v_isZero_172_; 
v_zero_171_ = lean_unsigned_to_nat(0u);
v_isZero_172_ = lean_nat_dec_eq(v_x_154_, v_zero_171_);
if (v_isZero_172_ == 1)
{
lean_object* v___x_173_; 
lean_inc(v_a_161_);
lean_inc_ref(v_a_160_);
lean_inc(v_a_159_);
lean_inc_ref(v_a_158_);
v___x_173_ = lean_apply_8(v_k_153_, v_x_157_, v_x_155_, v_x_156_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_173_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_173_);
lean_dec_ref(v___x_173_);
return _res;
}
else
{
lean_object* v_one_174_; lean_object* v_n_175_; lean_object* v___x_176_; 
v_one_174_ = lean_unsigned_to_nat(1u);
v_n_175_ = lean_nat_sub(v_x_154_, v_one_174_);
v___x_176_ = lean_whnf(v_x_155_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
if (lean_ptr_tag(v___x_176_) == 0)
{
lean_object* v_a_177_; lean_object* v___x_178_; 
v_a_177_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_176_, 1);
v___x_178_ = lean_whnf(v_x_156_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
if (lean_ptr_tag(v___x_178_) == 0)
{
if (lean_obj_tag(v_a_177_) == 7)
{
lean_object* v_a_179_; 
v_a_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_179_);
lean_dec_ref_known(v___x_178_, 1);
if (lean_obj_tag(v_a_179_) == 7)
{
lean_object* v_binderName_180_; lean_object* v_binderType_181_; lean_object* v_body_182_; uint8_t v_binderInfo_183_; lean_object* v_binderName_184_; lean_object* v_binderType_185_; lean_object* v_body_186_; uint8_t v_binderInfo_187_; lean_object* v___f_188_; lean_object* v___y_190_; lean_object* v___y_191_; lean_object* v___y_192_; lean_object* v___y_193_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_200_; lean_object* v___y_201_; lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_224_; lean_object* v___y_225_; lean_object* v___y_241_; lean_object* v___y_242_; lean_object* v___y_243_; lean_object* v___y_244_; uint8_t v___x_249_; 
v_binderName_180_ = lean_ctor_get(v_a_177_, 0);
lean_inc(v_binderName_180_);
v_binderType_181_ = lean_ctor_get(v_a_177_, 1);
lean_inc_ref(v_binderType_181_);
v_body_182_ = lean_ctor_get(v_a_177_, 2);
lean_inc_ref(v_body_182_);
v_binderInfo_183_ = lean_ctor_get_uint8(v_a_177_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_177_, 3);
v_binderName_184_ = lean_ctor_get(v_a_179_, 0);
lean_inc(v_binderName_184_);
v_binderType_185_ = lean_ctor_get(v_a_179_, 1);
lean_inc_ref(v_binderType_185_);
v_body_186_ = lean_ctor_get(v_a_179_, 2);
lean_inc_ref(v_body_186_);
v_binderInfo_187_ = lean_ctor_get_uint8(v_a_179_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_179_, 3);
v___f_188_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_188_, 0, v_body_182_);
lean_closure_set(v___f_188_, 1, v_body_186_);
lean_closure_set(v___f_188_, 2, v_x_157_);
lean_closure_set(v___f_188_, 3, v_k_153_);
lean_closure_set(v___f_188_, 4, v_n_175_);
v___x_249_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_183_, v_binderInfo_187_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___y_256_; uint8_t v___y_257_; uint8_t v_tag_258_; 
lean_dec_ref(v___f_188_);
lean_dec_ref(v_binderType_185_);
lean_dec(v_binderName_184_);
lean_dec_ref(v_binderType_181_);
v___x_250_ = lean_obj_once(&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__14, &l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__14_once, _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__14);
v___x_251_ = l_Lean_mkIdent(v_binderName_180_);
v___x_252_ = l_Lean_MessageData_ofSyntax(v___x_251_);
v___x_253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_253_, 0, v___x_250_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
v___x_254_ = lean_obj_once(&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__16, &l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__16_once, _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__16);
v___x_255_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_255_, 0, v___x_253_);
lean_ctor_set(v___x_255_, 1, v___x_254_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg(v___x_255_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
v___y_256_ = _res.v0;
v___y_257_ = _res.v1;
}
v_tag_258_ = 1;
struct lean_results_1 _res = {v___y_256_, v_tag_258_};
return _res;
}
else
{
v___y_241_ = v_a_158_;
v___y_242_ = v_a_159_;
v___y_243_ = v_a_160_;
v___y_244_ = v_a_161_;
goto v___jp_240_;
}
v___jp_189_:
{
uint8_t v___x_194_; 
v___x_194_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__1___redArg(v_binderName_180_, v_binderInfo_183_, v_binderType_181_, v___f_188_, v___x_194_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
}
v___jp_197_:
{
lean_object* v___y_202_; uint8_t v___y_203_; 
lean_inc_ref(v_binderType_185_);
lean_inc_ref(v_binderType_181_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_binderType_181_, v_binderType_185_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v___y_202_ = _res.v0;
v___y_203_ = _res.v1;
}
if (v___y_203_ == 0)
{
uint8_t v___x_204_; 
v___x_204_ = lean_unbox(v___y_202_);
lean_dec(v___y_202_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___y_207_; uint8_t v___y_208_; 
lean_dec_ref(v___f_188_);
v___x_205_ = lean_box(0);
v___x_206_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__2));
{
struct lean_results_1 _res = l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(v_binderType_181_, v_binderType_185_, v___x_205_, v___x_206_, v___y_198_);
v___y_207_ = _res.v0;
v___y_208_ = _res.v1;
}
if (v___y_208_ == 0)
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___y_216_; uint8_t v___y_217_; uint8_t v_tag_218_; 
v___x_209_ = lean_obj_once(&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__4, &l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__4_once, _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__4);
v___x_210_ = l_Lean_mkIdent(v_binderName_180_);
v___x_211_ = l_Lean_MessageData_ofSyntax(v___x_210_);
v___x_212_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_212_, 0, v___x_209_);
lean_ctor_set(v___x_212_, 1, v___x_211_);
v___x_213_ = lean_obj_once(&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__6, &l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__6_once, _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__6);
v___x_214_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_212_);
lean_ctor_set(v___x_214_, 1, v___x_213_);
v___x_215_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_215_, 0, v___x_214_);
lean_ctor_set(v___x_215_, 1, v___y_207_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg(v___x_215_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
v_tag_218_ = 1;
struct lean_results_1 _res = {v___y_216_, v_tag_218_};
return _res;
}
else
{
uint8_t v_tag_219_; 
lean_dec(v_binderName_180_);
v_tag_219_ = 1;
struct lean_results_1 _res = {v___y_207_, v_tag_219_};
return _res;
}
}
else
{
lean_dec_ref(v_binderType_185_);
v___y_190_ = v___y_198_;
v___y_191_ = v___y_199_;
v___y_192_ = v___y_200_;
v___y_193_ = v___y_201_;
goto v___jp_189_;
}
}
else
{
uint8_t v_tag_220_; 
lean_dec_ref(v___f_188_);
lean_dec_ref(v_binderType_185_);
lean_dec_ref(v_binderType_181_);
lean_dec(v_binderName_180_);
v_tag_220_ = 1;
struct lean_results_1 _res = {v___y_202_, v_tag_220_};
return _res;
}
}
v___jp_221_:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___y_237_; uint8_t v___y_238_; uint8_t v_tag_239_; 
v___x_226_ = lean_obj_once(&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__8, &l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__8_once, _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__8);
v___x_227_ = l_Lean_mkIdent(v_binderName_180_);
v___x_228_ = l_Lean_MessageData_ofSyntax(v___x_227_);
v___x_229_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_229_, 0, v___x_226_);
lean_ctor_set(v___x_229_, 1, v___x_228_);
v___x_230_ = lean_obj_once(&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__10, &l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__10_once, _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__10);
v___x_231_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_229_);
lean_ctor_set(v___x_231_, 1, v___x_230_);
v___x_232_ = l_Lean_mkIdent(v_binderName_184_);
v___x_233_ = l_Lean_MessageData_ofSyntax(v___x_232_);
v___x_234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_234_, 0, v___x_231_);
lean_ctor_set(v___x_234_, 1, v___x_233_);
v___x_235_ = lean_obj_once(&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__12, &l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__12_once, _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__12);
v___x_236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_236_, 0, v___x_234_);
lean_ctor_set(v___x_236_, 1, v___x_235_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg(v___x_236_, v___y_224_, v___y_225_, v___y_222_, v___y_223_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_237_, v_tag_239_};
return _res;
}
v___jp_240_:
{
uint8_t v___x_245_; 
v___x_245_ = lean_name_eq(v_binderName_180_, v_binderName_184_);
if (v___x_245_ == 0)
{
uint8_t v___x_246_; 
v___x_246_ = l_Lean_BinderInfo_isInstImplicit(v_binderInfo_183_);
if (v___x_246_ == 0)
{
lean_dec_ref(v___f_188_);
lean_dec_ref(v_binderType_185_);
lean_dec_ref(v_binderType_181_);
v___y_222_ = v___y_243_;
v___y_223_ = v___y_244_;
v___y_224_ = v___y_241_;
v___y_225_ = v___y_242_;
goto v___jp_221_;
}
else
{
uint8_t v___x_247_; 
v___x_247_ = l_Lean_Name_hasMacroScopes(v_binderName_180_);
if (v___x_247_ == 0)
{
lean_dec_ref(v___f_188_);
lean_dec_ref(v_binderType_185_);
lean_dec_ref(v_binderType_181_);
v___y_222_ = v___y_243_;
v___y_223_ = v___y_244_;
v___y_224_ = v___y_241_;
v___y_225_ = v___y_242_;
goto v___jp_221_;
}
else
{
uint8_t v___x_248_; 
v___x_248_ = l_Lean_Name_hasMacroScopes(v_binderName_184_);
if (v___x_248_ == 0)
{
lean_dec_ref(v___f_188_);
lean_dec_ref(v_binderType_185_);
lean_dec_ref(v_binderType_181_);
v___y_222_ = v___y_243_;
v___y_223_ = v___y_244_;
v___y_224_ = v___y_241_;
v___y_225_ = v___y_242_;
goto v___jp_221_;
}
else
{
lean_dec(v_binderName_184_);
v___y_198_ = v___y_241_;
v___y_199_ = v___y_242_;
v___y_200_ = v___y_243_;
v___y_201_ = v___y_244_;
goto v___jp_197_;
}
}
}
}
else
{
lean_dec(v_binderName_184_);
v___y_198_ = v___y_241_;
v___y_199_ = v___y_242_;
v___y_200_ = v___y_243_;
v___y_201_ = v___y_244_;
goto v___jp_197_;
}
}
}
else
{
lean_dec_ref_known(v_a_177_, 3);
lean_dec(v_a_179_);
lean_dec(v_n_175_);
lean_dec_ref(v_x_157_);
lean_dec_ref(v_k_153_);
v___y_164_ = v_a_158_;
v___y_165_ = v_a_159_;
v___y_166_ = v_a_160_;
v___y_167_ = v_a_161_;
goto v___jp_163_;
}
}
else
{
lean_dec_ref_known(v___x_178_, 1);
lean_dec(v_a_177_);
lean_dec(v_n_175_);
lean_dec_ref(v_x_157_);
lean_dec_ref(v_k_153_);
v___y_164_ = v_a_158_;
v___y_165_ = v_a_159_;
v___y_166_ = v_a_160_;
v___y_167_ = v_a_161_;
goto v___jp_163_;
}
}
else
{
lean_object* v_a_259_; uint8_t v_tag_260_; 
lean_dec(v_a_177_);
lean_dec(v_n_175_);
lean_dec_ref(v_x_157_);
lean_dec_ref(v_k_153_);
v_a_259_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_259_);
lean_dec_ref_known(v___x_178_, 1);
v_tag_260_ = 1;
struct lean_results_1 _res = {v_a_259_, v_tag_260_};
return _res;
}
}
else
{
lean_object* v_a_261_; uint8_t v_tag_262_; 
lean_dec(v_n_175_);
lean_dec_ref(v_x_157_);
lean_dec_ref(v_x_156_);
lean_dec_ref(v_k_153_);
v_a_261_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_261_);
lean_dec_ref_known(v___x_176_, 1);
v_tag_262_ = 1;
struct lean_results_1 _res = {v_a_261_, v_tag_262_};
return _res;
}
}
v___jp_163_:
{
lean_object* v___x_168_; 
v___x_168_ = lean_obj_once(&l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__1, &l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__1_once, _init_l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__1);
return l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg(v___x_168_, v___y_164_, v___y_165_, v___y_166_, v___y_167_);
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatibleAux___redArg___lam__0(lean_object* v_body_263_, lean_object* v_body_264_, lean_object* v_x_265_, lean_object* v_k_266_, lean_object* v_n_267_, lean_object* v_x_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_274_ = lean_expr_instantiate1(v_body_263_, v_x_268_);
v___x_275_ = lean_expr_instantiate1(v_body_264_, v_x_268_);
v___x_276_ = lean_array_push(v_x_265_, v_x_268_);
return l_Lean_Meta_forallTelescopeCompatibleAux___redArg(v_k_266_, v_n_267_, v___x_274_, v___x_275_, v___x_276_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___redArg___boxed(lean_object* v_k_279_, lean_object* v_x_280_, lean_object* v_x_281_, lean_object* v_x_282_, lean_object* v_x_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeCompatibleAux___redArg(v_k_279_, v_x_280_, v_x_281_, v_x_282_, v_x_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
lean_dec(v_x_280_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatibleAux(lean_object* v_00_u03b1_290_, lean_object* v_k_291_, lean_object* v_x_292_, lean_object* v_x_293_, lean_object* v_x_294_, lean_object* v_x_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
return l_Lean_Meta_forallTelescopeCompatibleAux___redArg(v_k_291_, v_x_292_, v_x_293_, v_x_294_, v_x_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatibleAux___boxed(lean_object* v_00_u03b1_303_, lean_object* v_k_304_, lean_object* v_x_305_, lean_object* v_x_306_, lean_object* v_x_307_, lean_object* v_x_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeCompatibleAux(v_00_u03b1_303_, v_k_304_, v_x_305_, v_x_306_, v_x_307_, v_x_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
lean_dec(v_x_305_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0(lean_object* v_00_u03b1_315_, lean_object* v_msg_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___redArg(v_msg_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0___boxed(lean_object* v_00_u03b1_324_, lean_object* v_msg_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
lean_object* v_res_331_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_forallTelescopeCompatibleAux_spec__0(v_00_u03b1_324_, v_msg_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_);
v_res_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_331_, 0, _res.v0);
}
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
return v_res_331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatible___redArg___lam__0(lean_object* v_k_332_, lean_object* v_runInBase_333_, lean_object* v_xs_334_, lean_object* v_type_u2081_335_, lean_object* v_type_u2082_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = lean_apply_3(v_k_332_, v_xs_334_, v_type_u2081_335_, v_type_u2082_336_);
lean_inc(v___y_340_);
lean_inc_ref(v___y_339_);
lean_inc(v___y_338_);
lean_inc_ref(v___y_337_);
v___x_343_ = lean_apply_7(v_runInBase_333_, lean_box(0), v___x_342_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_343_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_343_);
lean_dec_ref(v___x_343_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatible___redArg___lam__0___boxed(lean_object* v_k_344_, lean_object* v_runInBase_345_, lean_object* v_xs_346_, lean_object* v_type_u2081_347_, lean_object* v_type_u2082_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_res_354_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeCompatible___redArg___lam__0(v_k_344_, v_runInBase_345_, v_xs_346_, v_type_u2081_347_, v_type_u2082_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v_res_354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_354_, 0, _res.v0);
}
lean_dec(v___y_352_);
lean_dec_ref(v___y_351_);
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
return v_res_354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeCompatible___redArg___lam__1(lean_object* v_k_355_, lean_object* v_numParams_356_, lean_object* v_type_u2081_357_, lean_object* v_type_u2082_358_, lean_object* v_runInBase_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v___f_365_; lean_object* v___x_366_; 
v___f_365_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeCompatible___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_365_, 0, v_k_355_);
lean_closure_set(v___f_365_, 1, v_runInBase_359_);
v___x_366_ = ((lean_object*)(l_Lean_Meta_forallTelescopeCompatibleAux___redArg___closed__2));
return l_Lean_Meta_forallTelescopeCompatibleAux___redArg(v___f_365_, v_numParams_356_, v_type_u2081_357_, v_type_u2082_358_, v___x_366_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatible___redArg___lam__1___boxed(lean_object* v_k_369_, lean_object* v_numParams_370_, lean_object* v_type_u2081_371_, lean_object* v_type_u2082_372_, lean_object* v_runInBase_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
lean_object* v_res_379_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeCompatible___redArg___lam__1(v_k_369_, v_numParams_370_, v_type_u2081_371_, v_type_u2082_372_, v_runInBase_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_);
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
lean_dec(v___y_377_);
lean_dec_ref(v___y_376_);
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec(v_numParams_370_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatible___redArg(lean_object* v_inst_380_, lean_object* v_inst_381_, lean_object* v_type_u2081_382_, lean_object* v_type_u2082_383_, lean_object* v_numParams_384_, lean_object* v_k_385_){
_start:
{
lean_object* v_toBind_386_; lean_object* v_liftWith_387_; lean_object* v_restoreM_388_; lean_object* v___f_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v_toBind_386_ = lean_ctor_get(v_inst_380_, 1);
lean_inc(v_toBind_386_);
lean_dec_ref(v_inst_380_);
v_liftWith_387_ = lean_ctor_get(v_inst_381_, 0);
lean_inc(v_liftWith_387_);
v_restoreM_388_ = lean_ctor_get(v_inst_381_, 1);
lean_inc(v_restoreM_388_);
lean_dec_ref(v_inst_381_);
v___f_389_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeCompatible___redArg___lam__1___boxed), 10, 4);
lean_closure_set(v___f_389_, 0, v_k_385_);
lean_closure_set(v___f_389_, 1, v_numParams_384_);
lean_closure_set(v___f_389_, 2, v_type_u2081_382_);
lean_closure_set(v___f_389_, 3, v_type_u2082_383_);
v___x_390_ = lean_apply_2(v_liftWith_387_, lean_box(0), v___f_389_);
v___x_391_ = lean_apply_1(v_restoreM_388_, lean_box(0));
v___x_392_ = lean_apply_4(v_toBind_386_, lean_box(0), lean_box(0), v___x_390_, v___x_391_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeCompatible(lean_object* v_m_393_, lean_object* v_00_u03b1_394_, lean_object* v_inst_395_, lean_object* v_inst_396_, lean_object* v_type_u2081_397_, lean_object* v_type_u2082_398_, lean_object* v_numParams_399_, lean_object* v_k_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = l_Lean_Meta_forallTelescopeCompatible___redArg(v_inst_395_, v_inst_396_, v_type_u2081_397_, v_type_u2082_398_, v_numParams_399_, v_k_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDeclSig(lean_object* v_stx_402_){
_start:
{
lean_object* v___x_403_; lean_object* v_binders_404_; lean_object* v___x_405_; lean_object* v_optType_406_; uint8_t v___x_407_; 
v___x_403_ = lean_unsigned_to_nat(0u);
v_binders_404_ = l_Lean_Syntax_getArg(v_stx_402_, v___x_403_);
v___x_405_ = lean_unsigned_to_nat(1u);
v_optType_406_ = l_Lean_Syntax_getArg(v_stx_402_, v___x_405_);
v___x_407_ = l_Lean_Syntax_isNone(v_optType_406_);
if (v___x_407_ == 0)
{
lean_object* v_typeSpec_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v_typeSpec_408_ = l_Lean_Syntax_getArg(v_optType_406_, v___x_403_);
lean_dec(v_optType_406_);
v___x_409_ = l_Lean_Syntax_getArg(v_typeSpec_408_, v___x_405_);
lean_dec(v_typeSpec_408_);
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
v___x_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_411_, 0, v_binders_404_);
lean_ctor_set(v___x_411_, 1, v___x_410_);
return v___x_411_;
}
else
{
lean_object* v___x_412_; lean_object* v___x_413_; 
lean_dec(v_optType_406_);
v___x_412_ = lean_box(0);
v___x_413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_413_, 0, v_binders_404_);
lean_ctor_set(v___x_413_, 1, v___x_412_);
return v___x_413_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDeclSig___boxed(lean_object* v_stx_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Lean_Elab_expandOptDeclSig(v_stx_414_);
lean_dec(v_stx_414_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclSig(lean_object* v_stx_416_){
_start:
{
lean_object* v___x_417_; lean_object* v_binders_418_; lean_object* v___x_419_; lean_object* v_typeSpec_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_417_ = lean_unsigned_to_nat(0u);
v_binders_418_ = l_Lean_Syntax_getArg(v_stx_416_, v___x_417_);
v___x_419_ = lean_unsigned_to_nat(1u);
v_typeSpec_420_ = l_Lean_Syntax_getArg(v_stx_416_, v___x_419_);
v___x_421_ = l_Lean_Syntax_getArg(v_typeSpec_420_, v___x_419_);
lean_dec(v_typeSpec_420_);
v___x_422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_422_, 0, v_binders_418_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclSig___boxed(lean_object* v_stx_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_Lean_Elab_expandDeclSig(v_stx_423_);
lean_dec(v_stx_423_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___redArg(lean_object* v_as_425_, size_t v_lo_426_, size_t v_hi_427_, size_t v_i_428_, size_t v_k_429_){
_start:
{
lean_object* v___y_431_; uint8_t v___x_443_; 
v___x_443_ = lean_usize_dec_lt(v_k_429_, v_hi_427_);
if (v___x_443_ == 0)
{
uint8_t v___x_444_; 
v___x_444_ = lean_usize_dec_eq(v_lo_426_, v_hi_427_);
if (v___x_444_ == 0)
{
lean_object* v_as_445_; uint8_t v___x_446_; 
v_as_445_ = lean_array_uswap(v_as_425_, v_i_428_, v_hi_427_);
v___x_446_ = lean_usize_dec_le(v_hi_427_, v_i_428_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; size_t v___x_448_; size_t v___x_449_; 
v___x_447_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___redArg(v_as_445_, v_lo_426_, v_i_428_, v_lo_426_, v_lo_426_);
v___x_448_ = ((size_t)1ULL);
v___x_449_ = lean_usize_add(v_i_428_, v___x_448_);
v_as_425_ = v___x_447_;
v_lo_426_ = v___x_449_;
v_i_428_ = v___x_449_;
v_k_429_ = v___x_449_;
goto _start;
}
else
{
return v_as_445_;
}
}
else
{
return v_as_425_;
}
}
else
{
uint8_t v___x_451_; 
v___x_451_ = lean_usize_dec_eq(v_k_429_, v_lo_426_);
if (v___x_451_ == 0)
{
v___y_431_ = v_as_425_;
goto v___jp_430_;
}
else
{
size_t v___x_452_; size_t v___x_453_; size_t v___x_454_; size_t v_mid_455_; lean_object* v___y_457_; lean_object* v___y_463_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v___x_452_ = lean_usize_sub(v_hi_427_, v_lo_426_);
v___x_453_ = ((size_t)1ULL);
v___x_454_ = lean_usize_shift_right(v___x_452_, v___x_453_);
v_mid_455_ = lean_usize_add(v_lo_426_, v___x_454_);
v___x_468_ = lean_array_uget_borrowed(v_as_425_, v_mid_455_);
v___x_469_ = lean_array_uget_borrowed(v_as_425_, v_lo_426_);
v___x_470_ = l_Lean_Name_lt(v___x_468_, v___x_469_);
if (v___x_470_ == 0)
{
v___y_463_ = v_as_425_;
goto v___jp_462_;
}
else
{
lean_object* v___x_471_; 
v___x_471_ = lean_array_uswap(v_as_425_, v_lo_426_, v_mid_455_);
v___y_463_ = v___x_471_;
goto v___jp_462_;
}
v___jp_456_:
{
lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_458_ = lean_array_uget_borrowed(v___y_457_, v_mid_455_);
v___x_459_ = lean_array_uget_borrowed(v___y_457_, v_hi_427_);
v___x_460_ = l_Lean_Name_lt(v___x_458_, v___x_459_);
if (v___x_460_ == 0)
{
v___y_431_ = v___y_457_;
goto v___jp_430_;
}
else
{
lean_object* v___x_461_; 
v___x_461_ = lean_array_uswap(v___y_457_, v_mid_455_, v_hi_427_);
v___y_431_ = v___x_461_;
goto v___jp_430_;
}
}
v___jp_462_:
{
lean_object* v___x_464_; lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_464_ = lean_array_uget_borrowed(v___y_463_, v_hi_427_);
v___x_465_ = lean_array_uget_borrowed(v___y_463_, v_lo_426_);
v___x_466_ = l_Lean_Name_lt(v___x_464_, v___x_465_);
if (v___x_466_ == 0)
{
v___y_457_ = v___y_463_;
goto v___jp_456_;
}
else
{
lean_object* v___x_467_; 
v___x_467_ = lean_array_uswap(v___y_463_, v_lo_426_, v_hi_427_);
v___y_457_ = v___x_467_;
goto v___jp_456_;
}
}
}
}
v___jp_430_:
{
lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_432_ = lean_array_uget_borrowed(v___y_431_, v_k_429_);
v___x_433_ = lean_array_uget_borrowed(v___y_431_, v_hi_427_);
v___x_434_ = l_Lean_Name_lt(v___x_432_, v___x_433_);
if (v___x_434_ == 0)
{
size_t v___x_435_; size_t v___x_436_; 
v___x_435_ = ((size_t)1ULL);
v___x_436_ = lean_usize_add(v_k_429_, v___x_435_);
v_as_425_ = v___y_431_;
v_k_429_ = v___x_436_;
goto _start;
}
else
{
lean_object* v___x_438_; size_t v___x_439_; size_t v___x_440_; size_t v___x_441_; 
v___x_438_ = lean_array_uswap(v___y_431_, v_i_428_, v_k_429_);
v___x_439_ = ((size_t)1ULL);
v___x_440_ = lean_usize_add(v_i_428_, v___x_439_);
v___x_441_ = lean_usize_add(v_k_429_, v___x_439_);
v_as_425_ = v___x_438_;
v_i_428_ = v___x_440_;
v_k_429_ = v___x_441_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___redArg___boxed(lean_object* v_as_472_, lean_object* v_lo_473_, lean_object* v_hi_474_, lean_object* v_i_475_, lean_object* v_k_476_){
_start:
{
size_t v_lo_boxed_477_; size_t v_hi_boxed_478_; size_t v_i_boxed_479_; size_t v_k_boxed_480_; lean_object* v_res_481_; 
v_lo_boxed_477_ = lean_unbox_usize(v_lo_473_);
lean_dec(v_lo_473_);
v_hi_boxed_478_ = lean_unbox_usize(v_hi_474_);
lean_dec(v_hi_474_);
v_i_boxed_479_ = lean_unbox_usize(v_i_475_);
lean_dec(v_i_475_);
v_k_boxed_480_ = lean_unbox_usize(v_k_476_);
lean_dec(v_k_476_);
v_res_481_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___redArg(v_as_472_, v_lo_boxed_477_, v_hi_boxed_478_, v_i_boxed_479_, v_k_boxed_480_);
return v_res_481_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Elab_sortDeclLevelParams_spec__0(lean_object* v_a_482_, lean_object* v_x_483_){
_start:
{
if (!lean_is_scalar(v_x_483_))
{
lean_object* v_head_485_; lean_object* v_tail_486_; uint8_t v___x_487_; 
v_head_485_ = lean_ctor_get(v_x_483_, 0);
v_tail_486_ = lean_ctor_get(v_x_483_, 1);
v___x_487_ = lean_name_eq(v_a_482_, v_head_485_);
if (v___x_487_ == 0)
{
v_x_483_ = v_tail_486_;
goto _start;
}
else
{
return v___x_487_;
}
}
else
{
uint8_t v___x_484_; 
v___x_484_ = 0;
return v___x_484_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Elab_sortDeclLevelParams_spec__0___boxed(lean_object* v_a_489_, lean_object* v_x_490_){
_start:
{
uint8_t v_res_491_; lean_object* v_r_492_; 
v_res_491_ = l_List_elem___at___00Lean_Elab_sortDeclLevelParams_spec__0(v_a_489_, v_x_490_);
lean_dec(v_x_490_);
lean_dec(v_a_489_);
v_r_492_ = lean_box(v_res_491_);
return v_r_492_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_sortDeclLevelParams_spec__5(lean_object* v_allUserParams_493_, lean_object* v_as_494_, size_t v_i_495_, size_t v_stop_496_, lean_object* v_b_497_){
_start:
{
lean_object* v___y_499_; uint8_t v___x_503_; 
v___x_503_ = lean_usize_dec_eq(v_i_495_, v_stop_496_);
if (v___x_503_ == 0)
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = lean_array_uget_borrowed(v_as_494_, v_i_495_);
v___x_505_ = l_List_elem___at___00Lean_Elab_sortDeclLevelParams_spec__0(v___x_504_, v_allUserParams_493_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; 
lean_inc(v___x_504_);
v___x_506_ = lean_array_push(v_b_497_, v___x_504_);
v___y_499_ = v___x_506_;
goto v___jp_498_;
}
else
{
v___y_499_ = v_b_497_;
goto v___jp_498_;
}
}
else
{
return v_b_497_;
}
v___jp_498_:
{
size_t v___x_500_; size_t v___x_501_; 
v___x_500_ = ((size_t)1ULL);
v___x_501_ = lean_usize_add(v_i_495_, v___x_500_);
v_i_495_ = v___x_501_;
v_b_497_ = v___y_499_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_sortDeclLevelParams_spec__5___boxed(lean_object* v_allUserParams_507_, lean_object* v_as_508_, lean_object* v_i_509_, lean_object* v_stop_510_, lean_object* v_b_511_){
_start:
{
size_t v_i_boxed_512_; size_t v_stop_boxed_513_; lean_object* v_res_514_; 
v_i_boxed_512_ = lean_unbox_usize(v_i_509_);
lean_dec(v_i_509_);
v_stop_boxed_513_ = lean_unbox_usize(v_stop_510_);
lean_dec(v_stop_510_);
v_res_514_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_sortDeclLevelParams_spec__5(v_allUserParams_507_, v_as_508_, v_i_boxed_512_, v_stop_boxed_513_, v_b_511_);
lean_dec_ref(v_as_508_);
lean_dec(v_allUserParams_507_);
return v_res_514_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1_spec__1(lean_object* v_a_515_, lean_object* v_as_516_, size_t v_i_517_, size_t v_stop_518_){
_start:
{
uint8_t v___x_519_; 
v___x_519_ = lean_usize_dec_eq(v_i_517_, v_stop_518_);
if (v___x_519_ == 0)
{
lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_520_ = lean_array_uget_borrowed(v_as_516_, v_i_517_);
v___x_521_ = lean_name_eq(v_a_515_, v___x_520_);
if (v___x_521_ == 0)
{
size_t v___x_522_; size_t v___x_523_; 
v___x_522_ = ((size_t)1ULL);
v___x_523_ = lean_usize_add(v_i_517_, v___x_522_);
v_i_517_ = v___x_523_;
goto _start;
}
else
{
return v___x_521_;
}
}
else
{
uint8_t v___x_525_; 
v___x_525_ = 0;
return v___x_525_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1_spec__1___boxed(lean_object* v_a_526_, lean_object* v_as_527_, lean_object* v_i_528_, lean_object* v_stop_529_){
_start:
{
size_t v_i_boxed_530_; size_t v_stop_boxed_531_; uint8_t v_res_532_; lean_object* v_r_533_; 
v_i_boxed_530_ = lean_unbox_usize(v_i_528_);
lean_dec(v_i_528_);
v_stop_boxed_531_ = lean_unbox_usize(v_stop_529_);
lean_dec(v_stop_529_);
v_res_532_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1_spec__1(v_a_526_, v_as_527_, v_i_boxed_530_, v_stop_boxed_531_);
lean_dec_ref(v_as_527_);
lean_dec(v_a_526_);
v_r_533_ = lean_box(v_res_532_);
return v_r_533_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1(lean_object* v_as_534_, lean_object* v_a_535_){
_start:
{
lean_object* v___x_536_; lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_536_ = lean_unsigned_to_nat(0u);
v___x_537_ = lean_array_get_size(v_as_534_);
v___x_538_ = lean_nat_dec_lt(v___x_536_, v___x_537_);
if (v___x_538_ == 0)
{
return v___x_538_;
}
else
{
size_t v___x_539_; size_t v___x_540_; uint8_t v___x_541_; 
v___x_539_ = ((size_t)0ULL);
v___x_540_ = lean_usize_of_nat(v___x_537_);
v___x_541_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1_spec__1(v_a_535_, v_as_534_, v___x_539_, v___x_540_);
return v___x_541_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1___boxed(lean_object* v_as_542_, lean_object* v_a_543_){
_start:
{
uint8_t v_res_544_; lean_object* v_r_545_; 
v_res_544_ = l_Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1(v_as_542_, v_a_543_);
lean_dec(v_a_543_);
lean_dec_ref(v_as_542_);
v_r_545_ = lean_box(v_res_544_);
return v_r_545_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_sortDeclLevelParams_spec__3(lean_object* v_usedParams_546_, lean_object* v_x_547_, lean_object* v_x_548_){
_start:
{
if (!lean_is_scalar(v_x_548_))
{
lean_object* v_head_549_; lean_object* v_tail_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_560_; 
v_head_549_ = lean_ctor_get(v_x_548_, 0);
v_tail_550_ = lean_ctor_get(v_x_548_, 1);
v_isSharedCheck_560_ = !lean_is_exclusive(v_x_548_);
if (v_isSharedCheck_560_ == 0)
{
v___x_552_ = v_x_548_;
v_isShared_553_ = v_isSharedCheck_560_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_tail_550_);
lean_inc(v_head_549_);
lean_dec(v_x_548_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_560_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
uint8_t v___x_554_; 
v___x_554_ = l_Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1(v_usedParams_546_, v_head_549_);
if (v___x_554_ == 0)
{
lean_del_object(v___x_552_);
lean_dec(v_head_549_);
v_x_548_ = v_tail_550_;
goto _start;
}
else
{
lean_object* v___x_557_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v_x_547_);
v___x_557_ = v___x_552_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v_head_549_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v_x_547_);
v___x_557_ = v_reuseFailAlloc_559_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
v_x_547_ = v___x_557_;
v_x_548_ = v_tail_550_;
goto _start;
}
}
}
}
else
{
return v_x_547_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_sortDeclLevelParams_spec__3___boxed(lean_object* v_usedParams_561_, lean_object* v_x_562_, lean_object* v_x_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_List_foldl___at___00Lean_Elab_sortDeclLevelParams_spec__3(v_usedParams_561_, v_x_562_, v_x_563_);
lean_dec_ref(v_usedParams_561_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Elab_sortDeclLevelParams_spec__2(lean_object* v_usedParams_565_, lean_object* v_scopeParams_566_, lean_object* v_x_567_){
_start:
{
if (!lean_is_scalar(v_x_567_))
{
lean_object* v_head_569_; lean_object* v_tail_570_; uint8_t v___x_571_; 
v_head_569_ = lean_ctor_get(v_x_567_, 0);
v_tail_570_ = lean_ctor_get(v_x_567_, 1);
v___x_571_ = l_Array_contains___at___00Lean_Elab_sortDeclLevelParams_spec__1(v_usedParams_565_, v_head_569_);
if (v___x_571_ == 0)
{
uint8_t v___x_572_; 
v___x_572_ = l_List_elem___at___00Lean_Elab_sortDeclLevelParams_spec__0(v_head_569_, v_scopeParams_566_);
if (v___x_572_ == 0)
{
lean_object* v___x_573_; 
lean_inc(v_head_569_);
v___x_573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_573_, 0, v_head_569_);
return v___x_573_;
}
else
{
v_x_567_ = v_tail_570_;
goto _start;
}
}
else
{
v_x_567_ = v_tail_570_;
goto _start;
}
}
else
{
lean_object* v___x_568_; 
v___x_568_ = lean_box(0);
return v___x_568_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Elab_sortDeclLevelParams_spec__2___boxed(lean_object* v_usedParams_576_, lean_object* v_scopeParams_577_, lean_object* v_x_578_){
_start:
{
lean_object* v_res_579_; 
v_res_579_ = l_List_find_x3f___at___00Lean_Elab_sortDeclLevelParams_spec__2(v_usedParams_576_, v_scopeParams_577_, v_x_578_);
lean_dec(v_x_578_);
lean_dec(v_scopeParams_577_);
lean_dec_ref(v_usedParams_576_);
return v_res_579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_sortDeclLevelParams(lean_object* v_scopeParams_585_, lean_object* v_allUserParams_586_, lean_object* v_usedParams_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_List_find_x3f___at___00Lean_Elab_sortDeclLevelParams_spec__2(v_usedParams_587_, v_scopeParams_585_, v_allUserParams_586_);
if (!lean_is_scalar(v___x_588_))
{
lean_object* v_val_631_; lean_object* v___x_632_; uint8_t v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; uint8_t v_tag_638_; 
lean_dec(v_allUserParams_586_);
v_val_631_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_val_631_);
lean_dec_ref_known(v___x_588_, 1);
v___x_632_ = ((lean_object*)(l_Lean_Elab_sortDeclLevelParams___closed__2));
v___x_633_ = 1;
v___x_634_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_631_, v___x_633_);
v___x_635_ = lean_string_append(v___x_632_, v___x_634_);
lean_dec_ref(v___x_634_);
v___x_636_ = ((lean_object*)(l_Lean_Elab_sortDeclLevelParams___closed__3));
v___x_637_ = lean_string_append(v___x_635_, v___x_636_);
v_tag_638_ = 0;
struct lean_results_1 _res = {v___x_637_, v_tag_638_};
return _res;
}
else
{
lean_object* v___x_589_; lean_object* v_result_590_; lean_object* v___y_592_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_610_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___x_616_; lean_object* v___y_618_; lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
v___x_589_ = lean_box(0);
lean_inc(v_allUserParams_586_);
v_result_590_ = l_List_foldl___at___00Lean_Elab_sortDeclLevelParams_spec__3(v_usedParams_587_, v___x_589_, v_allUserParams_586_);
v___x_616_ = lean_unsigned_to_nat(0u);
v___x_625_ = lean_array_get_size(v_usedParams_587_);
v___x_626_ = ((lean_object*)(l_Lean_Elab_sortDeclLevelParams___closed__1));
v___x_627_ = lean_nat_dec_lt(v___x_616_, v___x_625_);
if (v___x_627_ == 0)
{
lean_dec(v_allUserParams_586_);
v___y_618_ = v___x_626_;
goto v___jp_617_;
}
else
{
size_t v___x_628_; size_t v___x_629_; lean_object* v___x_630_; 
v___x_628_ = ((size_t)0ULL);
v___x_629_ = lean_usize_of_nat(v___x_625_);
v___x_630_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_sortDeclLevelParams_spec__5(v_allUserParams_586_, v_usedParams_587_, v___x_628_, v___x_629_, v___x_626_);
lean_dec(v_allUserParams_586_);
v___y_618_ = v___x_630_;
goto v___jp_617_;
}
v___jp_591_:
{
lean_object* v___x_593_; lean_object* v___x_594_; uint8_t v_tag_595_; 
v___x_593_ = lean_array_to_list(v___y_592_);
v___x_594_ = l_List_appendTR___redArg(v_result_590_, v___x_593_);
v_tag_595_ = 1;
struct lean_results_1 _res = {v___x_594_, v_tag_595_};
return _res;
}
v___jp_596_:
{
size_t v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_602_ = lean_usize_of_nat(v___y_600_);
v___x_603_ = lean_usize_to_nat(v___x_602_);
v___x_604_ = lean_nat_dec_eq(v___x_603_, v___y_600_);
lean_dec(v___x_603_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; 
lean_inc_ref(v___y_598_);
v___x_605_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_598_, v___y_600_, v___y_599_, v___y_597_, v___y_601_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_601_);
lean_dec(v___y_600_);
v___y_592_ = v___x_605_;
goto v___jp_591_;
}
else
{
size_t v_lo_606_; size_t v_hi_607_; lean_object* v___x_608_; 
lean_dec(v___y_600_);
v_lo_606_ = lean_usize_of_nat(v___y_597_);
lean_dec(v___y_597_);
v_hi_607_ = lean_usize_of_nat(v___y_601_);
lean_dec(v___y_601_);
v___x_608_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___redArg(v___y_599_, v_lo_606_, v_hi_607_, v_lo_606_, v_lo_606_);
v___y_592_ = v___x_608_;
goto v___jp_591_;
}
}
v___jp_609_:
{
uint8_t v___x_615_; 
v___x_615_ = lean_nat_dec_le(v___y_614_, v___y_610_);
if (v___x_615_ == 0)
{
lean_dec(v___y_610_);
lean_inc(v___y_614_);
v___y_597_ = v___y_614_;
v___y_598_ = v___y_611_;
v___y_599_ = v___y_612_;
v___y_600_ = v___y_613_;
v___y_601_ = v___y_614_;
goto v___jp_596_;
}
else
{
v___y_597_ = v___y_614_;
v___y_598_ = v___y_611_;
v___y_599_ = v___y_612_;
v___y_600_ = v___y_613_;
v___y_601_ = v___y_610_;
goto v___jp_596_;
}
}
v___jp_617_:
{
lean_object* v___x_619_; uint8_t v___x_620_; 
v___x_619_ = lean_array_get_size(v___y_618_);
v___x_620_ = lean_nat_dec_eq(v___x_619_, v___x_616_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; uint8_t v___x_624_; 
v___x_621_ = ((lean_object*)(l_Lean_Elab_sortDeclLevelParams___closed__0));
v___x_622_ = lean_unsigned_to_nat(1u);
v___x_623_ = lean_nat_sub(v___x_619_, v___x_622_);
v___x_624_ = lean_nat_dec_le(v___x_616_, v___x_623_);
if (v___x_624_ == 0)
{
lean_inc(v___x_623_);
v___y_610_ = v___x_623_;
v___y_611_ = v___x_621_;
v___y_612_ = v___y_618_;
v___y_613_ = v___x_619_;
v___y_614_ = v___x_623_;
goto v___jp_609_;
}
else
{
v___y_610_ = v___x_623_;
v___y_611_ = v___x_621_;
v___y_612_ = v___y_618_;
v___y_613_ = v___x_619_;
v___y_614_ = v___x_616_;
goto v___jp_609_;
}
}
else
{
v___y_592_ = v___y_618_;
goto v___jp_591_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_sortDeclLevelParams___boxed(lean_object* v_scopeParams_639_, lean_object* v_allUserParams_640_, lean_object* v_usedParams_641_){
_start:
{
lean_object* v_res_642_; 
{
struct lean_results_1 _res = l_Lean_Elab_sortDeclLevelParams(v_scopeParams_639_, v_allUserParams_640_, v_usedParams_641_);
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
lean_dec_ref(v_usedParams_641_);
lean_dec(v_scopeParams_639_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4(lean_object* v_n_643_, lean_object* v_as_644_, size_t v_lo_645_, size_t v_hi_646_, size_t v_i_647_, size_t v_k_648_, lean_object* v_hli_649_, lean_object* v_hik_650_, lean_object* v_hkh_651_, lean_object* v_hhn_652_){
_start:
{
lean_object* v___x_653_; 
v___x_653_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___redArg(v_as_644_, v_lo_645_, v_hi_646_, v_i_647_, v_k_648_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4___boxed(lean_object* v_n_654_, lean_object* v_as_655_, lean_object* v_lo_656_, lean_object* v_hi_657_, lean_object* v_i_658_, lean_object* v_k_659_, lean_object* v_hli_660_, lean_object* v_hik_661_, lean_object* v_hkh_662_, lean_object* v_hhn_663_){
_start:
{
size_t v_lo_boxed_664_; size_t v_hi_boxed_665_; size_t v_i_boxed_666_; size_t v_k_boxed_667_; lean_object* v_res_668_; 
v_lo_boxed_664_ = lean_unbox_usize(v_lo_656_);
lean_dec(v_lo_656_);
v_hi_boxed_665_ = lean_unbox_usize(v_hi_657_);
lean_dec(v_hi_657_);
v_i_boxed_666_ = lean_unbox_usize(v_i_658_);
lean_dec(v_i_658_);
v_k_boxed_667_ = lean_unbox_usize(v_k_659_);
lean_dec(v_k_659_);
v_res_668_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_sortDeclLevelParams_spec__4(v_n_654_, v_as_655_, v_lo_boxed_664_, v_hi_boxed_665_, v_i_boxed_666_, v_k_boxed_667_, v_hli_660_, v_hik_661_, v_hkh_662_, v_hhn_663_);
lean_dec(v_n_654_);
return v_res_668_;
}
}
lean_object* runtime_initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Command(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_DeclUtil(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_DeclUtil(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* initialize_Lean_Parser_Command(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_DeclUtil(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DeclUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_DeclUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_DeclUtil(builtin);
}
#ifdef __cplusplus
}
#endif
