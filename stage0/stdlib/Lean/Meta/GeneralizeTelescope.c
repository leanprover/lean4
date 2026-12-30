// Lean compiler output
// Module: Lean.Meta.GeneralizeTelescope
// Imports: public import Lean.Meta.KAbstract public import Lean.Meta.Check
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_GeneralizeTelescope_updateTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_GeneralizeTelescope_updateTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "failed to create telescope generalizing "};
static const lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_generalizeTelescope_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_generalizeTelescope_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_generalizeTelescope___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_generalizeTelescope___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_generalizeTelescope___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTelescope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTelescope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_GeneralizeTelescope_updateTypes(lean_object* v_e_1_, lean_object* v_eNew_2_, lean_object* v_entries_3_, lean_object* v_i_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_10_ = lean_array_get_size(v_entries_3_);
v___x_11_ = lean_nat_dec_lt(v_i_4_, v___x_10_);
if (v___x_11_ == 0)
{
uint8_t v_tag_12_; 
lean_dec(v_i_4_);
lean_dec_ref(v_e_1_);
v_tag_12_ = 0;
struct lean_results_1 _res = {v_entries_3_, v_tag_12_};
return _res;
}
else
{
lean_object* v_entry_13_; lean_object* v_expr_14_; lean_object* v_type_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_37_; 
v_entry_13_ = lean_array_fget(v_entries_3_, v_i_4_);
v_expr_14_ = lean_ctor_get(v_entry_13_, 0);
v_type_15_ = lean_ctor_get(v_entry_13_, 1);
v_isSharedCheck_37_ = !lean_is_exclusive(v_entry_13_);
if (v_isSharedCheck_37_ == 0)
{
v___x_17_ = v_entry_13_;
v_isShared_18_ = v_isSharedCheck_37_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_type_15_);
lean_inc(v_expr_14_);
lean_dec(v_entry_13_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_37_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_19_; lean_object* v___y_20_; uint8_t v___y_21_; 
v___x_19_ = lean_box(0);
lean_inc_ref(v_e_1_);
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v_type_15_, v_e_1_, v___x_19_, v_a_5_, v_a_6_, v_a_7_, v_a_8_);
v___y_20_ = _res.v0;
v___y_21_ = _res.v1;
}
if (v___y_21_ == 0)
{
uint8_t v___x_22_; 
v___x_22_ = l_Lean_Expr_hasLooseBVars(v___y_20_);
if (v___x_22_ == 0)
{
lean_object* v___x_23_; lean_object* v___x_24_; 
lean_dec(v___y_20_);
lean_del_object(v___x_17_);
lean_dec_ref(v_expr_14_);
v___x_23_ = lean_unsigned_to_nat(1u);
v___x_24_ = lean_nat_add(v_i_4_, v___x_23_);
lean_dec(v_i_4_);
v_i_4_ = v___x_24_;
goto _start;
}
else
{
lean_object* v___x_27_; lean_object* v___x_29_; 
v___x_27_ = lean_expr_instantiate1(v___y_20_, v_eNew_2_);
lean_dec(v___y_20_);
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 1, v___x_27_);
v___x_29_ = v___x_17_;
goto v_reusejp_28_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v_expr_14_);
lean_ctor_set(v_reuseFailAlloc_35_, 1, v___x_27_);
v___x_29_ = v_reuseFailAlloc_35_;
goto v_reusejp_28_;
}
v_reusejp_28_:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
lean_ctor_set_uint8(v___x_29_, sizeof(void*)*2, v___x_11_);
v___x_30_ = lean_array_fset(v_entries_3_, v_i_4_, v___x_29_);
v___x_31_ = lean_unsigned_to_nat(1u);
v___x_32_ = lean_nat_add(v_i_4_, v___x_31_);
lean_dec(v_i_4_);
v_entries_3_ = v___x_30_;
v_i_4_ = v___x_32_;
goto _start;
}
}
}
else
{
uint8_t v_tag_36_; 
lean_del_object(v___x_17_);
lean_dec_ref(v_expr_14_);
lean_dec(v_i_4_);
lean_dec_ref(v_entries_3_);
lean_dec_ref(v_e_1_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___y_20_, v_tag_36_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_GeneralizeTelescope_updateTypes___boxed(lean_object* v_e_38_, lean_object* v_eNew_39_, lean_object* v_entries_40_, lean_object* v_i_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_){
_start:
{
lean_object* v_res_47_; 
{
struct lean_results_1 _res = l_Lean_Meta_GeneralizeTelescope_updateTypes(v_e_38_, v_eNew_39_, v_entries_40_, v_i_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_);
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
lean_dec(v_a_43_);
lean_dec_ref(v_a_42_);
lean_dec_ref(v_eNew_39_);
return v_res_47_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3_spec__4(lean_object* v_msgData_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v___x_54_; lean_object* v_env_55_; uint8_t v___x_56_; lean_object* v_env_57_; lean_object* v___x_58_; lean_object* v_toCold_59_; lean_object* v_mctx_60_; lean_object* v_lctx_61_; lean_object* v_options_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v_tag_65_; 
v___x_54_ = lean_st_ref_get(v___y_52_);
v_env_55_ = lean_ctor_get(v___x_54_, 0);
lean_inc_ref(v_env_55_);
lean_dec(v___x_54_);
v___x_56_ = 0;
v_env_57_ = l_Lean_Environment_setRecordingDeps(v_env_55_, v___x_56_);
v___x_58_ = lean_st_ref_get(v___y_50_);
v_toCold_59_ = lean_ctor_get(v___y_51_, 0);
v_mctx_60_ = lean_ctor_get(v___x_58_, 0);
lean_inc_ref(v_mctx_60_);
lean_dec(v___x_58_);
v_lctx_61_ = lean_ctor_get(v___y_49_, 2);
v_options_62_ = lean_ctor_get(v_toCold_59_, 2);
lean_inc_ref(v_options_62_);
lean_inc_ref(v_lctx_61_);
v___x_63_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_63_, 0, v_env_57_);
lean_ctor_set(v___x_63_, 1, v_mctx_60_);
lean_ctor_set(v___x_63_, 2, v_lctx_61_);
lean_ctor_set(v___x_63_, 3, v_options_62_);
v___x_64_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v_msgData_48_);
v_tag_65_ = 0;
struct lean_results_1 _res = {v___x_64_, v_tag_65_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3_spec__4___boxed(lean_object* v_msgData_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3_spec__4(v_msgData_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
return v_res_72_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___redArg(lean_object* v_msg_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_){
_start:
{
lean_object* v_ref_79_; lean_object* v___y_80_; uint8_t v___y_81_; lean_object* v___x_82_; uint8_t v_tag_83_; 
v_ref_79_ = lean_ctor_get(v___y_76_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3_spec__4(v_msg_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_);
v___y_80_ = _res.v0;
v___y_81_ = _res.v1;
}
lean_inc(v_ref_79_);
v___x_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_82_, 0, v_ref_79_);
lean_ctor_set(v___x_82_, 1, v___y_80_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v___x_82_, v_tag_83_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___redArg___boxed(lean_object* v_msg_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___redArg(v_msg_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg___lam__0(lean_object* v_k_91_, lean_object* v_b_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v___x_98_; 
lean_inc(v___y_96_);
lean_inc_ref(v___y_95_);
lean_inc(v___y_94_);
lean_inc_ref(v___y_93_);
v___x_98_ = lean_apply_6(v_k_91_, v_b_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_98_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_98_);
lean_dec_ref(v___x_98_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_99_, lean_object* v_b_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
lean_object* v_res_106_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg___lam__0(v_k_99_, v_b_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_);
v_res_106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_106_, 0, _res.v0);
}
lean_dec(v___y_104_);
lean_dec_ref(v___y_103_);
lean_dec(v___y_102_);
lean_dec_ref(v___y_101_);
return v_res_106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg(lean_object* v_name_107_, uint8_t v_bi_108_, lean_object* v_type_109_, lean_object* v_k_110_, uint8_t v_kind_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v___f_117_; lean_object* v___y_118_; uint8_t v___y_119_; 
v___f_117_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_117_, 0, v_k_110_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_107_, v_bi_108_, v_type_109_, v___f_117_, v_kind_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
v___y_118_ = _res.v0;
v___y_119_ = _res.v1;
}
if (v___y_119_ == 0)
{
uint8_t v_tag_120_; 
v_tag_120_ = 0;
struct lean_results_1 _res = {v___y_118_, v_tag_120_};
return _res;
}
else
{
uint8_t v_tag_121_; 
v_tag_121_ = 1;
struct lean_results_1 _res = {v___y_118_, v_tag_121_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg___boxed(lean_object* v_name_122_, lean_object* v_bi_123_, lean_object* v_type_124_, lean_object* v_k_125_, lean_object* v_kind_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
uint8_t v_bi_boxed_132_; uint8_t v_kind_boxed_133_; lean_object* v_res_134_; 
v_bi_boxed_132_ = lean_unbox(v_bi_123_);
v_kind_boxed_133_ = lean_unbox(v_kind_126_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg(v_name_122_, v_bi_boxed_132_, v_type_124_, v_k_125_, v_kind_boxed_133_, v___y_127_, v___y_128_, v___y_129_, v___y_130_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___redArg(lean_object* v_name_135_, lean_object* v_type_136_, lean_object* v_k_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
uint8_t v___x_143_; uint8_t v___x_144_; 
v___x_143_ = 0;
v___x_144_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg(v_name_135_, v___x_143_, v_type_136_, v_k_137_, v___x_144_, v___y_138_, v___y_139_, v___y_140_, v___y_141_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___redArg___boxed(lean_object* v_name_147_, lean_object* v_type_148_, lean_object* v_k_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___redArg(v_name_147_, v_type_148_, v_k_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__2(lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
if (!lean_is_scalar(v_a_156_))
{
lean_object* v_head_159_; lean_object* v_tail_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_169_; 
v_head_159_ = lean_ctor_get(v_a_156_, 0);
v_tail_160_ = lean_ctor_get(v_a_156_, 1);
v_isSharedCheck_169_ = !lean_is_exclusive(v_a_156_);
if (v_isSharedCheck_169_ == 0)
{
v___x_162_ = v_a_156_;
v_isShared_163_ = v_isSharedCheck_169_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_tail_160_);
lean_inc(v_head_159_);
lean_dec(v_a_156_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_169_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_164_; lean_object* v___x_166_; 
v___x_164_ = l_Lean_MessageData_ofExpr(v_head_159_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 1, v_a_157_);
lean_ctor_set(v___x_162_, 0, v___x_164_);
v___x_166_ = v___x_162_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_a_157_);
v___x_166_ = v_reuseFailAlloc_168_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
v_a_156_ = v_tail_160_;
v_a_157_ = v___x_166_;
goto _start;
}
}
}
else
{
lean_object* v___x_158_; 
v___x_158_ = l_List_reverse___redArg(v_a_157_);
return v___x_158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__1(size_t v_sz_170_, size_t v_i_171_, lean_object* v_bs_172_){
_start:
{
uint8_t v___x_173_; 
v___x_173_ = lean_usize_dec_lt(v_i_171_, v_sz_170_);
if (v___x_173_ == 0)
{
return v_bs_172_;
}
else
{
lean_object* v_v_174_; lean_object* v_expr_175_; lean_object* v___x_176_; lean_object* v_bs_x27_177_; size_t v___x_178_; size_t v___x_179_; lean_object* v___x_180_; 
v_v_174_ = lean_array_uget_borrowed(v_bs_172_, v_i_171_);
v_expr_175_ = lean_ctor_get(v_v_174_, 0);
lean_inc_ref(v_expr_175_);
v___x_176_ = lean_unsigned_to_nat(0u);
v_bs_x27_177_ = lean_array_uset(v_bs_172_, v_i_171_, v___x_176_);
v___x_178_ = ((size_t)1ULL);
v___x_179_ = lean_usize_add(v_i_171_, v___x_178_);
v___x_180_ = lean_array_uset(v_bs_x27_177_, v_i_171_, v_expr_175_);
v_i_171_ = v___x_179_;
v_bs_172_ = v___x_180_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__1___boxed(lean_object* v_sz_182_, lean_object* v_i_183_, lean_object* v_bs_184_){
_start:
{
size_t v_sz_boxed_185_; size_t v_i_boxed_186_; lean_object* v_res_187_; 
v_sz_boxed_185_ = lean_unbox_usize(v_sz_182_);
lean_dec(v_sz_182_);
v_i_boxed_186_ = lean_unbox_usize(v_i_183_);
lean_dec(v_i_183_);
v_res_187_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__1(v_sz_boxed_185_, v_i_boxed_186_, v_bs_184_);
return v_res_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___lam__0___boxed(lean_object* v_i_188_, lean_object* v_e_189_, lean_object* v_entries_190_, lean_object* v_fvars_191_, lean_object* v_k_192_, lean_object* v_x_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___lam__0(v_i_188_, v_e_189_, v_entries_190_, v_fvars_191_, v_k_192_, v_x_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v___y_197_);
lean_dec_ref(v___y_196_);
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec(v_i_188_);
return v_res_199_;
}
}
static lean_object* _init_l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__3(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = ((lean_object*)(l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__2));
v___x_205_ = l_Lean_stringToMessageData(v___x_204_);
return v___x_205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg(lean_object* v_k_206_, lean_object* v_entries_207_, lean_object* v_i_208_, lean_object* v_fvars_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_baseUserName_216_; lean_object* v_e_217_; lean_object* v_type_218_; lean_object* v___y_219_; lean_object* v___y_220_; lean_object* v___y_221_; lean_object* v___y_222_; lean_object* v___y_230_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v___y_233_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_237_ = lean_array_get_size(v_entries_207_);
v___x_238_ = lean_nat_dec_lt(v_i_208_, v___x_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; 
lean_dec(v_i_208_);
lean_dec_ref(v_entries_207_);
lean_inc(v_a_213_);
lean_inc_ref(v_a_212_);
lean_inc(v_a_211_);
lean_inc_ref(v_a_210_);
v___x_239_ = lean_apply_6(v_k_206_, v_fvars_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_239_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_239_);
lean_dec_ref(v___x_239_);
return _res;
}
else
{
lean_object* v___x_240_; lean_object* v_expr_241_; lean_object* v_type_242_; uint8_t v_modified_243_; lean_object* v___y_245_; lean_object* v___y_246_; lean_object* v___y_247_; lean_object* v___y_248_; 
v___x_240_ = lean_array_fget_borrowed(v_entries_207_, v_i_208_);
v_expr_241_ = lean_ctor_get(v___x_240_, 0);
v_type_242_ = lean_ctor_get(v___x_240_, 1);
v_modified_243_ = lean_ctor_get_uint8(v___x_240_, sizeof(void*)*2);
if (lean_ptr_tag(v_expr_241_) == 1)
{
if (v_modified_243_ == 0)
{
lean_object* v_fvarId_265_; lean_object* v___y_266_; uint8_t v___y_267_; 
v_fvarId_265_ = lean_ctor_get(v_expr_241_, 0);
lean_inc(v_fvarId_265_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_265_, v_a_210_, v_a_212_, v_a_213_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
if (lean_obj_tag(v___y_266_) == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
lean_dec_ref_known(v___y_266_, 4);
v___x_268_ = lean_unsigned_to_nat(1u);
v___x_269_ = lean_nat_add(v_i_208_, v___x_268_);
lean_dec(v_i_208_);
lean_inc_ref(v_expr_241_);
v___x_270_ = lean_array_push(v_fvars_209_, v_expr_241_);
v_i_208_ = v___x_269_;
v_fvars_209_ = v___x_270_;
goto _start;
}
else
{
lean_object* v___x_273_; 
v___x_273_ = l_Lean_LocalDecl_userName(v___y_266_);
lean_dec_ref_known(v___y_266_, 5);
lean_inc_ref(v_type_242_);
lean_inc_ref(v_expr_241_);
v_baseUserName_216_ = v___x_273_;
v_e_217_ = v_expr_241_;
v_type_218_ = v_type_242_;
v___y_219_ = v_a_210_;
v___y_220_ = v_a_211_;
v___y_221_ = v_a_212_;
v___y_222_ = v_a_213_;
goto v___jp_215_;
}
}
else
{
uint8_t v_tag_274_; 
lean_dec_ref(v_fvars_209_);
lean_dec(v_i_208_);
lean_dec_ref(v_entries_207_);
lean_dec_ref(v_k_206_);
v_tag_274_ = 1;
struct lean_results_1 _res = {v___y_266_, v_tag_274_};
return _res;
}
}
else
{
v___y_245_ = v_a_210_;
v___y_246_ = v_a_211_;
v___y_247_ = v_a_212_;
v___y_248_ = v_a_213_;
goto v___jp_244_;
}
}
else
{
v___y_245_ = v_a_210_;
v___y_246_ = v_a_211_;
v___y_247_ = v_a_212_;
v___y_248_ = v_a_213_;
goto v___jp_244_;
}
v___jp_244_:
{
if (v_modified_243_ == 0)
{
lean_inc_ref(v_expr_241_);
lean_inc_ref(v_type_242_);
v___y_230_ = v_type_242_;
v___y_231_ = v_expr_241_;
v___y_232_ = v___y_245_;
v___y_233_ = v___y_246_;
v___y_234_ = v___y_247_;
v___y_235_ = v___y_248_;
goto v___jp_229_;
}
else
{
lean_object* v___y_249_; uint8_t v___y_250_; 
lean_inc_ref(v_type_242_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v_type_242_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
uint8_t v___x_251_; 
v___x_251_ = lean_unbox(v___y_249_);
lean_dec(v___y_249_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; size_t v_sz_253_; size_t v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___y_261_; uint8_t v___y_262_; 
v___x_252_ = lean_obj_once(&l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__3, &l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__3_once, _init_l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__3);
v_sz_253_ = lean_array_size(v_entries_207_);
v___x_254_ = ((size_t)0ULL);
lean_inc_ref(v_entries_207_);
v___x_255_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__1(v_sz_253_, v___x_254_, v_entries_207_);
v___x_256_ = lean_array_to_list(v___x_255_);
v___x_257_ = lean_box(0);
v___x_258_ = l_List_mapTR_loop___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__2(v___x_256_, v___x_257_);
v___x_259_ = l_Lean_MessageData_ofList(v___x_258_);
v___x_260_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_252_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___redArg(v___x_260_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
lean_dec(v___y_261_);
lean_inc_ref(v_expr_241_);
lean_inc_ref(v_type_242_);
v___y_230_ = v_type_242_;
v___y_231_ = v_expr_241_;
v___y_232_ = v___y_245_;
v___y_233_ = v___y_246_;
v___y_234_ = v___y_247_;
v___y_235_ = v___y_248_;
goto v___jp_229_;
}
else
{
uint8_t v_tag_263_; 
lean_dec_ref(v_fvars_209_);
lean_dec(v_i_208_);
lean_dec_ref(v_entries_207_);
lean_dec_ref(v_k_206_);
v_tag_263_ = 1;
struct lean_results_1 _res = {v___y_261_, v_tag_263_};
return _res;
}
}
else
{
lean_inc_ref(v_expr_241_);
lean_inc_ref(v_type_242_);
v___y_230_ = v_type_242_;
v___y_231_ = v_expr_241_;
v___y_232_ = v___y_245_;
v___y_233_ = v___y_246_;
v___y_234_ = v___y_247_;
v___y_235_ = v___y_248_;
goto v___jp_229_;
}
}
else
{
uint8_t v_tag_264_; 
lean_dec_ref(v_fvars_209_);
lean_dec(v_i_208_);
lean_dec_ref(v_entries_207_);
lean_dec_ref(v_k_206_);
v_tag_264_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_264_};
return _res;
}
}
}
}
v___jp_215_:
{
lean_object* v___f_223_; lean_object* v___y_224_; uint8_t v___y_225_; 
v___f_223_ = lean_alloc_closure((void*)(l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_223_, 0, v_i_208_);
lean_closure_set(v___f_223_, 1, v_e_217_);
lean_closure_set(v___f_223_, 2, v_entries_207_);
lean_closure_set(v___f_223_, 3, v_fvars_209_);
lean_closure_set(v___f_223_, 4, v_k_206_);
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v_baseUserName_216_, v___y_221_, v___y_222_);
v___y_224_ = _res.v0;
v___y_225_ = _res.v1;
}
if (v___y_225_ == 0)
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___redArg(v___y_224_, v_type_218_, v___f_223_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
}
else
{
uint8_t v_tag_228_; 
lean_dec_ref(v___f_223_);
lean_dec_ref(v_type_218_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___y_224_, v_tag_228_};
return _res;
}
}
v___jp_229_:
{
lean_object* v___x_236_; 
v___x_236_ = ((lean_object*)(l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___closed__1));
v_baseUserName_216_ = v___x_236_;
v_e_217_ = v___y_231_;
v_type_218_ = v___y_230_;
v___y_219_ = v___y_232_;
v___y_220_ = v___y_233_;
v___y_221_ = v___y_234_;
v___y_222_ = v___y_235_;
goto v___jp_215_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___lam__0(lean_object* v_i_275_, lean_object* v_e_276_, lean_object* v_entries_277_, lean_object* v_fvars_278_, lean_object* v_k_279_, lean_object* v_x_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___y_288_; uint8_t v___y_289_; 
v___x_286_ = lean_unsigned_to_nat(1u);
v___x_287_ = lean_nat_add(v_i_275_, v___x_286_);
lean_inc(v___x_287_);
{
struct lean_results_1 _res = l_Lean_Meta_GeneralizeTelescope_updateTypes(v_e_276_, v_x_280_, v_entries_277_, v___x_287_, v___y_281_, v___y_282_, v___y_283_, v___y_284_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
if (v___y_289_ == 0)
{
lean_object* v___x_290_; 
v___x_290_ = lean_array_push(v_fvars_278_, v_x_280_);
return l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg(v_k_279_, v___y_288_, v___x_287_, v___x_290_, v___y_281_, v___y_282_, v___y_283_, v___y_284_);
}
else
{
uint8_t v_tag_293_; 
lean_dec(v___x_287_);
lean_dec_ref(v_x_280_);
lean_dec_ref(v_k_279_);
lean_dec_ref(v_fvars_278_);
v_tag_293_ = 1;
struct lean_results_1 _res = {v___y_288_, v_tag_293_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg___boxed(lean_object* v_k_294_, lean_object* v_entries_295_, lean_object* v_i_296_, lean_object* v_fvars_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg(v_k_294_, v_entries_295_, v_i_296_, v_fvars_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v_a_301_);
lean_dec_ref(v_a_300_);
lean_dec(v_a_299_);
lean_dec_ref(v_a_298_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux(lean_object* v_00_u03b1_304_, lean_object* v_k_305_, lean_object* v_entries_306_, lean_object* v_i_307_, lean_object* v_fvars_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_){
_start:
{
return l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg(v_k_305_, v_entries_306_, v_i_307_, v_fvars_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___boxed(lean_object* v_00_u03b1_316_, lean_object* v_k_317_, lean_object* v_entries_318_, lean_object* v_i_319_, lean_object* v_fvars_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux(v_00_u03b1_316_, v_k_317_, v_entries_318_, v_i_319_, v_fvars_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0(lean_object* v_00_u03b1_327_, lean_object* v_name_328_, uint8_t v_bi_329_, lean_object* v_type_330_, lean_object* v_k_331_, uint8_t v_kind_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___redArg(v_name_328_, v_bi_329_, v_type_330_, v_k_331_, v_kind_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_340_, lean_object* v_name_341_, lean_object* v_bi_342_, lean_object* v_type_343_, lean_object* v_k_344_, lean_object* v_kind_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
uint8_t v_bi_boxed_351_; uint8_t v_kind_boxed_352_; lean_object* v_res_353_; 
v_bi_boxed_351_ = lean_unbox(v_bi_342_);
v_kind_boxed_352_ = lean_unbox(v_kind_345_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0_spec__0(v_00_u03b1_340_, v_name_341_, v_bi_boxed_351_, v_type_343_, v_k_344_, v_kind_boxed_352_, v___y_346_, v___y_347_, v___y_348_, v___y_349_);
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
lean_dec(v___y_349_);
lean_dec_ref(v___y_348_);
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
return v_res_353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0(lean_object* v_00_u03b1_354_, lean_object* v_name_355_, lean_object* v_type_356_, lean_object* v_k_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___redArg(v_name_355_, v_type_356_, v_k_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0___boxed(lean_object* v_00_u03b1_365_, lean_object* v_name_366_, lean_object* v_type_367_, lean_object* v_k_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_){
_start:
{
lean_object* v_res_374_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__0(v_00_u03b1_365_, v_name_366_, v_type_367_, v_k_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v___y_372_);
lean_dec_ref(v___y_371_);
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
return v_res_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3(lean_object* v_00_u03b1_375_, lean_object* v_msg_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___redArg(v_msg_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3___boxed(lean_object* v_00_u03b1_384_, lean_object* v_msg_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v_res_391_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux_spec__3(v_00_u03b1_384_, v_msg_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_);
v_res_391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_391_, 0, _res.v0);
}
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
return v_res_391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___redArg(lean_object* v_e_392_, lean_object* v___y_393_){
_start:
{
uint8_t v___x_395_; 
v___x_395_ = l_Lean_Expr_hasMVar(v_e_392_);
if (v___x_395_ == 0)
{
uint8_t v_tag_396_; 
v_tag_396_ = 0;
struct lean_results_1 _res = {v_e_392_, v_tag_396_};
return _res;
}
else
{
lean_object* v___x_397_; lean_object* v_mctx_398_; lean_object* v___x_399_; lean_object* v_fst_400_; lean_object* v_snd_401_; lean_object* v___x_402_; lean_object* v_cache_403_; lean_object* v_zetaDeltaFVarIds_404_; lean_object* v_postponed_405_; lean_object* v_diag_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_415_; 
v___x_397_ = lean_st_ref_get(v___y_393_);
v_mctx_398_ = lean_ctor_get(v___x_397_, 0);
lean_inc_ref(v_mctx_398_);
lean_dec(v___x_397_);
v___x_399_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_392_, v_mctx_398_);
v_fst_400_ = lean_ctor_get(v___x_399_, 0);
lean_inc(v_fst_400_);
v_snd_401_ = lean_ctor_get(v___x_399_, 1);
lean_inc(v_snd_401_);
lean_dec_ref(v___x_399_);
v___x_402_ = lean_st_ref_take(v___y_393_);
v_cache_403_ = lean_ctor_get(v___x_402_, 1);
v_zetaDeltaFVarIds_404_ = lean_ctor_get(v___x_402_, 2);
v_postponed_405_ = lean_ctor_get(v___x_402_, 3);
v_diag_406_ = lean_ctor_get(v___x_402_, 4);
v_isSharedCheck_415_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_415_ == 0)
{
lean_object* v_unused_416_; 
v_unused_416_ = lean_ctor_get(v___x_402_, 0);
lean_dec(v_unused_416_);
v___x_408_ = v___x_402_;
v_isShared_409_ = v_isSharedCheck_415_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_diag_406_);
lean_inc(v_postponed_405_);
lean_inc(v_zetaDeltaFVarIds_404_);
lean_inc(v_cache_403_);
lean_dec(v___x_402_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_415_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v___x_411_; 
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 0, v_snd_401_);
v___x_411_ = v___x_408_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v_snd_401_);
lean_ctor_set(v_reuseFailAlloc_414_, 1, v_cache_403_);
lean_ctor_set(v_reuseFailAlloc_414_, 2, v_zetaDeltaFVarIds_404_);
lean_ctor_set(v_reuseFailAlloc_414_, 3, v_postponed_405_);
lean_ctor_set(v_reuseFailAlloc_414_, 4, v_diag_406_);
v___x_411_ = v_reuseFailAlloc_414_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
lean_object* v___x_412_; uint8_t v_tag_413_; 
v___x_412_ = lean_st_ref_put(v___y_393_, v___x_411_);
v_tag_413_ = 0;
struct lean_results_1 _res = {v_fst_400_, v_tag_413_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___redArg___boxed(lean_object* v_e_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v_res_420_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___redArg(v_e_417_, v___y_418_);
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
lean_dec(v___y_418_);
return v_res_420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0(lean_object* v_e_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___redArg(v_e_421_, v___y_423_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___boxed(lean_object* v_e_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0(v_e_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_generalizeTelescope_spec__1(size_t v_sz_436_, size_t v_i_437_, lean_object* v_bs_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_){
_start:
{
uint8_t v___x_444_; 
v___x_444_ = lean_usize_dec_lt(v_i_437_, v_sz_436_);
if (v___x_444_ == 0)
{
uint8_t v_tag_445_; 
v_tag_445_ = 0;
struct lean_results_1 _res = {v_bs_438_, v_tag_445_};
return _res;
}
else
{
lean_object* v_v_446_; lean_object* v___x_447_; lean_object* v_bs_x27_448_; lean_object* v___x_449_; 
v_v_446_ = lean_array_uget(v_bs_438_, v_i_437_);
v___x_447_ = lean_unsigned_to_nat(0u);
v_bs_x27_448_ = lean_array_uset(v_bs_438_, v_i_437_, v___x_447_);
lean_inc(v_v_446_);
v___x_449_ = lean_infer_type(v_v_446_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
if (lean_ptr_tag(v___x_449_) == 0)
{
lean_object* v_a_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
v_a_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_449_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_generalizeTelescope_spec__0___redArg(v_a_450_, v___y_440_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
uint8_t v___x_453_; lean_object* v___x_454_; size_t v___x_455_; size_t v___x_456_; lean_object* v___x_457_; 
v___x_453_ = 0;
v___x_454_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_454_, 0, v_v_446_);
lean_ctor_set(v___x_454_, 1, v___y_451_);
lean_ctor_set_uint8(v___x_454_, sizeof(void*)*2, v___x_453_);
v___x_455_ = ((size_t)1ULL);
v___x_456_ = lean_usize_add(v_i_437_, v___x_455_);
v___x_457_ = lean_array_uset(v_bs_x27_448_, v_i_437_, v___x_454_);
v_i_437_ = v___x_456_;
v_bs_438_ = v___x_457_;
goto _start;
}
else
{
uint8_t v_tag_460_; 
lean_dec_ref(v_bs_x27_448_);
lean_dec(v_v_446_);
v_tag_460_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_460_};
return _res;
}
}
else
{
lean_object* v_a_461_; uint8_t v_tag_462_; 
lean_dec_ref(v_bs_x27_448_);
lean_dec(v_v_446_);
v_a_461_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_461_);
lean_dec_ref_known(v___x_449_, 1);
v_tag_462_ = 1;
struct lean_results_1 _res = {v_a_461_, v_tag_462_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_generalizeTelescope_spec__1___boxed(lean_object* v_sz_463_, lean_object* v_i_464_, lean_object* v_bs_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
size_t v_sz_boxed_471_; size_t v_i_boxed_472_; lean_object* v_res_473_; 
v_sz_boxed_471_ = lean_unbox_usize(v_sz_463_);
lean_dec(v_sz_463_);
v_i_boxed_472_ = lean_unbox_usize(v_i_464_);
lean_dec(v_i_464_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_generalizeTelescope_spec__1(v_sz_boxed_471_, v_i_boxed_472_, v_bs_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_);
v_res_473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_473_, 0, _res.v0);
}
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
return v_res_473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTelescope___redArg(lean_object* v_es_476_, lean_object* v_k_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
size_t v_sz_483_; size_t v___x_484_; lean_object* v___y_485_; uint8_t v___y_486_; 
v_sz_483_ = lean_array_size(v_es_476_);
v___x_484_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_generalizeTelescope_spec__1(v_sz_483_, v___x_484_, v_es_476_, v_a_478_, v_a_479_, v_a_480_, v_a_481_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
if (v___y_486_ == 0)
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = lean_unsigned_to_nat(0u);
v___x_488_ = ((lean_object*)(l_Lean_Meta_generalizeTelescope___redArg___closed__0));
return l_Lean_Meta_GeneralizeTelescope_generalizeTelescopeAux___redArg(v_k_477_, v___y_485_, v___x_487_, v___x_488_, v_a_478_, v_a_479_, v_a_480_, v_a_481_);
}
else
{
uint8_t v_tag_491_; 
lean_dec_ref(v_k_477_);
v_tag_491_ = 1;
struct lean_results_1 _res = {v___y_485_, v_tag_491_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTelescope___redArg___boxed(lean_object* v_es_492_, lean_object* v_k_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
lean_object* v_res_499_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeTelescope___redArg(v_es_492_, v_k_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
v_res_499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_499_, 0, _res.v0);
}
lean_dec(v_a_497_);
lean_dec_ref(v_a_496_);
lean_dec(v_a_495_);
lean_dec_ref(v_a_494_);
return v_res_499_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTelescope(lean_object* v_00_u03b1_500_, lean_object* v_es_501_, lean_object* v_k_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_){
_start:
{
return l_Lean_Meta_generalizeTelescope___redArg(v_es_501_, v_k_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTelescope___boxed(lean_object* v_00_u03b1_510_, lean_object* v_es_511_, lean_object* v_k_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_){
_start:
{
lean_object* v_res_518_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeTelescope(v_00_u03b1_510_, v_es_511_, v_k_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
v_res_518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_518_, 0, _res.v0);
}
lean_dec(v_a_516_);
lean_dec_ref(v_a_515_);
lean_dec(v_a_514_);
lean_dec_ref(v_a_513_);
return v_res_518_;
}
}
lean_object* runtime_initialize_Lean_Meta_KAbstract(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Check(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_GeneralizeTelescope(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_KAbstract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_GeneralizeTelescope(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_KAbstract(uint8_t builtin);
lean_object* initialize_Lean_Meta_Check(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_GeneralizeTelescope(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_KAbstract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_GeneralizeTelescope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_GeneralizeTelescope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_GeneralizeTelescope(builtin);
}
#ifdef __cplusplus
}
#endif
