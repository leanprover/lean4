// Lean compiler output
// Module: Lean.Meta.Sym.IsClass
// Imports: public import Lean.Meta.Sym.SymM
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
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f___boxed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isClass_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead(lean_object* v_x_1_){
_start:
{
switch(lean_ptr_tag(v_x_1_))
{
case 8:
{
lean_object* v_body_2_; 
v_body_2_ = lean_ctor_get(v_x_1_, 3);
v_x_1_ = v_body_2_;
goto _start;
}
case 7:
{
lean_object* v_body_4_; 
v_body_4_ = lean_ctor_get(v_x_1_, 2);
v_x_1_ = v_body_4_;
goto _start;
}
case 10:
{
lean_object* v_expr_6_; 
v_expr_6_ = lean_ctor_get(v_x_1_, 1);
v_x_1_ = v_expr_6_;
goto _start;
}
case 5:
{
lean_object* v_fn_8_; 
v_fn_8_ = lean_ctor_get(v_x_1_, 0);
v_x_1_ = v_fn_8_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_1_);
return v_x_1_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead___boxed(lean_object* v_x_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead(v_x_10_);
lean_dec_ref(v_x_10_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f(lean_object* v_env_12_, lean_object* v_head_13_){
_start:
{
if (lean_ptr_tag(v_head_13_) == 4)
{
lean_object* v_declName_14_; uint8_t v___x_15_; 
v_declName_14_ = lean_ctor_get(v_head_13_, 0);
v___x_15_ = l_Lean_isClass(v_env_12_, v_declName_14_);
if (v___x_15_ == 0)
{
lean_object* v___x_16_; 
v___x_16_ = lean_box(0);
return v___x_16_;
}
else
{
lean_object* v___x_17_; 
lean_inc(v_declName_14_);
v___x_17_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_17_, 0, v_declName_14_);
return v___x_17_;
}
}
else
{
lean_object* v___x_18_; 
v___x_18_ = lean_box(0);
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f___boxed(lean_object* v_env_19_, lean_object* v_head_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f(v_env_19_, v_head_20_);
lean_dec_ref(v_head_20_);
lean_dec_ref(v_env_19_);
return v_res_21_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(lean_object* v_e_22_, lean_object* v___y_23_){
_start:
{
uint8_t v___x_25_; 
v___x_25_ = l_Lean_Expr_hasMVar(v_e_22_);
if (v___x_25_ == 0)
{
uint8_t v_tag_26_; 
v_tag_26_ = 0;
struct lean_results_1 _res = {v_e_22_, v_tag_26_};
return _res;
}
else
{
lean_object* v___x_27_; lean_object* v_mctx_28_; lean_object* v___x_29_; lean_object* v_fst_30_; lean_object* v_snd_31_; lean_object* v___x_32_; lean_object* v_cache_33_; lean_object* v_zetaDeltaFVarIds_34_; lean_object* v_postponed_35_; lean_object* v_diag_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_45_; 
v___x_27_ = lean_st_ref_get(v___y_23_);
v_mctx_28_ = lean_ctor_get(v___x_27_, 0);
lean_inc_ref(v_mctx_28_);
lean_dec(v___x_27_);
v___x_29_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_22_, v_mctx_28_);
v_fst_30_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_fst_30_);
v_snd_31_ = lean_ctor_get(v___x_29_, 1);
lean_inc(v_snd_31_);
lean_dec_ref(v___x_29_);
v___x_32_ = lean_st_ref_take(v___y_23_);
v_cache_33_ = lean_ctor_get(v___x_32_, 1);
v_zetaDeltaFVarIds_34_ = lean_ctor_get(v___x_32_, 2);
v_postponed_35_ = lean_ctor_get(v___x_32_, 3);
v_diag_36_ = lean_ctor_get(v___x_32_, 4);
v_isSharedCheck_45_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_45_ == 0)
{
lean_object* v_unused_46_; 
v_unused_46_ = lean_ctor_get(v___x_32_, 0);
lean_dec(v_unused_46_);
v___x_38_ = v___x_32_;
v_isShared_39_ = v_isSharedCheck_45_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_diag_36_);
lean_inc(v_postponed_35_);
lean_inc(v_zetaDeltaFVarIds_34_);
lean_inc(v_cache_33_);
lean_dec(v___x_32_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_45_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v___x_41_; 
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 0, v_snd_31_);
v___x_41_ = v___x_38_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v_snd_31_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_cache_33_);
lean_ctor_set(v_reuseFailAlloc_44_, 2, v_zetaDeltaFVarIds_34_);
lean_ctor_set(v_reuseFailAlloc_44_, 3, v_postponed_35_);
lean_ctor_set(v_reuseFailAlloc_44_, 4, v_diag_36_);
v___x_41_ = v_reuseFailAlloc_44_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
lean_object* v___x_42_; uint8_t v_tag_43_; 
v___x_42_ = lean_st_ref_put(v___y_23_, v___x_41_);
v_tag_43_ = 0;
struct lean_results_1 _res = {v_fst_30_, v_tag_43_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg___boxed(lean_object* v_e_47_, lean_object* v___y_48_, lean_object* v___y_49_){
_start:
{
lean_object* v_res_50_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(v_e_47_, v___y_48_);
v_res_50_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_50_, 0, _res.v0);
}
lean_dec(v___y_48_);
return v_res_50_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0(lean_object* v_e_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(v_e_51_, v___y_53_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___boxed(lean_object* v_e_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0(v_e_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
return v_res_65_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(lean_object* v_keys_66_, lean_object* v_k_67_, uint8_t v_miss_68_, size_t v_i_69_){
_start:
{
size_t v___x_70_; uint8_t v___x_71_; 
v___x_70_ = lean_array_size(v_keys_66_);
v___x_71_ = lean_usize_dec_lt(v_i_69_, v___x_70_);
if (v___x_71_ == 0)
{
return v_miss_68_;
}
else
{
lean_object* v_key_72_; uint8_t v___x_73_; 
v_key_72_ = lean_array_uget_borrowed(v_keys_66_, v_i_69_);
v___x_73_ = l_Lean_instBEqMVarId_beq(v_k_67_, v_key_72_);
if (v___x_73_ == 0)
{
size_t v___x_74_; size_t v___x_75_; 
v___x_74_ = ((size_t)1ULL);
v___x_75_ = lean_usize_add(v_i_69_, v___x_74_);
v_i_69_ = v___x_75_;
goto _start;
}
else
{
return v___x_73_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_keys_77_, lean_object* v_k_78_, lean_object* v_miss_79_, lean_object* v_i_80_){
_start:
{
uint8_t v_miss_boxed_81_; size_t v_i_boxed_82_; uint8_t v_res_83_; lean_object* v_r_84_; 
v_miss_boxed_81_ = lean_unbox(v_miss_79_);
v_i_boxed_82_ = lean_unbox_usize(v_i_80_);
lean_dec(v_i_80_);
v_res_83_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(v_keys_77_, v_k_78_, v_miss_boxed_81_, v_i_boxed_82_);
lean_dec(v_k_78_);
lean_dec_ref(v_keys_77_);
v_r_84_ = lean_box(v_res_83_);
return v_r_84_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(lean_object* v_x_85_, size_t v_x_86_, lean_object* v_x_87_){
_start:
{
if (lean_ptr_tag(v_x_85_) == 0)
{
lean_object* v_es_88_; lean_object* v___x_89_; size_t v___x_90_; size_t v___x_91_; lean_object* v_j_92_; lean_object* v___x_93_; 
v_es_88_ = lean_ctor_get(v_x_85_, 0);
v___x_89_ = lean_box(2);
v___x_90_ = ((size_t)31ULL);
v___x_91_ = lean_usize_land(v_x_86_, v___x_90_);
v_j_92_ = lean_usize_to_nat(v___x_91_);
v___x_93_ = lean_array_get_borrowed(v___x_89_, v_es_88_, v_j_92_);
lean_dec(v_j_92_);
switch(lean_obj_tag(v___x_93_))
{
case 0:
{
lean_object* v_key_94_; uint8_t v___x_95_; 
v_key_94_ = lean_ctor_get(v___x_93_, 0);
v___x_95_ = l_Lean_instBEqMVarId_beq(v_x_87_, v_key_94_);
return v___x_95_;
}
case 1:
{
lean_object* v_node_96_; size_t v___x_97_; size_t v___x_98_; 
v_node_96_ = lean_ctor_get(v___x_93_, 0);
v___x_97_ = ((size_t)5ULL);
v___x_98_ = lean_usize_shift_right(v_x_86_, v___x_97_);
v_x_85_ = v_node_96_;
v_x_86_ = v___x_98_;
goto _start;
}
case 2:
{
uint8_t v___x_100_; 
v___x_100_ = 0;
return v___x_100_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_101_; uint8_t v___x_102_; size_t v_i_103_; uint8_t v___x_104_; 
v_ks_101_ = lean_ctor_get(v_x_85_, 0);
v___x_102_ = 0;
v_i_103_ = ((size_t)0ULL);
v___x_104_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(v_ks_101_, v_x_87_, v___x_102_, v_i_103_);
return v___x_104_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_x_105_, lean_object* v_x_106_, lean_object* v_x_107_){
_start:
{
size_t v_x_1491__boxed_108_; uint8_t v_res_109_; lean_object* v_r_110_; 
v_x_1491__boxed_108_ = lean_unbox_usize(v_x_106_);
lean_dec(v_x_106_);
v_res_109_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(v_x_105_, v_x_1491__boxed_108_, v_x_107_);
lean_dec(v_x_107_);
lean_dec_ref(v_x_105_);
v_r_110_ = lean_box(v_res_109_);
return v_r_110_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(lean_object* v_x_111_, lean_object* v_x_112_){
_start:
{
uint64_t v___x_113_; size_t v___x_114_; uint8_t v___x_115_; 
v___x_113_ = l_Lean_instHashableMVarId_hash(v_x_112_);
v___x_114_ = lean_uint64_to_usize(v___x_113_);
v___x_115_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(v_x_111_, v___x_114_, v_x_112_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_x_116_, lean_object* v_x_117_){
_start:
{
uint8_t v_res_118_; lean_object* v_r_119_; 
v_res_118_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(v_x_116_, v_x_117_);
lean_dec(v_x_117_);
lean_dec_ref(v_x_116_);
v_r_119_ = lean_box(v_res_118_);
return v_r_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(lean_object* v_mvarId_120_, lean_object* v___y_121_){
_start:
{
lean_object* v___x_123_; lean_object* v_mctx_124_; lean_object* v_eAssignment_125_; uint8_t v___x_126_; uint8_t v_tag_127_; lean_object* v___x_128_; 
v___x_123_ = lean_st_ref_get(v___y_121_);
v_mctx_124_ = lean_ctor_get(v___x_123_, 0);
lean_inc_ref(v_mctx_124_);
lean_dec(v___x_123_);
v_eAssignment_125_ = lean_ctor_get(v_mctx_124_, 8);
lean_inc_ref(v_eAssignment_125_);
lean_dec_ref(v_mctx_124_);
v___x_126_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(v_eAssignment_125_, v_mvarId_120_);
lean_dec_ref(v_eAssignment_125_);
v_tag_127_ = 0;
v___x_128_ = lean_box(v___x_126_);
struct lean_results_1 _res = {v___x_128_, v_tag_127_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg___boxed(lean_object* v_mvarId_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
lean_object* v_res_132_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(v_mvarId_129_, v___y_130_);
v_res_132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_132_, 0, _res.v0);
}
lean_dec(v___y_130_);
lean_dec(v_mvarId_129_);
return v_res_132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(lean_object* v_mvarId_133_, lean_object* v___y_134_){
_start:
{
lean_object* v___x_136_; lean_object* v_mctx_137_; lean_object* v_dAssignment_138_; uint8_t v___x_139_; uint8_t v_tag_140_; lean_object* v___x_141_; 
v___x_136_ = lean_st_ref_get(v___y_134_);
v_mctx_137_ = lean_ctor_get(v___x_136_, 0);
lean_inc_ref(v_mctx_137_);
lean_dec(v___x_136_);
v_dAssignment_138_ = lean_ctor_get(v_mctx_137_, 9);
lean_inc_ref(v_dAssignment_138_);
lean_dec_ref(v_mctx_137_);
v___x_139_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(v_dAssignment_138_, v_mvarId_133_);
lean_dec_ref(v_dAssignment_138_);
v_tag_140_ = 0;
v___x_141_ = lean_box(v___x_139_);
struct lean_results_1 _res = {v___x_141_, v_tag_140_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg___boxed(lean_object* v_mvarId_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(v_mvarId_142_, v___y_143_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v___y_143_);
lean_dec(v_mvarId_142_);
return v_res_145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_isClass_x3f(lean_object* v_type_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead(v_type_146_);
if (lean_ptr_tag(v___x_160_) == 2)
{
lean_object* v_mvarId_161_; lean_object* v___y_162_; uint8_t v___y_163_; uint8_t v___x_164_; 
v_mvarId_161_ = lean_ctor_get(v___x_160_, 0);
lean_inc(v_mvarId_161_);
lean_dec_ref_known(v___x_160_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(v_mvarId_161_, v_a_148_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
v___x_164_ = lean_unbox(v___y_162_);
lean_dec(v___y_162_);
if (v___x_164_ == 0)
{
lean_object* v___y_165_; uint8_t v___y_166_; uint8_t v___x_167_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(v_mvarId_161_, v_a_148_);
v___y_165_ = _res.v0;
v___y_166_ = _res.v1;
}
lean_dec(v_mvarId_161_);
v___x_167_ = lean_unbox(v___y_165_);
lean_dec(v___y_165_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; uint8_t v_tag_169_; 
lean_dec_ref(v_type_146_);
v___x_168_ = lean_box(0);
v_tag_169_ = 0;
struct lean_results_1 _res = {v___x_168_, v_tag_169_};
return _res;
}
else
{
goto v___jp_152_;
}
}
else
{
lean_dec(v_mvarId_161_);
goto v___jp_152_;
}
}
else
{
lean_object* v___x_170_; lean_object* v_env_171_; lean_object* v___x_172_; uint8_t v_tag_173_; 
lean_dec_ref(v_type_146_);
v___x_170_ = lean_st_ref_get(v_a_150_);
v_env_171_ = lean_ctor_get(v___x_170_, 0);
lean_inc_ref(v_env_171_);
lean_dec(v___x_170_);
v___x_172_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f(v_env_171_, v___x_160_);
lean_dec_ref(v___x_160_);
lean_dec_ref(v_env_171_);
v_tag_173_ = 0;
struct lean_results_1 _res = {v___x_172_, v_tag_173_};
return _res;
}
v___jp_152_:
{
lean_object* v___x_153_; lean_object* v_env_154_; lean_object* v___y_155_; uint8_t v___y_156_; lean_object* v___x_157_; lean_object* v___x_158_; uint8_t v_tag_159_; 
v___x_153_ = lean_st_ref_get(v_a_150_);
v_env_154_ = lean_ctor_get(v___x_153_, 0);
lean_inc_ref(v_env_154_);
lean_dec(v___x_153_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(v_type_146_, v_a_148_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
v___x_157_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead(v___y_155_);
lean_dec(v___y_155_);
v___x_158_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f(v_env_154_, v___x_157_);
lean_dec_ref(v___x_157_);
lean_dec_ref(v_env_154_);
v_tag_159_ = 0;
struct lean_results_1 _res = {v___x_158_, v_tag_159_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isClass_x3f___boxed(lean_object* v_type_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isClass_x3f(v_type_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_);
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
lean_dec(v_a_178_);
lean_dec_ref(v_a_177_);
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1(lean_object* v_mvarId_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(v_mvarId_181_, v___y_183_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___boxed(lean_object* v_mvarId_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_){
_start:
{
lean_object* v_res_195_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1(v_mvarId_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v___y_193_);
lean_dec_ref(v___y_192_);
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v_mvarId_189_);
return v_res_195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2(lean_object* v_mvarId_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_){
_start:
{
return l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(v_mvarId_196_, v___y_198_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___boxed(lean_object* v_mvarId_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2(v_mvarId_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
lean_dec(v_mvarId_204_);
return v_res_210_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1(lean_object* v_00_u03b2_211_, lean_object* v_x_212_, lean_object* v_x_213_){
_start:
{
uint8_t v___x_214_; 
v___x_214_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(v_x_212_, v_x_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b2_215_, lean_object* v_x_216_, lean_object* v_x_217_){
_start:
{
uint8_t v_res_218_; lean_object* v_r_219_; 
v_res_218_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1(v_00_u03b2_215_, v_x_216_, v_x_217_);
lean_dec(v_x_217_);
lean_dec_ref(v_x_216_);
v_r_219_ = lean_box(v_res_218_);
return v_r_219_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_220_, lean_object* v_x_221_, size_t v_x_222_, lean_object* v_x_223_){
_start:
{
uint8_t v___x_224_; 
v___x_224_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(v_x_221_, v_x_222_, v_x_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_225_, lean_object* v_x_226_, lean_object* v_x_227_, lean_object* v_x_228_){
_start:
{
size_t v_x_1676__boxed_229_; uint8_t v_res_230_; lean_object* v_r_231_; 
v_x_1676__boxed_229_ = lean_unbox_usize(v_x_227_);
lean_dec(v_x_227_);
v_res_230_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2(v_00_u03b2_225_, v_x_226_, v_x_1676__boxed_229_, v_x_228_);
lean_dec(v_x_228_);
lean_dec_ref(v_x_226_);
v_r_231_ = lean_box(v_res_230_);
return v_r_231_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_232_, lean_object* v_keys_233_, lean_object* v_vals_234_, lean_object* v_heq_235_, lean_object* v_k_236_, uint8_t v_miss_237_, size_t v_i_238_){
_start:
{
uint8_t v___x_239_; 
v___x_239_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(v_keys_233_, v_k_236_, v_miss_237_, v_i_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_240_, lean_object* v_keys_241_, lean_object* v_vals_242_, lean_object* v_heq_243_, lean_object* v_k_244_, lean_object* v_miss_245_, lean_object* v_i_246_){
_start:
{
uint8_t v_miss_boxed_247_; size_t v_i_boxed_248_; uint8_t v_res_249_; lean_object* v_r_250_; 
v_miss_boxed_247_ = lean_unbox(v_miss_245_);
v_i_boxed_248_ = lean_unbox_usize(v_i_246_);
lean_dec(v_i_246_);
v_res_249_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4(v_00_u03b2_240_, v_keys_241_, v_vals_242_, v_heq_243_, v_k_244_, v_miss_boxed_247_, v_i_boxed_248_);
lean_dec(v_k_244_);
lean_dec_ref(v_vals_242_);
lean_dec_ref(v_keys_241_);
v_r_250_ = lean_box(v_res_249_);
return v_r_250_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_IsClass(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_IsClass(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_IsClass(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_IsClass(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_IsClass(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_IsClass(builtin);
}
#ifdef __cplusplus
}
#endif
