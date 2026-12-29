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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isClass_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(lean_object* v_e_22_, lean_object* v___y_23_){
_start:
{
uint8_t v___x_25_; 
v___x_25_ = l_Lean_Expr_hasMVar(v_e_22_);
if (v___x_25_ == 0)
{
lean_object* v___x_26_; 
v___x_26_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_26_, 0, v_e_22_);
return v___x_26_;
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
lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_42_ = lean_st_ref_put(v___y_23_, v___x_41_);
v___x_43_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_43_, 0, v_fst_30_);
return v___x_43_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg___boxed(lean_object* v_e_47_, lean_object* v___y_48_, lean_object* v___y_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(v_e_47_, v___y_48_);
lean_dec(v___y_48_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0(lean_object* v_e_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(v_e_51_, v___y_53_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___boxed(lean_object* v_e_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0(v_e_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_);
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
return v_res_64_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(lean_object* v_keys_65_, lean_object* v_k_66_, uint8_t v_miss_67_, size_t v_i_68_){
_start:
{
size_t v___x_69_; uint8_t v___x_70_; 
v___x_69_ = lean_array_size(v_keys_65_);
v___x_70_ = lean_usize_dec_lt(v_i_68_, v___x_69_);
if (v___x_70_ == 0)
{
return v_miss_67_;
}
else
{
lean_object* v_key_71_; uint8_t v___x_72_; 
v_key_71_ = lean_array_uget_borrowed(v_keys_65_, v_i_68_);
v___x_72_ = l_Lean_instBEqMVarId_beq(v_k_66_, v_key_71_);
if (v___x_72_ == 0)
{
size_t v___x_73_; size_t v___x_74_; 
v___x_73_ = ((size_t)1ULL);
v___x_74_ = lean_usize_add(v_i_68_, v___x_73_);
v_i_68_ = v___x_74_;
goto _start;
}
else
{
return v___x_72_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_keys_76_, lean_object* v_k_77_, lean_object* v_miss_78_, lean_object* v_i_79_){
_start:
{
uint8_t v_miss_boxed_80_; size_t v_i_boxed_81_; uint8_t v_res_82_; lean_object* v_r_83_; 
v_miss_boxed_80_ = lean_unbox(v_miss_78_);
v_i_boxed_81_ = lean_unbox_usize(v_i_79_);
lean_dec(v_i_79_);
v_res_82_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(v_keys_76_, v_k_77_, v_miss_boxed_80_, v_i_boxed_81_);
lean_dec(v_k_77_);
lean_dec_ref(v_keys_76_);
v_r_83_ = lean_box(v_res_82_);
return v_r_83_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(lean_object* v_x_84_, size_t v_x_85_, lean_object* v_x_86_){
_start:
{
if (lean_ptr_tag(v_x_84_) == 0)
{
lean_object* v_es_87_; lean_object* v___x_88_; size_t v___x_89_; size_t v___x_90_; lean_object* v_j_91_; lean_object* v___x_92_; 
v_es_87_ = lean_ctor_get(v_x_84_, 0);
v___x_88_ = lean_box(2);
v___x_89_ = ((size_t)31ULL);
v___x_90_ = lean_usize_land(v_x_85_, v___x_89_);
v_j_91_ = lean_usize_to_nat(v___x_90_);
v___x_92_ = lean_array_get_borrowed(v___x_88_, v_es_87_, v_j_91_);
lean_dec(v_j_91_);
switch(lean_obj_tag(v___x_92_))
{
case 0:
{
lean_object* v_key_93_; uint8_t v___x_94_; 
v_key_93_ = lean_ctor_get(v___x_92_, 0);
v___x_94_ = l_Lean_instBEqMVarId_beq(v_x_86_, v_key_93_);
return v___x_94_;
}
case 1:
{
lean_object* v_node_95_; size_t v___x_96_; size_t v___x_97_; 
v_node_95_ = lean_ctor_get(v___x_92_, 0);
v___x_96_ = ((size_t)5ULL);
v___x_97_ = lean_usize_shift_right(v_x_85_, v___x_96_);
v_x_84_ = v_node_95_;
v_x_85_ = v___x_97_;
goto _start;
}
case 2:
{
uint8_t v___x_99_; 
v___x_99_ = 0;
return v___x_99_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_100_; uint8_t v___x_101_; size_t v_i_102_; uint8_t v___x_103_; 
v_ks_100_ = lean_ctor_get(v_x_84_, 0);
v___x_101_ = 0;
v_i_102_ = ((size_t)0ULL);
v___x_103_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(v_ks_100_, v_x_86_, v___x_101_, v_i_102_);
return v___x_103_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_x_104_, lean_object* v_x_105_, lean_object* v_x_106_){
_start:
{
size_t v_x_1485__boxed_107_; uint8_t v_res_108_; lean_object* v_r_109_; 
v_x_1485__boxed_107_ = lean_unbox_usize(v_x_105_);
lean_dec(v_x_105_);
v_res_108_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(v_x_104_, v_x_1485__boxed_107_, v_x_106_);
lean_dec(v_x_106_);
lean_dec_ref(v_x_104_);
v_r_109_ = lean_box(v_res_108_);
return v_r_109_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(lean_object* v_x_110_, lean_object* v_x_111_){
_start:
{
uint64_t v___x_112_; size_t v___x_113_; uint8_t v___x_114_; 
v___x_112_ = l_Lean_instHashableMVarId_hash(v_x_111_);
v___x_113_ = lean_uint64_to_usize(v___x_112_);
v___x_114_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(v_x_110_, v___x_113_, v_x_111_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_x_115_, lean_object* v_x_116_){
_start:
{
uint8_t v_res_117_; lean_object* v_r_118_; 
v_res_117_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(v_x_115_, v_x_116_);
lean_dec(v_x_116_);
lean_dec_ref(v_x_115_);
v_r_118_ = lean_box(v_res_117_);
return v_r_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(lean_object* v_mvarId_119_, lean_object* v___y_120_){
_start:
{
lean_object* v___x_122_; lean_object* v_mctx_123_; lean_object* v_eAssignment_124_; uint8_t v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_122_ = lean_st_ref_get(v___y_120_);
v_mctx_123_ = lean_ctor_get(v___x_122_, 0);
lean_inc_ref(v_mctx_123_);
lean_dec(v___x_122_);
v_eAssignment_124_ = lean_ctor_get(v_mctx_123_, 8);
lean_inc_ref(v_eAssignment_124_);
lean_dec_ref(v_mctx_123_);
v___x_125_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(v_eAssignment_124_, v_mvarId_119_);
lean_dec_ref(v_eAssignment_124_);
v___x_126_ = lean_box(v___x_125_);
v___x_127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg___boxed(lean_object* v_mvarId_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(v_mvarId_128_, v___y_129_);
lean_dec(v___y_129_);
lean_dec(v_mvarId_128_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(lean_object* v_mvarId_132_, lean_object* v___y_133_){
_start:
{
lean_object* v___x_135_; lean_object* v_mctx_136_; lean_object* v_dAssignment_137_; uint8_t v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_135_ = lean_st_ref_get(v___y_133_);
v_mctx_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc_ref(v_mctx_136_);
lean_dec(v___x_135_);
v_dAssignment_137_ = lean_ctor_get(v_mctx_136_, 9);
lean_inc_ref(v_dAssignment_137_);
lean_dec_ref(v_mctx_136_);
v___x_138_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(v_dAssignment_137_, v_mvarId_132_);
lean_dec_ref(v_dAssignment_137_);
v___x_139_ = lean_box(v___x_138_);
v___x_140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg___boxed(lean_object* v_mvarId_141_, lean_object* v___y_142_, lean_object* v___y_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(v_mvarId_141_, v___y_142_);
lean_dec(v___y_142_);
lean_dec(v_mvarId_141_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isClass_x3f(lean_object* v_type_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead(v_type_145_);
if (lean_ptr_tag(v___x_165_) == 2)
{
lean_object* v_mvarId_166_; lean_object* v___x_167_; lean_object* v_a_168_; uint8_t v___x_169_; 
v_mvarId_166_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_mvarId_166_);
lean_dec_ref_known(v___x_165_, 1);
v___x_167_ = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(v_mvarId_166_, v_a_147_);
v_a_168_ = lean_ctor_get(v___x_167_, 0);
lean_inc(v_a_168_);
lean_dec_ref(v___x_167_);
v___x_169_ = lean_unbox(v_a_168_);
lean_dec(v_a_168_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; lean_object* v_a_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_180_; 
v___x_170_ = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(v_mvarId_166_, v_a_147_);
lean_dec(v_mvarId_166_);
v_a_171_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_180_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_180_ == 0)
{
v___x_173_ = v___x_170_;
v_isShared_174_ = v_isSharedCheck_180_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_a_171_);
lean_dec(v___x_170_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_180_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
uint8_t v___x_175_; 
v___x_175_ = lean_unbox(v_a_171_);
lean_dec(v_a_171_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; lean_object* v___x_178_; 
lean_dec_ref(v_type_145_);
v___x_176_ = lean_box(0);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_176_);
v___x_178_ = v___x_173_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v___x_176_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
else
{
lean_del_object(v___x_173_);
goto v___jp_151_;
}
}
}
else
{
lean_dec(v_mvarId_166_);
goto v___jp_151_;
}
}
else
{
lean_object* v___x_181_; lean_object* v_env_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
lean_dec_ref(v_type_145_);
v___x_181_ = lean_st_ref_get(v_a_149_);
v_env_182_ = lean_ctor_get(v___x_181_, 0);
lean_inc_ref(v_env_182_);
lean_dec(v___x_181_);
v___x_183_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f(v_env_182_, v___x_165_);
lean_dec_ref(v___x_165_);
lean_dec_ref(v_env_182_);
v___x_184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
return v___x_184_;
}
v___jp_151_:
{
lean_object* v___x_152_; lean_object* v_env_153_; lean_object* v___x_154_; lean_object* v_a_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_164_; 
v___x_152_ = lean_st_ref_get(v_a_149_);
v_env_153_ = lean_ctor_get(v___x_152_, 0);
lean_inc_ref(v_env_153_);
lean_dec(v___x_152_);
v___x_154_ = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_isClass_x3f_spec__0___redArg(v_type_145_, v_a_147_);
v_a_155_ = lean_ctor_get(v___x_154_, 0);
v_isSharedCheck_164_ = !lean_is_exclusive(v___x_154_);
if (v_isSharedCheck_164_ == 0)
{
v___x_157_ = v___x_154_;
v_isShared_158_ = v_isSharedCheck_164_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_a_155_);
lean_dec(v___x_154_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_164_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_162_; 
v___x_159_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_getConclusionHead(v_a_155_);
lean_dec(v_a_155_);
v___x_160_ = l___private_Lean_Meta_Sym_IsClass_0__Lean_Meta_Sym_isClassHead_x3f(v_env_153_, v___x_159_);
lean_dec_ref(v___x_159_);
lean_dec_ref(v_env_153_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 0, v___x_160_);
v___x_162_ = v___x_157_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v___x_160_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isClass_x3f___boxed(lean_object* v_type_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l_Lean_Meta_Sym_isClass_x3f(v_type_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_);
lean_dec(v_a_189_);
lean_dec_ref(v_a_188_);
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1(lean_object* v_mvarId_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___redArg(v_mvarId_192_, v___y_194_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1___boxed(lean_object* v_mvarId_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1(v_mvarId_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_);
lean_dec(v___y_203_);
lean_dec_ref(v___y_202_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
lean_dec(v_mvarId_199_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2(lean_object* v_mvarId_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___redArg(v_mvarId_206_, v___y_208_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2___boxed(lean_object* v_mvarId_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__2(v_mvarId_213_, v___y_214_, v___y_215_, v___y_216_, v___y_217_);
lean_dec(v___y_217_);
lean_dec_ref(v___y_216_);
lean_dec(v___y_215_);
lean_dec_ref(v___y_214_);
lean_dec(v_mvarId_213_);
return v_res_219_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1(lean_object* v_00_u03b2_220_, lean_object* v_x_221_, lean_object* v_x_222_){
_start:
{
uint8_t v___x_223_; 
v___x_223_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___redArg(v_x_221_, v_x_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b2_224_, lean_object* v_x_225_, lean_object* v_x_226_){
_start:
{
uint8_t v_res_227_; lean_object* v_r_228_; 
v_res_227_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1(v_00_u03b2_224_, v_x_225_, v_x_226_);
lean_dec(v_x_226_);
lean_dec_ref(v_x_225_);
v_r_228_ = lean_box(v_res_227_);
return v_r_228_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_229_, lean_object* v_x_230_, size_t v_x_231_, lean_object* v_x_232_){
_start:
{
uint8_t v___x_233_; 
v___x_233_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___redArg(v_x_230_, v_x_231_, v_x_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_234_, lean_object* v_x_235_, lean_object* v_x_236_, lean_object* v_x_237_){
_start:
{
size_t v_x_1678__boxed_238_; uint8_t v_res_239_; lean_object* v_r_240_; 
v_x_1678__boxed_238_ = lean_unbox_usize(v_x_236_);
lean_dec(v_x_236_);
v_res_239_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2(v_00_u03b2_234_, v_x_235_, v_x_1678__boxed_238_, v_x_237_);
lean_dec(v_x_237_);
lean_dec_ref(v_x_235_);
v_r_240_ = lean_box(v_res_239_);
return v_r_240_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_241_, lean_object* v_keys_242_, lean_object* v_vals_243_, lean_object* v_heq_244_, lean_object* v_k_245_, uint8_t v_miss_246_, size_t v_i_247_){
_start:
{
uint8_t v___x_248_; 
v___x_248_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___redArg(v_keys_242_, v_k_245_, v_miss_246_, v_i_247_);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_249_, lean_object* v_keys_250_, lean_object* v_vals_251_, lean_object* v_heq_252_, lean_object* v_k_253_, lean_object* v_miss_254_, lean_object* v_i_255_){
_start:
{
uint8_t v_miss_boxed_256_; size_t v_i_boxed_257_; uint8_t v_res_258_; lean_object* v_r_259_; 
v_miss_boxed_256_ = lean_unbox(v_miss_254_);
v_i_boxed_257_ = lean_unbox_usize(v_i_255_);
lean_dec(v_i_255_);
v_res_258_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_Sym_isClass_x3f_spec__1_spec__1_spec__2_spec__4(v_00_u03b2_249_, v_keys_250_, v_vals_251_, v_heq_252_, v_k_253_, v_miss_boxed_256_, v_i_boxed_257_);
lean_dec(v_k_253_);
lean_dec_ref(v_vals_251_);
lean_dec_ref(v_keys_250_);
v_r_259_ = lean_box(v_res_258_);
return v_r_259_;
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
