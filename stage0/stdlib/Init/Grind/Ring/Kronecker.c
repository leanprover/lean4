// Lean compiler output
// Module: Init.Grind.Ring.Kronecker
// Imports: public import Init.Grind.Ring.Packed public import Init.Grind.Ring.FieldSolver import Init.Omega import Init.ByCases import Init.Data.Int.Order import Init.Data.Int.LemmasAux import Init.Data.Nat.Lemmas import Init.Data.Nat.Bitwise.Lemmas import Init.Data.List.Impl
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
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_kron(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_kron___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_PPoly_coeff___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_PPoly_coeff___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_coeff(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_coeff___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_norm1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_norm1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_size(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_size___boxed(lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_PPoly_removeCode___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_PPoly_removeCode___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_removeCode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_removeCode___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_shiftDown(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_append_addConst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_append_addConst___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_neg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_norm1List(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_denoteG___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_denoteG(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_scale(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_scale___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Expr_evalConst_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_evalConst(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_linVal___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_linVal___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_linVal(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_linVal___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_nil_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_nil_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_cons_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_cons_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_nil_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_nil_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_cons_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_cons_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_mulTermTL(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_mulTermTL___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_mulTL(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_PPoly_powTL___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_PPoly_powTL___closed__0;
static lean_once_cell_t l_Lean_Grind_CommRing_PPoly_powTL___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_PPoly_powTL___closed__1;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_powTL(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_powTL___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_kron(lean_object* v_X_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_2_) == 0)
{
lean_object* v_k_3_; 
v_k_3_ = lean_ctor_get(v_x_2_, 0);
lean_inc(v_k_3_);
return v_k_3_;
}
else
{
lean_object* v_k_4_; lean_object* v_v_5_; lean_object* v_p_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v_k_4_ = lean_ctor_get(v_x_2_, 0);
v_v_5_ = lean_ctor_get(v_x_2_, 2);
v_p_6_ = lean_ctor_get(v_x_2_, 3);
v___x_7_ = l_Int_pow(v_X_1_, v_v_5_);
v___x_8_ = lean_int_mul(v_k_4_, v___x_7_);
lean_dec(v___x_7_);
v___x_9_ = l_Lean_Grind_CommRing_PPoly_kron(v_X_1_, v_p_6_);
v___x_10_ = lean_int_add(v___x_8_, v___x_9_);
lean_dec(v___x_9_);
lean_dec(v___x_8_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_kron___boxed(lean_object* v_X_11_, lean_object* v_x_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = l_Lean_Grind_CommRing_PPoly_kron(v_X_11_, v_x_12_);
lean_dec_ref(v_x_12_);
lean_dec(v_X_11_);
return v_res_13_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_PPoly_coeff___closed__0(void){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = lean_unsigned_to_nat(0u);
v___x_15_ = lean_nat_to_int(v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_coeff(lean_object* v_c_16_, lean_object* v_x_17_){
_start:
{
if (lean_obj_tag(v_x_17_) == 0)
{
lean_object* v_k_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
v_k_18_ = lean_ctor_get(v_x_17_, 0);
v___x_19_ = lean_unsigned_to_nat(0u);
v___x_20_ = lean_nat_dec_eq(v_c_16_, v___x_19_);
if (v___x_20_ == 0)
{
lean_object* v___x_21_; 
v___x_21_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_coeff___closed__0, &l_Lean_Grind_CommRing_PPoly_coeff___closed__0_once, _init_l_Lean_Grind_CommRing_PPoly_coeff___closed__0);
return v___x_21_;
}
else
{
lean_inc(v_k_18_);
return v_k_18_;
}
}
else
{
lean_object* v_k_22_; lean_object* v_v_23_; lean_object* v_p_24_; lean_object* v___y_26_; uint8_t v___x_29_; 
v_k_22_ = lean_ctor_get(v_x_17_, 0);
v_v_23_ = lean_ctor_get(v_x_17_, 2);
v_p_24_ = lean_ctor_get(v_x_17_, 3);
v___x_29_ = lean_nat_dec_eq(v_v_23_, v_c_16_);
if (v___x_29_ == 0)
{
lean_object* v___x_30_; 
v___x_30_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_coeff___closed__0, &l_Lean_Grind_CommRing_PPoly_coeff___closed__0_once, _init_l_Lean_Grind_CommRing_PPoly_coeff___closed__0);
v___y_26_ = v___x_30_;
goto v___jp_25_;
}
else
{
v___y_26_ = v_k_22_;
goto v___jp_25_;
}
v___jp_25_:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = l_Lean_Grind_CommRing_PPoly_coeff(v_c_16_, v_p_24_);
v___x_28_ = lean_int_add(v___y_26_, v___x_27_);
lean_dec(v___x_27_);
return v___x_28_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_coeff___boxed(lean_object* v_c_31_, lean_object* v_x_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Grind_CommRing_PPoly_coeff(v_c_31_, v_x_32_);
lean_dec_ref(v_x_32_);
lean_dec(v_c_31_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_norm1(lean_object* v_x_34_){
_start:
{
if (lean_obj_tag(v_x_34_) == 0)
{
lean_object* v_k_35_; lean_object* v___x_36_; 
v_k_35_ = lean_ctor_get(v_x_34_, 0);
v___x_36_ = lean_nat_abs(v_k_35_);
return v___x_36_;
}
else
{
lean_object* v_k_37_; lean_object* v_p_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v_k_37_ = lean_ctor_get(v_x_34_, 0);
v_p_38_ = lean_ctor_get(v_x_34_, 3);
v___x_39_ = lean_nat_abs(v_k_37_);
v___x_40_ = l_Lean_Grind_CommRing_PPoly_norm1(v_p_38_);
v___x_41_ = lean_nat_add(v___x_39_, v___x_40_);
lean_dec(v___x_40_);
lean_dec(v___x_39_);
return v___x_41_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_norm1___boxed(lean_object* v_x_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_Grind_CommRing_PPoly_norm1(v_x_42_);
lean_dec_ref(v_x_42_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_size(lean_object* v_x_44_){
_start:
{
if (lean_obj_tag(v_x_44_) == 0)
{
lean_object* v___x_45_; 
v___x_45_ = lean_unsigned_to_nat(0u);
return v___x_45_;
}
else
{
lean_object* v_p_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v_p_46_ = lean_ctor_get(v_x_44_, 3);
v___x_47_ = l_Lean_Grind_CommRing_PPoly_size(v_p_46_);
v___x_48_ = lean_unsigned_to_nat(1u);
v___x_49_ = lean_nat_add(v___x_47_, v___x_48_);
lean_dec(v___x_47_);
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_size___boxed(lean_object* v_x_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_Grind_CommRing_PPoly_size(v_x_50_);
lean_dec_ref(v_x_50_);
return v_res_51_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_PPoly_removeCode___closed__0(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_coeff___closed__0, &l_Lean_Grind_CommRing_PPoly_coeff___closed__0_once, _init_l_Lean_Grind_CommRing_PPoly_coeff___closed__0);
v___x_53_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_removeCode(lean_object* v_c_54_, lean_object* v_x_55_){
_start:
{
if (lean_obj_tag(v_x_55_) == 0)
{
lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_56_ = lean_unsigned_to_nat(0u);
v___x_57_ = lean_nat_dec_eq(v_c_54_, v___x_56_);
if (v___x_57_ == 0)
{
return v_x_55_;
}
else
{
lean_object* v___x_58_; 
lean_dec_ref_known(v_x_55_, 1);
v___x_58_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_removeCode___closed__0, &l_Lean_Grind_CommRing_PPoly_removeCode___closed__0_once, _init_l_Lean_Grind_CommRing_PPoly_removeCode___closed__0);
return v___x_58_;
}
}
else
{
lean_object* v_k_59_; lean_object* v_d_60_; lean_object* v_v_61_; lean_object* v_p_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_72_; 
v_k_59_ = lean_ctor_get(v_x_55_, 0);
v_d_60_ = lean_ctor_get(v_x_55_, 1);
v_v_61_ = lean_ctor_get(v_x_55_, 2);
v_p_62_ = lean_ctor_get(v_x_55_, 3);
v_isSharedCheck_72_ = !lean_is_exclusive(v_x_55_);
if (v_isSharedCheck_72_ == 0)
{
v___x_64_ = v_x_55_;
v_isShared_65_ = v_isSharedCheck_72_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_p_62_);
lean_inc(v_v_61_);
lean_inc(v_d_60_);
lean_inc(v_k_59_);
lean_dec(v_x_55_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_72_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
uint8_t v___x_66_; 
v___x_66_ = lean_nat_dec_eq(v_v_61_, v_c_54_);
if (v___x_66_ == 0)
{
lean_object* v___x_67_; lean_object* v___x_69_; 
v___x_67_ = l_Lean_Grind_CommRing_PPoly_removeCode(v_c_54_, v_p_62_);
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 3, v___x_67_);
v___x_69_ = v___x_64_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v_k_59_);
lean_ctor_set(v_reuseFailAlloc_70_, 1, v_d_60_);
lean_ctor_set(v_reuseFailAlloc_70_, 2, v_v_61_);
lean_ctor_set(v_reuseFailAlloc_70_, 3, v___x_67_);
v___x_69_ = v_reuseFailAlloc_70_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
return v___x_69_;
}
}
else
{
lean_del_object(v___x_64_);
lean_dec(v_v_61_);
lean_dec(v_d_60_);
lean_dec(v_k_59_);
v_x_55_ = v_p_62_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_removeCode___boxed(lean_object* v_c_73_, lean_object* v_x_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l_Lean_Grind_CommRing_PPoly_removeCode(v_c_73_, v_x_74_);
lean_dec(v_c_73_);
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_shiftDown(lean_object* v_x_76_){
_start:
{
if (lean_obj_tag(v_x_76_) == 0)
{
lean_object* v___x_77_; 
lean_dec_ref_known(v_x_76_, 1);
v___x_77_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_removeCode___closed__0, &l_Lean_Grind_CommRing_PPoly_removeCode___closed__0_once, _init_l_Lean_Grind_CommRing_PPoly_removeCode___closed__0);
return v___x_77_;
}
else
{
lean_object* v_k_78_; lean_object* v_d_79_; lean_object* v_v_80_; lean_object* v_p_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_94_; 
v_k_78_ = lean_ctor_get(v_x_76_, 0);
v_d_79_ = lean_ctor_get(v_x_76_, 1);
v_v_80_ = lean_ctor_get(v_x_76_, 2);
v_p_81_ = lean_ctor_get(v_x_76_, 3);
v_isSharedCheck_94_ = !lean_is_exclusive(v_x_76_);
if (v_isSharedCheck_94_ == 0)
{
v___x_83_ = v_x_76_;
v_isShared_84_ = v_isSharedCheck_94_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_p_81_);
lean_inc(v_v_80_);
lean_inc(v_d_79_);
lean_inc(v_k_78_);
lean_dec(v_x_76_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_94_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_85_; uint8_t v___x_86_; 
v___x_85_ = lean_unsigned_to_nat(0u);
v___x_86_ = lean_nat_dec_eq(v_v_80_, v___x_85_);
if (v___x_86_ == 0)
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_91_; 
v___x_87_ = lean_unsigned_to_nat(1u);
v___x_88_ = lean_nat_sub(v_v_80_, v___x_87_);
lean_dec(v_v_80_);
v___x_89_ = l_Lean_Grind_CommRing_PPoly_shiftDown(v_p_81_);
if (v_isShared_84_ == 0)
{
lean_ctor_set(v___x_83_, 3, v___x_89_);
lean_ctor_set(v___x_83_, 2, v___x_88_);
v___x_91_ = v___x_83_;
goto v_reusejp_90_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v_k_78_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v_d_79_);
lean_ctor_set(v_reuseFailAlloc_92_, 2, v___x_88_);
lean_ctor_set(v_reuseFailAlloc_92_, 3, v___x_89_);
v___x_91_ = v_reuseFailAlloc_92_;
goto v_reusejp_90_;
}
v_reusejp_90_:
{
return v___x_91_;
}
}
else
{
lean_del_object(v___x_83_);
lean_dec(v_v_80_);
lean_dec(v_d_79_);
lean_dec(v_k_78_);
v_x_76_ = v_p_81_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_append_addConst(lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
if (lean_obj_tag(v_a_95_) == 0)
{
lean_object* v_k_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_105_; 
v_k_97_ = lean_ctor_get(v_a_95_, 0);
v_isSharedCheck_105_ = !lean_is_exclusive(v_a_95_);
if (v_isSharedCheck_105_ == 0)
{
v___x_99_ = v_a_95_;
v_isShared_100_ = v_isSharedCheck_105_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_k_97_);
lean_dec(v_a_95_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_105_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v___x_101_; lean_object* v___x_103_; 
v___x_101_ = lean_int_add(v_k_97_, v_a_96_);
lean_dec(v_k_97_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 0, v___x_101_);
v___x_103_ = v___x_99_;
goto v_reusejp_102_;
}
else
{
lean_object* v_reuseFailAlloc_104_; 
v_reuseFailAlloc_104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_104_, 0, v___x_101_);
v___x_103_ = v_reuseFailAlloc_104_;
goto v_reusejp_102_;
}
v_reusejp_102_:
{
return v___x_103_;
}
}
}
else
{
lean_object* v_k_106_; lean_object* v_d_107_; lean_object* v_v_108_; lean_object* v_p_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_117_; 
v_k_106_ = lean_ctor_get(v_a_95_, 0);
v_d_107_ = lean_ctor_get(v_a_95_, 1);
v_v_108_ = lean_ctor_get(v_a_95_, 2);
v_p_109_ = lean_ctor_get(v_a_95_, 3);
v_isSharedCheck_117_ = !lean_is_exclusive(v_a_95_);
if (v_isSharedCheck_117_ == 0)
{
v___x_111_ = v_a_95_;
v_isShared_112_ = v_isSharedCheck_117_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_p_109_);
lean_inc(v_v_108_);
lean_inc(v_d_107_);
lean_inc(v_k_106_);
lean_dec(v_a_95_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_117_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; lean_object* v___x_115_; 
v___x_113_ = l_Lean_Grind_CommRing_PPoly_append_addConst(v_p_109_, v_a_96_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 3, v___x_113_);
v___x_115_ = v___x_111_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_k_106_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v_d_107_);
lean_ctor_set(v_reuseFailAlloc_116_, 2, v_v_108_);
lean_ctor_set(v_reuseFailAlloc_116_, 3, v___x_113_);
v___x_115_ = v_reuseFailAlloc_116_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
return v___x_115_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_append_addConst___boxed(lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Lean_Grind_CommRing_PPoly_append_addConst(v_a_118_, v_a_119_);
lean_dec(v_a_119_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_append(lean_object* v_x_121_, lean_object* v_x_122_){
_start:
{
if (lean_obj_tag(v_x_121_) == 0)
{
lean_object* v_k_123_; lean_object* v___x_124_; 
v_k_123_ = lean_ctor_get(v_x_121_, 0);
lean_inc(v_k_123_);
lean_dec_ref_known(v_x_121_, 1);
v___x_124_ = l_Lean_Grind_CommRing_PPoly_append_addConst(v_x_122_, v_k_123_);
lean_dec(v_k_123_);
return v___x_124_;
}
else
{
lean_object* v_k_125_; lean_object* v_d_126_; lean_object* v_v_127_; lean_object* v_p_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_136_; 
v_k_125_ = lean_ctor_get(v_x_121_, 0);
v_d_126_ = lean_ctor_get(v_x_121_, 1);
v_v_127_ = lean_ctor_get(v_x_121_, 2);
v_p_128_ = lean_ctor_get(v_x_121_, 3);
v_isSharedCheck_136_ = !lean_is_exclusive(v_x_121_);
if (v_isSharedCheck_136_ == 0)
{
v___x_130_ = v_x_121_;
v_isShared_131_ = v_isSharedCheck_136_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_p_128_);
lean_inc(v_v_127_);
lean_inc(v_d_126_);
lean_inc(v_k_125_);
lean_dec(v_x_121_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_136_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_132_; lean_object* v___x_134_; 
v___x_132_ = l_Lean_Grind_CommRing_PPoly_append(v_p_128_, v_x_122_);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 3, v___x_132_);
v___x_134_ = v___x_130_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v_k_125_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v_d_126_);
lean_ctor_set(v_reuseFailAlloc_135_, 2, v_v_127_);
lean_ctor_set(v_reuseFailAlloc_135_, 3, v___x_132_);
v___x_134_ = v_reuseFailAlloc_135_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
return v___x_134_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_neg(lean_object* v_x_137_){
_start:
{
if (lean_obj_tag(v_x_137_) == 0)
{
lean_object* v_k_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_146_; 
v_k_138_ = lean_ctor_get(v_x_137_, 0);
v_isSharedCheck_146_ = !lean_is_exclusive(v_x_137_);
if (v_isSharedCheck_146_ == 0)
{
v___x_140_ = v_x_137_;
v_isShared_141_ = v_isSharedCheck_146_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_k_138_);
lean_dec(v_x_137_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_146_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v___x_142_; lean_object* v___x_144_; 
v___x_142_ = lean_int_neg(v_k_138_);
lean_dec(v_k_138_);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 0, v___x_142_);
v___x_144_ = v___x_140_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_142_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
return v___x_144_;
}
}
}
else
{
lean_object* v_k_147_; lean_object* v_d_148_; lean_object* v_v_149_; lean_object* v_p_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_159_; 
v_k_147_ = lean_ctor_get(v_x_137_, 0);
v_d_148_ = lean_ctor_get(v_x_137_, 1);
v_v_149_ = lean_ctor_get(v_x_137_, 2);
v_p_150_ = lean_ctor_get(v_x_137_, 3);
v_isSharedCheck_159_ = !lean_is_exclusive(v_x_137_);
if (v_isSharedCheck_159_ == 0)
{
v___x_152_ = v_x_137_;
v_isShared_153_ = v_isSharedCheck_159_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_p_150_);
lean_inc(v_v_149_);
lean_inc(v_d_148_);
lean_inc(v_k_147_);
lean_dec(v_x_137_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_159_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_157_; 
v___x_154_ = lean_int_neg(v_k_147_);
lean_dec(v_k_147_);
v___x_155_ = l_Lean_Grind_CommRing_PPoly_neg(v_p_150_);
if (v_isShared_153_ == 0)
{
lean_ctor_set(v___x_152_, 3, v___x_155_);
lean_ctor_set(v___x_152_, 0, v___x_154_);
v___x_157_ = v___x_152_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v___x_154_);
lean_ctor_set(v_reuseFailAlloc_158_, 1, v_d_148_);
lean_ctor_set(v_reuseFailAlloc_158_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_158_, 3, v___x_155_);
v___x_157_ = v_reuseFailAlloc_158_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
return v___x_157_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0_spec__0(lean_object* v_as_160_, size_t v_i_161_, size_t v_stop_162_, lean_object* v_b_163_){
_start:
{
uint8_t v___x_164_; 
v___x_164_ = lean_usize_dec_eq(v_i_161_, v_stop_162_);
if (v___x_164_ == 0)
{
size_t v___x_165_; size_t v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_165_ = ((size_t)1ULL);
v___x_166_ = lean_usize_sub(v_i_161_, v___x_165_);
v___x_167_ = lean_array_uget_borrowed(v_as_160_, v___x_166_);
v___x_168_ = l_Lean_Grind_CommRing_PPoly_norm1(v___x_167_);
v___x_169_ = lean_nat_add(v___x_168_, v_b_163_);
lean_dec(v_b_163_);
lean_dec(v___x_168_);
v_i_161_ = v___x_166_;
v_b_163_ = v___x_169_;
goto _start;
}
else
{
return v_b_163_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0_spec__0___boxed(lean_object* v_as_171_, lean_object* v_i_172_, lean_object* v_stop_173_, lean_object* v_b_174_){
_start:
{
size_t v_i_boxed_175_; size_t v_stop_boxed_176_; lean_object* v_res_177_; 
v_i_boxed_175_ = lean_unbox_usize(v_i_172_);
lean_dec(v_i_172_);
v_stop_boxed_176_ = lean_unbox_usize(v_stop_173_);
lean_dec(v_stop_173_);
v_res_177_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0_spec__0(v_as_171_, v_i_boxed_175_, v_stop_boxed_176_, v_b_174_);
lean_dec_ref(v_as_171_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0(lean_object* v_init_178_, lean_object* v_l_179_){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_180_ = lean_array_mk(v_l_179_);
v___x_181_ = lean_array_get_size(v___x_180_);
v___x_182_ = lean_unsigned_to_nat(0u);
v___x_183_ = lean_nat_dec_lt(v___x_182_, v___x_181_);
if (v___x_183_ == 0)
{
lean_dec_ref(v___x_180_);
return v_init_178_;
}
else
{
size_t v___x_184_; size_t v___x_185_; lean_object* v___x_186_; 
v___x_184_ = lean_usize_of_nat(v___x_181_);
v___x_185_ = ((size_t)0ULL);
v___x_186_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0_spec__0(v___x_180_, v___x_184_, v___x_185_, v_init_178_);
lean_dec_ref(v___x_180_);
return v___x_186_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_norm1List(lean_object* v_ps_187_){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_188_ = lean_unsigned_to_nat(0u);
v___x_189_ = l_List_foldrTR___at___00Lean_Grind_CommRing_PPoly_norm1List_spec__0(v___x_188_, v_ps_187_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_denoteG___redArg(lean_object* v_inst_190_, lean_object* v_g_191_, lean_object* v_x_192_){
_start:
{
if (lean_obj_tag(v_x_192_) == 0)
{
lean_object* v_intCast_193_; lean_object* v_k_194_; lean_object* v___x_195_; 
lean_dec(v_g_191_);
v_intCast_193_ = lean_ctor_get(v_inst_190_, 3);
lean_inc(v_intCast_193_);
lean_dec_ref(v_inst_190_);
v_k_194_ = lean_ctor_get(v_x_192_, 0);
lean_inc(v_k_194_);
lean_dec_ref_known(v_x_192_, 1);
v___x_195_ = lean_apply_1(v_intCast_193_, v_k_194_);
return v___x_195_;
}
else
{
lean_object* v_toSemiring_196_; lean_object* v_intCast_197_; lean_object* v_toAdd_198_; lean_object* v_toMul_199_; lean_object* v_k_200_; lean_object* v_v_201_; lean_object* v_p_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v_toSemiring_196_ = lean_ctor_get(v_inst_190_, 0);
v_intCast_197_ = lean_ctor_get(v_inst_190_, 3);
v_toAdd_198_ = lean_ctor_get(v_toSemiring_196_, 0);
lean_inc(v_toAdd_198_);
v_toMul_199_ = lean_ctor_get(v_toSemiring_196_, 1);
v_k_200_ = lean_ctor_get(v_x_192_, 0);
lean_inc(v_k_200_);
v_v_201_ = lean_ctor_get(v_x_192_, 2);
lean_inc(v_v_201_);
v_p_202_ = lean_ctor_get(v_x_192_, 3);
lean_inc_ref(v_p_202_);
lean_dec_ref_known(v_x_192_, 4);
lean_inc(v_intCast_197_);
v___x_203_ = lean_apply_1(v_intCast_197_, v_k_200_);
lean_inc(v_g_191_);
v___x_204_ = lean_apply_1(v_g_191_, v_v_201_);
lean_inc(v_toMul_199_);
v___x_205_ = lean_apply_2(v_toMul_199_, v___x_203_, v___x_204_);
v___x_206_ = l_Lean_Grind_CommRing_PPoly_denoteG___redArg(v_inst_190_, v_g_191_, v_p_202_);
v___x_207_ = lean_apply_2(v_toAdd_198_, v___x_205_, v___x_206_);
return v___x_207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_denoteG(lean_object* v_00_u03b1_208_, lean_object* v_inst_209_, lean_object* v_g_210_, lean_object* v_x_211_){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = l_Lean_Grind_CommRing_PPoly_denoteG___redArg(v_inst_209_, v_g_210_, v_x_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_scale(lean_object* v_k_213_, lean_object* v_x_214_){
_start:
{
if (lean_obj_tag(v_x_214_) == 0)
{
lean_object* v_k_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_223_; 
v_k_215_ = lean_ctor_get(v_x_214_, 0);
v_isSharedCheck_223_ = !lean_is_exclusive(v_x_214_);
if (v_isSharedCheck_223_ == 0)
{
v___x_217_ = v_x_214_;
v_isShared_218_ = v_isSharedCheck_223_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_k_215_);
lean_dec(v_x_214_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_223_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_219_ = lean_int_mul(v_k_213_, v_k_215_);
lean_dec(v_k_215_);
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 0, v___x_219_);
v___x_221_ = v___x_217_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_219_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
else
{
lean_object* v_k_224_; lean_object* v_d_225_; lean_object* v_v_226_; lean_object* v_p_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_236_; 
v_k_224_ = lean_ctor_get(v_x_214_, 0);
v_d_225_ = lean_ctor_get(v_x_214_, 1);
v_v_226_ = lean_ctor_get(v_x_214_, 2);
v_p_227_ = lean_ctor_get(v_x_214_, 3);
v_isSharedCheck_236_ = !lean_is_exclusive(v_x_214_);
if (v_isSharedCheck_236_ == 0)
{
v___x_229_ = v_x_214_;
v_isShared_230_ = v_isSharedCheck_236_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_p_227_);
lean_inc(v_v_226_);
lean_inc(v_d_225_);
lean_inc(v_k_224_);
lean_dec(v_x_214_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_236_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
v___x_231_ = lean_int_mul(v_k_213_, v_k_224_);
lean_dec(v_k_224_);
v___x_232_ = l_Lean_Grind_CommRing_PPoly_scale(v_k_213_, v_p_227_);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 3, v___x_232_);
lean_ctor_set(v___x_229_, 0, v___x_231_);
v___x_234_ = v___x_229_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_d_225_);
lean_ctor_set(v_reuseFailAlloc_235_, 2, v_v_226_);
lean_ctor_set(v_reuseFailAlloc_235_, 3, v___x_232_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_scale___boxed(lean_object* v_k_237_, lean_object* v_x_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l_Lean_Grind_CommRing_PPoly_scale(v_k_237_, v_x_238_);
lean_dec(v_k_237_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Expr_evalConst_spec__0(lean_object* v_a_240_){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = lean_nat_to_int(v_a_240_);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_evalConst(lean_object* v_x_242_){
_start:
{
switch(lean_obj_tag(v_x_242_))
{
case 1:
{
lean_object* v_k_243_; lean_object* v___x_244_; 
v_k_243_ = lean_ctor_get(v_x_242_, 0);
lean_inc(v_k_243_);
lean_dec_ref_known(v_x_242_, 1);
v___x_244_ = lean_nat_to_int(v_k_243_);
return v___x_244_;
}
case 3:
{
lean_object* v___x_245_; 
lean_dec_ref_known(v_x_242_, 1);
v___x_245_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_coeff___closed__0, &l_Lean_Grind_CommRing_PPoly_coeff___closed__0_once, _init_l_Lean_Grind_CommRing_PPoly_coeff___closed__0);
return v___x_245_;
}
case 4:
{
lean_object* v_a_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v_a_246_ = lean_ctor_get(v_x_242_, 0);
lean_inc_ref(v_a_246_);
lean_dec_ref_known(v_x_242_, 1);
v___x_247_ = l_Lean_Grind_CommRing_Expr_evalConst(v_a_246_);
v___x_248_ = lean_int_neg(v___x_247_);
lean_dec(v___x_247_);
return v___x_248_;
}
case 5:
{
lean_object* v_a_249_; lean_object* v_b_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v_a_249_ = lean_ctor_get(v_x_242_, 0);
lean_inc_ref(v_a_249_);
v_b_250_ = lean_ctor_get(v_x_242_, 1);
lean_inc_ref(v_b_250_);
lean_dec_ref_known(v_x_242_, 2);
v___x_251_ = l_Lean_Grind_CommRing_Expr_evalConst(v_a_249_);
v___x_252_ = l_Lean_Grind_CommRing_Expr_evalConst(v_b_250_);
v___x_253_ = lean_int_add(v___x_251_, v___x_252_);
lean_dec(v___x_252_);
lean_dec(v___x_251_);
return v___x_253_;
}
case 6:
{
lean_object* v_a_254_; lean_object* v_b_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v_a_254_ = lean_ctor_get(v_x_242_, 0);
lean_inc_ref(v_a_254_);
v_b_255_ = lean_ctor_get(v_x_242_, 1);
lean_inc_ref(v_b_255_);
lean_dec_ref_known(v_x_242_, 2);
v___x_256_ = l_Lean_Grind_CommRing_Expr_evalConst(v_a_254_);
v___x_257_ = l_Lean_Grind_CommRing_Expr_evalConst(v_b_255_);
v___x_258_ = lean_int_sub(v___x_256_, v___x_257_);
lean_dec(v___x_257_);
lean_dec(v___x_256_);
return v___x_258_;
}
case 7:
{
lean_object* v_a_259_; lean_object* v_b_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v_a_259_ = lean_ctor_get(v_x_242_, 0);
lean_inc_ref(v_a_259_);
v_b_260_ = lean_ctor_get(v_x_242_, 1);
lean_inc_ref(v_b_260_);
lean_dec_ref_known(v_x_242_, 2);
v___x_261_ = l_Lean_Grind_CommRing_Expr_evalConst(v_a_259_);
v___x_262_ = l_Lean_Grind_CommRing_Expr_evalConst(v_b_260_);
v___x_263_ = lean_int_mul(v___x_261_, v___x_262_);
lean_dec(v___x_262_);
lean_dec(v___x_261_);
return v___x_263_;
}
case 8:
{
lean_object* v_a_264_; lean_object* v_k_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v_a_264_ = lean_ctor_get(v_x_242_, 0);
lean_inc_ref(v_a_264_);
v_k_265_ = lean_ctor_get(v_x_242_, 1);
lean_inc(v_k_265_);
lean_dec_ref_known(v_x_242_, 2);
v___x_266_ = l_Lean_Grind_CommRing_Expr_evalConst(v_a_264_);
v___x_267_ = l_Int_pow(v___x_266_, v_k_265_);
lean_dec(v_k_265_);
lean_dec(v___x_266_);
return v___x_267_;
}
default: 
{
lean_object* v_k_268_; 
v_k_268_ = lean_ctor_get(v_x_242_, 0);
lean_inc(v_k_268_);
lean_dec_ref(v_x_242_);
return v_k_268_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_linVal___redArg(lean_object* v_inst_269_, lean_object* v_f_270_, lean_object* v_v_271_){
_start:
{
lean_object* v_toSemiring_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v_toSemiring_272_ = lean_ctor_get(v_inst_269_, 0);
lean_inc_ref(v_toSemiring_272_);
lean_dec_ref(v_inst_269_);
v___x_273_ = lean_unsigned_to_nat(0u);
v___x_274_ = lean_nat_dec_eq(v_v_271_, v___x_273_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
lean_dec_ref(v_toSemiring_272_);
v___x_275_ = lean_unsigned_to_nat(1u);
v___x_276_ = lean_nat_sub(v_v_271_, v___x_275_);
v___x_277_ = lean_apply_1(v_f_270_, v___x_276_);
return v___x_277_;
}
else
{
lean_object* v_ofNat_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
lean_dec(v_f_270_);
v_ofNat_278_ = lean_ctor_get(v_toSemiring_272_, 3);
lean_inc(v_ofNat_278_);
lean_dec_ref(v_toSemiring_272_);
v___x_279_ = lean_unsigned_to_nat(1u);
v___x_280_ = lean_apply_1(v_ofNat_278_, v___x_279_);
return v___x_280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_linVal___redArg___boxed(lean_object* v_inst_281_, lean_object* v_f_282_, lean_object* v_v_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_Lean_Grind_CommRing_PPoly_linVal___redArg(v_inst_281_, v_f_282_, v_v_283_);
lean_dec(v_v_283_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_linVal(lean_object* v_00_u03b1_285_, lean_object* v_inst_286_, lean_object* v_f_287_, lean_object* v_v_288_){
_start:
{
lean_object* v___x_289_; 
v___x_289_ = l_Lean_Grind_CommRing_PPoly_linVal___redArg(v_inst_286_, v_f_287_, v_v_288_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_linVal___boxed(lean_object* v_00_u03b1_290_, lean_object* v_inst_291_, lean_object* v_f_292_, lean_object* v_v_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_Grind_CommRing_PPoly_linVal(v_00_u03b1_290_, v_inst_291_, v_f_292_, v_v_293_);
lean_dec(v_v_293_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorIdx___impl(lean_object* v_x_295_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = lean_obj_tag_nat(v_x_295_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorIdx___impl___boxed(lean_object* v_x_297_){
_start:
{
lean_object* v_res_298_; 
v_res_298_ = l_Lean_Grind_CommRing_KList_ctorIdx___impl(v_x_297_);
lean_dec(v_x_297_);
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorElim___redArg(lean_object* v_t_299_, lean_object* v_k_300_){
_start:
{
if (lean_obj_tag(v_t_299_) == 0)
{
return v_k_300_;
}
else
{
lean_object* v_k_301_; lean_object* v_m_302_; lean_object* v_q_303_; lean_object* v_ls_304_; lean_object* v___x_305_; 
v_k_301_ = lean_ctor_get(v_t_299_, 0);
lean_inc(v_k_301_);
v_m_302_ = lean_ctor_get(v_t_299_, 1);
lean_inc(v_m_302_);
v_q_303_ = lean_ctor_get(v_t_299_, 2);
lean_inc_ref(v_q_303_);
v_ls_304_ = lean_ctor_get(v_t_299_, 3);
lean_inc(v_ls_304_);
lean_dec_ref_known(v_t_299_, 4);
v___x_305_ = lean_apply_4(v_k_300_, v_k_301_, v_m_302_, v_q_303_, v_ls_304_);
return v___x_305_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorElim(lean_object* v_motive_306_, lean_object* v_ctorIdx_307_, lean_object* v_t_308_, lean_object* v_h_309_, lean_object* v_k_310_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l_Lean_Grind_CommRing_KList_ctorElim___redArg(v_t_308_, v_k_310_);
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_ctorElim___boxed(lean_object* v_motive_312_, lean_object* v_ctorIdx_313_, lean_object* v_t_314_, lean_object* v_h_315_, lean_object* v_k_316_){
_start:
{
lean_object* v_res_317_; 
v_res_317_ = l_Lean_Grind_CommRing_KList_ctorElim(v_motive_312_, v_ctorIdx_313_, v_t_314_, v_h_315_, v_k_316_);
lean_dec(v_ctorIdx_313_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_nil_elim___redArg(lean_object* v_t_318_, lean_object* v_nil_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_Grind_CommRing_KList_ctorElim___redArg(v_t_318_, v_nil_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_nil_elim(lean_object* v_motive_321_, lean_object* v_t_322_, lean_object* v_h_323_, lean_object* v_nil_324_){
_start:
{
lean_object* v___x_325_; 
v___x_325_ = l_Lean_Grind_CommRing_KList_ctorElim___redArg(v_t_322_, v_nil_324_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_cons_elim___redArg(lean_object* v_t_326_, lean_object* v_cons_327_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l_Lean_Grind_CommRing_KList_ctorElim___redArg(v_t_326_, v_cons_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_KList_cons_elim(lean_object* v_motive_329_, lean_object* v_t_330_, lean_object* v_h_331_, lean_object* v_cons_332_){
_start:
{
lean_object* v___x_333_; 
v___x_333_ = l_Lean_Grind_CommRing_KList_ctorElim___redArg(v_t_330_, v_cons_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorIdx___impl(lean_object* v_x_334_){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = lean_obj_tag_nat(v_x_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorIdx___impl___boxed(lean_object* v_x_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_Lean_Grind_CommRing_MList_ctorIdx___impl(v_x_336_);
lean_dec(v_x_336_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorElim___redArg(lean_object* v_t_338_, lean_object* v_k_339_){
_start:
{
if (lean_obj_tag(v_t_338_) == 0)
{
return v_k_339_;
}
else
{
lean_object* v_M_340_; lean_object* v_q_341_; lean_object* v_ls_342_; lean_object* v___x_343_; 
v_M_340_ = lean_ctor_get(v_t_338_, 0);
lean_inc_ref(v_M_340_);
v_q_341_ = lean_ctor_get(v_t_338_, 1);
lean_inc_ref(v_q_341_);
v_ls_342_ = lean_ctor_get(v_t_338_, 2);
lean_inc(v_ls_342_);
lean_dec_ref_known(v_t_338_, 3);
v___x_343_ = lean_apply_3(v_k_339_, v_M_340_, v_q_341_, v_ls_342_);
return v___x_343_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorElim(lean_object* v_motive_344_, lean_object* v_ctorIdx_345_, lean_object* v_t_346_, lean_object* v_h_347_, lean_object* v_k_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l_Lean_Grind_CommRing_MList_ctorElim___redArg(v_t_346_, v_k_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_ctorElim___boxed(lean_object* v_motive_350_, lean_object* v_ctorIdx_351_, lean_object* v_t_352_, lean_object* v_h_353_, lean_object* v_k_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l_Lean_Grind_CommRing_MList_ctorElim(v_motive_350_, v_ctorIdx_351_, v_t_352_, v_h_353_, v_k_354_);
lean_dec(v_ctorIdx_351_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_nil_elim___redArg(lean_object* v_t_356_, lean_object* v_nil_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Lean_Grind_CommRing_MList_ctorElim___redArg(v_t_356_, v_nil_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_nil_elim(lean_object* v_motive_359_, lean_object* v_t_360_, lean_object* v_h_361_, lean_object* v_nil_362_){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = l_Lean_Grind_CommRing_MList_ctorElim___redArg(v_t_360_, v_nil_362_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_cons_elim___redArg(lean_object* v_t_364_, lean_object* v_cons_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Lean_Grind_CommRing_MList_ctorElim___redArg(v_t_364_, v_cons_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_MList_cons_elim(lean_object* v_motive_367_, lean_object* v_t_368_, lean_object* v_h_369_, lean_object* v_cons_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l_Lean_Grind_CommRing_MList_ctorElim___redArg(v_t_368_, v_cons_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_mulTermTL(lean_object* v_k_372_, lean_object* v_d_373_, lean_object* v_v_374_, lean_object* v_x_375_){
_start:
{
if (lean_obj_tag(v_x_375_) == 0)
{
lean_object* v_k_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v_k_376_ = lean_ctor_get(v_x_375_, 0);
lean_inc(v_k_376_);
lean_dec_ref_known(v_x_375_, 1);
v___x_377_ = lean_int_mul(v_k_372_, v_k_376_);
lean_dec(v_k_376_);
v___x_378_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_removeCode___closed__0, &l_Lean_Grind_CommRing_PPoly_removeCode___closed__0_once, _init_l_Lean_Grind_CommRing_PPoly_removeCode___closed__0);
v___x_379_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_379_, 0, v___x_377_);
lean_ctor_set(v___x_379_, 1, v_d_373_);
lean_ctor_set(v___x_379_, 2, v_v_374_);
lean_ctor_set(v___x_379_, 3, v___x_378_);
return v___x_379_;
}
else
{
lean_object* v_k_380_; lean_object* v_d_381_; lean_object* v_v_382_; lean_object* v_p_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_394_; 
v_k_380_ = lean_ctor_get(v_x_375_, 0);
v_d_381_ = lean_ctor_get(v_x_375_, 1);
v_v_382_ = lean_ctor_get(v_x_375_, 2);
v_p_383_ = lean_ctor_get(v_x_375_, 3);
v_isSharedCheck_394_ = !lean_is_exclusive(v_x_375_);
if (v_isSharedCheck_394_ == 0)
{
v___x_385_ = v_x_375_;
v_isShared_386_ = v_isSharedCheck_394_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_p_383_);
lean_inc(v_v_382_);
lean_inc(v_d_381_);
lean_inc(v_k_380_);
lean_dec(v_x_375_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_394_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_387_ = lean_int_mul(v_k_372_, v_k_380_);
lean_dec(v_k_380_);
v___x_388_ = lean_nat_add(v_d_373_, v_d_381_);
lean_dec(v_d_381_);
v___x_389_ = lean_nat_add(v_v_374_, v_v_382_);
lean_dec(v_v_382_);
v___x_390_ = l_Lean_Grind_CommRing_PPoly_mulTermTL(v_k_372_, v_d_373_, v_v_374_, v_p_383_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 3, v___x_390_);
lean_ctor_set(v___x_385_, 2, v___x_389_);
lean_ctor_set(v___x_385_, 1, v___x_388_);
lean_ctor_set(v___x_385_, 0, v___x_387_);
v___x_392_ = v___x_385_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_393_, 3, v___x_390_);
v___x_392_ = v_reuseFailAlloc_393_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
return v___x_392_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_mulTermTL___boxed(lean_object* v_k_395_, lean_object* v_d_396_, lean_object* v_v_397_, lean_object* v_x_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_Lean_Grind_CommRing_PPoly_mulTermTL(v_k_395_, v_d_396_, v_v_397_, v_x_398_);
lean_dec(v_k_395_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_mulTL(lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
if (lean_obj_tag(v_x_400_) == 0)
{
lean_object* v_k_402_; lean_object* v___x_403_; 
v_k_402_ = lean_ctor_get(v_x_400_, 0);
lean_inc(v_k_402_);
lean_dec_ref_known(v_x_400_, 1);
v___x_403_ = l_Lean_Grind_CommRing_PPoly_scale(v_k_402_, v_x_401_);
lean_dec(v_k_402_);
return v___x_403_;
}
else
{
lean_object* v_k_404_; lean_object* v_d_405_; lean_object* v_v_406_; lean_object* v_p_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v_k_404_ = lean_ctor_get(v_x_400_, 0);
lean_inc(v_k_404_);
v_d_405_ = lean_ctor_get(v_x_400_, 1);
lean_inc(v_d_405_);
v_v_406_ = lean_ctor_get(v_x_400_, 2);
lean_inc(v_v_406_);
v_p_407_ = lean_ctor_get(v_x_400_, 3);
lean_inc_ref(v_p_407_);
lean_dec_ref_known(v_x_400_, 4);
lean_inc_ref(v_x_401_);
v___x_408_ = l_Lean_Grind_CommRing_PPoly_mulTermTL(v_k_404_, v_d_405_, v_v_406_, v_x_401_);
lean_dec(v_k_404_);
v___x_409_ = l_Lean_Grind_CommRing_PPoly_mulTL(v_p_407_, v_x_401_);
v___x_410_ = l_Lean_Grind_CommRing_PPoly_append(v___x_408_, v___x_409_);
return v___x_410_;
}
}
}
static lean_object* _init_l_Lean_Grind_CommRing_PPoly_powTL___closed__0(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = lean_unsigned_to_nat(1u);
v___x_412_ = lean_nat_to_int(v___x_411_);
return v___x_412_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_PPoly_powTL___closed__1(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_powTL___closed__0, &l_Lean_Grind_CommRing_PPoly_powTL___closed__0_once, _init_l_Lean_Grind_CommRing_PPoly_powTL___closed__0);
v___x_414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_powTL(lean_object* v_p_415_, lean_object* v_x_416_){
_start:
{
lean_object* v_zero_417_; uint8_t v_isZero_418_; 
v_zero_417_ = lean_unsigned_to_nat(0u);
v_isZero_418_ = lean_nat_dec_eq(v_x_416_, v_zero_417_);
if (v_isZero_418_ == 1)
{
lean_object* v___x_419_; 
lean_dec_ref(v_p_415_);
v___x_419_ = lean_obj_once(&l_Lean_Grind_CommRing_PPoly_powTL___closed__1, &l_Lean_Grind_CommRing_PPoly_powTL___closed__1_once, _init_l_Lean_Grind_CommRing_PPoly_powTL___closed__1);
return v___x_419_;
}
else
{
lean_object* v_one_420_; lean_object* v_n_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v_one_420_ = lean_unsigned_to_nat(1u);
v_n_421_ = lean_nat_sub(v_x_416_, v_one_420_);
lean_inc_ref(v_p_415_);
v___x_422_ = l_Lean_Grind_CommRing_PPoly_powTL(v_p_415_, v_n_421_);
lean_dec(v_n_421_);
v___x_423_ = l_Lean_Grind_CommRing_PPoly_mulTL(v___x_422_, v_p_415_);
return v___x_423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PPoly_powTL___boxed(lean_object* v_p_424_, lean_object* v_x_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_Lean_Grind_CommRing_PPoly_powTL(v_p_424_, v_x_425_);
lean_dec(v_x_425_);
return v_res_426_;
}
}
lean_object* runtime_initialize_Init_Grind_Ring_Packed(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ring_FieldSolver(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Bitwise_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Impl(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Grind_Ring_Kronecker(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Ring_Packed(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring_FieldSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Grind_Ring_Kronecker(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Ring_Packed(uint8_t builtin);
lean_object* initialize_Init_Grind_Ring_FieldSolver(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Order(uint8_t builtin);
lean_object* initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Bitwise_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Impl(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Grind_Ring_Kronecker(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Ring_Packed(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ring_FieldSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring_Kronecker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Grind_Ring_Kronecker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Grind_Ring_Kronecker(builtin);
}
#ifdef __cplusplus
}
#endif
