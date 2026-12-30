// Lean compiler output
// Module: Lean.Meta.ProdN
// Imports: public import Lean.Meta.InferType import Lean.Meta.DecLevel import Init.Data.Range.Polymorphic.Iterators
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getDecLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelMax(lean_object*, lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prod"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkProdN___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PUnit"};
static const lean_object* l_Lean_Meta_mkProdN___closed__0 = (const lean_object*)&l_Lean_Meta_mkProdN___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkProdN___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkProdN___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_object* l_Lean_Meta_mkProdN___closed__1 = (const lean_object*)&l_Lean_Meta_mkProdN___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProdN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProdN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(117, 121, 37, 123, 104, 28, 189, 89)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkProdMkN___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l_Lean_Meta_mkProdMkN___closed__0 = (const lean_object*)&l_Lean_Meta_mkProdMkN___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkProdMkN___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkProdN___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_ctor_object l_Lean_Meta_mkProdMkN___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkProdMkN___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkProdMkN___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 91, 82, 196, 249, 72, 203, 194)}};
static const lean_object* l_Lean_Meta_mkProdMkN___closed__1 = (const lean_object*)&l_Lean_Meta_mkProdMkN___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProdMkN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProdMkN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getProdFields_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getProdFields_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getProdFields___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Internal error: Expected Prod, got "};
static const lean_object* l_Lean_Meta_getProdFields___closed__0 = (const lean_object*)&l_Lean_Meta_getProdFields___closed__0_value;
static lean_once_cell_t l_Lean_Meta_getProdFields___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getProdFields___closed__1;
static const lean_string_object l_Lean_Meta_getProdFields___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " of type "};
static const lean_object* l_Lean_Meta_getProdFields___closed__2 = (const lean_object*)&l_Lean_Meta_getProdFields___closed__2_value;
static lean_once_cell_t l_Lean_Meta_getProdFields___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getProdFields___closed__3;
static const lean_string_object l_Lean_Meta_getProdFields___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fst"};
static const lean_object* l_Lean_Meta_getProdFields___closed__4 = (const lean_object*)&l_Lean_Meta_getProdFields___closed__4_value;
static const lean_ctor_object l_Lean_Meta_getProdFields___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l_Lean_Meta_getProdFields___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getProdFields___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_getProdFields___closed__4_value),LEAN_SCALAR_PTR_LITERAL(170, 44, 236, 58, 247, 164, 254, 114)}};
static const lean_object* l_Lean_Meta_getProdFields___closed__5 = (const lean_object*)&l_Lean_Meta_getProdFields___closed__5_value;
static const lean_string_object l_Lean_Meta_getProdFields___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "snd"};
static const lean_object* l_Lean_Meta_getProdFields___closed__6 = (const lean_object*)&l_Lean_Meta_getProdFields___closed__6_value;
static const lean_ctor_object l_Lean_Meta_getProdFields___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l_Lean_Meta_getProdFields___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getProdFields___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_getProdFields___closed__6_value),LEAN_SCALAR_PTR_LITERAL(35, 40, 163, 84, 60, 49, 151, 224)}};
static const lean_object* l_Lean_Meta_getProdFields___closed__7 = (const lean_object*)&l_Lean_Meta_getProdFields___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getProdFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getProdFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg(lean_object* v_upperBound_4_, lean_object* v_a_5_, lean_object* v_b_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
uint8_t v___x_12_; 
v___x_12_ = lean_nat_dec_lt(v_a_5_, v_upperBound_4_);
if (v___x_12_ == 0)
{
uint8_t v_tag_13_; 
lean_dec(v_a_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v_b_6_, v_tag_13_};
return _res;
}
else
{
lean_object* v_snd_14_; lean_object* v_fst_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_51_; 
v_snd_14_ = lean_ctor_get(v_b_6_, 1);
v_fst_15_ = lean_ctor_get(v_b_6_, 0);
v_isSharedCheck_51_ = !lean_is_exclusive(v_b_6_);
if (v_isSharedCheck_51_ == 0)
{
v___x_17_ = v_b_6_;
v_isShared_18_ = v_isSharedCheck_51_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_snd_14_);
lean_inc(v_fst_15_);
lean_dec(v_b_6_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_51_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v_fst_19_; lean_object* v_snd_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_50_; 
v_fst_19_ = lean_ctor_get(v_snd_14_, 0);
v_snd_20_ = lean_ctor_get(v_snd_14_, 1);
v_isSharedCheck_50_ = !lean_is_exclusive(v_snd_14_);
if (v_isSharedCheck_50_ == 0)
{
v___x_22_ = v_snd_14_;
v_isShared_23_ = v_isSharedCheck_50_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_snd_20_);
lean_inc(v_fst_19_);
lean_dec(v_snd_14_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_50_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___y_29_; uint8_t v___y_30_; 
v___x_24_ = l_Lean_instInhabitedExpr;
v___x_25_ = lean_array_get_size(v_snd_20_);
v___x_26_ = lean_unsigned_to_nat(1u);
v___x_27_ = lean_nat_sub(v___x_25_, v___x_26_);
v___x_28_ = lean_array_get_borrowed(v___x_24_, v_snd_20_, v___x_27_);
lean_dec(v___x_27_);
lean_inc(v___x_28_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v___x_28_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
v___y_29_ = _res.v0;
v___y_30_ = _res.v1;
}
if (v___y_30_ == 0)
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_41_; 
v___x_31_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__1));
v___x_32_ = lean_box(0);
lean_inc(v_fst_19_);
v___x_33_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_33_, 0, v_fst_19_);
lean_ctor_set(v___x_33_, 1, v___x_32_);
lean_inc(v___y_29_);
v___x_34_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_34_, 0, v___y_29_);
lean_ctor_set(v___x_34_, 1, v___x_33_);
v___x_35_ = l_Lean_mkConst(v___x_31_, v___x_34_);
lean_inc(v___x_28_);
v___x_36_ = l_Lean_mkAppB(v___x_35_, v___x_28_, v_fst_15_);
v___x_37_ = l_Lean_mkLevelMax(v_fst_19_, v___y_29_);
v___x_38_ = l_Lean_Level_normalize(v___x_37_);
lean_dec(v___x_37_);
v___x_39_ = lean_array_pop(v_snd_20_);
if (v_isShared_23_ == 0)
{
lean_ctor_set(v___x_22_, 1, v___x_39_);
lean_ctor_set(v___x_22_, 0, v___x_38_);
v___x_41_ = v___x_22_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_48_; 
v_reuseFailAlloc_48_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_48_, 0, v___x_38_);
lean_ctor_set(v_reuseFailAlloc_48_, 1, v___x_39_);
v___x_41_ = v_reuseFailAlloc_48_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
lean_object* v___x_43_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 1, v___x_41_);
lean_ctor_set(v___x_17_, 0, v___x_36_);
v___x_43_ = v___x_17_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_47_, 1, v___x_41_);
v___x_43_ = v_reuseFailAlloc_47_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
lean_object* v___x_44_; 
v___x_44_ = lean_nat_add(v_a_5_, v___x_26_);
lean_dec(v_a_5_);
v_a_5_ = v___x_44_;
v_b_6_ = v___x_43_;
goto _start;
}
}
}
else
{
uint8_t v_tag_49_; 
lean_del_object(v___x_22_);
lean_dec(v_snd_20_);
lean_dec(v_fst_19_);
lean_del_object(v___x_17_);
lean_dec(v_fst_15_);
lean_dec(v_a_5_);
v_tag_49_ = 1;
struct lean_results_1 _res = {v___y_29_, v_tag_49_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___boxed(lean_object* v_upperBound_52_, lean_object* v_a_53_, lean_object* v_b_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg(v_upperBound_52_, v_a_53_, v_b_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec(v_upperBound_52_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProdN(lean_object* v_ts_64_, lean_object* v_u_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v___x_73_; 
v___x_71_ = lean_unsigned_to_nat(0u);
v___x_72_ = lean_array_get_size(v_ts_64_);
v___x_73_ = lean_nat_dec_lt(v___x_71_, v___x_72_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v_tag_79_; 
lean_dec_ref(v_ts_64_);
v___x_74_ = ((lean_object*)(l_Lean_Meta_mkProdN___closed__1));
v___x_75_ = l_Lean_Level_succ___override(v_u_65_);
v___x_76_ = lean_box(0);
v___x_77_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_75_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = l_Lean_mkConst(v___x_74_, v___x_77_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
else
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v_tupleTy_82_; lean_object* v___y_83_; uint8_t v___y_84_; 
lean_dec(v_u_65_);
v___x_80_ = lean_unsigned_to_nat(1u);
v___x_81_ = lean_nat_sub(v___x_72_, v___x_80_);
v_tupleTy_82_ = lean_array_fget(v_ts_64_, v___x_81_);
lean_dec(v___x_81_);
lean_inc(v_tupleTy_82_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_tupleTy_82_, v_a_66_, v_a_67_, v_a_68_, v_a_69_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
if (v___y_84_ == 0)
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___y_89_; uint8_t v___y_90_; 
v___x_85_ = lean_array_pop(v_ts_64_);
v___x_86_ = lean_array_get_size(v___x_85_);
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v___y_83_);
lean_ctor_set(v___x_87_, 1, v___x_85_);
v___x_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_88_, 0, v_tupleTy_82_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg(v___x_86_, v___x_71_, v___x_88_, v_a_66_, v_a_67_, v_a_68_, v_a_69_);
v___y_89_ = _res.v0;
v___y_90_ = _res.v1;
}
if (v___y_90_ == 0)
{
lean_object* v_fst_91_; uint8_t v_tag_92_; 
v_fst_91_ = lean_ctor_get(v___y_89_, 0);
lean_inc(v_fst_91_);
lean_dec(v___y_89_);
v_tag_92_ = 0;
struct lean_results_1 _res = {v_fst_91_, v_tag_92_};
return _res;
}
else
{
uint8_t v_tag_93_; 
v_tag_93_ = 1;
struct lean_results_1 _res = {v___y_89_, v_tag_93_};
return _res;
}
}
else
{
uint8_t v_tag_94_; 
lean_dec(v_tupleTy_82_);
lean_dec_ref(v_ts_64_);
v_tag_94_ = 1;
struct lean_results_1 _res = {v___y_83_, v_tag_94_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProdN___boxed(lean_object* v_ts_95_, lean_object* v_u_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkProdN(v_ts_95_, v_u_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v_a_100_);
lean_dec_ref(v_a_99_);
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
return v_res_102_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0(lean_object* v_upperBound_103_, lean_object* v_inst_104_, lean_object* v_R_105_, lean_object* v_a_106_, lean_object* v_b_107_, lean_object* v_c_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg(v_upperBound_103_, v_a_106_, v_b_107_, v___y_109_, v___y_110_, v___y_111_, v___y_112_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___boxed(lean_object* v_upperBound_116_, lean_object* v_inst_117_, lean_object* v_R_118_, lean_object* v_a_119_, lean_object* v_b_120_, lean_object* v_c_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0(v_upperBound_116_, v_inst_117_, v_R_118_, v_a_119_, v_b_120_, v_c_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
lean_dec(v_upperBound_116_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg(lean_object* v_upperBound_132_, lean_object* v_a_133_, lean_object* v_b_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
uint8_t v___x_140_; 
v___x_140_ = lean_nat_dec_lt(v_a_133_, v_upperBound_132_);
if (v___x_140_ == 0)
{
uint8_t v_tag_141_; 
lean_dec(v_a_133_);
v_tag_141_ = 0;
struct lean_results_1 _res = {v_b_134_, v_tag_141_};
return _res;
}
else
{
lean_object* v_snd_142_; lean_object* v_snd_143_; lean_object* v_fst_144_; lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_196_; 
v_snd_142_ = lean_ctor_get(v_b_134_, 1);
lean_inc(v_snd_142_);
v_snd_143_ = lean_ctor_get(v_snd_142_, 1);
lean_inc(v_snd_143_);
v_fst_144_ = lean_ctor_get(v_b_134_, 0);
v_isSharedCheck_196_ = !lean_is_exclusive(v_b_134_);
if (v_isSharedCheck_196_ == 0)
{
lean_object* v_unused_197_; 
v_unused_197_ = lean_ctor_get(v_b_134_, 1);
lean_dec(v_unused_197_);
v___x_146_ = v_b_134_;
v_isShared_147_ = v_isSharedCheck_196_;
goto v_resetjp_145_;
}
else
{
lean_inc(v_fst_144_);
lean_dec(v_b_134_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_196_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
lean_object* v_fst_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_194_; 
v_fst_148_ = lean_ctor_get(v_snd_142_, 0);
v_isSharedCheck_194_ = !lean_is_exclusive(v_snd_142_);
if (v_isSharedCheck_194_ == 0)
{
lean_object* v_unused_195_; 
v_unused_195_ = lean_ctor_get(v_snd_142_, 1);
lean_dec(v_unused_195_);
v___x_150_ = v_snd_142_;
v_isShared_151_ = v_isSharedCheck_194_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_fst_148_);
lean_dec(v_snd_142_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_194_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v_fst_152_; lean_object* v_snd_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_193_; 
v_fst_152_ = lean_ctor_get(v_snd_143_, 0);
v_snd_153_ = lean_ctor_get(v_snd_143_, 1);
v_isSharedCheck_193_ = !lean_is_exclusive(v_snd_143_);
if (v_isSharedCheck_193_ == 0)
{
v___x_155_ = v_snd_143_;
v_isShared_156_ = v_isSharedCheck_193_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_snd_153_);
lean_inc(v_fst_152_);
lean_dec(v_snd_143_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_193_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_157_ = l_Lean_instInhabitedExpr;
v___x_158_ = lean_array_get_size(v_snd_153_);
v___x_159_ = lean_unsigned_to_nat(1u);
v___x_160_ = lean_nat_sub(v___x_158_, v___x_159_);
v___x_161_ = lean_array_get_borrowed(v___x_157_, v_snd_153_, v___x_160_);
lean_dec(v___x_160_);
lean_inc(v___x_161_);
v___x_162_ = lean_infer_type(v___x_161_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
if (lean_ptr_tag(v___x_162_) == 0)
{
lean_object* v_a_163_; lean_object* v___y_164_; uint8_t v___y_165_; 
v_a_163_ = lean_ctor_get(v___x_162_, 0);
lean_inc_n(v_a_163_, 2);
lean_dec_ref_known(v___x_162_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_a_163_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
v___y_164_ = _res.v0;
v___y_165_ = _res.v1;
}
if (v___y_165_ == 0)
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_179_; 
v___x_166_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___closed__1));
v___x_167_ = lean_box(0);
lean_inc(v_fst_152_);
v___x_168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_168_, 0, v_fst_152_);
lean_ctor_set(v___x_168_, 1, v___x_167_);
lean_inc(v___y_164_);
v___x_169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_169_, 0, v___y_164_);
lean_ctor_set(v___x_169_, 1, v___x_168_);
lean_inc_ref(v___x_169_);
v___x_170_ = l_Lean_mkConst(v___x_166_, v___x_169_);
lean_inc(v___x_161_);
lean_inc(v_fst_148_);
lean_inc(v_a_163_);
v___x_171_ = l_Lean_mkApp4(v___x_170_, v_a_163_, v_fst_148_, v___x_161_, v_fst_144_);
v___x_172_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__1));
v___x_173_ = l_Lean_mkConst(v___x_172_, v___x_169_);
v___x_174_ = l_Lean_mkAppB(v___x_173_, v_a_163_, v_fst_148_);
v___x_175_ = l_Lean_mkLevelMax(v_fst_152_, v___y_164_);
v___x_176_ = l_Lean_Level_normalize(v___x_175_);
lean_dec(v___x_175_);
v___x_177_ = lean_array_pop(v_snd_153_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 1, v___x_177_);
lean_ctor_set(v___x_155_, 0, v___x_176_);
v___x_179_ = v___x_155_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_176_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v___x_177_);
v___x_179_ = v_reuseFailAlloc_189_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
lean_object* v___x_181_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v___x_179_);
lean_ctor_set(v___x_150_, 0, v___x_174_);
v___x_181_ = v___x_150_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v___x_179_);
v___x_181_ = v_reuseFailAlloc_188_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
lean_object* v___x_183_; 
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 1, v___x_181_);
lean_ctor_set(v___x_146_, 0, v___x_171_);
v___x_183_ = v___x_146_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v___x_181_);
v___x_183_ = v_reuseFailAlloc_187_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
lean_object* v___x_184_; 
v___x_184_ = lean_nat_add(v_a_133_, v___x_159_);
lean_dec(v_a_133_);
v_a_133_ = v___x_184_;
v_b_134_ = v___x_183_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_190_; 
lean_dec(v_a_163_);
lean_del_object(v___x_155_);
lean_dec(v_snd_153_);
lean_dec(v_fst_152_);
lean_del_object(v___x_150_);
lean_dec(v_fst_148_);
lean_del_object(v___x_146_);
lean_dec(v_fst_144_);
lean_dec(v_a_133_);
v_tag_190_ = 1;
struct lean_results_1 _res = {v___y_164_, v_tag_190_};
return _res;
}
}
else
{
lean_object* v_a_191_; uint8_t v_tag_192_; 
lean_del_object(v___x_155_);
lean_dec(v_snd_153_);
lean_dec(v_fst_152_);
lean_del_object(v___x_150_);
lean_dec(v_fst_148_);
lean_del_object(v___x_146_);
lean_dec(v_fst_144_);
lean_dec(v_a_133_);
v_a_191_ = lean_ctor_get(v___x_162_, 0);
lean_inc(v_a_191_);
lean_dec_ref_known(v___x_162_, 1);
v_tag_192_ = 1;
struct lean_results_1 _res = {v_a_191_, v_tag_192_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg___boxed(lean_object* v_upperBound_198_, lean_object* v_a_199_, lean_object* v_b_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg(v_upperBound_198_, v_a_199_, v_b_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v_upperBound_198_);
return v_res_206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProdMkN(lean_object* v_es_211_, lean_object* v_u_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_218_ = lean_unsigned_to_nat(0u);
v___x_219_ = lean_array_get_size(v_es_211_);
v___x_220_ = lean_nat_dec_lt(v___x_218_, v___x_219_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v_tag_229_; 
lean_dec_ref(v_es_211_);
v___x_221_ = ((lean_object*)(l_Lean_Meta_mkProdMkN___closed__1));
v___x_222_ = l_Lean_Level_succ___override(v_u_212_);
v___x_223_ = lean_box(0);
v___x_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_224_, 0, v___x_222_);
lean_ctor_set(v___x_224_, 1, v___x_223_);
lean_inc_ref(v___x_224_);
v___x_225_ = l_Lean_mkConst(v___x_221_, v___x_224_);
v___x_226_ = ((lean_object*)(l_Lean_Meta_mkProdN___closed__1));
v___x_227_ = l_Lean_mkConst(v___x_226_, v___x_224_);
v___x_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_228_, 0, v___x_225_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
v_tag_229_ = 0;
struct lean_results_1 _res = {v___x_228_, v_tag_229_};
return _res;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v_tuple_232_; lean_object* v___x_233_; 
lean_dec(v_u_212_);
v___x_230_ = lean_unsigned_to_nat(1u);
v___x_231_ = lean_nat_sub(v___x_219_, v___x_230_);
v_tuple_232_ = lean_array_fget(v_es_211_, v___x_231_);
lean_dec(v___x_231_);
lean_inc(v_tuple_232_);
v___x_233_ = lean_infer_type(v_tuple_232_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
if (lean_ptr_tag(v___x_233_) == 0)
{
lean_object* v_a_234_; lean_object* v___y_235_; uint8_t v___y_236_; 
v_a_234_ = lean_ctor_get(v___x_233_, 0);
lean_inc_n(v_a_234_, 2);
lean_dec_ref_known(v___x_233_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_a_234_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
v___y_235_ = _res.v0;
v___y_236_ = _res.v1;
}
if (v___y_236_ == 0)
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___y_242_; uint8_t v___y_243_; 
v___x_237_ = lean_array_pop(v_es_211_);
v___x_238_ = lean_array_get_size(v___x_237_);
v___x_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_239_, 0, v___y_235_);
lean_ctor_set(v___x_239_, 1, v___x_237_);
v___x_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_240_, 0, v_a_234_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
v___x_241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_241_, 0, v_tuple_232_);
lean_ctor_set(v___x_241_, 1, v___x_240_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg(v___x_238_, v___x_218_, v___x_241_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
v___y_242_ = _res.v0;
v___y_243_ = _res.v1;
}
if (v___y_243_ == 0)
{
lean_object* v_snd_244_; lean_object* v_fst_245_; lean_object* v_fst_246_; lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_254_; 
v_snd_244_ = lean_ctor_get(v___y_242_, 1);
lean_inc(v_snd_244_);
v_fst_245_ = lean_ctor_get(v___y_242_, 0);
lean_inc(v_fst_245_);
lean_dec(v___y_242_);
v_fst_246_ = lean_ctor_get(v_snd_244_, 0);
v_isSharedCheck_254_ = !lean_is_exclusive(v_snd_244_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; 
v_unused_255_ = lean_ctor_get(v_snd_244_, 1);
lean_dec(v_unused_255_);
v___x_248_ = v_snd_244_;
v_isShared_249_ = v_isSharedCheck_254_;
goto v_resetjp_247_;
}
else
{
lean_inc(v_fst_246_);
lean_dec(v_snd_244_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_254_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
lean_object* v___x_251_; 
if (v_isShared_249_ == 0)
{
lean_ctor_set(v___x_248_, 1, v_fst_246_);
lean_ctor_set(v___x_248_, 0, v_fst_245_);
v___x_251_ = v___x_248_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_fst_245_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v_fst_246_);
v___x_251_ = v_reuseFailAlloc_253_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
uint8_t v_tag_252_; 
v_tag_252_ = 0;
struct lean_results_1 _res = {v___x_251_, v_tag_252_};
return _res;
}
}
}
else
{
uint8_t v_tag_256_; 
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_242_, v_tag_256_};
return _res;
}
}
else
{
uint8_t v_tag_257_; 
lean_dec(v_a_234_);
lean_dec(v_tuple_232_);
lean_dec_ref(v_es_211_);
v_tag_257_ = 1;
struct lean_results_1 _res = {v___y_235_, v_tag_257_};
return _res;
}
}
else
{
lean_object* v_a_258_; uint8_t v_tag_259_; 
lean_dec(v_tuple_232_);
lean_dec_ref(v_es_211_);
v_a_258_ = lean_ctor_get(v___x_233_, 0);
lean_inc(v_a_258_);
lean_dec_ref_known(v___x_233_, 1);
v_tag_259_ = 1;
struct lean_results_1 _res = {v_a_258_, v_tag_259_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProdMkN___boxed(lean_object* v_es_260_, lean_object* v_u_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkProdMkN(v_es_260_, v_u_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v_a_265_);
lean_dec_ref(v_a_264_);
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0(lean_object* v_upperBound_268_, lean_object* v_inst_269_, lean_object* v_R_270_, lean_object* v_a_271_, lean_object* v_b_272_, lean_object* v_c_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___redArg(v_upperBound_268_, v_a_271_, v_b_272_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0___boxed(lean_object* v_upperBound_281_, lean_object* v_inst_282_, lean_object* v_R_283_, lean_object* v_a_284_, lean_object* v_b_285_, lean_object* v_c_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdMkN_spec__0(v_upperBound_281_, v_inst_282_, v_R_283_, v_a_284_, v_b_285_, v_c_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v_upperBound_281_);
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getProdFields_spec__0_spec__0(lean_object* v_msgData_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
lean_object* v___x_299_; lean_object* v_env_300_; uint8_t v___x_301_; lean_object* v_env_302_; lean_object* v___x_303_; lean_object* v_toCold_304_; lean_object* v_mctx_305_; lean_object* v_lctx_306_; lean_object* v_options_307_; lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v_tag_310_; 
v___x_299_ = lean_st_ref_get(v___y_297_);
v_env_300_ = lean_ctor_get(v___x_299_, 0);
lean_inc_ref(v_env_300_);
lean_dec(v___x_299_);
v___x_301_ = 0;
v_env_302_ = l_Lean_Environment_setRecordingDeps(v_env_300_, v___x_301_);
v___x_303_ = lean_st_ref_get(v___y_295_);
v_toCold_304_ = lean_ctor_get(v___y_296_, 0);
v_mctx_305_ = lean_ctor_get(v___x_303_, 0);
lean_inc_ref(v_mctx_305_);
lean_dec(v___x_303_);
v_lctx_306_ = lean_ctor_get(v___y_294_, 2);
v_options_307_ = lean_ctor_get(v_toCold_304_, 2);
lean_inc_ref(v_options_307_);
lean_inc_ref(v_lctx_306_);
v___x_308_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_308_, 0, v_env_302_);
lean_ctor_set(v___x_308_, 1, v_mctx_305_);
lean_ctor_set(v___x_308_, 2, v_lctx_306_);
lean_ctor_set(v___x_308_, 3, v_options_307_);
v___x_309_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_308_);
lean_ctor_set(v___x_309_, 1, v_msgData_293_);
v_tag_310_ = 0;
struct lean_results_1 _res = {v___x_309_, v_tag_310_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getProdFields_spec__0_spec__0___boxed(lean_object* v_msgData_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_){
_start:
{
lean_object* v_res_317_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getProdFields_spec__0_spec__0(v_msgData_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
v_res_317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_317_, 0, _res.v0);
}
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
return v_res_317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___redArg(lean_object* v_msg_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
lean_object* v_ref_324_; lean_object* v___y_325_; uint8_t v___y_326_; lean_object* v___x_327_; uint8_t v_tag_328_; 
v_ref_324_ = lean_ctor_get(v___y_321_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getProdFields_spec__0_spec__0(v_msg_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
v___y_325_ = _res.v0;
v___y_326_ = _res.v1;
}
lean_inc(v_ref_324_);
v___x_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_327_, 0, v_ref_324_);
lean_ctor_set(v___x_327_, 1, v___y_325_);
v_tag_328_ = 1;
struct lean_results_1 _res = {v___x_327_, v_tag_328_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___redArg___boxed(lean_object* v_msg_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v_res_335_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___redArg(v_msg_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
return v_res_335_;
}
}
static lean_object* _init_l_Lean_Meta_getProdFields___closed__1(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = ((lean_object*)(l_Lean_Meta_getProdFields___closed__0));
v___x_338_ = l_Lean_stringToMessageData(v___x_337_);
return v___x_338_;
}
}
static lean_object* _init_l_Lean_Meta_getProdFields___closed__3(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = ((lean_object*)(l_Lean_Meta_getProdFields___closed__2));
v___x_341_ = l_Lean_stringToMessageData(v___x_340_);
return v___x_341_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getProdFields(lean_object* v_tuple_350_, lean_object* v_tupleTy_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v___y_357_; uint8_t v___y_358_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_tupleTy_351_, v_a_353_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
if (v___y_358_ == 0)
{
lean_object* v___y_360_; lean_object* v___y_361_; lean_object* v___y_362_; lean_object* v___y_363_; lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_373_ = l_Lean_Expr_cleanupAnnotations(v___y_357_);
v___x_374_ = l_Lean_Expr_isApp(v___x_373_);
if (v___x_374_ == 0)
{
lean_dec_ref(v___x_373_);
v___y_360_ = v_a_352_;
v___y_361_ = v_a_353_;
v___y_362_ = v_a_354_;
v___y_363_ = v_a_355_;
goto v___jp_359_;
}
else
{
lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_375_ = l_Lean_Expr_appFnCleanup___redArg(v___x_373_);
v___x_376_ = l_Lean_Expr_isApp(v___x_375_);
if (v___x_376_ == 0)
{
lean_dec_ref(v___x_375_);
lean_dec_ref(v___x_373_);
v___y_360_ = v_a_352_;
v___y_361_ = v_a_353_;
v___y_362_ = v_a_354_;
v___y_363_ = v_a_355_;
goto v___jp_359_;
}
else
{
lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_377_ = l_Lean_Expr_appFnCleanup___redArg(v___x_375_);
v___x_378_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_mkProdN_spec__0___redArg___closed__1));
v___x_379_ = l_Lean_Expr_isConstOf(v___x_377_, v___x_378_);
if (v___x_379_ == 0)
{
lean_dec_ref(v___x_377_);
lean_dec_ref(v___x_375_);
lean_dec_ref(v___x_373_);
v___y_360_ = v_a_352_;
v___y_361_ = v_a_353_;
v___y_362_ = v_a_354_;
v___y_363_ = v_a_355_;
goto v___jp_359_;
}
else
{
lean_object* v_arg_380_; lean_object* v_arg_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; uint8_t v_tag_392_; 
lean_dec(v___y_357_);
v_arg_380_ = lean_ctor_get(v___x_373_, 1);
lean_inc_ref_n(v_arg_380_, 3);
lean_dec_ref(v___x_373_);
v_arg_381_ = lean_ctor_get(v___x_375_, 1);
lean_inc_ref_n(v_arg_381_, 3);
lean_dec_ref(v___x_375_);
v___x_382_ = ((lean_object*)(l_Lean_Meta_getProdFields___closed__5));
v___x_383_ = l_Lean_Expr_constLevels_x21(v___x_377_);
lean_dec_ref(v___x_377_);
lean_inc(v___x_383_);
v___x_384_ = l_Lean_mkConst(v___x_382_, v___x_383_);
lean_inc_ref(v_tuple_350_);
v___x_385_ = l_Lean_mkApp3(v___x_384_, v_arg_381_, v_arg_380_, v_tuple_350_);
v___x_386_ = ((lean_object*)(l_Lean_Meta_getProdFields___closed__7));
v___x_387_ = l_Lean_mkConst(v___x_386_, v___x_383_);
v___x_388_ = l_Lean_mkApp3(v___x_387_, v_arg_381_, v_arg_380_, v_tuple_350_);
v___x_389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_389_, 0, v___x_388_);
lean_ctor_set(v___x_389_, 1, v_arg_380_);
v___x_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_390_, 0, v_arg_381_);
lean_ctor_set(v___x_390_, 1, v___x_389_);
v___x_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_385_);
lean_ctor_set(v___x_391_, 1, v___x_390_);
v_tag_392_ = 0;
struct lean_results_1 _res = {v___x_391_, v_tag_392_};
return _res;
}
}
}
v___jp_359_:
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_364_ = lean_obj_once(&l_Lean_Meta_getProdFields___closed__1, &l_Lean_Meta_getProdFields___closed__1_once, _init_l_Lean_Meta_getProdFields___closed__1);
v___x_365_ = l_Lean_MessageData_ofExpr(v_tuple_350_);
v___x_366_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_366_, 0, v___x_364_);
lean_ctor_set(v___x_366_, 1, v___x_365_);
v___x_367_ = lean_obj_once(&l_Lean_Meta_getProdFields___closed__3, &l_Lean_Meta_getProdFields___closed__3_once, _init_l_Lean_Meta_getProdFields___closed__3);
v___x_368_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_366_);
lean_ctor_set(v___x_368_, 1, v___x_367_);
v___x_369_ = l_Lean_MessageData_ofExpr(v___y_357_);
v___x_370_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_368_);
lean_ctor_set(v___x_370_, 1, v___x_369_);
return l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___redArg(v___x_370_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
}
}
else
{
uint8_t v_tag_393_; 
lean_dec_ref(v_tuple_350_);
v_tag_393_ = 1;
struct lean_results_1 _res = {v___y_357_, v_tag_393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getProdFields___boxed(lean_object* v_tuple_394_, lean_object* v_tupleTy_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v_res_401_; 
{
struct lean_results_1 _res = l_Lean_Meta_getProdFields(v_tuple_394_, v_tupleTy_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_);
v_res_401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_401_, 0, _res.v0);
}
lean_dec(v_a_399_);
lean_dec_ref(v_a_398_);
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
return v_res_401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0(lean_object* v_00_u03b1_402_, lean_object* v_msg_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___redArg(v_msg_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0___boxed(lean_object* v_00_u03b1_411_, lean_object* v_msg_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_){
_start:
{
lean_object* v_res_418_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getProdFields_spec__0(v_00_u03b1_411_, v_msg_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_);
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
return v_res_418_;
}
}
lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_DecLevel(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_ProdN(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DecLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_ProdN(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_DecLevel(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_ProdN(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_DecLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_ProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_ProdN(builtin);
}
#ifdef __cplusplus
}
#endif
