// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.BuiltinSimprocs.CtorIdx
// Imports: public import Lean.Meta.Tactic.Simp.Simproc import Init.Simproc import Lean.Meta.Constructions.CtorIdx import Lean.Meta.CtorRecognizer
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
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_isCtorIdx_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinDSimproc(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_reduceCtorIdx___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_reduceCtorIdx___redArg___closed__0 = (const lean_object*)&l_reduceCtorIdx___redArg___closed__0_value;
static const lean_array_object l_reduceCtorIdx___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_reduceCtorIdx___redArg___closed__1 = (const lean_object*)&l_reduceCtorIdx___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_reduceCtorIdx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_reduceCtorIdx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_reduceCtorIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_reduceCtorIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "reduceCtorIdx"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16__value),LEAN_SCALAR_PTR_LITERAL(47, 140, 108, 243, 19, 200, 28, 162)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_reduceCtorIdx___redArg(lean_object* v_e_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
lean_object* v___x_11_; lean_object* v_f_13_; lean_object* v_xs_14_; lean_object* v___y_15_; lean_object* v___y_16_; lean_object* v___y_17_; lean_object* v___y_18_; lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_11_ = l_Lean_instInhabitedExpr;
v___x_56_ = l_Lean_Expr_getAppFn(v_e_5_);
v___x_57_ = l_Lean_Expr_isApp(v_e_5_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; 
v___x_58_ = ((lean_object*)(l_reduceCtorIdx___redArg___closed__1));
v_f_13_ = v___x_56_;
v_xs_14_ = v___x_58_;
v___y_15_ = v_a_6_;
v___y_16_ = v_a_7_;
v___y_17_ = v_a_8_;
v___y_18_ = v_a_9_;
goto v___jp_12_;
}
else
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = l_Lean_Expr_getAppNumArgs(v_e_5_);
v___x_60_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_59_, v_e_5_);
lean_dec(v___x_59_);
v_f_13_ = v___x_56_;
v_xs_14_ = v___x_60_;
v___y_15_ = v_a_6_;
v___y_16_ = v_a_7_;
v___y_17_ = v_a_8_;
v___y_18_ = v_a_9_;
goto v___jp_12_;
}
v___jp_12_:
{
lean_object* v___x_19_; 
v___x_19_ = l_Lean_Expr_constName_x3f(v_f_13_);
lean_dec_ref(v_f_13_);
if (lean_obj_tag(v___x_19_) == 1)
{
lean_object* v_val_20_; lean_object* v___y_21_; uint8_t v___y_22_; 
v_val_20_ = lean_ctor_get(v___x_19_, 0);
lean_inc(v_val_20_);
lean_dec_ref_known(v___x_19_, 1);
{
struct lean_results_1 _res = l_Lean_isCtorIdx_x3f___redArg(v_val_20_, v___y_18_);
v___y_21_ = _res.v0;
v___y_22_ = _res.v1;
}
lean_dec(v_val_20_);
if (v___y_22_ == 0)
{
if (lean_obj_tag(v___y_21_) == 1)
{
lean_object* v_val_23_; lean_object* v_numParams_24_; lean_object* v_numIndices_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; 
v_val_23_ = lean_ctor_get(v___y_21_, 0);
lean_inc(v_val_23_);
lean_dec_ref_known(v___y_21_, 1);
v_numParams_24_ = lean_ctor_get(v_val_23_, 1);
lean_inc(v_numParams_24_);
v_numIndices_25_ = lean_ctor_get(v_val_23_, 2);
lean_inc(v_numIndices_25_);
lean_dec(v_val_23_);
v___x_26_ = lean_array_get_size(v_xs_14_);
v___x_27_ = lean_nat_add(v_numParams_24_, v_numIndices_25_);
lean_dec(v_numIndices_25_);
lean_dec(v_numParams_24_);
v___x_28_ = lean_unsigned_to_nat(1u);
v___x_29_ = lean_nat_add(v___x_27_, v___x_28_);
lean_dec(v___x_27_);
v___x_30_ = lean_nat_dec_eq(v___x_26_, v___x_29_);
lean_dec(v___x_29_);
if (v___x_30_ == 0)
{
lean_object* v___x_31_; uint8_t v_tag_32_; 
lean_dec_ref(v_xs_14_);
v___x_31_ = ((lean_object*)(l_reduceCtorIdx___redArg___closed__0));
v_tag_32_ = 0;
struct lean_results_1 _res = {v___x_31_, v_tag_32_};
return _res;
}
else
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___y_35_; uint8_t v___y_36_; 
v___x_33_ = lean_nat_sub(v___x_26_, v___x_28_);
v___x_34_ = lean_array_get(v___x_11_, v_xs_14_, v___x_33_);
lean_dec(v___x_33_);
lean_dec_ref(v_xs_14_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v___x_34_, v___y_15_, v___y_16_, v___y_17_, v___y_18_);
v___y_35_ = _res.v0;
v___y_36_ = _res.v1;
}
if (v___y_36_ == 0)
{
if (lean_obj_tag(v___y_35_) == 1)
{
lean_object* v_val_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_47_; 
v_val_37_ = lean_ctor_get(v___y_35_, 0);
v_isSharedCheck_47_ = !lean_is_exclusive(v___y_35_);
if (v_isSharedCheck_47_ == 0)
{
v___x_39_ = v___y_35_;
v_isShared_40_ = v_isSharedCheck_47_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_val_37_);
lean_dec(v___y_35_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_47_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v_cidx_41_; lean_object* v___x_42_; lean_object* v___x_44_; 
v_cidx_41_ = lean_ctor_get(v_val_37_, 2);
lean_inc(v_cidx_41_);
lean_dec(v_val_37_);
v___x_42_ = l_Lean_mkNatLit(v_cidx_41_);
if (v_isShared_40_ == 0)
{
lean_ctor_set_tag(v___x_39_, 0);
lean_ctor_set(v___x_39_, 0, v___x_42_);
v___x_44_ = v___x_39_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v___x_42_);
v___x_44_ = v_reuseFailAlloc_46_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
uint8_t v_tag_45_; 
v_tag_45_ = 0;
struct lean_results_1 _res = {v___x_44_, v_tag_45_};
return _res;
}
}
}
else
{
lean_object* v___x_48_; uint8_t v_tag_49_; 
lean_dec(v___y_35_);
v___x_48_ = ((lean_object*)(l_reduceCtorIdx___redArg___closed__0));
v_tag_49_ = 0;
struct lean_results_1 _res = {v___x_48_, v_tag_49_};
return _res;
}
}
else
{
uint8_t v_tag_50_; 
v_tag_50_ = 1;
struct lean_results_1 _res = {v___y_35_, v_tag_50_};
return _res;
}
}
}
else
{
lean_object* v___x_51_; uint8_t v_tag_52_; 
lean_dec(v___y_21_);
lean_dec_ref(v_xs_14_);
v___x_51_ = ((lean_object*)(l_reduceCtorIdx___redArg___closed__0));
v_tag_52_ = 0;
struct lean_results_1 _res = {v___x_51_, v_tag_52_};
return _res;
}
}
else
{
uint8_t v_tag_53_; 
lean_dec_ref(v_xs_14_);
v_tag_53_ = 1;
struct lean_results_1 _res = {v___y_21_, v_tag_53_};
return _res;
}
}
else
{
lean_object* v___x_54_; uint8_t v_tag_55_; 
lean_dec(v___x_19_);
lean_dec_ref(v_xs_14_);
v___x_54_ = ((lean_object*)(l_reduceCtorIdx___redArg___closed__0));
v_tag_55_ = 0;
struct lean_results_1 _res = {v___x_54_, v_tag_55_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_reduceCtorIdx___redArg___boxed(lean_object* v_e_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l_reduceCtorIdx___redArg(v_e_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v_a_65_);
lean_dec_ref(v_a_64_);
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec_ref(v_e_61_);
return v_res_67_;
}
}
LEAN_EXPORT struct lean_results_1 l_reduceCtorIdx(lean_object* v_e_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
return l_reduceCtorIdx___redArg(v_e_68_, v_a_72_, v_a_73_, v_a_74_, v_a_75_);
}
}
LEAN_EXPORT lean_object* l_reduceCtorIdx___boxed(lean_object* v_e_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l_reduceCtorIdx(v_e_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_);
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
lean_dec(v_a_80_);
lean_dec_ref(v_e_79_);
return v_res_88_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16_(){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16_));
v___x_98_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16_));
v___x_99_ = lean_alloc_closure((void*)(l_reduceCtorIdx___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_97_, v___x_98_, v___x_99_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16____boxed(lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16_();
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
return v_res_103_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Init_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_0____regBuiltin_reduceCtorIdx_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx_4198926953____hygCtx___hyg_16____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Simproc(uint8_t builtin);
lean_object* initialize_Init_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_CtorIdx(builtin);
}
#ifdef __cplusplus
}
#endif
