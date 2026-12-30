// Lean compiler output
// Module: Lean.Elab.Tactic.Grind.WithGrindTacticM
// Imports: public import Lean.Elab.Tactic.Grind.Basic public import Lean.Elab.Command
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_mkDefaultParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_array(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_GrindM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_GrindTacticM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "registerSymSimp"};
static const lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 44, 7, 5, 125, 65, 241, 52)}};
static const lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__2;
static lean_once_cell_t l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_withGrindTacticM___redArg___lam__1(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Command_withGrindTacticM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*19 + 40, .m_other = 19, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(10000) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(16) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1048576) << 1) | 1)),((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 1, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 1, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 1, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Command_withGrindTacticM___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_withGrindTacticM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_withGrindTacticM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Command_withGrindTacticM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4_;
}
}
static lean_object* _init_l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = lean_obj_once(&l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__2, &l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__2_once, _init_l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__2);
v___x_6_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0(uint8_t v___x_7_, lean_object* v_a_8_, uint8_t v___x_9_, lean_object* v___x_10_, lean_object* v___x_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; uint8_t v_tag_35_; 
v___x_22_ = lean_st_ref_get(v___y_14_);
v___x_23_ = lean_st_ref_get(v___y_16_);
v___x_24_ = ((lean_object*)(l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__1));
v___x_25_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_25_, 0, v___x_24_);
lean_ctor_set_uint8(v___x_25_, sizeof(void*)*1, v___x_7_);
lean_inc(v___y_12_);
lean_inc_ref(v___y_15_);
lean_inc_ref(v___y_13_);
v___x_26_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_26_, 0, v___x_25_);
lean_ctor_set(v___x_26_, 1, v___y_13_);
lean_ctor_set(v___x_26_, 2, v___y_15_);
lean_ctor_set(v___x_26_, 3, v___y_12_);
lean_ctor_set(v___x_26_, 4, v_a_8_);
lean_ctor_set_uint8(v___x_26_, sizeof(void*)*5, v___x_9_);
v___x_27_ = lean_box(0);
v___x_28_ = lean_obj_once(&l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__3, &l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__3_once, _init_l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___closed__3);
v___x_29_ = lean_box(0);
v___x_30_ = lean_mk_array(v___x_10_, v___x_29_);
v___x_31_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_31_, 0, v___x_11_);
lean_ctor_set(v___x_31_, 1, v___x_30_);
lean_inc_ref(v___x_31_);
v___x_32_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_32_, 0, v___x_28_);
lean_ctor_set(v___x_32_, 1, v___x_31_);
lean_ctor_set(v___x_32_, 2, v___x_31_);
v___x_33_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_33_, 0, v___x_23_);
lean_ctor_set(v___x_33_, 1, v___x_22_);
lean_ctor_set(v___x_33_, 2, v___x_27_);
lean_ctor_set(v___x_33_, 3, v___x_32_);
v___x_34_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_34_, 0, v___x_26_);
lean_ctor_set(v___x_34_, 1, v___x_33_);
v_tag_35_ = 0;
struct lean_results_1 _res = {v___x_34_, v_tag_35_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___boxed(lean_object* v___x_36_, lean_object* v_a_37_, lean_object* v___x_38_, lean_object* v___x_39_, lean_object* v___x_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
uint8_t v___x_7000__boxed_51_; uint8_t v___x_7002__boxed_52_; lean_object* v_res_53_; 
v___x_7000__boxed_51_ = lean_unbox(v___x_36_);
v___x_7002__boxed_52_ = lean_unbox(v___x_38_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0(v___x_7000__boxed_51_, v_a_37_, v___x_7002__boxed_52_, v___x_39_, v___x_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v___y_49_);
lean_dec_ref(v___y_48_);
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_43_);
lean_dec_ref(v___y_42_);
lean_dec(v___y_41_);
return v_res_53_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_withGrindTacticM___redArg___lam__1(lean_object* v___x_54_, uint8_t v___x_55_, uint8_t v___x_56_, lean_object* v___x_57_, lean_object* v___x_58_, lean_object* v_k_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v___y_67_; uint8_t v___y_68_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDefaultParams(v___x_54_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
v___y_67_ = _res.v0;
v___y_68_ = _res.v1;
}
if (v___y_68_ == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___f_71_; lean_object* v___x_72_; lean_object* v___y_73_; uint8_t v___y_74_; 
v___x_69_ = lean_box(v___x_55_);
v___x_70_ = lean_box(v___x_56_);
lean_inc(v___y_67_);
v___f_71_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_withGrindTacticM___redArg___lam__0___boxed), 15, 5);
lean_closure_set(v___f_71_, 0, v___x_69_);
lean_closure_set(v___f_71_, 1, v___y_67_);
lean_closure_set(v___f_71_, 2, v___x_70_);
lean_closure_set(v___f_71_, 3, v___x_57_);
lean_closure_set(v___f_71_, 4, v___x_58_);
v___x_72_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_GrindM_run___redArg(v___f_71_, v___y_67_, v___x_72_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
v___y_73_ = _res.v0;
v___y_74_ = _res.v1;
}
if (v___y_74_ == 0)
{
lean_object* v_fst_75_; lean_object* v_snd_76_; lean_object* v___y_77_; uint8_t v___y_78_; 
v_fst_75_ = lean_ctor_get(v___y_73_, 0);
lean_inc(v_fst_75_);
v_snd_76_ = lean_ctor_get(v___y_73_, 1);
lean_inc(v_snd_76_);
lean_dec(v___y_73_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_GrindTacticM_run___redArg(v_k_59_, v_fst_75_, v_snd_76_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
lean_object* v_fst_79_; uint8_t v_tag_80_; 
v_fst_79_ = lean_ctor_get(v___y_77_, 0);
lean_inc(v_fst_79_);
lean_dec(v___y_77_);
v_tag_80_ = 0;
struct lean_results_1 _res = {v_fst_79_, v_tag_80_};
return _res;
}
else
{
uint8_t v_tag_81_; 
v_tag_81_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_81_};
return _res;
}
}
else
{
uint8_t v_tag_82_; 
lean_dec_ref(v_k_59_);
v_tag_82_ = 1;
struct lean_results_1 _res = {v___y_73_, v_tag_82_};
return _res;
}
}
else
{
uint8_t v_tag_83_; 
lean_dec_ref(v_k_59_);
lean_dec(v___x_58_);
lean_dec(v___x_57_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v___y_67_, v_tag_83_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___lam__1___boxed(lean_object* v___x_84_, lean_object* v___x_85_, lean_object* v___x_86_, lean_object* v___x_87_, lean_object* v___x_88_, lean_object* v_k_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
uint8_t v___x_7090__boxed_97_; uint8_t v___x_7091__boxed_98_; lean_object* v_res_99_; 
v___x_7090__boxed_97_ = lean_unbox(v___x_85_);
v___x_7091__boxed_98_ = lean_unbox(v___x_86_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_withGrindTacticM___redArg___lam__1(v___x_84_, v___x_7090__boxed_97_, v___x_7091__boxed_98_, v___x_87_, v___x_88_, v_k_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec_ref(v___y_92_);
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_withGrindTacticM___redArg(lean_object* v_k_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
uint8_t v___x_120_; uint8_t v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___f_127_; 
v___x_120_ = 0;
v___x_121_ = 1;
v___x_122_ = lean_unsigned_to_nat(0u);
v___x_123_ = lean_unsigned_to_nat(16u);
v___x_124_ = ((lean_object*)(l_Lean_Elab_Command_withGrindTacticM___redArg___closed__0));
v___x_125_ = lean_box(v___x_121_);
v___x_126_ = lean_box(v___x_120_);
v___f_127_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_withGrindTacticM___redArg___lam__1___boxed), 13, 6);
lean_closure_set(v___f_127_, 0, v___x_124_);
lean_closure_set(v___f_127_, 1, v___x_125_);
lean_closure_set(v___f_127_, 2, v___x_126_);
lean_closure_set(v___f_127_, 3, v___x_123_);
lean_closure_set(v___f_127_, 4, v___x_122_);
lean_closure_set(v___f_127_, 5, v_k_116_);
return l_Lean_Elab_Command_liftTermElabM___redArg(v___f_127_, v_a_117_, v_a_118_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_withGrindTacticM___redArg___boxed(lean_object* v_k_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
lean_object* v_res_134_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_withGrindTacticM___redArg(v_k_130_, v_a_131_, v_a_132_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Command_withGrindTacticM(lean_object* v_00_u03b1_135_, lean_object* v_k_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
return l_Lean_Elab_Command_withGrindTacticM___redArg(v_k_136_, v_a_137_, v_a_138_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Command_withGrindTacticM___boxed(lean_object* v_00_u03b1_142_, lean_object* v_k_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_){
_start:
{
lean_object* v_res_147_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_withGrindTacticM(v_00_u03b1_142_, v_k_143_, v_a_144_, v_a_145_);
v_res_147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_147_, 0, _res.v0);
}
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
return v_res_147_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_WithGrindTacticM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Grind_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Grind_WithGrindTacticM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Grind_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Grind_WithGrindTacticM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Grind_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Grind_WithGrindTacticM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Grind_WithGrindTacticM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Grind_WithGrindTacticM(builtin);
}
#ifdef __cplusplus
}
#endif
