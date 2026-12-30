// Lean compiler output
// Module: Lean.Server.Snapshots
// Imports: public import Lean.Elab.Import public import Lean.Elab.Command public import Lean.Widget.InteractiveDiagnostic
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
lean_object* l_Lean_Elab_Command_liftTermElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Elab_Command_liftCoreM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Parser_isTerminalCommand(lean_object*);
lean_object* l_Lean_Elab_InfoState_substituteLazy(lean_object*);
lean_object* lean_task_get_own(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedInfoTree_default;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_endPos(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_endPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_env(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_env___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_msgLog(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_msgLog___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_Snapshots_Snapshot_infoTree_spec__0(lean_object*);
static const lean_string_object l_Lean_Server_Snapshots_Snapshot_infoTree___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Server.Snapshots"};
static const lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree___closed__0 = (const lean_object*)&l_Lean_Server_Snapshots_Snapshot_infoTree___closed__0_value;
static const lean_string_object l_Lean_Server_Snapshots_Snapshot_infoTree___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Server.Snapshots.Snapshot.infoTree"};
static const lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree___closed__1 = (const lean_object*)&l_Lean_Server_Snapshots_Snapshot_infoTree___closed__1_value;
static const lean_string_object l_Lean_Server_Snapshots_Snapshot_infoTree___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "assertion violation: infoState.trees.size == 1\n  "};
static const lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree___closed__2 = (const lean_object*)&l_Lean_Server_Snapshots_Snapshot_infoTree___closed__2_value;
static lean_once_cell_t l_Lean_Server_Snapshots_Snapshot_infoTree___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree___closed__3;
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_Snapshots_Snapshot_isAtEnd(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_isAtEnd___boxed(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCommandElabM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runCommandElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCoreM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runCoreM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCoreM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runCoreM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runTermElabM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runTermElabM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runTermElabM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runTermElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_endPos(lean_object* v_s_1_){
_start:
{
lean_object* v_mpState_2_; lean_object* v_pos_3_; 
v_mpState_2_ = lean_ctor_get(v_s_1_, 1);
v_pos_3_ = lean_ctor_get(v_mpState_2_, 0);
lean_inc(v_pos_3_);
return v_pos_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_endPos___boxed(lean_object* v_s_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = l_Lean_Server_Snapshots_Snapshot_endPos(v_s_4_);
lean_dec_ref(v_s_4_);
return v_res_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_env(lean_object* v_s_6_){
_start:
{
lean_object* v_cmdState_7_; lean_object* v_env_8_; 
v_cmdState_7_ = lean_ctor_get(v_s_6_, 2);
v_env_8_ = lean_ctor_get(v_cmdState_7_, 0);
lean_inc_ref(v_env_8_);
return v_env_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_env___boxed(lean_object* v_s_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_Server_Snapshots_Snapshot_env(v_s_9_);
lean_dec_ref(v_s_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_msgLog(lean_object* v_s_11_){
_start:
{
lean_object* v_cmdState_12_; lean_object* v_messages_13_; 
v_cmdState_12_ = lean_ctor_get(v_s_11_, 2);
v_messages_13_ = lean_ctor_get(v_cmdState_12_, 1);
lean_inc_ref(v_messages_13_);
return v_messages_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_msgLog___boxed(lean_object* v_s_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l_Lean_Server_Snapshots_Snapshot_msgLog(v_s_14_);
lean_dec_ref(v_s_14_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_Snapshots_Snapshot_infoTree_spec__0(lean_object* v_msg_16_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_17_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_18_ = lean_panic_fn_borrowed(v___x_17_, v_msg_16_);
return v___x_18_;
}
}
static lean_object* _init_l_Lean_Server_Snapshots_Snapshot_infoTree___closed__3(void){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_22_ = ((lean_object*)(l_Lean_Server_Snapshots_Snapshot_infoTree___closed__2));
v___x_23_ = lean_unsigned_to_nat(2u);
v___x_24_ = lean_unsigned_to_nat(48u);
v___x_25_ = ((lean_object*)(l_Lean_Server_Snapshots_Snapshot_infoTree___closed__1));
v___x_26_ = ((lean_object*)(l_Lean_Server_Snapshots_Snapshot_infoTree___closed__0));
v___x_27_ = l_mkPanicMessageWithDecl(v___x_26_, v___x_25_, v___x_24_, v___x_23_, v___x_22_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree(lean_object* v_s_28_){
_start:
{
lean_object* v_cmdState_29_; lean_object* v_infoState_30_; lean_object* v___x_31_; lean_object* v_infoState_32_; lean_object* v_trees_33_; lean_object* v_size_34_; lean_object* v___x_35_; uint8_t v___x_36_; 
v_cmdState_29_ = lean_ctor_get(v_s_28_, 2);
lean_inc_ref(v_cmdState_29_);
lean_dec_ref(v_s_28_);
v_infoState_30_ = lean_ctor_get(v_cmdState_29_, 8);
lean_inc_ref(v_infoState_30_);
lean_dec_ref(v_cmdState_29_);
v___x_31_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_30_);
v_infoState_32_ = lean_task_get_own(v___x_31_);
v_trees_33_ = lean_ctor_get(v_infoState_32_, 2);
lean_inc_ref(v_trees_33_);
lean_dec(v_infoState_32_);
v_size_34_ = lean_ctor_get(v_trees_33_, 2);
v___x_35_ = lean_unsigned_to_nat(1u);
v___x_36_ = lean_nat_dec_eq(v_size_34_, v___x_35_);
if (v___x_36_ == 0)
{
lean_object* v___x_37_; lean_object* v___x_38_; 
lean_dec_ref(v_trees_33_);
v___x_37_ = lean_obj_once(&l_Lean_Server_Snapshots_Snapshot_infoTree___closed__3, &l_Lean_Server_Snapshots_Snapshot_infoTree___closed__3_once, _init_l_Lean_Server_Snapshots_Snapshot_infoTree___closed__3);
v___x_38_ = l_panic___at___00Lean_Server_Snapshots_Snapshot_infoTree_spec__0(v___x_37_);
return v___x_38_;
}
else
{
lean_object* v___x_39_; lean_object* v___x_40_; uint8_t v___x_41_; 
v___x_39_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_40_ = lean_unsigned_to_nat(0u);
v___x_41_ = lean_nat_dec_lt(v___x_40_, v_size_34_);
if (v___x_41_ == 0)
{
lean_object* v___x_42_; 
lean_dec_ref(v_trees_33_);
v___x_42_ = l_outOfBounds___redArg(v___x_39_);
return v___x_42_;
}
else
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_PersistentArray_get_x21___redArg(v___x_39_, v_trees_33_, v___x_40_);
lean_dec_ref(v_trees_33_);
return v___x_43_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Server_Snapshots_Snapshot_isAtEnd(lean_object* v_s_44_){
_start:
{
lean_object* v_stx_45_; uint8_t v___x_46_; 
v_stx_45_ = lean_ctor_get(v_s_44_, 0);
lean_inc(v_stx_45_);
lean_dec_ref(v_s_44_);
v___x_46_ = l_Lean_Parser_isTerminalCommand(v_stx_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_isAtEnd___boxed(lean_object* v_s_47_){
_start:
{
uint8_t v_res_48_; lean_object* v_r_49_; 
v_res_48_ = l_Lean_Server_Snapshots_Snapshot_isAtEnd(v_s_47_);
v_r_49_ = lean_box(v_res_48_);
return v_r_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg(lean_object* v_snap_50_, lean_object* v_doc_51_, lean_object* v_c_52_){
_start:
{
lean_object* v_uri_54_; lean_object* v_text_55_; lean_object* v_stx_56_; lean_object* v_cmdState_57_; lean_object* v___x_58_; uint8_t v___x_59_; lean_object* v___y_61_; lean_object* v___x_73_; 
v_uri_54_ = lean_ctor_get(v_doc_51_, 0);
v_text_55_ = lean_ctor_get(v_doc_51_, 3);
v_stx_56_ = lean_ctor_get(v_snap_50_, 0);
lean_inc(v_stx_56_);
v_cmdState_57_ = lean_ctor_get(v_snap_50_, 2);
lean_inc_ref(v_cmdState_57_);
lean_dec_ref(v_snap_50_);
v___x_58_ = lean_unsigned_to_nat(0u);
v___x_59_ = 0;
v___x_73_ = l_Lean_Syntax_getPos_x3f(v_stx_56_, v___x_59_);
lean_dec(v_stx_56_);
if (!lean_is_scalar(v___x_73_))
{
lean_object* v_val_74_; 
v_val_74_ = lean_ctor_get(v___x_73_, 0);
lean_inc(v_val_74_);
lean_dec_ref_known(v___x_73_, 1);
v___y_61_ = v_val_74_;
goto v___jp_60_;
}
else
{
v___y_61_ = v___x_58_;
goto v___jp_60_;
}
v___jp_60_:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; uint8_t v___x_66_; lean_object* v_ctx_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_62_ = lean_box(0);
v___x_63_ = lean_box(0);
v___x_64_ = l_Lean_firstFrontendMacroScope;
v___x_65_ = lean_box(0);
v___x_66_ = 0;
lean_inc_ref(v_text_55_);
lean_inc_ref(v_uri_54_);
v_ctx_67_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_ctx_67_, 0, v_uri_54_);
lean_ctor_set(v_ctx_67_, 1, v_text_55_);
lean_ctor_set(v_ctx_67_, 2, v___x_58_);
lean_ctor_set(v_ctx_67_, 3, v___y_61_);
lean_ctor_set(v_ctx_67_, 4, v___x_62_);
lean_ctor_set(v_ctx_67_, 5, v___x_63_);
lean_ctor_set(v_ctx_67_, 6, v___x_64_);
lean_ctor_set(v_ctx_67_, 7, v___x_65_);
lean_ctor_set(v_ctx_67_, 8, v___x_63_);
lean_ctor_set(v_ctx_67_, 9, v___x_63_);
lean_ctor_set_uint8(v_ctx_67_, sizeof(void*)*10, v___x_59_);
lean_ctor_set_uint8(v_ctx_67_, sizeof(void*)*10 + 1, v___x_66_);
v___x_68_ = lean_st_mk_ref(v_cmdState_57_);
lean_inc(v___x_68_);
v___x_69_ = lean_apply_3(v_c_52_, v_ctx_67_, v___x_68_, lean_box(0));
if (lean_ptr_tag(v___x_69_) == 0)
{
lean_object* v_a_70_; lean_object* v___x_71_; uint8_t v_tag_72_; 
v_a_70_ = lean_ctor_get(v___x_69_, 0);
lean_inc(v_a_70_);
lean_dec_ref_known(v___x_69_, 1);
v___x_71_ = lean_st_ref_get(v___x_68_);
lean_dec(v___x_68_);
lean_dec(v___x_71_);
v_tag_72_ = 0;
struct lean_results_1 _res = {v_a_70_, v_tag_72_};
return _res;
}
else
{
lean_dec(v___x_68_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_69_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_69_);
lean_dec_ref(v___x_69_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg___boxed(lean_object* v_snap_75_, lean_object* v_doc_76_, lean_object* v_c_77_, lean_object* v_a_78_){
_start:
{
lean_object* v_res_79_; 
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg(v_snap_75_, v_doc_76_, v_c_77_);
v_res_79_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_79_, 0, _res.v0);
}
lean_dec_ref(v_doc_76_);
return v_res_79_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCommandElabM(lean_object* v_00_u03b1_80_, lean_object* v_snap_81_, lean_object* v_doc_82_, lean_object* v_c_83_){
_start:
{
return l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg(v_snap_81_, v_doc_82_, v_c_83_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runCommandElabM___boxed(lean_object* v_00_u03b1_87_, lean_object* v_snap_88_, lean_object* v_doc_89_, lean_object* v_c_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runCommandElabM(v_00_u03b1_87_, v_snap_88_, v_doc_89_, v_c_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec_ref(v_doc_89_);
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCoreM___redArg(lean_object* v_snap_93_, lean_object* v_doc_94_, lean_object* v_c_95_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_liftCoreM___boxed), 5, 2);
lean_closure_set(v___x_97_, 0, lean_box(0));
lean_closure_set(v___x_97_, 1, v_c_95_);
return l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg(v_snap_93_, v_doc_94_, v___x_97_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runCoreM___redArg___boxed(lean_object* v_snap_100_, lean_object* v_doc_101_, lean_object* v_c_102_, lean_object* v_a_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runCoreM___redArg(v_snap_100_, v_doc_101_, v_c_102_);
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
lean_dec_ref(v_doc_101_);
return v_res_104_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCoreM(lean_object* v_00_u03b1_105_, lean_object* v_snap_106_, lean_object* v_doc_107_, lean_object* v_c_108_){
_start:
{
return l_Lean_Server_Snapshots_Snapshot_runCoreM___redArg(v_snap_106_, v_doc_107_, v_c_108_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runCoreM___boxed(lean_object* v_00_u03b1_112_, lean_object* v_snap_113_, lean_object* v_doc_114_, lean_object* v_c_115_, lean_object* v_a_116_){
_start:
{
lean_object* v_res_117_; 
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runCoreM(v_00_u03b1_112_, v_snap_113_, v_doc_114_, v_c_115_);
v_res_117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_117_, 0, _res.v0);
}
lean_dec_ref(v_doc_114_);
return v_res_117_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runTermElabM___redArg(lean_object* v_snap_118_, lean_object* v_doc_119_, lean_object* v_c_120_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_liftTermElabM___boxed), 5, 2);
lean_closure_set(v___x_122_, 0, lean_box(0));
lean_closure_set(v___x_122_, 1, v_c_120_);
return l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg(v_snap_118_, v_doc_119_, v___x_122_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runTermElabM___redArg___boxed(lean_object* v_snap_125_, lean_object* v_doc_126_, lean_object* v_c_127_, lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runTermElabM___redArg(v_snap_125_, v_doc_126_, v_c_127_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec_ref(v_doc_126_);
return v_res_129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runTermElabM(lean_object* v_00_u03b1_130_, lean_object* v_snap_131_, lean_object* v_doc_132_, lean_object* v_c_133_){
_start:
{
return l_Lean_Server_Snapshots_Snapshot_runTermElabM___redArg(v_snap_131_, v_doc_132_, v_c_133_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Snapshots_Snapshot_runTermElabM___boxed(lean_object* v_00_u03b1_137_, lean_object* v_snap_138_, lean_object* v_doc_139_, lean_object* v_c_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_res_142_; 
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runTermElabM(v_00_u03b1_137_, v_snap_138_, v_doc_139_, v_c_140_);
v_res_142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_142_, 0, _res.v0);
}
lean_dec_ref(v_doc_139_);
return v_res_142_;
}
}
lean_object* runtime_initialize_Lean_Elab_Import(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Widget_InteractiveDiagnostic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Snapshots(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_InteractiveDiagnostic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Snapshots(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Import(uint8_t builtin);
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* initialize_Lean_Widget_InteractiveDiagnostic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Snapshots(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Widget_InteractiveDiagnostic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Snapshots(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Snapshots(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Snapshots(builtin);
}
#ifdef __cplusplus
}
#endif
