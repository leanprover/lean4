// Lean compiler output
// Module: Lake.Build.Job.Register
// Imports: public import Lake.Build.Fetch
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_get_set_stdout(lean_object*);
lean_object* lean_get_set_stderr(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_modifyUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_ByteArray_empty;
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_BuildTrace_nil(lean_object*);
lean_object* lean_task_pure(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lake_JobResult_prependLog___redArg(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_IO_FS_Stream_ofBuffer(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
static const lean_array_object l_Lake_JobState_renew___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_JobState_renew___closed__0 = (const lean_object*)&l_Lake_JobState_renew___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_JobState_renew(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Job_renew___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lake_Job_renew___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Job_renew___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Job_renew___redArg___closed__0 = (const lean_object*)&l_Lake_Job_renew___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Job_renew___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Job_renew(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_registerJob(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lake_registerJob___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_panic___at___00Lake_ensureJob_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_panic___at___00Lake_ensureJob_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lake_ensureJob_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00Lake_ensureJob_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_ensureJob___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l_Lake_ensureJob___redArg___closed__0 = (const lean_object*)&l_Lake_ensureJob___redArg___closed__0_value;
static lean_once_cell_t l_Lake_ensureJob___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ensureJob___redArg___closed__1;
static lean_once_cell_t l_Lake_ensureJob___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ensureJob___redArg___closed__2;
static const lean_string_object l_Lake_ensureJob___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "stdout/stderr:\n"};
static const lean_object* l_Lake_ensureJob___redArg___closed__3 = (const lean_object*)&l_Lake_ensureJob___redArg___closed__3_value;
static const lean_string_object l_Lake_ensureJob___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Init.Data.String.Basic"};
static const lean_object* l_Lake_ensureJob___redArg___closed__4 = (const lean_object*)&l_Lake_ensureJob___redArg___closed__4_value;
static const lean_string_object l_Lake_ensureJob___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "String.fromUTF8!"};
static const lean_object* l_Lake_ensureJob___redArg___closed__5 = (const lean_object*)&l_Lake_ensureJob___redArg___closed__5_value;
static const lean_string_object l_Lake_ensureJob___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid UTF-8 string"};
static const lean_object* l_Lake_ensureJob___redArg___closed__6 = (const lean_object*)&l_Lake_ensureJob___redArg___closed__6_value;
static lean_once_cell_t l_Lake_ensureJob___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ensureJob___redArg___closed__7;
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ensureJob(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ensureJob___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withRegisterJob___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withRegisterJob___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withRegisterJob(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withRegisterJob___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_maybeRegisterJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_maybeRegisterJob___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_maybeRegisterJob(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_maybeRegisterJob___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_JobState_renew(lean_object* v_s_3_){
_start:
{
lean_object* v_trace_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_27_; 
v_trace_4_ = lean_ctor_get(v_s_3_, 1);
v_isSharedCheck_27_ = !lean_is_exclusive(v_s_3_);
if (v_isSharedCheck_27_ == 0)
{
lean_object* v_unused_28_; lean_object* v_unused_29_; 
v_unused_28_ = lean_ctor_get(v_s_3_, 2);
lean_dec(v_unused_28_);
v_unused_29_ = lean_ctor_get(v_s_3_, 0);
lean_dec(v_unused_29_);
v___x_6_ = v_s_3_;
v_isShared_7_ = v_isSharedCheck_27_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_trace_4_);
lean_dec(v_s_3_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_27_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
lean_object* v_caption_8_; uint64_t v_hash_9_; lean_object* v_mtime_10_; lean_object* v___x_12_; uint8_t v_isShared_13_; uint8_t v_isSharedCheck_25_; 
v_caption_8_ = lean_ctor_get(v_trace_4_, 0);
v_hash_9_ = lean_ctor_get_uint64(v_trace_4_, sizeof(void*)*3);
v_mtime_10_ = lean_ctor_get(v_trace_4_, 2);
v_isSharedCheck_25_ = !lean_is_exclusive(v_trace_4_);
if (v_isSharedCheck_25_ == 0)
{
lean_object* v_unused_26_; 
v_unused_26_ = lean_ctor_get(v_trace_4_, 1);
lean_dec(v_unused_26_);
v___x_12_ = v_trace_4_;
v_isShared_13_ = v_isSharedCheck_25_;
goto v_resetjp_11_;
}
else
{
lean_inc(v_mtime_10_);
lean_inc(v_caption_8_);
lean_dec(v_trace_4_);
v___x_12_ = lean_box(0);
v_isShared_13_ = v_isSharedCheck_25_;
goto v_resetjp_11_;
}
v_resetjp_11_:
{
lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; uint8_t v___x_17_; lean_object* v___x_18_; lean_object* v___x_20_; 
v___x_14_ = lean_unsigned_to_nat(0u);
v___x_15_ = ((lean_object*)(l_Lake_JobState_renew___closed__0));
v___x_16_ = 0;
v___x_17_ = 0;
v___x_18_ = lean_box(0);
if (v_isShared_13_ == 0)
{
lean_ctor_set(v___x_12_, 1, v___x_18_);
v___x_20_ = v___x_12_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v_caption_8_);
lean_ctor_set(v_reuseFailAlloc_24_, 1, v___x_18_);
lean_ctor_set(v_reuseFailAlloc_24_, 2, v_mtime_10_);
lean_ctor_set_uint64(v_reuseFailAlloc_24_, sizeof(void*)*3, v_hash_9_);
v___x_20_ = v_reuseFailAlloc_24_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_22_; 
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 2, v___x_14_);
lean_ctor_set(v___x_6_, 1, v___x_20_);
lean_ctor_set(v___x_6_, 0, v___x_15_);
v___x_22_ = v___x_6_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v___x_15_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v___x_20_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v___x_14_);
v___x_22_ = v_reuseFailAlloc_23_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
lean_ctor_set_uint8(v___x_22_, sizeof(void*)*3, v___x_16_);
lean_ctor_set_uint8(v___x_22_, sizeof(void*)*3 + 1, v___x_17_);
lean_ctor_set_uint8(v___x_22_, sizeof(void*)*3 + 2, v___x_17_);
return v___x_22_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Job_renew___redArg___lam__0(lean_object* v_x_30_){
_start:
{
if (lean_obj_tag(v_x_30_) == 0)
{
lean_object* v_a_31_; lean_object* v_trace_32_; lean_object* v___x_34_; uint8_t v_isShared_35_; uint8_t v_isSharedCheck_64_; 
v_a_31_ = lean_ctor_get(v_x_30_, 1);
lean_inc(v_a_31_);
v_trace_32_ = lean_ctor_get(v_a_31_, 1);
v_isSharedCheck_64_ = !lean_is_exclusive(v_a_31_);
if (v_isSharedCheck_64_ == 0)
{
lean_object* v_unused_65_; lean_object* v_unused_66_; 
v_unused_65_ = lean_ctor_get(v_a_31_, 2);
lean_dec(v_unused_65_);
v_unused_66_ = lean_ctor_get(v_a_31_, 0);
lean_dec(v_unused_66_);
v___x_34_ = v_a_31_;
v_isShared_35_ = v_isSharedCheck_64_;
goto v_resetjp_33_;
}
else
{
lean_inc(v_trace_32_);
lean_dec(v_a_31_);
v___x_34_ = lean_box(0);
v_isShared_35_ = v_isSharedCheck_64_;
goto v_resetjp_33_;
}
v_resetjp_33_:
{
lean_object* v_a_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_62_; 
v_a_36_ = lean_ctor_get(v_x_30_, 0);
v_isSharedCheck_62_ = !lean_is_exclusive(v_x_30_);
if (v_isSharedCheck_62_ == 0)
{
lean_object* v_unused_63_; 
v_unused_63_ = lean_ctor_get(v_x_30_, 1);
lean_dec(v_unused_63_);
v___x_38_ = v_x_30_;
v_isShared_39_ = v_isSharedCheck_62_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_a_36_);
lean_dec(v_x_30_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_62_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v_caption_40_; uint64_t v_hash_41_; lean_object* v_mtime_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_60_; 
v_caption_40_ = lean_ctor_get(v_trace_32_, 0);
v_hash_41_ = lean_ctor_get_uint64(v_trace_32_, sizeof(void*)*3);
v_mtime_42_ = lean_ctor_get(v_trace_32_, 2);
v_isSharedCheck_60_ = !lean_is_exclusive(v_trace_32_);
if (v_isSharedCheck_60_ == 0)
{
lean_object* v_unused_61_; 
v_unused_61_ = lean_ctor_get(v_trace_32_, 1);
lean_dec(v_unused_61_);
v___x_44_ = v_trace_32_;
v_isShared_45_ = v_isSharedCheck_60_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_mtime_42_);
lean_inc(v_caption_40_);
lean_dec(v_trace_32_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_60_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; uint8_t v___x_49_; lean_object* v___x_50_; lean_object* v___x_52_; 
v___x_46_ = lean_unsigned_to_nat(0u);
v___x_47_ = ((lean_object*)(l_Lake_JobState_renew___closed__0));
v___x_48_ = 0;
v___x_49_ = 0;
v___x_50_ = lean_box(0);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 1, v___x_50_);
v___x_52_ = v___x_44_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v_caption_40_);
lean_ctor_set(v_reuseFailAlloc_59_, 1, v___x_50_);
lean_ctor_set(v_reuseFailAlloc_59_, 2, v_mtime_42_);
lean_ctor_set_uint64(v_reuseFailAlloc_59_, sizeof(void*)*3, v_hash_41_);
v___x_52_ = v_reuseFailAlloc_59_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
lean_object* v___x_54_; 
if (v_isShared_35_ == 0)
{
lean_ctor_set(v___x_34_, 2, v___x_46_);
lean_ctor_set(v___x_34_, 1, v___x_52_);
lean_ctor_set(v___x_34_, 0, v___x_47_);
v___x_54_ = v___x_34_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v___x_47_);
lean_ctor_set(v_reuseFailAlloc_58_, 1, v___x_52_);
lean_ctor_set(v_reuseFailAlloc_58_, 2, v___x_46_);
v___x_54_ = v_reuseFailAlloc_58_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
lean_object* v___x_56_; 
lean_ctor_set_uint8(v___x_54_, sizeof(void*)*3, v___x_48_);
lean_ctor_set_uint8(v___x_54_, sizeof(void*)*3 + 1, v___x_49_);
lean_ctor_set_uint8(v___x_54_, sizeof(void*)*3 + 2, v___x_49_);
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 1, v___x_54_);
v___x_56_ = v___x_38_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v_a_36_);
lean_ctor_set(v_reuseFailAlloc_57_, 1, v___x_54_);
v___x_56_ = v_reuseFailAlloc_57_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
return v___x_56_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_67_; lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_100_; 
v_a_67_ = lean_ctor_get(v_x_30_, 1);
v_isSharedCheck_100_ = !lean_is_exclusive(v_x_30_);
if (v_isSharedCheck_100_ == 0)
{
lean_object* v_unused_101_; 
v_unused_101_ = lean_ctor_get(v_x_30_, 0);
lean_dec(v_unused_101_);
v___x_69_ = v_x_30_;
v_isShared_70_ = v_isSharedCheck_100_;
goto v_resetjp_68_;
}
else
{
lean_inc(v_a_67_);
lean_dec(v_x_30_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_100_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
lean_object* v_trace_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_97_; 
v_trace_71_ = lean_ctor_get(v_a_67_, 1);
v_isSharedCheck_97_ = !lean_is_exclusive(v_a_67_);
if (v_isSharedCheck_97_ == 0)
{
lean_object* v_unused_98_; lean_object* v_unused_99_; 
v_unused_98_ = lean_ctor_get(v_a_67_, 2);
lean_dec(v_unused_98_);
v_unused_99_ = lean_ctor_get(v_a_67_, 0);
lean_dec(v_unused_99_);
v___x_73_ = v_a_67_;
v_isShared_74_ = v_isSharedCheck_97_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_trace_71_);
lean_dec(v_a_67_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_97_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v_caption_75_; uint64_t v_hash_76_; lean_object* v_mtime_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_95_; 
v_caption_75_ = lean_ctor_get(v_trace_71_, 0);
v_hash_76_ = lean_ctor_get_uint64(v_trace_71_, sizeof(void*)*3);
v_mtime_77_ = lean_ctor_get(v_trace_71_, 2);
v_isSharedCheck_95_ = !lean_is_exclusive(v_trace_71_);
if (v_isSharedCheck_95_ == 0)
{
lean_object* v_unused_96_; 
v_unused_96_ = lean_ctor_get(v_trace_71_, 1);
lean_dec(v_unused_96_);
v___x_79_ = v_trace_71_;
v_isShared_80_ = v_isSharedCheck_95_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_mtime_77_);
lean_inc(v_caption_75_);
lean_dec(v_trace_71_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_95_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v___x_83_; uint8_t v___x_84_; lean_object* v___x_85_; lean_object* v___x_87_; 
v___x_81_ = lean_unsigned_to_nat(0u);
v___x_82_ = ((lean_object*)(l_Lake_JobState_renew___closed__0));
v___x_83_ = 0;
v___x_84_ = 0;
v___x_85_ = lean_box(0);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 1, v___x_85_);
v___x_87_ = v___x_79_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v_caption_75_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v___x_85_);
lean_ctor_set(v_reuseFailAlloc_94_, 2, v_mtime_77_);
lean_ctor_set_uint64(v_reuseFailAlloc_94_, sizeof(void*)*3, v_hash_76_);
v___x_87_ = v_reuseFailAlloc_94_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
lean_object* v___x_89_; 
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 2, v___x_81_);
lean_ctor_set(v___x_73_, 1, v___x_87_);
lean_ctor_set(v___x_73_, 0, v___x_82_);
v___x_89_ = v___x_73_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v___x_82_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v___x_87_);
lean_ctor_set(v_reuseFailAlloc_93_, 2, v___x_81_);
v___x_89_ = v_reuseFailAlloc_93_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_91_; 
lean_ctor_set_uint8(v___x_89_, sizeof(void*)*3, v___x_83_);
lean_ctor_set_uint8(v___x_89_, sizeof(void*)*3 + 1, v___x_84_);
lean_ctor_set_uint8(v___x_89_, sizeof(void*)*3 + 2, v___x_84_);
if (v_isShared_70_ == 0)
{
lean_ctor_set(v___x_69_, 1, v___x_89_);
lean_ctor_set(v___x_69_, 0, v___x_81_);
v___x_91_ = v___x_69_;
goto v_reusejp_90_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v___x_89_);
v___x_91_ = v_reuseFailAlloc_92_;
goto v_reusejp_90_;
}
v_reusejp_90_:
{
return v___x_91_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Job_renew___redArg(lean_object* v_self_103_){
_start:
{
lean_object* v_task_104_; lean_object* v_kind_105_; lean_object* v_caption_106_; uint8_t v_optional_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_118_; 
v_task_104_ = lean_ctor_get(v_self_103_, 0);
v_kind_105_ = lean_ctor_get(v_self_103_, 1);
v_caption_106_ = lean_ctor_get(v_self_103_, 2);
v_optional_107_ = lean_ctor_get_uint8(v_self_103_, sizeof(void*)*3);
v_isSharedCheck_118_ = !lean_is_exclusive(v_self_103_);
if (v_isSharedCheck_118_ == 0)
{
v___x_109_ = v_self_103_;
v_isShared_110_ = v_isSharedCheck_118_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_caption_106_);
lean_inc(v_kind_105_);
lean_inc(v_task_104_);
lean_dec(v_self_103_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_118_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___f_111_; lean_object* v___x_112_; uint8_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_116_; 
v___f_111_ = ((lean_object*)(l_Lake_Job_renew___redArg___closed__0));
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = 1;
v___x_114_ = lean_task_map(v___f_111_, v_task_104_, v___x_112_, v___x_113_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 0, v___x_114_);
v___x_116_ = v___x_109_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v___x_114_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v_kind_105_);
lean_ctor_set(v_reuseFailAlloc_117_, 2, v_caption_106_);
lean_ctor_set_uint8(v_reuseFailAlloc_117_, sizeof(void*)*3, v_optional_107_);
v___x_116_ = v_reuseFailAlloc_117_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
return v___x_116_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Job_renew(lean_object* v_00_u03b1_119_, lean_object* v_self_120_){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = l_Lake_Job_renew___redArg(v_self_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg___lam__0(lean_object* v_job_122_, lean_object* v_x_123_){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_124_ = l_Lake_Job_toOpaque___redArg(v_job_122_);
v___x_125_ = lean_array_push(v_x_123_, v___x_124_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg___lam__1(lean_object* v_job_126_, lean_object* v_toPure_127_, lean_object* v_____r_128_){
_start:
{
lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_129_ = l_Lake_Job_renew___redArg(v_job_126_);
v___x_130_ = lean_apply_2(v_toPure_127_, lean_box(0), v___x_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg___lam__2(lean_object* v___f_131_, lean_object* v_inst_132_, lean_object* v_toBind_133_, lean_object* v___f_134_, lean_object* v_____do__lift_135_){
_start:
{
lean_object* v_registeredJobs_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v_registeredJobs_136_ = lean_ctor_get(v_____do__lift_135_, 4);
lean_inc(v_registeredJobs_136_);
lean_dec_ref(v_____do__lift_135_);
v___x_137_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyUnsafe___boxed), 5, 4);
lean_closure_set(v___x_137_, 0, lean_box(0));
lean_closure_set(v___x_137_, 1, lean_box(0));
lean_closure_set(v___x_137_, 2, v_registeredJobs_136_);
lean_closure_set(v___x_137_, 3, v___f_131_);
v___x_138_ = lean_apply_2(v_inst_132_, lean_box(0), v___x_137_);
v___x_139_ = lean_apply_4(v_toBind_133_, lean_box(0), lean_box(0), v___x_138_, v___f_134_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg(lean_object* v_inst_140_, lean_object* v_inst_141_, lean_object* v_inst_142_, lean_object* v_caption_143_, lean_object* v_job_144_, uint8_t v_optional_145_){
_start:
{
lean_object* v_toApplicative_146_; lean_object* v_task_147_; lean_object* v_kind_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_161_; 
v_toApplicative_146_ = lean_ctor_get(v_inst_140_, 0);
lean_inc_ref(v_toApplicative_146_);
v_task_147_ = lean_ctor_get(v_job_144_, 0);
v_kind_148_ = lean_ctor_get(v_job_144_, 1);
v_isSharedCheck_161_ = !lean_is_exclusive(v_job_144_);
if (v_isSharedCheck_161_ == 0)
{
lean_object* v_unused_162_; 
v_unused_162_ = lean_ctor_get(v_job_144_, 2);
lean_dec(v_unused_162_);
v___x_150_ = v_job_144_;
v_isShared_151_ = v_isSharedCheck_161_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_kind_148_);
lean_inc(v_task_147_);
lean_dec(v_job_144_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_161_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v_toBind_152_; lean_object* v_toPure_153_; lean_object* v_job_155_; 
v_toBind_152_ = lean_ctor_get(v_inst_140_, 1);
lean_inc(v_toBind_152_);
lean_dec_ref(v_inst_140_);
v_toPure_153_ = lean_ctor_get(v_toApplicative_146_, 1);
lean_inc(v_toPure_153_);
lean_dec_ref(v_toApplicative_146_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 2, v_caption_143_);
v_job_155_ = v___x_150_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_task_147_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_kind_148_);
lean_ctor_set(v_reuseFailAlloc_160_, 2, v_caption_143_);
v_job_155_ = v_reuseFailAlloc_160_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
lean_object* v___f_156_; lean_object* v___f_157_; lean_object* v___f_158_; lean_object* v___x_159_; 
lean_ctor_set_uint8(v_job_155_, sizeof(void*)*3, v_optional_145_);
lean_inc_ref(v_job_155_);
v___f_156_ = lean_alloc_closure((void*)(l_Lake_registerJob___redArg___lam__0), 2, 1);
lean_closure_set(v___f_156_, 0, v_job_155_);
v___f_157_ = lean_alloc_closure((void*)(l_Lake_registerJob___redArg___lam__1), 3, 2);
lean_closure_set(v___f_157_, 0, v_job_155_);
lean_closure_set(v___f_157_, 1, v_toPure_153_);
lean_inc(v_toBind_152_);
v___f_158_ = lean_alloc_closure((void*)(l_Lake_registerJob___redArg___lam__2), 5, 4);
lean_closure_set(v___f_158_, 0, v___f_156_);
lean_closure_set(v___f_158_, 1, v_inst_141_);
lean_closure_set(v___f_158_, 2, v_toBind_152_);
lean_closure_set(v___f_158_, 3, v___f_157_);
v___x_159_ = lean_apply_4(v_toBind_152_, lean_box(0), lean_box(0), v_inst_142_, v___f_158_);
return v___x_159_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_registerJob___redArg___boxed(lean_object* v_inst_163_, lean_object* v_inst_164_, lean_object* v_inst_165_, lean_object* v_caption_166_, lean_object* v_job_167_, lean_object* v_optional_168_){
_start:
{
uint8_t v_optional_boxed_169_; lean_object* v_res_170_; 
v_optional_boxed_169_ = lean_unbox(v_optional_168_);
v_res_170_ = l_Lake_registerJob___redArg(v_inst_163_, v_inst_164_, v_inst_165_, v_caption_166_, v_job_167_, v_optional_boxed_169_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Lake_registerJob(lean_object* v_m_171_, lean_object* v_00_u03b1_172_, lean_object* v_inst_173_, lean_object* v_inst_174_, lean_object* v_inst_175_, lean_object* v_caption_176_, lean_object* v_job_177_, uint8_t v_optional_178_){
_start:
{
lean_object* v_toApplicative_179_; lean_object* v_task_180_; lean_object* v_kind_181_; lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_194_; 
v_toApplicative_179_ = lean_ctor_get(v_inst_173_, 0);
lean_inc_ref(v_toApplicative_179_);
v_task_180_ = lean_ctor_get(v_job_177_, 0);
v_kind_181_ = lean_ctor_get(v_job_177_, 1);
v_isSharedCheck_194_ = !lean_is_exclusive(v_job_177_);
if (v_isSharedCheck_194_ == 0)
{
lean_object* v_unused_195_; 
v_unused_195_ = lean_ctor_get(v_job_177_, 2);
lean_dec(v_unused_195_);
v___x_183_ = v_job_177_;
v_isShared_184_ = v_isSharedCheck_194_;
goto v_resetjp_182_;
}
else
{
lean_inc(v_kind_181_);
lean_inc(v_task_180_);
lean_dec(v_job_177_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_194_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v_toBind_185_; lean_object* v_toPure_186_; lean_object* v_job_188_; 
v_toBind_185_ = lean_ctor_get(v_inst_173_, 1);
lean_inc(v_toBind_185_);
lean_dec_ref(v_inst_173_);
v_toPure_186_ = lean_ctor_get(v_toApplicative_179_, 1);
lean_inc(v_toPure_186_);
lean_dec_ref(v_toApplicative_179_);
if (v_isShared_184_ == 0)
{
lean_ctor_set(v___x_183_, 2, v_caption_176_);
v_job_188_ = v___x_183_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_task_180_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_kind_181_);
lean_ctor_set(v_reuseFailAlloc_193_, 2, v_caption_176_);
v_job_188_ = v_reuseFailAlloc_193_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
lean_object* v___f_189_; lean_object* v___f_190_; lean_object* v___f_191_; lean_object* v___x_192_; 
lean_ctor_set_uint8(v_job_188_, sizeof(void*)*3, v_optional_178_);
lean_inc_ref(v_job_188_);
v___f_189_ = lean_alloc_closure((void*)(l_Lake_registerJob___redArg___lam__0), 2, 1);
lean_closure_set(v___f_189_, 0, v_job_188_);
v___f_190_ = lean_alloc_closure((void*)(l_Lake_registerJob___redArg___lam__1), 3, 2);
lean_closure_set(v___f_190_, 0, v_job_188_);
lean_closure_set(v___f_190_, 1, v_toPure_186_);
lean_inc(v_toBind_185_);
v___f_191_ = lean_alloc_closure((void*)(l_Lake_registerJob___redArg___lam__2), 5, 4);
lean_closure_set(v___f_191_, 0, v___f_189_);
lean_closure_set(v___f_191_, 1, v_inst_174_);
lean_closure_set(v___f_191_, 2, v_toBind_185_);
lean_closure_set(v___f_191_, 3, v___f_190_);
v___x_192_ = lean_apply_4(v_toBind_185_, lean_box(0), lean_box(0), v_inst_175_, v___f_191_);
return v___x_192_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_registerJob___boxed(lean_object* v_m_196_, lean_object* v_00_u03b1_197_, lean_object* v_inst_198_, lean_object* v_inst_199_, lean_object* v_inst_200_, lean_object* v_caption_201_, lean_object* v_job_202_, lean_object* v_optional_203_){
_start:
{
uint8_t v_optional_boxed_204_; lean_object* v_res_205_; 
v_optional_boxed_204_ = lean_unbox(v_optional_203_);
v_res_205_ = l_Lake_registerJob(v_m_196_, v_00_u03b1_197_, v_inst_198_, v_inst_199_, v_inst_200_, v_caption_201_, v_job_202_, v_optional_boxed_204_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lake_ensureJob_spec__0(lean_object* v_msg_207_){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_208_ = ((lean_object*)(l_panic___at___00Lake_ensureJob_spec__0___closed__0));
v___x_209_ = lean_panic_fn_borrowed(v___x_208_, v_msg_207_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__0(lean_object* v___x_210_, lean_object* v_x_211_){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = l_Lake_JobResult_prependLog___redArg(v___x_210_, v_x_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__1(lean_object* v_val_213_, lean_object* v_val_214_, lean_object* v_a_x3f_215_, lean_object* v___y_216_){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_218_ = lean_get_set_stdout(v_val_213_);
lean_dec_ref(v___x_218_);
v___x_219_ = lean_box(0);
v___x_220_ = lean_get_set_stderr(v_val_214_);
lean_dec_ref(v___x_220_);
v___x_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_219_);
lean_ctor_set(v___x_221_, 1, v___y_216_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__1___boxed(lean_object* v_val_222_, lean_object* v_val_223_, lean_object* v_a_x3f_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Lake_ensureJob___redArg___lam__1(v_val_222_, v_val_223_, v_a_x3f_224_, v___y_225_);
lean_dec(v_a_x3f_224_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__2(lean_object* v_a_228_, lean_object* v_____r_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v___x_237_; 
v___x_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_237_, 0, v_a_228_);
lean_ctor_set(v___x_237_, 1, v___y_235_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___lam__2___boxed(lean_object* v_a_238_, lean_object* v_____r_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Lake_ensureJob___redArg___lam__2(v_a_238_, v_____r_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
lean_dec_ref(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
return v_res_247_;
}
}
static lean_object* _init_l_Lake_ensureJob___redArg___closed__1(void){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = ((lean_object*)(l_Lake_ensureJob___redArg___closed__0));
v___x_250_ = l_Lake_BuildTrace_nil(v___x_249_);
return v___x_250_;
}
}
static lean_object* _init_l_Lake_ensureJob___redArg___closed__2(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = l_ByteArray_empty;
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v___x_251_);
return v___x_253_;
}
}
static lean_object* _init_l_Lake_ensureJob___redArg___closed__7(void){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_258_ = ((lean_object*)(l_Lake_ensureJob___redArg___closed__6));
v___x_259_ = lean_unsigned_to_nat(46u);
v___x_260_ = lean_unsigned_to_nat(193u);
v___x_261_ = ((lean_object*)(l_Lake_ensureJob___redArg___closed__5));
v___x_262_ = ((lean_object*)(l_Lake_ensureJob___redArg___closed__4));
v___x_263_ = l_mkPanicMessageWithDecl(v___x_262_, v___x_261_, v___x_260_, v___x_259_, v___x_258_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg(lean_object* v_inst_264_, lean_object* v_x_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_iniPos_273_; lean_object* v_a_275_; lean_object* v___y_290_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v_iniPos_273_ = lean_array_get_size(v_a_271_);
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = lean_obj_once(&l_Lake_ensureJob___redArg___closed__2, &l_Lake_ensureJob___redArg___closed__2_once, _init_l_Lake_ensureJob___redArg___closed__2);
v___x_323_ = lean_st_mk_ref(v___x_322_);
lean_inc(v___x_323_);
v___x_324_ = l_IO_FS_Stream_ofBuffer(v___x_323_);
lean_inc_ref(v___x_324_);
v___x_325_ = lean_get_set_stdout(v___x_324_);
v___x_326_ = lean_get_set_stderr(v___x_324_);
lean_inc_ref(v_a_270_);
lean_inc_ref(v_a_269_);
lean_inc(v_a_268_);
lean_inc(v_a_267_);
lean_inc_ref(v_a_266_);
v___x_327_ = lean_apply_7(v_x_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, lean_box(0));
if (lean_obj_tag(v___x_327_) == 0)
{
lean_object* v_a_328_; lean_object* v_a_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v_a_332_; lean_object* v___x_333_; lean_object* v___y_335_; lean_object* v_data_350_; uint8_t v___x_351_; 
v_a_328_ = lean_ctor_get(v___x_327_, 0);
lean_inc_n(v_a_328_, 2);
v_a_329_ = lean_ctor_get(v___x_327_, 1);
lean_inc(v_a_329_);
lean_dec_ref_known(v___x_327_, 2);
v___x_330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_330_, 0, v_a_328_);
v___x_331_ = l_Lake_ensureJob___redArg___lam__1(v___x_325_, v___x_326_, v___x_330_, v_a_329_);
lean_dec_ref_known(v___x_330_, 1);
v_a_332_ = lean_ctor_get(v___x_331_, 1);
lean_inc(v_a_332_);
lean_dec_ref(v___x_331_);
v___x_333_ = lean_st_ref_get(v___x_323_);
lean_dec(v___x_323_);
v_data_350_ = lean_ctor_get(v___x_333_, 0);
lean_inc_ref(v_data_350_);
lean_dec(v___x_333_);
v___x_351_ = lean_string_validate_utf8(v_data_350_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; lean_object* v___x_353_; 
lean_dec_ref(v_data_350_);
v___x_352_ = lean_obj_once(&l_Lake_ensureJob___redArg___closed__7, &l_Lake_ensureJob___redArg___closed__7_once, _init_l_Lake_ensureJob___redArg___closed__7);
v___x_353_ = l_panic___at___00Lake_ensureJob_spec__0(v___x_352_);
v___y_335_ = v___x_353_;
goto v___jp_334_;
}
else
{
lean_object* v___x_354_; 
v___x_354_ = lean_string_from_utf8_unchecked(v_data_350_);
v___y_335_ = v___x_354_;
goto v___jp_334_;
}
v___jp_334_:
{
lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_336_ = lean_string_utf8_byte_size(v___y_335_);
v___x_337_ = lean_nat_dec_eq(v___x_336_, v___x_321_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_338_ = ((lean_object*)(l_Lake_ensureJob___redArg___closed__3));
v___x_339_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_339_, 0, v___y_335_);
lean_ctor_set(v___x_339_, 1, v___x_321_);
lean_ctor_set(v___x_339_, 2, v___x_336_);
v___x_340_ = l_String_Slice_trimAscii(v___x_339_);
v___x_341_ = l_String_Slice_toString(v___x_340_);
lean_dec_ref(v___x_340_);
v___x_342_ = lean_string_append(v___x_338_, v___x_341_);
lean_dec_ref(v___x_341_);
v___x_343_ = 1;
v___x_344_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_344_, 0, v___x_342_);
lean_ctor_set_uint8(v___x_344_, sizeof(void*)*1, v___x_343_);
v___x_345_ = lean_box(0);
v___x_346_ = lean_array_push(v_a_332_, v___x_344_);
v___x_347_ = l_Lake_ensureJob___redArg___lam__2(v_a_328_, v___x_345_, v_a_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_, v___x_346_);
lean_dec_ref(v_a_266_);
v___y_290_ = v___x_347_;
goto v___jp_289_;
}
else
{
lean_object* v___x_348_; lean_object* v___x_349_; 
lean_dec_ref(v___y_335_);
v___x_348_ = lean_box(0);
v___x_349_ = l_Lake_ensureJob___redArg___lam__2(v_a_328_, v___x_348_, v_a_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_, v_a_332_);
lean_dec_ref(v_a_266_);
v___y_290_ = v___x_349_;
goto v___jp_289_;
}
}
}
else
{
lean_object* v_a_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v_a_358_; 
lean_dec(v___x_323_);
lean_dec_ref(v_a_266_);
v_a_355_ = lean_ctor_get(v___x_327_, 1);
lean_inc(v_a_355_);
lean_dec_ref_known(v___x_327_, 2);
v___x_356_ = lean_box(0);
v___x_357_ = l_Lake_ensureJob___redArg___lam__1(v___x_325_, v___x_326_, v___x_356_, v_a_355_);
v_a_358_ = lean_ctor_get(v___x_357_, 1);
lean_inc(v_a_358_);
lean_dec_ref(v___x_357_);
v_a_275_ = v_a_358_;
goto v___jp_274_;
}
v___jp_274_:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; uint8_t v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
lean_inc_ref(v_a_275_);
v___x_276_ = l_Array_shrink___redArg(v_a_275_, v_iniPos_273_);
v___x_277_ = lean_array_get_size(v_a_275_);
v___x_278_ = l_Array_extract___redArg(v_a_275_, v_iniPos_273_, v___x_277_);
lean_dec_ref(v_a_275_);
v___x_279_ = ((lean_object*)(l_panic___at___00Lake_ensureJob_spec__0___closed__0));
v___x_280_ = lean_unsigned_to_nat(0u);
v___x_281_ = 0;
v___x_282_ = 0;
v___x_283_ = lean_obj_once(&l_Lake_ensureJob___redArg___closed__1, &l_Lake_ensureJob___redArg___closed__1_once, _init_l_Lake_ensureJob___redArg___closed__1);
v___x_284_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_284_, 0, v___x_278_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
lean_ctor_set(v___x_284_, 2, v___x_280_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*3, v___x_281_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*3 + 1, v___x_282_);
lean_ctor_set_uint8(v___x_284_, sizeof(void*)*3 + 2, v___x_282_);
v___x_285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_280_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
v___x_286_ = lean_task_pure(v___x_285_);
v___x_287_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_287_, 0, v___x_286_);
lean_ctor_set(v___x_287_, 1, v_inst_264_);
lean_ctor_set(v___x_287_, 2, v___x_279_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*3, v___x_282_);
v___x_288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
lean_ctor_set(v___x_288_, 1, v___x_276_);
return v___x_288_;
}
v___jp_289_:
{
if (lean_obj_tag(v___y_290_) == 0)
{
lean_object* v_a_291_; lean_object* v_a_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v_a_291_ = lean_ctor_get(v___y_290_, 0);
lean_inc(v_a_291_);
v_a_292_ = lean_ctor_get(v___y_290_, 1);
v___x_293_ = lean_array_get_size(v_a_292_);
v___x_294_ = lean_nat_dec_lt(v_iniPos_273_, v___x_293_);
if (v___x_294_ == 0)
{
lean_dec(v_a_291_);
lean_dec(v_inst_264_);
return v___y_290_;
}
else
{
lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_317_; 
lean_inc(v_a_292_);
v_isSharedCheck_317_ = !lean_is_exclusive(v___y_290_);
if (v_isSharedCheck_317_ == 0)
{
lean_object* v_unused_318_; lean_object* v_unused_319_; 
v_unused_318_ = lean_ctor_get(v___y_290_, 1);
lean_dec(v_unused_318_);
v_unused_319_ = lean_ctor_get(v___y_290_, 0);
lean_dec(v_unused_319_);
v___x_296_ = v___y_290_;
v_isShared_297_ = v_isSharedCheck_317_;
goto v_resetjp_295_;
}
else
{
lean_dec(v___y_290_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_317_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v_task_298_; lean_object* v_caption_299_; uint8_t v_optional_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_315_; 
v_task_298_ = lean_ctor_get(v_a_291_, 0);
v_caption_299_ = lean_ctor_get(v_a_291_, 2);
v_optional_300_ = lean_ctor_get_uint8(v_a_291_, sizeof(void*)*3);
v_isSharedCheck_315_ = !lean_is_exclusive(v_a_291_);
if (v_isSharedCheck_315_ == 0)
{
lean_object* v_unused_316_; 
v_unused_316_ = lean_ctor_get(v_a_291_, 1);
lean_dec(v_unused_316_);
v___x_302_ = v_a_291_;
v_isShared_303_ = v_isSharedCheck_315_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_caption_299_);
lean_inc(v_task_298_);
lean_dec(v_a_291_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_315_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___f_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_310_; 
lean_inc(v_a_292_);
v___x_304_ = l_Array_shrink___redArg(v_a_292_, v_iniPos_273_);
v___x_305_ = l_Array_extract___redArg(v_a_292_, v_iniPos_273_, v___x_293_);
lean_dec(v_a_292_);
v___f_306_ = lean_alloc_closure((void*)(l_Lake_ensureJob___redArg___lam__0), 2, 1);
lean_closure_set(v___f_306_, 0, v___x_305_);
v___x_307_ = lean_unsigned_to_nat(0u);
v___x_308_ = lean_task_map(v___f_306_, v_task_298_, v___x_307_, v___x_294_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v_inst_264_);
lean_ctor_set(v___x_302_, 0, v___x_308_);
v___x_310_ = v___x_302_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_308_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v_inst_264_);
lean_ctor_set(v_reuseFailAlloc_314_, 2, v_caption_299_);
lean_ctor_set_uint8(v_reuseFailAlloc_314_, sizeof(void*)*3, v_optional_300_);
v___x_310_ = v_reuseFailAlloc_314_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v___x_312_; 
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 1, v___x_304_);
lean_ctor_set(v___x_296_, 0, v___x_310_);
v___x_312_ = v___x_296_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_310_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v___x_304_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
}
}
}
}
else
{
lean_object* v_a_320_; 
v_a_320_ = lean_ctor_get(v___y_290_, 1);
lean_inc(v_a_320_);
lean_dec_ref_known(v___y_290_, 2);
v_a_275_ = v_a_320_;
goto v___jp_274_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob___redArg___boxed(lean_object* v_inst_359_, lean_object* v_x_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l_Lake_ensureJob___redArg(v_inst_359_, v_x_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
lean_dec_ref(v_a_365_);
lean_dec_ref(v_a_364_);
lean_dec(v_a_363_);
lean_dec(v_a_362_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob(lean_object* v_00_u03b1_369_, lean_object* v_inst_370_, lean_object* v_x_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = l_Lake_ensureJob___redArg(v_inst_370_, v_x_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lake_ensureJob___boxed(lean_object* v_00_u03b1_380_, lean_object* v_inst_381_, lean_object* v_x_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_){
_start:
{
lean_object* v_res_390_; 
v_res_390_ = l_Lake_ensureJob(v_00_u03b1_380_, v_inst_381_, v_x_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec(v_a_385_);
lean_dec(v_a_384_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* l_Lake_withRegisterJob___redArg(lean_object* v_inst_391_, lean_object* v_caption_392_, lean_object* v_x_393_, uint8_t v_optional_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v___x_402_; lean_object* v_a_403_; lean_object* v_a_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_427_; 
v___x_402_ = l_Lake_ensureJob___redArg(v_inst_391_, v_x_393_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_);
v_a_403_ = lean_ctor_get(v___x_402_, 0);
v_a_404_ = lean_ctor_get(v___x_402_, 1);
v_isSharedCheck_427_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_427_ == 0)
{
v___x_406_ = v___x_402_;
v_isShared_407_ = v_isSharedCheck_427_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_a_404_);
lean_inc(v_a_403_);
lean_dec(v___x_402_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_427_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v_task_408_; lean_object* v_kind_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_425_; 
v_task_408_ = lean_ctor_get(v_a_403_, 0);
v_kind_409_ = lean_ctor_get(v_a_403_, 1);
v_isSharedCheck_425_ = !lean_is_exclusive(v_a_403_);
if (v_isSharedCheck_425_ == 0)
{
lean_object* v_unused_426_; 
v_unused_426_ = lean_ctor_get(v_a_403_, 2);
lean_dec(v_unused_426_);
v___x_411_ = v_a_403_;
v_isShared_412_ = v_isSharedCheck_425_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_kind_409_);
lean_inc(v_task_408_);
lean_dec(v_a_403_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_425_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v_registeredJobs_413_; lean_object* v_job_415_; 
v_registeredJobs_413_ = lean_ctor_get(v_a_399_, 4);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 2, v_caption_392_);
v_job_415_ = v___x_411_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v_task_408_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_kind_409_);
lean_ctor_set(v_reuseFailAlloc_424_, 2, v_caption_392_);
v_job_415_ = v_reuseFailAlloc_424_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_422_; 
lean_ctor_set_uint8(v_job_415_, sizeof(void*)*3, v_optional_394_);
v___x_416_ = lean_st_ref_take(v_registeredJobs_413_);
lean_inc_ref(v_job_415_);
v___x_417_ = l_Lake_Job_toOpaque___redArg(v_job_415_);
v___x_418_ = lean_array_push(v___x_416_, v___x_417_);
v___x_419_ = lean_st_ref_put(v_registeredJobs_413_, v___x_418_);
v___x_420_ = l_Lake_Job_renew___redArg(v_job_415_);
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 0, v___x_420_);
v___x_422_ = v___x_406_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_a_404_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
return v___x_422_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_withRegisterJob___redArg___boxed(lean_object* v_inst_428_, lean_object* v_caption_429_, lean_object* v_x_430_, lean_object* v_optional_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
uint8_t v_optional_boxed_439_; lean_object* v_res_440_; 
v_optional_boxed_439_ = lean_unbox(v_optional_431_);
v_res_440_ = l_Lake_withRegisterJob___redArg(v_inst_428_, v_caption_429_, v_x_430_, v_optional_boxed_439_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
lean_dec_ref(v_a_436_);
lean_dec_ref(v_a_435_);
lean_dec(v_a_434_);
lean_dec(v_a_433_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l_Lake_withRegisterJob(lean_object* v_00_u03b1_441_, lean_object* v_inst_442_, lean_object* v_caption_443_, lean_object* v_x_444_, uint8_t v_optional_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v___x_453_; lean_object* v_a_454_; lean_object* v_a_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_478_; 
v___x_453_ = l_Lake_ensureJob___redArg(v_inst_442_, v_x_444_, v_a_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
v_a_454_ = lean_ctor_get(v___x_453_, 0);
v_a_455_ = lean_ctor_get(v___x_453_, 1);
v_isSharedCheck_478_ = !lean_is_exclusive(v___x_453_);
if (v_isSharedCheck_478_ == 0)
{
v___x_457_ = v___x_453_;
v_isShared_458_ = v_isSharedCheck_478_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_a_455_);
lean_inc(v_a_454_);
lean_dec(v___x_453_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_478_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v_task_459_; lean_object* v_kind_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_476_; 
v_task_459_ = lean_ctor_get(v_a_454_, 0);
v_kind_460_ = lean_ctor_get(v_a_454_, 1);
v_isSharedCheck_476_ = !lean_is_exclusive(v_a_454_);
if (v_isSharedCheck_476_ == 0)
{
lean_object* v_unused_477_; 
v_unused_477_ = lean_ctor_get(v_a_454_, 2);
lean_dec(v_unused_477_);
v___x_462_ = v_a_454_;
v_isShared_463_ = v_isSharedCheck_476_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_kind_460_);
lean_inc(v_task_459_);
lean_dec(v_a_454_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_476_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v_registeredJobs_464_; lean_object* v_job_466_; 
v_registeredJobs_464_ = lean_ctor_get(v_a_450_, 4);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 2, v_caption_443_);
v_job_466_ = v___x_462_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_task_459_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v_kind_460_);
lean_ctor_set(v_reuseFailAlloc_475_, 2, v_caption_443_);
v_job_466_ = v_reuseFailAlloc_475_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_473_; 
lean_ctor_set_uint8(v_job_466_, sizeof(void*)*3, v_optional_445_);
v___x_467_ = lean_st_ref_take(v_registeredJobs_464_);
lean_inc_ref(v_job_466_);
v___x_468_ = l_Lake_Job_toOpaque___redArg(v_job_466_);
v___x_469_ = lean_array_push(v___x_467_, v___x_468_);
v___x_470_ = lean_st_ref_put(v_registeredJobs_464_, v___x_469_);
v___x_471_ = l_Lake_Job_renew___redArg(v_job_466_);
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 0, v___x_471_);
v___x_473_ = v___x_457_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v___x_471_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v_a_455_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_withRegisterJob___boxed(lean_object* v_00_u03b1_479_, lean_object* v_inst_480_, lean_object* v_caption_481_, lean_object* v_x_482_, lean_object* v_optional_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_){
_start:
{
uint8_t v_optional_boxed_491_; lean_object* v_res_492_; 
v_optional_boxed_491_ = lean_unbox(v_optional_483_);
v_res_492_ = l_Lake_withRegisterJob(v_00_u03b1_479_, v_inst_480_, v_caption_481_, v_x_482_, v_optional_boxed_491_, v_a_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_);
lean_dec_ref(v_a_488_);
lean_dec_ref(v_a_487_);
lean_dec(v_a_486_);
lean_dec(v_a_485_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Lake_maybeRegisterJob___redArg(lean_object* v_caption_493_, lean_object* v_job_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v_task_498_; lean_object* v_kind_499_; lean_object* v_caption_500_; lean_object* v___x_501_; lean_object* v___x_502_; uint8_t v___x_503_; 
v_task_498_ = lean_ctor_get(v_job_494_, 0);
v_kind_499_ = lean_ctor_get(v_job_494_, 1);
v_caption_500_ = lean_ctor_get(v_job_494_, 2);
v___x_501_ = lean_string_utf8_byte_size(v_caption_500_);
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = lean_nat_dec_eq(v___x_501_, v___x_502_);
if (v___x_503_ == 0)
{
lean_object* v___x_504_; 
lean_dec_ref(v_caption_493_);
v___x_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_504_, 0, v_job_494_);
lean_ctor_set(v___x_504_, 1, v_a_496_);
return v___x_504_;
}
else
{
lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_519_; 
lean_inc(v_kind_499_);
lean_inc_ref(v_task_498_);
v_isSharedCheck_519_ = !lean_is_exclusive(v_job_494_);
if (v_isSharedCheck_519_ == 0)
{
lean_object* v_unused_520_; lean_object* v_unused_521_; lean_object* v_unused_522_; 
v_unused_520_ = lean_ctor_get(v_job_494_, 2);
lean_dec(v_unused_520_);
v_unused_521_ = lean_ctor_get(v_job_494_, 1);
lean_dec(v_unused_521_);
v_unused_522_ = lean_ctor_get(v_job_494_, 0);
lean_dec(v_unused_522_);
v___x_506_ = v_job_494_;
v_isShared_507_ = v_isSharedCheck_519_;
goto v_resetjp_505_;
}
else
{
lean_dec(v_job_494_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_519_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v_registeredJobs_508_; uint8_t v___x_509_; lean_object* v_job_511_; 
v_registeredJobs_508_ = lean_ctor_get(v_a_495_, 4);
v___x_509_ = 0;
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 2, v_caption_493_);
v_job_511_ = v___x_506_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_task_498_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_kind_499_);
lean_ctor_set(v_reuseFailAlloc_518_, 2, v_caption_493_);
v_job_511_ = v_reuseFailAlloc_518_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
lean_ctor_set_uint8(v_job_511_, sizeof(void*)*3, v___x_509_);
v___x_512_ = lean_st_ref_take(v_registeredJobs_508_);
lean_inc_ref(v_job_511_);
v___x_513_ = l_Lake_Job_toOpaque___redArg(v_job_511_);
v___x_514_ = lean_array_push(v___x_512_, v___x_513_);
v___x_515_ = lean_st_ref_put(v_registeredJobs_508_, v___x_514_);
v___x_516_ = l_Lake_Job_renew___redArg(v_job_511_);
v___x_517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
lean_ctor_set(v___x_517_, 1, v_a_496_);
return v___x_517_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_maybeRegisterJob___redArg___boxed(lean_object* v_caption_523_, lean_object* v_job_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Lake_maybeRegisterJob___redArg(v_caption_523_, v_job_524_, v_a_525_, v_a_526_);
lean_dec_ref(v_a_525_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Lake_maybeRegisterJob(lean_object* v_00_u03b1_529_, lean_object* v_caption_530_, lean_object* v_job_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_){
_start:
{
lean_object* v_task_539_; lean_object* v_kind_540_; lean_object* v_caption_541_; lean_object* v___x_542_; lean_object* v___x_543_; uint8_t v___x_544_; 
v_task_539_ = lean_ctor_get(v_job_531_, 0);
v_kind_540_ = lean_ctor_get(v_job_531_, 1);
v_caption_541_ = lean_ctor_get(v_job_531_, 2);
v___x_542_ = lean_string_utf8_byte_size(v_caption_541_);
v___x_543_ = lean_unsigned_to_nat(0u);
v___x_544_ = lean_nat_dec_eq(v___x_542_, v___x_543_);
if (v___x_544_ == 0)
{
lean_object* v___x_545_; 
lean_dec_ref(v_caption_530_);
v___x_545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_545_, 0, v_job_531_);
lean_ctor_set(v___x_545_, 1, v_a_537_);
return v___x_545_;
}
else
{
lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_560_; 
lean_inc(v_kind_540_);
lean_inc_ref(v_task_539_);
v_isSharedCheck_560_ = !lean_is_exclusive(v_job_531_);
if (v_isSharedCheck_560_ == 0)
{
lean_object* v_unused_561_; lean_object* v_unused_562_; lean_object* v_unused_563_; 
v_unused_561_ = lean_ctor_get(v_job_531_, 2);
lean_dec(v_unused_561_);
v_unused_562_ = lean_ctor_get(v_job_531_, 1);
lean_dec(v_unused_562_);
v_unused_563_ = lean_ctor_get(v_job_531_, 0);
lean_dec(v_unused_563_);
v___x_547_ = v_job_531_;
v_isShared_548_ = v_isSharedCheck_560_;
goto v_resetjp_546_;
}
else
{
lean_dec(v_job_531_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_560_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v_registeredJobs_549_; uint8_t v___x_550_; lean_object* v_job_552_; 
v_registeredJobs_549_ = lean_ctor_get(v_a_536_, 4);
v___x_550_ = 0;
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 2, v_caption_530_);
v_job_552_ = v___x_547_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v_task_539_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v_kind_540_);
lean_ctor_set(v_reuseFailAlloc_559_, 2, v_caption_530_);
v_job_552_ = v_reuseFailAlloc_559_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
lean_ctor_set_uint8(v_job_552_, sizeof(void*)*3, v___x_550_);
v___x_553_ = lean_st_ref_take(v_registeredJobs_549_);
lean_inc_ref(v_job_552_);
v___x_554_ = l_Lake_Job_toOpaque___redArg(v_job_552_);
v___x_555_ = lean_array_push(v___x_553_, v___x_554_);
v___x_556_ = lean_st_ref_put(v_registeredJobs_549_, v___x_555_);
v___x_557_ = l_Lake_Job_renew___redArg(v_job_552_);
v___x_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
lean_ctor_set(v___x_558_, 1, v_a_537_);
return v___x_558_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_maybeRegisterJob___boxed(lean_object* v_00_u03b1_564_, lean_object* v_caption_565_, lean_object* v_job_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_Lake_maybeRegisterJob(v_00_u03b1_564_, v_caption_565_, v_job_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_);
lean_dec_ref(v_a_571_);
lean_dec_ref(v_a_570_);
lean_dec(v_a_569_);
lean_dec(v_a_568_);
lean_dec_ref(v_a_567_);
return v_res_574_;
}
}
lean_object* runtime_initialize_Lake_Build_Fetch(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Job_Register(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Build_Fetch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Job_Register(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Build_Fetch(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Job_Register(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Build_Fetch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Job_Register(builtin);
}
#ifdef __cplusplus
}
#endif
