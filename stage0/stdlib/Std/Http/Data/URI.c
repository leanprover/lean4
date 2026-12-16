// Lean compiler output
// Module: Std.Http.Data.URI
// Imports: public import Std.Http.Data.URI.Basic public import Std.Http.Data.URI.Parser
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
lean_object* l_Std_Http_URI_Parser_parseURI(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object*, lean_object*);
extern lean_object* l_Std_Http_instInhabitedURI_default;
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint16_t l_Std_Http_URI_Scheme_defaultPort(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Std_Http_instInhabitedRequestTarget_default;
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_Parser_parseRequestTarget(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_Query_insert(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Http_URI_Query_empty;
uint8_t l_Std_Http_URI_instBEqHost_beq(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_Parser_parsePath(lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Std_Http_URI_Parser_parseURIReference(lean_object*, lean_object*);
extern lean_object* l_Std_Http_instInhabitedURIReference_default;
static const lean_string_object l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "expected end of input"};
static const lean_object* l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__0_value)}};
static const lean_object* l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1 = (const lean_object*)&l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x3f___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_RequestTarget_parse_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*9 + 0, .m_other = 9, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(64) << 1) | 1)),((lean_object*)(((size_t)(253) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1))}};
static const lean_object* l_Std_Http_RequestTarget_parse_x3f___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_parse_x3f___closed__0_value;
static const lean_closure_object l_Std_Http_RequestTarget_parse_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_RequestTarget_parse_x3f___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_RequestTarget_parse_x3f___closed__0_value)} };
static const lean_object* l_Std_Http_RequestTarget_parse_x3f___closed__1 = (const lean_object*)&l_Std_Http_RequestTarget_parse_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x3f(lean_object*);
static const lean_string_object l_Std_Http_RequestTarget_parse_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Std.Http.Data.URI"};
static const lean_object* l_Std_Http_RequestTarget_parse_x21___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_parse_x21___closed__0_value;
static const lean_string_object l_Std_Http_RequestTarget_parse_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Std.Http.RequestTarget.parse!"};
static const lean_object* l_Std_Http_RequestTarget_parse_x21___closed__1 = (const lean_object*)&l_Std_Http_RequestTarget_parse_x21___closed__1_value;
static const lean_string_object l_Std_Http_RequestTarget_parse_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "invalid request target"};
static const lean_object* l_Std_Http_RequestTarget_parse_x21___closed__2 = (const lean_object*)&l_Std_Http_RequestTarget_parse_x21___closed__2_value;
static lean_once_cell_t l_Std_Http_RequestTarget_parse_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_RequestTarget_parse_x21___closed__3;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x21(lean_object*);
static const lean_string_object l_Std_Http_RequestTarget_originForm_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Http.RequestTarget.originForm!"};
static const lean_object* l_Std_Http_RequestTarget_originForm_x21___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_originForm_x21___closed__0_value;
static const lean_string_object l_Std_Http_RequestTarget_originForm_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "invalid origin-form request target: "};
static const lean_object* l_Std_Http_RequestTarget_originForm_x21___closed__1 = (const lean_object*)&l_Std_Http_RequestTarget_originForm_x21___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_originForm_x21(lean_object*);
static const lean_array_object l_Std_Http_RequestTarget_pathOrRoot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_RequestTarget_pathOrRoot___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_pathOrRoot___closed__0_value;
static const lean_ctor_object l_Std_Http_RequestTarget_pathOrRoot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_RequestTarget_pathOrRoot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_RequestTarget_pathOrRoot___closed__1 = (const lean_object*)&l_Std_Http_RequestTarget_pathOrRoot___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_pathOrRoot(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_pathOrRoot___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_setQueryParam(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URIReference_parse_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URIReference_parse_x3f___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_RequestTarget_parse_x3f___closed__0_value)} };
static const lean_object* l_Std_Http_URIReference_parse_x3f___closed__0 = (const lean_object*)&l_Std_Http_URIReference_parse_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f(lean_object*);
static const lean_string_object l_Std_Http_URIReference_parse_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Std.Http.URIReference.parse!"};
static const lean_object* l_Std_Http_URIReference_parse_x21___closed__0 = (const lean_object*)&l_Std_Http_URIReference_parse_x21___closed__0_value;
static const lean_string_object l_Std_Http_URIReference_parse_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "invalid URI reference"};
static const lean_object* l_Std_Http_URIReference_parse_x21___closed__1 = (const lean_object*)&l_Std_Http_URIReference_parse_x21___closed__1_value;
static lean_once_cell_t l_Std_Http_URIReference_parse_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URIReference_parse_x21___closed__2;
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x21(lean_object*);
LEAN_EXPORT uint16_t l_Std_Http_URI_port(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_port___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_host_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_originTarget(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_originTarget___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_origin_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_toOriginRequest_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_parse_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_parse_x3f___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_RequestTarget_parse_x3f___closed__0_value)} };
static const lean_object* l_Std_Http_URI_parse_x3f___closed__0 = (const lean_object*)&l_Std_Http_URI_parse_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f(lean_object*);
static const lean_string_object l_Std_Http_URI_parse_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Http.URI.parse!"};
static const lean_object* l_Std_Http_URI_parse_x21___closed__0 = (const lean_object*)&l_Std_Http_URI_parse_x21___closed__0_value;
static const lean_string_object l_Std_Http_URI_parse_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "invalid URI"};
static const lean_object* l_Std_Http_URI_parse_x21___closed__1 = (const lean_object*)&l_Std_Http_URI_parse_x21___closed__1_value;
static lean_once_cell_t l_Std_Http_URI_parse_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_parse_x21___closed__2;
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x21(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_Path_parse_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_Path_parse_x3f___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_Http_RequestTarget_parse_x3f___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Std_Http_URI_Path_parse_x3f___closed__0 = (const lean_object*)&l_Std_Http_URI_Path_parse_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parseOrRoot(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x3f___lam__0(lean_object* v___x_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = l_Std_Http_URI_Parser_parseRequestTarget(v___x_4_, v___y_5_);
if (lean_obj_tag(v___x_6_) == 0)
{
lean_object* v_pos_7_; lean_object* v_array_8_; lean_object* v_idx_9_; lean_object* v___x_10_; uint8_t v___x_11_; 
v_pos_7_ = lean_ctor_get(v___x_6_, 0);
v_array_8_ = lean_ctor_get(v_pos_7_, 0);
v_idx_9_ = lean_ctor_get(v_pos_7_, 1);
v___x_10_ = lean_byte_array_size(v_array_8_);
v___x_11_ = lean_nat_dec_lt(v_idx_9_, v___x_10_);
if (v___x_11_ == 0)
{
return v___x_6_;
}
else
{
lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_19_; 
lean_inc(v_pos_7_);
v_isSharedCheck_19_ = !lean_is_exclusive(v___x_6_);
if (v_isSharedCheck_19_ == 0)
{
lean_object* v_unused_20_; lean_object* v_unused_21_; 
v_unused_20_ = lean_ctor_get(v___x_6_, 1);
lean_dec(v_unused_20_);
v_unused_21_ = lean_ctor_get(v___x_6_, 0);
lean_dec(v_unused_21_);
v___x_13_ = v___x_6_;
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
else
{
lean_dec(v___x_6_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___x_15_; lean_object* v___x_17_; 
v___x_15_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1));
if (v_isShared_14_ == 0)
{
lean_ctor_set_tag(v___x_13_, 1);
lean_ctor_set(v___x_13_, 1, v___x_15_);
v___x_17_ = v___x_13_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_18_; 
v_reuseFailAlloc_18_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_18_, 0, v_pos_7_);
lean_ctor_set(v_reuseFailAlloc_18_, 1, v___x_15_);
v___x_17_ = v_reuseFailAlloc_18_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
return v___x_17_;
}
}
}
}
else
{
return v___x_6_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x3f___lam__0___boxed(lean_object* v___x_22_, lean_object* v___y_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Std_Http_RequestTarget_parse_x3f___lam__0(v___x_22_, v___y_23_);
lean_dec_ref(v___x_22_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x3f(lean_object* v_string_32_){
_start:
{
lean_object* v___f_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v___f_33_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___closed__1));
v___x_34_ = lean_string_to_utf8(v_string_32_);
v___x_35_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_33_, v___x_34_);
if (lean_obj_tag(v___x_35_) == 0)
{
lean_object* v___x_36_; 
lean_dec_ref_known(v___x_35_, 1);
v___x_36_ = lean_box(0);
return v___x_36_;
}
else
{
lean_object* v_a_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_44_; 
v_a_37_ = lean_ctor_get(v___x_35_, 0);
v_isSharedCheck_44_ = !lean_is_exclusive(v___x_35_);
if (v_isSharedCheck_44_ == 0)
{
v___x_39_ = v___x_35_;
v_isShared_40_ = v_isSharedCheck_44_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_a_37_);
lean_dec(v___x_35_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_44_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v___x_42_; 
if (v_isShared_40_ == 0)
{
v___x_42_ = v___x_39_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_43_; 
v_reuseFailAlloc_43_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_43_, 0, v_a_37_);
v___x_42_ = v_reuseFailAlloc_43_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
return v___x_42_;
}
}
}
}
}
static lean_object* _init_l_Std_Http_RequestTarget_parse_x21___closed__3(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_48_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__2));
v___x_49_ = lean_unsigned_to_nat(12u);
v___x_50_ = lean_unsigned_to_nat(45u);
v___x_51_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__1));
v___x_52_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__0));
v___x_53_ = l_mkPanicMessageWithDecl(v___x_52_, v___x_51_, v___x_50_, v___x_49_, v___x_48_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x21(lean_object* v_string_54_){
_start:
{
lean_object* v___f_55_; lean_object* v___x_56_; lean_object* v___x_57_; 
v___f_55_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___closed__1));
v___x_56_ = lean_string_to_utf8(v_string_54_);
v___x_57_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_55_, v___x_56_);
if (lean_obj_tag(v___x_57_) == 0)
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
lean_dec_ref_known(v___x_57_, 1);
v___x_58_ = l_Std_Http_instInhabitedRequestTarget_default;
v___x_59_ = lean_obj_once(&l_Std_Http_RequestTarget_parse_x21___closed__3, &l_Std_Http_RequestTarget_parse_x21___closed__3_once, _init_l_Std_Http_RequestTarget_parse_x21___closed__3);
v___x_60_ = l_panic___redArg(v___x_58_, v___x_59_);
return v___x_60_;
}
else
{
lean_object* v_a_61_; 
v_a_61_ = lean_ctor_get(v___x_57_, 0);
lean_inc(v_a_61_);
lean_dec_ref_known(v___x_57_, 1);
return v_a_61_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_originForm_x21(lean_object* v_path_64_){
_start:
{
lean_object* v___x_65_; lean_object* v___f_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_65_ = l_Std_Http_instInhabitedRequestTarget_default;
v___f_75_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___closed__1));
lean_inc_ref(v_path_64_);
v___x_76_ = lean_string_to_utf8(v_path_64_);
v___x_77_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_75_, v___x_76_);
if (lean_obj_tag(v___x_77_) == 0)
{
lean_dec_ref_known(v___x_77_, 1);
goto v___jp_66_;
}
else
{
lean_object* v_a_78_; 
v_a_78_ = lean_ctor_get(v___x_77_, 0);
lean_inc(v_a_78_);
lean_dec_ref_known(v___x_77_, 1);
if (lean_obj_tag(v_a_78_) == 0)
{
lean_dec_ref(v_path_64_);
return v_a_78_;
}
else
{
lean_dec(v_a_78_);
goto v___jp_66_;
}
}
v___jp_66_:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_67_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__0));
v___x_68_ = ((lean_object*)(l_Std_Http_RequestTarget_originForm_x21___closed__0));
v___x_69_ = lean_unsigned_to_nat(55u);
v___x_70_ = lean_unsigned_to_nat(9u);
v___x_71_ = ((lean_object*)(l_Std_Http_RequestTarget_originForm_x21___closed__1));
v___x_72_ = lean_string_append(v___x_71_, v_path_64_);
lean_dec_ref(v_path_64_);
v___x_73_ = l_mkPanicMessageWithDecl(v___x_67_, v___x_68_, v___x_69_, v___x_70_, v___x_72_);
lean_dec_ref(v___x_72_);
v___x_74_ = l_panic___redArg(v___x_65_, v___x_73_);
return v___x_74_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_pathOrRoot(lean_object* v_x_84_){
_start:
{
switch(lean_obj_tag(v_x_84_))
{
case 0:
{
lean_object* v_path_85_; 
v_path_85_ = lean_ctor_get(v_x_84_, 0);
lean_inc_ref(v_path_85_);
return v_path_85_;
}
case 1:
{
lean_object* v_uri_86_; lean_object* v_path_87_; 
v_uri_86_ = lean_ctor_get(v_x_84_, 0);
v_path_87_ = lean_ctor_get(v_uri_86_, 2);
lean_inc_ref(v_path_87_);
return v_path_87_;
}
default: 
{
lean_object* v___x_88_; 
v___x_88_ = ((lean_object*)(l_Std_Http_RequestTarget_pathOrRoot___closed__1));
return v___x_88_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_pathOrRoot___boxed(lean_object* v_x_89_){
_start:
{
lean_object* v_res_90_; 
v_res_90_ = l_Std_Http_RequestTarget_pathOrRoot(v_x_89_);
lean_dec(v_x_89_);
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_setQueryParam(lean_object* v_target_91_, lean_object* v_key_92_, lean_object* v_value_93_){
_start:
{
switch(lean_obj_tag(v_target_91_))
{
case 0:
{
lean_object* v_path_94_; lean_object* v_query_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_108_; 
v_path_94_ = lean_ctor_get(v_target_91_, 0);
v_query_95_ = lean_ctor_get(v_target_91_, 1);
v_isSharedCheck_108_ = !lean_is_exclusive(v_target_91_);
if (v_isSharedCheck_108_ == 0)
{
v___x_97_ = v_target_91_;
v_isShared_98_ = v_isSharedCheck_108_;
goto v_resetjp_96_;
}
else
{
lean_inc(v_query_95_);
lean_inc(v_path_94_);
lean_dec(v_target_91_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_108_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v___y_100_; 
if (lean_obj_tag(v_query_95_) == 0)
{
lean_object* v___x_106_; 
v___x_106_ = l_Std_Http_URI_Query_empty;
v___y_100_ = v___x_106_;
goto v___jp_99_;
}
else
{
lean_object* v_val_107_; 
v_val_107_ = lean_ctor_get(v_query_95_, 0);
lean_inc(v_val_107_);
lean_dec_ref_known(v_query_95_, 1);
v___y_100_ = v_val_107_;
goto v___jp_99_;
}
v___jp_99_:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_101_ = l_Std_Http_URI_Query_insert(v___y_100_, v_key_92_, v_value_93_);
v___x_102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 1, v___x_102_);
v___x_104_ = v___x_97_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v_path_94_);
lean_ctor_set(v_reuseFailAlloc_105_, 1, v___x_102_);
v___x_104_ = v_reuseFailAlloc_105_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
return v___x_104_;
}
}
}
}
case 1:
{
lean_object* v_uri_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_134_; 
v_uri_109_ = lean_ctor_get(v_target_91_, 0);
v_isSharedCheck_134_ = !lean_is_exclusive(v_target_91_);
if (v_isSharedCheck_134_ == 0)
{
v___x_111_ = v_target_91_;
v_isShared_112_ = v_isSharedCheck_134_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_uri_109_);
lean_dec(v_target_91_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_134_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v_scheme_113_; lean_object* v_authority_114_; lean_object* v_path_115_; lean_object* v_query_116_; lean_object* v_fragment_117_; lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_133_; 
v_scheme_113_ = lean_ctor_get(v_uri_109_, 0);
v_authority_114_ = lean_ctor_get(v_uri_109_, 1);
v_path_115_ = lean_ctor_get(v_uri_109_, 2);
v_query_116_ = lean_ctor_get(v_uri_109_, 3);
v_fragment_117_ = lean_ctor_get(v_uri_109_, 4);
v_isSharedCheck_133_ = !lean_is_exclusive(v_uri_109_);
if (v_isSharedCheck_133_ == 0)
{
v___x_119_ = v_uri_109_;
v_isShared_120_ = v_isSharedCheck_133_;
goto v_resetjp_118_;
}
else
{
lean_inc(v_fragment_117_);
lean_inc(v_query_116_);
lean_inc(v_path_115_);
lean_inc(v_authority_114_);
lean_inc(v_scheme_113_);
lean_dec(v_uri_109_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_133_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
lean_object* v___y_122_; 
if (lean_obj_tag(v_query_116_) == 0)
{
lean_object* v___x_131_; 
v___x_131_ = l_Std_Http_URI_Query_empty;
v___y_122_ = v___x_131_;
goto v___jp_121_;
}
else
{
lean_object* v_val_132_; 
v_val_132_ = lean_ctor_get(v_query_116_, 0);
lean_inc(v_val_132_);
lean_dec_ref_known(v_query_116_, 1);
v___y_122_ = v_val_132_;
goto v___jp_121_;
}
v___jp_121_:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_126_; 
v___x_123_ = l_Std_Http_URI_Query_insert(v___y_122_, v_key_92_, v_value_93_);
v___x_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
if (v_isShared_120_ == 0)
{
lean_ctor_set(v___x_119_, 3, v___x_124_);
v___x_126_ = v___x_119_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_scheme_113_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v_authority_114_);
lean_ctor_set(v_reuseFailAlloc_130_, 2, v_path_115_);
lean_ctor_set(v_reuseFailAlloc_130_, 3, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_130_, 4, v_fragment_117_);
v___x_126_ = v_reuseFailAlloc_130_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
lean_object* v___x_128_; 
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 0, v___x_126_);
v___x_128_ = v___x_111_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v___x_126_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
}
}
}
}
default: 
{
lean_dec_ref(v_value_93_);
lean_dec_ref(v_key_92_);
return v_target_91_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f___lam__0(lean_object* v___x_135_, lean_object* v___y_136_){
_start:
{
lean_object* v___x_137_; 
v___x_137_ = l_Std_Http_URI_Parser_parseURIReference(v___x_135_, v___y_136_);
if (lean_obj_tag(v___x_137_) == 0)
{
lean_object* v_pos_138_; lean_object* v_array_139_; lean_object* v_idx_140_; lean_object* v___x_141_; uint8_t v___x_142_; 
v_pos_138_ = lean_ctor_get(v___x_137_, 0);
v_array_139_ = lean_ctor_get(v_pos_138_, 0);
v_idx_140_ = lean_ctor_get(v_pos_138_, 1);
v___x_141_ = lean_byte_array_size(v_array_139_);
v___x_142_ = lean_nat_dec_lt(v_idx_140_, v___x_141_);
if (v___x_142_ == 0)
{
return v___x_137_;
}
else
{
lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_150_; 
lean_inc(v_pos_138_);
v_isSharedCheck_150_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_150_ == 0)
{
lean_object* v_unused_151_; lean_object* v_unused_152_; 
v_unused_151_ = lean_ctor_get(v___x_137_, 1);
lean_dec(v_unused_151_);
v_unused_152_ = lean_ctor_get(v___x_137_, 0);
lean_dec(v_unused_152_);
v___x_144_ = v___x_137_;
v_isShared_145_ = v_isSharedCheck_150_;
goto v_resetjp_143_;
}
else
{
lean_dec(v___x_137_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_150_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_146_; lean_object* v___x_148_; 
v___x_146_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1));
if (v_isShared_145_ == 0)
{
lean_ctor_set_tag(v___x_144_, 1);
lean_ctor_set(v___x_144_, 1, v___x_146_);
v___x_148_ = v___x_144_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_pos_138_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v___x_146_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
return v___x_148_;
}
}
}
}
else
{
return v___x_137_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f___lam__0___boxed(lean_object* v___x_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Std_Http_URIReference_parse_x3f___lam__0(v___x_153_, v___y_154_);
lean_dec_ref(v___x_153_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f(lean_object* v_string_158_){
_start:
{
lean_object* v___f_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___f_159_ = ((lean_object*)(l_Std_Http_URIReference_parse_x3f___closed__0));
v___x_160_ = lean_string_to_utf8(v_string_158_);
v___x_161_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_159_, v___x_160_);
if (lean_obj_tag(v___x_161_) == 0)
{
lean_object* v___x_162_; 
lean_dec_ref_known(v___x_161_, 1);
v___x_162_ = lean_box(0);
return v___x_162_;
}
else
{
lean_object* v_a_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_170_; 
v_a_163_ = lean_ctor_get(v___x_161_, 0);
v_isSharedCheck_170_ = !lean_is_exclusive(v___x_161_);
if (v_isSharedCheck_170_ == 0)
{
v___x_165_ = v___x_161_;
v_isShared_166_ = v_isSharedCheck_170_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_a_163_);
lean_dec(v___x_161_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_170_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v___x_168_; 
if (v_isShared_166_ == 0)
{
v___x_168_ = v___x_165_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_a_163_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
return v___x_168_;
}
}
}
}
}
static lean_object* _init_l_Std_Http_URIReference_parse_x21___closed__2(void){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_173_ = ((lean_object*)(l_Std_Http_URIReference_parse_x21___closed__1));
v___x_174_ = lean_unsigned_to_nat(12u);
v___x_175_ = lean_unsigned_to_nat(106u);
v___x_176_ = ((lean_object*)(l_Std_Http_URIReference_parse_x21___closed__0));
v___x_177_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__0));
v___x_178_ = l_mkPanicMessageWithDecl(v___x_177_, v___x_176_, v___x_175_, v___x_174_, v___x_173_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x21(lean_object* v_string_179_){
_start:
{
lean_object* v___f_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___f_180_ = ((lean_object*)(l_Std_Http_URIReference_parse_x3f___closed__0));
v___x_181_ = lean_string_to_utf8(v_string_179_);
v___x_182_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_180_, v___x_181_);
if (lean_obj_tag(v___x_182_) == 0)
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
lean_dec_ref_known(v___x_182_, 1);
v___x_183_ = l_Std_Http_instInhabitedURIReference_default;
v___x_184_ = lean_obj_once(&l_Std_Http_URIReference_parse_x21___closed__2, &l_Std_Http_URIReference_parse_x21___closed__2_once, _init_l_Std_Http_URIReference_parse_x21___closed__2);
v___x_185_ = l_panic___redArg(v___x_183_, v___x_184_);
return v___x_185_;
}
else
{
lean_object* v_a_186_; 
v_a_186_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_a_186_);
lean_dec_ref_known(v___x_182_, 1);
return v_a_186_;
}
}
}
LEAN_EXPORT uint16_t l_Std_Http_URI_port(lean_object* v_uri_187_){
_start:
{
lean_object* v_authority_188_; 
v_authority_188_ = lean_ctor_get(v_uri_187_, 1);
if (lean_obj_tag(v_authority_188_) == 0)
{
lean_object* v_scheme_189_; uint16_t v___x_190_; 
v_scheme_189_ = lean_ctor_get(v_uri_187_, 0);
v___x_190_ = l_Std_Http_URI_Scheme_defaultPort(v_scheme_189_);
return v___x_190_;
}
else
{
lean_object* v_val_191_; lean_object* v_port_192_; 
v_val_191_ = lean_ctor_get(v_authority_188_, 0);
v_port_192_ = lean_ctor_get(v_val_191_, 2);
if (lean_obj_tag(v_port_192_) == 2)
{
uint16_t v_port_193_; 
v_port_193_ = lean_ctor_get_uint16(v_port_192_, 0);
return v_port_193_;
}
else
{
lean_object* v_scheme_194_; uint16_t v___x_195_; 
v_scheme_194_ = lean_ctor_get(v_uri_187_, 0);
v___x_195_ = l_Std_Http_URI_Scheme_defaultPort(v_scheme_194_);
return v___x_195_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_port___boxed(lean_object* v_uri_196_){
_start:
{
uint16_t v_res_197_; lean_object* v_r_198_; 
v_res_197_ = l_Std_Http_URI_port(v_uri_196_);
lean_dec_ref(v_uri_196_);
v_r_198_ = lean_box(v_res_197_);
return v_r_198_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_host_x3f(lean_object* v_uri_199_){
_start:
{
lean_object* v_authority_200_; 
v_authority_200_ = lean_ctor_get(v_uri_199_, 1);
lean_inc(v_authority_200_);
lean_dec_ref(v_uri_199_);
if (lean_obj_tag(v_authority_200_) == 0)
{
lean_object* v___x_201_; 
v___x_201_ = lean_box(0);
return v___x_201_;
}
else
{
lean_object* v_val_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_213_; 
v_val_202_ = lean_ctor_get(v_authority_200_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v_authority_200_);
if (v_isSharedCheck_213_ == 0)
{
v___x_204_ = v_authority_200_;
v_isShared_205_ = v_isSharedCheck_213_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_val_202_);
lean_dec(v_authority_200_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_213_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v_host_206_; lean_object* v___x_207_; uint8_t v___x_208_; 
v_host_206_ = lean_ctor_get(v_val_202_, 1);
lean_inc(v_host_206_);
lean_dec(v_val_202_);
v___x_207_ = lean_box(3);
v___x_208_ = l_Std_Http_URI_instBEqHost_beq(v_host_206_, v___x_207_);
if (v___x_208_ == 0)
{
lean_object* v___x_210_; 
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 0, v_host_206_);
v___x_210_ = v___x_204_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_host_206_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
else
{
lean_object* v___x_212_; 
lean_dec(v_host_206_);
lean_del_object(v___x_204_);
v___x_212_ = lean_box(0);
return v___x_212_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_originTarget(lean_object* v_uri_214_){
_start:
{
lean_object* v_path_215_; lean_object* v_query_216_; lean_object* v___x_217_; 
v_path_215_ = lean_ctor_get(v_uri_214_, 2);
v_query_216_ = lean_ctor_get(v_uri_214_, 3);
lean_inc(v_query_216_);
lean_inc_ref(v_path_215_);
v___x_217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_217_, 0, v_path_215_);
lean_ctor_set(v___x_217_, 1, v_query_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_originTarget___boxed(lean_object* v_uri_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_Std_Http_URI_originTarget(v_uri_218_);
lean_dec_ref(v_uri_218_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_origin_x3f(lean_object* v_uri_220_){
_start:
{
lean_object* v___x_221_; 
lean_inc_ref(v_uri_220_);
v___x_221_ = l_Std_Http_URI_host_x3f(v_uri_220_);
if (lean_obj_tag(v___x_221_) == 0)
{
lean_object* v___x_222_; 
lean_dec_ref(v_uri_220_);
v___x_222_ = lean_box(0);
return v___x_222_;
}
else
{
lean_object* v_val_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_233_; 
v_val_223_ = lean_ctor_get(v___x_221_, 0);
v_isSharedCheck_233_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_233_ == 0)
{
v___x_225_ = v___x_221_;
v_isShared_226_ = v_isSharedCheck_233_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_val_223_);
lean_dec(v___x_221_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_233_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v_scheme_227_; uint16_t v___x_228_; lean_object* v___x_229_; lean_object* v___x_231_; 
v_scheme_227_ = lean_ctor_get(v_uri_220_, 0);
lean_inc_ref(v_scheme_227_);
v___x_228_ = l_Std_Http_URI_port(v_uri_220_);
lean_dec_ref(v_uri_220_);
v___x_229_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_229_, 0, v_scheme_227_);
lean_ctor_set(v___x_229_, 1, v_val_223_);
lean_ctor_set_uint16(v___x_229_, sizeof(void*)*2, v___x_228_);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 0, v___x_229_);
v___x_231_ = v___x_225_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_229_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_toOriginRequest_x3f(lean_object* v_uri_234_){
_start:
{
lean_object* v___x_235_; 
lean_inc_ref(v_uri_234_);
v___x_235_ = l_Std_Http_URI_host_x3f(v_uri_234_);
if (lean_obj_tag(v___x_235_) == 0)
{
lean_object* v___x_236_; 
lean_dec_ref(v_uri_234_);
v___x_236_ = lean_box(0);
return v___x_236_;
}
else
{
lean_object* v_val_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_251_; 
v_val_237_ = lean_ctor_get(v___x_235_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v___x_235_);
if (v_isSharedCheck_251_ == 0)
{
v___x_239_ = v___x_235_;
v_isShared_240_ = v_isSharedCheck_251_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_val_237_);
lean_dec(v___x_235_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_251_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v_scheme_241_; uint16_t v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_249_; 
v_scheme_241_ = lean_ctor_get(v_uri_234_, 0);
lean_inc_ref(v_scheme_241_);
v___x_242_ = l_Std_Http_URI_port(v_uri_234_);
v___x_243_ = l_Std_Http_URI_originTarget(v_uri_234_);
lean_dec_ref(v_uri_234_);
v___x_244_ = lean_box(v___x_242_);
v___x_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
lean_ctor_set(v___x_245_, 1, v___x_243_);
v___x_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_246_, 0, v_val_237_);
lean_ctor_set(v___x_246_, 1, v___x_245_);
v___x_247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_247_, 0, v_scheme_241_);
lean_ctor_set(v___x_247_, 1, v___x_246_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 0, v___x_247_);
v___x_249_ = v___x_239_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___x_247_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
return v___x_249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f___lam__0(lean_object* v___x_252_, lean_object* v___y_253_){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = l_Std_Http_URI_Parser_parseURI(v___x_252_, v___y_253_);
if (lean_obj_tag(v___x_254_) == 0)
{
lean_object* v_pos_255_; lean_object* v_array_256_; lean_object* v_idx_257_; lean_object* v___x_258_; uint8_t v___x_259_; 
v_pos_255_ = lean_ctor_get(v___x_254_, 0);
v_array_256_ = lean_ctor_get(v_pos_255_, 0);
v_idx_257_ = lean_ctor_get(v_pos_255_, 1);
v___x_258_ = lean_byte_array_size(v_array_256_);
v___x_259_ = lean_nat_dec_lt(v_idx_257_, v___x_258_);
if (v___x_259_ == 0)
{
return v___x_254_;
}
else
{
lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_267_; 
lean_inc(v_pos_255_);
v_isSharedCheck_267_ = !lean_is_exclusive(v___x_254_);
if (v_isSharedCheck_267_ == 0)
{
lean_object* v_unused_268_; lean_object* v_unused_269_; 
v_unused_268_ = lean_ctor_get(v___x_254_, 1);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v___x_254_, 0);
lean_dec(v_unused_269_);
v___x_261_ = v___x_254_;
v_isShared_262_ = v_isSharedCheck_267_;
goto v_resetjp_260_;
}
else
{
lean_dec(v___x_254_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_267_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_263_; lean_object* v___x_265_; 
v___x_263_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1));
if (v_isShared_262_ == 0)
{
lean_ctor_set_tag(v___x_261_, 1);
lean_ctor_set(v___x_261_, 1, v___x_263_);
v___x_265_ = v___x_261_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_pos_255_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v___x_263_);
v___x_265_ = v_reuseFailAlloc_266_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
return v___x_265_;
}
}
}
}
else
{
return v___x_254_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f___lam__0___boxed(lean_object* v___x_270_, lean_object* v___y_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l_Std_Http_URI_parse_x3f___lam__0(v___x_270_, v___y_271_);
lean_dec_ref(v___x_270_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f(lean_object* v_string_275_){
_start:
{
lean_object* v___f_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___f_276_ = ((lean_object*)(l_Std_Http_URI_parse_x3f___closed__0));
v___x_277_ = lean_string_to_utf8(v_string_275_);
v___x_278_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_276_, v___x_277_);
if (lean_obj_tag(v___x_278_) == 0)
{
lean_object* v___x_279_; 
lean_dec_ref_known(v___x_278_, 1);
v___x_279_ = lean_box(0);
return v___x_279_;
}
else
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_287_; 
v_a_280_ = lean_ctor_get(v___x_278_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_278_);
if (v_isSharedCheck_287_ == 0)
{
v___x_282_ = v___x_278_;
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v___x_278_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_a_280_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
}
}
static lean_object* _init_l_Std_Http_URI_parse_x21___closed__2(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_290_ = ((lean_object*)(l_Std_Http_URI_parse_x21___closed__1));
v___x_291_ = lean_unsigned_to_nat(12u);
v___x_292_ = lean_unsigned_to_nat(172u);
v___x_293_ = ((lean_object*)(l_Std_Http_URI_parse_x21___closed__0));
v___x_294_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__0));
v___x_295_ = l_mkPanicMessageWithDecl(v___x_294_, v___x_293_, v___x_292_, v___x_291_, v___x_290_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x21(lean_object* v_string_296_){
_start:
{
lean_object* v___f_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___f_297_ = ((lean_object*)(l_Std_Http_URI_parse_x3f___closed__0));
v___x_298_ = lean_string_to_utf8(v_string_296_);
v___x_299_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_297_, v___x_298_);
if (lean_obj_tag(v___x_299_) == 0)
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
lean_dec_ref_known(v___x_299_, 1);
v___x_300_ = l_Std_Http_instInhabitedURI_default;
v___x_301_ = lean_obj_once(&l_Std_Http_URI_parse_x21___closed__2, &l_Std_Http_URI_parse_x21___closed__2_once, _init_l_Std_Http_URI_parse_x21___closed__2);
v___x_302_ = l_panic___redArg(v___x_300_, v___x_301_);
return v___x_302_;
}
else
{
lean_object* v_a_303_; 
v_a_303_ = lean_ctor_get(v___x_299_, 0);
lean_inc(v_a_303_);
lean_dec_ref_known(v___x_299_, 1);
return v_a_303_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f___lam__0(lean_object* v___x_304_, uint8_t v___x_305_, lean_object* v___y_306_){
_start:
{
lean_object* v___x_307_; 
v___x_307_ = l_Std_Http_URI_Parser_parsePath(v___x_304_, v___x_305_, v___x_305_, v___y_306_);
if (lean_obj_tag(v___x_307_) == 0)
{
lean_object* v_pos_308_; lean_object* v_array_309_; lean_object* v_idx_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v_pos_308_ = lean_ctor_get(v___x_307_, 0);
v_array_309_ = lean_ctor_get(v_pos_308_, 0);
v_idx_310_ = lean_ctor_get(v_pos_308_, 1);
v___x_311_ = lean_byte_array_size(v_array_309_);
v___x_312_ = lean_nat_dec_lt(v_idx_310_, v___x_311_);
if (v___x_312_ == 0)
{
return v___x_307_;
}
else
{
lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_320_; 
lean_inc(v_pos_308_);
v_isSharedCheck_320_ = !lean_is_exclusive(v___x_307_);
if (v_isSharedCheck_320_ == 0)
{
lean_object* v_unused_321_; lean_object* v_unused_322_; 
v_unused_321_ = lean_ctor_get(v___x_307_, 1);
lean_dec(v_unused_321_);
v_unused_322_ = lean_ctor_get(v___x_307_, 0);
lean_dec(v_unused_322_);
v___x_314_ = v___x_307_;
v_isShared_315_ = v_isSharedCheck_320_;
goto v_resetjp_313_;
}
else
{
lean_dec(v___x_307_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_320_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___x_316_; lean_object* v___x_318_; 
v___x_316_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1));
if (v_isShared_315_ == 0)
{
lean_ctor_set_tag(v___x_314_, 1);
lean_ctor_set(v___x_314_, 1, v___x_316_);
v___x_318_ = v___x_314_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v_pos_308_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v___x_316_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
}
else
{
return v___x_307_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f___lam__0___boxed(lean_object* v___x_323_, lean_object* v___x_324_, lean_object* v___y_325_){
_start:
{
uint8_t v___x_263__boxed_326_; lean_object* v_res_327_; 
v___x_263__boxed_326_ = lean_unbox(v___x_324_);
v_res_327_ = l_Std_Http_URI_Path_parse_x3f___lam__0(v___x_323_, v___x_263__boxed_326_, v___y_325_);
lean_dec_ref(v___x_323_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f(lean_object* v_s_332_){
_start:
{
lean_object* v___f_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___f_333_ = ((lean_object*)(l_Std_Http_URI_Path_parse_x3f___closed__0));
v___x_334_ = lean_string_to_utf8(v_s_332_);
v___x_335_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_333_, v___x_334_);
if (lean_obj_tag(v___x_335_) == 0)
{
lean_object* v___x_336_; 
lean_dec_ref_known(v___x_335_, 1);
v___x_336_ = lean_box(0);
return v___x_336_;
}
else
{
lean_object* v_a_337_; lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_344_; 
v_a_337_ = lean_ctor_get(v___x_335_, 0);
v_isSharedCheck_344_ = !lean_is_exclusive(v___x_335_);
if (v_isSharedCheck_344_ == 0)
{
v___x_339_ = v___x_335_;
v_isShared_340_ = v_isSharedCheck_344_;
goto v_resetjp_338_;
}
else
{
lean_inc(v_a_337_);
lean_dec(v___x_335_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_344_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
lean_object* v___x_342_; 
if (v_isShared_340_ == 0)
{
v___x_342_ = v___x_339_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v_a_337_);
v___x_342_ = v_reuseFailAlloc_343_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
return v___x_342_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parseOrRoot(lean_object* v_s_345_){
_start:
{
lean_object* v___f_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
v___f_346_ = ((lean_object*)(l_Std_Http_URI_Path_parse_x3f___closed__0));
v___x_347_ = lean_string_to_utf8(v_s_345_);
v___x_348_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_346_, v___x_347_);
if (lean_obj_tag(v___x_348_) == 0)
{
lean_object* v___x_349_; 
lean_dec_ref_known(v___x_348_, 1);
v___x_349_ = ((lean_object*)(l_Std_Http_RequestTarget_pathOrRoot___closed__1));
return v___x_349_;
}
else
{
lean_object* v_a_350_; 
v_a_350_ = lean_ctor_get(v___x_348_, 0);
lean_inc(v_a_350_);
lean_dec_ref_known(v___x_348_, 1);
return v_a_350_;
}
}
}
lean_object* runtime_initialize_Std_Http_Data_URI_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_URI_Parser(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_URI(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Http_Data_URI_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_URI_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_URI(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Http_Data_URI_Basic(uint8_t builtin);
lean_object* initialize_Std_Http_Data_URI_Parser(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_URI(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Http_Data_URI_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_URI_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_URI(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_URI(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_URI(builtin);
}
#ifdef __cplusplus
}
#endif
