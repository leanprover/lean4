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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object*, lean_object*);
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
if (lean_ptr_tag(v___x_6_) == 0)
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
lean_object* v___f_33_; lean_object* v___x_34_; lean_object* v___y_35_; uint8_t v___y_36_; 
v___f_33_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___closed__1));
v___x_34_ = lean_string_to_utf8(v_string_32_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_33_, v___x_34_);
v___y_35_ = _res.v0;
v___y_36_ = _res.v1;
}
if (v___y_36_ == 0)
{
lean_object* v___x_37_; 
lean_dec(v___y_35_);
v___x_37_ = lean_box(0);
return v___x_37_;
}
else
{
lean_object* v___x_38_; 
v___x_38_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_38_, 0, v___y_35_);
return v___x_38_;
}
}
}
static lean_object* _init_l_Std_Http_RequestTarget_parse_x21___closed__3(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_42_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__2));
v___x_43_ = lean_unsigned_to_nat(12u);
v___x_44_ = lean_unsigned_to_nat(45u);
v___x_45_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__1));
v___x_46_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__0));
v___x_47_ = l_mkPanicMessageWithDecl(v___x_46_, v___x_45_, v___x_44_, v___x_43_, v___x_42_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_parse_x21(lean_object* v_string_48_){
_start:
{
lean_object* v___f_49_; lean_object* v___x_50_; lean_object* v___y_51_; uint8_t v___y_52_; 
v___f_49_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___closed__1));
v___x_50_ = lean_string_to_utf8(v_string_48_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_49_, v___x_50_);
v___y_51_ = _res.v0;
v___y_52_ = _res.v1;
}
if (v___y_52_ == 0)
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
lean_dec(v___y_51_);
v___x_53_ = l_Std_Http_instInhabitedRequestTarget_default;
v___x_54_ = lean_obj_once(&l_Std_Http_RequestTarget_parse_x21___closed__3, &l_Std_Http_RequestTarget_parse_x21___closed__3_once, _init_l_Std_Http_RequestTarget_parse_x21___closed__3);
v___x_55_ = l_panic___redArg(v___x_53_, v___x_54_);
return v___x_55_;
}
else
{
return v___y_51_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_originForm_x21(lean_object* v_path_58_){
_start:
{
lean_object* v___x_59_; lean_object* v___f_69_; lean_object* v___x_70_; lean_object* v___y_71_; uint8_t v___y_72_; 
v___x_59_ = l_Std_Http_instInhabitedRequestTarget_default;
v___f_69_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___closed__1));
lean_inc_ref(v_path_58_);
v___x_70_ = lean_string_to_utf8(v_path_58_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_69_, v___x_70_);
v___y_71_ = _res.v0;
v___y_72_ = _res.v1;
}
if (v___y_72_ == 0)
{
lean_dec(v___y_71_);
goto v___jp_60_;
}
else
{
if (lean_obj_tag(v___y_71_) == 0)
{
lean_dec_ref(v_path_58_);
return v___y_71_;
}
else
{
lean_dec(v___y_71_);
goto v___jp_60_;
}
}
v___jp_60_:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_61_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__0));
v___x_62_ = ((lean_object*)(l_Std_Http_RequestTarget_originForm_x21___closed__0));
v___x_63_ = lean_unsigned_to_nat(55u);
v___x_64_ = lean_unsigned_to_nat(9u);
v___x_65_ = ((lean_object*)(l_Std_Http_RequestTarget_originForm_x21___closed__1));
v___x_66_ = lean_string_append(v___x_65_, v_path_58_);
lean_dec_ref(v_path_58_);
v___x_67_ = l_mkPanicMessageWithDecl(v___x_61_, v___x_62_, v___x_63_, v___x_64_, v___x_66_);
lean_dec_ref(v___x_66_);
v___x_68_ = l_panic___redArg(v___x_59_, v___x_67_);
return v___x_68_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_pathOrRoot(lean_object* v_x_78_){
_start:
{
switch(lean_obj_tag(v_x_78_))
{
case 0:
{
lean_object* v_path_79_; 
v_path_79_ = lean_ctor_get(v_x_78_, 0);
lean_inc_ref(v_path_79_);
return v_path_79_;
}
case 1:
{
lean_object* v_uri_80_; lean_object* v_path_81_; 
v_uri_80_ = lean_ctor_get(v_x_78_, 0);
v_path_81_ = lean_ctor_get(v_uri_80_, 2);
lean_inc_ref(v_path_81_);
return v_path_81_;
}
default: 
{
lean_object* v___x_82_; 
v___x_82_ = ((lean_object*)(l_Std_Http_RequestTarget_pathOrRoot___closed__1));
return v___x_82_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_pathOrRoot___boxed(lean_object* v_x_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Std_Http_RequestTarget_pathOrRoot(v_x_83_);
lean_dec(v_x_83_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_setQueryParam(lean_object* v_target_85_, lean_object* v_key_86_, lean_object* v_value_87_){
_start:
{
switch(lean_obj_tag(v_target_85_))
{
case 0:
{
lean_object* v_path_88_; lean_object* v_query_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_102_; 
v_path_88_ = lean_ctor_get(v_target_85_, 0);
v_query_89_ = lean_ctor_get(v_target_85_, 1);
v_isSharedCheck_102_ = !lean_is_exclusive(v_target_85_);
if (v_isSharedCheck_102_ == 0)
{
v___x_91_ = v_target_85_;
v_isShared_92_ = v_isSharedCheck_102_;
goto v_resetjp_90_;
}
else
{
lean_inc(v_query_89_);
lean_inc(v_path_88_);
lean_dec(v_target_85_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_102_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v___y_94_; 
if (!lean_is_scalar(v_query_89_))
{
lean_object* v_val_101_; 
v_val_101_ = lean_ctor_get(v_query_89_, 0);
lean_inc(v_val_101_);
lean_dec_ref_known(v_query_89_, 1);
v___y_94_ = v_val_101_;
goto v___jp_93_;
}
else
{
lean_object* v___x_100_; 
v___x_100_ = l_Std_Http_URI_Query_empty;
v___y_94_ = v___x_100_;
goto v___jp_93_;
}
v___jp_93_:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_98_; 
v___x_95_ = l_Std_Http_URI_Query_insert(v___y_94_, v_key_86_, v_value_87_);
v___x_96_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_96_, 0, v___x_95_);
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 1, v___x_96_);
v___x_98_ = v___x_91_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v_path_88_);
lean_ctor_set(v_reuseFailAlloc_99_, 1, v___x_96_);
v___x_98_ = v_reuseFailAlloc_99_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
return v___x_98_;
}
}
}
}
case 1:
{
lean_object* v_uri_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_128_; 
v_uri_103_ = lean_ctor_get(v_target_85_, 0);
v_isSharedCheck_128_ = !lean_is_exclusive(v_target_85_);
if (v_isSharedCheck_128_ == 0)
{
v___x_105_ = v_target_85_;
v_isShared_106_ = v_isSharedCheck_128_;
goto v_resetjp_104_;
}
else
{
lean_inc(v_uri_103_);
lean_dec(v_target_85_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_128_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v_scheme_107_; lean_object* v_authority_108_; lean_object* v_path_109_; lean_object* v_query_110_; lean_object* v_fragment_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_127_; 
v_scheme_107_ = lean_ctor_get(v_uri_103_, 0);
v_authority_108_ = lean_ctor_get(v_uri_103_, 1);
v_path_109_ = lean_ctor_get(v_uri_103_, 2);
v_query_110_ = lean_ctor_get(v_uri_103_, 3);
v_fragment_111_ = lean_ctor_get(v_uri_103_, 4);
v_isSharedCheck_127_ = !lean_is_exclusive(v_uri_103_);
if (v_isSharedCheck_127_ == 0)
{
v___x_113_ = v_uri_103_;
v_isShared_114_ = v_isSharedCheck_127_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_fragment_111_);
lean_inc(v_query_110_);
lean_inc(v_path_109_);
lean_inc(v_authority_108_);
lean_inc(v_scheme_107_);
lean_dec(v_uri_103_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_127_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___y_116_; 
if (!lean_is_scalar(v_query_110_))
{
lean_object* v_val_126_; 
v_val_126_ = lean_ctor_get(v_query_110_, 0);
lean_inc(v_val_126_);
lean_dec_ref_known(v_query_110_, 1);
v___y_116_ = v_val_126_;
goto v___jp_115_;
}
else
{
lean_object* v___x_125_; 
v___x_125_ = l_Std_Http_URI_Query_empty;
v___y_116_ = v___x_125_;
goto v___jp_115_;
}
v___jp_115_:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_120_; 
v___x_117_ = l_Std_Http_URI_Query_insert(v___y_116_, v_key_86_, v_value_87_);
v___x_118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 3, v___x_118_);
v___x_120_ = v___x_113_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v_scheme_107_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v_authority_108_);
lean_ctor_set(v_reuseFailAlloc_124_, 2, v_path_109_);
lean_ctor_set(v_reuseFailAlloc_124_, 3, v___x_118_);
lean_ctor_set(v_reuseFailAlloc_124_, 4, v_fragment_111_);
v___x_120_ = v_reuseFailAlloc_124_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
lean_object* v___x_122_; 
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 0, v___x_120_);
v___x_122_ = v___x_105_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v___x_120_);
v___x_122_ = v_reuseFailAlloc_123_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
return v___x_122_;
}
}
}
}
}
}
default: 
{
lean_dec_ref(v_value_87_);
lean_dec_ref(v_key_86_);
return v_target_85_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f___lam__0(lean_object* v___x_129_, lean_object* v___y_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = l_Std_Http_URI_Parser_parseURIReference(v___x_129_, v___y_130_);
if (lean_ptr_tag(v___x_131_) == 0)
{
lean_object* v_pos_132_; lean_object* v_array_133_; lean_object* v_idx_134_; lean_object* v___x_135_; uint8_t v___x_136_; 
v_pos_132_ = lean_ctor_get(v___x_131_, 0);
v_array_133_ = lean_ctor_get(v_pos_132_, 0);
v_idx_134_ = lean_ctor_get(v_pos_132_, 1);
v___x_135_ = lean_byte_array_size(v_array_133_);
v___x_136_ = lean_nat_dec_lt(v_idx_134_, v___x_135_);
if (v___x_136_ == 0)
{
return v___x_131_;
}
else
{
lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_144_; 
lean_inc(v_pos_132_);
v_isSharedCheck_144_ = !lean_is_exclusive(v___x_131_);
if (v_isSharedCheck_144_ == 0)
{
lean_object* v_unused_145_; lean_object* v_unused_146_; 
v_unused_145_ = lean_ctor_get(v___x_131_, 1);
lean_dec(v_unused_145_);
v_unused_146_ = lean_ctor_get(v___x_131_, 0);
lean_dec(v_unused_146_);
v___x_138_ = v___x_131_;
v_isShared_139_ = v_isSharedCheck_144_;
goto v_resetjp_137_;
}
else
{
lean_dec(v___x_131_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_144_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_140_; lean_object* v___x_142_; 
v___x_140_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1));
if (v_isShared_139_ == 0)
{
lean_ctor_set_tag(v___x_138_, 1);
lean_ctor_set(v___x_138_, 1, v___x_140_);
v___x_142_ = v___x_138_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v_pos_132_);
lean_ctor_set(v_reuseFailAlloc_143_, 1, v___x_140_);
v___x_142_ = v_reuseFailAlloc_143_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
return v___x_142_;
}
}
}
}
else
{
return v___x_131_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f___lam__0___boxed(lean_object* v___x_147_, lean_object* v___y_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Std_Http_URIReference_parse_x3f___lam__0(v___x_147_, v___y_148_);
lean_dec_ref(v___x_147_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x3f(lean_object* v_string_152_){
_start:
{
lean_object* v___f_153_; lean_object* v___x_154_; lean_object* v___y_155_; uint8_t v___y_156_; 
v___f_153_ = ((lean_object*)(l_Std_Http_URIReference_parse_x3f___closed__0));
v___x_154_ = lean_string_to_utf8(v_string_152_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_153_, v___x_154_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
if (v___y_156_ == 0)
{
lean_object* v___x_157_; 
lean_dec(v___y_155_);
v___x_157_ = lean_box(0);
return v___x_157_;
}
else
{
lean_object* v___x_158_; 
v___x_158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_158_, 0, v___y_155_);
return v___x_158_;
}
}
}
static lean_object* _init_l_Std_Http_URIReference_parse_x21___closed__2(void){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_161_ = ((lean_object*)(l_Std_Http_URIReference_parse_x21___closed__1));
v___x_162_ = lean_unsigned_to_nat(12u);
v___x_163_ = lean_unsigned_to_nat(106u);
v___x_164_ = ((lean_object*)(l_Std_Http_URIReference_parse_x21___closed__0));
v___x_165_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__0));
v___x_166_ = l_mkPanicMessageWithDecl(v___x_165_, v___x_164_, v___x_163_, v___x_162_, v___x_161_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_parse_x21(lean_object* v_string_167_){
_start:
{
lean_object* v___f_168_; lean_object* v___x_169_; lean_object* v___y_170_; uint8_t v___y_171_; 
v___f_168_ = ((lean_object*)(l_Std_Http_URIReference_parse_x3f___closed__0));
v___x_169_ = lean_string_to_utf8(v_string_167_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_168_, v___x_169_);
v___y_170_ = _res.v0;
v___y_171_ = _res.v1;
}
if (v___y_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
lean_dec(v___y_170_);
v___x_172_ = l_Std_Http_instInhabitedURIReference_default;
v___x_173_ = lean_obj_once(&l_Std_Http_URIReference_parse_x21___closed__2, &l_Std_Http_URIReference_parse_x21___closed__2_once, _init_l_Std_Http_URIReference_parse_x21___closed__2);
v___x_174_ = l_panic___redArg(v___x_172_, v___x_173_);
return v___x_174_;
}
else
{
return v___y_170_;
}
}
}
LEAN_EXPORT uint16_t l_Std_Http_URI_port(lean_object* v_uri_175_){
_start:
{
lean_object* v_authority_176_; 
v_authority_176_ = lean_ctor_get(v_uri_175_, 1);
if (!lean_is_scalar(v_authority_176_))
{
lean_object* v_val_179_; lean_object* v_port_180_; 
v_val_179_ = lean_ctor_get(v_authority_176_, 0);
v_port_180_ = lean_ctor_get(v_val_179_, 2);
if (lean_obj_tag(v_port_180_) == 2)
{
uint16_t v_port_181_; 
v_port_181_ = lean_ctor_get_uint16(v_port_180_, 0);
return v_port_181_;
}
else
{
lean_object* v_scheme_182_; uint16_t v___x_183_; 
v_scheme_182_ = lean_ctor_get(v_uri_175_, 0);
v___x_183_ = l_Std_Http_URI_Scheme_defaultPort(v_scheme_182_);
return v___x_183_;
}
}
else
{
lean_object* v_scheme_177_; uint16_t v___x_178_; 
v_scheme_177_ = lean_ctor_get(v_uri_175_, 0);
v___x_178_ = l_Std_Http_URI_Scheme_defaultPort(v_scheme_177_);
return v___x_178_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_port___boxed(lean_object* v_uri_184_){
_start:
{
uint16_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Std_Http_URI_port(v_uri_184_);
lean_dec_ref(v_uri_184_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_host_x3f(lean_object* v_uri_187_){
_start:
{
lean_object* v_authority_188_; 
v_authority_188_ = lean_ctor_get(v_uri_187_, 1);
lean_inc(v_authority_188_);
lean_dec_ref(v_uri_187_);
if (!lean_is_scalar(v_authority_188_))
{
lean_object* v_val_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_201_; 
v_val_190_ = lean_ctor_get(v_authority_188_, 0);
v_isSharedCheck_201_ = !lean_is_exclusive(v_authority_188_);
if (v_isSharedCheck_201_ == 0)
{
v___x_192_ = v_authority_188_;
v_isShared_193_ = v_isSharedCheck_201_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_val_190_);
lean_dec(v_authority_188_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_201_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v_host_194_; lean_object* v___x_195_; uint8_t v___x_196_; 
v_host_194_ = lean_ctor_get(v_val_190_, 1);
lean_inc(v_host_194_);
lean_dec(v_val_190_);
v___x_195_ = lean_box(3);
v___x_196_ = l_Std_Http_URI_instBEqHost_beq(v_host_194_, v___x_195_);
if (v___x_196_ == 0)
{
lean_object* v___x_198_; 
if (v_isShared_193_ == 0)
{
lean_ctor_set(v___x_192_, 0, v_host_194_);
v___x_198_ = v___x_192_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v_host_194_);
v___x_198_ = v_reuseFailAlloc_199_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
return v___x_198_;
}
}
else
{
lean_object* v___x_200_; 
lean_dec(v_host_194_);
lean_del_object(v___x_192_);
v___x_200_ = lean_box(0);
return v___x_200_;
}
}
}
else
{
lean_object* v___x_189_; 
v___x_189_ = lean_box(0);
return v___x_189_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_originTarget(lean_object* v_uri_202_){
_start:
{
lean_object* v_path_203_; lean_object* v_query_204_; lean_object* v___x_205_; 
v_path_203_ = lean_ctor_get(v_uri_202_, 2);
v_query_204_ = lean_ctor_get(v_uri_202_, 3);
lean_inc(v_query_204_);
lean_inc_ref(v_path_203_);
v___x_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_205_, 0, v_path_203_);
lean_ctor_set(v___x_205_, 1, v_query_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_originTarget___boxed(lean_object* v_uri_206_){
_start:
{
lean_object* v_res_207_; 
v_res_207_ = l_Std_Http_URI_originTarget(v_uri_206_);
lean_dec_ref(v_uri_206_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_origin_x3f(lean_object* v_uri_208_){
_start:
{
lean_object* v___x_209_; 
lean_inc_ref(v_uri_208_);
v___x_209_ = l_Std_Http_URI_host_x3f(v_uri_208_);
if (!lean_is_scalar(v___x_209_))
{
lean_object* v_val_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_221_; 
v_val_211_ = lean_ctor_get(v___x_209_, 0);
v_isSharedCheck_221_ = !lean_is_exclusive(v___x_209_);
if (v_isSharedCheck_221_ == 0)
{
v___x_213_ = v___x_209_;
v_isShared_214_ = v_isSharedCheck_221_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_val_211_);
lean_dec(v___x_209_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_221_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v_scheme_215_; uint16_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
v_scheme_215_ = lean_ctor_get(v_uri_208_, 0);
lean_inc_ref(v_scheme_215_);
v___x_216_ = l_Std_Http_URI_port(v_uri_208_);
lean_dec_ref(v_uri_208_);
v___x_217_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_217_, 0, v_scheme_215_);
lean_ctor_set(v___x_217_, 1, v_val_211_);
lean_ctor_set_uint16(v___x_217_, sizeof(void*)*2, v___x_216_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 0, v___x_217_);
v___x_219_ = v___x_213_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_217_);
v___x_219_ = v_reuseFailAlloc_220_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
return v___x_219_;
}
}
}
else
{
lean_object* v___x_210_; 
lean_dec_ref(v_uri_208_);
v___x_210_ = lean_box(0);
return v___x_210_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_toOriginRequest_x3f(lean_object* v_uri_222_){
_start:
{
lean_object* v___x_223_; 
lean_inc_ref(v_uri_222_);
v___x_223_ = l_Std_Http_URI_host_x3f(v_uri_222_);
if (!lean_is_scalar(v___x_223_))
{
lean_object* v_val_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_239_; 
v_val_225_ = lean_ctor_get(v___x_223_, 0);
v_isSharedCheck_239_ = !lean_is_exclusive(v___x_223_);
if (v_isSharedCheck_239_ == 0)
{
v___x_227_ = v___x_223_;
v_isShared_228_ = v_isSharedCheck_239_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_val_225_);
lean_dec(v___x_223_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_239_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v_scheme_229_; uint16_t v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_237_; 
v_scheme_229_ = lean_ctor_get(v_uri_222_, 0);
lean_inc_ref(v_scheme_229_);
v___x_230_ = l_Std_Http_URI_port(v_uri_222_);
v___x_231_ = l_Std_Http_URI_originTarget(v_uri_222_);
lean_dec_ref(v_uri_222_);
v___x_232_ = lean_box(v___x_230_);
v___x_233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v___x_231_);
v___x_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_234_, 0, v_val_225_);
lean_ctor_set(v___x_234_, 1, v___x_233_);
v___x_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_235_, 0, v_scheme_229_);
lean_ctor_set(v___x_235_, 1, v___x_234_);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 0, v___x_235_);
v___x_237_ = v___x_227_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_235_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
return v___x_237_;
}
}
}
else
{
lean_object* v___x_224_; 
lean_dec_ref(v_uri_222_);
v___x_224_ = lean_box(0);
return v___x_224_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f___lam__0(lean_object* v___x_240_, lean_object* v___y_241_){
_start:
{
lean_object* v___x_242_; 
v___x_242_ = l_Std_Http_URI_Parser_parseURI(v___x_240_, v___y_241_);
if (lean_ptr_tag(v___x_242_) == 0)
{
lean_object* v_pos_243_; lean_object* v_array_244_; lean_object* v_idx_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v_pos_243_ = lean_ctor_get(v___x_242_, 0);
v_array_244_ = lean_ctor_get(v_pos_243_, 0);
v_idx_245_ = lean_ctor_get(v_pos_243_, 1);
v___x_246_ = lean_byte_array_size(v_array_244_);
v___x_247_ = lean_nat_dec_lt(v_idx_245_, v___x_246_);
if (v___x_247_ == 0)
{
return v___x_242_;
}
else
{
lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_255_; 
lean_inc(v_pos_243_);
v_isSharedCheck_255_ = !lean_is_exclusive(v___x_242_);
if (v_isSharedCheck_255_ == 0)
{
lean_object* v_unused_256_; lean_object* v_unused_257_; 
v_unused_256_ = lean_ctor_get(v___x_242_, 1);
lean_dec(v_unused_256_);
v_unused_257_ = lean_ctor_get(v___x_242_, 0);
lean_dec(v_unused_257_);
v___x_249_ = v___x_242_;
v_isShared_250_ = v_isSharedCheck_255_;
goto v_resetjp_248_;
}
else
{
lean_dec(v___x_242_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_255_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_251_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1));
if (v_isShared_250_ == 0)
{
lean_ctor_set_tag(v___x_249_, 1);
lean_ctor_set(v___x_249_, 1, v___x_251_);
v___x_253_ = v___x_249_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_pos_243_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v___x_251_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
}
}
else
{
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f___lam__0___boxed(lean_object* v___x_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Std_Http_URI_parse_x3f___lam__0(v___x_258_, v___y_259_);
lean_dec_ref(v___x_258_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x3f(lean_object* v_string_263_){
_start:
{
lean_object* v___f_264_; lean_object* v___x_265_; lean_object* v___y_266_; uint8_t v___y_267_; 
v___f_264_ = ((lean_object*)(l_Std_Http_URI_parse_x3f___closed__0));
v___x_265_ = lean_string_to_utf8(v_string_263_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_264_, v___x_265_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
lean_object* v___x_268_; 
lean_dec(v___y_266_);
v___x_268_ = lean_box(0);
return v___x_268_;
}
else
{
lean_object* v___x_269_; 
v___x_269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_269_, 0, v___y_266_);
return v___x_269_;
}
}
}
static lean_object* _init_l_Std_Http_URI_parse_x21___closed__2(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_272_ = ((lean_object*)(l_Std_Http_URI_parse_x21___closed__1));
v___x_273_ = lean_unsigned_to_nat(12u);
v___x_274_ = lean_unsigned_to_nat(172u);
v___x_275_ = ((lean_object*)(l_Std_Http_URI_parse_x21___closed__0));
v___x_276_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x21___closed__0));
v___x_277_ = l_mkPanicMessageWithDecl(v___x_276_, v___x_275_, v___x_274_, v___x_273_, v___x_272_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_parse_x21(lean_object* v_string_278_){
_start:
{
lean_object* v___f_279_; lean_object* v___x_280_; lean_object* v___y_281_; uint8_t v___y_282_; 
v___f_279_ = ((lean_object*)(l_Std_Http_URI_parse_x3f___closed__0));
v___x_280_ = lean_string_to_utf8(v_string_278_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_279_, v___x_280_);
v___y_281_ = _res.v0;
v___y_282_ = _res.v1;
}
if (v___y_282_ == 0)
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
lean_dec(v___y_281_);
v___x_283_ = l_Std_Http_instInhabitedURI_default;
v___x_284_ = lean_obj_once(&l_Std_Http_URI_parse_x21___closed__2, &l_Std_Http_URI_parse_x21___closed__2_once, _init_l_Std_Http_URI_parse_x21___closed__2);
v___x_285_ = l_panic___redArg(v___x_283_, v___x_284_);
return v___x_285_;
}
else
{
return v___y_281_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f___lam__0(lean_object* v___x_286_, uint8_t v___x_287_, lean_object* v___y_288_){
_start:
{
lean_object* v___x_289_; 
v___x_289_ = l_Std_Http_URI_Parser_parsePath(v___x_286_, v___x_287_, v___x_287_, v___y_288_);
if (lean_ptr_tag(v___x_289_) == 0)
{
lean_object* v_pos_290_; lean_object* v_array_291_; lean_object* v_idx_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v_pos_290_ = lean_ctor_get(v___x_289_, 0);
v_array_291_ = lean_ctor_get(v_pos_290_, 0);
v_idx_292_ = lean_ctor_get(v_pos_290_, 1);
v___x_293_ = lean_byte_array_size(v_array_291_);
v___x_294_ = lean_nat_dec_lt(v_idx_292_, v___x_293_);
if (v___x_294_ == 0)
{
return v___x_289_;
}
else
{
lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_302_; 
lean_inc(v_pos_290_);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_289_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; lean_object* v_unused_304_; 
v_unused_303_ = lean_ctor_get(v___x_289_, 1);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v___x_289_, 0);
lean_dec(v_unused_304_);
v___x_296_ = v___x_289_;
v_isShared_297_ = v_isSharedCheck_302_;
goto v_resetjp_295_;
}
else
{
lean_dec(v___x_289_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_302_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_298_; lean_object* v___x_300_; 
v___x_298_ = ((lean_object*)(l_Std_Http_RequestTarget_parse_x3f___lam__0___closed__1));
if (v_isShared_297_ == 0)
{
lean_ctor_set_tag(v___x_296_, 1);
lean_ctor_set(v___x_296_, 1, v___x_298_);
v___x_300_ = v___x_296_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_pos_290_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v___x_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
}
}
else
{
return v___x_289_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f___lam__0___boxed(lean_object* v___x_305_, lean_object* v___x_306_, lean_object* v___y_307_){
_start:
{
uint8_t v___x_143__boxed_308_; lean_object* v_res_309_; 
v___x_143__boxed_308_ = lean_unbox(v___x_306_);
v_res_309_ = l_Std_Http_URI_Path_parse_x3f___lam__0(v___x_305_, v___x_143__boxed_308_, v___y_307_);
lean_dec_ref(v___x_305_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parse_x3f(lean_object* v_s_314_){
_start:
{
lean_object* v___f_315_; lean_object* v___x_316_; lean_object* v___y_317_; uint8_t v___y_318_; 
v___f_315_ = ((lean_object*)(l_Std_Http_URI_Path_parse_x3f___closed__0));
v___x_316_ = lean_string_to_utf8(v_s_314_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_315_, v___x_316_);
v___y_317_ = _res.v0;
v___y_318_ = _res.v1;
}
if (v___y_318_ == 0)
{
lean_object* v___x_319_; 
lean_dec(v___y_317_);
v___x_319_ = lean_box(0);
return v___x_319_;
}
else
{
lean_object* v___x_320_; 
v___x_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_320_, 0, v___y_317_);
return v___x_320_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parseOrRoot(lean_object* v_s_321_){
_start:
{
lean_object* v___f_322_; lean_object* v___x_323_; lean_object* v___y_324_; uint8_t v___y_325_; 
v___f_322_ = ((lean_object*)(l_Std_Http_URI_Path_parse_x3f___closed__0));
v___x_323_ = lean_string_to_utf8(v_s_321_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_322_, v___x_323_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
lean_object* v___x_326_; 
lean_dec(v___y_324_);
v___x_326_ = ((lean_object*)(l_Std_Http_RequestTarget_pathOrRoot___closed__1));
return v___x_326_;
}
else
{
return v___y_324_;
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
