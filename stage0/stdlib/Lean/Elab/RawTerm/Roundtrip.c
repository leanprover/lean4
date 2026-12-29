// Lean compiler output
// Module: Lean.Elab.RawTerm.Roundtrip
// Imports: public import Lean.Meta.Basic import Lean.Elab.RawTerm.Subst import Lean.Elab.RawTerm.Parser import Lean.Elab.RawTerm.Delab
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
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Elab_RawTerm_Delab_exprToRaw(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_RawTerm_parse(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_RawTerm_stripMData(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_instReprBinderInfo_repr(uint8_t, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Level_format(lean_object*, uint8_t, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t);
static const lean_closure_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___lam__0___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "free variable "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__1_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "metavariable "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__2_value;
static const lean_closure_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__3 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__3_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sort "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__4 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__4_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "constant "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__5 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__5_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "application"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__6 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__6_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__7 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__7_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "∀"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__8 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__8_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "let"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__9 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__9_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "literal "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__10 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__10_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "byte array literal of size "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__11 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__11_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "metadata"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__12 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__12_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "projection "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__13 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__13_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__14 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__14_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch(lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lam "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__1_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "forall "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__2_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "let "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__3 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__3_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " nondep="};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__4 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__4_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__5 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__5_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__6 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__6_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "application of "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__7 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__7_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " to "};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__8 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__8_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " arguments"};
static const lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__9 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_roundtrip___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_roundtrip___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_RawTerm_roundtrip___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_RawTerm_roundtrip___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_RawTerm_roundtrip___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__0_value;
static const lean_string_object l_Lean_Elab_RawTerm_roundtrip___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "mismatch: "};
static const lean_object* l_Lean_Elab_RawTerm_roundtrip___closed__1 = (const lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__1_value;
static const lean_string_object l_Lean_Elab_RawTerm_roundtrip___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " vs. "};
static const lean_object* l_Lean_Elab_RawTerm_roundtrip___closed__2 = (const lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__2_value;
static const lean_string_object l_Lean_Elab_RawTerm_roundtrip___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Elab_RawTerm_roundtrip___closed__3 = (const lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__3_value;
static const lean_string_object l_Lean_Elab_RawTerm_roundtrip___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mismatch"};
static const lean_object* l_Lean_Elab_RawTerm_roundtrip___closed__4 = (const lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__4_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_roundtrip___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__4_value)}};
static const lean_object* l_Lean_Elab_RawTerm_roundtrip___closed__5 = (const lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__5_value;
static const lean_string_object l_Lean_Elab_RawTerm_roundtrip___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "parse: "};
static const lean_object* l_Lean_Elab_RawTerm_roundtrip___closed__6 = (const lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__6_value;
static const lean_string_object l_Lean_Elab_RawTerm_roundtrip___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "delab: "};
static const lean_object* l_Lean_Elab_RawTerm_roundtrip___closed__7 = (const lean_object*)&l_Lean_Elab_RawTerm_roundtrip___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_roundtrip(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_roundtrip___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__1(lean_object* v_b_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(0);
v___x_3_ = lean_apply_1(v_b_1_, v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__0(lean_object* v_binderName_4_, lean_object* v_t_5_, lean_object* v_a_6_, uint8_t v_binderInfo_7_, lean_object* v_binderName_8_, lean_object* v_s_9_, lean_object* v_b_10_, uint8_t v_binderInfo_11_){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v_t_5_, v_s_9_);
if (!lean_is_scalar(v___x_12_))
{
lean_dec_ref(v_b_10_);
lean_dec_ref(v_a_6_);
return v___x_12_;
}
else
{
lean_object* v___x_13_; 
v___x_13_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v_a_6_, v_b_10_);
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__3(lean_object* v_value_15_, lean_object* v_value_16_, lean_object* v___f_17_, lean_object* v___f_18_, lean_object* v_x_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v_value_15_, v_value_16_);
if (!lean_is_scalar(v___x_20_))
{
lean_dec_ref(v___f_18_);
lean_dec_ref(v___f_17_);
return v___x_20_;
}
else
{
lean_object* v___x_21_; 
v___x_21_ = lean_apply_1(v___f_17_, v___f_18_);
return v___x_21_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(lean_object* v_a_22_, lean_object* v_b_23_){
_start:
{
lean_object* v___y_28_; uint8_t v___x_29_; 
v___x_29_ = lean_expr_eqv(v_a_22_, v_b_23_);
if (v___x_29_ == 0)
{
switch(lean_ptr_tag(v_a_22_))
{
case 5:
{
if (lean_ptr_tag(v_b_23_) == 5)
{
lean_object* v_fn_30_; lean_object* v_arg_31_; lean_object* v_fn_32_; lean_object* v_arg_33_; lean_object* v___x_34_; 
v_fn_30_ = lean_ctor_get(v_a_22_, 0);
v_arg_31_ = lean_ctor_get(v_a_22_, 1);
v_fn_32_ = lean_ctor_get(v_b_23_, 0);
v_arg_33_ = lean_ctor_get(v_b_23_, 1);
lean_inc_ref(v_fn_32_);
lean_inc_ref(v_fn_30_);
v___x_34_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v_fn_30_, v_fn_32_);
if (!lean_is_scalar(v___x_34_))
{
lean_dec_ref_known(v_b_23_, 2);
lean_dec_ref_known(v_a_22_, 2);
return v___x_34_;
}
else
{
lean_object* v___x_35_; 
lean_inc_ref(v_arg_33_);
lean_inc_ref(v_arg_31_);
v___x_35_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v_arg_31_, v_arg_33_);
v___y_28_ = v___x_35_;
goto v___jp_27_;
}
}
else
{
goto v___jp_24_;
}
}
case 6:
{
if (lean_ptr_tag(v_b_23_) == 6)
{
lean_object* v_binderName_36_; lean_object* v_binderType_37_; lean_object* v_body_38_; uint8_t v_binderInfo_39_; lean_object* v_binderName_40_; lean_object* v_binderType_41_; lean_object* v_body_42_; uint8_t v_binderInfo_43_; lean_object* v___x_44_; 
v_binderName_36_ = lean_ctor_get(v_a_22_, 0);
v_binderType_37_ = lean_ctor_get(v_a_22_, 1);
v_body_38_ = lean_ctor_get(v_a_22_, 2);
v_binderInfo_39_ = lean_ctor_get_uint8(v_a_22_, sizeof(void*)*3 + 8);
v_binderName_40_ = lean_ctor_get(v_b_23_, 0);
v_binderType_41_ = lean_ctor_get(v_b_23_, 1);
v_body_42_ = lean_ctor_get(v_b_23_, 2);
v_binderInfo_43_ = lean_ctor_get_uint8(v_b_23_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_42_);
lean_inc_ref(v_binderType_41_);
lean_inc_ref(v_body_38_);
lean_inc_ref(v_binderType_37_);
v___x_44_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__0(v_binderName_36_, v_binderType_37_, v_body_38_, v_binderInfo_39_, v_binderName_40_, v_binderType_41_, v_body_42_, v_binderInfo_43_);
v___y_28_ = v___x_44_;
goto v___jp_27_;
}
else
{
goto v___jp_24_;
}
}
case 7:
{
if (lean_ptr_tag(v_b_23_) == 7)
{
lean_object* v_binderName_45_; lean_object* v_binderType_46_; lean_object* v_body_47_; uint8_t v_binderInfo_48_; lean_object* v_binderName_49_; lean_object* v_binderType_50_; lean_object* v_body_51_; uint8_t v_binderInfo_52_; lean_object* v___x_53_; 
v_binderName_45_ = lean_ctor_get(v_a_22_, 0);
v_binderType_46_ = lean_ctor_get(v_a_22_, 1);
v_body_47_ = lean_ctor_get(v_a_22_, 2);
v_binderInfo_48_ = lean_ctor_get_uint8(v_a_22_, sizeof(void*)*3 + 8);
v_binderName_49_ = lean_ctor_get(v_b_23_, 0);
v_binderType_50_ = lean_ctor_get(v_b_23_, 1);
v_body_51_ = lean_ctor_get(v_b_23_, 2);
v_binderInfo_52_ = lean_ctor_get_uint8(v_b_23_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_51_);
lean_inc_ref(v_binderType_50_);
lean_inc_ref(v_body_47_);
lean_inc_ref(v_binderType_46_);
v___x_53_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__0(v_binderName_45_, v_binderType_46_, v_body_47_, v_binderInfo_48_, v_binderName_49_, v_binderType_50_, v_body_51_, v_binderInfo_52_);
v___y_28_ = v___x_53_;
goto v___jp_27_;
}
else
{
goto v___jp_24_;
}
}
case 8:
{
if (lean_ptr_tag(v_b_23_) == 8)
{
lean_object* v_type_54_; lean_object* v_value_55_; lean_object* v_body_56_; lean_object* v_type_57_; lean_object* v_value_58_; lean_object* v_body_59_; lean_object* v___x_60_; 
v_type_54_ = lean_ctor_get(v_a_22_, 1);
v_value_55_ = lean_ctor_get(v_a_22_, 2);
v_body_56_ = lean_ctor_get(v_a_22_, 3);
v_type_57_ = lean_ctor_get(v_b_23_, 1);
v_value_58_ = lean_ctor_get(v_b_23_, 2);
v_body_59_ = lean_ctor_get(v_b_23_, 3);
lean_inc_ref(v_type_57_);
lean_inc_ref(v_type_54_);
v___x_60_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v_type_54_, v_type_57_);
if (!lean_is_scalar(v___x_60_))
{
lean_dec_ref_known(v_b_23_, 4);
lean_dec_ref_known(v_a_22_, 4);
return v___x_60_;
}
else
{
lean_object* v___f_61_; lean_object* v___f_62_; lean_object* v___f_63_; lean_object* v___x_64_; 
v___f_61_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___closed__0));
lean_inc_ref(v_body_59_);
lean_inc_ref(v_body_56_);
v___f_62_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__2), 3, 2);
lean_closure_set(v___f_62_, 0, v_body_56_);
lean_closure_set(v___f_62_, 1, v_body_59_);
lean_inc_ref(v_value_58_);
lean_inc_ref(v_value_55_);
v___f_63_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__3), 5, 4);
lean_closure_set(v___f_63_, 0, v_value_55_);
lean_closure_set(v___f_63_, 1, v_value_58_);
lean_closure_set(v___f_63_, 2, v___f_61_);
lean_closure_set(v___f_63_, 3, v___f_62_);
v___x_64_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__1(v___f_63_);
v___y_28_ = v___x_64_;
goto v___jp_27_;
}
}
else
{
goto v___jp_24_;
}
}
case 11:
{
if (lean_ptr_tag(v_b_23_) == 11)
{
lean_object* v_struct_65_; lean_object* v_struct_66_; lean_object* v___x_67_; 
v_struct_65_ = lean_ctor_get(v_a_22_, 2);
v_struct_66_ = lean_ctor_get(v_b_23_, 2);
lean_inc_ref(v_struct_66_);
lean_inc_ref(v_struct_65_);
v___x_67_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v_struct_65_, v_struct_66_);
v___y_28_ = v___x_67_;
goto v___jp_27_;
}
else
{
goto v___jp_24_;
}
}
default: 
{
goto v___jp_24_;
}
}
}
else
{
lean_object* v___x_68_; 
lean_dec_ref(v_b_23_);
lean_dec_ref(v_a_22_);
v___x_68_ = lean_box(0);
return v___x_68_;
}
v___jp_24_:
{
lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_25_, 0, v_a_22_);
lean_ctor_set(v___x_25_, 1, v_b_23_);
v___x_26_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
return v___x_26_;
}
v___jp_27_:
{
if (!lean_is_scalar(v___y_28_))
{
lean_dec_ref(v_b_23_);
lean_dec_ref(v_a_22_);
return v___y_28_;
}
else
{
goto v___jp_24_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__2(lean_object* v_body_69_, lean_object* v_body_70_, lean_object* v_x_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v_body_69_, v_body_70_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__0___boxed(lean_object* v_binderName_73_, lean_object* v_t_74_, lean_object* v_a_75_, lean_object* v_binderInfo_76_, lean_object* v_binderName_77_, lean_object* v_s_78_, lean_object* v_b_79_, lean_object* v_binderInfo_80_){
_start:
{
uint8_t v_binderInfo_348__boxed_81_; uint8_t v_binderInfo_350__boxed_82_; lean_object* v_res_83_; 
v_binderInfo_348__boxed_81_ = lean_unbox(v_binderInfo_76_);
v_binderInfo_350__boxed_82_ = lean_unbox(v_binderInfo_80_);
v_res_83_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff___lam__0(v_binderName_73_, v_t_74_, v_a_75_, v_binderInfo_348__boxed_81_, v_binderName_77_, v_s_78_, v_b_79_, v_binderInfo_350__boxed_82_);
lean_dec(v_binderName_77_);
lean_dec(v_binderName_73_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___lam__0(lean_object* v_x_84_){
_start:
{
lean_object* v___x_85_; 
v___x_85_ = lean_box(0);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___lam__0___boxed(lean_object* v_x_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___lam__0(v_x_86_);
lean_dec(v_x_86_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch(lean_object* v_a_103_){
_start:
{
switch(lean_ptr_tag(v_a_103_))
{
case 0:
{
lean_object* v_deBruijnIndex_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v_deBruijnIndex_104_ = lean_ctor_get(v_a_103_, 0);
lean_inc(v_deBruijnIndex_104_);
lean_dec_ref_known(v_a_103_, 1);
v___x_105_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__0));
v___x_106_ = l_Nat_reprFast(v_deBruijnIndex_104_);
lean_dec(v_deBruijnIndex_104_);
v___x_107_ = lean_string_append(v___x_105_, v___x_106_);
lean_dec_ref(v___x_106_);
return v___x_107_;
}
case 1:
{
lean_object* v_fvarId_108_; lean_object* v___x_109_; uint8_t v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v_fvarId_108_ = lean_ctor_get(v_a_103_, 0);
lean_inc(v_fvarId_108_);
lean_dec_ref_known(v_a_103_, 1);
v___x_109_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__1));
v___x_110_ = 1;
v___x_111_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fvarId_108_, v___x_110_);
v___x_112_ = lean_string_append(v___x_109_, v___x_111_);
lean_dec_ref(v___x_111_);
return v___x_112_;
}
case 2:
{
lean_object* v_mvarId_113_; lean_object* v___x_114_; uint8_t v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v_mvarId_113_ = lean_ctor_get(v_a_103_, 0);
lean_inc(v_mvarId_113_);
lean_dec_ref_known(v_a_103_, 1);
v___x_114_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__2));
v___x_115_ = 1;
v___x_116_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mvarId_113_, v___x_115_);
v___x_117_ = lean_string_append(v___x_114_, v___x_116_);
lean_dec_ref(v___x_116_);
return v___x_117_;
}
case 3:
{
lean_object* v_u_118_; lean_object* v___f_119_; lean_object* v___x_120_; uint8_t v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v_u_118_ = lean_ctor_get(v_a_103_, 0);
lean_inc(v_u_118_);
lean_dec_ref_known(v_a_103_, 1);
v___f_119_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__3));
v___x_120_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__4));
v___x_121_ = 1;
v___x_122_ = l_Lean_Level_format(v_u_118_, v___x_121_, v___f_119_);
v___x_123_ = l_Std_Format_defWidth;
v___x_124_ = lean_unsigned_to_nat(0u);
v___x_125_ = l_Std_Format_pretty(v___x_122_, v___x_123_, v___x_124_, v___x_124_);
v___x_126_ = lean_string_append(v___x_120_, v___x_125_);
lean_dec_ref(v___x_125_);
return v___x_126_;
}
case 4:
{
lean_object* v_declName_127_; lean_object* v___x_128_; uint8_t v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v_declName_127_ = lean_ctor_get(v_a_103_, 0);
lean_inc(v_declName_127_);
lean_dec_ref_known(v_a_103_, 2);
v___x_128_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__5));
v___x_129_ = 1;
v___x_130_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_127_, v___x_129_);
v___x_131_ = lean_string_append(v___x_128_, v___x_130_);
lean_dec_ref(v___x_130_);
return v___x_131_;
}
case 5:
{
lean_object* v___x_132_; 
lean_dec_ref_known(v_a_103_, 2);
v___x_132_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__6));
return v___x_132_;
}
case 6:
{
lean_object* v___x_133_; 
lean_dec_ref_known(v_a_103_, 3);
v___x_133_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__7));
return v___x_133_;
}
case 7:
{
lean_object* v___x_134_; 
lean_dec_ref_known(v_a_103_, 3);
v___x_134_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__8));
return v___x_134_;
}
case 8:
{
lean_object* v___x_135_; 
lean_dec_ref_known(v_a_103_, 4);
v___x_135_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__9));
return v___x_135_;
}
case 9:
{
lean_object* v_a_136_; 
v_a_136_ = lean_ctor_get(v_a_103_, 0);
lean_inc_ref(v_a_136_);
lean_dec_ref_known(v_a_103_, 1);
switch(lean_ptr_tag(v_a_136_))
{
case 0:
{
lean_object* v_val_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v_val_137_ = lean_ctor_get(v_a_136_, 0);
lean_inc(v_val_137_);
lean_dec_ref_known(v_a_136_, 1);
v___x_138_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__10));
v___x_139_ = l_Nat_reprFast(v_val_137_);
lean_dec(v_val_137_);
v___x_140_ = lean_string_append(v___x_138_, v___x_139_);
lean_dec_ref(v___x_139_);
return v___x_140_;
}
case 1:
{
lean_object* v_val_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_160_; 
v_val_141_ = lean_ctor_get(v_a_136_, 0);
v_isSharedCheck_160_ = !lean_is_exclusive(v_a_136_);
if (v_isSharedCheck_160_ == 0)
{
v___x_143_ = v_a_136_;
v_isShared_144_ = v_isSharedCheck_160_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_val_141_);
lean_dec(v_a_136_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_160_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_155_; 
v___x_145_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__10));
v___x_146_ = lean_unsigned_to_nat(50u);
v___x_147_ = lean_unsigned_to_nat(0u);
v___x_148_ = lean_string_utf8_byte_size(v_val_141_);
lean_inc_ref(v_val_141_);
v___x_149_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_149_, 0, v_val_141_);
lean_ctor_set(v___x_149_, 1, v___x_147_);
lean_ctor_set(v___x_149_, 2, v___x_148_);
v___x_150_ = l_String_Slice_Pos_nextn(v___x_149_, v___x_147_, v___x_146_);
lean_dec_ref_known(v___x_149_, 3);
v___x_151_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_151_, 0, v_val_141_);
lean_ctor_set(v___x_151_, 1, v___x_147_);
lean_ctor_set(v___x_151_, 2, v___x_150_);
v___x_152_ = l_String_Slice_toString(v___x_151_);
lean_dec_ref_known(v___x_151_, 3);
v___x_153_ = l_String_quote(v___x_152_);
if (v_isShared_144_ == 0)
{
lean_ctor_set_tag(v___x_143_, 3);
lean_ctor_set(v___x_143_, 0, v___x_153_);
v___x_155_ = v___x_143_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v___x_153_);
v___x_155_ = v_reuseFailAlloc_159_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = l_Std_Format_defWidth;
v___x_157_ = l_Std_Format_pretty(v___x_155_, v___x_156_, v___x_147_, v___x_147_);
v___x_158_ = lean_string_append(v___x_145_, v___x_157_);
lean_dec_ref(v___x_157_);
return v___x_158_;
}
}
}
case 2:
{
lean_object* v_val_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_val_161_ = lean_ctor_get(v_a_136_, 0);
lean_inc_ref(v_val_161_);
lean_dec_ref_known(v_a_136_, 1);
v___x_162_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__11));
v___x_163_ = lean_byte_array_size(v_val_161_);
lean_dec_ref(v_val_161_);
v___x_164_ = l_Nat_reprFast(v___x_163_);
v___x_165_ = lean_string_append(v___x_162_, v___x_164_);
lean_dec_ref(v___x_164_);
return v___x_165_;
}
default: LEAN_UNREACHABLE();
}
}
case 10:
{
lean_object* v___x_166_; 
lean_dec_ref_known(v_a_103_, 2);
v___x_166_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__12));
return v___x_166_;
}
case 11:
{
lean_object* v_typeName_167_; lean_object* v_idx_168_; lean_object* v___x_169_; uint8_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v_typeName_167_ = lean_ctor_get(v_a_103_, 0);
lean_inc(v_typeName_167_);
v_idx_168_ = lean_ctor_get(v_a_103_, 1);
lean_inc(v_idx_168_);
lean_dec_ref_known(v_a_103_, 3);
v___x_169_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__13));
v___x_170_ = 1;
v___x_171_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_typeName_167_, v___x_170_);
v___x_172_ = lean_string_append(v___x_169_, v___x_171_);
lean_dec_ref(v___x_171_);
v___x_173_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch___closed__14));
v___x_174_ = lean_string_append(v___x_172_, v___x_173_);
v___x_175_ = l_Nat_reprFast(v_idx_168_);
lean_dec(v_idx_168_);
v___x_176_ = lean_string_append(v___x_174_, v___x_175_);
lean_dec_ref(v___x_175_);
return v___x_176_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode(lean_object* v_x_187_){
_start:
{
switch(lean_ptr_tag(v_x_187_))
{
case 6:
{
lean_object* v_binderName_188_; uint8_t v_binderInfo_189_; lean_object* v___x_190_; uint8_t v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v_binderName_188_ = lean_ctor_get(v_x_187_, 0);
lean_inc(v_binderName_188_);
v_binderInfo_189_ = lean_ctor_get_uint8(v_x_187_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_187_, 3);
v___x_190_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__0));
v___x_191_ = 1;
v___x_192_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_binderName_188_, v___x_191_);
v___x_193_ = lean_string_append(v___x_190_, v___x_192_);
lean_dec_ref(v___x_192_);
v___x_194_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__1));
v___x_195_ = lean_string_append(v___x_193_, v___x_194_);
v___x_196_ = lean_unsigned_to_nat(0u);
v___x_197_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_189_, v___x_196_);
v___x_198_ = l_Std_Format_defWidth;
v___x_199_ = l_Std_Format_pretty(v___x_197_, v___x_198_, v___x_196_, v___x_196_);
v___x_200_ = lean_string_append(v___x_195_, v___x_199_);
lean_dec_ref(v___x_199_);
return v___x_200_;
}
case 7:
{
lean_object* v_binderName_201_; uint8_t v_binderInfo_202_; lean_object* v___x_203_; uint8_t v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v_binderName_201_ = lean_ctor_get(v_x_187_, 0);
lean_inc(v_binderName_201_);
v_binderInfo_202_ = lean_ctor_get_uint8(v_x_187_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_187_, 3);
v___x_203_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__2));
v___x_204_ = 1;
v___x_205_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_binderName_201_, v___x_204_);
v___x_206_ = lean_string_append(v___x_203_, v___x_205_);
lean_dec_ref(v___x_205_);
v___x_207_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__1));
v___x_208_ = lean_string_append(v___x_206_, v___x_207_);
v___x_209_ = lean_unsigned_to_nat(0u);
v___x_210_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_202_, v___x_209_);
v___x_211_ = l_Std_Format_defWidth;
v___x_212_ = l_Std_Format_pretty(v___x_210_, v___x_211_, v___x_209_, v___x_209_);
v___x_213_ = lean_string_append(v___x_208_, v___x_212_);
lean_dec_ref(v___x_212_);
return v___x_213_;
}
case 8:
{
lean_object* v_declName_214_; uint8_t v_nondep_215_; lean_object* v___x_216_; uint8_t v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v_declName_214_ = lean_ctor_get(v_x_187_, 0);
lean_inc(v_declName_214_);
v_nondep_215_ = lean_ctor_get_uint8(v_x_187_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_x_187_, 4);
v___x_216_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__3));
v___x_217_ = 1;
v___x_218_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_214_, v___x_217_);
v___x_219_ = lean_string_append(v___x_216_, v___x_218_);
lean_dec_ref(v___x_218_);
v___x_220_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__4));
v___x_221_ = lean_string_append(v___x_219_, v___x_220_);
if (v_nondep_215_ == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_222_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__5));
v___x_223_ = lean_string_append(v___x_221_, v___x_222_);
return v___x_223_;
}
else
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__6));
v___x_225_ = lean_string_append(v___x_221_, v___x_224_);
return v___x_225_;
}
}
case 5:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_226_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__7));
v___x_227_ = l_Lean_Expr_getAppFn(v_x_187_);
v___x_228_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch(v___x_227_);
v___x_229_ = lean_string_append(v___x_226_, v___x_228_);
lean_dec_ref(v___x_228_);
v___x_230_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__8));
v___x_231_ = lean_string_append(v___x_229_, v___x_230_);
v___x_232_ = l_Lean_Expr_getAppNumArgs(v_x_187_);
lean_dec_ref_known(v_x_187_, 2);
v___x_233_ = l_Nat_reprFast(v___x_232_);
lean_dec(v___x_232_);
v___x_234_ = lean_string_append(v___x_231_, v___x_233_);
lean_dec_ref(v___x_233_);
v___x_235_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode___closed__9));
v___x_236_ = lean_string_append(v___x_234_, v___x_235_);
return v___x_236_;
}
default: 
{
lean_object* v___x_237_; 
v___x_237_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode_sketch(v_x_187_);
return v___x_237_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_roundtrip___lam__0(lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v___x_244_; 
v___x_244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_244_, 0, v___y_238_);
return v___x_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_roundtrip___lam__0___boxed(lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l_Lean_Elab_RawTerm_roundtrip___lam__0(v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_);
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_roundtrip(lean_object* v_e_261_, lean_object* v_maxBytes_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_){
_start:
{
lean_object* v___f_268_; uint8_t v___x_269_; lean_object* v___x_270_; 
v___f_268_ = ((lean_object*)(l_Lean_Elab_RawTerm_roundtrip___closed__0));
v___x_269_ = 1;
lean_inc_ref(v_e_261_);
v___x_270_ = l_Lean_Elab_RawTerm_Delab_exprToRaw(v_e_261_, v___x_269_, v_maxBytes_262_, v___x_269_, v_a_263_, v_a_264_, v_a_265_, v_a_266_);
if (lean_ptr_tag(v___x_270_) == 0)
{
lean_object* v_a_271_; lean_object* v___x_272_; uint8_t v___x_273_; lean_object* v___x_274_; 
v_a_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc_n(v_a_271_, 2);
lean_dec_ref_known(v___x_270_, 1);
v___x_272_ = lean_unsigned_to_nat(0u);
v___x_273_ = 0;
v___x_274_ = l_Lean_Elab_RawTerm_parse(v_a_271_, v___x_272_, v___x_273_, v___f_268_, v___x_273_, v_a_263_, v_a_264_, v_a_265_, v_a_266_);
if (lean_ptr_tag(v___x_274_) == 0)
{
lean_object* v_a_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_328_; 
v_a_275_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_328_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_328_ == 0)
{
v___x_277_ = v___x_274_;
v_isShared_278_ = v_isSharedCheck_328_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_a_275_);
lean_dec(v___x_274_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_328_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v_expr_279_; lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_325_; 
v_expr_279_ = lean_ctor_get(v_a_275_, 0);
v_isSharedCheck_325_ = !lean_is_exclusive(v_a_275_);
if (v_isSharedCheck_325_ == 0)
{
lean_object* v_unused_326_; lean_object* v_unused_327_; 
v_unused_326_ = lean_ctor_get(v_a_275_, 2);
lean_dec(v_unused_326_);
v_unused_327_ = lean_ctor_get(v_a_275_, 1);
lean_dec(v_unused_327_);
v___x_281_ = v_a_275_;
v_isShared_282_ = v_isSharedCheck_325_;
goto v_resetjp_280_;
}
else
{
lean_inc(v_expr_279_);
lean_dec(v_a_275_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_325_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_283_ = l_Lean_Elab_RawTerm_stripMData(v_e_261_);
v___x_284_ = lean_expr_eqv(v_expr_279_, v___x_283_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; 
v___x_285_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_findDiff(v___x_283_, v_expr_279_);
if (lean_obj_tag(v___x_285_) == 1)
{
lean_object* v_val_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_316_; 
v_val_286_ = lean_ctor_get(v___x_285_, 0);
v_isSharedCheck_316_ = !lean_is_exclusive(v___x_285_);
if (v_isSharedCheck_316_ == 0)
{
v___x_288_ = v___x_285_;
v_isShared_289_ = v_isSharedCheck_316_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_val_286_);
lean_dec(v___x_285_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_316_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v_fst_290_; lean_object* v_snd_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_304_; 
v_fst_290_ = lean_ctor_get(v_val_286_, 0);
lean_inc(v_fst_290_);
v_snd_291_ = lean_ctor_get(v_val_286_, 1);
lean_inc(v_snd_291_);
lean_dec(v_val_286_);
v___x_292_ = ((lean_object*)(l_Lean_Elab_RawTerm_roundtrip___closed__1));
v___x_293_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode(v_fst_290_);
v___x_294_ = lean_string_append(v___x_292_, v___x_293_);
lean_dec_ref(v___x_293_);
v___x_295_ = ((lean_object*)(l_Lean_Elab_RawTerm_roundtrip___closed__2));
v___x_296_ = lean_string_append(v___x_294_, v___x_295_);
v___x_297_ = l___private_Lean_Elab_RawTerm_Roundtrip_0__Lean_Elab_RawTerm_describeNode(v_snd_291_);
v___x_298_ = lean_string_append(v___x_296_, v___x_297_);
lean_dec_ref(v___x_297_);
v___x_299_ = ((lean_object*)(l_Lean_Elab_RawTerm_roundtrip___closed__3));
v___x_300_ = lean_string_append(v___x_298_, v___x_299_);
v___x_301_ = lean_unsigned_to_nat(2000u);
v___x_302_ = lean_string_utf8_byte_size(v_a_271_);
lean_inc(v_a_271_);
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 2, v___x_302_);
lean_ctor_set(v___x_281_, 1, v___x_272_);
lean_ctor_set(v___x_281_, 0, v_a_271_);
v___x_304_ = v___x_281_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_a_271_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v___x_272_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v___x_302_);
v___x_304_ = v_reuseFailAlloc_315_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_310_; 
v___x_305_ = l_String_Slice_Pos_nextn(v___x_304_, v___x_272_, v___x_301_);
lean_dec_ref(v___x_304_);
v___x_306_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_306_, 0, v_a_271_);
lean_ctor_set(v___x_306_, 1, v___x_272_);
lean_ctor_set(v___x_306_, 2, v___x_305_);
v___x_307_ = l_String_Slice_toString(v___x_306_);
lean_dec_ref_known(v___x_306_, 3);
v___x_308_ = lean_string_append(v___x_300_, v___x_307_);
lean_dec_ref(v___x_307_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 0, v___x_308_);
v___x_310_ = v___x_288_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_308_);
v___x_310_ = v_reuseFailAlloc_314_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v___x_312_; 
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 0, v___x_310_);
v___x_312_ = v___x_277_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_310_);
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
else
{
lean_object* v___x_317_; lean_object* v___x_319_; 
lean_dec(v___x_285_);
lean_del_object(v___x_281_);
lean_dec(v_a_271_);
v___x_317_ = ((lean_object*)(l_Lean_Elab_RawTerm_roundtrip___closed__5));
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 0, v___x_317_);
v___x_319_ = v___x_277_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_317_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
else
{
lean_object* v___x_321_; lean_object* v___x_323_; 
lean_dec_ref(v___x_283_);
lean_del_object(v___x_281_);
lean_dec_ref(v_expr_279_);
lean_dec(v_a_271_);
v___x_321_ = lean_box(0);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 0, v___x_321_);
v___x_323_ = v___x_277_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_321_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
}
}
else
{
lean_object* v_a_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_358_; 
lean_dec_ref(v_e_261_);
v_a_329_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_358_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_358_ == 0)
{
v___x_331_ = v___x_274_;
v_isShared_332_ = v_isSharedCheck_358_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_a_329_);
lean_dec(v___x_274_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_358_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
uint8_t v___x_333_; 
v___x_333_ = l_Lean_Exception_isInterrupt(v_a_329_);
if (v___x_333_ == 0)
{
uint8_t v___x_334_; 
lean_inc(v_a_329_);
v___x_334_ = l_Lean_Exception_isRuntime(v_a_329_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_350_; 
v___x_335_ = l_Lean_Exception_toMessageData(v_a_329_);
lean_dec(v_a_329_);
v___x_336_ = l_Lean_MessageData_toString(v___x_335_);
v___x_337_ = ((lean_object*)(l_Lean_Elab_RawTerm_roundtrip___closed__6));
v___x_338_ = lean_string_append(v___x_337_, v___x_336_);
lean_dec_ref(v___x_336_);
v___x_339_ = ((lean_object*)(l_Lean_Elab_RawTerm_roundtrip___closed__3));
v___x_340_ = lean_string_append(v___x_338_, v___x_339_);
v___x_341_ = lean_unsigned_to_nat(2000u);
v___x_342_ = lean_string_utf8_byte_size(v_a_271_);
lean_inc(v_a_271_);
v___x_343_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_343_, 0, v_a_271_);
lean_ctor_set(v___x_343_, 1, v___x_272_);
lean_ctor_set(v___x_343_, 2, v___x_342_);
v___x_344_ = l_String_Slice_Pos_nextn(v___x_343_, v___x_272_, v___x_341_);
lean_dec_ref_known(v___x_343_, 3);
v___x_345_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_345_, 0, v_a_271_);
lean_ctor_set(v___x_345_, 1, v___x_272_);
lean_ctor_set(v___x_345_, 2, v___x_344_);
v___x_346_ = l_String_Slice_toString(v___x_345_);
lean_dec_ref_known(v___x_345_, 3);
v___x_347_ = lean_string_append(v___x_340_, v___x_346_);
lean_dec_ref(v___x_346_);
v___x_348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_348_, 0, v___x_347_);
if (v_isShared_332_ == 0)
{
lean_ctor_set_tag(v___x_331_, 0);
lean_ctor_set(v___x_331_, 0, v___x_348_);
v___x_350_ = v___x_331_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___x_348_);
v___x_350_ = v_reuseFailAlloc_351_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
return v___x_350_;
}
}
else
{
lean_object* v___x_353_; 
lean_dec(v_a_271_);
if (v_isShared_332_ == 0)
{
v___x_353_ = v___x_331_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_a_329_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
}
else
{
lean_object* v___x_356_; 
lean_dec(v_a_271_);
if (v_isShared_332_ == 0)
{
v___x_356_ = v___x_331_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_a_329_);
v___x_356_ = v_reuseFailAlloc_357_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
return v___x_356_;
}
}
}
}
}
else
{
lean_object* v_a_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_379_; 
lean_dec_ref(v_e_261_);
v_a_359_ = lean_ctor_get(v___x_270_, 0);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_270_);
if (v_isSharedCheck_379_ == 0)
{
v___x_361_ = v___x_270_;
v_isShared_362_ = v_isSharedCheck_379_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_a_359_);
lean_dec(v___x_270_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_379_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
uint8_t v___x_363_; 
v___x_363_ = l_Lean_Exception_isInterrupt(v_a_359_);
if (v___x_363_ == 0)
{
uint8_t v___x_364_; 
lean_inc(v_a_359_);
v___x_364_ = l_Lean_Exception_isRuntime(v_a_359_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_371_; 
v___x_365_ = l_Lean_Exception_toMessageData(v_a_359_);
lean_dec(v_a_359_);
v___x_366_ = l_Lean_MessageData_toString(v___x_365_);
v___x_367_ = ((lean_object*)(l_Lean_Elab_RawTerm_roundtrip___closed__7));
v___x_368_ = lean_string_append(v___x_367_, v___x_366_);
lean_dec_ref(v___x_366_);
v___x_369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_369_, 0, v___x_368_);
if (v_isShared_362_ == 0)
{
lean_ctor_set_tag(v___x_361_, 0);
lean_ctor_set(v___x_361_, 0, v___x_369_);
v___x_371_ = v___x_361_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_369_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
else
{
lean_object* v___x_374_; 
if (v_isShared_362_ == 0)
{
v___x_374_ = v___x_361_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_a_359_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
else
{
lean_object* v___x_377_; 
if (v_isShared_362_ == 0)
{
v___x_377_ = v___x_361_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_a_359_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_roundtrip___boxed(lean_object* v_e_380_, lean_object* v_maxBytes_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_Elab_RawTerm_roundtrip(v_e_380_, v_maxBytes_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_);
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
lean_dec(v_a_383_);
lean_dec_ref(v_a_382_);
return v_res_387_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_RawTerm_Subst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_RawTerm_Parser(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_RawTerm_Delab(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_RawTerm_Roundtrip(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Delab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_RawTerm_Roundtrip(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_RawTerm_Subst(uint8_t builtin);
lean_object* initialize_Lean_Elab_RawTerm_Parser(uint8_t builtin);
lean_object* initialize_Lean_Elab_RawTerm_Delab(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_RawTerm_Roundtrip(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_RawTerm_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_RawTerm_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_RawTerm_Delab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Roundtrip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_RawTerm_Roundtrip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_RawTerm_Roundtrip(builtin);
}
#ifdef __cplusplus
}
#endif
