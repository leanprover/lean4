// Lean compiler output
// Module: Lean.Data.Format
// Imports: public import Lean.Data.Options public import Init.Data.Format.Instances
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
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
extern lean_object* l_Std_Format_defIndent;
extern uint8_t l_Std_Format_defUnicode;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Std_Format_getWidth___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "format"};
static const lean_object* l_Lean_Std_Format_getWidth___closed__0 = (const lean_object*)&l_Lean_Std_Format_getWidth___closed__0_value;
static const lean_string_object l_Lean_Std_Format_getWidth___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "width"};
static const lean_object* l_Lean_Std_Format_getWidth___closed__1 = (const lean_object*)&l_Lean_Std_Format_getWidth___closed__1_value;
static const lean_ctor_object l_Lean_Std_Format_getWidth___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Std_Format_getWidth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 165, 100, 47, 160, 41, 84, 0)}};
static const lean_ctor_object l_Lean_Std_Format_getWidth___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Std_Format_getWidth___closed__2_value_aux_0),((lean_object*)&l_Lean_Std_Format_getWidth___closed__1_value),LEAN_SCALAR_PTR_LITERAL(226, 244, 45, 141, 245, 85, 231, 30)}};
static const lean_object* l_Lean_Std_Format_getWidth___closed__2 = (const lean_object*)&l_Lean_Std_Format_getWidth___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Std_Format_getWidth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Std_Format_getWidth___boxed(lean_object*);
static const lean_string_object l_Lean_Std_Format_getIndent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "indent"};
static const lean_object* l_Lean_Std_Format_getIndent___closed__0 = (const lean_object*)&l_Lean_Std_Format_getIndent___closed__0_value;
static const lean_ctor_object l_Lean_Std_Format_getIndent___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Std_Format_getWidth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 165, 100, 47, 160, 41, 84, 0)}};
static const lean_ctor_object l_Lean_Std_Format_getIndent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Std_Format_getIndent___closed__1_value_aux_0),((lean_object*)&l_Lean_Std_Format_getIndent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 177, 135, 35, 69, 72, 208, 204)}};
static const lean_object* l_Lean_Std_Format_getIndent___closed__1 = (const lean_object*)&l_Lean_Std_Format_getIndent___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Std_Format_getIndent(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Std_Format_getIndent___boxed(lean_object*);
static const lean_string_object l_Lean_Std_Format_getUnicode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "unicode"};
static const lean_object* l_Lean_Std_Format_getUnicode___closed__0 = (const lean_object*)&l_Lean_Std_Format_getUnicode___closed__0_value;
static const lean_ctor_object l_Lean_Std_Format_getUnicode___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Std_Format_getWidth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 165, 100, 47, 160, 41, 84, 0)}};
static const lean_ctor_object l_Lean_Std_Format_getUnicode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Std_Format_getUnicode___closed__1_value_aux_0),((lean_object*)&l_Lean_Std_Format_getUnicode___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 238, 228, 128, 13, 57, 105, 12)}};
static const lean_object* l_Lean_Std_Format_getUnicode___closed__1 = (const lean_object*)&l_Lean_Std_Format_getUnicode___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Std_Format_getUnicode(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Std_Format_getUnicode___boxed(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "indentation"};
static const lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value;
static lean_once_cell_t l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_;
static const lean_string_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__3_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__3_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__3_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__4_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Format"};
static const lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__4_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__4_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__3_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(17, 91, 241, 9, 207, 1, 69, 94)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__4_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(84, 19, 27, 189, 190, 96, 237, 102)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value_aux_2),((lean_object*)&l_Lean_Std_Format_getWidth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 101, 185, 92, 60, 135, 175, 32)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value_aux_3),((lean_object*)&l_Lean_Std_Format_getWidth___closed__1_value),LEAN_SCALAR_PTR_LITERAL(149, 53, 142, 251, 216, 118, 196, 222)}};
static const lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Std_Format_format_width;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unicode characters"};
static const lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value;
static lean_once_cell_t l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_;
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__3_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(17, 91, 241, 9, 207, 1, 69, 94)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__4_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(84, 19, 27, 189, 190, 96, 237, 102)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value_aux_2),((lean_object*)&l_Lean_Std_Format_getWidth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 101, 185, 92, 60, 135, 175, 32)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value_aux_3),((lean_object*)&l_Lean_Std_Format_getUnicode___closed__0_value),LEAN_SCALAR_PTR_LITERAL(105, 68, 8, 44, 58, 34, 134, 77)}};
static const lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Std_Format_format_unicode;
static lean_once_cell_t l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_;
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__3_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(17, 91, 241, 9, 207, 1, 69, 94)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__4_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(84, 19, 27, 189, 190, 96, 237, 102)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value_aux_2),((lean_object*)&l_Lean_Std_Format_getWidth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 101, 185, 92, 60, 135, 175, 32)}};
static const lean_ctor_object l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value_aux_3),((lean_object*)&l_Lean_Std_Format_getIndent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 47, 80, 176, 57, 237, 202, 74)}};
static const lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Std_Format_format_indent;
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Std_Format_pretty_x27_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Std_Format_pretty_x27_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Std_Format_pretty_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Std_Format_pretty_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToFormatName__lean___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToFormatName__lean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToFormatName__lean___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToFormatName__lean___closed__0 = (const lean_object*)&l_Lean_instToFormatName__lean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToFormatName__lean = (const lean_object*)&l_Lean_instToFormatName__lean___closed__0_value;
static const lean_string_object l_Lean_instToFormatDataValue___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_instToFormatDataValue___lam__0___closed__0 = (const lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instToFormatDataValue___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instToFormatDataValue___lam__0___closed__1 = (const lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__1_value;
static const lean_string_object l_Lean_instToFormatDataValue___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_instToFormatDataValue___lam__0___closed__2 = (const lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_instToFormatDataValue___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__2_value)}};
static const lean_object* l_Lean_instToFormatDataValue___lam__0___closed__3 = (const lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__3_value;
static const lean_string_object l_Lean_instToFormatDataValue___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_instToFormatDataValue___lam__0___closed__4 = (const lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_instToFormatDataValue___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__4_value)}};
static const lean_object* l_Lean_instToFormatDataValue___lam__0___closed__5 = (const lean_object*)&l_Lean_instToFormatDataValue___lam__0___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_instToFormatDataValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToFormatDataValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToFormatDataValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToFormatDataValue___closed__0 = (const lean_object*)&l_Lean_instToFormatDataValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToFormatDataValue = (const lean_object*)&l_Lean_instToFormatDataValue___closed__0_value;
static const lean_string_object l_Lean_instToFormatProdNameDataValue___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_instToFormatProdNameDataValue___lam__0___closed__0 = (const lean_object*)&l_Lean_instToFormatProdNameDataValue___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instToFormatProdNameDataValue___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToFormatProdNameDataValue___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instToFormatProdNameDataValue___lam__0___closed__1 = (const lean_object*)&l_Lean_instToFormatProdNameDataValue___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instToFormatProdNameDataValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToFormatProdNameDataValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToFormatProdNameDataValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToFormatProdNameDataValue___closed__0 = (const lean_object*)&l_Lean_instToFormatProdNameDataValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToFormatProdNameDataValue = (const lean_object*)&l_Lean_instToFormatProdNameDataValue___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_formatKVMap_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_formatKVMap_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_formatKVMap___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_formatKVMap___closed__0 = (const lean_object*)&l_Lean_formatKVMap___closed__0_value;
static const lean_ctor_object l_Lean_formatKVMap___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_formatKVMap___closed__0_value)}};
static const lean_object* l_Lean_formatKVMap___closed__1 = (const lean_object*)&l_Lean_formatKVMap___closed__1_value;
static const lean_string_object l_Lean_formatKVMap___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_formatKVMap___closed__2 = (const lean_object*)&l_Lean_formatKVMap___closed__2_value;
static const lean_string_object l_Lean_formatKVMap___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_formatKVMap___closed__3 = (const lean_object*)&l_Lean_formatKVMap___closed__3_value;
static lean_once_cell_t l_Lean_formatKVMap___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_formatKVMap___closed__4;
static lean_once_cell_t l_Lean_formatKVMap___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_formatKVMap___closed__5;
static const lean_ctor_object l_Lean_formatKVMap___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_formatKVMap___closed__2_value)}};
static const lean_object* l_Lean_formatKVMap___closed__6 = (const lean_object*)&l_Lean_formatKVMap___closed__6_value;
static const lean_ctor_object l_Lean_formatKVMap___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_formatKVMap___closed__3_value)}};
static const lean_object* l_Lean_formatKVMap___closed__7 = (const lean_object*)&l_Lean_formatKVMap___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_formatKVMap(lean_object*);
static const lean_closure_object l_Lean_instToFormatKVMap___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_formatKVMap, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToFormatKVMap___closed__0 = (const lean_object*)&l_Lean_instToFormatKVMap___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToFormatKVMap = (const lean_object*)&l_Lean_instToFormatKVMap___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Std_Format_getWidth(lean_object* v_o_6_){
_start:
{
lean_object* v_map_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v_map_7_ = lean_ctor_get(v_o_6_, 0);
v___x_8_ = ((lean_object*)(l_Lean_Std_Format_getWidth___closed__2));
v___x_9_ = l_Std_Format_defWidth;
v___x_10_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_7_, v___x_8_);
if (!lean_is_scalar(v___x_10_))
{
lean_object* v_val_11_; 
v_val_11_ = lean_ctor_get(v___x_10_, 0);
lean_inc(v_val_11_);
lean_dec_ref_known(v___x_10_, 1);
if (lean_obj_tag(v_val_11_) == 3)
{
lean_object* v_v_12_; 
v_v_12_ = lean_ctor_get(v_val_11_, 0);
lean_inc(v_v_12_);
lean_dec_ref_known(v_val_11_, 1);
return v_v_12_;
}
else
{
lean_dec(v_val_11_);
return v___x_9_;
}
}
else
{
return v___x_9_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Std_Format_getWidth___boxed(lean_object* v_o_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Lean_Std_Format_getWidth(v_o_13_);
lean_dec_ref(v_o_13_);
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Std_Format_getIndent(lean_object* v_o_19_){
_start:
{
lean_object* v_map_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v_map_20_ = lean_ctor_get(v_o_19_, 0);
v___x_21_ = ((lean_object*)(l_Lean_Std_Format_getIndent___closed__1));
v___x_22_ = l_Std_Format_defIndent;
v___x_23_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_20_, v___x_21_);
if (!lean_is_scalar(v___x_23_))
{
lean_object* v_val_24_; 
v_val_24_ = lean_ctor_get(v___x_23_, 0);
lean_inc(v_val_24_);
lean_dec_ref_known(v___x_23_, 1);
if (lean_obj_tag(v_val_24_) == 3)
{
lean_object* v_v_25_; 
v_v_25_ = lean_ctor_get(v_val_24_, 0);
lean_inc(v_v_25_);
lean_dec_ref_known(v_val_24_, 1);
return v_v_25_;
}
else
{
lean_dec(v_val_24_);
return v___x_22_;
}
}
else
{
return v___x_22_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Std_Format_getIndent___boxed(lean_object* v_o_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = l_Lean_Std_Format_getIndent(v_o_26_);
lean_dec_ref(v_o_26_);
return v_res_27_;
}
}
LEAN_EXPORT uint8_t l_Lean_Std_Format_getUnicode(lean_object* v_o_32_){
_start:
{
lean_object* v_map_33_; lean_object* v___x_34_; uint8_t v___x_35_; lean_object* v___x_36_; 
v_map_33_ = lean_ctor_get(v_o_32_, 0);
v___x_34_ = ((lean_object*)(l_Lean_Std_Format_getUnicode___closed__1));
v___x_35_ = l_Std_Format_defUnicode;
v___x_36_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_33_, v___x_34_);
if (!lean_is_scalar(v___x_36_))
{
lean_object* v_val_37_; 
v_val_37_ = lean_ctor_get(v___x_36_, 0);
lean_inc(v_val_37_);
lean_dec_ref_known(v___x_36_, 1);
if (lean_obj_tag(v_val_37_) == 1)
{
uint8_t v_v_38_; 
v_v_38_ = lean_ctor_get_uint8(v_val_37_, 0);
lean_dec_ref_known(v_val_37_, 0);
return v_v_38_;
}
else
{
lean_dec(v_val_37_);
return v___x_35_;
}
}
else
{
return v___x_35_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Std_Format_getUnicode___boxed(lean_object* v_o_39_){
_start:
{
uint8_t v_res_40_; lean_object* v_r_41_; 
v_res_40_ = l_Lean_Std_Format_getUnicode(v_o_39_);
lean_dec_ref(v_o_39_);
v_r_41_ = lean_box(v_res_40_);
return v_r_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__spec__0(lean_object* v_name_42_, lean_object* v_decl_43_, lean_object* v_ref_44_){
_start:
{
lean_object* v_defValue_46_; lean_object* v_descr_47_; lean_object* v_deprecation_x3f_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v_defValue_46_ = lean_ctor_get(v_decl_43_, 0);
v_descr_47_ = lean_ctor_get(v_decl_43_, 1);
v_deprecation_x3f_48_ = lean_ctor_get(v_decl_43_, 2);
lean_inc(v_defValue_46_);
v___x_49_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_49_, 0, v_defValue_46_);
lean_inc(v_deprecation_x3f_48_);
lean_inc_ref(v_descr_47_);
lean_inc_n(v_name_42_, 2);
v___x_50_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_50_, 0, v_name_42_);
lean_ctor_set(v___x_50_, 1, v_ref_44_);
lean_ctor_set(v___x_50_, 2, v___x_49_);
lean_ctor_set(v___x_50_, 3, v_descr_47_);
lean_ctor_set(v___x_50_, 4, v_deprecation_x3f_48_);
v___x_51_ = lean_register_option(v_name_42_, v___x_50_);
if (lean_ptr_tag(v___x_51_) == 0)
{
lean_object* v___x_52_; uint8_t v_tag_53_; 
lean_dec_ref_known(v___x_51_, 1);
lean_inc(v_defValue_46_);
v___x_52_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_52_, 0, v_name_42_);
lean_ctor_set(v___x_52_, 1, v_defValue_46_);
v_tag_53_ = 0;
struct lean_results_1 _res = {v___x_52_, v_tag_53_};
return _res;
}
else
{
lean_object* v_a_54_; uint8_t v_tag_55_; 
lean_dec(v_name_42_);
v_a_54_ = lean_ctor_get(v___x_51_, 0);
lean_inc(v_a_54_);
lean_dec_ref_known(v___x_51_, 1);
v_tag_55_ = 1;
struct lean_results_1 _res = {v_a_54_, v_tag_55_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_56_, lean_object* v_decl_57_, lean_object* v_ref_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__spec__0(v_name_56_, v_decl_57_, v_ref_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec_ref(v_decl_57_);
return v_res_60_;
}
}
static lean_object* _init_l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_62_ = lean_box(0);
v___x_63_ = ((lean_object*)(l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_));
v___x_64_ = l_Std_Format_defWidth;
v___x_65_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
lean_ctor_set(v___x_65_, 1, v___x_63_);
lean_ctor_set(v___x_65_, 2, v___x_62_);
return v___x_65_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_76_ = ((lean_object*)(l_Lean_Std_Format_getWidth___closed__2));
v___x_77_ = lean_obj_once(&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_, &l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__once, _init_l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_);
v___x_78_ = ((lean_object*)(l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__5_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__spec__0(v___x_76_, v___x_77_, v___x_78_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4____boxed(lean_object* v_a_81_){
_start:
{
lean_object* v_res_82_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_();
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__spec__0(lean_object* v_name_83_, lean_object* v_decl_84_, lean_object* v_ref_85_){
_start:
{
lean_object* v_defValue_87_; lean_object* v_descr_88_; lean_object* v_deprecation_x3f_89_; lean_object* v___x_90_; uint8_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v_defValue_87_ = lean_ctor_get(v_decl_84_, 0);
v_descr_88_ = lean_ctor_get(v_decl_84_, 1);
v_deprecation_x3f_89_ = lean_ctor_get(v_decl_84_, 2);
v___x_90_ = lean_alloc_ctor(1, 0, 1);
v___x_91_ = lean_unbox(v_defValue_87_);
lean_ctor_set_uint8(v___x_90_, 0, v___x_91_);
lean_inc(v_deprecation_x3f_89_);
lean_inc_ref(v_descr_88_);
lean_inc_n(v_name_83_, 2);
v___x_92_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_92_, 0, v_name_83_);
lean_ctor_set(v___x_92_, 1, v_ref_85_);
lean_ctor_set(v___x_92_, 2, v___x_90_);
lean_ctor_set(v___x_92_, 3, v_descr_88_);
lean_ctor_set(v___x_92_, 4, v_deprecation_x3f_89_);
v___x_93_ = lean_register_option(v_name_83_, v___x_92_);
if (lean_ptr_tag(v___x_93_) == 0)
{
lean_object* v___x_94_; uint8_t v_tag_95_; 
lean_dec_ref_known(v___x_93_, 1);
lean_inc(v_defValue_87_);
v___x_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_94_, 0, v_name_83_);
lean_ctor_set(v___x_94_, 1, v_defValue_87_);
v_tag_95_ = 0;
struct lean_results_1 _res = {v___x_94_, v_tag_95_};
return _res;
}
else
{
lean_object* v_a_96_; uint8_t v_tag_97_; 
lean_dec(v_name_83_);
v_a_96_ = lean_ctor_get(v___x_93_, 0);
lean_inc(v_a_96_);
lean_dec_ref_known(v___x_93_, 1);
v_tag_97_ = 1;
struct lean_results_1 _res = {v_a_96_, v_tag_97_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_98_, lean_object* v_decl_99_, lean_object* v_ref_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__spec__0(v_name_98_, v_decl_99_, v_ref_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec_ref(v_decl_99_);
return v_res_102_;
}
}
static lean_object* _init_l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_104_ = lean_box(0);
v___x_105_ = ((lean_object*)(l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_));
v___x_106_ = l_Std_Format_defUnicode;
v___x_107_ = lean_box(v___x_106_);
v___x_108_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
lean_ctor_set(v___x_108_, 1, v___x_105_);
lean_ctor_set(v___x_108_, 2, v___x_104_);
return v___x_108_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_116_ = ((lean_object*)(l_Lean_Std_Format_getUnicode___closed__1));
v___x_117_ = lean_obj_once(&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_, &l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__once, _init_l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_);
v___x_118_ = ((lean_object*)(l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__2_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4__spec__0(v___x_116_, v___x_117_, v___x_118_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4____boxed(lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4_();
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
return v_res_122_;
}
}
static lean_object* _init_l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_123_ = lean_box(0);
v___x_124_ = ((lean_object*)(l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4_));
v___x_125_ = l_Std_Format_defIndent;
v___x_126_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
lean_ctor_set(v___x_126_, 1, v___x_124_);
lean_ctor_set(v___x_126_, 2, v___x_123_);
return v___x_126_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_134_ = ((lean_object*)(l_Lean_Std_Format_getIndent___closed__1));
v___x_135_ = lean_obj_once(&l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_, &l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4__once, _init_l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__0_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_);
v___x_136_ = ((lean_object*)(l___private_Lean_Data_Format_0__Lean_Std_Format_initFn___closed__1_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4__spec__0(v___x_134_, v___x_135_, v___x_136_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4____boxed(lean_object* v_a_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4_();
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Std_Format_pretty_x27_spec__0(lean_object* v_opts_141_, lean_object* v_opt_142_){
_start:
{
lean_object* v_name_143_; lean_object* v_defValue_144_; lean_object* v_map_145_; lean_object* v___x_146_; 
v_name_143_ = lean_ctor_get(v_opt_142_, 0);
v_defValue_144_ = lean_ctor_get(v_opt_142_, 1);
v_map_145_ = lean_ctor_get(v_opts_141_, 0);
v___x_146_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_145_, v_name_143_);
if (!lean_is_scalar(v___x_146_))
{
lean_object* v_val_147_; 
v_val_147_ = lean_ctor_get(v___x_146_, 0);
lean_inc(v_val_147_);
lean_dec_ref_known(v___x_146_, 1);
if (lean_obj_tag(v_val_147_) == 3)
{
lean_object* v_v_148_; 
v_v_148_ = lean_ctor_get(v_val_147_, 0);
lean_inc(v_v_148_);
lean_dec_ref_known(v_val_147_, 1);
return v_v_148_;
}
else
{
lean_dec(v_val_147_);
lean_inc(v_defValue_144_);
return v_defValue_144_;
}
}
else
{
lean_inc(v_defValue_144_);
return v_defValue_144_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Std_Format_pretty_x27_spec__0___boxed(lean_object* v_opts_149_, lean_object* v_opt_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l_Lean_Option_get___at___00Lean_Std_Format_pretty_x27_spec__0(v_opts_149_, v_opt_150_);
lean_dec_ref(v_opt_150_);
lean_dec_ref(v_opts_149_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Std_Format_pretty_x27(lean_object* v_f_152_, lean_object* v_o_153_){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_154_ = l_Lean_Std_Format_format_width;
v___x_155_ = l_Lean_Option_get___at___00Lean_Std_Format_pretty_x27_spec__0(v_o_153_, v___x_154_);
v___x_156_ = lean_unsigned_to_nat(0u);
v___x_157_ = l_Std_Format_pretty(v_f_152_, v___x_155_, v___x_156_, v___x_156_);
lean_dec(v___x_155_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Std_Format_pretty_x27___boxed(lean_object* v_f_158_, lean_object* v_o_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lean_Std_Format_pretty_x27(v_f_158_, v_o_159_);
lean_dec_ref(v_o_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToFormatName__lean___lam__0(lean_object* v_n_161_){
_start:
{
uint8_t v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_162_ = 1;
v___x_163_ = l_Lean_Name_toString(v_n_161_, v___x_162_);
v___x_164_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_164_, 0, v___x_163_);
return v___x_164_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToFormatDataValue___lam__0(lean_object* v_x_176_){
_start:
{
switch(lean_ptr_tag(v_x_176_))
{
case 0:
{
lean_object* v_v_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_185_; 
v_v_177_ = lean_ctor_get(v_x_176_, 0);
v_isSharedCheck_185_ = !lean_is_exclusive(v_x_176_);
if (v_isSharedCheck_185_ == 0)
{
v___x_179_ = v_x_176_;
v_isShared_180_ = v_isSharedCheck_185_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_v_177_);
lean_dec(v_x_176_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_185_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_181_; lean_object* v___x_183_; 
v___x_181_ = l_String_quote(v_v_177_);
if (v_isShared_180_ == 0)
{
lean_ctor_set_tag(v___x_179_, 3);
lean_ctor_set(v___x_179_, 0, v___x_181_);
v___x_183_ = v___x_179_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___x_181_);
v___x_183_ = v_reuseFailAlloc_184_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
return v___x_183_;
}
}
}
case 1:
{
uint8_t v_v_186_; 
v_v_186_ = lean_ctor_get_uint8(v_x_176_, 0);
lean_dec_ref_known(v_x_176_, 0);
if (v_v_186_ == 0)
{
lean_object* v___x_187_; 
v___x_187_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__1));
return v___x_187_;
}
else
{
lean_object* v___x_188_; 
v___x_188_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__3));
return v___x_188_;
}
}
case 2:
{
lean_object* v_v_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_200_; 
v_v_189_ = lean_ctor_get(v_x_176_, 0);
v_isSharedCheck_200_ = !lean_is_exclusive(v_x_176_);
if (v_isSharedCheck_200_ == 0)
{
v___x_191_ = v_x_176_;
v_isShared_192_ = v_isSharedCheck_200_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_v_189_);
lean_dec(v_x_176_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_200_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v___x_193_; uint8_t v___x_194_; lean_object* v___x_195_; lean_object* v___x_197_; 
v___x_193_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__5));
v___x_194_ = 1;
v___x_195_ = l_Lean_Name_toString(v_v_189_, v___x_194_);
if (v_isShared_192_ == 0)
{
lean_ctor_set_tag(v___x_191_, 3);
lean_ctor_set(v___x_191_, 0, v___x_195_);
v___x_197_ = v___x_191_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_195_);
v___x_197_ = v_reuseFailAlloc_199_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; 
v___x_198_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_193_);
lean_ctor_set(v___x_198_, 1, v___x_197_);
return v___x_198_;
}
}
}
case 3:
{
lean_object* v_v_201_; lean_object* v___x_203_; uint8_t v_isShared_204_; uint8_t v_isSharedCheck_209_; 
v_v_201_ = lean_ctor_get(v_x_176_, 0);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_176_);
if (v_isSharedCheck_209_ == 0)
{
v___x_203_ = v_x_176_;
v_isShared_204_ = v_isSharedCheck_209_;
goto v_resetjp_202_;
}
else
{
lean_inc(v_v_201_);
lean_dec(v_x_176_);
v___x_203_ = lean_box(0);
v_isShared_204_ = v_isSharedCheck_209_;
goto v_resetjp_202_;
}
v_resetjp_202_:
{
lean_object* v___x_205_; lean_object* v___x_207_; 
v___x_205_ = l_Nat_reprFast(v_v_201_);
lean_dec(v_v_201_);
if (v_isShared_204_ == 0)
{
lean_ctor_set(v___x_203_, 0, v___x_205_);
v___x_207_ = v___x_203_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_205_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
return v___x_207_;
}
}
}
case 4:
{
lean_object* v_v_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_218_; 
v_v_210_ = lean_ctor_get(v_x_176_, 0);
v_isSharedCheck_218_ = !lean_is_exclusive(v_x_176_);
if (v_isSharedCheck_218_ == 0)
{
v___x_212_ = v_x_176_;
v_isShared_213_ = v_isSharedCheck_218_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_v_210_);
lean_dec(v_x_176_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_218_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_216_; 
v___x_214_ = l_Int_repr(v_v_210_);
lean_dec(v_v_210_);
if (v_isShared_213_ == 0)
{
lean_ctor_set_tag(v___x_212_, 3);
lean_ctor_set(v___x_212_, 0, v___x_214_);
v___x_216_ = v___x_212_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_214_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
return v___x_216_;
}
}
}
case 5:
{
lean_object* v_v_219_; lean_object* v___x_220_; uint8_t v___x_221_; lean_object* v___x_222_; 
v_v_219_ = lean_ctor_get(v_x_176_, 0);
lean_inc(v_v_219_);
lean_dec_ref_known(v_x_176_, 1);
v___x_220_ = lean_box(0);
v___x_221_ = 0;
v___x_222_ = l_Lean_Syntax_formatStx(v_v_219_, v___x_220_, v___x_221_);
return v___x_222_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToFormatProdNameDataValue___lam__0(lean_object* v_x_228_){
_start:
{
lean_object* v_fst_229_; lean_object* v_snd_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_293_; 
v_fst_229_ = lean_ctor_get(v_x_228_, 0);
v_snd_230_ = lean_ctor_get(v_x_228_, 1);
v_isSharedCheck_293_ = !lean_is_exclusive(v_x_228_);
if (v_isSharedCheck_293_ == 0)
{
v___x_232_ = v_x_228_;
v_isShared_233_ = v_isSharedCheck_293_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_snd_230_);
lean_inc(v_fst_229_);
lean_dec(v_x_228_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_293_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
uint8_t v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_239_; 
v___x_234_ = 1;
v___x_235_ = l_Lean_Name_toString(v_fst_229_, v___x_234_);
v___x_236_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
v___x_237_ = ((lean_object*)(l_Lean_instToFormatProdNameDataValue___lam__0___closed__1));
if (v_isShared_233_ == 0)
{
lean_ctor_set_tag(v___x_232_, 5);
lean_ctor_set(v___x_232_, 1, v___x_237_);
lean_ctor_set(v___x_232_, 0, v___x_236_);
v___x_239_ = v___x_232_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v___x_237_);
v___x_239_ = v_reuseFailAlloc_292_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
switch(lean_obj_tag(v_snd_230_))
{
case 0:
{
lean_object* v_v_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_249_; 
v_v_240_ = lean_ctor_get(v_snd_230_, 0);
v_isSharedCheck_249_ = !lean_is_exclusive(v_snd_230_);
if (v_isSharedCheck_249_ == 0)
{
v___x_242_ = v_snd_230_;
v_isShared_243_ = v_isSharedCheck_249_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_v_240_);
lean_dec(v_snd_230_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_249_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_244_; lean_object* v___x_246_; 
v___x_244_ = l_String_quote(v_v_240_);
if (v_isShared_243_ == 0)
{
lean_ctor_set_tag(v___x_242_, 3);
lean_ctor_set(v___x_242_, 0, v___x_244_);
v___x_246_ = v___x_242_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_244_);
v___x_246_ = v_reuseFailAlloc_248_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_247_; 
v___x_247_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_239_);
lean_ctor_set(v___x_247_, 1, v___x_246_);
return v___x_247_;
}
}
}
case 1:
{
uint8_t v_v_250_; 
v_v_250_ = lean_ctor_get_uint8(v_snd_230_, 0);
lean_dec_ref_known(v_snd_230_, 0);
if (v_v_250_ == 0)
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__1));
v___x_252_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_239_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
return v___x_252_;
}
else
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__3));
v___x_254_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_239_);
lean_ctor_set(v___x_254_, 1, v___x_253_);
return v___x_254_;
}
}
case 2:
{
lean_object* v_v_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_266_; 
v_v_255_ = lean_ctor_get(v_snd_230_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v_snd_230_);
if (v_isSharedCheck_266_ == 0)
{
v___x_257_ = v_snd_230_;
v_isShared_258_ = v_isSharedCheck_266_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_v_255_);
lean_dec(v_snd_230_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_266_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_262_; 
v___x_259_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__5));
v___x_260_ = l_Lean_Name_toString(v_v_255_, v___x_234_);
if (v_isShared_258_ == 0)
{
lean_ctor_set_tag(v___x_257_, 3);
lean_ctor_set(v___x_257_, 0, v___x_260_);
v___x_262_ = v___x_257_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_260_);
v___x_262_ = v_reuseFailAlloc_265_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_263_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_263_, 0, v___x_259_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
v___x_264_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_264_, 0, v___x_239_);
lean_ctor_set(v___x_264_, 1, v___x_263_);
return v___x_264_;
}
}
}
case 3:
{
lean_object* v_v_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_276_; 
v_v_267_ = lean_ctor_get(v_snd_230_, 0);
v_isSharedCheck_276_ = !lean_is_exclusive(v_snd_230_);
if (v_isSharedCheck_276_ == 0)
{
v___x_269_ = v_snd_230_;
v_isShared_270_ = v_isSharedCheck_276_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_v_267_);
lean_dec(v_snd_230_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_276_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_271_; lean_object* v___x_273_; 
v___x_271_ = l_Nat_reprFast(v_v_267_);
lean_dec(v_v_267_);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 0, v___x_271_);
v___x_273_ = v___x_269_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v___x_271_);
v___x_273_ = v_reuseFailAlloc_275_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_object* v___x_274_; 
v___x_274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_274_, 0, v___x_239_);
lean_ctor_set(v___x_274_, 1, v___x_273_);
return v___x_274_;
}
}
}
case 4:
{
lean_object* v_v_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_286_; 
v_v_277_ = lean_ctor_get(v_snd_230_, 0);
v_isSharedCheck_286_ = !lean_is_exclusive(v_snd_230_);
if (v_isSharedCheck_286_ == 0)
{
v___x_279_ = v_snd_230_;
v_isShared_280_ = v_isSharedCheck_286_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_v_277_);
lean_dec(v_snd_230_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_286_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_281_ = l_Int_repr(v_v_277_);
lean_dec(v_v_277_);
if (v_isShared_280_ == 0)
{
lean_ctor_set_tag(v___x_279_, 3);
lean_ctor_set(v___x_279_, 0, v___x_281_);
v___x_283_ = v___x_279_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_281_);
v___x_283_ = v_reuseFailAlloc_285_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
lean_object* v___x_284_; 
v___x_284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_284_, 0, v___x_239_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
return v___x_284_;
}
}
}
case 5:
{
lean_object* v_v_287_; lean_object* v___x_288_; uint8_t v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v_v_287_ = lean_ctor_get(v_snd_230_, 0);
lean_inc(v_v_287_);
lean_dec_ref_known(v_snd_230_, 1);
v___x_288_ = lean_box(0);
v___x_289_ = 0;
v___x_290_ = l_Lean_Syntax_formatStx(v_v_287_, v___x_288_, v___x_289_);
v___x_291_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_291_, 0, v___x_239_);
lean_ctor_set(v___x_291_, 1, v___x_290_);
return v___x_291_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_formatKVMap_spec__1(lean_object* v_a_296_){
_start:
{
lean_object* v___x_297_; 
v___x_297_ = lean_nat_to_int(v_a_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(lean_object* v_x_298_, lean_object* v_x_299_, lean_object* v_x_300_){
_start:
{
if (!lean_is_scalar(v_x_300_))
{
lean_object* v_head_301_; lean_object* v_tail_302_; lean_object* v___x_304_; uint8_t v_isShared_305_; uint8_t v_isSharedCheck_388_; 
v_head_301_ = lean_ctor_get(v_x_300_, 0);
v_tail_302_ = lean_ctor_get(v_x_300_, 1);
v_isSharedCheck_388_ = !lean_is_exclusive(v_x_300_);
if (v_isSharedCheck_388_ == 0)
{
v___x_304_ = v_x_300_;
v_isShared_305_ = v_isSharedCheck_388_;
goto v_resetjp_303_;
}
else
{
lean_inc(v_tail_302_);
lean_inc(v_head_301_);
lean_dec(v_x_300_);
v___x_304_ = lean_box(0);
v_isShared_305_ = v_isSharedCheck_388_;
goto v_resetjp_303_;
}
v_resetjp_303_:
{
lean_object* v_fst_306_; lean_object* v_snd_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_387_; 
v_fst_306_ = lean_ctor_get(v_head_301_, 0);
v_snd_307_ = lean_ctor_get(v_head_301_, 1);
v_isSharedCheck_387_ = !lean_is_exclusive(v_head_301_);
if (v_isSharedCheck_387_ == 0)
{
v___x_309_ = v_head_301_;
v_isShared_310_ = v_isSharedCheck_387_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_snd_307_);
lean_inc(v_fst_306_);
lean_dec(v_head_301_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_387_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___x_312_; 
lean_inc(v_x_298_);
if (v_isShared_310_ == 0)
{
lean_ctor_set_tag(v___x_309_, 5);
lean_ctor_set(v___x_309_, 1, v_x_298_);
lean_ctor_set(v___x_309_, 0, v_x_299_);
v___x_312_ = v___x_309_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v_x_299_);
lean_ctor_set(v_reuseFailAlloc_386_, 1, v_x_298_);
v___x_312_ = v_reuseFailAlloc_386_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
uint8_t v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
v___x_313_ = 1;
v___x_314_ = l_Lean_Name_toString(v_fst_306_, v___x_313_);
v___x_315_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
v___x_316_ = ((lean_object*)(l_Lean_instToFormatProdNameDataValue___lam__0___closed__1));
if (v_isShared_305_ == 0)
{
lean_ctor_set_tag(v___x_304_, 5);
lean_ctor_set(v___x_304_, 1, v___x_316_);
lean_ctor_set(v___x_304_, 0, v___x_315_);
v___x_318_ = v___x_304_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_315_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v___x_316_);
v___x_318_ = v_reuseFailAlloc_385_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
switch(lean_obj_tag(v_snd_307_))
{
case 0:
{
lean_object* v_v_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_330_; 
v_v_319_ = lean_ctor_get(v_snd_307_, 0);
v_isSharedCheck_330_ = !lean_is_exclusive(v_snd_307_);
if (v_isSharedCheck_330_ == 0)
{
v___x_321_ = v_snd_307_;
v_isShared_322_ = v_isSharedCheck_330_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_v_319_);
lean_dec(v_snd_307_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_330_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_323_; lean_object* v___x_325_; 
v___x_323_ = l_String_quote(v_v_319_);
if (v_isShared_322_ == 0)
{
lean_ctor_set_tag(v___x_321_, 3);
lean_ctor_set(v___x_321_, 0, v___x_323_);
v___x_325_ = v___x_321_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_323_);
v___x_325_ = v_reuseFailAlloc_329_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_326_, 0, v___x_318_);
lean_ctor_set(v___x_326_, 1, v___x_325_);
v___x_327_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_312_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
v_x_299_ = v___x_327_;
v_x_300_ = v_tail_302_;
goto _start;
}
}
}
case 1:
{
uint8_t v_v_331_; 
v_v_331_ = lean_ctor_get_uint8(v_snd_307_, 0);
lean_dec_ref_known(v_snd_307_, 0);
if (v_v_331_ == 0)
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_332_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__1));
v___x_333_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_333_, 0, v___x_318_);
lean_ctor_set(v___x_333_, 1, v___x_332_);
v___x_334_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_312_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
v_x_299_ = v___x_334_;
v_x_300_ = v_tail_302_;
goto _start;
}
else
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_336_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__3));
v___x_337_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_337_, 0, v___x_318_);
lean_ctor_set(v___x_337_, 1, v___x_336_);
v___x_338_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_338_, 0, v___x_312_);
lean_ctor_set(v___x_338_, 1, v___x_337_);
v_x_299_ = v___x_338_;
v_x_300_ = v_tail_302_;
goto _start;
}
}
case 2:
{
lean_object* v_v_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_353_; 
v_v_340_ = lean_ctor_get(v_snd_307_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v_snd_307_);
if (v_isSharedCheck_353_ == 0)
{
v___x_342_ = v_snd_307_;
v_isShared_343_ = v_isSharedCheck_353_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_v_340_);
lean_dec(v_snd_307_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_353_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_347_; 
v___x_344_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__5));
v___x_345_ = l_Lean_Name_toString(v_v_340_, v___x_313_);
if (v_isShared_343_ == 0)
{
lean_ctor_set_tag(v___x_342_, 3);
lean_ctor_set(v___x_342_, 0, v___x_345_);
v___x_347_ = v___x_342_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v___x_345_);
v___x_347_ = v_reuseFailAlloc_352_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_348_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_348_, 0, v___x_344_);
lean_ctor_set(v___x_348_, 1, v___x_347_);
v___x_349_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_349_, 0, v___x_318_);
lean_ctor_set(v___x_349_, 1, v___x_348_);
v___x_350_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_312_);
lean_ctor_set(v___x_350_, 1, v___x_349_);
v_x_299_ = v___x_350_;
v_x_300_ = v_tail_302_;
goto _start;
}
}
}
case 3:
{
lean_object* v_v_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_365_; 
v_v_354_ = lean_ctor_get(v_snd_307_, 0);
v_isSharedCheck_365_ = !lean_is_exclusive(v_snd_307_);
if (v_isSharedCheck_365_ == 0)
{
v___x_356_ = v_snd_307_;
v_isShared_357_ = v_isSharedCheck_365_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_v_354_);
lean_dec(v_snd_307_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_365_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_358_; lean_object* v___x_360_; 
v___x_358_ = l_Nat_reprFast(v_v_354_);
lean_dec(v_v_354_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 0, v___x_358_);
v___x_360_ = v___x_356_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_358_);
v___x_360_ = v_reuseFailAlloc_364_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_318_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
v___x_362_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_362_, 0, v___x_312_);
lean_ctor_set(v___x_362_, 1, v___x_361_);
v_x_299_ = v___x_362_;
v_x_300_ = v_tail_302_;
goto _start;
}
}
}
case 4:
{
lean_object* v_v_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_377_; 
v_v_366_ = lean_ctor_get(v_snd_307_, 0);
v_isSharedCheck_377_ = !lean_is_exclusive(v_snd_307_);
if (v_isSharedCheck_377_ == 0)
{
v___x_368_ = v_snd_307_;
v_isShared_369_ = v_isSharedCheck_377_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_v_366_);
lean_dec(v_snd_307_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_377_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_370_; lean_object* v___x_372_; 
v___x_370_ = l_Int_repr(v_v_366_);
lean_dec(v_v_366_);
if (v_isShared_369_ == 0)
{
lean_ctor_set_tag(v___x_368_, 3);
lean_ctor_set(v___x_368_, 0, v___x_370_);
v___x_372_ = v___x_368_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v___x_370_);
v___x_372_ = v_reuseFailAlloc_376_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_318_);
lean_ctor_set(v___x_373_, 1, v___x_372_);
v___x_374_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_374_, 0, v___x_312_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
v_x_299_ = v___x_374_;
v_x_300_ = v_tail_302_;
goto _start;
}
}
}
case 5:
{
lean_object* v_v_378_; lean_object* v___x_379_; uint8_t v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v_v_378_ = lean_ctor_get(v_snd_307_, 0);
lean_inc(v_v_378_);
lean_dec_ref_known(v_snd_307_, 1);
v___x_379_ = lean_box(0);
v___x_380_ = 0;
v___x_381_ = l_Lean_Syntax_formatStx(v_v_378_, v___x_379_, v___x_380_);
v___x_382_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_318_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
v___x_383_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_312_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
v_x_299_ = v___x_383_;
v_x_300_ = v_tail_302_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
else
{
lean_dec(v_x_298_);
return v_x_299_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_formatKVMap_spec__0(lean_object* v_x_389_, lean_object* v_x_390_){
_start:
{
if (!lean_is_scalar(v_x_389_))
{
lean_object* v_tail_392_; 
v_tail_392_ = lean_ctor_get(v_x_389_, 1);
if (!lean_is_scalar(v_tail_392_))
{
lean_object* v_head_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_568_; 
lean_inc_ref(v_tail_392_);
v_head_478_ = lean_ctor_get(v_x_389_, 0);
v_isSharedCheck_568_ = !lean_is_exclusive(v_x_389_);
if (v_isSharedCheck_568_ == 0)
{
lean_object* v_unused_569_; 
v_unused_569_ = lean_ctor_get(v_x_389_, 1);
lean_dec(v_unused_569_);
v___x_480_ = v_x_389_;
v_isShared_481_ = v_isSharedCheck_568_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_head_478_);
lean_dec(v_x_389_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_568_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v_fst_482_; lean_object* v_snd_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_567_; 
v_fst_482_ = lean_ctor_get(v_head_478_, 0);
v_snd_483_ = lean_ctor_get(v_head_478_, 1);
v_isSharedCheck_567_ = !lean_is_exclusive(v_head_478_);
if (v_isSharedCheck_567_ == 0)
{
v___x_485_ = v_head_478_;
v_isShared_486_ = v_isSharedCheck_567_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_snd_483_);
lean_inc(v_fst_482_);
lean_dec(v_head_478_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_567_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
uint8_t v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_492_; 
v___x_487_ = 1;
v___x_488_ = l_Lean_Name_toString(v_fst_482_, v___x_487_);
v___x_489_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_489_, 0, v___x_488_);
v___x_490_ = ((lean_object*)(l_Lean_instToFormatProdNameDataValue___lam__0___closed__1));
if (v_isShared_486_ == 0)
{
lean_ctor_set_tag(v___x_485_, 5);
lean_ctor_set(v___x_485_, 1, v___x_490_);
lean_ctor_set(v___x_485_, 0, v___x_489_);
v___x_492_ = v___x_485_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v___x_489_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v___x_490_);
v___x_492_ = v_reuseFailAlloc_566_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
switch(lean_obj_tag(v_snd_483_))
{
case 0:
{
lean_object* v_v_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_505_; 
v_v_493_ = lean_ctor_get(v_snd_483_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v_snd_483_);
if (v_isSharedCheck_505_ == 0)
{
v___x_495_ = v_snd_483_;
v_isShared_496_ = v_isSharedCheck_505_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_v_493_);
lean_dec(v_snd_483_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_505_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_497_; lean_object* v___x_499_; 
v___x_497_ = l_String_quote(v_v_493_);
if (v_isShared_496_ == 0)
{
lean_ctor_set_tag(v___x_495_, 3);
lean_ctor_set(v___x_495_, 0, v___x_497_);
v___x_499_ = v___x_495_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v___x_497_);
v___x_499_ = v_reuseFailAlloc_504_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
lean_object* v___x_501_; 
if (v_isShared_481_ == 0)
{
lean_ctor_set_tag(v___x_480_, 5);
lean_ctor_set(v___x_480_, 1, v___x_499_);
lean_ctor_set(v___x_480_, 0, v___x_492_);
v___x_501_ = v___x_480_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v___x_499_);
v___x_501_ = v_reuseFailAlloc_503_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
lean_object* v___x_502_; 
v___x_502_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(v_x_390_, v___x_501_, v_tail_392_);
return v___x_502_;
}
}
}
}
case 1:
{
uint8_t v_v_506_; 
v_v_506_ = lean_ctor_get_uint8(v_snd_483_, 0);
lean_dec_ref_known(v_snd_483_, 0);
if (v_v_506_ == 0)
{
lean_object* v___x_507_; lean_object* v___x_509_; 
v___x_507_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__1));
if (v_isShared_481_ == 0)
{
lean_ctor_set_tag(v___x_480_, 5);
lean_ctor_set(v___x_480_, 1, v___x_507_);
lean_ctor_set(v___x_480_, 0, v___x_492_);
v___x_509_ = v___x_480_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v___x_507_);
v___x_509_ = v_reuseFailAlloc_511_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
lean_object* v___x_510_; 
v___x_510_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(v_x_390_, v___x_509_, v_tail_392_);
return v___x_510_;
}
}
else
{
lean_object* v___x_512_; lean_object* v___x_514_; 
v___x_512_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__3));
if (v_isShared_481_ == 0)
{
lean_ctor_set_tag(v___x_480_, 5);
lean_ctor_set(v___x_480_, 1, v___x_512_);
lean_ctor_set(v___x_480_, 0, v___x_492_);
v___x_514_ = v___x_480_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v___x_512_);
v___x_514_ = v_reuseFailAlloc_516_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
lean_object* v___x_515_; 
v___x_515_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(v_x_390_, v___x_514_, v_tail_392_);
return v___x_515_;
}
}
}
case 2:
{
lean_object* v_v_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_531_; 
v_v_517_ = lean_ctor_get(v_snd_483_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v_snd_483_);
if (v_isSharedCheck_531_ == 0)
{
v___x_519_ = v_snd_483_;
v_isShared_520_ = v_isSharedCheck_531_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_v_517_);
lean_dec(v_snd_483_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_531_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_524_; 
v___x_521_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__5));
v___x_522_ = l_Lean_Name_toString(v_v_517_, v___x_487_);
if (v_isShared_520_ == 0)
{
lean_ctor_set_tag(v___x_519_, 3);
lean_ctor_set(v___x_519_, 0, v___x_522_);
v___x_524_ = v___x_519_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v___x_522_);
v___x_524_ = v_reuseFailAlloc_530_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_526_; 
if (v_isShared_481_ == 0)
{
lean_ctor_set_tag(v___x_480_, 5);
lean_ctor_set(v___x_480_, 1, v___x_524_);
lean_ctor_set(v___x_480_, 0, v___x_521_);
v___x_526_ = v___x_480_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v___x_521_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v___x_524_);
v___x_526_ = v_reuseFailAlloc_529_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_492_);
lean_ctor_set(v___x_527_, 1, v___x_526_);
v___x_528_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(v_x_390_, v___x_527_, v_tail_392_);
return v___x_528_;
}
}
}
}
case 3:
{
lean_object* v_v_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_544_; 
v_v_532_ = lean_ctor_get(v_snd_483_, 0);
v_isSharedCheck_544_ = !lean_is_exclusive(v_snd_483_);
if (v_isSharedCheck_544_ == 0)
{
v___x_534_ = v_snd_483_;
v_isShared_535_ = v_isSharedCheck_544_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_v_532_);
lean_dec(v_snd_483_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_544_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = l_Nat_reprFast(v_v_532_);
lean_dec(v_v_532_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 0, v___x_536_);
v___x_538_ = v___x_534_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_536_);
v___x_538_ = v_reuseFailAlloc_543_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
lean_object* v___x_540_; 
if (v_isShared_481_ == 0)
{
lean_ctor_set_tag(v___x_480_, 5);
lean_ctor_set(v___x_480_, 1, v___x_538_);
lean_ctor_set(v___x_480_, 0, v___x_492_);
v___x_540_ = v___x_480_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v___x_538_);
v___x_540_ = v_reuseFailAlloc_542_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
lean_object* v___x_541_; 
v___x_541_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(v_x_390_, v___x_540_, v_tail_392_);
return v___x_541_;
}
}
}
}
case 4:
{
lean_object* v_v_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_557_; 
v_v_545_ = lean_ctor_get(v_snd_483_, 0);
v_isSharedCheck_557_ = !lean_is_exclusive(v_snd_483_);
if (v_isSharedCheck_557_ == 0)
{
v___x_547_ = v_snd_483_;
v_isShared_548_ = v_isSharedCheck_557_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_v_545_);
lean_dec(v_snd_483_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_557_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_549_; lean_object* v___x_551_; 
v___x_549_ = l_Int_repr(v_v_545_);
lean_dec(v_v_545_);
if (v_isShared_548_ == 0)
{
lean_ctor_set_tag(v___x_547_, 3);
lean_ctor_set(v___x_547_, 0, v___x_549_);
v___x_551_ = v___x_547_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v___x_549_);
v___x_551_ = v_reuseFailAlloc_556_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
lean_object* v___x_553_; 
if (v_isShared_481_ == 0)
{
lean_ctor_set_tag(v___x_480_, 5);
lean_ctor_set(v___x_480_, 1, v___x_551_);
lean_ctor_set(v___x_480_, 0, v___x_492_);
v___x_553_ = v___x_480_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_555_, 1, v___x_551_);
v___x_553_ = v_reuseFailAlloc_555_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
lean_object* v___x_554_; 
v___x_554_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(v_x_390_, v___x_553_, v_tail_392_);
return v___x_554_;
}
}
}
}
case 5:
{
lean_object* v_v_558_; lean_object* v___x_559_; uint8_t v___x_560_; lean_object* v___x_561_; lean_object* v___x_563_; 
v_v_558_ = lean_ctor_get(v_snd_483_, 0);
lean_inc(v_v_558_);
lean_dec_ref_known(v_snd_483_, 1);
v___x_559_ = lean_box(0);
v___x_560_ = 0;
v___x_561_ = l_Lean_Syntax_formatStx(v_v_558_, v___x_559_, v___x_560_);
if (v_isShared_481_ == 0)
{
lean_ctor_set_tag(v___x_480_, 5);
lean_ctor_set(v___x_480_, 1, v___x_561_);
lean_ctor_set(v___x_480_, 0, v___x_492_);
v___x_563_ = v___x_480_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v___x_561_);
v___x_563_ = v_reuseFailAlloc_565_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
lean_object* v___x_564_; 
v___x_564_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_formatKVMap_spec__0_spec__0(v_x_390_, v___x_563_, v_tail_392_);
return v___x_564_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
else
{
lean_object* v_head_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_476_; 
lean_dec(v_x_390_);
v_head_393_ = lean_ctor_get(v_x_389_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v_x_389_);
if (v_isSharedCheck_476_ == 0)
{
lean_object* v_unused_477_; 
v_unused_477_ = lean_ctor_get(v_x_389_, 1);
lean_dec(v_unused_477_);
v___x_395_ = v_x_389_;
v_isShared_396_ = v_isSharedCheck_476_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_head_393_);
lean_dec(v_x_389_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_476_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v_fst_397_; lean_object* v_snd_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_475_; 
v_fst_397_ = lean_ctor_get(v_head_393_, 0);
v_snd_398_ = lean_ctor_get(v_head_393_, 1);
v_isSharedCheck_475_ = !lean_is_exclusive(v_head_393_);
if (v_isSharedCheck_475_ == 0)
{
v___x_400_ = v_head_393_;
v_isShared_401_ = v_isSharedCheck_475_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_snd_398_);
lean_inc(v_fst_397_);
lean_dec(v_head_393_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_475_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
uint8_t v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_407_; 
v___x_402_ = 1;
v___x_403_ = l_Lean_Name_toString(v_fst_397_, v___x_402_);
v___x_404_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
v___x_405_ = ((lean_object*)(l_Lean_instToFormatProdNameDataValue___lam__0___closed__1));
if (v_isShared_401_ == 0)
{
lean_ctor_set_tag(v___x_400_, 5);
lean_ctor_set(v___x_400_, 1, v___x_405_);
lean_ctor_set(v___x_400_, 0, v___x_404_);
v___x_407_ = v___x_400_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v___x_404_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v___x_405_);
v___x_407_ = v_reuseFailAlloc_474_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
switch(lean_obj_tag(v_snd_398_))
{
case 0:
{
lean_object* v_v_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_419_; 
v_v_408_ = lean_ctor_get(v_snd_398_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v_snd_398_);
if (v_isSharedCheck_419_ == 0)
{
v___x_410_ = v_snd_398_;
v_isShared_411_ = v_isSharedCheck_419_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_v_408_);
lean_dec(v_snd_398_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_419_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v___x_412_; lean_object* v___x_414_; 
v___x_412_ = l_String_quote(v_v_408_);
if (v_isShared_411_ == 0)
{
lean_ctor_set_tag(v___x_410_, 3);
lean_ctor_set(v___x_410_, 0, v___x_412_);
v___x_414_ = v___x_410_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_412_);
v___x_414_ = v_reuseFailAlloc_418_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
lean_object* v___x_416_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 5);
lean_ctor_set(v___x_395_, 1, v___x_414_);
lean_ctor_set(v___x_395_, 0, v___x_407_);
v___x_416_ = v___x_395_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v___x_414_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
}
}
case 1:
{
uint8_t v_v_420_; 
v_v_420_ = lean_ctor_get_uint8(v_snd_398_, 0);
lean_dec_ref_known(v_snd_398_, 0);
if (v_v_420_ == 0)
{
lean_object* v___x_421_; lean_object* v___x_423_; 
v___x_421_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__1));
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 5);
lean_ctor_set(v___x_395_, 1, v___x_421_);
lean_ctor_set(v___x_395_, 0, v___x_407_);
v___x_423_ = v___x_395_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v___x_421_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
else
{
lean_object* v___x_425_; lean_object* v___x_427_; 
v___x_425_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__3));
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 5);
lean_ctor_set(v___x_395_, 1, v___x_425_);
lean_ctor_set(v___x_395_, 0, v___x_407_);
v___x_427_ = v___x_395_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v___x_425_);
v___x_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
return v___x_427_;
}
}
}
case 2:
{
lean_object* v_v_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_442_; 
v_v_429_ = lean_ctor_get(v_snd_398_, 0);
v_isSharedCheck_442_ = !lean_is_exclusive(v_snd_398_);
if (v_isSharedCheck_442_ == 0)
{
v___x_431_ = v_snd_398_;
v_isShared_432_ = v_isSharedCheck_442_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_v_429_);
lean_dec(v_snd_398_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_442_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_436_; 
v___x_433_ = ((lean_object*)(l_Lean_instToFormatDataValue___lam__0___closed__5));
v___x_434_ = l_Lean_Name_toString(v_v_429_, v___x_402_);
if (v_isShared_432_ == 0)
{
lean_ctor_set_tag(v___x_431_, 3);
lean_ctor_set(v___x_431_, 0, v___x_434_);
v___x_436_ = v___x_431_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v___x_434_);
v___x_436_ = v_reuseFailAlloc_441_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
lean_object* v___x_438_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 5);
lean_ctor_set(v___x_395_, 1, v___x_436_);
lean_ctor_set(v___x_395_, 0, v___x_433_);
v___x_438_ = v___x_395_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v___x_433_);
lean_ctor_set(v_reuseFailAlloc_440_, 1, v___x_436_);
v___x_438_ = v_reuseFailAlloc_440_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
lean_object* v___x_439_; 
v___x_439_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_407_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
return v___x_439_;
}
}
}
}
case 3:
{
lean_object* v_v_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_454_; 
v_v_443_ = lean_ctor_get(v_snd_398_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v_snd_398_);
if (v_isSharedCheck_454_ == 0)
{
v___x_445_ = v_snd_398_;
v_isShared_446_ = v_isSharedCheck_454_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_v_443_);
lean_dec(v_snd_398_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_454_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_447_; lean_object* v___x_449_; 
v___x_447_ = l_Nat_reprFast(v_v_443_);
lean_dec(v_v_443_);
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 0, v___x_447_);
v___x_449_ = v___x_445_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_447_);
v___x_449_ = v_reuseFailAlloc_453_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_451_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 5);
lean_ctor_set(v___x_395_, 1, v___x_449_);
lean_ctor_set(v___x_395_, 0, v___x_407_);
v___x_451_ = v___x_395_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v___x_449_);
v___x_451_ = v_reuseFailAlloc_452_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
return v___x_451_;
}
}
}
}
case 4:
{
lean_object* v_v_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_466_; 
v_v_455_ = lean_ctor_get(v_snd_398_, 0);
v_isSharedCheck_466_ = !lean_is_exclusive(v_snd_398_);
if (v_isSharedCheck_466_ == 0)
{
v___x_457_ = v_snd_398_;
v_isShared_458_ = v_isSharedCheck_466_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_v_455_);
lean_dec(v_snd_398_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_466_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_459_; lean_object* v___x_461_; 
v___x_459_ = l_Int_repr(v_v_455_);
lean_dec(v_v_455_);
if (v_isShared_458_ == 0)
{
lean_ctor_set_tag(v___x_457_, 3);
lean_ctor_set(v___x_457_, 0, v___x_459_);
v___x_461_ = v___x_457_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v___x_459_);
v___x_461_ = v_reuseFailAlloc_465_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
lean_object* v___x_463_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 5);
lean_ctor_set(v___x_395_, 1, v___x_461_);
lean_ctor_set(v___x_395_, 0, v___x_407_);
v___x_463_ = v___x_395_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v___x_461_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
case 5:
{
lean_object* v_v_467_; lean_object* v___x_468_; uint8_t v___x_469_; lean_object* v___x_470_; lean_object* v___x_472_; 
v_v_467_ = lean_ctor_get(v_snd_398_, 0);
lean_inc(v_v_467_);
lean_dec_ref_known(v_snd_398_, 1);
v___x_468_ = lean_box(0);
v___x_469_ = 0;
v___x_470_ = l_Lean_Syntax_formatStx(v_v_467_, v___x_468_, v___x_469_);
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 5);
lean_ctor_set(v___x_395_, 1, v___x_470_);
lean_ctor_set(v___x_395_, 0, v___x_407_);
v___x_472_ = v___x_395_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_473_, 1, v___x_470_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
return v___x_472_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
else
{
lean_object* v___x_391_; 
lean_dec(v_x_390_);
v___x_391_ = lean_box(0);
return v___x_391_;
}
}
}
static lean_object* _init_l_Lean_formatKVMap___closed__4(void){
_start:
{
lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_575_ = ((lean_object*)(l_Lean_formatKVMap___closed__2));
v___x_576_ = lean_string_length(v___x_575_);
return v___x_576_;
}
}
static lean_object* _init_l_Lean_formatKVMap___closed__5(void){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_577_ = lean_obj_once(&l_Lean_formatKVMap___closed__4, &l_Lean_formatKVMap___closed__4_once, _init_l_Lean_formatKVMap___closed__4);
v___x_578_ = lean_nat_to_int(v___x_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_formatKVMap(lean_object* v_m_583_){
_start:
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; uint8_t v___x_592_; lean_object* v___x_593_; 
v___x_584_ = ((lean_object*)(l_Lean_formatKVMap___closed__1));
v___x_585_ = l_Std_Format_joinSep___at___00Lean_formatKVMap_spec__0(v_m_583_, v___x_584_);
v___x_586_ = lean_obj_once(&l_Lean_formatKVMap___closed__5, &l_Lean_formatKVMap___closed__5_once, _init_l_Lean_formatKVMap___closed__5);
v___x_587_ = ((lean_object*)(l_Lean_formatKVMap___closed__6));
v___x_588_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
lean_ctor_set(v___x_588_, 1, v___x_585_);
v___x_589_ = ((lean_object*)(l_Lean_formatKVMap___closed__7));
v___x_590_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_588_);
lean_ctor_set(v___x_590_, 1, v___x_589_);
v___x_591_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_586_);
lean_ctor_set(v___x_591_, 1, v___x_590_);
v___x_592_ = 0;
v___x_593_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_593_, 0, v___x_591_);
lean_ctor_set_uint8(v___x_593_, sizeof(void*)*1, v___x_592_);
return v___x_593_;
}
}
lean_object* runtime_initialize_Lean_Data_Options(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Instances(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Format(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_3484694372____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Std_Format_format_width = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Std_Format_format_width);
lean_dec_ref(res);
res = l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_2495473732____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Std_Format_format_unicode = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Std_Format_format_unicode);
lean_dec_ref(res);
res = l___private_Lean_Data_Format_0__Lean_Std_Format_initFn_00___x40_Lean_Data_Format_1056614795____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Std_Format_format_indent = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Std_Format_format_indent);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Format(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Options(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Instances(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Format(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Format(builtin);
}
#ifdef __cplusplus
}
#endif
