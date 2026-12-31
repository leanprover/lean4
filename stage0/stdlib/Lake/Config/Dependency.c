// Lean compiler output
// Module: Lake.Config.Dependency
// Imports: public import Init.Dynamic public import Init.System.FilePath public import Init.Data.ToString.Name public import Lean.Data.NameMap.Basic public import Lake.Util.Git public import Lake.Util.Version import Init.Data.String.TakeDrop import Init.Data.ToString.Macro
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
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lake_instReprVerRange_repr___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_VerRange_parse(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_none_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_none_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_git_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_git_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_ver_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_ver_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedInputVer_default;
LEAN_EXPORT lean_object* l_Lake_instInhabitedInputVer;
static const lean_string_object l_Lake_instReprInputVer_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lake.InputVer.none"};
static const lean_object* l_Lake_instReprInputVer_repr___closed__0 = (const lean_object*)&l_Lake_instReprInputVer_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprInputVer_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprInputVer_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprInputVer_repr___closed__1 = (const lean_object*)&l_Lake_instReprInputVer_repr___closed__1_value;
static lean_once_cell_t l_Lake_instReprInputVer_repr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprInputVer_repr___closed__2;
static lean_once_cell_t l_Lake_instReprInputVer_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprInputVer_repr___closed__3;
static const lean_string_object l_Lake_instReprInputVer_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lake.InputVer.git"};
static const lean_object* l_Lake_instReprInputVer_repr___closed__4 = (const lean_object*)&l_Lake_instReprInputVer_repr___closed__4_value;
static const lean_ctor_object l_Lake_instReprInputVer_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprInputVer_repr___closed__4_value)}};
static const lean_object* l_Lake_instReprInputVer_repr___closed__5 = (const lean_object*)&l_Lake_instReprInputVer_repr___closed__5_value;
static const lean_ctor_object l_Lake_instReprInputVer_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprInputVer_repr___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprInputVer_repr___closed__6 = (const lean_object*)&l_Lake_instReprInputVer_repr___closed__6_value;
static const lean_string_object l_Lake_instReprInputVer_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lake.InputVer.ver"};
static const lean_object* l_Lake_instReprInputVer_repr___closed__7 = (const lean_object*)&l_Lake_instReprInputVer_repr___closed__7_value;
static const lean_ctor_object l_Lake_instReprInputVer_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprInputVer_repr___closed__7_value)}};
static const lean_object* l_Lake_instReprInputVer_repr___closed__8 = (const lean_object*)&l_Lake_instReprInputVer_repr___closed__8_value;
static const lean_ctor_object l_Lake_instReprInputVer_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprInputVer_repr___closed__8_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprInputVer_repr___closed__9 = (const lean_object*)&l_Lake_instReprInputVer_repr___closed__9_value;
LEAN_EXPORT lean_object* l_Lake_instReprInputVer_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprInputVer_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprInputVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprInputVer_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprInputVer___closed__0 = (const lean_object*)&l_Lake_instReprInputVer___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprInputVer = (const lean_object*)&l_Lake_instReprInputVer___closed__0_value;
static const lean_string_object l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "git#"};
static const lean_object* l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg___closed__0 = (const lean_object*)&l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_InputVer_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_parse___boxed(lean_object*);
static const lean_closure_object l___private_Lake_Config_Dependency_0__Lake_InputVer_instDecodeVersion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_InputVer_parse___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Config_Dependency_0__Lake_InputVer_instDecodeVersion___closed__0 = (const lean_object*)&l___private_Lake_Config_Dependency_0__Lake_InputVer_instDecodeVersion___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Config_Dependency_0__Lake_InputVer_instDecodeVersion = (const lean_object*)&l___private_Lake_Config_Dependency_0__Lake_InputVer_instDecodeVersion___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_InputVer_toString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_path_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_path_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_git_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_DependencySrc_git_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_instInhabitedDependencySrc_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_instInhabitedDependencySrc_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedDependencySrc_default___closed__0_value;
static const lean_ctor_object l_Lake_instInhabitedDependencySrc_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instInhabitedDependencySrc_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_instInhabitedDependencySrc_default___closed__1 = (const lean_object*)&l_Lake_instInhabitedDependencySrc_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedDependencySrc_default = (const lean_object*)&l_Lake_instInhabitedDependencySrc_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedDependencySrc = (const lean_object*)&l_Lake_instInhabitedDependencySrc_default___closed__1_value;
static const lean_string_object l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "FilePath.mk "};
static const lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__0 = (const lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__1 = (const lean_object*)&l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_instReprDependencySrc_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lake.DependencySrc.path"};
static const lean_object* l_Lake_instReprDependencySrc_repr___closed__0 = (const lean_object*)&l_Lake_instReprDependencySrc_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprDependencySrc_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprDependencySrc_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprDependencySrc_repr___closed__1 = (const lean_object*)&l_Lake_instReprDependencySrc_repr___closed__1_value;
static const lean_ctor_object l_Lake_instReprDependencySrc_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprDependencySrc_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprDependencySrc_repr___closed__2 = (const lean_object*)&l_Lake_instReprDependencySrc_repr___closed__2_value;
static const lean_string_object l_Lake_instReprDependencySrc_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lake.DependencySrc.git"};
static const lean_object* l_Lake_instReprDependencySrc_repr___closed__3 = (const lean_object*)&l_Lake_instReprDependencySrc_repr___closed__3_value;
static const lean_ctor_object l_Lake_instReprDependencySrc_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprDependencySrc_repr___closed__3_value)}};
static const lean_object* l_Lake_instReprDependencySrc_repr___closed__4 = (const lean_object*)&l_Lake_instReprDependencySrc_repr___closed__4_value;
static const lean_ctor_object l_Lake_instReprDependencySrc_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprDependencySrc_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprDependencySrc_repr___closed__5 = (const lean_object*)&l_Lake_instReprDependencySrc_repr___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_instReprDependencySrc_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprDependencySrc_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprDependencySrc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprDependencySrc_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprDependencySrc___closed__0 = (const lean_object*)&l_Lake_instReprDependencySrc___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprDependencySrc = (const lean_object*)&l_Lake_instReprDependencySrc___closed__0_value;
static const lean_ctor_object l_Lake_instInhabitedDependency_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instInhabitedDependencySrc_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instInhabitedDependency_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedDependency_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedDependency_default = (const lean_object*)&l_Lake_instInhabitedDependency_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedDependency = (const lean_object*)&l_Lake_instInhabitedDependency_default___closed__0_value;
static const lean_string_object l_Lake_instImpl___closed__0_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l_Lake_instImpl___closed__0_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20_ = (const lean_object*)&l_Lake_instImpl___closed__0_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value;
static const lean_string_object l_Lake_instImpl___closed__1_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Dependency"};
static const lean_object* l_Lake_instImpl___closed__1_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20_ = (const lean_object*)&l_Lake_instImpl___closed__1_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value;
static const lean_ctor_object l_Lake_instImpl___closed__2_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instImpl___closed__0_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_instImpl___closed__2_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_instImpl___closed__2_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value_aux_0),((lean_object*)&l_Lake_instImpl___closed__1_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value),LEAN_SCALAR_PTR_LITERAL(248, 114, 43, 207, 103, 109, 40, 59)}};
static const lean_object* l_Lake_instImpl___closed__2_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20_ = (const lean_object*)&l_Lake_instImpl___closed__2_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value;
LEAN_EXPORT const lean_object* l_Lake_instImpl_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20_ = (const lean_object*)&l_Lake_instImpl___closed__2_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value;
LEAN_EXPORT const lean_object* l_Lake_instTypeNameDependency = (const lean_object*)&l_Lake_instImpl___closed__2_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20__value;
LEAN_EXPORT lean_object* l_Lake_Dependency_dirName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Dependency_prettyName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Dependency_reservoirName(lean_object*);
static const lean_string_object l_Lake_Dependency_fullName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Lake_Dependency_fullName___closed__0 = (const lean_object*)&l_Lake_Dependency_fullName___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Dependency_fullName(lean_object*);
static const lean_string_object l_Lake_Dependency_resolverDescr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l_Lake_Dependency_resolverDescr___closed__0 = (const lean_object*)&l_Lake_Dependency_resolverDescr___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Dependency_resolverDescr(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lake_InputVer_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 0)
{
return v_k_6_;
}
else
{
lean_object* v_rev_7_; lean_object* v___x_8_; 
v_rev_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_rev_7_);
lean_dec(v_t_5_);
v___x_8_ = lean_apply_1(v_k_6_, v_rev_7_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lake_InputVer_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lake_InputVer_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_none_elim___redArg(lean_object* v_t_21_, lean_object* v_none_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lake_InputVer_ctorElim___redArg(v_t_21_, v_none_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_none_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_none_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lake_InputVer_ctorElim___redArg(v_t_25_, v_none_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_git_elim___redArg(lean_object* v_t_29_, lean_object* v_git_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lake_InputVer_ctorElim___redArg(v_t_29_, v_git_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_git_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_git_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lake_InputVer_ctorElim___redArg(v_t_33_, v_git_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_ver_elim___redArg(lean_object* v_t_37_, lean_object* v_ver_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lake_InputVer_ctorElim___redArg(v_t_37_, v_ver_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_ver_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_ver_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lake_InputVer_ctorElim___redArg(v_t_41_, v_ver_43_);
return v___x_44_;
}
}
static lean_object* _init_l_Lake_instInhabitedInputVer_default(void){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = lean_box(0);
return v___x_45_;
}
}
static lean_object* _init_l_Lake_instInhabitedInputVer(void){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lean_box(0);
return v___x_46_;
}
}
static lean_object* _init_l_Lake_instReprInputVer_repr___closed__2(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = lean_unsigned_to_nat(2u);
v___x_51_ = lean_nat_to_int(v___x_50_);
return v___x_51_;
}
}
static lean_object* _init_l_Lake_instReprInputVer_repr___closed__3(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_unsigned_to_nat(1u);
v___x_53_ = lean_nat_to_int(v___x_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprInputVer_repr(lean_object* v_x_66_, lean_object* v_prec_67_){
_start:
{
lean_object* v___y_69_; 
switch(lean_obj_tag(v_x_66_))
{
case 0:
{
lean_object* v___x_75_; uint8_t v___x_76_; 
v___x_75_ = lean_unsigned_to_nat(1024u);
v___x_76_ = lean_nat_dec_le(v___x_75_, v_prec_67_);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; 
v___x_77_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__2, &l_Lake_instReprInputVer_repr___closed__2_once, _init_l_Lake_instReprInputVer_repr___closed__2);
v___y_69_ = v___x_77_;
goto v___jp_68_;
}
else
{
lean_object* v___x_78_; 
v___x_78_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__3, &l_Lake_instReprInputVer_repr___closed__3_once, _init_l_Lake_instReprInputVer_repr___closed__3);
v___y_69_ = v___x_78_;
goto v___jp_68_;
}
}
case 1:
{
lean_object* v_rev_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_99_; 
v_rev_79_ = lean_ctor_get(v_x_66_, 0);
v_isSharedCheck_99_ = !lean_is_exclusive(v_x_66_);
if (v_isSharedCheck_99_ == 0)
{
v___x_81_ = v_x_66_;
v_isShared_82_ = v_isSharedCheck_99_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_rev_79_);
lean_dec(v_x_66_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_99_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v___y_84_; lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(1024u);
v___x_96_ = lean_nat_dec_le(v___x_95_, v_prec_67_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; 
v___x_97_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__2, &l_Lake_instReprInputVer_repr___closed__2_once, _init_l_Lake_instReprInputVer_repr___closed__2);
v___y_84_ = v___x_97_;
goto v___jp_83_;
}
else
{
lean_object* v___x_98_; 
v___x_98_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__3, &l_Lake_instReprInputVer_repr___closed__3_once, _init_l_Lake_instReprInputVer_repr___closed__3);
v___y_84_ = v___x_98_;
goto v___jp_83_;
}
v___jp_83_:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_88_; 
v___x_85_ = ((lean_object*)(l_Lake_instReprInputVer_repr___closed__6));
v___x_86_ = l_String_quote(v_rev_79_);
if (v_isShared_82_ == 0)
{
lean_ctor_set_tag(v___x_81_, 3);
lean_ctor_set(v___x_81_, 0, v___x_86_);
v___x_88_ = v___x_81_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v___x_86_);
v___x_88_ = v_reuseFailAlloc_94_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_89_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_89_, 0, v___x_85_);
lean_ctor_set(v___x_89_, 1, v___x_88_);
lean_inc(v___y_84_);
v___x_90_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_90_, 0, v___y_84_);
lean_ctor_set(v___x_90_, 1, v___x_89_);
v___x_91_ = 0;
v___x_92_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_92_, 0, v___x_90_);
lean_ctor_set_uint8(v___x_92_, sizeof(void*)*1, v___x_91_);
v___x_93_ = l_Repr_addAppParen(v___x_92_, v_prec_67_);
return v___x_93_;
}
}
}
}
case 2:
{
lean_object* v_ver_100_; lean_object* v___y_102_; lean_object* v___x_110_; uint8_t v___x_111_; 
v_ver_100_ = lean_ctor_get(v_x_66_, 0);
lean_inc_ref(v_ver_100_);
lean_dec_ref_known(v_x_66_, 1);
v___x_110_ = lean_unsigned_to_nat(1024u);
v___x_111_ = lean_nat_dec_le(v___x_110_, v_prec_67_);
if (v___x_111_ == 0)
{
lean_object* v___x_112_; 
v___x_112_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__2, &l_Lake_instReprInputVer_repr___closed__2_once, _init_l_Lake_instReprInputVer_repr___closed__2);
v___y_102_ = v___x_112_;
goto v___jp_101_;
}
else
{
lean_object* v___x_113_; 
v___x_113_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__3, &l_Lake_instReprInputVer_repr___closed__3_once, _init_l_Lake_instReprInputVer_repr___closed__3);
v___y_102_ = v___x_113_;
goto v___jp_101_;
}
v___jp_101_:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_103_ = ((lean_object*)(l_Lake_instReprInputVer_repr___closed__9));
v___x_104_ = l_Lake_instReprVerRange_repr___redArg(v_ver_100_);
v___x_105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_103_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
lean_inc(v___y_102_);
v___x_106_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_106_, 0, v___y_102_);
lean_ctor_set(v___x_106_, 1, v___x_105_);
v___x_107_ = 0;
v___x_108_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_108_, 0, v___x_106_);
lean_ctor_set_uint8(v___x_108_, sizeof(void*)*1, v___x_107_);
v___x_109_ = l_Repr_addAppParen(v___x_108_, v_prec_67_);
return v___x_109_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_68_:
{
lean_object* v___x_70_; lean_object* v___x_71_; uint8_t v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_70_ = ((lean_object*)(l_Lake_instReprInputVer_repr___closed__1));
lean_inc(v___y_69_);
v___x_71_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_71_, 0, v___y_69_);
lean_ctor_set(v___x_71_, 1, v___x_70_);
v___x_72_ = 0;
v___x_73_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_73_, 0, v___x_71_);
lean_ctor_set_uint8(v___x_73_, sizeof(void*)*1, v___x_72_);
v___x_74_ = l_Repr_addAppParen(v___x_73_, v_prec_67_);
return v___x_74_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprInputVer_repr___boxed(lean_object* v_x_114_, lean_object* v_prec_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Lake_instReprInputVer_repr(v_x_114_, v_prec_115_);
lean_dec(v_prec_115_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg(lean_object* v_s_120_){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_121_ = lean_string_utf8_byte_size(v_s_120_);
v___x_122_ = lean_unsigned_to_nat(4u);
v___x_123_ = lean_nat_dec_le(v___x_122_, v___x_121_);
if (v___x_123_ == 0)
{
lean_object* v___x_124_; 
lean_dec_ref(v_s_120_);
v___x_124_ = lean_box(0);
return v___x_124_;
}
else
{
lean_object* v___x_125_; lean_object* v___x_126_; uint8_t v___x_127_; 
v___x_125_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg___closed__0));
v___x_126_ = lean_unsigned_to_nat(0u);
v___x_127_ = lean_string_memcmp(v_s_120_, v___x_125_, v___x_126_, v___x_126_, v___x_122_);
if (v___x_127_ == 0)
{
lean_object* v___x_128_; 
lean_dec_ref(v_s_120_);
v___x_128_ = lean_box(0);
return v___x_128_;
}
else
{
lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
lean_inc_ref(v_s_120_);
v___x_129_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_129_, 0, v_s_120_);
lean_ctor_set(v___x_129_, 1, v___x_126_);
lean_ctor_set(v___x_129_, 2, v___x_121_);
v___x_130_ = l_String_Slice_pos_x21(v___x_129_, v___x_122_);
lean_dec_ref_known(v___x_129_, 3);
v___x_131_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_131_, 0, v_s_120_);
lean_ctor_set(v___x_131_, 1, v___x_130_);
lean_ctor_set(v___x_131_, 2, v___x_121_);
v___x_132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_132_, 0, v___x_131_);
return v___x_132_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0(lean_object* v_s_133_, lean_object* v_pat_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg(v_s_133_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___boxed(lean_object* v_s_136_, lean_object* v_pat_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0(v_s_136_, v_pat_137_);
lean_dec_ref(v_pat_137_);
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_InputVer_parse(lean_object* v_ver_139_){
_start:
{
lean_object* v___x_140_; 
lean_inc_ref(v_ver_139_);
v___x_140_ = l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg(v_ver_139_);
if (lean_obj_tag(v___x_140_) == 1)
{
lean_object* v_val_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_150_; 
lean_dec_ref(v_ver_139_);
v_val_141_ = lean_ctor_get(v___x_140_, 0);
v_isSharedCheck_150_ = !lean_is_exclusive(v___x_140_);
if (v_isSharedCheck_150_ == 0)
{
v___x_143_ = v___x_140_;
v_isShared_144_ = v_isSharedCheck_150_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_val_141_);
lean_dec(v___x_140_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_150_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_145_; lean_object* v___x_147_; 
v___x_145_ = l_String_Slice_toString(v_val_141_);
lean_dec(v_val_141_);
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 0, v___x_145_);
v___x_147_ = v___x_143_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v___x_145_);
v___x_147_ = v_reuseFailAlloc_149_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
uint8_t v_tag_148_; 
v_tag_148_ = 1;
struct lean_results_1 _res = {v___x_147_, v_tag_148_};
return _res;
}
}
}
else
{
lean_object* v___y_151_; uint8_t v___y_152_; 
lean_dec(v___x_140_);
{
struct lean_results_1 _res = l_Lake_VerRange_parse(v_ver_139_);
v___y_151_ = _res.v0;
v___y_152_ = _res.v1;
}
if (v___y_152_ == 0)
{
uint8_t v_tag_153_; 
v_tag_153_ = 0;
struct lean_results_1 _res = {v___y_151_, v_tag_153_};
return _res;
}
else
{
lean_object* v___x_154_; uint8_t v_tag_155_; 
v___x_154_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_154_, 0, v___y_151_);
v_tag_155_ = 1;
struct lean_results_1 _res = {v___x_154_, v_tag_155_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_parse___boxed(lean_object* v_ver_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l_Lake_InputVer_parse(v_ver_156_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Lake_InputVer_toString_x3f(lean_object* v_self_160_){
_start:
{
switch(lean_obj_tag(v_self_160_))
{
case 0:
{
lean_object* v___x_161_; 
v___x_161_ = lean_box(0);
return v___x_161_;
}
case 1:
{
lean_object* v_rev_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_171_; 
v_rev_162_ = lean_ctor_get(v_self_160_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v_self_160_);
if (v_isSharedCheck_171_ == 0)
{
v___x_164_ = v_self_160_;
v_isShared_165_ = v_isSharedCheck_171_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_rev_162_);
lean_dec(v_self_160_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_171_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_169_; 
v___x_166_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00Lake_InputVer_parse_spec__0___redArg___closed__0));
v___x_167_ = lean_string_append(v___x_166_, v_rev_162_);
lean_dec_ref(v_rev_162_);
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 0, v___x_167_);
v___x_169_ = v___x_164_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_167_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
case 2:
{
lean_object* v_ver_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_180_; 
v_ver_172_ = lean_ctor_get(v_self_160_, 0);
v_isSharedCheck_180_ = !lean_is_exclusive(v_self_160_);
if (v_isSharedCheck_180_ == 0)
{
v___x_174_ = v_self_160_;
v_isShared_175_ = v_isSharedCheck_180_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_ver_172_);
lean_dec(v_self_160_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_180_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v_toString_176_; lean_object* v___x_178_; 
v_toString_176_ = lean_ctor_get(v_ver_172_, 0);
lean_inc_ref(v_toString_176_);
lean_dec_ref(v_ver_172_);
if (v_isShared_175_ == 0)
{
lean_ctor_set_tag(v___x_174_, 1);
lean_ctor_set(v___x_174_, 0, v_toString_176_);
v___x_178_ = v___x_174_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_toString_176_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorIdx___impl(lean_object* v_x_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = lean_obj_tag_nat(v_x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorIdx___impl___boxed(lean_object* v_x_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lake_DependencySrc_ctorIdx___impl(v_x_183_);
lean_dec_ref(v_x_183_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorElim___redArg(lean_object* v_t_185_, lean_object* v_k_186_){
_start:
{
if (lean_ptr_tag(v_t_185_) == 0)
{
lean_object* v_dir_187_; uint8_t v_copy_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v_dir_187_ = lean_ctor_get(v_t_185_, 0);
lean_inc_ref(v_dir_187_);
v_copy_188_ = lean_ctor_get_uint8(v_t_185_, sizeof(void*)*1);
lean_dec_ref_known(v_t_185_, 1);
v___x_189_ = lean_box(v_copy_188_);
v___x_190_ = lean_apply_2(v_k_186_, v_dir_187_, v___x_189_);
return v___x_190_;
}
else
{
lean_object* v_url_191_; lean_object* v_rev_192_; lean_object* v_subDir_193_; lean_object* v___x_194_; 
v_url_191_ = lean_ctor_get(v_t_185_, 0);
lean_inc_ref(v_url_191_);
v_rev_192_ = lean_ctor_get(v_t_185_, 1);
lean_inc(v_rev_192_);
v_subDir_193_ = lean_ctor_get(v_t_185_, 2);
lean_inc(v_subDir_193_);
lean_dec_ref_known(v_t_185_, 3);
v___x_194_ = lean_apply_3(v_k_186_, v_url_191_, v_rev_192_, v_subDir_193_);
return v___x_194_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorElim(lean_object* v_motive_195_, lean_object* v_ctorIdx_196_, lean_object* v_t_197_, lean_object* v_h_198_, lean_object* v_k_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_Lake_DependencySrc_ctorElim___redArg(v_t_197_, v_k_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_ctorElim___boxed(lean_object* v_motive_201_, lean_object* v_ctorIdx_202_, lean_object* v_t_203_, lean_object* v_h_204_, lean_object* v_k_205_){
_start:
{
lean_object* v_res_206_; 
v_res_206_ = l_Lake_DependencySrc_ctorElim(v_motive_201_, v_ctorIdx_202_, v_t_203_, v_h_204_, v_k_205_);
lean_dec(v_ctorIdx_202_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_path_elim___redArg(lean_object* v_t_207_, lean_object* v_path_208_){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = l_Lake_DependencySrc_ctorElim___redArg(v_t_207_, v_path_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_path_elim(lean_object* v_motive_210_, lean_object* v_t_211_, lean_object* v_h_212_, lean_object* v_path_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Lake_DependencySrc_ctorElim___redArg(v_t_211_, v_path_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_git_elim___redArg(lean_object* v_t_215_, lean_object* v_git_216_){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = l_Lake_DependencySrc_ctorElim___redArg(v_t_215_, v_git_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Lake_DependencySrc_git_elim(lean_object* v_motive_218_, lean_object* v_t_219_, lean_object* v_h_220_, lean_object* v_git_221_){
_start:
{
lean_object* v___x_222_; 
v___x_222_ = l_Lake_DependencySrc_ctorElim___redArg(v_t_219_, v_git_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0(lean_object* v_x_235_, lean_object* v_x_236_){
_start:
{
if (!lean_is_scalar(v_x_235_))
{
lean_object* v_val_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_249_; 
v_val_238_ = lean_ctor_get(v_x_235_, 0);
v_isSharedCheck_249_ = !lean_is_exclusive(v_x_235_);
if (v_isSharedCheck_249_ == 0)
{
v___x_240_ = v_x_235_;
v_isShared_241_ = v_isSharedCheck_249_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_val_238_);
lean_dec(v_x_235_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_249_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_242_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__3));
v___x_243_ = l_String_quote(v_val_238_);
if (v_isShared_241_ == 0)
{
lean_ctor_set_tag(v___x_240_, 3);
lean_ctor_set(v___x_240_, 0, v___x_243_);
v___x_245_ = v___x_240_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_243_);
v___x_245_ = v_reuseFailAlloc_248_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_246_, 0, v___x_242_);
lean_ctor_set(v___x_246_, 1, v___x_245_);
v___x_247_ = l_Repr_addAppParen(v___x_246_, v_x_236_);
return v___x_247_;
}
}
}
else
{
lean_object* v___x_237_; 
v___x_237_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__1));
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___boxed(lean_object* v_x_250_, lean_object* v_x_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0(v_x_250_, v_x_251_);
lean_dec(v_x_251_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1(lean_object* v_x_256_, lean_object* v_x_257_){
_start:
{
if (!lean_is_scalar(v_x_256_))
{
lean_object* v_val_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_274_; 
v_val_259_ = lean_ctor_get(v_x_256_, 0);
v_isSharedCheck_274_ = !lean_is_exclusive(v_x_256_);
if (v_isSharedCheck_274_ == 0)
{
v___x_261_ = v_x_256_;
v_isShared_262_ = v_isSharedCheck_274_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_val_259_);
lean_dec(v_x_256_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_274_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_268_; 
v___x_263_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__3));
v___x_264_ = lean_unsigned_to_nat(1024u);
v___x_265_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__1));
v___x_266_ = l_String_quote(v_val_259_);
if (v_isShared_262_ == 0)
{
lean_ctor_set_tag(v___x_261_, 3);
lean_ctor_set(v___x_261_, 0, v___x_266_);
v___x_268_ = v___x_261_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v___x_266_);
v___x_268_ = v_reuseFailAlloc_273_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_269_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_265_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___x_270_ = l_Repr_addAppParen(v___x_269_, v___x_264_);
v___x_271_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_271_, 0, v___x_263_);
lean_ctor_set(v___x_271_, 1, v___x_270_);
v___x_272_ = l_Repr_addAppParen(v___x_271_, v_x_257_);
return v___x_272_;
}
}
}
else
{
lean_object* v___x_258_; 
v___x_258_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0___closed__1));
return v___x_258_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___boxed(lean_object* v_x_275_, lean_object* v_x_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1(v_x_275_, v_x_276_);
lean_dec(v_x_276_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprDependencySrc_repr(lean_object* v_x_290_, lean_object* v_prec_291_){
_start:
{
if (lean_ptr_tag(v_x_290_) == 0)
{
lean_object* v_dir_292_; uint8_t v_copy_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_321_; 
v_dir_292_ = lean_ctor_get(v_x_290_, 0);
v_copy_293_ = lean_ctor_get_uint8(v_x_290_, sizeof(void*)*1);
v_isSharedCheck_321_ = !lean_is_exclusive(v_x_290_);
if (v_isSharedCheck_321_ == 0)
{
v___x_295_ = v_x_290_;
v_isShared_296_ = v_isSharedCheck_321_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_dir_292_);
lean_dec(v_x_290_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_321_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___y_298_; lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = lean_unsigned_to_nat(1024u);
v___x_318_ = lean_nat_dec_le(v___x_317_, v_prec_291_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; 
v___x_319_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__2, &l_Lake_instReprInputVer_repr___closed__2_once, _init_l_Lake_instReprInputVer_repr___closed__2);
v___y_298_ = v___x_319_;
goto v___jp_297_;
}
else
{
lean_object* v___x_320_; 
v___x_320_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__3, &l_Lake_instReprInputVer_repr___closed__3_once, _init_l_Lake_instReprInputVer_repr___closed__3);
v___y_298_ = v___x_320_;
goto v___jp_297_;
}
v___jp_297_:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; lean_object* v___x_314_; 
v___x_299_ = lean_box(1);
v___x_300_ = ((lean_object*)(l_Lake_instReprDependencySrc_repr___closed__2));
v___x_301_ = lean_unsigned_to_nat(1024u);
v___x_302_ = ((lean_object*)(l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1___closed__1));
v___x_303_ = l_String_quote(v_dir_292_);
v___x_304_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
v___x_305_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_302_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
v___x_306_ = l_Repr_addAppParen(v___x_305_, v___x_301_);
v___x_307_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_307_, 0, v___x_300_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
v___x_308_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_308_, 0, v___x_307_);
lean_ctor_set(v___x_308_, 1, v___x_299_);
v___x_309_ = l_Bool_repr___redArg(v_copy_293_);
v___x_310_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_310_, 0, v___x_308_);
lean_ctor_set(v___x_310_, 1, v___x_309_);
lean_inc(v___y_298_);
v___x_311_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_311_, 0, v___y_298_);
lean_ctor_set(v___x_311_, 1, v___x_310_);
v___x_312_ = 0;
if (v_isShared_296_ == 0)
{
lean_ctor_set_tag(v___x_295_, 6);
lean_ctor_set(v___x_295_, 0, v___x_311_);
v___x_314_ = v___x_295_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_311_);
v___x_314_ = v_reuseFailAlloc_316_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
lean_object* v___x_315_; 
lean_ctor_set_uint8(v___x_314_, sizeof(void*)*1, v___x_312_);
v___x_315_ = l_Repr_addAppParen(v___x_314_, v_prec_291_);
return v___x_315_;
}
}
}
}
else
{
lean_object* v_url_322_; lean_object* v_rev_323_; lean_object* v_subDir_324_; lean_object* v___y_326_; lean_object* v___x_343_; uint8_t v___x_344_; 
v_url_322_ = lean_ctor_get(v_x_290_, 0);
lean_inc_ref(v_url_322_);
v_rev_323_ = lean_ctor_get(v_x_290_, 1);
lean_inc(v_rev_323_);
v_subDir_324_ = lean_ctor_get(v_x_290_, 2);
lean_inc(v_subDir_324_);
lean_dec_ref_known(v_x_290_, 3);
v___x_343_ = lean_unsigned_to_nat(1024u);
v___x_344_ = lean_nat_dec_le(v___x_343_, v_prec_291_);
if (v___x_344_ == 0)
{
lean_object* v___x_345_; 
v___x_345_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__2, &l_Lake_instReprInputVer_repr___closed__2_once, _init_l_Lake_instReprInputVer_repr___closed__2);
v___y_326_ = v___x_345_;
goto v___jp_325_;
}
else
{
lean_object* v___x_346_; 
v___x_346_ = lean_obj_once(&l_Lake_instReprInputVer_repr___closed__3, &l_Lake_instReprInputVer_repr___closed__3_once, _init_l_Lake_instReprInputVer_repr___closed__3);
v___y_326_ = v___x_346_;
goto v___jp_325_;
}
v___jp_325_:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; uint8_t v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_327_ = lean_box(1);
v___x_328_ = ((lean_object*)(l_Lake_instReprDependencySrc_repr___closed__5));
v___x_329_ = l_String_quote(v_url_322_);
v___x_330_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
v___x_331_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_331_, 0, v___x_328_);
lean_ctor_set(v___x_331_, 1, v___x_330_);
v___x_332_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
lean_ctor_set(v___x_332_, 1, v___x_327_);
v___x_333_ = lean_unsigned_to_nat(1024u);
v___x_334_ = l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__0(v_rev_323_, v___x_333_);
v___x_335_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_332_);
lean_ctor_set(v___x_335_, 1, v___x_334_);
v___x_336_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
lean_ctor_set(v___x_336_, 1, v___x_327_);
v___x_337_ = l_Option_repr___at___00Lake_instReprDependencySrc_repr_spec__1(v_subDir_324_, v___x_333_);
v___x_338_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_338_, 0, v___x_336_);
lean_ctor_set(v___x_338_, 1, v___x_337_);
lean_inc(v___y_326_);
v___x_339_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_339_, 0, v___y_326_);
lean_ctor_set(v___x_339_, 1, v___x_338_);
v___x_340_ = 0;
v___x_341_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_341_, 0, v___x_339_);
lean_ctor_set_uint8(v___x_341_, sizeof(void*)*1, v___x_340_);
v___x_342_ = l_Repr_addAppParen(v___x_341_, v_prec_291_);
return v___x_342_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprDependencySrc_repr___boxed(lean_object* v_x_347_, lean_object* v_prec_348_){
_start:
{
lean_object* v_res_349_; 
v_res_349_ = l_Lake_instReprDependencySrc_repr(v_x_347_, v_prec_348_);
lean_dec(v_prec_348_);
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l_Lake_Dependency_dirName(lean_object* v_dep_367_){
_start:
{
lean_object* v_name_368_; uint8_t v___x_369_; lean_object* v___x_370_; 
v_name_368_ = lean_ctor_get(v_dep_367_, 0);
lean_inc(v_name_368_);
lean_dec_ref(v_dep_367_);
v___x_369_ = 0;
v___x_370_ = l_Lean_Name_toString(v_name_368_, v___x_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l_Lake_Dependency_prettyName(lean_object* v_dep_371_){
_start:
{
lean_object* v_name_372_; uint8_t v___x_373_; lean_object* v___x_374_; 
v_name_372_ = lean_ctor_get(v_dep_371_, 0);
lean_inc(v_name_372_);
lean_dec_ref(v_dep_371_);
v___x_373_ = 0;
v___x_374_ = l_Lean_Name_toString(v_name_372_, v___x_373_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l_Lake_Dependency_reservoirName(lean_object* v_dep_375_){
_start:
{
lean_object* v_name_376_; uint8_t v___x_377_; lean_object* v___x_378_; 
v_name_376_ = lean_ctor_get(v_dep_375_, 0);
lean_inc(v_name_376_);
lean_dec_ref(v_dep_375_);
v___x_377_ = 0;
v___x_378_ = l_Lean_Name_toString(v_name_376_, v___x_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Lake_Dependency_fullName(lean_object* v_dep_380_){
_start:
{
lean_object* v_name_381_; lean_object* v_scope_382_; lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v_name_381_ = lean_ctor_get(v_dep_380_, 0);
lean_inc(v_name_381_);
v_scope_382_ = lean_ctor_get(v_dep_380_, 1);
lean_inc_ref(v_scope_382_);
lean_dec_ref(v_dep_380_);
v___x_383_ = ((lean_object*)(l_Lake_Dependency_fullName___closed__0));
v___x_384_ = lean_string_append(v_scope_382_, v___x_383_);
v___x_385_ = 0;
v___x_386_ = l_Lean_Name_toString(v_name_381_, v___x_385_);
v___x_387_ = lean_string_append(v___x_384_, v___x_386_);
lean_dec_ref(v___x_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Lake_Dependency_resolverDescr(lean_object* v_dep_389_){
_start:
{
lean_object* v_name_390_; lean_object* v_scope_391_; lean_object* v_version_392_; lean_object* v___y_394_; uint8_t v___x_401_; lean_object* v_name_402_; lean_object* v___x_403_; 
v_name_390_ = lean_ctor_get(v_dep_389_, 0);
lean_inc(v_name_390_);
v_scope_391_ = lean_ctor_get(v_dep_389_, 1);
lean_inc_ref(v_scope_391_);
v_version_392_ = lean_ctor_get(v_dep_389_, 2);
lean_inc(v_version_392_);
lean_dec_ref(v_dep_389_);
v___x_401_ = 0;
v_name_402_ = l_Lean_Name_toString(v_name_390_, v___x_401_);
v___x_403_ = l_Lake_InputVer_toString_x3f(v_version_392_);
if (!lean_is_scalar(v___x_403_))
{
lean_object* v_val_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v_val_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_val_404_);
lean_dec_ref_known(v___x_403_, 1);
v___x_405_ = ((lean_object*)(l_Lake_Dependency_resolverDescr___closed__0));
v___x_406_ = lean_string_append(v_name_402_, v___x_405_);
v___x_407_ = lean_string_append(v___x_406_, v_val_404_);
lean_dec(v_val_404_);
v___y_394_ = v___x_407_;
goto v___jp_393_;
}
else
{
v___y_394_ = v_name_402_;
goto v___jp_393_;
}
v___jp_393_:
{
lean_object* v___x_395_; lean_object* v___x_396_; uint8_t v___x_397_; 
v___x_395_ = lean_string_utf8_byte_size(v_scope_391_);
v___x_396_ = lean_unsigned_to_nat(0u);
v___x_397_ = lean_nat_dec_eq(v___x_395_, v___x_396_);
if (v___x_397_ == 0)
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = ((lean_object*)(l_Lake_Dependency_fullName___closed__0));
v___x_399_ = lean_string_append(v_scope_391_, v___x_398_);
v___x_400_ = lean_string_append(v___x_399_, v___y_394_);
lean_dec_ref(v___y_394_);
return v___x_400_;
}
else
{
lean_dec_ref(v_scope_391_);
return v___y_394_;
}
}
}
}
lean_object* runtime_initialize_Init_Dynamic(uint8_t builtin);
lean_object* runtime_initialize_Init_System_FilePath(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Name(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_NameMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Git(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Version(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Config_Dependency(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init_Dynamic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_NameMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_instInhabitedInputVer_default = _init_l_Lake_instInhabitedInputVer_default();
lean_mark_persistent(l_Lake_instInhabitedInputVer_default);
l_Lake_instInhabitedInputVer = _init_l_Lake_instInhabitedInputVer();
lean_mark_persistent(l_Lake_instInhabitedInputVer);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Config_Dependency(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Dynamic(uint8_t builtin);
lean_object* initialize_Init_System_FilePath(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Name(uint8_t builtin);
lean_object* initialize_Lean_Data_NameMap_Basic(uint8_t builtin);
lean_object* initialize_Lake_Util_Git(uint8_t builtin);
lean_object* initialize_Lake_Util_Version(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Config_Dependency(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Dynamic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_NameMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Dependency(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Config_Dependency(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Config_Dependency(builtin);
}
#ifdef __cplusplus
}
#endif
