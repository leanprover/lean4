// Lean compiler output
// Module: Lean.Elab.Attributes
// Imports: public import Lean.Elab.Util public import Lean.Compiler.InitAttr import Lean.Parser.Term public import Init.Data.Format.Macro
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
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Array_filterMapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Macro_getCurrNamespace(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Elab_liftMacroM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_getAttributeImpl(lean_object*, lean_object*);
extern lean_object* l_Lean_regularInitAttr;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_recordExtraModUseFromDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_header(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_expandMacros(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_withoutExporting___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Elab_logException___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Syntax_getSepArgs(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
static const lean_array_object l_Lean_Elab_instInhabitedAttribute_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_instInhabitedAttribute_default___closed__0 = (const lean_object*)&l_Lean_Elab_instInhabitedAttribute_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_instInhabitedAttribute_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_instInhabitedAttribute_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_instInhabitedAttribute_default___closed__1 = (const lean_object*)&l_Lean_Elab_instInhabitedAttribute_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedAttribute_default = (const lean_object*)&l_Lean_Elab_instInhabitedAttribute_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedAttribute = (const lean_object*)&l_Lean_Elab_instInhabitedAttribute_default___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Attribute_anySelfOrForwarded(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Attribute_anySelfOrForwarded_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Attribute_anySelfOrForwarded_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Attribute_anySelfOrForwarded___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Attribute_marksDeprecated___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "deprecated"};
static const lean_object* l_Lean_Elab_Attribute_marksDeprecated___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Attribute_marksDeprecated___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Attribute_marksDeprecated___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Attribute_marksDeprecated___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 182, 79, 155, 204, 118, 39, 140)}};
static const lean_object* l_Lean_Elab_Attribute_marksDeprecated___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Attribute_marksDeprecated___lam__0___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Attribute_marksDeprecated___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Attribute_marksDeprecated___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Elab_Attribute_marksDeprecated___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Attribute_marksDeprecated___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Attribute_marksDeprecated___closed__0 = (const lean_object*)&l_Lean_Elab_Attribute_marksDeprecated___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Attribute_marksDeprecated(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Attribute_marksDeprecated___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_instToFormatAttribute___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@["};
static const lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_instToFormatAttribute___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Elab_instToFormatAttribute___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__2;
static lean_once_cell_t l_Lean_Elab_instToFormatAttribute___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__3;
static const lean_ctor_object l_Lean_Elab_instToFormatAttribute___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Elab_instToFormatAttribute___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__5_value;
static const lean_string_object l_Lean_Elab_instToFormatAttribute___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__6 = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__6_value;
static const lean_string_object l_Lean_Elab_instToFormatAttribute___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "local "};
static const lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__7 = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__7_value;
static const lean_string_object l_Lean_Elab_instToFormatAttribute___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "scoped "};
static const lean_object* l_Lean_Elab_instToFormatAttribute___lam__0___closed__8 = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___lam__0___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Elab_instToFormatAttribute___lam__0(lean_object*);
static const lean_closure_object l_Lean_Elab_instToFormatAttribute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_instToFormatAttribute___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instToFormatAttribute___closed__0 = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instToFormatAttribute = (const lean_object*)&l_Lean_Elab_instToFormatAttribute___closed__0_value;
static const lean_string_object l_Lean_Elab_toAttributeKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_toAttributeKind___closed__0 = (const lean_object*)&l_Lean_Elab_toAttributeKind___closed__0_value;
static const lean_string_object l_Lean_Elab_toAttributeKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_toAttributeKind___closed__1 = (const lean_object*)&l_Lean_Elab_toAttributeKind___closed__1_value;
static const lean_string_object l_Lean_Elab_toAttributeKind___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Elab_toAttributeKind___closed__2 = (const lean_object*)&l_Lean_Elab_toAttributeKind___closed__2_value;
static const lean_string_object l_Lean_Elab_toAttributeKind___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "scoped"};
static const lean_object* l_Lean_Elab_toAttributeKind___closed__3 = (const lean_object*)&l_Lean_Elab_toAttributeKind___closed__3_value;
static const lean_ctor_object l_Lean_Elab_toAttributeKind___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_toAttributeKind___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_toAttributeKind___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_toAttributeKind___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_toAttributeKind___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_toAttributeKind___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_toAttributeKind___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__3_value),LEAN_SCALAR_PTR_LITERAL(199, 36, 31, 135, 78, 131, 139, 152)}};
static const lean_object* l_Lean_Elab_toAttributeKind___closed__4 = (const lean_object*)&l_Lean_Elab_toAttributeKind___closed__4_value;
static const lean_string_object l_Lean_Elab_toAttributeKind___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "Scoped attributes must be used inside namespaces"};
static const lean_object* l_Lean_Elab_toAttributeKind___closed__5 = (const lean_object*)&l_Lean_Elab_toAttributeKind___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Elab_toAttributeKind(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_toAttributeKind___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_mkAttrKindGlobal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Elab_mkAttrKindGlobal___closed__0 = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__0_value;
static const lean_ctor_object l_Lean_Elab_mkAttrKindGlobal___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_mkAttrKindGlobal___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_mkAttrKindGlobal___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_mkAttrKindGlobal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Elab_mkAttrKindGlobal___closed__1 = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__1_value;
static const lean_array_object l_Lean_Elab_mkAttrKindGlobal___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_mkAttrKindGlobal___closed__2 = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__2_value;
static const lean_string_object l_Lean_Elab_mkAttrKindGlobal___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_mkAttrKindGlobal___closed__3 = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__3_value;
static const lean_ctor_object l_Lean_Elab_mkAttrKindGlobal___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__3_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_mkAttrKindGlobal___closed__4 = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__4_value;
static const lean_ctor_object l_Lean_Elab_mkAttrKindGlobal___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__4_value),((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__2_value)}};
static const lean_object* l_Lean_Elab_mkAttrKindGlobal___closed__5 = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__5_value;
static const lean_array_object l_Lean_Elab_mkAttrKindGlobal___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__5_value)}};
static const lean_object* l_Lean_Elab_mkAttrKindGlobal___closed__6 = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__6_value;
static const lean_ctor_object l_Lean_Elab_mkAttrKindGlobal___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__1_value),((lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__6_value)}};
static const lean_object* l_Lean_Elab_mkAttrKindGlobal___closed__7 = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__7_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_mkAttrKindGlobal = (const lean_object*)&l_Lean_Elab_mkAttrKindGlobal___closed__7_value;
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "byTactic"};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_elabAttr___redArg___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabAttr___redArg___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabAttr___redArg___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__0___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_elabAttr___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__0___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 150, 238, 148, 228, 221, 116, 224)}};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__0___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Elab_elabAttr___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__14(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__7(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Cannot use attribute `["};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___closed__0 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__10___closed__0_value;
static lean_once_cell_t l_Lean_Elab_elabAttr___redArg___lam__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___closed__1;
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "]`: module `"};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___closed__2 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__10___closed__2_value;
static lean_once_cell_t l_Lean_Elab_elabAttr___redArg___lam__10___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___closed__3;
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__10___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 85, .m_capacity = 85, .m_length = 84, .m_data = "` is loaded for IR only (reached as a private `meta` dependency). Add an import of `"};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___closed__4 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__10___closed__4_value;
static lean_once_cell_t l_Lean_Elab_elabAttr___redArg___lam__10___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___closed__5;
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__10___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___closed__6 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__10___closed__6_value;
static lean_once_cell_t l_Lean_Elab_elabAttr___redArg___lam__10___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___closed__7;
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Unknown attribute `["};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__12___closed__0 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__12___closed__0_value;
static lean_once_cell_t l_Lean_Elab_elabAttr___redArg___lam__12___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabAttr___redArg___lam__12___closed__1;
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "]`"};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__12___closed__2 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__12___closed__2_value;
static lean_once_cell_t l_Lean_Elab_elabAttr___redArg___lam__12___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabAttr___redArg___lam__12___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__12___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__13(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__17___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___closed__0 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__0_value;
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__17___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___closed__1 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__1_value;
static const lean_ctor_object l_Lean_Elab_elabAttr___redArg___lam__17___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabAttr___redArg___lam__17___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_toAttributeKind___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabAttr___redArg___lam__17___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Elab_elabAttr___redArg___lam__17___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__2_value_aux_2),((lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__1_value),LEAN_SCALAR_PTR_LITERAL(107, 67, 254, 234, 65, 174, 209, 53)}};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___closed__2 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__2_value;
static const lean_string_object l_Lean_Elab_elabAttr___redArg___lam__17___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Unknown attribute"};
static const lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___closed__3 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___lam__17___closed__3_value;
static lean_once_cell_t l_Lean_Elab_elabAttr___redArg___lam__17___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___closed__4;
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__17(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__15___boxed(lean_object**);
static const lean_closure_object l_Lean_Elab_elabAttr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_elabAttr___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabAttr___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___closed__0_value;
static const lean_closure_object l_Lean_Elab_elabAttr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_elabAttr___redArg___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabAttr___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_elabAttr___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__0_value;
static const lean_closure_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__1_value;
static const lean_closure_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__2_value;
static const lean_closure_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__3_value;
static const lean_closure_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__4_value;
static const lean_closure_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__5 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__5_value;
static const lean_closure_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__6 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__0_value),((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__7_value),((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__2_value),((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__3_value),((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__4_value),((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__5_value)}};
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__8 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__8_value;
static const lean_ctor_object l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__8_value),((lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__6_value)}};
static const lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__9 = (const lean_object*)&l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Attribute_anySelfOrForwarded(lean_object* v_attr_11_, lean_object* v_p_12_){
_start:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
lean_inc_ref(v_p_12_);
lean_inc_ref(v_attr_11_);
v___x_13_ = lean_apply_1(v_p_12_, v_attr_11_);
v___x_14_ = lean_unbox(v___x_13_);
if (v___x_14_ == 0)
{
lean_object* v_forwarded_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v___x_18_; 
v_forwarded_15_ = lean_ctor_get(v_attr_11_, 3);
lean_inc_ref(v_forwarded_15_);
lean_dec_ref(v_attr_11_);
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_array_get_size(v_forwarded_15_);
v___x_18_ = lean_nat_dec_lt(v___x_16_, v___x_17_);
if (v___x_18_ == 0)
{
lean_dec_ref(v_forwarded_15_);
lean_dec_ref(v_p_12_);
return v___x_18_;
}
else
{
if (v___x_18_ == 0)
{
lean_dec_ref(v_forwarded_15_);
lean_dec_ref(v_p_12_);
return v___x_18_;
}
else
{
size_t v___x_19_; size_t v___x_20_; uint8_t v___x_21_; 
v___x_19_ = ((size_t)0ULL);
v___x_20_ = lean_usize_of_nat(v___x_17_);
v___x_21_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Attribute_anySelfOrForwarded_spec__0(v_p_12_, v_forwarded_15_, v___x_19_, v___x_20_);
lean_dec_ref(v_forwarded_15_);
return v___x_21_;
}
}
}
else
{
uint8_t v___x_22_; 
lean_dec_ref(v_p_12_);
lean_dec_ref(v_attr_11_);
v___x_22_ = lean_unbox(v___x_13_);
return v___x_22_;
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Attribute_anySelfOrForwarded_spec__0(lean_object* v_p_23_, lean_object* v_as_24_, size_t v_i_25_, size_t v_stop_26_){
_start:
{
uint8_t v___x_27_; 
v___x_27_ = lean_usize_dec_eq(v_i_25_, v_stop_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_28_ = lean_array_uget_borrowed(v_as_24_, v_i_25_);
lean_inc_ref(v_p_23_);
lean_inc(v___x_28_);
v___x_29_ = l_Lean_Elab_Attribute_anySelfOrForwarded(v___x_28_, v_p_23_);
if (v___x_29_ == 0)
{
size_t v___x_30_; size_t v___x_31_; 
v___x_30_ = ((size_t)1ULL);
v___x_31_ = lean_usize_add(v_i_25_, v___x_30_);
v_i_25_ = v___x_31_;
goto _start;
}
else
{
lean_dec_ref(v_p_23_);
return v___x_29_;
}
}
else
{
uint8_t v___x_33_; 
lean_dec_ref(v_p_23_);
v___x_33_ = 0;
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Attribute_anySelfOrForwarded_spec__0___boxed(lean_object* v_p_34_, lean_object* v_as_35_, lean_object* v_i_36_, lean_object* v_stop_37_){
_start:
{
size_t v_i_boxed_38_; size_t v_stop_boxed_39_; uint8_t v_res_40_; lean_object* v_r_41_; 
v_i_boxed_38_ = lean_unbox_usize(v_i_36_);
lean_dec(v_i_36_);
v_stop_boxed_39_ = lean_unbox_usize(v_stop_37_);
lean_dec(v_stop_37_);
v_res_40_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Attribute_anySelfOrForwarded_spec__0(v_p_34_, v_as_35_, v_i_boxed_38_, v_stop_boxed_39_);
lean_dec_ref(v_as_35_);
v_r_41_ = lean_box(v_res_40_);
return v_r_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Attribute_anySelfOrForwarded___boxed(lean_object* v_attr_42_, lean_object* v_p_43_){
_start:
{
uint8_t v_res_44_; lean_object* v_r_45_; 
v_res_44_ = l_Lean_Elab_Attribute_anySelfOrForwarded(v_attr_42_, v_p_43_);
v_r_45_ = lean_box(v_res_44_);
return v_r_45_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Attribute_marksDeprecated___lam__0(lean_object* v_x_49_){
_start:
{
lean_object* v_name_50_; lean_object* v___x_51_; uint8_t v___x_52_; 
v_name_50_ = lean_ctor_get(v_x_49_, 0);
v___x_51_ = ((lean_object*)(l_Lean_Elab_Attribute_marksDeprecated___lam__0___closed__1));
v___x_52_ = lean_name_eq(v_name_50_, v___x_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Attribute_marksDeprecated___lam__0___boxed(lean_object* v_x_53_){
_start:
{
uint8_t v_res_54_; lean_object* v_r_55_; 
v_res_54_ = l_Lean_Elab_Attribute_marksDeprecated___lam__0(v_x_53_);
lean_dec_ref(v_x_53_);
v_r_55_ = lean_box(v_res_54_);
return v_r_55_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Attribute_marksDeprecated(lean_object* v_attr_57_){
_start:
{
lean_object* v___f_58_; uint8_t v___x_59_; 
v___f_58_ = ((lean_object*)(l_Lean_Elab_Attribute_marksDeprecated___closed__0));
v___x_59_ = l_Lean_Elab_Attribute_anySelfOrForwarded(v_attr_57_, v___f_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Attribute_marksDeprecated___boxed(lean_object* v_attr_60_){
_start:
{
uint8_t v_res_61_; lean_object* v_r_62_; 
v_res_61_ = l_Lean_Elab_Attribute_marksDeprecated(v_attr_60_);
v_r_62_ = lean_box(v_res_61_);
return v_r_62_;
}
}
static lean_object* _init_l_Lean_Elab_instToFormatAttribute___lam__0___closed__2(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__0));
v___x_66_ = lean_string_length(v___x_65_);
return v___x_66_;
}
}
static lean_object* _init_l_Lean_Elab_instToFormatAttribute___lam__0___closed__3(void){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_67_ = lean_obj_once(&l_Lean_Elab_instToFormatAttribute___lam__0___closed__2, &l_Lean_Elab_instToFormatAttribute___lam__0___closed__2_once, _init_l_Lean_Elab_instToFormatAttribute___lam__0___closed__2);
v___x_68_ = lean_nat_to_int(v___x_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instToFormatAttribute___lam__0(lean_object* v_attr_76_){
_start:
{
uint8_t v_kind_77_; lean_object* v_name_78_; lean_object* v_stx_79_; lean_object* v___y_81_; 
v_kind_77_ = lean_ctor_get_uint8(v_attr_76_, sizeof(void*)*4);
v_name_78_ = lean_ctor_get(v_attr_76_, 0);
lean_inc(v_name_78_);
v_stx_79_ = lean_ctor_get(v_attr_76_, 1);
lean_inc(v_stx_79_);
lean_dec_ref(v_attr_76_);
switch(v_kind_77_)
{
case 0:
{
lean_object* v___x_103_; 
v___x_103_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__6));
v___y_81_ = v___x_103_;
goto v___jp_80_;
}
case 1:
{
lean_object* v___x_104_; 
v___x_104_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__7));
v___y_81_ = v___x_104_;
goto v___jp_80_;
}
case 2:
{
lean_object* v___x_105_; 
v___x_105_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__8));
v___y_81_ = v___x_105_;
goto v___jp_80_;
}
default: LEAN_UNREACHABLE();
}
v___jp_80_:
{
lean_object* v___x_82_; uint8_t v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; uint8_t v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v___x_101_; lean_object* v___x_102_; 
lean_inc_ref(v___y_81_);
v___x_82_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_82_, 0, v___y_81_);
v___x_83_ = 1;
v___x_84_ = l_Lean_Name_toString(v_name_78_, v___x_83_);
v___x_85_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
v___x_86_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_86_, 0, v___x_82_);
lean_ctor_set(v___x_86_, 1, v___x_85_);
v___x_87_ = lean_box(0);
v___x_88_ = 0;
v___x_89_ = l_Lean_Syntax_formatStx(v_stx_79_, v___x_87_, v___x_88_);
v___x_90_ = l_Std_Format_defWidth;
v___x_91_ = lean_unsigned_to_nat(0u);
v___x_92_ = l_Std_Format_pretty(v___x_89_, v___x_90_, v___x_91_, v___x_91_);
v___x_93_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
v___x_94_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_94_, 0, v___x_86_);
lean_ctor_set(v___x_94_, 1, v___x_93_);
v___x_95_ = lean_obj_once(&l_Lean_Elab_instToFormatAttribute___lam__0___closed__3, &l_Lean_Elab_instToFormatAttribute___lam__0___closed__3_once, _init_l_Lean_Elab_instToFormatAttribute___lam__0___closed__3);
v___x_96_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__4));
v___x_97_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_ctor_set(v___x_97_, 1, v___x_94_);
v___x_98_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__5));
v___x_99_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_97_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v___x_100_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_100_, 0, v___x_95_);
lean_ctor_set(v___x_100_, 1, v___x_99_);
v___x_101_ = 0;
v___x_102_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_102_, 0, v___x_100_);
lean_ctor_set_uint8(v___x_102_, sizeof(void*)*1, v___x_101_);
return v___x_102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_toAttributeKind(lean_object* v_attrKindStx_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_121_ = lean_unsigned_to_nat(0u);
v___x_122_ = l_Lean_Syntax_getArg(v_attrKindStx_118_, v___x_121_);
v___x_123_ = l_Lean_Syntax_isNone(v___x_122_);
if (v___x_123_ == 0)
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; uint8_t v___x_127_; 
v___x_124_ = l_Lean_Syntax_getArg(v___x_122_, v___x_121_);
lean_dec(v___x_122_);
v___x_125_ = l_Lean_Syntax_getKind(v___x_124_);
v___x_126_ = ((lean_object*)(l_Lean_Elab_toAttributeKind___closed__4));
v___x_127_ = lean_name_eq(v___x_125_, v___x_126_);
lean_dec(v___x_125_);
if (v___x_127_ == 0)
{
uint8_t v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_128_ = 1;
v___x_129_ = lean_box(v___x_128_);
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
lean_ctor_set(v___x_130_, 1, v_a_120_);
return v___x_130_;
}
else
{
lean_object* v___x_131_; 
v___x_131_ = l_Lean_Macro_getCurrNamespace(v_a_119_, v_a_120_);
if (lean_ptr_tag(v___x_131_) == 0)
{
lean_object* v_a_132_; lean_object* v_a_133_; lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_149_; 
v_a_132_ = lean_ctor_get(v___x_131_, 0);
v_a_133_ = lean_ctor_get(v___x_131_, 1);
v_isSharedCheck_149_ = !lean_is_exclusive(v___x_131_);
if (v_isSharedCheck_149_ == 0)
{
v___x_135_ = v___x_131_;
v_isShared_136_ = v_isSharedCheck_149_;
goto v_resetjp_134_;
}
else
{
lean_inc(v_a_133_);
lean_inc(v_a_132_);
lean_dec(v___x_131_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_149_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
uint8_t v___x_137_; 
v___x_137_ = l_Lean_Name_isAnonymous(v_a_132_);
lean_dec(v_a_132_);
if (v___x_137_ == 0)
{
uint8_t v___x_138_; lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_138_ = 2;
v___x_139_ = lean_box(v___x_138_);
if (v_isShared_136_ == 0)
{
lean_ctor_set(v___x_135_, 0, v___x_139_);
v___x_141_ = v___x_135_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v___x_139_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v_a_133_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
return v___x_141_;
}
}
else
{
lean_object* v_ref_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_147_; 
v_ref_143_ = lean_ctor_get(v_a_119_, 5);
v___x_144_ = ((lean_object*)(l_Lean_Elab_toAttributeKind___closed__5));
lean_inc(v_ref_143_);
v___x_145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_145_, 0, v_ref_143_);
lean_ctor_set(v___x_145_, 1, v___x_144_);
if (v_isShared_136_ == 0)
{
lean_ctor_set_tag(v___x_135_, 1);
lean_ctor_set(v___x_135_, 0, v___x_145_);
v___x_147_ = v___x_135_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v_a_133_);
v___x_147_ = v_reuseFailAlloc_148_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
return v___x_147_;
}
}
}
}
else
{
lean_object* v_a_150_; lean_object* v_a_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_158_; 
v_a_150_ = lean_ctor_get(v___x_131_, 0);
v_a_151_ = lean_ctor_get(v___x_131_, 1);
v_isSharedCheck_158_ = !lean_is_exclusive(v___x_131_);
if (v_isSharedCheck_158_ == 0)
{
v___x_153_ = v___x_131_;
v_isShared_154_ = v_isSharedCheck_158_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_a_151_);
lean_inc(v_a_150_);
lean_dec(v___x_131_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_158_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_156_; 
if (v_isShared_154_ == 0)
{
v___x_156_ = v___x_153_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v_a_150_);
lean_ctor_set(v_reuseFailAlloc_157_, 1, v_a_151_);
v___x_156_ = v_reuseFailAlloc_157_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
return v___x_156_;
}
}
}
}
}
else
{
uint8_t v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
lean_dec(v___x_122_);
v___x_159_ = 0;
v___x_160_ = lean_box(v___x_159_);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v___x_160_);
lean_ctor_set(v___x_161_, 1, v_a_120_);
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_toAttributeKind___boxed(lean_object* v_attrKindStx_162_, lean_object* v_a_163_, lean_object* v_a_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_Lean_Elab_toAttributeKind(v_attrKindStx_162_, v_a_163_, v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_attrKindStx_162_);
return v_res_165_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_elabAttr___redArg___lam__0(lean_object* v_k_196_){
_start:
{
lean_object* v___x_197_; uint8_t v___x_198_; 
v___x_197_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__0___closed__1));
v___x_198_ = lean_name_eq(v_k_196_, v___x_197_);
if (v___x_198_ == 0)
{
uint8_t v___x_199_; 
v___x_199_ = 1;
return v___x_199_;
}
else
{
uint8_t v___x_200_; 
v___x_200_ = 0;
return v___x_200_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__0___boxed(lean_object* v_k_201_){
_start:
{
uint8_t v_res_202_; lean_object* v_r_203_; 
v_res_202_ = l_Lean_Elab_elabAttr___redArg___lam__0(v_k_201_);
lean_dec(v_k_201_);
v_r_203_ = lean_box(v_res_202_);
return v_r_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__1(lean_object* v_val_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_205_, 0, v_val_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__2(lean_object* v_toPure_206_, lean_object* v_x_207_){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_208_ = lean_box(0);
v___x_209_ = lean_apply_2(v_toPure_206_, lean_box(0), v___x_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__2___boxed(lean_object* v_toPure_210_, lean_object* v_x_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l_Lean_Elab_elabAttr___redArg___lam__2(v_toPure_210_, v_x_211_);
lean_dec_ref(v_x_211_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__3(lean_object* v_inst_213_, lean_object* v_withRef_214_, lean_object* v___x_215_, lean_object* v_oldRef_216_){
_start:
{
lean_object* v_ref_217_; lean_object* v___x_218_; 
v_ref_217_ = l_Lean_replaceRef(v_inst_213_, v_oldRef_216_);
v___x_218_ = lean_apply_3(v_withRef_214_, lean_box(0), v_ref_217_, v___x_215_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__3___boxed(lean_object* v_inst_219_, lean_object* v_withRef_220_, lean_object* v___x_221_, lean_object* v_oldRef_222_){
_start:
{
lean_object* v_res_223_; 
v_res_223_ = l_Lean_Elab_elabAttr___redArg___lam__3(v_inst_219_, v_withRef_220_, v___x_221_, v_oldRef_222_);
lean_dec(v_oldRef_222_);
lean_dec(v_inst_219_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__14(lean_object* v___f_224_, lean_object* v_attrName_225_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = lean_apply_1(v___f_224_, v_attrName_225_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__7(lean_object* v___f_227_, lean_object* v_____r_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = lean_apply_1(v___f_227_, v_____r_228_);
return v___x_229_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__1(void){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_231_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__10___closed__0));
v___x_232_ = l_Lean_stringToMessageData(v___x_231_);
return v___x_232_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__3(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__10___closed__2));
v___x_235_ = l_Lean_stringToMessageData(v___x_234_);
return v___x_235_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__5(void){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_237_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__10___closed__4));
v___x_238_ = l_Lean_stringToMessageData(v___x_237_);
return v___x_238_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__7(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_240_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__10___closed__6));
v___x_241_ = l_Lean_stringToMessageData(v___x_240_);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__10(lean_object* v___f_242_, lean_object* v_val_243_, lean_object* v___x_244_, lean_object* v_attrName_245_, lean_object* v_inst_246_, lean_object* v_inst_247_, lean_object* v_toBind_248_, lean_object* v___f_249_, lean_object* v_env_250_){
_start:
{
lean_object* v___x_254_; lean_object* v_modules_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_254_ = l_Lean_Environment_header(v_env_250_);
v_modules_255_ = lean_ctor_get(v___x_254_, 3);
lean_inc_ref(v_modules_255_);
lean_dec_ref(v___x_254_);
v___x_256_ = lean_array_get_size(v_modules_255_);
v___x_257_ = lean_nat_dec_lt(v_val_243_, v___x_256_);
if (v___x_257_ == 0)
{
lean_dec_ref(v_modules_255_);
lean_dec(v___f_249_);
lean_dec(v_toBind_248_);
lean_dec_ref(v_inst_247_);
lean_dec_ref(v_inst_246_);
lean_dec(v_attrName_245_);
goto v___jp_251_;
}
else
{
lean_object* v___x_258_; uint8_t v_hasData_259_; 
v___x_258_ = lean_array_fget_borrowed(v_modules_255_, v_val_243_);
v_hasData_259_ = lean_ctor_get_uint8(v___x_258_, sizeof(void*)*1 + 1);
if (v_hasData_259_ == 0)
{
lean_object* v___x_260_; lean_object* v_toImport_261_; lean_object* v_module_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
lean_dec(v___f_242_);
v___x_260_ = lean_array_get(v___x_244_, v_modules_255_, v_val_243_);
lean_dec_ref(v_modules_255_);
v_toImport_261_ = lean_ctor_get(v___x_260_, 0);
lean_inc_ref(v_toImport_261_);
lean_dec(v___x_260_);
v_module_262_ = lean_ctor_get(v_toImport_261_, 0);
lean_inc(v_module_262_);
lean_dec_ref(v_toImport_261_);
v___x_263_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__1, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__1_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__1);
v___x_264_ = l_Lean_MessageData_ofName(v_attrName_245_);
v___x_265_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_263_);
lean_ctor_set(v___x_265_, 1, v___x_264_);
v___x_266_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__3, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__3_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__3);
v___x_267_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_265_);
lean_ctor_set(v___x_267_, 1, v___x_266_);
v___x_268_ = l_Lean_MessageData_ofName(v_module_262_);
lean_inc_ref(v___x_268_);
v___x_269_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_267_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___x_270_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__5, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__5_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__5);
v___x_271_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_271_, 0, v___x_269_);
lean_ctor_set(v___x_271_, 1, v___x_270_);
v___x_272_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_272_, 0, v___x_271_);
lean_ctor_set(v___x_272_, 1, v___x_268_);
v___x_273_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__7, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__7_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__7);
v___x_274_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_274_, 0, v___x_272_);
lean_ctor_set(v___x_274_, 1, v___x_273_);
v___x_275_ = l_Lean_throwError___redArg(v_inst_246_, v_inst_247_, v___x_274_);
v___x_276_ = lean_apply_4(v_toBind_248_, lean_box(0), lean_box(0), v___x_275_, v___f_249_);
return v___x_276_;
}
else
{
lean_dec_ref(v_modules_255_);
lean_dec(v___f_249_);
lean_dec(v_toBind_248_);
lean_dec_ref(v_inst_247_);
lean_dec_ref(v_inst_246_);
lean_dec(v_attrName_245_);
goto v___jp_251_;
}
}
v___jp_251_:
{
lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_252_ = lean_box(0);
v___x_253_ = lean_apply_1(v___f_242_, v___x_252_);
return v___x_253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___boxed(lean_object* v___f_277_, lean_object* v_val_278_, lean_object* v___x_279_, lean_object* v_attrName_280_, lean_object* v_inst_281_, lean_object* v_inst_282_, lean_object* v_toBind_283_, lean_object* v___f_284_, lean_object* v_env_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l_Lean_Elab_elabAttr___redArg___lam__10(v___f_277_, v_val_278_, v___x_279_, v_attrName_280_, v_inst_281_, v_inst_282_, v_toBind_283_, v___f_284_, v_env_285_);
lean_dec_ref(v_env_285_);
lean_dec_ref(v___x_279_);
lean_dec(v_val_278_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__9(lean_object* v_ref_287_, lean_object* v___f_288_, lean_object* v___x_289_, lean_object* v_attrName_290_, lean_object* v_inst_291_, lean_object* v_inst_292_, lean_object* v_toBind_293_, lean_object* v___f_294_, lean_object* v_getEnv_295_, lean_object* v_____do__lift_296_){
_start:
{
lean_object* v___x_297_; 
v___x_297_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_296_, v_ref_287_);
if (lean_obj_tag(v___x_297_) == 1)
{
lean_object* v_val_298_; lean_object* v___f_299_; lean_object* v___x_300_; 
v_val_298_ = lean_ctor_get(v___x_297_, 0);
lean_inc(v_val_298_);
lean_dec_ref_known(v___x_297_, 1);
lean_inc(v_toBind_293_);
v___f_299_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__10___boxed), 9, 8);
lean_closure_set(v___f_299_, 0, v___f_288_);
lean_closure_set(v___f_299_, 1, v_val_298_);
lean_closure_set(v___f_299_, 2, v___x_289_);
lean_closure_set(v___f_299_, 3, v_attrName_290_);
lean_closure_set(v___f_299_, 4, v_inst_291_);
lean_closure_set(v___f_299_, 5, v_inst_292_);
lean_closure_set(v___f_299_, 6, v_toBind_293_);
lean_closure_set(v___f_299_, 7, v___f_294_);
v___x_300_ = lean_apply_4(v_toBind_293_, lean_box(0), lean_box(0), v_getEnv_295_, v___f_299_);
return v___x_300_;
}
else
{
lean_object* v___x_301_; lean_object* v___x_302_; 
lean_dec(v___x_297_);
lean_dec(v_getEnv_295_);
lean_dec(v___f_294_);
lean_dec(v_toBind_293_);
lean_dec_ref(v_inst_292_);
lean_dec_ref(v_inst_291_);
lean_dec(v_attrName_290_);
lean_dec_ref(v___x_289_);
v___x_301_ = lean_box(0);
v___x_302_ = lean_apply_1(v___f_288_, v___x_301_);
return v___x_302_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__9___boxed(lean_object* v_ref_303_, lean_object* v___f_304_, lean_object* v___x_305_, lean_object* v_attrName_306_, lean_object* v_inst_307_, lean_object* v_inst_308_, lean_object* v_toBind_309_, lean_object* v___f_310_, lean_object* v_getEnv_311_, lean_object* v_____do__lift_312_){
_start:
{
lean_object* v_res_313_; 
v_res_313_ = l_Lean_Elab_elabAttr___redArg___lam__9(v_ref_303_, v___f_304_, v___x_305_, v_attrName_306_, v_inst_307_, v_inst_308_, v_toBind_309_, v___f_310_, v_getEnv_311_, v_____do__lift_312_);
lean_dec_ref(v_____do__lift_312_);
lean_dec(v_ref_303_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__8(lean_object* v_inst_314_, lean_object* v_inst_315_, lean_object* v_inst_316_, lean_object* v_inst_317_, lean_object* v_toMonadRef_318_, lean_object* v_inst_319_, lean_object* v_ref_320_, uint8_t v___x_321_, lean_object* v_toBind_322_, lean_object* v___f_323_, lean_object* v_____r_324_){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_325_ = l_Lean_recordExtraModUseFromDecl___redArg(v_inst_314_, v_inst_315_, v_inst_316_, v_inst_317_, v_toMonadRef_318_, v_inst_319_, v_ref_320_, v___x_321_);
v___x_326_ = lean_apply_4(v_toBind_322_, lean_box(0), lean_box(0), v___x_325_, v___f_323_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__8___boxed(lean_object* v_inst_327_, lean_object* v_inst_328_, lean_object* v_inst_329_, lean_object* v_inst_330_, lean_object* v_toMonadRef_331_, lean_object* v_inst_332_, lean_object* v_ref_333_, lean_object* v___x_334_, lean_object* v_toBind_335_, lean_object* v___f_336_, lean_object* v_____r_337_){
_start:
{
uint8_t v___x_1290__boxed_338_; lean_object* v_res_339_; 
v___x_1290__boxed_338_ = lean_unbox(v___x_334_);
v_res_339_ = l_Lean_Elab_elabAttr___redArg___lam__8(v_inst_327_, v_inst_328_, v_inst_329_, v_inst_330_, v_toMonadRef_331_, v_inst_332_, v_ref_333_, v___x_1290__boxed_338_, v_toBind_335_, v___f_336_, v_____r_337_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__11(lean_object* v_a_340_, lean_object* v___x_341_, lean_object* v___f_342_, lean_object* v_inst_343_, lean_object* v_inst_344_, lean_object* v_inst_345_, lean_object* v_inst_346_, lean_object* v_toMonadRef_347_, lean_object* v_inst_348_, lean_object* v_toBind_349_, lean_object* v___f_350_, lean_object* v___x_351_, lean_object* v_attrName_352_, lean_object* v_inst_353_, lean_object* v_getEnv_354_, lean_object* v_____do__lift_355_){
_start:
{
lean_object* v_toAttributeImplCore_356_; lean_object* v_ref_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v_toAttributeImplCore_356_ = lean_ctor_get(v_a_340_, 0);
lean_inc_ref(v_toAttributeImplCore_356_);
lean_dec_ref(v_a_340_);
v_ref_357_ = lean_ctor_get(v_toAttributeImplCore_356_, 0);
lean_inc_n(v_ref_357_, 2);
lean_dec_ref(v_toAttributeImplCore_356_);
v___x_358_ = l_Lean_regularInitAttr;
v___x_359_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_355_, v_ref_357_);
v___x_360_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_341_, v___x_358_, v_____do__lift_355_, v_ref_357_, v___x_359_);
lean_dec(v___x_359_);
if (!lean_is_scalar(v___x_360_))
{
uint8_t v___x_363_; lean_object* v___x_364_; lean_object* v___f_365_; lean_object* v___f_366_; lean_object* v___f_367_; lean_object* v___x_368_; 
lean_dec_ref_known(v___x_360_, 1);
lean_dec(v___f_342_);
v___x_363_ = 1;
v___x_364_ = lean_box(v___x_363_);
lean_inc_n(v_toBind_349_, 2);
lean_inc(v_ref_357_);
lean_inc_ref(v_inst_343_);
v___f_365_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_365_, 0, v_inst_343_);
lean_closure_set(v___f_365_, 1, v_inst_344_);
lean_closure_set(v___f_365_, 2, v_inst_345_);
lean_closure_set(v___f_365_, 3, v_inst_346_);
lean_closure_set(v___f_365_, 4, v_toMonadRef_347_);
lean_closure_set(v___f_365_, 5, v_inst_348_);
lean_closure_set(v___f_365_, 6, v_ref_357_);
lean_closure_set(v___f_365_, 7, v___x_364_);
lean_closure_set(v___f_365_, 8, v_toBind_349_);
lean_closure_set(v___f_365_, 9, v___f_350_);
lean_inc_ref(v___f_365_);
v___f_366_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__7), 2, 1);
lean_closure_set(v___f_366_, 0, v___f_365_);
lean_inc(v_getEnv_354_);
v___f_367_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__9___boxed), 10, 9);
lean_closure_set(v___f_367_, 0, v_ref_357_);
lean_closure_set(v___f_367_, 1, v___f_365_);
lean_closure_set(v___f_367_, 2, v___x_351_);
lean_closure_set(v___f_367_, 3, v_attrName_352_);
lean_closure_set(v___f_367_, 4, v_inst_343_);
lean_closure_set(v___f_367_, 5, v_inst_353_);
lean_closure_set(v___f_367_, 6, v_toBind_349_);
lean_closure_set(v___f_367_, 7, v___f_366_);
lean_closure_set(v___f_367_, 8, v_getEnv_354_);
v___x_368_ = lean_apply_4(v_toBind_349_, lean_box(0), lean_box(0), v_getEnv_354_, v___f_367_);
return v___x_368_;
}
else
{
lean_object* v___x_361_; lean_object* v___x_362_; 
lean_dec(v_ref_357_);
lean_dec(v_getEnv_354_);
lean_dec_ref(v_inst_353_);
lean_dec(v_attrName_352_);
lean_dec_ref(v___x_351_);
lean_dec(v___f_350_);
lean_dec(v_toBind_349_);
lean_dec(v_inst_348_);
lean_dec_ref(v_toMonadRef_347_);
lean_dec_ref(v_inst_346_);
lean_dec_ref(v_inst_345_);
lean_dec_ref(v_inst_344_);
lean_dec_ref(v_inst_343_);
v___x_361_ = lean_box(0);
v___x_362_ = lean_apply_1(v___f_342_, v___x_361_);
return v___x_362_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__11___boxed(lean_object* v_a_369_, lean_object* v___x_370_, lean_object* v___f_371_, lean_object* v_inst_372_, lean_object* v_inst_373_, lean_object* v_inst_374_, lean_object* v_inst_375_, lean_object* v_toMonadRef_376_, lean_object* v_inst_377_, lean_object* v_toBind_378_, lean_object* v___f_379_, lean_object* v___x_380_, lean_object* v_attrName_381_, lean_object* v_inst_382_, lean_object* v_getEnv_383_, lean_object* v_____do__lift_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l_Lean_Elab_elabAttr___redArg___lam__11(v_a_369_, v___x_370_, v___f_371_, v_inst_372_, v_inst_373_, v_inst_374_, v_inst_375_, v_toMonadRef_376_, v_inst_377_, v_toBind_378_, v___f_379_, v___x_380_, v_attrName_381_, v_inst_382_, v_getEnv_383_, v_____do__lift_384_);
lean_dec_ref(v_____do__lift_384_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__6(lean_object* v_a_386_, lean_object* v_attr_387_, lean_object* v_inst_388_, lean_object* v___f_389_, lean_object* v___x_390_, lean_object* v_toBind_391_, lean_object* v___f_392_, lean_object* v_____r_393_){
_start:
{
lean_object* v_forwardedAttrs_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v_forwardedAttrs_394_ = lean_ctor_get(v_a_386_, 3);
lean_inc_ref(v_forwardedAttrs_394_);
lean_dec_ref(v_a_386_);
v___x_395_ = lean_apply_1(v_forwardedAttrs_394_, v_attr_387_);
v___x_396_ = lean_array_get_size(v___x_395_);
v___x_397_ = l_Array_filterMapM___redArg(v_inst_388_, v___f_389_, v___x_395_, v___x_390_, v___x_396_);
v___x_398_ = lean_apply_4(v_toBind_391_, lean_box(0), lean_box(0), v___x_397_, v___f_392_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__6___boxed(lean_object* v_a_399_, lean_object* v_attr_400_, lean_object* v_inst_401_, lean_object* v___f_402_, lean_object* v___x_403_, lean_object* v_toBind_404_, lean_object* v___f_405_, lean_object* v_____r_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Lean_Elab_elabAttr___redArg___lam__6(v_a_399_, v_attr_400_, v_inst_401_, v___f_402_, v___x_403_, v_toBind_404_, v___f_405_, v_____r_406_);
lean_dec(v___x_403_);
return v_res_407_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__1(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__12___closed__0));
v___x_410_ = l_Lean_stringToMessageData(v___x_409_);
return v___x_410_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__3(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__12___closed__2));
v___x_413_ = l_Lean_stringToMessageData(v___x_412_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__12(lean_object* v_attrName_414_, lean_object* v_attr_415_, lean_object* v_inst_416_, lean_object* v___f_417_, lean_object* v___x_418_, lean_object* v_toBind_419_, lean_object* v___f_420_, lean_object* v___x_421_, lean_object* v_inst_422_, lean_object* v_inst_423_, lean_object* v_inst_424_, lean_object* v_toMonadRef_425_, lean_object* v_inst_426_, lean_object* v___x_427_, lean_object* v_inst_428_, lean_object* v_getEnv_429_, lean_object* v_____do__lift_430_){
_start:
{
lean_object* v___y_431_; uint8_t v___y_432_; 
lean_inc(v_attrName_414_);
{
struct lean_results_1 _res = l_Lean_getAttributeImpl(v_____do__lift_430_, v_attrName_414_);
v___y_431_ = _res.v0;
v___y_432_ = _res.v1;
}
if (v___y_432_ == 1)
{
lean_object* v___f_433_; lean_object* v___f_434_; lean_object* v___f_435_; lean_object* v___x_436_; 
lean_inc_n(v_toBind_419_, 2);
lean_inc_ref(v_inst_416_);
lean_inc(v___y_431_);
v___f_433_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__6___boxed), 8, 7);
lean_closure_set(v___f_433_, 0, v___y_431_);
lean_closure_set(v___f_433_, 1, v_attr_415_);
lean_closure_set(v___f_433_, 2, v_inst_416_);
lean_closure_set(v___f_433_, 3, v___f_417_);
lean_closure_set(v___f_433_, 4, v___x_418_);
lean_closure_set(v___f_433_, 5, v_toBind_419_);
lean_closure_set(v___f_433_, 6, v___f_420_);
lean_inc_ref(v___f_433_);
v___f_434_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__7), 2, 1);
lean_closure_set(v___f_434_, 0, v___f_433_);
lean_inc(v_getEnv_429_);
v___f_435_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__11___boxed), 16, 15);
lean_closure_set(v___f_435_, 0, v___y_431_);
lean_closure_set(v___f_435_, 1, v___x_421_);
lean_closure_set(v___f_435_, 2, v___f_433_);
lean_closure_set(v___f_435_, 3, v_inst_416_);
lean_closure_set(v___f_435_, 4, v_inst_422_);
lean_closure_set(v___f_435_, 5, v_inst_423_);
lean_closure_set(v___f_435_, 6, v_inst_424_);
lean_closure_set(v___f_435_, 7, v_toMonadRef_425_);
lean_closure_set(v___f_435_, 8, v_inst_426_);
lean_closure_set(v___f_435_, 9, v_toBind_419_);
lean_closure_set(v___f_435_, 10, v___f_434_);
lean_closure_set(v___f_435_, 11, v___x_427_);
lean_closure_set(v___f_435_, 12, v_attrName_414_);
lean_closure_set(v___f_435_, 13, v_inst_428_);
lean_closure_set(v___f_435_, 14, v_getEnv_429_);
v___x_436_ = lean_apply_4(v_toBind_419_, lean_box(0), lean_box(0), v_getEnv_429_, v___f_435_);
return v___x_436_;
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
lean_dec(v___y_431_);
lean_dec(v_getEnv_429_);
lean_dec_ref(v___x_427_);
lean_dec(v_inst_426_);
lean_dec_ref(v_toMonadRef_425_);
lean_dec_ref(v_inst_424_);
lean_dec_ref(v_inst_423_);
lean_dec_ref(v_inst_422_);
lean_dec(v___x_421_);
lean_dec(v___f_420_);
lean_dec(v_toBind_419_);
lean_dec(v___x_418_);
lean_dec(v___f_417_);
lean_dec(v_attr_415_);
v___x_437_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__12___closed__1, &l_Lean_Elab_elabAttr___redArg___lam__12___closed__1_once, _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__1);
v___x_438_ = l_Lean_MessageData_ofName(v_attrName_414_);
v___x_439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
v___x_440_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__12___closed__3, &l_Lean_Elab_elabAttr___redArg___lam__12___closed__3_once, _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__3);
v___x_441_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_439_);
lean_ctor_set(v___x_441_, 1, v___x_440_);
v___x_442_ = l_Lean_throwError___redArg(v_inst_416_, v_inst_428_, v___x_441_);
return v___x_442_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_attrName_443_ = _args[0];
lean_object* v_attr_444_ = _args[1];
lean_object* v_inst_445_ = _args[2];
lean_object* v___f_446_ = _args[3];
lean_object* v___x_447_ = _args[4];
lean_object* v_toBind_448_ = _args[5];
lean_object* v___f_449_ = _args[6];
lean_object* v___x_450_ = _args[7];
lean_object* v_inst_451_ = _args[8];
lean_object* v_inst_452_ = _args[9];
lean_object* v_inst_453_ = _args[10];
lean_object* v_toMonadRef_454_ = _args[11];
lean_object* v_inst_455_ = _args[12];
lean_object* v___x_456_ = _args[13];
lean_object* v_inst_457_ = _args[14];
lean_object* v_getEnv_458_ = _args[15];
lean_object* v_____do__lift_459_ = _args[16];
_start:
{
lean_object* v_res_460_; 
v_res_460_ = l_Lean_Elab_elabAttr___redArg___lam__12(v_attrName_443_, v_attr_444_, v_inst_445_, v___f_446_, v___x_447_, v_toBind_448_, v___f_449_, v___x_450_, v_inst_451_, v_inst_452_, v_inst_453_, v_toMonadRef_454_, v_inst_455_, v___x_456_, v_inst_457_, v_getEnv_458_, v_____do__lift_459_);
lean_dec_ref(v_____do__lift_459_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__5(uint8_t v_attrKind_461_, lean_object* v_attrName_462_, lean_object* v_attr_463_, lean_object* v_toPure_464_, lean_object* v_forwarded_465_){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_466_ = lean_box(0);
v___x_467_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_467_, 0, v_attrName_462_);
lean_ctor_set(v___x_467_, 1, v_attr_463_);
lean_ctor_set(v___x_467_, 2, v___x_466_);
lean_ctor_set(v___x_467_, 3, v_forwarded_465_);
lean_ctor_set_uint8(v___x_467_, sizeof(void*)*4, v_attrKind_461_);
v___x_468_ = lean_apply_2(v_toPure_464_, lean_box(0), v___x_467_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__5___boxed(lean_object* v_attrKind_469_, lean_object* v_attrName_470_, lean_object* v_attr_471_, lean_object* v_toPure_472_, lean_object* v_forwarded_473_){
_start:
{
uint8_t v_attrKind_boxed_474_; lean_object* v_res_475_; 
v_attrKind_boxed_474_ = lean_unbox(v_attrKind_469_);
v_res_475_ = l_Lean_Elab_elabAttr___redArg___lam__5(v_attrKind_boxed_474_, v_attrName_470_, v_attr_471_, v_toPure_472_, v_forwarded_473_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__13(lean_object* v_inst_476_, uint8_t v_attrKind_477_, lean_object* v_attr_478_, lean_object* v_toPure_479_, lean_object* v_inst_480_, lean_object* v___f_481_, lean_object* v___x_482_, lean_object* v_toBind_483_, lean_object* v___x_484_, lean_object* v_inst_485_, lean_object* v_inst_486_, lean_object* v_toMonadRef_487_, lean_object* v_inst_488_, lean_object* v___x_489_, lean_object* v_inst_490_, lean_object* v_attrName_491_){
_start:
{
lean_object* v_getEnv_492_; lean_object* v___x_493_; lean_object* v___f_494_; lean_object* v___f_495_; lean_object* v___x_496_; 
v_getEnv_492_ = lean_ctor_get(v_inst_476_, 0);
lean_inc_n(v_getEnv_492_, 2);
v___x_493_ = lean_box(v_attrKind_477_);
lean_inc(v_attr_478_);
lean_inc(v_attrName_491_);
v___f_494_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__5___boxed), 5, 4);
lean_closure_set(v___f_494_, 0, v___x_493_);
lean_closure_set(v___f_494_, 1, v_attrName_491_);
lean_closure_set(v___f_494_, 2, v_attr_478_);
lean_closure_set(v___f_494_, 3, v_toPure_479_);
lean_inc(v_toBind_483_);
v___f_495_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__12___boxed), 17, 16);
lean_closure_set(v___f_495_, 0, v_attrName_491_);
lean_closure_set(v___f_495_, 1, v_attr_478_);
lean_closure_set(v___f_495_, 2, v_inst_480_);
lean_closure_set(v___f_495_, 3, v___f_481_);
lean_closure_set(v___f_495_, 4, v___x_482_);
lean_closure_set(v___f_495_, 5, v_toBind_483_);
lean_closure_set(v___f_495_, 6, v___f_494_);
lean_closure_set(v___f_495_, 7, v___x_484_);
lean_closure_set(v___f_495_, 8, v_inst_476_);
lean_closure_set(v___f_495_, 9, v_inst_485_);
lean_closure_set(v___f_495_, 10, v_inst_486_);
lean_closure_set(v___f_495_, 11, v_toMonadRef_487_);
lean_closure_set(v___f_495_, 12, v_inst_488_);
lean_closure_set(v___f_495_, 13, v___x_489_);
lean_closure_set(v___f_495_, 14, v_inst_490_);
lean_closure_set(v___f_495_, 15, v_getEnv_492_);
v___x_496_ = lean_apply_4(v_toBind_483_, lean_box(0), lean_box(0), v_getEnv_492_, v___f_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__13___boxed(lean_object* v_inst_497_, lean_object* v_attrKind_498_, lean_object* v_attr_499_, lean_object* v_toPure_500_, lean_object* v_inst_501_, lean_object* v___f_502_, lean_object* v___x_503_, lean_object* v_toBind_504_, lean_object* v___x_505_, lean_object* v_inst_506_, lean_object* v_inst_507_, lean_object* v_toMonadRef_508_, lean_object* v_inst_509_, lean_object* v___x_510_, lean_object* v_inst_511_, lean_object* v_attrName_512_){
_start:
{
uint8_t v_attrKind_boxed_513_; lean_object* v_res_514_; 
v_attrKind_boxed_513_ = lean_unbox(v_attrKind_498_);
v_res_514_ = l_Lean_Elab_elabAttr___redArg___lam__13(v_inst_497_, v_attrKind_boxed_513_, v_attr_499_, v_toPure_500_, v_inst_501_, v___f_502_, v___x_503_, v_toBind_504_, v___x_505_, v_inst_506_, v_inst_507_, v_toMonadRef_508_, v_inst_509_, v___x_510_, v_inst_511_, v_attrName_512_);
return v_res_514_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__17___closed__4(void){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__17___closed__3));
v___x_524_ = l_Lean_stringToMessageData(v___x_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__17(lean_object* v_inst_525_, uint8_t v_attrKind_526_, lean_object* v_toPure_527_, lean_object* v_inst_528_, lean_object* v___f_529_, lean_object* v___x_530_, lean_object* v_toBind_531_, lean_object* v___x_532_, lean_object* v_inst_533_, lean_object* v_inst_534_, lean_object* v_toMonadRef_535_, lean_object* v_inst_536_, lean_object* v___x_537_, lean_object* v_inst_538_, lean_object* v_attr_539_){
_start:
{
lean_object* v___x_540_; lean_object* v___f_541_; lean_object* v___x_542_; lean_object* v___x_543_; uint8_t v___x_544_; 
v___x_540_ = lean_box(v_attrKind_526_);
lean_inc_ref(v_inst_538_);
lean_inc(v_toBind_531_);
lean_inc(v___x_530_);
lean_inc_ref(v_inst_528_);
lean_inc(v_toPure_527_);
lean_inc_n(v_attr_539_, 2);
v___f_541_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__13___boxed), 16, 15);
lean_closure_set(v___f_541_, 0, v_inst_525_);
lean_closure_set(v___f_541_, 1, v___x_540_);
lean_closure_set(v___f_541_, 2, v_attr_539_);
lean_closure_set(v___f_541_, 3, v_toPure_527_);
lean_closure_set(v___f_541_, 4, v_inst_528_);
lean_closure_set(v___f_541_, 5, v___f_529_);
lean_closure_set(v___f_541_, 6, v___x_530_);
lean_closure_set(v___f_541_, 7, v_toBind_531_);
lean_closure_set(v___f_541_, 8, v___x_532_);
lean_closure_set(v___f_541_, 9, v_inst_533_);
lean_closure_set(v___f_541_, 10, v_inst_534_);
lean_closure_set(v___f_541_, 11, v_toMonadRef_535_);
lean_closure_set(v___f_541_, 12, v_inst_536_);
lean_closure_set(v___f_541_, 13, v___x_537_);
lean_closure_set(v___f_541_, 14, v_inst_538_);
v___x_542_ = l_Lean_Syntax_getKind(v_attr_539_);
v___x_543_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__17___closed__2));
v___x_544_ = lean_name_eq(v___x_542_, v___x_543_);
if (v___x_544_ == 0)
{
lean_dec(v___x_530_);
if (lean_obj_tag(v___x_542_) == 1)
{
lean_object* v_str_545_; lean_object* v___f_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
lean_dec(v_attr_539_);
lean_dec_ref(v_inst_538_);
lean_dec_ref(v_inst_528_);
v_str_545_ = lean_ctor_get(v___x_542_, 1);
lean_inc_ref(v_str_545_);
lean_dec_ref_known(v___x_542_, 2);
v___f_546_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_546_, 0, v___f_541_);
v___x_547_ = lean_box(0);
v___x_548_ = l_Lean_Name_str___override(v___x_547_, v_str_545_);
v___x_549_ = lean_apply_2(v_toPure_527_, lean_box(0), v___x_548_);
v___x_550_ = lean_apply_4(v_toBind_531_, lean_box(0), lean_box(0), v___x_549_, v___f_546_);
return v___x_550_;
}
else
{
lean_object* v___f_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
lean_dec(v___x_542_);
lean_dec(v_toPure_527_);
v___f_551_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_551_, 0, v___f_541_);
v___x_552_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__17___closed__4, &l_Lean_Elab_elabAttr___redArg___lam__17___closed__4_once, _init_l_Lean_Elab_elabAttr___redArg___lam__17___closed__4);
v___x_553_ = l_Lean_throwErrorAt___redArg(v_inst_528_, v_inst_538_, v_attr_539_, v___x_552_);
v___x_554_ = lean_apply_4(v_toBind_531_, lean_box(0), lean_box(0), v___x_553_, v___f_551_);
return v___x_554_;
}
}
else
{
lean_object* v___f_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
lean_dec(v___x_542_);
lean_dec_ref(v_inst_538_);
lean_dec_ref(v_inst_528_);
v___f_555_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_555_, 0, v___f_541_);
v___x_556_ = l_Lean_Syntax_getArg(v_attr_539_, v___x_530_);
lean_dec(v___x_530_);
lean_dec(v_attr_539_);
v___x_557_ = l_Lean_Syntax_getId(v___x_556_);
lean_dec(v___x_556_);
v___x_558_ = l_Lean_Name_eraseMacroScopes(v___x_557_);
lean_dec(v___x_557_);
v___x_559_ = lean_apply_2(v_toPure_527_, lean_box(0), v___x_558_);
v___x_560_ = lean_apply_4(v_toBind_531_, lean_box(0), lean_box(0), v___x_559_, v___f_555_);
return v___x_560_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___boxed(lean_object* v_inst_561_, lean_object* v_attrKind_562_, lean_object* v_toPure_563_, lean_object* v_inst_564_, lean_object* v___f_565_, lean_object* v___x_566_, lean_object* v_toBind_567_, lean_object* v___x_568_, lean_object* v_inst_569_, lean_object* v_inst_570_, lean_object* v_toMonadRef_571_, lean_object* v_inst_572_, lean_object* v___x_573_, lean_object* v_inst_574_, lean_object* v_attr_575_){
_start:
{
uint8_t v_attrKind_boxed_576_; lean_object* v_res_577_; 
v_attrKind_boxed_576_ = lean_unbox(v_attrKind_562_);
v_res_577_ = l_Lean_Elab_elabAttr___redArg___lam__17(v_inst_561_, v_attrKind_boxed_576_, v_toPure_563_, v_inst_564_, v___f_565_, v___x_566_, v_toBind_567_, v___x_568_, v_inst_569_, v_inst_570_, v_toMonadRef_571_, v_inst_572_, v___x_573_, v_inst_574_, v_attr_575_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__15(lean_object* v_inst_578_, lean_object* v_toPure_579_, lean_object* v_inst_580_, lean_object* v___f_581_, lean_object* v___x_582_, lean_object* v_toBind_583_, lean_object* v___x_584_, lean_object* v_inst_585_, lean_object* v_inst_586_, lean_object* v_toMonadRef_587_, lean_object* v_inst_588_, lean_object* v___x_589_, lean_object* v_inst_590_, lean_object* v_attrInstance_591_, lean_object* v___f_592_, lean_object* v_inst_593_, lean_object* v_inst_594_, lean_object* v_inst_595_, uint8_t v_attrKind_596_){
_start:
{
lean_object* v___x_597_; lean_object* v___f_598_; lean_object* v___x_599_; lean_object* v_attr_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_597_ = lean_box(v_attrKind_596_);
lean_inc_ref(v_inst_590_);
lean_inc(v_inst_588_);
lean_inc_ref(v_inst_586_);
lean_inc_ref(v_inst_585_);
lean_inc(v_toBind_583_);
lean_inc_ref(v_inst_580_);
lean_inc_ref(v_inst_578_);
v___f_598_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__17___boxed), 15, 14);
lean_closure_set(v___f_598_, 0, v_inst_578_);
lean_closure_set(v___f_598_, 1, v___x_597_);
lean_closure_set(v___f_598_, 2, v_toPure_579_);
lean_closure_set(v___f_598_, 3, v_inst_580_);
lean_closure_set(v___f_598_, 4, v___f_581_);
lean_closure_set(v___f_598_, 5, v___x_582_);
lean_closure_set(v___f_598_, 6, v_toBind_583_);
lean_closure_set(v___f_598_, 7, v___x_584_);
lean_closure_set(v___f_598_, 8, v_inst_585_);
lean_closure_set(v___f_598_, 9, v_inst_586_);
lean_closure_set(v___f_598_, 10, v_toMonadRef_587_);
lean_closure_set(v___f_598_, 11, v_inst_588_);
lean_closure_set(v___f_598_, 12, v___x_589_);
lean_closure_set(v___f_598_, 13, v_inst_590_);
v___x_599_ = lean_unsigned_to_nat(1u);
v_attr_600_ = l_Lean_Syntax_getArg(v_attrInstance_591_, v___x_599_);
v___x_601_ = lean_alloc_closure((void*)(l_Lean_expandMacros), 4, 2);
lean_closure_set(v___x_601_, 0, v_attr_600_);
lean_closure_set(v___x_601_, 1, v___f_592_);
v___x_602_ = l_Lean_Elab_liftMacroM___redArg(v_inst_580_, v_inst_593_, v_inst_578_, v_inst_594_, v_inst_590_, v_inst_595_, v_inst_585_, v_inst_586_, v_inst_588_, v___x_601_);
v___x_603_ = lean_apply_4(v_toBind_583_, lean_box(0), lean_box(0), v___x_602_, v___f_598_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__15___boxed(lean_object** _args){
lean_object* v_inst_604_ = _args[0];
lean_object* v_toPure_605_ = _args[1];
lean_object* v_inst_606_ = _args[2];
lean_object* v___f_607_ = _args[3];
lean_object* v___x_608_ = _args[4];
lean_object* v_toBind_609_ = _args[5];
lean_object* v___x_610_ = _args[6];
lean_object* v_inst_611_ = _args[7];
lean_object* v_inst_612_ = _args[8];
lean_object* v_toMonadRef_613_ = _args[9];
lean_object* v_inst_614_ = _args[10];
lean_object* v___x_615_ = _args[11];
lean_object* v_inst_616_ = _args[12];
lean_object* v_attrInstance_617_ = _args[13];
lean_object* v___f_618_ = _args[14];
lean_object* v_inst_619_ = _args[15];
lean_object* v_inst_620_ = _args[16];
lean_object* v_inst_621_ = _args[17];
lean_object* v_attrKind_622_ = _args[18];
_start:
{
uint8_t v_attrKind_boxed_623_; lean_object* v_res_624_; 
v_attrKind_boxed_623_ = lean_unbox(v_attrKind_622_);
v_res_624_ = l_Lean_Elab_elabAttr___redArg___lam__15(v_inst_604_, v_toPure_605_, v_inst_606_, v___f_607_, v___x_608_, v_toBind_609_, v___x_610_, v_inst_611_, v_inst_612_, v_toMonadRef_613_, v_inst_614_, v___x_615_, v_inst_616_, v_attrInstance_617_, v___f_618_, v_inst_619_, v_inst_620_, v_inst_621_, v_attrKind_boxed_623_);
lean_dec(v_attrInstance_617_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_toFunctor_627_ = _args[0];
lean_object* v_toMonadRef_628_ = _args[1];
lean_object* v_toMonadExceptOf_629_ = _args[2];
lean_object* v_inst_630_ = _args[3];
lean_object* v_inst_631_ = _args[4];
lean_object* v_inst_632_ = _args[5];
lean_object* v_inst_633_ = _args[6];
lean_object* v_inst_634_ = _args[7];
lean_object* v_inst_635_ = _args[8];
lean_object* v_inst_636_ = _args[9];
lean_object* v_inst_637_ = _args[10];
lean_object* v_inst_638_ = _args[11];
lean_object* v_inst_639_ = _args[12];
lean_object* v_toBind_640_ = _args[13];
lean_object* v___f_641_ = _args[14];
lean_object* v___f_642_ = _args[15];
lean_object* v_inst_643_ = _args[16];
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_Lean_Elab_elabAttr___redArg___lam__4(v_toFunctor_627_, v_toMonadRef_628_, v_toMonadExceptOf_629_, v_inst_630_, v_inst_631_, v_inst_632_, v_inst_633_, v_inst_634_, v_inst_635_, v_inst_636_, v_inst_637_, v_inst_638_, v_inst_639_, v_toBind_640_, v___f_641_, v___f_642_, v_inst_643_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg(lean_object* v_inst_645_, lean_object* v_inst_646_, lean_object* v_inst_647_, lean_object* v_inst_648_, lean_object* v_inst_649_, lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_inst_652_, lean_object* v_inst_653_, lean_object* v_inst_654_, lean_object* v_attrInstance_655_){
_start:
{
lean_object* v_toApplicative_656_; lean_object* v_toBind_657_; lean_object* v_toMonadExceptOf_658_; lean_object* v_toMonadRef_659_; lean_object* v_toFunctor_660_; lean_object* v_toPure_661_; lean_object* v___f_662_; lean_object* v___f_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___f_670_; lean_object* v___f_671_; lean_object* v___f_672_; lean_object* v___x_673_; uint8_t v___x_674_; lean_object* v___x_675_; 
v_toApplicative_656_ = lean_ctor_get(v_inst_645_, 0);
v_toBind_657_ = lean_ctor_get(v_inst_645_, 1);
v_toMonadExceptOf_658_ = lean_ctor_get(v_inst_648_, 0);
v_toMonadRef_659_ = lean_ctor_get(v_inst_648_, 1);
lean_inc_ref_n(v_toMonadRef_659_, 2);
v_toFunctor_660_ = lean_ctor_get(v_toApplicative_656_, 0);
v_toPure_661_ = lean_ctor_get(v_toApplicative_656_, 1);
v___f_662_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___closed__0));
v___f_663_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___closed__1));
v___x_664_ = lean_box(0);
v___x_665_ = l_Lean_instInhabitedEffectiveImport_default;
v___x_666_ = lean_unsigned_to_nat(0u);
v___x_667_ = l_Lean_Syntax_getArg(v_attrInstance_655_, v___x_666_);
v___x_668_ = lean_alloc_closure((void*)(l_Lean_Elab_toAttributeKind___boxed), 3, 1);
lean_closure_set(v___x_668_, 0, v___x_667_);
lean_inc_n(v_inst_653_, 2);
lean_inc_ref_n(v_inst_652_, 2);
lean_inc_ref_n(v_inst_651_, 2);
lean_inc_ref_n(v_inst_647_, 2);
lean_inc_ref_n(v_inst_648_, 2);
lean_inc_ref_n(v_inst_650_, 2);
lean_inc_ref_n(v_inst_646_, 3);
lean_inc_ref_n(v_inst_649_, 2);
lean_inc_ref_n(v_inst_645_, 3);
v___x_669_ = l_Lean_Elab_liftMacroM___redArg(v_inst_645_, v_inst_649_, v_inst_646_, v_inst_650_, v_inst_648_, v_inst_647_, v_inst_651_, v_inst_652_, v_inst_653_, v___x_668_);
lean_inc_n(v_toPure_661_, 2);
v___f_670_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_670_, 0, v_toPure_661_);
lean_inc_n(v_toBind_657_, 3);
lean_inc(v_inst_654_);
lean_inc_ref(v_toMonadExceptOf_658_);
lean_inc_ref(v_toFunctor_660_);
v___f_671_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__4___boxed), 17, 16);
lean_closure_set(v___f_671_, 0, v_toFunctor_660_);
lean_closure_set(v___f_671_, 1, v_toMonadRef_659_);
lean_closure_set(v___f_671_, 2, v_toMonadExceptOf_658_);
lean_closure_set(v___f_671_, 3, v_inst_645_);
lean_closure_set(v___f_671_, 4, v_inst_646_);
lean_closure_set(v___f_671_, 5, v_inst_647_);
lean_closure_set(v___f_671_, 6, v_inst_648_);
lean_closure_set(v___f_671_, 7, v_inst_649_);
lean_closure_set(v___f_671_, 8, v_inst_650_);
lean_closure_set(v___f_671_, 9, v_inst_651_);
lean_closure_set(v___f_671_, 10, v_inst_652_);
lean_closure_set(v___f_671_, 11, v_inst_653_);
lean_closure_set(v___f_671_, 12, v_inst_654_);
lean_closure_set(v___f_671_, 13, v_toBind_657_);
lean_closure_set(v___f_671_, 14, v___f_663_);
lean_closure_set(v___f_671_, 15, v___f_670_);
v___f_672_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__15___boxed), 19, 18);
lean_closure_set(v___f_672_, 0, v_inst_646_);
lean_closure_set(v___f_672_, 1, v_toPure_661_);
lean_closure_set(v___f_672_, 2, v_inst_645_);
lean_closure_set(v___f_672_, 3, v___f_671_);
lean_closure_set(v___f_672_, 4, v___x_666_);
lean_closure_set(v___f_672_, 5, v_toBind_657_);
lean_closure_set(v___f_672_, 6, v___x_664_);
lean_closure_set(v___f_672_, 7, v_inst_651_);
lean_closure_set(v___f_672_, 8, v_inst_652_);
lean_closure_set(v___f_672_, 9, v_toMonadRef_659_);
lean_closure_set(v___f_672_, 10, v_inst_653_);
lean_closure_set(v___f_672_, 11, v___x_665_);
lean_closure_set(v___f_672_, 12, v_inst_648_);
lean_closure_set(v___f_672_, 13, v_attrInstance_655_);
lean_closure_set(v___f_672_, 14, v___f_662_);
lean_closure_set(v___f_672_, 15, v_inst_649_);
lean_closure_set(v___f_672_, 16, v_inst_650_);
lean_closure_set(v___f_672_, 17, v_inst_647_);
v___x_673_ = lean_apply_4(v_toBind_657_, lean_box(0), lean_box(0), v___x_669_, v___f_672_);
v___x_674_ = 1;
v___x_675_ = l_Lean_withoutExporting___redArg(v_inst_645_, v_inst_646_, v_inst_654_, v___x_673_, v___x_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__4(lean_object* v_toFunctor_676_, lean_object* v_toMonadRef_677_, lean_object* v_toMonadExceptOf_678_, lean_object* v_inst_679_, lean_object* v_inst_680_, lean_object* v_inst_681_, lean_object* v_inst_682_, lean_object* v_inst_683_, lean_object* v_inst_684_, lean_object* v_inst_685_, lean_object* v_inst_686_, lean_object* v_inst_687_, lean_object* v_inst_688_, lean_object* v_toBind_689_, lean_object* v___f_690_, lean_object* v___f_691_, lean_object* v_inst_692_){
_start:
{
lean_object* v_map_693_; lean_object* v_getRef_694_; lean_object* v_withRef_695_; lean_object* v_tryCatch_696_; lean_object* v___x_697_; lean_object* v___f_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v_map_693_ = lean_ctor_get(v_toFunctor_676_, 0);
lean_inc(v_map_693_);
lean_dec_ref(v_toFunctor_676_);
v_getRef_694_ = lean_ctor_get(v_toMonadRef_677_, 0);
lean_inc(v_getRef_694_);
v_withRef_695_ = lean_ctor_get(v_toMonadRef_677_, 1);
lean_inc(v_withRef_695_);
lean_dec_ref(v_toMonadRef_677_);
v_tryCatch_696_ = lean_ctor_get(v_toMonadExceptOf_678_, 1);
lean_inc(v_tryCatch_696_);
lean_dec_ref(v_toMonadExceptOf_678_);
lean_inc(v_inst_692_);
v___x_697_ = l_Lean_Elab_elabAttr___redArg(v_inst_679_, v_inst_680_, v_inst_681_, v_inst_682_, v_inst_683_, v_inst_684_, v_inst_685_, v_inst_686_, v_inst_687_, v_inst_688_, v_inst_692_);
v___f_698_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_698_, 0, v_inst_692_);
lean_closure_set(v___f_698_, 1, v_withRef_695_);
lean_closure_set(v___f_698_, 2, v___x_697_);
v___x_699_ = lean_apply_4(v_toBind_689_, lean_box(0), lean_box(0), v_getRef_694_, v___f_698_);
v___x_700_ = lean_apply_4(v_map_693_, lean_box(0), lean_box(0), v___f_690_, v___x_699_);
v___x_701_ = lean_apply_3(v_tryCatch_696_, lean_box(0), v___x_700_, v___f_691_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr(lean_object* v_m_702_, lean_object* v_inst_703_, lean_object* v_inst_704_, lean_object* v_inst_705_, lean_object* v_inst_706_, lean_object* v_inst_707_, lean_object* v_inst_708_, lean_object* v_inst_709_, lean_object* v_inst_710_, lean_object* v_inst_711_, lean_object* v_inst_712_, lean_object* v_inst_713_, lean_object* v_attrInstance_714_){
_start:
{
lean_object* v___x_715_; 
v___x_715_ = l_Lean_Elab_elabAttr___redArg(v_inst_703_, v_inst_704_, v_inst_705_, v_inst_706_, v_inst_707_, v_inst_708_, v_inst_709_, v_inst_710_, v_inst_711_, v_inst_713_, v_attrInstance_714_);
return v___x_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___boxed(lean_object* v_m_716_, lean_object* v_inst_717_, lean_object* v_inst_718_, lean_object* v_inst_719_, lean_object* v_inst_720_, lean_object* v_inst_721_, lean_object* v_inst_722_, lean_object* v_inst_723_, lean_object* v_inst_724_, lean_object* v_inst_725_, lean_object* v_inst_726_, lean_object* v_inst_727_, lean_object* v_attrInstance_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Lean_Elab_elabAttr(v_m_716_, v_inst_717_, v_inst_718_, v_inst_719_, v_inst_720_, v_inst_721_, v_inst_722_, v_inst_723_, v_inst_724_, v_inst_725_, v_inst_726_, v_inst_727_, v_attrInstance_728_);
lean_dec(v_inst_726_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__0(lean_object* v_toPure_730_, lean_object* v_p_731_){
_start:
{
lean_object* v_snd_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v_snd_732_ = lean_ctor_get(v_p_731_, 1);
lean_inc(v_snd_732_);
v___x_733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_733_, 0, v_snd_732_);
v___x_734_ = lean_apply_2(v_toPure_730_, lean_box(0), v___x_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__0___boxed(lean_object* v_toPure_735_, lean_object* v_p_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Lean_Elab_elabAttrs___redArg___lam__0(v_toPure_735_, v_p_736_);
lean_dec_ref(v_p_736_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__1(lean_object* v_a_738_, lean_object* v_withRef_739_, lean_object* v___x_740_, lean_object* v_oldRef_741_){
_start:
{
lean_object* v_ref_742_; lean_object* v___x_743_; 
v_ref_742_ = l_Lean_replaceRef(v_a_738_, v_oldRef_741_);
v___x_743_ = lean_apply_3(v_withRef_739_, lean_box(0), v_ref_742_, v___x_740_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__1___boxed(lean_object* v_a_744_, lean_object* v_withRef_745_, lean_object* v___x_746_, lean_object* v_oldRef_747_){
_start:
{
lean_object* v_res_748_; 
v_res_748_ = l_Lean_Elab_elabAttrs___redArg___lam__1(v_a_744_, v_withRef_745_, v___x_746_, v_oldRef_747_);
lean_dec(v_oldRef_747_);
lean_dec(v_a_744_);
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__2(lean_object* v___y_749_, lean_object* v_toPure_750_, lean_object* v_____do__lift_751_){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_752_ = lean_array_push(v___y_749_, v_____do__lift_751_);
v___x_753_ = lean_box(0);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_753_);
lean_ctor_set(v___x_754_, 1, v___x_752_);
v___x_755_ = lean_apply_2(v_toPure_750_, lean_box(0), v___x_754_);
return v___x_755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__3(lean_object* v___y_756_, lean_object* v_toPure_757_, lean_object* v_____r_758_){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_759_, 0, v_____r_758_);
lean_ctor_set(v___x_759_, 1, v___y_756_);
v___x_760_ = lean_apply_2(v_toPure_757_, lean_box(0), v___x_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__4(lean_object* v_inst_761_, lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_inst_764_, lean_object* v_inst_765_, lean_object* v_toBind_766_, lean_object* v___f_767_, lean_object* v_ex_768_){
_start:
{
lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_769_ = l_Lean_Elab_logException___redArg(v_inst_761_, v_inst_762_, v_inst_763_, v_inst_764_, v_inst_765_, v_ex_768_);
v___x_770_ = lean_apply_4(v_toBind_766_, lean_box(0), lean_box(0), v___x_769_, v___f_767_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__5(lean_object* v_toMonadRef_771_, lean_object* v_toMonadExceptOf_772_, lean_object* v_inst_773_, lean_object* v_inst_774_, lean_object* v_inst_775_, lean_object* v_inst_776_, lean_object* v_inst_777_, lean_object* v_inst_778_, lean_object* v_inst_779_, lean_object* v_inst_780_, lean_object* v_inst_781_, lean_object* v_inst_782_, lean_object* v_toBind_783_, lean_object* v_toPure_784_, lean_object* v_inst_785_, lean_object* v_inst_786_, lean_object* v___f_787_, lean_object* v_a_788_, lean_object* v_x_789_, lean_object* v___y_790_){
_start:
{
lean_object* v_getRef_791_; lean_object* v_withRef_792_; lean_object* v_tryCatch_793_; lean_object* v___x_794_; lean_object* v___f_795_; lean_object* v___x_796_; lean_object* v___f_797_; lean_object* v___f_798_; lean_object* v___f_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v_getRef_791_ = lean_ctor_get(v_toMonadRef_771_, 0);
lean_inc(v_getRef_791_);
v_withRef_792_ = lean_ctor_get(v_toMonadRef_771_, 1);
lean_inc(v_withRef_792_);
lean_dec_ref(v_toMonadRef_771_);
v_tryCatch_793_ = lean_ctor_get(v_toMonadExceptOf_772_, 1);
lean_inc(v_tryCatch_793_);
lean_dec_ref(v_toMonadExceptOf_772_);
lean_inc(v_a_788_);
lean_inc(v_inst_781_);
lean_inc_ref(v_inst_780_);
lean_inc_ref(v_inst_773_);
v___x_794_ = l_Lean_Elab_elabAttr___redArg(v_inst_773_, v_inst_774_, v_inst_775_, v_inst_776_, v_inst_777_, v_inst_778_, v_inst_779_, v_inst_780_, v_inst_781_, v_inst_782_, v_a_788_);
v___f_795_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_795_, 0, v_a_788_);
lean_closure_set(v___f_795_, 1, v_withRef_792_);
lean_closure_set(v___f_795_, 2, v___x_794_);
lean_inc_n(v_toBind_783_, 3);
v___x_796_ = lean_apply_4(v_toBind_783_, lean_box(0), lean_box(0), v_getRef_791_, v___f_795_);
lean_inc(v_toPure_784_);
lean_inc_ref(v___y_790_);
v___f_797_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__2), 3, 2);
lean_closure_set(v___f_797_, 0, v___y_790_);
lean_closure_set(v___f_797_, 1, v_toPure_784_);
v___f_798_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__3), 3, 2);
lean_closure_set(v___f_798_, 0, v___y_790_);
lean_closure_set(v___f_798_, 1, v_toPure_784_);
v___f_799_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__4), 8, 7);
lean_closure_set(v___f_799_, 0, v_inst_773_);
lean_closure_set(v___f_799_, 1, v_inst_785_);
lean_closure_set(v___f_799_, 2, v_inst_781_);
lean_closure_set(v___f_799_, 3, v_inst_780_);
lean_closure_set(v___f_799_, 4, v_inst_786_);
lean_closure_set(v___f_799_, 5, v_toBind_783_);
lean_closure_set(v___f_799_, 6, v___f_798_);
v___x_800_ = lean_apply_4(v_toBind_783_, lean_box(0), lean_box(0), v___x_796_, v___f_797_);
v___x_801_ = lean_apply_3(v_tryCatch_793_, lean_box(0), v___x_800_, v___f_799_);
v___x_802_ = lean_apply_4(v_toBind_783_, lean_box(0), lean_box(0), v___x_801_, v___f_787_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__5___boxed(lean_object** _args){
lean_object* v_toMonadRef_803_ = _args[0];
lean_object* v_toMonadExceptOf_804_ = _args[1];
lean_object* v_inst_805_ = _args[2];
lean_object* v_inst_806_ = _args[3];
lean_object* v_inst_807_ = _args[4];
lean_object* v_inst_808_ = _args[5];
lean_object* v_inst_809_ = _args[6];
lean_object* v_inst_810_ = _args[7];
lean_object* v_inst_811_ = _args[8];
lean_object* v_inst_812_ = _args[9];
lean_object* v_inst_813_ = _args[10];
lean_object* v_inst_814_ = _args[11];
lean_object* v_toBind_815_ = _args[12];
lean_object* v_toPure_816_ = _args[13];
lean_object* v_inst_817_ = _args[14];
lean_object* v_inst_818_ = _args[15];
lean_object* v___f_819_ = _args[16];
lean_object* v_a_820_ = _args[17];
lean_object* v_x_821_ = _args[18];
lean_object* v___y_822_ = _args[19];
_start:
{
lean_object* v_res_823_; 
v_res_823_ = l_Lean_Elab_elabAttrs___redArg___lam__5(v_toMonadRef_803_, v_toMonadExceptOf_804_, v_inst_805_, v_inst_806_, v_inst_807_, v_inst_808_, v_inst_809_, v_inst_810_, v_inst_811_, v_inst_812_, v_inst_813_, v_inst_814_, v_toBind_815_, v_toPure_816_, v_inst_817_, v_inst_818_, v___f_819_, v_a_820_, v_x_821_, v___y_822_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__6(lean_object* v_toPure_824_, lean_object* v_____s_825_){
_start:
{
lean_object* v___x_826_; 
v___x_826_ = lean_apply_2(v_toPure_824_, lean_box(0), v_____s_825_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg(lean_object* v_inst_827_, lean_object* v_inst_828_, lean_object* v_inst_829_, lean_object* v_inst_830_, lean_object* v_inst_831_, lean_object* v_inst_832_, lean_object* v_inst_833_, lean_object* v_inst_834_, lean_object* v_inst_835_, lean_object* v_inst_836_, lean_object* v_inst_837_, lean_object* v_inst_838_, lean_object* v_attrInstances_839_){
_start:
{
lean_object* v_toApplicative_840_; lean_object* v_toBind_841_; lean_object* v_toMonadExceptOf_842_; lean_object* v_toMonadRef_843_; lean_object* v_toPure_844_; lean_object* v_attrs_845_; lean_object* v___f_846_; lean_object* v___f_847_; lean_object* v___f_848_; size_t v_sz_849_; size_t v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v_toApplicative_840_ = lean_ctor_get(v_inst_827_, 0);
v_toBind_841_ = lean_ctor_get(v_inst_827_, 1);
lean_inc_n(v_toBind_841_, 2);
v_toMonadExceptOf_842_ = lean_ctor_get(v_inst_830_, 0);
lean_inc_ref(v_toMonadExceptOf_842_);
v_toMonadRef_843_ = lean_ctor_get(v_inst_830_, 1);
lean_inc_ref(v_toMonadRef_843_);
v_toPure_844_ = lean_ctor_get(v_toApplicative_840_, 1);
v_attrs_845_ = ((lean_object*)(l_Lean_Elab_instInhabitedAttribute_default___closed__0));
lean_inc_n(v_toPure_844_, 3);
v___f_846_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_846_, 0, v_toPure_844_);
lean_inc_ref(v_inst_827_);
v___f_847_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__5___boxed), 20, 17);
lean_closure_set(v___f_847_, 0, v_toMonadRef_843_);
lean_closure_set(v___f_847_, 1, v_toMonadExceptOf_842_);
lean_closure_set(v___f_847_, 2, v_inst_827_);
lean_closure_set(v___f_847_, 3, v_inst_828_);
lean_closure_set(v___f_847_, 4, v_inst_829_);
lean_closure_set(v___f_847_, 5, v_inst_830_);
lean_closure_set(v___f_847_, 6, v_inst_831_);
lean_closure_set(v___f_847_, 7, v_inst_832_);
lean_closure_set(v___f_847_, 8, v_inst_833_);
lean_closure_set(v___f_847_, 9, v_inst_834_);
lean_closure_set(v___f_847_, 10, v_inst_835_);
lean_closure_set(v___f_847_, 11, v_inst_838_);
lean_closure_set(v___f_847_, 12, v_toBind_841_);
lean_closure_set(v___f_847_, 13, v_toPure_844_);
lean_closure_set(v___f_847_, 14, v_inst_836_);
lean_closure_set(v___f_847_, 15, v_inst_837_);
lean_closure_set(v___f_847_, 16, v___f_846_);
v___f_848_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__6), 2, 1);
lean_closure_set(v___f_848_, 0, v_toPure_844_);
v_sz_849_ = lean_array_size(v_attrInstances_839_);
v___x_850_ = ((size_t)0ULL);
v___x_851_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_827_, v_attrInstances_839_, v___f_847_, v_sz_849_, v___x_850_, v_attrs_845_);
v___x_852_ = lean_apply_4(v_toBind_841_, lean_box(0), lean_box(0), v___x_851_, v___f_848_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs(lean_object* v_m_853_, lean_object* v_inst_854_, lean_object* v_inst_855_, lean_object* v_inst_856_, lean_object* v_inst_857_, lean_object* v_inst_858_, lean_object* v_inst_859_, lean_object* v_inst_860_, lean_object* v_inst_861_, lean_object* v_inst_862_, lean_object* v_inst_863_, lean_object* v_inst_864_, lean_object* v_inst_865_, lean_object* v_attrInstances_866_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = l_Lean_Elab_elabAttrs___redArg(v_inst_854_, v_inst_855_, v_inst_856_, v_inst_857_, v_inst_858_, v_inst_859_, v_inst_860_, v_inst_861_, v_inst_862_, v_inst_863_, v_inst_864_, v_inst_865_, v_attrInstances_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__0(lean_object* v_stx_868_, lean_object* v_x_869_){
_start:
{
uint8_t v_kind_870_; lean_object* v_name_871_; lean_object* v_stx_872_; lean_object* v_forwarded_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_881_; 
v_kind_870_ = lean_ctor_get_uint8(v_x_869_, sizeof(void*)*4);
v_name_871_ = lean_ctor_get(v_x_869_, 0);
v_stx_872_ = lean_ctor_get(v_x_869_, 1);
v_forwarded_873_ = lean_ctor_get(v_x_869_, 3);
v_isSharedCheck_881_ = !lean_is_exclusive(v_x_869_);
if (v_isSharedCheck_881_ == 0)
{
lean_object* v_unused_882_; 
v_unused_882_ = lean_ctor_get(v_x_869_, 2);
lean_dec(v_unused_882_);
v___x_875_ = v_x_869_;
v_isShared_876_ = v_isSharedCheck_881_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_forwarded_873_);
lean_inc(v_stx_872_);
lean_inc(v_name_871_);
lean_dec(v_x_869_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_881_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v___x_877_; lean_object* v___x_879_; 
v___x_877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_877_, 0, v_stx_868_);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 2, v___x_877_);
v___x_879_ = v___x_875_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_name_871_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v_stx_872_);
lean_ctor_set(v_reuseFailAlloc_880_, 2, v___x_877_);
lean_ctor_set(v_reuseFailAlloc_880_, 3, v_forwarded_873_);
lean_ctor_set_uint8(v_reuseFailAlloc_880_, sizeof(void*)*4, v_kind_870_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return v___x_879_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1(lean_object* v___f_902_, lean_object* v_toPure_903_, lean_object* v_____do__lift_904_){
_start:
{
lean_object* v___x_905_; size_t v_sz_906_; size_t v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_905_ = ((lean_object*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__9));
v_sz_906_ = lean_array_size(v_____do__lift_904_);
v___x_907_ = ((size_t)0ULL);
v___x_908_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_905_, v___f_902_, v_sz_906_, v___x_907_, v_____do__lift_904_);
v___x_909_ = lean_apply_2(v_toPure_903_, lean_box(0), v___x_908_);
return v___x_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg(lean_object* v_inst_910_, lean_object* v_inst_911_, lean_object* v_inst_912_, lean_object* v_inst_913_, lean_object* v_inst_914_, lean_object* v_inst_915_, lean_object* v_inst_916_, lean_object* v_inst_917_, lean_object* v_inst_918_, lean_object* v_inst_919_, lean_object* v_inst_920_, lean_object* v_inst_921_, lean_object* v_stx_922_){
_start:
{
lean_object* v_toApplicative_923_; lean_object* v_toBind_924_; lean_object* v_toPure_925_; lean_object* v___f_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___f_931_; lean_object* v___x_932_; 
v_toApplicative_923_ = lean_ctor_get(v_inst_910_, 0);
v_toBind_924_ = lean_ctor_get(v_inst_910_, 1);
lean_inc(v_toBind_924_);
v_toPure_925_ = lean_ctor_get(v_toApplicative_923_, 1);
lean_inc(v_toPure_925_);
lean_inc(v_stx_922_);
v___f_926_ = lean_alloc_closure((void*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__0), 2, 1);
lean_closure_set(v___f_926_, 0, v_stx_922_);
v___x_927_ = lean_unsigned_to_nat(1u);
v___x_928_ = l_Lean_Syntax_getArg(v_stx_922_, v___x_927_);
lean_dec(v_stx_922_);
v___x_929_ = l_Lean_Syntax_getSepArgs(v___x_928_);
lean_dec(v___x_928_);
v___x_930_ = l_Lean_Elab_elabAttrs___redArg(v_inst_910_, v_inst_911_, v_inst_912_, v_inst_913_, v_inst_914_, v_inst_915_, v_inst_916_, v_inst_917_, v_inst_918_, v_inst_919_, v_inst_920_, v_inst_921_, v___x_929_);
v___f_931_ = lean_alloc_closure((void*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__1), 3, 2);
lean_closure_set(v___f_931_, 0, v___f_926_);
lean_closure_set(v___f_931_, 1, v_toPure_925_);
v___x_932_ = lean_apply_4(v_toBind_924_, lean_box(0), lean_box(0), v___x_930_, v___f_931_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs(lean_object* v_m_933_, lean_object* v_inst_934_, lean_object* v_inst_935_, lean_object* v_inst_936_, lean_object* v_inst_937_, lean_object* v_inst_938_, lean_object* v_inst_939_, lean_object* v_inst_940_, lean_object* v_inst_941_, lean_object* v_inst_942_, lean_object* v_inst_943_, lean_object* v_inst_944_, lean_object* v_inst_945_, lean_object* v_stx_946_){
_start:
{
lean_object* v___x_947_; 
v___x_947_ = l_Lean_Elab_elabDeclAttrs___redArg(v_inst_934_, v_inst_935_, v_inst_936_, v_inst_937_, v_inst_938_, v_inst_939_, v_inst_940_, v_inst_941_, v_inst_942_, v_inst_943_, v_inst_944_, v_inst_945_, v_stx_946_);
return v___x_947_;
}
}
lean_object* runtime_initialize_Lean_Elab_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Term(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Attributes(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Attributes(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Util(uint8_t builtin);
lean_object* initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* initialize_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Attributes(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Attributes(builtin);
}
#ifdef __cplusplus
}
#endif
