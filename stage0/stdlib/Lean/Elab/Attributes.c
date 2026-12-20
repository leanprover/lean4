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
lean_object* l_Lean_getAttributeImpl(lean_object*, lean_object*);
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
default: 
{
lean_object* v___x_105_; 
v___x_105_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__8));
v___y_81_ = v___x_105_;
goto v___jp_80_;
}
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
if (lean_obj_tag(v___x_131_) == 0)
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
v___x_265_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_263_);
lean_ctor_set(v___x_265_, 1, v___x_264_);
v___x_266_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__3, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__3_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__3);
v___x_267_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_265_);
lean_ctor_set(v___x_267_, 1, v___x_266_);
v___x_268_ = l_Lean_MessageData_ofName(v_module_262_);
lean_inc_ref(v___x_268_);
v___x_269_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_267_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___x_270_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__5, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__5_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__5);
v___x_271_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_271_, 0, v___x_269_);
lean_ctor_set(v___x_271_, 1, v___x_270_);
v___x_272_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_272_, 0, v___x_271_);
lean_ctor_set(v___x_272_, 1, v___x_268_);
v___x_273_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__7, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__7_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__7);
v___x_274_ = lean_alloc_ctor(7, 2, 0);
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
uint8_t v___x_1303__boxed_338_; lean_object* v_res_339_; 
v___x_1303__boxed_338_ = lean_unbox(v___x_334_);
v_res_339_ = l_Lean_Elab_elabAttr___redArg___lam__8(v_inst_327_, v_inst_328_, v_inst_329_, v_inst_330_, v_toMonadRef_331_, v_inst_332_, v_ref_333_, v___x_1303__boxed_338_, v_toBind_335_, v___f_336_, v_____r_337_);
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
if (lean_obj_tag(v___x_360_) == 0)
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
else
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
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__6(lean_object* v_a_369_, lean_object* v_attr_370_, lean_object* v_inst_371_, lean_object* v___f_372_, lean_object* v___x_373_, lean_object* v_toBind_374_, lean_object* v___f_375_, lean_object* v_____r_376_){
_start:
{
lean_object* v_forwardedAttrs_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v_forwardedAttrs_377_ = lean_ctor_get(v_a_369_, 3);
lean_inc_ref(v_forwardedAttrs_377_);
lean_dec_ref(v_a_369_);
v___x_378_ = lean_apply_1(v_forwardedAttrs_377_, v_attr_370_);
v___x_379_ = lean_array_get_size(v___x_378_);
v___x_380_ = l_Array_filterMapM___redArg(v_inst_371_, v___f_372_, v___x_378_, v___x_373_, v___x_379_);
v___x_381_ = lean_apply_4(v_toBind_374_, lean_box(0), lean_box(0), v___x_380_, v___f_375_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__6___boxed(lean_object* v_a_382_, lean_object* v_attr_383_, lean_object* v_inst_384_, lean_object* v___f_385_, lean_object* v___x_386_, lean_object* v_toBind_387_, lean_object* v___f_388_, lean_object* v_____r_389_){
_start:
{
lean_object* v_res_390_; 
v_res_390_ = l_Lean_Elab_elabAttr___redArg___lam__6(v_a_382_, v_attr_383_, v_inst_384_, v___f_385_, v___x_386_, v_toBind_387_, v___f_388_, v_____r_389_);
lean_dec(v___x_386_);
return v_res_390_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__1(void){
_start:
{
lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_392_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__12___closed__0));
v___x_393_ = l_Lean_stringToMessageData(v___x_392_);
return v___x_393_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__3(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__12___closed__2));
v___x_396_ = l_Lean_stringToMessageData(v___x_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__12(lean_object* v_attrName_397_, lean_object* v_attr_398_, lean_object* v_inst_399_, lean_object* v___f_400_, lean_object* v___x_401_, lean_object* v_toBind_402_, lean_object* v___f_403_, lean_object* v___x_404_, lean_object* v_inst_405_, lean_object* v_inst_406_, lean_object* v_inst_407_, lean_object* v_toMonadRef_408_, lean_object* v_inst_409_, lean_object* v___x_410_, lean_object* v_inst_411_, lean_object* v_getEnv_412_, lean_object* v_____do__lift_413_){
_start:
{
lean_object* v___x_414_; 
lean_inc(v_attrName_397_);
v___x_414_ = l_Lean_getAttributeImpl(v_____do__lift_413_, v_attrName_397_);
if (lean_obj_tag(v___x_414_) == 1)
{
lean_object* v_a_415_; lean_object* v___f_416_; lean_object* v___f_417_; lean_object* v___f_418_; lean_object* v___x_419_; 
v_a_415_ = lean_ctor_get(v___x_414_, 0);
lean_inc_n(v_a_415_, 2);
lean_dec_ref_known(v___x_414_, 1);
lean_inc_n(v_toBind_402_, 2);
lean_inc_ref(v_inst_399_);
v___f_416_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__6___boxed), 8, 7);
lean_closure_set(v___f_416_, 0, v_a_415_);
lean_closure_set(v___f_416_, 1, v_attr_398_);
lean_closure_set(v___f_416_, 2, v_inst_399_);
lean_closure_set(v___f_416_, 3, v___f_400_);
lean_closure_set(v___f_416_, 4, v___x_401_);
lean_closure_set(v___f_416_, 5, v_toBind_402_);
lean_closure_set(v___f_416_, 6, v___f_403_);
lean_inc_ref(v___f_416_);
v___f_417_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__7), 2, 1);
lean_closure_set(v___f_417_, 0, v___f_416_);
lean_inc(v_getEnv_412_);
v___f_418_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__11), 16, 15);
lean_closure_set(v___f_418_, 0, v_a_415_);
lean_closure_set(v___f_418_, 1, v___x_404_);
lean_closure_set(v___f_418_, 2, v___f_416_);
lean_closure_set(v___f_418_, 3, v_inst_399_);
lean_closure_set(v___f_418_, 4, v_inst_405_);
lean_closure_set(v___f_418_, 5, v_inst_406_);
lean_closure_set(v___f_418_, 6, v_inst_407_);
lean_closure_set(v___f_418_, 7, v_toMonadRef_408_);
lean_closure_set(v___f_418_, 8, v_inst_409_);
lean_closure_set(v___f_418_, 9, v_toBind_402_);
lean_closure_set(v___f_418_, 10, v___f_417_);
lean_closure_set(v___f_418_, 11, v___x_410_);
lean_closure_set(v___f_418_, 12, v_attrName_397_);
lean_closure_set(v___f_418_, 13, v_inst_411_);
lean_closure_set(v___f_418_, 14, v_getEnv_412_);
v___x_419_ = lean_apply_4(v_toBind_402_, lean_box(0), lean_box(0), v_getEnv_412_, v___f_418_);
return v___x_419_;
}
else
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
lean_dec_ref(v___x_414_);
lean_dec(v_getEnv_412_);
lean_dec_ref(v___x_410_);
lean_dec(v_inst_409_);
lean_dec_ref(v_toMonadRef_408_);
lean_dec_ref(v_inst_407_);
lean_dec_ref(v_inst_406_);
lean_dec_ref(v_inst_405_);
lean_dec(v___x_404_);
lean_dec(v___f_403_);
lean_dec(v_toBind_402_);
lean_dec(v___x_401_);
lean_dec(v___f_400_);
lean_dec(v_attr_398_);
v___x_420_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__12___closed__1, &l_Lean_Elab_elabAttr___redArg___lam__12___closed__1_once, _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__1);
v___x_421_ = l_Lean_MessageData_ofName(v_attrName_397_);
v___x_422_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
v___x_423_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__12___closed__3, &l_Lean_Elab_elabAttr___redArg___lam__12___closed__3_once, _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__3);
v___x_424_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_422_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
v___x_425_ = l_Lean_throwError___redArg(v_inst_399_, v_inst_411_, v___x_424_);
return v___x_425_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_attrName_426_ = _args[0];
lean_object* v_attr_427_ = _args[1];
lean_object* v_inst_428_ = _args[2];
lean_object* v___f_429_ = _args[3];
lean_object* v___x_430_ = _args[4];
lean_object* v_toBind_431_ = _args[5];
lean_object* v___f_432_ = _args[6];
lean_object* v___x_433_ = _args[7];
lean_object* v_inst_434_ = _args[8];
lean_object* v_inst_435_ = _args[9];
lean_object* v_inst_436_ = _args[10];
lean_object* v_toMonadRef_437_ = _args[11];
lean_object* v_inst_438_ = _args[12];
lean_object* v___x_439_ = _args[13];
lean_object* v_inst_440_ = _args[14];
lean_object* v_getEnv_441_ = _args[15];
lean_object* v_____do__lift_442_ = _args[16];
_start:
{
lean_object* v_res_443_; 
v_res_443_ = l_Lean_Elab_elabAttr___redArg___lam__12(v_attrName_426_, v_attr_427_, v_inst_428_, v___f_429_, v___x_430_, v_toBind_431_, v___f_432_, v___x_433_, v_inst_434_, v_inst_435_, v_inst_436_, v_toMonadRef_437_, v_inst_438_, v___x_439_, v_inst_440_, v_getEnv_441_, v_____do__lift_442_);
return v_res_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__5(uint8_t v_attrKind_444_, lean_object* v_attrName_445_, lean_object* v_attr_446_, lean_object* v_toPure_447_, lean_object* v_forwarded_448_){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_449_ = lean_box(0);
v___x_450_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_450_, 0, v_attrName_445_);
lean_ctor_set(v___x_450_, 1, v_attr_446_);
lean_ctor_set(v___x_450_, 2, v___x_449_);
lean_ctor_set(v___x_450_, 3, v_forwarded_448_);
lean_ctor_set_uint8(v___x_450_, sizeof(void*)*4, v_attrKind_444_);
v___x_451_ = lean_apply_2(v_toPure_447_, lean_box(0), v___x_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__5___boxed(lean_object* v_attrKind_452_, lean_object* v_attrName_453_, lean_object* v_attr_454_, lean_object* v_toPure_455_, lean_object* v_forwarded_456_){
_start:
{
uint8_t v_attrKind_boxed_457_; lean_object* v_res_458_; 
v_attrKind_boxed_457_ = lean_unbox(v_attrKind_452_);
v_res_458_ = l_Lean_Elab_elabAttr___redArg___lam__5(v_attrKind_boxed_457_, v_attrName_453_, v_attr_454_, v_toPure_455_, v_forwarded_456_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__13(lean_object* v_inst_459_, uint8_t v_attrKind_460_, lean_object* v_attr_461_, lean_object* v_toPure_462_, lean_object* v_inst_463_, lean_object* v___f_464_, lean_object* v___x_465_, lean_object* v_toBind_466_, lean_object* v___x_467_, lean_object* v_inst_468_, lean_object* v_inst_469_, lean_object* v_toMonadRef_470_, lean_object* v_inst_471_, lean_object* v___x_472_, lean_object* v_inst_473_, lean_object* v_attrName_474_){
_start:
{
lean_object* v_getEnv_475_; lean_object* v___x_476_; lean_object* v___f_477_; lean_object* v___f_478_; lean_object* v___x_479_; 
v_getEnv_475_ = lean_ctor_get(v_inst_459_, 0);
lean_inc_n(v_getEnv_475_, 2);
v___x_476_ = lean_box(v_attrKind_460_);
lean_inc(v_attr_461_);
lean_inc(v_attrName_474_);
v___f_477_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__5___boxed), 5, 4);
lean_closure_set(v___f_477_, 0, v___x_476_);
lean_closure_set(v___f_477_, 1, v_attrName_474_);
lean_closure_set(v___f_477_, 2, v_attr_461_);
lean_closure_set(v___f_477_, 3, v_toPure_462_);
lean_inc(v_toBind_466_);
v___f_478_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__12___boxed), 17, 16);
lean_closure_set(v___f_478_, 0, v_attrName_474_);
lean_closure_set(v___f_478_, 1, v_attr_461_);
lean_closure_set(v___f_478_, 2, v_inst_463_);
lean_closure_set(v___f_478_, 3, v___f_464_);
lean_closure_set(v___f_478_, 4, v___x_465_);
lean_closure_set(v___f_478_, 5, v_toBind_466_);
lean_closure_set(v___f_478_, 6, v___f_477_);
lean_closure_set(v___f_478_, 7, v___x_467_);
lean_closure_set(v___f_478_, 8, v_inst_459_);
lean_closure_set(v___f_478_, 9, v_inst_468_);
lean_closure_set(v___f_478_, 10, v_inst_469_);
lean_closure_set(v___f_478_, 11, v_toMonadRef_470_);
lean_closure_set(v___f_478_, 12, v_inst_471_);
lean_closure_set(v___f_478_, 13, v___x_472_);
lean_closure_set(v___f_478_, 14, v_inst_473_);
lean_closure_set(v___f_478_, 15, v_getEnv_475_);
v___x_479_ = lean_apply_4(v_toBind_466_, lean_box(0), lean_box(0), v_getEnv_475_, v___f_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__13___boxed(lean_object* v_inst_480_, lean_object* v_attrKind_481_, lean_object* v_attr_482_, lean_object* v_toPure_483_, lean_object* v_inst_484_, lean_object* v___f_485_, lean_object* v___x_486_, lean_object* v_toBind_487_, lean_object* v___x_488_, lean_object* v_inst_489_, lean_object* v_inst_490_, lean_object* v_toMonadRef_491_, lean_object* v_inst_492_, lean_object* v___x_493_, lean_object* v_inst_494_, lean_object* v_attrName_495_){
_start:
{
uint8_t v_attrKind_boxed_496_; lean_object* v_res_497_; 
v_attrKind_boxed_496_ = lean_unbox(v_attrKind_481_);
v_res_497_ = l_Lean_Elab_elabAttr___redArg___lam__13(v_inst_480_, v_attrKind_boxed_496_, v_attr_482_, v_toPure_483_, v_inst_484_, v___f_485_, v___x_486_, v_toBind_487_, v___x_488_, v_inst_489_, v_inst_490_, v_toMonadRef_491_, v_inst_492_, v___x_493_, v_inst_494_, v_attrName_495_);
return v_res_497_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__17___closed__4(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__17___closed__3));
v___x_507_ = l_Lean_stringToMessageData(v___x_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__17(lean_object* v_inst_508_, uint8_t v_attrKind_509_, lean_object* v_toPure_510_, lean_object* v_inst_511_, lean_object* v___f_512_, lean_object* v___x_513_, lean_object* v_toBind_514_, lean_object* v___x_515_, lean_object* v_inst_516_, lean_object* v_inst_517_, lean_object* v_toMonadRef_518_, lean_object* v_inst_519_, lean_object* v___x_520_, lean_object* v_inst_521_, lean_object* v_attr_522_){
_start:
{
lean_object* v___x_523_; lean_object* v___f_524_; lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v___x_527_; 
v___x_523_ = lean_box(v_attrKind_509_);
lean_inc_ref(v_inst_521_);
lean_inc(v_toBind_514_);
lean_inc(v___x_513_);
lean_inc_ref(v_inst_511_);
lean_inc(v_toPure_510_);
lean_inc_n(v_attr_522_, 2);
v___f_524_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__13___boxed), 16, 15);
lean_closure_set(v___f_524_, 0, v_inst_508_);
lean_closure_set(v___f_524_, 1, v___x_523_);
lean_closure_set(v___f_524_, 2, v_attr_522_);
lean_closure_set(v___f_524_, 3, v_toPure_510_);
lean_closure_set(v___f_524_, 4, v_inst_511_);
lean_closure_set(v___f_524_, 5, v___f_512_);
lean_closure_set(v___f_524_, 6, v___x_513_);
lean_closure_set(v___f_524_, 7, v_toBind_514_);
lean_closure_set(v___f_524_, 8, v___x_515_);
lean_closure_set(v___f_524_, 9, v_inst_516_);
lean_closure_set(v___f_524_, 10, v_inst_517_);
lean_closure_set(v___f_524_, 11, v_toMonadRef_518_);
lean_closure_set(v___f_524_, 12, v_inst_519_);
lean_closure_set(v___f_524_, 13, v___x_520_);
lean_closure_set(v___f_524_, 14, v_inst_521_);
v___x_525_ = l_Lean_Syntax_getKind(v_attr_522_);
v___x_526_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__17___closed__2));
v___x_527_ = lean_name_eq(v___x_525_, v___x_526_);
if (v___x_527_ == 0)
{
lean_dec(v___x_513_);
if (lean_obj_tag(v___x_525_) == 1)
{
lean_object* v_str_528_; lean_object* v___f_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
lean_dec(v_attr_522_);
lean_dec_ref(v_inst_521_);
lean_dec_ref(v_inst_511_);
v_str_528_ = lean_ctor_get(v___x_525_, 1);
lean_inc_ref(v_str_528_);
lean_dec_ref_known(v___x_525_, 2);
v___f_529_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_529_, 0, v___f_524_);
v___x_530_ = lean_box(0);
v___x_531_ = l_Lean_Name_str___override(v___x_530_, v_str_528_);
v___x_532_ = lean_apply_2(v_toPure_510_, lean_box(0), v___x_531_);
v___x_533_ = lean_apply_4(v_toBind_514_, lean_box(0), lean_box(0), v___x_532_, v___f_529_);
return v___x_533_;
}
else
{
lean_object* v___f_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
lean_dec(v___x_525_);
lean_dec(v_toPure_510_);
v___f_534_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_534_, 0, v___f_524_);
v___x_535_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__17___closed__4, &l_Lean_Elab_elabAttr___redArg___lam__17___closed__4_once, _init_l_Lean_Elab_elabAttr___redArg___lam__17___closed__4);
v___x_536_ = l_Lean_throwErrorAt___redArg(v_inst_511_, v_inst_521_, v_attr_522_, v___x_535_);
v___x_537_ = lean_apply_4(v_toBind_514_, lean_box(0), lean_box(0), v___x_536_, v___f_534_);
return v___x_537_;
}
}
else
{
lean_object* v___f_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
lean_dec(v___x_525_);
lean_dec_ref(v_inst_521_);
lean_dec_ref(v_inst_511_);
v___f_538_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_538_, 0, v___f_524_);
v___x_539_ = l_Lean_Syntax_getArg(v_attr_522_, v___x_513_);
lean_dec(v___x_513_);
lean_dec(v_attr_522_);
v___x_540_ = l_Lean_Syntax_getId(v___x_539_);
lean_dec(v___x_539_);
v___x_541_ = l_Lean_Name_eraseMacroScopes(v___x_540_);
lean_dec(v___x_540_);
v___x_542_ = lean_apply_2(v_toPure_510_, lean_box(0), v___x_541_);
v___x_543_ = lean_apply_4(v_toBind_514_, lean_box(0), lean_box(0), v___x_542_, v___f_538_);
return v___x_543_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___boxed(lean_object* v_inst_544_, lean_object* v_attrKind_545_, lean_object* v_toPure_546_, lean_object* v_inst_547_, lean_object* v___f_548_, lean_object* v___x_549_, lean_object* v_toBind_550_, lean_object* v___x_551_, lean_object* v_inst_552_, lean_object* v_inst_553_, lean_object* v_toMonadRef_554_, lean_object* v_inst_555_, lean_object* v___x_556_, lean_object* v_inst_557_, lean_object* v_attr_558_){
_start:
{
uint8_t v_attrKind_boxed_559_; lean_object* v_res_560_; 
v_attrKind_boxed_559_ = lean_unbox(v_attrKind_545_);
v_res_560_ = l_Lean_Elab_elabAttr___redArg___lam__17(v_inst_544_, v_attrKind_boxed_559_, v_toPure_546_, v_inst_547_, v___f_548_, v___x_549_, v_toBind_550_, v___x_551_, v_inst_552_, v_inst_553_, v_toMonadRef_554_, v_inst_555_, v___x_556_, v_inst_557_, v_attr_558_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__15(lean_object* v_inst_561_, lean_object* v_toPure_562_, lean_object* v_inst_563_, lean_object* v___f_564_, lean_object* v___x_565_, lean_object* v_toBind_566_, lean_object* v___x_567_, lean_object* v_inst_568_, lean_object* v_inst_569_, lean_object* v_toMonadRef_570_, lean_object* v_inst_571_, lean_object* v___x_572_, lean_object* v_inst_573_, lean_object* v_attrInstance_574_, lean_object* v___f_575_, lean_object* v_inst_576_, lean_object* v_inst_577_, lean_object* v_inst_578_, uint8_t v_attrKind_579_){
_start:
{
lean_object* v___x_580_; lean_object* v___f_581_; lean_object* v___x_582_; lean_object* v_attr_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_580_ = lean_box(v_attrKind_579_);
lean_inc_ref(v_inst_573_);
lean_inc(v_inst_571_);
lean_inc_ref(v_inst_569_);
lean_inc_ref(v_inst_568_);
lean_inc(v_toBind_566_);
lean_inc_ref(v_inst_563_);
lean_inc_ref(v_inst_561_);
v___f_581_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__17___boxed), 15, 14);
lean_closure_set(v___f_581_, 0, v_inst_561_);
lean_closure_set(v___f_581_, 1, v___x_580_);
lean_closure_set(v___f_581_, 2, v_toPure_562_);
lean_closure_set(v___f_581_, 3, v_inst_563_);
lean_closure_set(v___f_581_, 4, v___f_564_);
lean_closure_set(v___f_581_, 5, v___x_565_);
lean_closure_set(v___f_581_, 6, v_toBind_566_);
lean_closure_set(v___f_581_, 7, v___x_567_);
lean_closure_set(v___f_581_, 8, v_inst_568_);
lean_closure_set(v___f_581_, 9, v_inst_569_);
lean_closure_set(v___f_581_, 10, v_toMonadRef_570_);
lean_closure_set(v___f_581_, 11, v_inst_571_);
lean_closure_set(v___f_581_, 12, v___x_572_);
lean_closure_set(v___f_581_, 13, v_inst_573_);
v___x_582_ = lean_unsigned_to_nat(1u);
v_attr_583_ = l_Lean_Syntax_getArg(v_attrInstance_574_, v___x_582_);
v___x_584_ = lean_alloc_closure((void*)(l_Lean_expandMacros), 4, 2);
lean_closure_set(v___x_584_, 0, v_attr_583_);
lean_closure_set(v___x_584_, 1, v___f_575_);
v___x_585_ = l_Lean_Elab_liftMacroM___redArg(v_inst_563_, v_inst_576_, v_inst_561_, v_inst_577_, v_inst_573_, v_inst_578_, v_inst_568_, v_inst_569_, v_inst_571_, v___x_584_);
v___x_586_ = lean_apply_4(v_toBind_566_, lean_box(0), lean_box(0), v___x_585_, v___f_581_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__15___boxed(lean_object** _args){
lean_object* v_inst_587_ = _args[0];
lean_object* v_toPure_588_ = _args[1];
lean_object* v_inst_589_ = _args[2];
lean_object* v___f_590_ = _args[3];
lean_object* v___x_591_ = _args[4];
lean_object* v_toBind_592_ = _args[5];
lean_object* v___x_593_ = _args[6];
lean_object* v_inst_594_ = _args[7];
lean_object* v_inst_595_ = _args[8];
lean_object* v_toMonadRef_596_ = _args[9];
lean_object* v_inst_597_ = _args[10];
lean_object* v___x_598_ = _args[11];
lean_object* v_inst_599_ = _args[12];
lean_object* v_attrInstance_600_ = _args[13];
lean_object* v___f_601_ = _args[14];
lean_object* v_inst_602_ = _args[15];
lean_object* v_inst_603_ = _args[16];
lean_object* v_inst_604_ = _args[17];
lean_object* v_attrKind_605_ = _args[18];
_start:
{
uint8_t v_attrKind_boxed_606_; lean_object* v_res_607_; 
v_attrKind_boxed_606_ = lean_unbox(v_attrKind_605_);
v_res_607_ = l_Lean_Elab_elabAttr___redArg___lam__15(v_inst_587_, v_toPure_588_, v_inst_589_, v___f_590_, v___x_591_, v_toBind_592_, v___x_593_, v_inst_594_, v_inst_595_, v_toMonadRef_596_, v_inst_597_, v___x_598_, v_inst_599_, v_attrInstance_600_, v___f_601_, v_inst_602_, v_inst_603_, v_inst_604_, v_attrKind_boxed_606_);
lean_dec(v_attrInstance_600_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_toFunctor_610_ = _args[0];
lean_object* v_toMonadRef_611_ = _args[1];
lean_object* v_toMonadExceptOf_612_ = _args[2];
lean_object* v_inst_613_ = _args[3];
lean_object* v_inst_614_ = _args[4];
lean_object* v_inst_615_ = _args[5];
lean_object* v_inst_616_ = _args[6];
lean_object* v_inst_617_ = _args[7];
lean_object* v_inst_618_ = _args[8];
lean_object* v_inst_619_ = _args[9];
lean_object* v_inst_620_ = _args[10];
lean_object* v_inst_621_ = _args[11];
lean_object* v_inst_622_ = _args[12];
lean_object* v_toBind_623_ = _args[13];
lean_object* v___f_624_ = _args[14];
lean_object* v___f_625_ = _args[15];
lean_object* v_inst_626_ = _args[16];
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_Lean_Elab_elabAttr___redArg___lam__4(v_toFunctor_610_, v_toMonadRef_611_, v_toMonadExceptOf_612_, v_inst_613_, v_inst_614_, v_inst_615_, v_inst_616_, v_inst_617_, v_inst_618_, v_inst_619_, v_inst_620_, v_inst_621_, v_inst_622_, v_toBind_623_, v___f_624_, v___f_625_, v_inst_626_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg(lean_object* v_inst_628_, lean_object* v_inst_629_, lean_object* v_inst_630_, lean_object* v_inst_631_, lean_object* v_inst_632_, lean_object* v_inst_633_, lean_object* v_inst_634_, lean_object* v_inst_635_, lean_object* v_inst_636_, lean_object* v_inst_637_, lean_object* v_attrInstance_638_){
_start:
{
lean_object* v_toApplicative_639_; lean_object* v_toBind_640_; lean_object* v_toMonadExceptOf_641_; lean_object* v_toMonadRef_642_; lean_object* v_toFunctor_643_; lean_object* v_toPure_644_; lean_object* v___f_645_; lean_object* v___f_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___f_653_; lean_object* v___f_654_; lean_object* v___f_655_; lean_object* v___x_656_; uint8_t v___x_657_; lean_object* v___x_658_; 
v_toApplicative_639_ = lean_ctor_get(v_inst_628_, 0);
v_toBind_640_ = lean_ctor_get(v_inst_628_, 1);
v_toMonadExceptOf_641_ = lean_ctor_get(v_inst_631_, 0);
v_toMonadRef_642_ = lean_ctor_get(v_inst_631_, 1);
lean_inc_ref_n(v_toMonadRef_642_, 2);
v_toFunctor_643_ = lean_ctor_get(v_toApplicative_639_, 0);
v_toPure_644_ = lean_ctor_get(v_toApplicative_639_, 1);
v___f_645_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___closed__0));
v___f_646_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___closed__1));
v___x_647_ = lean_box(0);
v___x_648_ = l_Lean_instInhabitedEffectiveImport_default;
v___x_649_ = lean_unsigned_to_nat(0u);
v___x_650_ = l_Lean_Syntax_getArg(v_attrInstance_638_, v___x_649_);
v___x_651_ = lean_alloc_closure((void*)(l_Lean_Elab_toAttributeKind___boxed), 3, 1);
lean_closure_set(v___x_651_, 0, v___x_650_);
lean_inc_n(v_inst_636_, 2);
lean_inc_ref_n(v_inst_635_, 2);
lean_inc_ref_n(v_inst_634_, 2);
lean_inc_ref_n(v_inst_630_, 2);
lean_inc_ref_n(v_inst_631_, 2);
lean_inc_ref_n(v_inst_633_, 2);
lean_inc_ref_n(v_inst_629_, 3);
lean_inc_ref_n(v_inst_632_, 2);
lean_inc_ref_n(v_inst_628_, 3);
v___x_652_ = l_Lean_Elab_liftMacroM___redArg(v_inst_628_, v_inst_632_, v_inst_629_, v_inst_633_, v_inst_631_, v_inst_630_, v_inst_634_, v_inst_635_, v_inst_636_, v___x_651_);
lean_inc_n(v_toPure_644_, 2);
v___f_653_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_653_, 0, v_toPure_644_);
lean_inc_n(v_toBind_640_, 3);
lean_inc(v_inst_637_);
lean_inc_ref(v_toMonadExceptOf_641_);
lean_inc_ref(v_toFunctor_643_);
v___f_654_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__4___boxed), 17, 16);
lean_closure_set(v___f_654_, 0, v_toFunctor_643_);
lean_closure_set(v___f_654_, 1, v_toMonadRef_642_);
lean_closure_set(v___f_654_, 2, v_toMonadExceptOf_641_);
lean_closure_set(v___f_654_, 3, v_inst_628_);
lean_closure_set(v___f_654_, 4, v_inst_629_);
lean_closure_set(v___f_654_, 5, v_inst_630_);
lean_closure_set(v___f_654_, 6, v_inst_631_);
lean_closure_set(v___f_654_, 7, v_inst_632_);
lean_closure_set(v___f_654_, 8, v_inst_633_);
lean_closure_set(v___f_654_, 9, v_inst_634_);
lean_closure_set(v___f_654_, 10, v_inst_635_);
lean_closure_set(v___f_654_, 11, v_inst_636_);
lean_closure_set(v___f_654_, 12, v_inst_637_);
lean_closure_set(v___f_654_, 13, v_toBind_640_);
lean_closure_set(v___f_654_, 14, v___f_646_);
lean_closure_set(v___f_654_, 15, v___f_653_);
v___f_655_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__15___boxed), 19, 18);
lean_closure_set(v___f_655_, 0, v_inst_629_);
lean_closure_set(v___f_655_, 1, v_toPure_644_);
lean_closure_set(v___f_655_, 2, v_inst_628_);
lean_closure_set(v___f_655_, 3, v___f_654_);
lean_closure_set(v___f_655_, 4, v___x_649_);
lean_closure_set(v___f_655_, 5, v_toBind_640_);
lean_closure_set(v___f_655_, 6, v___x_647_);
lean_closure_set(v___f_655_, 7, v_inst_634_);
lean_closure_set(v___f_655_, 8, v_inst_635_);
lean_closure_set(v___f_655_, 9, v_toMonadRef_642_);
lean_closure_set(v___f_655_, 10, v_inst_636_);
lean_closure_set(v___f_655_, 11, v___x_648_);
lean_closure_set(v___f_655_, 12, v_inst_631_);
lean_closure_set(v___f_655_, 13, v_attrInstance_638_);
lean_closure_set(v___f_655_, 14, v___f_645_);
lean_closure_set(v___f_655_, 15, v_inst_632_);
lean_closure_set(v___f_655_, 16, v_inst_633_);
lean_closure_set(v___f_655_, 17, v_inst_630_);
v___x_656_ = lean_apply_4(v_toBind_640_, lean_box(0), lean_box(0), v___x_652_, v___f_655_);
v___x_657_ = 1;
v___x_658_ = l_Lean_withoutExporting___redArg(v_inst_628_, v_inst_629_, v_inst_637_, v___x_656_, v___x_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__4(lean_object* v_toFunctor_659_, lean_object* v_toMonadRef_660_, lean_object* v_toMonadExceptOf_661_, lean_object* v_inst_662_, lean_object* v_inst_663_, lean_object* v_inst_664_, lean_object* v_inst_665_, lean_object* v_inst_666_, lean_object* v_inst_667_, lean_object* v_inst_668_, lean_object* v_inst_669_, lean_object* v_inst_670_, lean_object* v_inst_671_, lean_object* v_toBind_672_, lean_object* v___f_673_, lean_object* v___f_674_, lean_object* v_inst_675_){
_start:
{
lean_object* v_map_676_; lean_object* v_getRef_677_; lean_object* v_withRef_678_; lean_object* v_tryCatch_679_; lean_object* v___x_680_; lean_object* v___f_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v_map_676_ = lean_ctor_get(v_toFunctor_659_, 0);
lean_inc(v_map_676_);
lean_dec_ref(v_toFunctor_659_);
v_getRef_677_ = lean_ctor_get(v_toMonadRef_660_, 0);
lean_inc(v_getRef_677_);
v_withRef_678_ = lean_ctor_get(v_toMonadRef_660_, 1);
lean_inc(v_withRef_678_);
lean_dec_ref(v_toMonadRef_660_);
v_tryCatch_679_ = lean_ctor_get(v_toMonadExceptOf_661_, 1);
lean_inc(v_tryCatch_679_);
lean_dec_ref(v_toMonadExceptOf_661_);
lean_inc(v_inst_675_);
v___x_680_ = l_Lean_Elab_elabAttr___redArg(v_inst_662_, v_inst_663_, v_inst_664_, v_inst_665_, v_inst_666_, v_inst_667_, v_inst_668_, v_inst_669_, v_inst_670_, v_inst_671_, v_inst_675_);
v___f_681_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_681_, 0, v_inst_675_);
lean_closure_set(v___f_681_, 1, v_withRef_678_);
lean_closure_set(v___f_681_, 2, v___x_680_);
v___x_682_ = lean_apply_4(v_toBind_672_, lean_box(0), lean_box(0), v_getRef_677_, v___f_681_);
v___x_683_ = lean_apply_4(v_map_676_, lean_box(0), lean_box(0), v___f_673_, v___x_682_);
v___x_684_ = lean_apply_3(v_tryCatch_679_, lean_box(0), v___x_683_, v___f_674_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr(lean_object* v_m_685_, lean_object* v_inst_686_, lean_object* v_inst_687_, lean_object* v_inst_688_, lean_object* v_inst_689_, lean_object* v_inst_690_, lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_inst_693_, lean_object* v_inst_694_, lean_object* v_inst_695_, lean_object* v_inst_696_, lean_object* v_attrInstance_697_){
_start:
{
lean_object* v___x_698_; 
v___x_698_ = l_Lean_Elab_elabAttr___redArg(v_inst_686_, v_inst_687_, v_inst_688_, v_inst_689_, v_inst_690_, v_inst_691_, v_inst_692_, v_inst_693_, v_inst_694_, v_inst_696_, v_attrInstance_697_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___boxed(lean_object* v_m_699_, lean_object* v_inst_700_, lean_object* v_inst_701_, lean_object* v_inst_702_, lean_object* v_inst_703_, lean_object* v_inst_704_, lean_object* v_inst_705_, lean_object* v_inst_706_, lean_object* v_inst_707_, lean_object* v_inst_708_, lean_object* v_inst_709_, lean_object* v_inst_710_, lean_object* v_attrInstance_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l_Lean_Elab_elabAttr(v_m_699_, v_inst_700_, v_inst_701_, v_inst_702_, v_inst_703_, v_inst_704_, v_inst_705_, v_inst_706_, v_inst_707_, v_inst_708_, v_inst_709_, v_inst_710_, v_attrInstance_711_);
lean_dec(v_inst_709_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__0(lean_object* v_toPure_713_, lean_object* v_p_714_){
_start:
{
lean_object* v_snd_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v_snd_715_ = lean_ctor_get(v_p_714_, 1);
lean_inc(v_snd_715_);
v___x_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_716_, 0, v_snd_715_);
v___x_717_ = lean_apply_2(v_toPure_713_, lean_box(0), v___x_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__0___boxed(lean_object* v_toPure_718_, lean_object* v_p_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l_Lean_Elab_elabAttrs___redArg___lam__0(v_toPure_718_, v_p_719_);
lean_dec_ref(v_p_719_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__1(lean_object* v_a_721_, lean_object* v_withRef_722_, lean_object* v___x_723_, lean_object* v_oldRef_724_){
_start:
{
lean_object* v_ref_725_; lean_object* v___x_726_; 
v_ref_725_ = l_Lean_replaceRef(v_a_721_, v_oldRef_724_);
v___x_726_ = lean_apply_3(v_withRef_722_, lean_box(0), v_ref_725_, v___x_723_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__1___boxed(lean_object* v_a_727_, lean_object* v_withRef_728_, lean_object* v___x_729_, lean_object* v_oldRef_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l_Lean_Elab_elabAttrs___redArg___lam__1(v_a_727_, v_withRef_728_, v___x_729_, v_oldRef_730_);
lean_dec(v_oldRef_730_);
lean_dec(v_a_727_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__2(lean_object* v___y_732_, lean_object* v_toPure_733_, lean_object* v_____do__lift_734_){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; 
v___x_735_ = lean_array_push(v___y_732_, v_____do__lift_734_);
v___x_736_ = lean_box(0);
v___x_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
lean_ctor_set(v___x_737_, 1, v___x_735_);
v___x_738_ = lean_apply_2(v_toPure_733_, lean_box(0), v___x_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__3(lean_object* v___y_739_, lean_object* v_toPure_740_, lean_object* v_____r_741_){
_start:
{
lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_742_, 0, v_____r_741_);
lean_ctor_set(v___x_742_, 1, v___y_739_);
v___x_743_ = lean_apply_2(v_toPure_740_, lean_box(0), v___x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__4(lean_object* v_inst_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_inst_747_, lean_object* v_inst_748_, lean_object* v_toBind_749_, lean_object* v___f_750_, lean_object* v_ex_751_){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = l_Lean_Elab_logException___redArg(v_inst_744_, v_inst_745_, v_inst_746_, v_inst_747_, v_inst_748_, v_ex_751_);
v___x_753_ = lean_apply_4(v_toBind_749_, lean_box(0), lean_box(0), v___x_752_, v___f_750_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__5(lean_object* v_toMonadRef_754_, lean_object* v_toMonadExceptOf_755_, lean_object* v_inst_756_, lean_object* v_inst_757_, lean_object* v_inst_758_, lean_object* v_inst_759_, lean_object* v_inst_760_, lean_object* v_inst_761_, lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_inst_764_, lean_object* v_inst_765_, lean_object* v_toBind_766_, lean_object* v_toPure_767_, lean_object* v_inst_768_, lean_object* v_inst_769_, lean_object* v___f_770_, lean_object* v_a_771_, lean_object* v_x_772_, lean_object* v___y_773_){
_start:
{
lean_object* v_getRef_774_; lean_object* v_withRef_775_; lean_object* v_tryCatch_776_; lean_object* v___x_777_; lean_object* v___f_778_; lean_object* v___x_779_; lean_object* v___f_780_; lean_object* v___f_781_; lean_object* v___f_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v_getRef_774_ = lean_ctor_get(v_toMonadRef_754_, 0);
lean_inc(v_getRef_774_);
v_withRef_775_ = lean_ctor_get(v_toMonadRef_754_, 1);
lean_inc(v_withRef_775_);
lean_dec_ref(v_toMonadRef_754_);
v_tryCatch_776_ = lean_ctor_get(v_toMonadExceptOf_755_, 1);
lean_inc(v_tryCatch_776_);
lean_dec_ref(v_toMonadExceptOf_755_);
lean_inc(v_a_771_);
lean_inc(v_inst_764_);
lean_inc_ref(v_inst_763_);
lean_inc_ref(v_inst_756_);
v___x_777_ = l_Lean_Elab_elabAttr___redArg(v_inst_756_, v_inst_757_, v_inst_758_, v_inst_759_, v_inst_760_, v_inst_761_, v_inst_762_, v_inst_763_, v_inst_764_, v_inst_765_, v_a_771_);
v___f_778_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_778_, 0, v_a_771_);
lean_closure_set(v___f_778_, 1, v_withRef_775_);
lean_closure_set(v___f_778_, 2, v___x_777_);
lean_inc_n(v_toBind_766_, 3);
v___x_779_ = lean_apply_4(v_toBind_766_, lean_box(0), lean_box(0), v_getRef_774_, v___f_778_);
lean_inc(v_toPure_767_);
lean_inc_ref(v___y_773_);
v___f_780_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__2), 3, 2);
lean_closure_set(v___f_780_, 0, v___y_773_);
lean_closure_set(v___f_780_, 1, v_toPure_767_);
v___f_781_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__3), 3, 2);
lean_closure_set(v___f_781_, 0, v___y_773_);
lean_closure_set(v___f_781_, 1, v_toPure_767_);
v___f_782_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__4), 8, 7);
lean_closure_set(v___f_782_, 0, v_inst_756_);
lean_closure_set(v___f_782_, 1, v_inst_768_);
lean_closure_set(v___f_782_, 2, v_inst_764_);
lean_closure_set(v___f_782_, 3, v_inst_763_);
lean_closure_set(v___f_782_, 4, v_inst_769_);
lean_closure_set(v___f_782_, 5, v_toBind_766_);
lean_closure_set(v___f_782_, 6, v___f_781_);
v___x_783_ = lean_apply_4(v_toBind_766_, lean_box(0), lean_box(0), v___x_779_, v___f_780_);
v___x_784_ = lean_apply_3(v_tryCatch_776_, lean_box(0), v___x_783_, v___f_782_);
v___x_785_ = lean_apply_4(v_toBind_766_, lean_box(0), lean_box(0), v___x_784_, v___f_770_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__5___boxed(lean_object** _args){
lean_object* v_toMonadRef_786_ = _args[0];
lean_object* v_toMonadExceptOf_787_ = _args[1];
lean_object* v_inst_788_ = _args[2];
lean_object* v_inst_789_ = _args[3];
lean_object* v_inst_790_ = _args[4];
lean_object* v_inst_791_ = _args[5];
lean_object* v_inst_792_ = _args[6];
lean_object* v_inst_793_ = _args[7];
lean_object* v_inst_794_ = _args[8];
lean_object* v_inst_795_ = _args[9];
lean_object* v_inst_796_ = _args[10];
lean_object* v_inst_797_ = _args[11];
lean_object* v_toBind_798_ = _args[12];
lean_object* v_toPure_799_ = _args[13];
lean_object* v_inst_800_ = _args[14];
lean_object* v_inst_801_ = _args[15];
lean_object* v___f_802_ = _args[16];
lean_object* v_a_803_ = _args[17];
lean_object* v_x_804_ = _args[18];
lean_object* v___y_805_ = _args[19];
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l_Lean_Elab_elabAttrs___redArg___lam__5(v_toMonadRef_786_, v_toMonadExceptOf_787_, v_inst_788_, v_inst_789_, v_inst_790_, v_inst_791_, v_inst_792_, v_inst_793_, v_inst_794_, v_inst_795_, v_inst_796_, v_inst_797_, v_toBind_798_, v_toPure_799_, v_inst_800_, v_inst_801_, v___f_802_, v_a_803_, v_x_804_, v___y_805_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__6(lean_object* v_toPure_807_, lean_object* v_____s_808_){
_start:
{
lean_object* v___x_809_; 
v___x_809_ = lean_apply_2(v_toPure_807_, lean_box(0), v_____s_808_);
return v___x_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg(lean_object* v_inst_810_, lean_object* v_inst_811_, lean_object* v_inst_812_, lean_object* v_inst_813_, lean_object* v_inst_814_, lean_object* v_inst_815_, lean_object* v_inst_816_, lean_object* v_inst_817_, lean_object* v_inst_818_, lean_object* v_inst_819_, lean_object* v_inst_820_, lean_object* v_inst_821_, lean_object* v_attrInstances_822_){
_start:
{
lean_object* v_toApplicative_823_; lean_object* v_toBind_824_; lean_object* v_toMonadExceptOf_825_; lean_object* v_toMonadRef_826_; lean_object* v_toPure_827_; lean_object* v_attrs_828_; lean_object* v___f_829_; lean_object* v___f_830_; lean_object* v___f_831_; size_t v_sz_832_; size_t v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; 
v_toApplicative_823_ = lean_ctor_get(v_inst_810_, 0);
v_toBind_824_ = lean_ctor_get(v_inst_810_, 1);
lean_inc_n(v_toBind_824_, 2);
v_toMonadExceptOf_825_ = lean_ctor_get(v_inst_813_, 0);
lean_inc_ref(v_toMonadExceptOf_825_);
v_toMonadRef_826_ = lean_ctor_get(v_inst_813_, 1);
lean_inc_ref(v_toMonadRef_826_);
v_toPure_827_ = lean_ctor_get(v_toApplicative_823_, 1);
v_attrs_828_ = ((lean_object*)(l_Lean_Elab_instInhabitedAttribute_default___closed__0));
lean_inc_n(v_toPure_827_, 3);
v___f_829_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_829_, 0, v_toPure_827_);
lean_inc_ref(v_inst_810_);
v___f_830_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__5___boxed), 20, 17);
lean_closure_set(v___f_830_, 0, v_toMonadRef_826_);
lean_closure_set(v___f_830_, 1, v_toMonadExceptOf_825_);
lean_closure_set(v___f_830_, 2, v_inst_810_);
lean_closure_set(v___f_830_, 3, v_inst_811_);
lean_closure_set(v___f_830_, 4, v_inst_812_);
lean_closure_set(v___f_830_, 5, v_inst_813_);
lean_closure_set(v___f_830_, 6, v_inst_814_);
lean_closure_set(v___f_830_, 7, v_inst_815_);
lean_closure_set(v___f_830_, 8, v_inst_816_);
lean_closure_set(v___f_830_, 9, v_inst_817_);
lean_closure_set(v___f_830_, 10, v_inst_818_);
lean_closure_set(v___f_830_, 11, v_inst_821_);
lean_closure_set(v___f_830_, 12, v_toBind_824_);
lean_closure_set(v___f_830_, 13, v_toPure_827_);
lean_closure_set(v___f_830_, 14, v_inst_819_);
lean_closure_set(v___f_830_, 15, v_inst_820_);
lean_closure_set(v___f_830_, 16, v___f_829_);
v___f_831_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__6), 2, 1);
lean_closure_set(v___f_831_, 0, v_toPure_827_);
v_sz_832_ = lean_array_size(v_attrInstances_822_);
v___x_833_ = ((size_t)0ULL);
v___x_834_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_810_, v_attrInstances_822_, v___f_830_, v_sz_832_, v___x_833_, v_attrs_828_);
v___x_835_ = lean_apply_4(v_toBind_824_, lean_box(0), lean_box(0), v___x_834_, v___f_831_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs(lean_object* v_m_836_, lean_object* v_inst_837_, lean_object* v_inst_838_, lean_object* v_inst_839_, lean_object* v_inst_840_, lean_object* v_inst_841_, lean_object* v_inst_842_, lean_object* v_inst_843_, lean_object* v_inst_844_, lean_object* v_inst_845_, lean_object* v_inst_846_, lean_object* v_inst_847_, lean_object* v_inst_848_, lean_object* v_attrInstances_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l_Lean_Elab_elabAttrs___redArg(v_inst_837_, v_inst_838_, v_inst_839_, v_inst_840_, v_inst_841_, v_inst_842_, v_inst_843_, v_inst_844_, v_inst_845_, v_inst_846_, v_inst_847_, v_inst_848_, v_attrInstances_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__0(lean_object* v_stx_851_, lean_object* v_x_852_){
_start:
{
uint8_t v_kind_853_; lean_object* v_name_854_; lean_object* v_stx_855_; lean_object* v_forwarded_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_864_; 
v_kind_853_ = lean_ctor_get_uint8(v_x_852_, sizeof(void*)*4);
v_name_854_ = lean_ctor_get(v_x_852_, 0);
v_stx_855_ = lean_ctor_get(v_x_852_, 1);
v_forwarded_856_ = lean_ctor_get(v_x_852_, 3);
v_isSharedCheck_864_ = !lean_is_exclusive(v_x_852_);
if (v_isSharedCheck_864_ == 0)
{
lean_object* v_unused_865_; 
v_unused_865_ = lean_ctor_get(v_x_852_, 2);
lean_dec(v_unused_865_);
v___x_858_ = v_x_852_;
v_isShared_859_ = v_isSharedCheck_864_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_forwarded_856_);
lean_inc(v_stx_855_);
lean_inc(v_name_854_);
lean_dec(v_x_852_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_864_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v___x_860_; lean_object* v___x_862_; 
v___x_860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_860_, 0, v_stx_851_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 2, v___x_860_);
v___x_862_ = v___x_858_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_name_854_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v_stx_855_);
lean_ctor_set(v_reuseFailAlloc_863_, 2, v___x_860_);
lean_ctor_set(v_reuseFailAlloc_863_, 3, v_forwarded_856_);
lean_ctor_set_uint8(v_reuseFailAlloc_863_, sizeof(void*)*4, v_kind_853_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1(lean_object* v___f_885_, lean_object* v_toPure_886_, lean_object* v_____do__lift_887_){
_start:
{
lean_object* v___x_888_; size_t v_sz_889_; size_t v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_888_ = ((lean_object*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__9));
v_sz_889_ = lean_array_size(v_____do__lift_887_);
v___x_890_ = ((size_t)0ULL);
v___x_891_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_888_, v___f_885_, v_sz_889_, v___x_890_, v_____do__lift_887_);
v___x_892_ = lean_apply_2(v_toPure_886_, lean_box(0), v___x_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg(lean_object* v_inst_893_, lean_object* v_inst_894_, lean_object* v_inst_895_, lean_object* v_inst_896_, lean_object* v_inst_897_, lean_object* v_inst_898_, lean_object* v_inst_899_, lean_object* v_inst_900_, lean_object* v_inst_901_, lean_object* v_inst_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_stx_905_){
_start:
{
lean_object* v_toApplicative_906_; lean_object* v_toBind_907_; lean_object* v_toPure_908_; lean_object* v___f_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___f_914_; lean_object* v___x_915_; 
v_toApplicative_906_ = lean_ctor_get(v_inst_893_, 0);
v_toBind_907_ = lean_ctor_get(v_inst_893_, 1);
lean_inc(v_toBind_907_);
v_toPure_908_ = lean_ctor_get(v_toApplicative_906_, 1);
lean_inc(v_toPure_908_);
lean_inc(v_stx_905_);
v___f_909_ = lean_alloc_closure((void*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__0), 2, 1);
lean_closure_set(v___f_909_, 0, v_stx_905_);
v___x_910_ = lean_unsigned_to_nat(1u);
v___x_911_ = l_Lean_Syntax_getArg(v_stx_905_, v___x_910_);
lean_dec(v_stx_905_);
v___x_912_ = l_Lean_Syntax_getSepArgs(v___x_911_);
lean_dec(v___x_911_);
v___x_913_ = l_Lean_Elab_elabAttrs___redArg(v_inst_893_, v_inst_894_, v_inst_895_, v_inst_896_, v_inst_897_, v_inst_898_, v_inst_899_, v_inst_900_, v_inst_901_, v_inst_902_, v_inst_903_, v_inst_904_, v___x_912_);
v___f_914_ = lean_alloc_closure((void*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__1), 3, 2);
lean_closure_set(v___f_914_, 0, v___f_909_);
lean_closure_set(v___f_914_, 1, v_toPure_908_);
v___x_915_ = lean_apply_4(v_toBind_907_, lean_box(0), lean_box(0), v___x_913_, v___f_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs(lean_object* v_m_916_, lean_object* v_inst_917_, lean_object* v_inst_918_, lean_object* v_inst_919_, lean_object* v_inst_920_, lean_object* v_inst_921_, lean_object* v_inst_922_, lean_object* v_inst_923_, lean_object* v_inst_924_, lean_object* v_inst_925_, lean_object* v_inst_926_, lean_object* v_inst_927_, lean_object* v_inst_928_, lean_object* v_stx_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l_Lean_Elab_elabDeclAttrs___redArg(v_inst_917_, v_inst_918_, v_inst_919_, v_inst_920_, v_inst_921_, v_inst_922_, v_inst_923_, v_inst_924_, v_inst_925_, v_inst_926_, v_inst_927_, v_inst_928_, v_stx_929_);
return v___x_930_;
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
