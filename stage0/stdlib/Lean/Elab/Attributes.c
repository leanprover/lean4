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
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_recordExtraModUseFromDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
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
static lean_object* _init_l_Lean_Elab_instToFormatAttribute___lam__0___closed__2(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__0));
v___x_49_ = lean_string_length(v___x_48_);
return v___x_49_;
}
}
static lean_object* _init_l_Lean_Elab_instToFormatAttribute___lam__0___closed__3(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = lean_obj_once(&l_Lean_Elab_instToFormatAttribute___lam__0___closed__2, &l_Lean_Elab_instToFormatAttribute___lam__0___closed__2_once, _init_l_Lean_Elab_instToFormatAttribute___lam__0___closed__2);
v___x_51_ = lean_nat_to_int(v___x_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instToFormatAttribute___lam__0(lean_object* v_attr_59_){
_start:
{
uint8_t v_kind_60_; lean_object* v_name_61_; lean_object* v_stx_62_; lean_object* v___y_64_; 
v_kind_60_ = lean_ctor_get_uint8(v_attr_59_, sizeof(void*)*4);
v_name_61_ = lean_ctor_get(v_attr_59_, 0);
lean_inc(v_name_61_);
v_stx_62_ = lean_ctor_get(v_attr_59_, 1);
lean_inc(v_stx_62_);
lean_dec_ref(v_attr_59_);
switch(v_kind_60_)
{
case 0:
{
lean_object* v___x_86_; 
v___x_86_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__6));
v___y_64_ = v___x_86_;
goto v___jp_63_;
}
case 1:
{
lean_object* v___x_87_; 
v___x_87_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__7));
v___y_64_ = v___x_87_;
goto v___jp_63_;
}
default: 
{
lean_object* v___x_88_; 
v___x_88_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__8));
v___y_64_ = v___x_88_;
goto v___jp_63_;
}
}
v___jp_63_:
{
lean_object* v___x_65_; uint8_t v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; uint8_t v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; uint8_t v___x_84_; lean_object* v___x_85_; 
lean_inc_ref(v___y_64_);
v___x_65_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_65_, 0, v___y_64_);
v___x_66_ = 1;
v___x_67_ = l_Lean_Name_toString(v_name_61_, v___x_66_);
v___x_68_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_68_, 0, v___x_67_);
v___x_69_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_69_, 0, v___x_65_);
lean_ctor_set(v___x_69_, 1, v___x_68_);
v___x_70_ = lean_box(0);
v___x_71_ = 0;
v___x_72_ = l_Lean_Syntax_formatStx(v_stx_62_, v___x_70_, v___x_71_);
v___x_73_ = l_Std_Format_defWidth;
v___x_74_ = lean_unsigned_to_nat(0u);
v___x_75_ = l_Std_Format_pretty(v___x_72_, v___x_73_, v___x_74_, v___x_74_);
v___x_76_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
v___x_77_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_69_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = lean_obj_once(&l_Lean_Elab_instToFormatAttribute___lam__0___closed__3, &l_Lean_Elab_instToFormatAttribute___lam__0___closed__3_once, _init_l_Lean_Elab_instToFormatAttribute___lam__0___closed__3);
v___x_79_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__4));
v___x_80_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
lean_ctor_set(v___x_80_, 1, v___x_77_);
v___x_81_ = ((lean_object*)(l_Lean_Elab_instToFormatAttribute___lam__0___closed__5));
v___x_82_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_80_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
v___x_83_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_78_);
lean_ctor_set(v___x_83_, 1, v___x_82_);
v___x_84_ = 0;
v___x_85_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_85_, 0, v___x_83_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*1, v___x_84_);
return v___x_85_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_toAttributeKind(lean_object* v_attrKindStx_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = l_Lean_Syntax_getArg(v_attrKindStx_101_, v___x_104_);
v___x_106_ = l_Lean_Syntax_isNone(v___x_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_107_ = l_Lean_Syntax_getArg(v___x_105_, v___x_104_);
lean_dec(v___x_105_);
v___x_108_ = l_Lean_Syntax_getKind(v___x_107_);
v___x_109_ = ((lean_object*)(l_Lean_Elab_toAttributeKind___closed__4));
v___x_110_ = lean_name_eq(v___x_108_, v___x_109_);
lean_dec(v___x_108_);
if (v___x_110_ == 0)
{
uint8_t v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_111_ = 1;
v___x_112_ = lean_box(v___x_111_);
v___x_113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
lean_ctor_set(v___x_113_, 1, v_a_103_);
return v___x_113_;
}
else
{
lean_object* v___x_114_; 
v___x_114_ = l_Lean_Macro_getCurrNamespace(v_a_102_, v_a_103_);
if (lean_obj_tag(v___x_114_) == 0)
{
lean_object* v_a_115_; lean_object* v_a_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_132_; 
v_a_115_ = lean_ctor_get(v___x_114_, 0);
v_a_116_ = lean_ctor_get(v___x_114_, 1);
v_isSharedCheck_132_ = !lean_is_exclusive(v___x_114_);
if (v_isSharedCheck_132_ == 0)
{
v___x_118_ = v___x_114_;
v_isShared_119_ = v_isSharedCheck_132_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_a_116_);
lean_inc(v_a_115_);
lean_dec(v___x_114_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_132_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
uint8_t v___x_120_; 
v___x_120_ = l_Lean_Name_isAnonymous(v_a_115_);
lean_dec(v_a_115_);
if (v___x_120_ == 0)
{
uint8_t v___x_121_; lean_object* v___x_122_; lean_object* v___x_124_; 
v___x_121_ = 2;
v___x_122_ = lean_box(v___x_121_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 0, v___x_122_);
v___x_124_ = v___x_118_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_122_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_a_116_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
else
{
lean_object* v_ref_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_130_; 
v_ref_126_ = lean_ctor_get(v_a_102_, 5);
v___x_127_ = ((lean_object*)(l_Lean_Elab_toAttributeKind___closed__5));
lean_inc(v_ref_126_);
v___x_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_128_, 0, v_ref_126_);
lean_ctor_set(v___x_128_, 1, v___x_127_);
if (v_isShared_119_ == 0)
{
lean_ctor_set_tag(v___x_118_, 1);
lean_ctor_set(v___x_118_, 0, v___x_128_);
v___x_130_ = v___x_118_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_128_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_a_116_);
v___x_130_ = v_reuseFailAlloc_131_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
return v___x_130_;
}
}
}
}
else
{
lean_object* v_a_133_; lean_object* v_a_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_141_; 
v_a_133_ = lean_ctor_get(v___x_114_, 0);
v_a_134_ = lean_ctor_get(v___x_114_, 1);
v_isSharedCheck_141_ = !lean_is_exclusive(v___x_114_);
if (v_isSharedCheck_141_ == 0)
{
v___x_136_ = v___x_114_;
v_isShared_137_ = v_isSharedCheck_141_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_a_134_);
lean_inc(v_a_133_);
lean_dec(v___x_114_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_141_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___x_139_; 
if (v_isShared_137_ == 0)
{
v___x_139_ = v___x_136_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v_a_133_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_a_134_);
v___x_139_ = v_reuseFailAlloc_140_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
return v___x_139_;
}
}
}
}
}
else
{
uint8_t v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
lean_dec(v___x_105_);
v___x_142_ = 0;
v___x_143_ = lean_box(v___x_142_);
v___x_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
lean_ctor_set(v___x_144_, 1, v_a_103_);
return v___x_144_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_toAttributeKind___boxed(lean_object* v_attrKindStx_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_Elab_toAttributeKind(v_attrKindStx_145_, v_a_146_, v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_attrKindStx_145_);
return v_res_148_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_elabAttr___redArg___lam__0(lean_object* v_k_179_){
_start:
{
lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_180_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__0___closed__1));
v___x_181_ = lean_name_eq(v_k_179_, v___x_180_);
if (v___x_181_ == 0)
{
uint8_t v___x_182_; 
v___x_182_ = 1;
return v___x_182_;
}
else
{
uint8_t v___x_183_; 
v___x_183_ = 0;
return v___x_183_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__0___boxed(lean_object* v_k_184_){
_start:
{
uint8_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Lean_Elab_elabAttr___redArg___lam__0(v_k_184_);
lean_dec(v_k_184_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__1(lean_object* v_val_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_188_, 0, v_val_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__2(lean_object* v_toPure_189_, lean_object* v_x_190_){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = lean_box(0);
v___x_192_ = lean_apply_2(v_toPure_189_, lean_box(0), v___x_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__2___boxed(lean_object* v_toPure_193_, lean_object* v_x_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_Lean_Elab_elabAttr___redArg___lam__2(v_toPure_193_, v_x_194_);
lean_dec_ref(v_x_194_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__3(lean_object* v_inst_196_, lean_object* v_withRef_197_, lean_object* v___x_198_, lean_object* v_oldRef_199_){
_start:
{
lean_object* v_ref_200_; lean_object* v___x_201_; 
v_ref_200_ = l_Lean_replaceRef(v_inst_196_, v_oldRef_199_);
v___x_201_ = lean_apply_3(v_withRef_197_, lean_box(0), v_ref_200_, v___x_198_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__3___boxed(lean_object* v_inst_202_, lean_object* v_withRef_203_, lean_object* v___x_204_, lean_object* v_oldRef_205_){
_start:
{
lean_object* v_res_206_; 
v_res_206_ = l_Lean_Elab_elabAttr___redArg___lam__3(v_inst_202_, v_withRef_203_, v___x_204_, v_oldRef_205_);
lean_dec(v_oldRef_205_);
lean_dec(v_inst_202_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__14(lean_object* v___f_207_, lean_object* v_attrName_208_){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = lean_apply_1(v___f_207_, v_attrName_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__7(lean_object* v___f_210_, lean_object* v_____r_211_){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = lean_apply_1(v___f_210_, v_____r_211_);
return v___x_212_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__1(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__10___closed__0));
v___x_215_ = l_Lean_stringToMessageData(v___x_214_);
return v___x_215_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__3(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__10___closed__2));
v___x_218_ = l_Lean_stringToMessageData(v___x_217_);
return v___x_218_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__5(void){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_220_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__10___closed__4));
v___x_221_ = l_Lean_stringToMessageData(v___x_220_);
return v___x_221_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__7(void){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__10___closed__6));
v___x_224_ = l_Lean_stringToMessageData(v___x_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__10(lean_object* v___f_225_, lean_object* v_val_226_, lean_object* v___x_227_, lean_object* v_attrName_228_, lean_object* v_inst_229_, lean_object* v_inst_230_, lean_object* v_toBind_231_, lean_object* v___f_232_, lean_object* v_env_233_){
_start:
{
lean_object* v___x_237_; lean_object* v_modules_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_237_ = l_Lean_Environment_header(v_env_233_);
v_modules_238_ = lean_ctor_get(v___x_237_, 3);
lean_inc_ref(v_modules_238_);
lean_dec_ref(v___x_237_);
v___x_239_ = lean_array_get_size(v_modules_238_);
v___x_240_ = lean_nat_dec_lt(v_val_226_, v___x_239_);
if (v___x_240_ == 0)
{
lean_dec_ref(v_modules_238_);
lean_dec(v___f_232_);
lean_dec(v_toBind_231_);
lean_dec_ref(v_inst_230_);
lean_dec_ref(v_inst_229_);
lean_dec(v_attrName_228_);
goto v___jp_234_;
}
else
{
lean_object* v___x_241_; uint8_t v_hasData_242_; 
v___x_241_ = lean_array_fget_borrowed(v_modules_238_, v_val_226_);
v_hasData_242_ = lean_ctor_get_uint8(v___x_241_, sizeof(void*)*1 + 1);
if (v_hasData_242_ == 0)
{
lean_object* v___x_243_; lean_object* v_toImport_244_; lean_object* v_module_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
lean_dec(v___f_225_);
v___x_243_ = lean_array_get(v___x_227_, v_modules_238_, v_val_226_);
lean_dec_ref(v_modules_238_);
v_toImport_244_ = lean_ctor_get(v___x_243_, 0);
lean_inc_ref(v_toImport_244_);
lean_dec(v___x_243_);
v_module_245_ = lean_ctor_get(v_toImport_244_, 0);
lean_inc(v_module_245_);
lean_dec_ref(v_toImport_244_);
v___x_246_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__1, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__1_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__1);
v___x_247_ = l_Lean_MessageData_ofName(v_attrName_228_);
v___x_248_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_248_, 0, v___x_246_);
lean_ctor_set(v___x_248_, 1, v___x_247_);
v___x_249_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__3, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__3_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__3);
v___x_250_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_250_, 0, v___x_248_);
lean_ctor_set(v___x_250_, 1, v___x_249_);
v___x_251_ = l_Lean_MessageData_ofName(v_module_245_);
lean_inc_ref(v___x_251_);
v___x_252_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_250_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
v___x_253_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__5, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__5_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__5);
v___x_254_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_252_);
lean_ctor_set(v___x_254_, 1, v___x_253_);
v___x_255_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
lean_ctor_set(v___x_255_, 1, v___x_251_);
v___x_256_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__10___closed__7, &l_Lean_Elab_elabAttr___redArg___lam__10___closed__7_once, _init_l_Lean_Elab_elabAttr___redArg___lam__10___closed__7);
v___x_257_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_255_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
v___x_258_ = l_Lean_throwError___redArg(v_inst_229_, v_inst_230_, v___x_257_);
v___x_259_ = lean_apply_4(v_toBind_231_, lean_box(0), lean_box(0), v___x_258_, v___f_232_);
return v___x_259_;
}
else
{
lean_dec_ref(v_modules_238_);
lean_dec(v___f_232_);
lean_dec(v_toBind_231_);
lean_dec_ref(v_inst_230_);
lean_dec_ref(v_inst_229_);
lean_dec(v_attrName_228_);
goto v___jp_234_;
}
}
v___jp_234_:
{
lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_235_ = lean_box(0);
v___x_236_ = lean_apply_1(v___f_225_, v___x_235_);
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__10___boxed(lean_object* v___f_260_, lean_object* v_val_261_, lean_object* v___x_262_, lean_object* v_attrName_263_, lean_object* v_inst_264_, lean_object* v_inst_265_, lean_object* v_toBind_266_, lean_object* v___f_267_, lean_object* v_env_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Lean_Elab_elabAttr___redArg___lam__10(v___f_260_, v_val_261_, v___x_262_, v_attrName_263_, v_inst_264_, v_inst_265_, v_toBind_266_, v___f_267_, v_env_268_);
lean_dec_ref(v_env_268_);
lean_dec_ref(v___x_262_);
lean_dec(v_val_261_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__9(lean_object* v_ref_270_, lean_object* v___f_271_, lean_object* v___x_272_, lean_object* v_attrName_273_, lean_object* v_inst_274_, lean_object* v_inst_275_, lean_object* v_toBind_276_, lean_object* v___f_277_, lean_object* v_getEnv_278_, lean_object* v_____do__lift_279_){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_279_, v_ref_270_);
if (lean_obj_tag(v___x_280_) == 1)
{
lean_object* v_val_281_; lean_object* v___f_282_; lean_object* v___x_283_; 
v_val_281_ = lean_ctor_get(v___x_280_, 0);
lean_inc(v_val_281_);
lean_dec_ref_known(v___x_280_, 1);
lean_inc(v_toBind_276_);
v___f_282_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__10___boxed), 9, 8);
lean_closure_set(v___f_282_, 0, v___f_271_);
lean_closure_set(v___f_282_, 1, v_val_281_);
lean_closure_set(v___f_282_, 2, v___x_272_);
lean_closure_set(v___f_282_, 3, v_attrName_273_);
lean_closure_set(v___f_282_, 4, v_inst_274_);
lean_closure_set(v___f_282_, 5, v_inst_275_);
lean_closure_set(v___f_282_, 6, v_toBind_276_);
lean_closure_set(v___f_282_, 7, v___f_277_);
v___x_283_ = lean_apply_4(v_toBind_276_, lean_box(0), lean_box(0), v_getEnv_278_, v___f_282_);
return v___x_283_;
}
else
{
lean_object* v___x_284_; lean_object* v___x_285_; 
lean_dec(v___x_280_);
lean_dec(v_getEnv_278_);
lean_dec(v___f_277_);
lean_dec(v_toBind_276_);
lean_dec_ref(v_inst_275_);
lean_dec_ref(v_inst_274_);
lean_dec(v_attrName_273_);
lean_dec_ref(v___x_272_);
v___x_284_ = lean_box(0);
v___x_285_ = lean_apply_1(v___f_271_, v___x_284_);
return v___x_285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__9___boxed(lean_object* v_ref_286_, lean_object* v___f_287_, lean_object* v___x_288_, lean_object* v_attrName_289_, lean_object* v_inst_290_, lean_object* v_inst_291_, lean_object* v_toBind_292_, lean_object* v___f_293_, lean_object* v_getEnv_294_, lean_object* v_____do__lift_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Lean_Elab_elabAttr___redArg___lam__9(v_ref_286_, v___f_287_, v___x_288_, v_attrName_289_, v_inst_290_, v_inst_291_, v_toBind_292_, v___f_293_, v_getEnv_294_, v_____do__lift_295_);
lean_dec_ref(v_____do__lift_295_);
lean_dec(v_ref_286_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__8(lean_object* v_inst_297_, lean_object* v_inst_298_, lean_object* v_inst_299_, lean_object* v_inst_300_, lean_object* v_toMonadRef_301_, lean_object* v_inst_302_, lean_object* v_ref_303_, uint8_t v___x_304_, lean_object* v_toBind_305_, lean_object* v___f_306_, lean_object* v_____r_307_){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_308_ = l_Lean_recordExtraModUseFromDecl___redArg(v_inst_297_, v_inst_298_, v_inst_299_, v_inst_300_, v_toMonadRef_301_, v_inst_302_, v_ref_303_, v___x_304_);
v___x_309_ = lean_apply_4(v_toBind_305_, lean_box(0), lean_box(0), v___x_308_, v___f_306_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__8___boxed(lean_object* v_inst_310_, lean_object* v_inst_311_, lean_object* v_inst_312_, lean_object* v_inst_313_, lean_object* v_toMonadRef_314_, lean_object* v_inst_315_, lean_object* v_ref_316_, lean_object* v___x_317_, lean_object* v_toBind_318_, lean_object* v___f_319_, lean_object* v_____r_320_){
_start:
{
uint8_t v___x_1300__boxed_321_; lean_object* v_res_322_; 
v___x_1300__boxed_321_ = lean_unbox(v___x_317_);
v_res_322_ = l_Lean_Elab_elabAttr___redArg___lam__8(v_inst_310_, v_inst_311_, v_inst_312_, v_inst_313_, v_toMonadRef_314_, v_inst_315_, v_ref_316_, v___x_1300__boxed_321_, v_toBind_318_, v___f_319_, v_____r_320_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__11(lean_object* v_a_323_, lean_object* v___x_324_, lean_object* v___f_325_, lean_object* v_inst_326_, lean_object* v_inst_327_, lean_object* v_inst_328_, lean_object* v_inst_329_, lean_object* v_toMonadRef_330_, lean_object* v_inst_331_, lean_object* v_toBind_332_, lean_object* v___f_333_, lean_object* v___x_334_, lean_object* v_attrName_335_, lean_object* v_inst_336_, lean_object* v_getEnv_337_, lean_object* v_____do__lift_338_){
_start:
{
lean_object* v_toAttributeImplCore_339_; lean_object* v_ref_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v_toAttributeImplCore_339_ = lean_ctor_get(v_a_323_, 0);
lean_inc_ref(v_toAttributeImplCore_339_);
lean_dec_ref(v_a_323_);
v_ref_340_ = lean_ctor_get(v_toAttributeImplCore_339_, 0);
lean_inc_n(v_ref_340_, 2);
lean_dec_ref(v_toAttributeImplCore_339_);
v___x_341_ = l_Lean_regularInitAttr;
v___x_342_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_324_, v___x_341_, v_____do__lift_338_, v_ref_340_);
if (lean_obj_tag(v___x_342_) == 0)
{
lean_object* v___x_343_; lean_object* v___x_344_; 
lean_dec(v_ref_340_);
lean_dec(v_getEnv_337_);
lean_dec_ref(v_inst_336_);
lean_dec(v_attrName_335_);
lean_dec_ref(v___x_334_);
lean_dec(v___f_333_);
lean_dec(v_toBind_332_);
lean_dec(v_inst_331_);
lean_dec_ref(v_toMonadRef_330_);
lean_dec_ref(v_inst_329_);
lean_dec_ref(v_inst_328_);
lean_dec_ref(v_inst_327_);
lean_dec_ref(v_inst_326_);
v___x_343_ = lean_box(0);
v___x_344_ = lean_apply_1(v___f_325_, v___x_343_);
return v___x_344_;
}
else
{
uint8_t v___x_345_; lean_object* v___x_346_; lean_object* v___f_347_; lean_object* v___f_348_; lean_object* v___f_349_; lean_object* v___x_350_; 
lean_dec_ref_known(v___x_342_, 1);
lean_dec(v___f_325_);
v___x_345_ = 1;
v___x_346_ = lean_box(v___x_345_);
lean_inc_n(v_toBind_332_, 2);
lean_inc(v_ref_340_);
lean_inc_ref(v_inst_326_);
v___f_347_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_347_, 0, v_inst_326_);
lean_closure_set(v___f_347_, 1, v_inst_327_);
lean_closure_set(v___f_347_, 2, v_inst_328_);
lean_closure_set(v___f_347_, 3, v_inst_329_);
lean_closure_set(v___f_347_, 4, v_toMonadRef_330_);
lean_closure_set(v___f_347_, 5, v_inst_331_);
lean_closure_set(v___f_347_, 6, v_ref_340_);
lean_closure_set(v___f_347_, 7, v___x_346_);
lean_closure_set(v___f_347_, 8, v_toBind_332_);
lean_closure_set(v___f_347_, 9, v___f_333_);
lean_inc_ref(v___f_347_);
v___f_348_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__7), 2, 1);
lean_closure_set(v___f_348_, 0, v___f_347_);
lean_inc(v_getEnv_337_);
v___f_349_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__9___boxed), 10, 9);
lean_closure_set(v___f_349_, 0, v_ref_340_);
lean_closure_set(v___f_349_, 1, v___f_347_);
lean_closure_set(v___f_349_, 2, v___x_334_);
lean_closure_set(v___f_349_, 3, v_attrName_335_);
lean_closure_set(v___f_349_, 4, v_inst_326_);
lean_closure_set(v___f_349_, 5, v_inst_336_);
lean_closure_set(v___f_349_, 6, v_toBind_332_);
lean_closure_set(v___f_349_, 7, v___f_348_);
lean_closure_set(v___f_349_, 8, v_getEnv_337_);
v___x_350_ = lean_apply_4(v_toBind_332_, lean_box(0), lean_box(0), v_getEnv_337_, v___f_349_);
return v___x_350_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__6(lean_object* v_a_351_, lean_object* v_attr_352_, lean_object* v_inst_353_, lean_object* v___f_354_, lean_object* v___x_355_, lean_object* v_toBind_356_, lean_object* v___f_357_, lean_object* v_____r_358_){
_start:
{
lean_object* v_forwardedAttrs_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; 
v_forwardedAttrs_359_ = lean_ctor_get(v_a_351_, 3);
lean_inc_ref(v_forwardedAttrs_359_);
lean_dec_ref(v_a_351_);
v___x_360_ = lean_apply_1(v_forwardedAttrs_359_, v_attr_352_);
v___x_361_ = lean_array_get_size(v___x_360_);
v___x_362_ = l_Array_filterMapM___redArg(v_inst_353_, v___f_354_, v___x_360_, v___x_355_, v___x_361_);
v___x_363_ = lean_apply_4(v_toBind_356_, lean_box(0), lean_box(0), v___x_362_, v___f_357_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__6___boxed(lean_object* v_a_364_, lean_object* v_attr_365_, lean_object* v_inst_366_, lean_object* v___f_367_, lean_object* v___x_368_, lean_object* v_toBind_369_, lean_object* v___f_370_, lean_object* v_____r_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_Elab_elabAttr___redArg___lam__6(v_a_364_, v_attr_365_, v_inst_366_, v___f_367_, v___x_368_, v_toBind_369_, v___f_370_, v_____r_371_);
lean_dec(v___x_368_);
return v_res_372_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__1(void){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_374_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__12___closed__0));
v___x_375_ = l_Lean_stringToMessageData(v___x_374_);
return v___x_375_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__3(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__12___closed__2));
v___x_378_ = l_Lean_stringToMessageData(v___x_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__12(lean_object* v_attrName_379_, lean_object* v_attr_380_, lean_object* v_inst_381_, lean_object* v___f_382_, lean_object* v___x_383_, lean_object* v_toBind_384_, lean_object* v___f_385_, lean_object* v___x_386_, lean_object* v_inst_387_, lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_toMonadRef_390_, lean_object* v_inst_391_, lean_object* v___x_392_, lean_object* v_inst_393_, lean_object* v_getEnv_394_, lean_object* v_____do__lift_395_){
_start:
{
lean_object* v___x_396_; 
lean_inc(v_attrName_379_);
v___x_396_ = l_Lean_getAttributeImpl(v_____do__lift_395_, v_attrName_379_);
if (lean_obj_tag(v___x_396_) == 1)
{
lean_object* v_a_397_; lean_object* v___f_398_; lean_object* v___f_399_; lean_object* v___f_400_; lean_object* v___x_401_; 
v_a_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc_n(v_a_397_, 2);
lean_dec_ref_known(v___x_396_, 1);
lean_inc_n(v_toBind_384_, 2);
lean_inc_ref(v_inst_381_);
v___f_398_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__6___boxed), 8, 7);
lean_closure_set(v___f_398_, 0, v_a_397_);
lean_closure_set(v___f_398_, 1, v_attr_380_);
lean_closure_set(v___f_398_, 2, v_inst_381_);
lean_closure_set(v___f_398_, 3, v___f_382_);
lean_closure_set(v___f_398_, 4, v___x_383_);
lean_closure_set(v___f_398_, 5, v_toBind_384_);
lean_closure_set(v___f_398_, 6, v___f_385_);
lean_inc_ref(v___f_398_);
v___f_399_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__7), 2, 1);
lean_closure_set(v___f_399_, 0, v___f_398_);
lean_inc(v_getEnv_394_);
v___f_400_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__11), 16, 15);
lean_closure_set(v___f_400_, 0, v_a_397_);
lean_closure_set(v___f_400_, 1, v___x_386_);
lean_closure_set(v___f_400_, 2, v___f_398_);
lean_closure_set(v___f_400_, 3, v_inst_381_);
lean_closure_set(v___f_400_, 4, v_inst_387_);
lean_closure_set(v___f_400_, 5, v_inst_388_);
lean_closure_set(v___f_400_, 6, v_inst_389_);
lean_closure_set(v___f_400_, 7, v_toMonadRef_390_);
lean_closure_set(v___f_400_, 8, v_inst_391_);
lean_closure_set(v___f_400_, 9, v_toBind_384_);
lean_closure_set(v___f_400_, 10, v___f_399_);
lean_closure_set(v___f_400_, 11, v___x_392_);
lean_closure_set(v___f_400_, 12, v_attrName_379_);
lean_closure_set(v___f_400_, 13, v_inst_393_);
lean_closure_set(v___f_400_, 14, v_getEnv_394_);
v___x_401_ = lean_apply_4(v_toBind_384_, lean_box(0), lean_box(0), v_getEnv_394_, v___f_400_);
return v___x_401_;
}
else
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
lean_dec_ref(v___x_396_);
lean_dec(v_getEnv_394_);
lean_dec_ref(v___x_392_);
lean_dec(v_inst_391_);
lean_dec_ref(v_toMonadRef_390_);
lean_dec_ref(v_inst_389_);
lean_dec_ref(v_inst_388_);
lean_dec_ref(v_inst_387_);
lean_dec(v___x_386_);
lean_dec(v___f_385_);
lean_dec(v_toBind_384_);
lean_dec(v___x_383_);
lean_dec(v___f_382_);
lean_dec(v_attr_380_);
v___x_402_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__12___closed__1, &l_Lean_Elab_elabAttr___redArg___lam__12___closed__1_once, _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__1);
v___x_403_ = l_Lean_MessageData_ofName(v_attrName_379_);
v___x_404_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_402_);
lean_ctor_set(v___x_404_, 1, v___x_403_);
v___x_405_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__12___closed__3, &l_Lean_Elab_elabAttr___redArg___lam__12___closed__3_once, _init_l_Lean_Elab_elabAttr___redArg___lam__12___closed__3);
v___x_406_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_406_, 0, v___x_404_);
lean_ctor_set(v___x_406_, 1, v___x_405_);
v___x_407_ = l_Lean_throwError___redArg(v_inst_381_, v_inst_393_, v___x_406_);
return v___x_407_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_attrName_408_ = _args[0];
lean_object* v_attr_409_ = _args[1];
lean_object* v_inst_410_ = _args[2];
lean_object* v___f_411_ = _args[3];
lean_object* v___x_412_ = _args[4];
lean_object* v_toBind_413_ = _args[5];
lean_object* v___f_414_ = _args[6];
lean_object* v___x_415_ = _args[7];
lean_object* v_inst_416_ = _args[8];
lean_object* v_inst_417_ = _args[9];
lean_object* v_inst_418_ = _args[10];
lean_object* v_toMonadRef_419_ = _args[11];
lean_object* v_inst_420_ = _args[12];
lean_object* v___x_421_ = _args[13];
lean_object* v_inst_422_ = _args[14];
lean_object* v_getEnv_423_ = _args[15];
lean_object* v_____do__lift_424_ = _args[16];
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Lean_Elab_elabAttr___redArg___lam__12(v_attrName_408_, v_attr_409_, v_inst_410_, v___f_411_, v___x_412_, v_toBind_413_, v___f_414_, v___x_415_, v_inst_416_, v_inst_417_, v_inst_418_, v_toMonadRef_419_, v_inst_420_, v___x_421_, v_inst_422_, v_getEnv_423_, v_____do__lift_424_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__5(uint8_t v_attrKind_426_, lean_object* v_attrName_427_, lean_object* v_attr_428_, lean_object* v_toPure_429_, lean_object* v_forwarded_430_){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_431_ = lean_box(0);
v___x_432_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_432_, 0, v_attrName_427_);
lean_ctor_set(v___x_432_, 1, v_attr_428_);
lean_ctor_set(v___x_432_, 2, v___x_431_);
lean_ctor_set(v___x_432_, 3, v_forwarded_430_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*4, v_attrKind_426_);
v___x_433_ = lean_apply_2(v_toPure_429_, lean_box(0), v___x_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__5___boxed(lean_object* v_attrKind_434_, lean_object* v_attrName_435_, lean_object* v_attr_436_, lean_object* v_toPure_437_, lean_object* v_forwarded_438_){
_start:
{
uint8_t v_attrKind_boxed_439_; lean_object* v_res_440_; 
v_attrKind_boxed_439_ = lean_unbox(v_attrKind_434_);
v_res_440_ = l_Lean_Elab_elabAttr___redArg___lam__5(v_attrKind_boxed_439_, v_attrName_435_, v_attr_436_, v_toPure_437_, v_forwarded_438_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__13(lean_object* v_inst_441_, uint8_t v_attrKind_442_, lean_object* v_attr_443_, lean_object* v_toPure_444_, lean_object* v_inst_445_, lean_object* v___f_446_, lean_object* v___x_447_, lean_object* v_toBind_448_, lean_object* v___x_449_, lean_object* v_inst_450_, lean_object* v_inst_451_, lean_object* v_toMonadRef_452_, lean_object* v_inst_453_, lean_object* v___x_454_, lean_object* v_inst_455_, lean_object* v_attrName_456_){
_start:
{
lean_object* v_getEnv_457_; lean_object* v___x_458_; lean_object* v___f_459_; lean_object* v___f_460_; lean_object* v___x_461_; 
v_getEnv_457_ = lean_ctor_get(v_inst_441_, 0);
lean_inc_n(v_getEnv_457_, 2);
v___x_458_ = lean_box(v_attrKind_442_);
lean_inc(v_attr_443_);
lean_inc(v_attrName_456_);
v___f_459_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__5___boxed), 5, 4);
lean_closure_set(v___f_459_, 0, v___x_458_);
lean_closure_set(v___f_459_, 1, v_attrName_456_);
lean_closure_set(v___f_459_, 2, v_attr_443_);
lean_closure_set(v___f_459_, 3, v_toPure_444_);
lean_inc(v_toBind_448_);
v___f_460_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__12___boxed), 17, 16);
lean_closure_set(v___f_460_, 0, v_attrName_456_);
lean_closure_set(v___f_460_, 1, v_attr_443_);
lean_closure_set(v___f_460_, 2, v_inst_445_);
lean_closure_set(v___f_460_, 3, v___f_446_);
lean_closure_set(v___f_460_, 4, v___x_447_);
lean_closure_set(v___f_460_, 5, v_toBind_448_);
lean_closure_set(v___f_460_, 6, v___f_459_);
lean_closure_set(v___f_460_, 7, v___x_449_);
lean_closure_set(v___f_460_, 8, v_inst_441_);
lean_closure_set(v___f_460_, 9, v_inst_450_);
lean_closure_set(v___f_460_, 10, v_inst_451_);
lean_closure_set(v___f_460_, 11, v_toMonadRef_452_);
lean_closure_set(v___f_460_, 12, v_inst_453_);
lean_closure_set(v___f_460_, 13, v___x_454_);
lean_closure_set(v___f_460_, 14, v_inst_455_);
lean_closure_set(v___f_460_, 15, v_getEnv_457_);
v___x_461_ = lean_apply_4(v_toBind_448_, lean_box(0), lean_box(0), v_getEnv_457_, v___f_460_);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__13___boxed(lean_object* v_inst_462_, lean_object* v_attrKind_463_, lean_object* v_attr_464_, lean_object* v_toPure_465_, lean_object* v_inst_466_, lean_object* v___f_467_, lean_object* v___x_468_, lean_object* v_toBind_469_, lean_object* v___x_470_, lean_object* v_inst_471_, lean_object* v_inst_472_, lean_object* v_toMonadRef_473_, lean_object* v_inst_474_, lean_object* v___x_475_, lean_object* v_inst_476_, lean_object* v_attrName_477_){
_start:
{
uint8_t v_attrKind_boxed_478_; lean_object* v_res_479_; 
v_attrKind_boxed_478_ = lean_unbox(v_attrKind_463_);
v_res_479_ = l_Lean_Elab_elabAttr___redArg___lam__13(v_inst_462_, v_attrKind_boxed_478_, v_attr_464_, v_toPure_465_, v_inst_466_, v___f_467_, v___x_468_, v_toBind_469_, v___x_470_, v_inst_471_, v_inst_472_, v_toMonadRef_473_, v_inst_474_, v___x_475_, v_inst_476_, v_attrName_477_);
return v_res_479_;
}
}
static lean_object* _init_l_Lean_Elab_elabAttr___redArg___lam__17___closed__4(void){
_start:
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__17___closed__3));
v___x_489_ = l_Lean_stringToMessageData(v___x_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__17(lean_object* v_inst_490_, uint8_t v_attrKind_491_, lean_object* v_toPure_492_, lean_object* v_inst_493_, lean_object* v___f_494_, lean_object* v___x_495_, lean_object* v_toBind_496_, lean_object* v___x_497_, lean_object* v_inst_498_, lean_object* v_inst_499_, lean_object* v_toMonadRef_500_, lean_object* v_inst_501_, lean_object* v___x_502_, lean_object* v_inst_503_, lean_object* v_attr_504_){
_start:
{
lean_object* v___x_505_; lean_object* v___f_506_; lean_object* v___x_507_; lean_object* v___x_508_; uint8_t v___x_509_; 
v___x_505_ = lean_box(v_attrKind_491_);
lean_inc_ref(v_inst_503_);
lean_inc(v_toBind_496_);
lean_inc(v___x_495_);
lean_inc_ref(v_inst_493_);
lean_inc(v_toPure_492_);
lean_inc_n(v_attr_504_, 2);
v___f_506_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__13___boxed), 16, 15);
lean_closure_set(v___f_506_, 0, v_inst_490_);
lean_closure_set(v___f_506_, 1, v___x_505_);
lean_closure_set(v___f_506_, 2, v_attr_504_);
lean_closure_set(v___f_506_, 3, v_toPure_492_);
lean_closure_set(v___f_506_, 4, v_inst_493_);
lean_closure_set(v___f_506_, 5, v___f_494_);
lean_closure_set(v___f_506_, 6, v___x_495_);
lean_closure_set(v___f_506_, 7, v_toBind_496_);
lean_closure_set(v___f_506_, 8, v___x_497_);
lean_closure_set(v___f_506_, 9, v_inst_498_);
lean_closure_set(v___f_506_, 10, v_inst_499_);
lean_closure_set(v___f_506_, 11, v_toMonadRef_500_);
lean_closure_set(v___f_506_, 12, v_inst_501_);
lean_closure_set(v___f_506_, 13, v___x_502_);
lean_closure_set(v___f_506_, 14, v_inst_503_);
v___x_507_ = l_Lean_Syntax_getKind(v_attr_504_);
v___x_508_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___lam__17___closed__2));
v___x_509_ = lean_name_eq(v___x_507_, v___x_508_);
if (v___x_509_ == 0)
{
lean_dec(v___x_495_);
if (lean_obj_tag(v___x_507_) == 1)
{
lean_object* v_str_510_; lean_object* v___f_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
lean_dec(v_attr_504_);
lean_dec_ref(v_inst_503_);
lean_dec_ref(v_inst_493_);
v_str_510_ = lean_ctor_get(v___x_507_, 1);
lean_inc_ref(v_str_510_);
lean_dec_ref_known(v___x_507_, 2);
v___f_511_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_511_, 0, v___f_506_);
v___x_512_ = lean_box(0);
v___x_513_ = l_Lean_Name_str___override(v___x_512_, v_str_510_);
v___x_514_ = lean_apply_2(v_toPure_492_, lean_box(0), v___x_513_);
v___x_515_ = lean_apply_4(v_toBind_496_, lean_box(0), lean_box(0), v___x_514_, v___f_511_);
return v___x_515_;
}
else
{
lean_object* v___f_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
lean_dec(v___x_507_);
lean_dec(v_toPure_492_);
v___f_516_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_516_, 0, v___f_506_);
v___x_517_ = lean_obj_once(&l_Lean_Elab_elabAttr___redArg___lam__17___closed__4, &l_Lean_Elab_elabAttr___redArg___lam__17___closed__4_once, _init_l_Lean_Elab_elabAttr___redArg___lam__17___closed__4);
v___x_518_ = l_Lean_throwErrorAt___redArg(v_inst_493_, v_inst_503_, v_attr_504_, v___x_517_);
v___x_519_ = lean_apply_4(v_toBind_496_, lean_box(0), lean_box(0), v___x_518_, v___f_516_);
return v___x_519_;
}
}
else
{
lean_object* v___f_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; 
lean_dec(v___x_507_);
lean_dec_ref(v_inst_503_);
lean_dec_ref(v_inst_493_);
v___f_520_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__14), 2, 1);
lean_closure_set(v___f_520_, 0, v___f_506_);
v___x_521_ = l_Lean_Syntax_getArg(v_attr_504_, v___x_495_);
lean_dec(v___x_495_);
lean_dec(v_attr_504_);
v___x_522_ = l_Lean_Syntax_getId(v___x_521_);
lean_dec(v___x_521_);
v___x_523_ = l_Lean_Name_eraseMacroScopes(v___x_522_);
lean_dec(v___x_522_);
v___x_524_ = lean_apply_2(v_toPure_492_, lean_box(0), v___x_523_);
v___x_525_ = lean_apply_4(v_toBind_496_, lean_box(0), lean_box(0), v___x_524_, v___f_520_);
return v___x_525_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__17___boxed(lean_object* v_inst_526_, lean_object* v_attrKind_527_, lean_object* v_toPure_528_, lean_object* v_inst_529_, lean_object* v___f_530_, lean_object* v___x_531_, lean_object* v_toBind_532_, lean_object* v___x_533_, lean_object* v_inst_534_, lean_object* v_inst_535_, lean_object* v_toMonadRef_536_, lean_object* v_inst_537_, lean_object* v___x_538_, lean_object* v_inst_539_, lean_object* v_attr_540_){
_start:
{
uint8_t v_attrKind_boxed_541_; lean_object* v_res_542_; 
v_attrKind_boxed_541_ = lean_unbox(v_attrKind_527_);
v_res_542_ = l_Lean_Elab_elabAttr___redArg___lam__17(v_inst_526_, v_attrKind_boxed_541_, v_toPure_528_, v_inst_529_, v___f_530_, v___x_531_, v_toBind_532_, v___x_533_, v_inst_534_, v_inst_535_, v_toMonadRef_536_, v_inst_537_, v___x_538_, v_inst_539_, v_attr_540_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__15(lean_object* v_inst_543_, lean_object* v_toPure_544_, lean_object* v_inst_545_, lean_object* v___f_546_, lean_object* v___x_547_, lean_object* v_toBind_548_, lean_object* v___x_549_, lean_object* v_inst_550_, lean_object* v_inst_551_, lean_object* v_toMonadRef_552_, lean_object* v_inst_553_, lean_object* v___x_554_, lean_object* v_inst_555_, lean_object* v_attrInstance_556_, lean_object* v___f_557_, lean_object* v_inst_558_, lean_object* v_inst_559_, lean_object* v_inst_560_, uint8_t v_attrKind_561_){
_start:
{
lean_object* v___x_562_; lean_object* v___f_563_; lean_object* v___x_564_; lean_object* v_attr_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_562_ = lean_box(v_attrKind_561_);
lean_inc_ref(v_inst_555_);
lean_inc(v_inst_553_);
lean_inc_ref(v_inst_551_);
lean_inc_ref(v_inst_550_);
lean_inc(v_toBind_548_);
lean_inc_ref(v_inst_545_);
lean_inc_ref(v_inst_543_);
v___f_563_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__17___boxed), 15, 14);
lean_closure_set(v___f_563_, 0, v_inst_543_);
lean_closure_set(v___f_563_, 1, v___x_562_);
lean_closure_set(v___f_563_, 2, v_toPure_544_);
lean_closure_set(v___f_563_, 3, v_inst_545_);
lean_closure_set(v___f_563_, 4, v___f_546_);
lean_closure_set(v___f_563_, 5, v___x_547_);
lean_closure_set(v___f_563_, 6, v_toBind_548_);
lean_closure_set(v___f_563_, 7, v___x_549_);
lean_closure_set(v___f_563_, 8, v_inst_550_);
lean_closure_set(v___f_563_, 9, v_inst_551_);
lean_closure_set(v___f_563_, 10, v_toMonadRef_552_);
lean_closure_set(v___f_563_, 11, v_inst_553_);
lean_closure_set(v___f_563_, 12, v___x_554_);
lean_closure_set(v___f_563_, 13, v_inst_555_);
v___x_564_ = lean_unsigned_to_nat(1u);
v_attr_565_ = l_Lean_Syntax_getArg(v_attrInstance_556_, v___x_564_);
v___x_566_ = lean_alloc_closure((void*)(l_Lean_expandMacros), 4, 2);
lean_closure_set(v___x_566_, 0, v_attr_565_);
lean_closure_set(v___x_566_, 1, v___f_557_);
v___x_567_ = l_Lean_Elab_liftMacroM___redArg(v_inst_545_, v_inst_558_, v_inst_543_, v_inst_559_, v_inst_555_, v_inst_560_, v_inst_550_, v_inst_551_, v_inst_553_, v___x_566_);
v___x_568_ = lean_apply_4(v_toBind_548_, lean_box(0), lean_box(0), v___x_567_, v___f_563_);
return v___x_568_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__15___boxed(lean_object** _args){
lean_object* v_inst_569_ = _args[0];
lean_object* v_toPure_570_ = _args[1];
lean_object* v_inst_571_ = _args[2];
lean_object* v___f_572_ = _args[3];
lean_object* v___x_573_ = _args[4];
lean_object* v_toBind_574_ = _args[5];
lean_object* v___x_575_ = _args[6];
lean_object* v_inst_576_ = _args[7];
lean_object* v_inst_577_ = _args[8];
lean_object* v_toMonadRef_578_ = _args[9];
lean_object* v_inst_579_ = _args[10];
lean_object* v___x_580_ = _args[11];
lean_object* v_inst_581_ = _args[12];
lean_object* v_attrInstance_582_ = _args[13];
lean_object* v___f_583_ = _args[14];
lean_object* v_inst_584_ = _args[15];
lean_object* v_inst_585_ = _args[16];
lean_object* v_inst_586_ = _args[17];
lean_object* v_attrKind_587_ = _args[18];
_start:
{
uint8_t v_attrKind_boxed_588_; lean_object* v_res_589_; 
v_attrKind_boxed_588_ = lean_unbox(v_attrKind_587_);
v_res_589_ = l_Lean_Elab_elabAttr___redArg___lam__15(v_inst_569_, v_toPure_570_, v_inst_571_, v___f_572_, v___x_573_, v_toBind_574_, v___x_575_, v_inst_576_, v_inst_577_, v_toMonadRef_578_, v_inst_579_, v___x_580_, v_inst_581_, v_attrInstance_582_, v___f_583_, v_inst_584_, v_inst_585_, v_inst_586_, v_attrKind_boxed_588_);
lean_dec(v_attrInstance_582_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__4___boxed(lean_object** _args){
lean_object* v_toFunctor_592_ = _args[0];
lean_object* v_toMonadRef_593_ = _args[1];
lean_object* v_toMonadExceptOf_594_ = _args[2];
lean_object* v_inst_595_ = _args[3];
lean_object* v_inst_596_ = _args[4];
lean_object* v_inst_597_ = _args[5];
lean_object* v_inst_598_ = _args[6];
lean_object* v_inst_599_ = _args[7];
lean_object* v_inst_600_ = _args[8];
lean_object* v_inst_601_ = _args[9];
lean_object* v_inst_602_ = _args[10];
lean_object* v_inst_603_ = _args[11];
lean_object* v_inst_604_ = _args[12];
lean_object* v_toBind_605_ = _args[13];
lean_object* v___f_606_ = _args[14];
lean_object* v___f_607_ = _args[15];
lean_object* v_inst_608_ = _args[16];
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_Lean_Elab_elabAttr___redArg___lam__4(v_toFunctor_592_, v_toMonadRef_593_, v_toMonadExceptOf_594_, v_inst_595_, v_inst_596_, v_inst_597_, v_inst_598_, v_inst_599_, v_inst_600_, v_inst_601_, v_inst_602_, v_inst_603_, v_inst_604_, v_toBind_605_, v___f_606_, v___f_607_, v_inst_608_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg(lean_object* v_inst_610_, lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_inst_613_, lean_object* v_inst_614_, lean_object* v_inst_615_, lean_object* v_inst_616_, lean_object* v_inst_617_, lean_object* v_inst_618_, lean_object* v_inst_619_, lean_object* v_attrInstance_620_){
_start:
{
lean_object* v_toApplicative_621_; lean_object* v_toBind_622_; lean_object* v_toMonadExceptOf_623_; lean_object* v_toMonadRef_624_; lean_object* v_toFunctor_625_; lean_object* v_toPure_626_; lean_object* v___f_627_; lean_object* v___f_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___f_635_; lean_object* v___f_636_; lean_object* v___f_637_; lean_object* v___x_638_; uint8_t v___x_639_; lean_object* v___x_640_; 
v_toApplicative_621_ = lean_ctor_get(v_inst_610_, 0);
v_toBind_622_ = lean_ctor_get(v_inst_610_, 1);
v_toMonadExceptOf_623_ = lean_ctor_get(v_inst_613_, 0);
v_toMonadRef_624_ = lean_ctor_get(v_inst_613_, 1);
lean_inc_ref_n(v_toMonadRef_624_, 2);
v_toFunctor_625_ = lean_ctor_get(v_toApplicative_621_, 0);
v_toPure_626_ = lean_ctor_get(v_toApplicative_621_, 1);
v___f_627_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___closed__0));
v___f_628_ = ((lean_object*)(l_Lean_Elab_elabAttr___redArg___closed__1));
v___x_629_ = lean_box(0);
v___x_630_ = l_Lean_instInhabitedEffectiveImport_default;
v___x_631_ = lean_unsigned_to_nat(0u);
v___x_632_ = l_Lean_Syntax_getArg(v_attrInstance_620_, v___x_631_);
v___x_633_ = lean_alloc_closure((void*)(l_Lean_Elab_toAttributeKind___boxed), 3, 1);
lean_closure_set(v___x_633_, 0, v___x_632_);
lean_inc_n(v_inst_618_, 2);
lean_inc_ref_n(v_inst_617_, 2);
lean_inc_ref_n(v_inst_616_, 2);
lean_inc_ref_n(v_inst_612_, 2);
lean_inc_ref_n(v_inst_613_, 2);
lean_inc_ref_n(v_inst_615_, 2);
lean_inc_ref_n(v_inst_611_, 3);
lean_inc_ref_n(v_inst_614_, 2);
lean_inc_ref_n(v_inst_610_, 3);
v___x_634_ = l_Lean_Elab_liftMacroM___redArg(v_inst_610_, v_inst_614_, v_inst_611_, v_inst_615_, v_inst_613_, v_inst_612_, v_inst_616_, v_inst_617_, v_inst_618_, v___x_633_);
lean_inc_n(v_toPure_626_, 2);
v___f_635_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_635_, 0, v_toPure_626_);
lean_inc_n(v_toBind_622_, 3);
lean_inc(v_inst_619_);
lean_inc_ref(v_toMonadExceptOf_623_);
lean_inc_ref(v_toFunctor_625_);
v___f_636_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__4___boxed), 17, 16);
lean_closure_set(v___f_636_, 0, v_toFunctor_625_);
lean_closure_set(v___f_636_, 1, v_toMonadRef_624_);
lean_closure_set(v___f_636_, 2, v_toMonadExceptOf_623_);
lean_closure_set(v___f_636_, 3, v_inst_610_);
lean_closure_set(v___f_636_, 4, v_inst_611_);
lean_closure_set(v___f_636_, 5, v_inst_612_);
lean_closure_set(v___f_636_, 6, v_inst_613_);
lean_closure_set(v___f_636_, 7, v_inst_614_);
lean_closure_set(v___f_636_, 8, v_inst_615_);
lean_closure_set(v___f_636_, 9, v_inst_616_);
lean_closure_set(v___f_636_, 10, v_inst_617_);
lean_closure_set(v___f_636_, 11, v_inst_618_);
lean_closure_set(v___f_636_, 12, v_inst_619_);
lean_closure_set(v___f_636_, 13, v_toBind_622_);
lean_closure_set(v___f_636_, 14, v___f_628_);
lean_closure_set(v___f_636_, 15, v___f_635_);
v___f_637_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__15___boxed), 19, 18);
lean_closure_set(v___f_637_, 0, v_inst_611_);
lean_closure_set(v___f_637_, 1, v_toPure_626_);
lean_closure_set(v___f_637_, 2, v_inst_610_);
lean_closure_set(v___f_637_, 3, v___f_636_);
lean_closure_set(v___f_637_, 4, v___x_631_);
lean_closure_set(v___f_637_, 5, v_toBind_622_);
lean_closure_set(v___f_637_, 6, v___x_629_);
lean_closure_set(v___f_637_, 7, v_inst_616_);
lean_closure_set(v___f_637_, 8, v_inst_617_);
lean_closure_set(v___f_637_, 9, v_toMonadRef_624_);
lean_closure_set(v___f_637_, 10, v_inst_618_);
lean_closure_set(v___f_637_, 11, v___x_630_);
lean_closure_set(v___f_637_, 12, v_inst_613_);
lean_closure_set(v___f_637_, 13, v_attrInstance_620_);
lean_closure_set(v___f_637_, 14, v___f_627_);
lean_closure_set(v___f_637_, 15, v_inst_614_);
lean_closure_set(v___f_637_, 16, v_inst_615_);
lean_closure_set(v___f_637_, 17, v_inst_612_);
v___x_638_ = lean_apply_4(v_toBind_622_, lean_box(0), lean_box(0), v___x_634_, v___f_637_);
v___x_639_ = 1;
v___x_640_ = l_Lean_withoutExporting___redArg(v_inst_610_, v_inst_611_, v_inst_619_, v___x_638_, v___x_639_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___redArg___lam__4(lean_object* v_toFunctor_641_, lean_object* v_toMonadRef_642_, lean_object* v_toMonadExceptOf_643_, lean_object* v_inst_644_, lean_object* v_inst_645_, lean_object* v_inst_646_, lean_object* v_inst_647_, lean_object* v_inst_648_, lean_object* v_inst_649_, lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_inst_652_, lean_object* v_inst_653_, lean_object* v_toBind_654_, lean_object* v___f_655_, lean_object* v___f_656_, lean_object* v_inst_657_){
_start:
{
lean_object* v_map_658_; lean_object* v_getRef_659_; lean_object* v_withRef_660_; lean_object* v_tryCatch_661_; lean_object* v___x_662_; lean_object* v___f_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v_map_658_ = lean_ctor_get(v_toFunctor_641_, 0);
lean_inc(v_map_658_);
lean_dec_ref(v_toFunctor_641_);
v_getRef_659_ = lean_ctor_get(v_toMonadRef_642_, 0);
lean_inc(v_getRef_659_);
v_withRef_660_ = lean_ctor_get(v_toMonadRef_642_, 1);
lean_inc(v_withRef_660_);
lean_dec_ref(v_toMonadRef_642_);
v_tryCatch_661_ = lean_ctor_get(v_toMonadExceptOf_643_, 1);
lean_inc(v_tryCatch_661_);
lean_dec_ref(v_toMonadExceptOf_643_);
lean_inc(v_inst_657_);
v___x_662_ = l_Lean_Elab_elabAttr___redArg(v_inst_644_, v_inst_645_, v_inst_646_, v_inst_647_, v_inst_648_, v_inst_649_, v_inst_650_, v_inst_651_, v_inst_652_, v_inst_653_, v_inst_657_);
v___f_663_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttr___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_663_, 0, v_inst_657_);
lean_closure_set(v___f_663_, 1, v_withRef_660_);
lean_closure_set(v___f_663_, 2, v___x_662_);
v___x_664_ = lean_apply_4(v_toBind_654_, lean_box(0), lean_box(0), v_getRef_659_, v___f_663_);
v___x_665_ = lean_apply_4(v_map_658_, lean_box(0), lean_box(0), v___f_655_, v___x_664_);
v___x_666_ = lean_apply_3(v_tryCatch_661_, lean_box(0), v___x_665_, v___f_656_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr(lean_object* v_m_667_, lean_object* v_inst_668_, lean_object* v_inst_669_, lean_object* v_inst_670_, lean_object* v_inst_671_, lean_object* v_inst_672_, lean_object* v_inst_673_, lean_object* v_inst_674_, lean_object* v_inst_675_, lean_object* v_inst_676_, lean_object* v_inst_677_, lean_object* v_inst_678_, lean_object* v_attrInstance_679_){
_start:
{
lean_object* v___x_680_; 
v___x_680_ = l_Lean_Elab_elabAttr___redArg(v_inst_668_, v_inst_669_, v_inst_670_, v_inst_671_, v_inst_672_, v_inst_673_, v_inst_674_, v_inst_675_, v_inst_676_, v_inst_678_, v_attrInstance_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttr___boxed(lean_object* v_m_681_, lean_object* v_inst_682_, lean_object* v_inst_683_, lean_object* v_inst_684_, lean_object* v_inst_685_, lean_object* v_inst_686_, lean_object* v_inst_687_, lean_object* v_inst_688_, lean_object* v_inst_689_, lean_object* v_inst_690_, lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_attrInstance_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Lean_Elab_elabAttr(v_m_681_, v_inst_682_, v_inst_683_, v_inst_684_, v_inst_685_, v_inst_686_, v_inst_687_, v_inst_688_, v_inst_689_, v_inst_690_, v_inst_691_, v_inst_692_, v_attrInstance_693_);
lean_dec(v_inst_691_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__0(lean_object* v_toPure_695_, lean_object* v_p_696_){
_start:
{
lean_object* v_snd_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v_snd_697_ = lean_ctor_get(v_p_696_, 1);
lean_inc(v_snd_697_);
v___x_698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_698_, 0, v_snd_697_);
v___x_699_ = lean_apply_2(v_toPure_695_, lean_box(0), v___x_698_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__0___boxed(lean_object* v_toPure_700_, lean_object* v_p_701_){
_start:
{
lean_object* v_res_702_; 
v_res_702_ = l_Lean_Elab_elabAttrs___redArg___lam__0(v_toPure_700_, v_p_701_);
lean_dec_ref(v_p_701_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__1(lean_object* v_a_703_, lean_object* v_withRef_704_, lean_object* v___x_705_, lean_object* v_oldRef_706_){
_start:
{
lean_object* v_ref_707_; lean_object* v___x_708_; 
v_ref_707_ = l_Lean_replaceRef(v_a_703_, v_oldRef_706_);
v___x_708_ = lean_apply_3(v_withRef_704_, lean_box(0), v_ref_707_, v___x_705_);
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__1___boxed(lean_object* v_a_709_, lean_object* v_withRef_710_, lean_object* v___x_711_, lean_object* v_oldRef_712_){
_start:
{
lean_object* v_res_713_; 
v_res_713_ = l_Lean_Elab_elabAttrs___redArg___lam__1(v_a_709_, v_withRef_710_, v___x_711_, v_oldRef_712_);
lean_dec(v_oldRef_712_);
lean_dec(v_a_709_);
return v_res_713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__2(lean_object* v___y_714_, lean_object* v_toPure_715_, lean_object* v_____do__lift_716_){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_717_ = lean_array_push(v___y_714_, v_____do__lift_716_);
v___x_718_ = lean_box(0);
v___x_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_719_, 0, v___x_718_);
lean_ctor_set(v___x_719_, 1, v___x_717_);
v___x_720_ = lean_apply_2(v_toPure_715_, lean_box(0), v___x_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__3(lean_object* v___y_721_, lean_object* v_toPure_722_, lean_object* v_____r_723_){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_724_, 0, v_____r_723_);
lean_ctor_set(v___x_724_, 1, v___y_721_);
v___x_725_ = lean_apply_2(v_toPure_722_, lean_box(0), v___x_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__4(lean_object* v_inst_726_, lean_object* v_inst_727_, lean_object* v_inst_728_, lean_object* v_inst_729_, lean_object* v_inst_730_, lean_object* v_toBind_731_, lean_object* v___f_732_, lean_object* v_ex_733_){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = l_Lean_Elab_logException___redArg(v_inst_726_, v_inst_727_, v_inst_728_, v_inst_729_, v_inst_730_, v_ex_733_);
v___x_735_ = lean_apply_4(v_toBind_731_, lean_box(0), lean_box(0), v___x_734_, v___f_732_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__5(lean_object* v_toMonadRef_736_, lean_object* v_toMonadExceptOf_737_, lean_object* v_inst_738_, lean_object* v_inst_739_, lean_object* v_inst_740_, lean_object* v_inst_741_, lean_object* v_inst_742_, lean_object* v_inst_743_, lean_object* v_inst_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_inst_747_, lean_object* v_toBind_748_, lean_object* v_toPure_749_, lean_object* v_inst_750_, lean_object* v_inst_751_, lean_object* v___f_752_, lean_object* v_a_753_, lean_object* v_x_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_getRef_756_; lean_object* v_withRef_757_; lean_object* v_tryCatch_758_; lean_object* v___x_759_; lean_object* v___f_760_; lean_object* v___x_761_; lean_object* v___f_762_; lean_object* v___f_763_; lean_object* v___f_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v_getRef_756_ = lean_ctor_get(v_toMonadRef_736_, 0);
lean_inc(v_getRef_756_);
v_withRef_757_ = lean_ctor_get(v_toMonadRef_736_, 1);
lean_inc(v_withRef_757_);
lean_dec_ref(v_toMonadRef_736_);
v_tryCatch_758_ = lean_ctor_get(v_toMonadExceptOf_737_, 1);
lean_inc(v_tryCatch_758_);
lean_dec_ref(v_toMonadExceptOf_737_);
lean_inc(v_a_753_);
lean_inc(v_inst_746_);
lean_inc_ref(v_inst_745_);
lean_inc_ref(v_inst_738_);
v___x_759_ = l_Lean_Elab_elabAttr___redArg(v_inst_738_, v_inst_739_, v_inst_740_, v_inst_741_, v_inst_742_, v_inst_743_, v_inst_744_, v_inst_745_, v_inst_746_, v_inst_747_, v_a_753_);
v___f_760_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_760_, 0, v_a_753_);
lean_closure_set(v___f_760_, 1, v_withRef_757_);
lean_closure_set(v___f_760_, 2, v___x_759_);
lean_inc_n(v_toBind_748_, 3);
v___x_761_ = lean_apply_4(v_toBind_748_, lean_box(0), lean_box(0), v_getRef_756_, v___f_760_);
lean_inc(v_toPure_749_);
lean_inc_ref(v___y_755_);
v___f_762_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__2), 3, 2);
lean_closure_set(v___f_762_, 0, v___y_755_);
lean_closure_set(v___f_762_, 1, v_toPure_749_);
v___f_763_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__3), 3, 2);
lean_closure_set(v___f_763_, 0, v___y_755_);
lean_closure_set(v___f_763_, 1, v_toPure_749_);
v___f_764_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__4), 8, 7);
lean_closure_set(v___f_764_, 0, v_inst_738_);
lean_closure_set(v___f_764_, 1, v_inst_750_);
lean_closure_set(v___f_764_, 2, v_inst_746_);
lean_closure_set(v___f_764_, 3, v_inst_745_);
lean_closure_set(v___f_764_, 4, v_inst_751_);
lean_closure_set(v___f_764_, 5, v_toBind_748_);
lean_closure_set(v___f_764_, 6, v___f_763_);
v___x_765_ = lean_apply_4(v_toBind_748_, lean_box(0), lean_box(0), v___x_761_, v___f_762_);
v___x_766_ = lean_apply_3(v_tryCatch_758_, lean_box(0), v___x_765_, v___f_764_);
v___x_767_ = lean_apply_4(v_toBind_748_, lean_box(0), lean_box(0), v___x_766_, v___f_752_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__5___boxed(lean_object** _args){
lean_object* v_toMonadRef_768_ = _args[0];
lean_object* v_toMonadExceptOf_769_ = _args[1];
lean_object* v_inst_770_ = _args[2];
lean_object* v_inst_771_ = _args[3];
lean_object* v_inst_772_ = _args[4];
lean_object* v_inst_773_ = _args[5];
lean_object* v_inst_774_ = _args[6];
lean_object* v_inst_775_ = _args[7];
lean_object* v_inst_776_ = _args[8];
lean_object* v_inst_777_ = _args[9];
lean_object* v_inst_778_ = _args[10];
lean_object* v_inst_779_ = _args[11];
lean_object* v_toBind_780_ = _args[12];
lean_object* v_toPure_781_ = _args[13];
lean_object* v_inst_782_ = _args[14];
lean_object* v_inst_783_ = _args[15];
lean_object* v___f_784_ = _args[16];
lean_object* v_a_785_ = _args[17];
lean_object* v_x_786_ = _args[18];
lean_object* v___y_787_ = _args[19];
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_Lean_Elab_elabAttrs___redArg___lam__5(v_toMonadRef_768_, v_toMonadExceptOf_769_, v_inst_770_, v_inst_771_, v_inst_772_, v_inst_773_, v_inst_774_, v_inst_775_, v_inst_776_, v_inst_777_, v_inst_778_, v_inst_779_, v_toBind_780_, v_toPure_781_, v_inst_782_, v_inst_783_, v___f_784_, v_a_785_, v_x_786_, v___y_787_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg___lam__6(lean_object* v_toPure_789_, lean_object* v_____s_790_){
_start:
{
lean_object* v___x_791_; 
v___x_791_ = lean_apply_2(v_toPure_789_, lean_box(0), v_____s_790_);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs___redArg(lean_object* v_inst_792_, lean_object* v_inst_793_, lean_object* v_inst_794_, lean_object* v_inst_795_, lean_object* v_inst_796_, lean_object* v_inst_797_, lean_object* v_inst_798_, lean_object* v_inst_799_, lean_object* v_inst_800_, lean_object* v_inst_801_, lean_object* v_inst_802_, lean_object* v_inst_803_, lean_object* v_attrInstances_804_){
_start:
{
lean_object* v_toApplicative_805_; lean_object* v_toBind_806_; lean_object* v_toMonadExceptOf_807_; lean_object* v_toMonadRef_808_; lean_object* v_toPure_809_; lean_object* v_attrs_810_; lean_object* v___f_811_; lean_object* v___f_812_; lean_object* v___f_813_; size_t v_sz_814_; size_t v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v_toApplicative_805_ = lean_ctor_get(v_inst_792_, 0);
v_toBind_806_ = lean_ctor_get(v_inst_792_, 1);
lean_inc_n(v_toBind_806_, 2);
v_toMonadExceptOf_807_ = lean_ctor_get(v_inst_795_, 0);
lean_inc_ref(v_toMonadExceptOf_807_);
v_toMonadRef_808_ = lean_ctor_get(v_inst_795_, 1);
lean_inc_ref(v_toMonadRef_808_);
v_toPure_809_ = lean_ctor_get(v_toApplicative_805_, 1);
v_attrs_810_ = ((lean_object*)(l_Lean_Elab_instInhabitedAttribute_default___closed__0));
lean_inc_n(v_toPure_809_, 3);
v___f_811_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_811_, 0, v_toPure_809_);
lean_inc_ref(v_inst_792_);
v___f_812_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__5___boxed), 20, 17);
lean_closure_set(v___f_812_, 0, v_toMonadRef_808_);
lean_closure_set(v___f_812_, 1, v_toMonadExceptOf_807_);
lean_closure_set(v___f_812_, 2, v_inst_792_);
lean_closure_set(v___f_812_, 3, v_inst_793_);
lean_closure_set(v___f_812_, 4, v_inst_794_);
lean_closure_set(v___f_812_, 5, v_inst_795_);
lean_closure_set(v___f_812_, 6, v_inst_796_);
lean_closure_set(v___f_812_, 7, v_inst_797_);
lean_closure_set(v___f_812_, 8, v_inst_798_);
lean_closure_set(v___f_812_, 9, v_inst_799_);
lean_closure_set(v___f_812_, 10, v_inst_800_);
lean_closure_set(v___f_812_, 11, v_inst_803_);
lean_closure_set(v___f_812_, 12, v_toBind_806_);
lean_closure_set(v___f_812_, 13, v_toPure_809_);
lean_closure_set(v___f_812_, 14, v_inst_801_);
lean_closure_set(v___f_812_, 15, v_inst_802_);
lean_closure_set(v___f_812_, 16, v___f_811_);
v___f_813_ = lean_alloc_closure((void*)(l_Lean_Elab_elabAttrs___redArg___lam__6), 2, 1);
lean_closure_set(v___f_813_, 0, v_toPure_809_);
v_sz_814_ = lean_array_size(v_attrInstances_804_);
v___x_815_ = ((size_t)0ULL);
v___x_816_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_792_, v_attrInstances_804_, v___f_812_, v_sz_814_, v___x_815_, v_attrs_810_);
v___x_817_ = lean_apply_4(v_toBind_806_, lean_box(0), lean_box(0), v___x_816_, v___f_813_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabAttrs(lean_object* v_m_818_, lean_object* v_inst_819_, lean_object* v_inst_820_, lean_object* v_inst_821_, lean_object* v_inst_822_, lean_object* v_inst_823_, lean_object* v_inst_824_, lean_object* v_inst_825_, lean_object* v_inst_826_, lean_object* v_inst_827_, lean_object* v_inst_828_, lean_object* v_inst_829_, lean_object* v_inst_830_, lean_object* v_attrInstances_831_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l_Lean_Elab_elabAttrs___redArg(v_inst_819_, v_inst_820_, v_inst_821_, v_inst_822_, v_inst_823_, v_inst_824_, v_inst_825_, v_inst_826_, v_inst_827_, v_inst_828_, v_inst_829_, v_inst_830_, v_attrInstances_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__0(lean_object* v_stx_833_, lean_object* v_x_834_){
_start:
{
uint8_t v_kind_835_; lean_object* v_name_836_; lean_object* v_stx_837_; lean_object* v_forwarded_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_846_; 
v_kind_835_ = lean_ctor_get_uint8(v_x_834_, sizeof(void*)*4);
v_name_836_ = lean_ctor_get(v_x_834_, 0);
v_stx_837_ = lean_ctor_get(v_x_834_, 1);
v_forwarded_838_ = lean_ctor_get(v_x_834_, 3);
v_isSharedCheck_846_ = !lean_is_exclusive(v_x_834_);
if (v_isSharedCheck_846_ == 0)
{
lean_object* v_unused_847_; 
v_unused_847_ = lean_ctor_get(v_x_834_, 2);
lean_dec(v_unused_847_);
v___x_840_ = v_x_834_;
v_isShared_841_ = v_isSharedCheck_846_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_forwarded_838_);
lean_inc(v_stx_837_);
lean_inc(v_name_836_);
lean_dec(v_x_834_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_846_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_842_, 0, v_stx_833_);
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 2, v___x_842_);
v___x_844_ = v___x_840_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_name_836_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_stx_837_);
lean_ctor_set(v_reuseFailAlloc_845_, 2, v___x_842_);
lean_ctor_set(v_reuseFailAlloc_845_, 3, v_forwarded_838_);
lean_ctor_set_uint8(v_reuseFailAlloc_845_, sizeof(void*)*4, v_kind_835_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg___lam__1(lean_object* v___f_867_, lean_object* v_toPure_868_, lean_object* v_____do__lift_869_){
_start:
{
lean_object* v___x_870_; size_t v_sz_871_; size_t v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_870_ = ((lean_object*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__1___closed__9));
v_sz_871_ = lean_array_size(v_____do__lift_869_);
v___x_872_ = ((size_t)0ULL);
v___x_873_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_870_, v___f_867_, v_sz_871_, v___x_872_, v_____do__lift_869_);
v___x_874_ = lean_apply_2(v_toPure_868_, lean_box(0), v___x_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs___redArg(lean_object* v_inst_875_, lean_object* v_inst_876_, lean_object* v_inst_877_, lean_object* v_inst_878_, lean_object* v_inst_879_, lean_object* v_inst_880_, lean_object* v_inst_881_, lean_object* v_inst_882_, lean_object* v_inst_883_, lean_object* v_inst_884_, lean_object* v_inst_885_, lean_object* v_inst_886_, lean_object* v_stx_887_){
_start:
{
lean_object* v_toApplicative_888_; lean_object* v_toBind_889_; lean_object* v_toPure_890_; lean_object* v___f_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___f_896_; lean_object* v___x_897_; 
v_toApplicative_888_ = lean_ctor_get(v_inst_875_, 0);
v_toBind_889_ = lean_ctor_get(v_inst_875_, 1);
lean_inc(v_toBind_889_);
v_toPure_890_ = lean_ctor_get(v_toApplicative_888_, 1);
lean_inc(v_toPure_890_);
lean_inc(v_stx_887_);
v___f_891_ = lean_alloc_closure((void*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__0), 2, 1);
lean_closure_set(v___f_891_, 0, v_stx_887_);
v___x_892_ = lean_unsigned_to_nat(1u);
v___x_893_ = l_Lean_Syntax_getArg(v_stx_887_, v___x_892_);
lean_dec(v_stx_887_);
v___x_894_ = l_Lean_Syntax_getSepArgs(v___x_893_);
lean_dec(v___x_893_);
v___x_895_ = l_Lean_Elab_elabAttrs___redArg(v_inst_875_, v_inst_876_, v_inst_877_, v_inst_878_, v_inst_879_, v_inst_880_, v_inst_881_, v_inst_882_, v_inst_883_, v_inst_884_, v_inst_885_, v_inst_886_, v___x_894_);
v___f_896_ = lean_alloc_closure((void*)(l_Lean_Elab_elabDeclAttrs___redArg___lam__1), 3, 2);
lean_closure_set(v___f_896_, 0, v___f_891_);
lean_closure_set(v___f_896_, 1, v_toPure_890_);
v___x_897_ = lean_apply_4(v_toBind_889_, lean_box(0), lean_box(0), v___x_895_, v___f_896_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabDeclAttrs(lean_object* v_m_898_, lean_object* v_inst_899_, lean_object* v_inst_900_, lean_object* v_inst_901_, lean_object* v_inst_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_inst_905_, lean_object* v_inst_906_, lean_object* v_inst_907_, lean_object* v_inst_908_, lean_object* v_inst_909_, lean_object* v_inst_910_, lean_object* v_stx_911_){
_start:
{
lean_object* v___x_912_; 
v___x_912_ = l_Lean_Elab_elabDeclAttrs___redArg(v_inst_899_, v_inst_900_, v_inst_901_, v_inst_902_, v_inst_903_, v_inst_904_, v_inst_905_, v_inst_906_, v_inst_907_, v_inst_908_, v_inst_909_, v_inst_910_, v_stx_911_);
return v___x_912_;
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
