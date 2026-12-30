// Lean compiler output
// Module: Lean.Elab.Import
// Imports: public import Lean.Parser.Module meta import Lean.Parser.Module import Lean.Compiler.ModPkgExt import Lean.Compiler.Options public import Lean.DeprecatedModule import Init.Data.String.Modify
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Parser_parseHeader(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_instInhabitedImport_default;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
extern lean_object* l_Lean_linter_deprecated_module;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdx_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getDeprecatedModuleByIdx_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_formatDeprecatedModuleWarning(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTrailing_x3f(lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stdout();
lean_object* l_Lean_findOLean(lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
extern lean_object* l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
lean_object* l_Lean_Environment_setMainModule(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, uint8_t);
lean_object* l_Lean_mkEmptyEnvironment(uint32_t);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
lean_object* lean_obj_tag_nat(lean_object*);
extern lean_object* l_Lean_Elab_inServer;
lean_object* l_Lean_getSrcSearchPath();
lean_object* l_Lean_findLean(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_startPos(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_startPos___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_HeaderSyntax_isModule(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_isModule___boxed(lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Module"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(177, 219, 158, 40, 50, 143, 61, 44)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Elab.Import"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Elab.HeaderSyntax.imports"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__9_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__9_value),LEAN_SCALAR_PTR_LITERAL(107, 73, 92, 3, 207, 252, 164, 131)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__11_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__11_value),LEAN_SCALAR_PTR_LITERAL(89, 228, 64, 55, 26, 167, 248, 235)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__13 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__13_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__13_value),LEAN_SCALAR_PTR_LITERAL(198, 166, 14, 39, 152, 190, 236, 172)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2(lean_object*, uint8_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_HeaderSyntax_imports___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "header"};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__0 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__0_value;
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 173, 92, 3, 94, 219, 131, 202)}};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__1 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__1_value;
static lean_once_cell_t l_Lean_Elab_HeaderSyntax_imports___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__2;
static const lean_array_object l_Lean_Elab_HeaderSyntax_imports___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__3 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__3_value;
static const lean_string_object l_Lean_Elab_HeaderSyntax_imports___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Init"};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__4 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__4_value;
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__4_value),LEAN_SCALAR_PTR_LITERAL(152, 102, 12, 179, 200, 220, 30, 26)}};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__5 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__5_value;
static const lean_string_object l_Lean_Elab_HeaderSyntax_imports___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "prelude"};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__6 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__6_value;
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__7_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__7_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__6_value),LEAN_SCALAR_PTR_LITERAL(182, 6, 18, 235, 50, 88, 101, 248)}};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__7 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__7_value;
static const lean_string_object l_Lean_Elab_HeaderSyntax_imports___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "moduleTk"};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__8 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__8_value;
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__9_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__9_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Elab_HeaderSyntax_imports___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__9_value_aux_2),((lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__8_value),LEAN_SCALAR_PTR_LITERAL(198, 239, 28, 252, 21, 233, 71, 221)}};
static const lean_object* l_Lean_Elab_HeaderSyntax_imports___closed__9 = (const lean_object*)&l_Lean_Elab_HeaderSyntax_imports___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_imports(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_imports___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_toModuleHeader(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_headerToImports(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_headerToImports___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "deprecated_module: ignore"};
static const lean_object* l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__0 = (const lean_object*)&l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__0_value;
static const lean_ctor_object l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(25) << 1) | 1))}};
static const lean_object* l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__1 = (const lean_object*)&l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__1_value;
static lean_once_cell_t l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__2;
static lean_once_cell_t l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__3;
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkDeprecatedImports_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkDeprecatedImports_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "deprecatedModuleExt"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(112, 167, 11, 228, 166, 253, 145, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_checkDeprecatedImports___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedImports___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedImports(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedImports___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__4;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__5;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__6;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__7;
static lean_once_cell_t l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "CON"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__0 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PRN"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__1 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "AUX"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__2 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "NUL"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__3 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM1"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__4 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM2"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__5 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM3"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__6 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM4"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__7 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM5"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__8 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM6"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__9 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__9_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM7"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__10 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM8"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__11 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__11_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COM9"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__12 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 4, .m_data = "COM¹"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__13 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__13_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 4, .m_data = "COM²"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__14 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__14_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 4, .m_data = "COM³"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__15 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__15_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT1"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__16 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__16_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT2"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__17 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__17_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT3"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__18 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__18_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT4"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__19 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__19_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT5"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__20 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__20_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT6"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__21 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__21_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT7"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__22 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__22_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT8"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__23 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__23_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LPT9"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__24 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__24_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 4, .m_data = "LPT¹"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__25 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__25_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 4, .m_data = "LPT²"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__26 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__26_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 4, .m_data = "LPT³"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__27 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__27_value;
static const lean_array_object l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*28, .m_other = 0, .m_tag = 246}, .m_size = 28, .m_capacity = 28, .m_data = {((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__0_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__1_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__2_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__3_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__4_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__5_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__6_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__7_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__8_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__9_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__10_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__11_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__12_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__13_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__14_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__15_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__16_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__17_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__18_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__19_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__20_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__21_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__22_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__23_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__24_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__25_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__26_value),((lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__27_value)}};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__28 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__28_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames___closed__28_value;
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(lean_object*, uint32_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "contains character '"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__1 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "' which is forbidden on some operating systems"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__2 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__3 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "' is a reserved file name on some operating systems"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__4 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3(lean_object*, uint32_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "module name '"};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "' is not portable: "};
static const lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkModuleNamePortability(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkModuleNamePortability___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_processHeader(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_processHeader___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_parseImports___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "<input>"};
static const lean_object* l_Lean_Elab_parseImports___closed__0 = (const lean_object*)&l_Lean_Elab_parseImports___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_parseImports(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_parseImports___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_Elab_printImports_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_Elab_printImports_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_printImports(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_printImports___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_printImportSrcs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_printImportSrcs___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_startPos(lean_object* v_header_1_){
_start:
{
uint8_t v___x_2_; lean_object* v___x_3_; 
v___x_2_ = 0;
v___x_3_ = l_Lean_Syntax_getPos_x3f(v_header_1_, v___x_2_);
if (!lean_is_scalar(v___x_3_))
{
lean_object* v_val_5_; 
v_val_5_ = lean_ctor_get(v___x_3_, 0);
lean_inc(v_val_5_);
lean_dec_ref_known(v___x_3_, 1);
return v_val_5_;
}
else
{
lean_object* v___x_4_; 
v___x_4_ = lean_unsigned_to_nat(0u);
return v___x_4_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_startPos___boxed(lean_object* v_header_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_Lean_Elab_HeaderSyntax_startPos(v_header_6_);
lean_dec(v_header_6_);
return v_res_7_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_HeaderSyntax_isModule(lean_object* v_header_8_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_9_ = lean_unsigned_to_nat(0u);
v___x_10_ = l_Lean_Syntax_getArg(v_header_8_, v___x_9_);
v___x_11_ = l_Lean_Syntax_isNone(v___x_10_);
lean_dec(v___x_10_);
if (v___x_11_ == 0)
{
uint8_t v___x_12_; 
v___x_12_ = 1;
return v___x_12_;
}
else
{
uint8_t v___x_13_; 
v___x_13_ = 0;
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_isModule___boxed(lean_object* v_header_14_){
_start:
{
uint8_t v_res_15_; lean_object* v_r_16_; 
v_res_15_ = l_Lean_Elab_HeaderSyntax_isModule(v_header_14_);
lean_dec(v_header_14_);
v_r_16_ = lean_box(v_res_15_);
return v_r_16_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0___closed__0(void){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = l_Array_instInhabited___redArg();
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0(lean_object* v_msg_18_){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_19_ = lean_obj_once(&l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0___closed__0, &l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0___closed__0_once, _init_l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0___closed__0);
v___x_20_ = lean_panic_fn_borrowed(v___x_19_, v_msg_18_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(lean_object* v_msg_21_){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_22_ = l_Lean_instInhabitedImport_default;
v___x_23_ = lean_panic_fn_borrowed(v___x_22_, v_msg_21_);
return v___x_23_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_36_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__7));
v___x_37_ = lean_unsigned_to_nat(13u);
v___x_38_ = lean_unsigned_to_nat(41u);
v___x_39_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__6));
v___x_40_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__5));
v___x_41_ = l_mkPanicMessageWithDecl(v___x_40_, v___x_39_, v___x_38_, v___x_37_, v___x_36_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2(lean_object* v_moduleTk_60_, uint8_t v___x_61_, size_t v_sz_62_, size_t v_i_63_, lean_object* v_bs_64_){
_start:
{
uint8_t v___x_65_; 
v___x_65_ = lean_usize_dec_lt(v_i_63_, v_sz_62_);
if (v___x_65_ == 0)
{
return v_bs_64_;
}
else
{
lean_object* v___x_66_; lean_object* v_v_67_; lean_object* v___x_68_; lean_object* v_bs_x27_69_; lean_object* v___y_71_; uint8_t v___y_77_; uint8_t v___y_78_; lean_object* v___y_79_; lean_object* v___y_80_; uint8_t v___y_81_; uint8_t v___y_86_; lean_object* v___y_87_; lean_object* v___y_88_; lean_object* v___y_89_; uint8_t v___y_90_; uint8_t v___x_92_; 
v___x_66_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4));
v_v_67_ = lean_array_uget(v_bs_64_, v_i_63_);
v___x_68_ = lean_unsigned_to_nat(0u);
v_bs_x27_69_ = lean_array_uset(v_bs_64_, v_i_63_, v___x_68_);
lean_inc(v_v_67_);
v___x_92_ = l_Lean_Syntax_isOfKind(v_v_67_, v___x_66_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; lean_object* v___x_94_; 
lean_dec(v_v_67_);
v___x_93_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8);
v___x_94_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(v___x_93_);
v___y_71_ = v___x_94_;
goto v___jp_70_;
}
else
{
lean_object* v___y_96_; lean_object* v___y_97_; lean_object* v_allTk_98_; lean_object* v___x_108_; lean_object* v___y_110_; lean_object* v_metaTk_111_; lean_object* v_publicTk_127_; lean_object* v___x_141_; uint8_t v___x_142_; 
v___x_108_ = lean_unsigned_to_nat(1u);
v___x_141_ = l_Lean_Syntax_getArg(v_v_67_, v___x_68_);
v___x_142_ = l_Lean_Syntax_isNone(v___x_141_);
if (v___x_142_ == 0)
{
uint8_t v___x_143_; 
lean_inc(v___x_141_);
v___x_143_ = l_Lean_Syntax_matchesNull(v___x_141_, v___x_108_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_145_; 
lean_dec(v___x_141_);
lean_dec(v_v_67_);
v___x_144_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8);
v___x_145_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(v___x_144_);
v___y_71_ = v___x_145_;
goto v___jp_70_;
}
else
{
lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_146_ = l_Lean_Syntax_getArg(v___x_141_, v___x_68_);
lean_dec(v___x_141_);
v___x_147_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14));
lean_inc(v___x_146_);
v___x_148_ = l_Lean_Syntax_isOfKind(v___x_146_, v___x_147_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
lean_dec(v___x_146_);
lean_dec(v_v_67_);
v___x_149_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8);
v___x_150_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(v___x_149_);
v___y_71_ = v___x_150_;
goto v___jp_70_;
}
else
{
lean_object* v_publicTk_151_; lean_object* v___x_152_; 
v_publicTk_151_ = l_Lean_Syntax_getArg(v___x_146_, v___x_68_);
lean_dec(v___x_146_);
v___x_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_152_, 0, v_publicTk_151_);
v_publicTk_127_ = v___x_152_;
goto v___jp_126_;
}
}
}
else
{
lean_object* v___x_153_; 
lean_dec(v___x_141_);
v___x_153_ = lean_box(0);
v_publicTk_127_ = v___x_153_;
goto v___jp_126_;
}
v___jp_95_:
{
lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v___x_101_; 
v___x_99_ = lean_unsigned_to_nat(5u);
v___x_100_ = l_Lean_Syntax_getArg(v_v_67_, v___x_99_);
v___x_101_ = l_Lean_Syntax_matchesNull(v___x_100_, v___x_68_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; lean_object* v___x_103_; 
lean_dec(v_allTk_98_);
lean_dec(v___y_97_);
lean_dec(v___y_96_);
lean_dec(v_v_67_);
v___x_102_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8);
v___x_103_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(v___x_102_);
v___y_71_ = v___x_103_;
goto v___jp_70_;
}
else
{
lean_object* v___x_104_; lean_object* v_n_105_; lean_object* v___x_106_; 
v___x_104_ = lean_unsigned_to_nat(4u);
v_n_105_ = l_Lean_Syntax_getArg(v_v_67_, v___x_104_);
lean_dec(v_v_67_);
v___x_106_ = l_Lean_TSyntax_getId(v_n_105_);
lean_dec(v_n_105_);
if (!lean_is_scalar(v_allTk_98_))
{
lean_dec_ref_known(v_allTk_98_, 1);
v___y_86_ = v___x_101_;
v___y_87_ = v___x_106_;
v___y_88_ = v___y_96_;
v___y_89_ = v___y_97_;
v___y_90_ = v___x_101_;
goto v___jp_85_;
}
else
{
uint8_t v___x_107_; 
v___x_107_ = 0;
v___y_86_ = v___x_101_;
v___y_87_ = v___x_106_;
v___y_88_ = v___y_96_;
v___y_89_ = v___y_97_;
v___y_90_ = v___x_107_;
goto v___jp_85_;
}
}
}
v___jp_109_:
{
lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; 
v___x_112_ = lean_unsigned_to_nat(3u);
v___x_113_ = l_Lean_Syntax_getArg(v_v_67_, v___x_112_);
v___x_114_ = l_Lean_Syntax_isNone(v___x_113_);
if (v___x_114_ == 0)
{
uint8_t v___x_115_; 
lean_inc(v___x_113_);
v___x_115_ = l_Lean_Syntax_matchesNull(v___x_113_, v___x_108_);
if (v___x_115_ == 0)
{
lean_object* v___x_116_; lean_object* v___x_117_; 
lean_dec(v___x_113_);
lean_dec(v_metaTk_111_);
lean_dec(v___y_110_);
lean_dec(v_v_67_);
v___x_116_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8);
v___x_117_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(v___x_116_);
v___y_71_ = v___x_117_;
goto v___jp_70_;
}
else
{
lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; 
v___x_118_ = l_Lean_Syntax_getArg(v___x_113_, v___x_68_);
lean_dec(v___x_113_);
v___x_119_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10));
lean_inc(v___x_118_);
v___x_120_ = l_Lean_Syntax_isOfKind(v___x_118_, v___x_119_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; lean_object* v___x_122_; 
lean_dec(v___x_118_);
lean_dec(v_metaTk_111_);
lean_dec(v___y_110_);
lean_dec(v_v_67_);
v___x_121_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8);
v___x_122_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(v___x_121_);
v___y_71_ = v___x_122_;
goto v___jp_70_;
}
else
{
lean_object* v_allTk_123_; lean_object* v___x_124_; 
v_allTk_123_ = l_Lean_Syntax_getArg(v___x_118_, v___x_68_);
lean_dec(v___x_118_);
v___x_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_124_, 0, v_allTk_123_);
v___y_96_ = v_metaTk_111_;
v___y_97_ = v___y_110_;
v_allTk_98_ = v___x_124_;
goto v___jp_95_;
}
}
}
else
{
lean_object* v___x_125_; 
lean_dec(v___x_113_);
v___x_125_ = lean_box(0);
v___y_96_ = v_metaTk_111_;
v___y_97_ = v___y_110_;
v_allTk_98_ = v___x_125_;
goto v___jp_95_;
}
}
v___jp_126_:
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = l_Lean_Syntax_getArg(v_v_67_, v___x_108_);
v___x_129_ = l_Lean_Syntax_isNone(v___x_128_);
if (v___x_129_ == 0)
{
uint8_t v___x_130_; 
lean_inc(v___x_128_);
v___x_130_ = l_Lean_Syntax_matchesNull(v___x_128_, v___x_108_);
if (v___x_130_ == 0)
{
lean_object* v___x_131_; lean_object* v___x_132_; 
lean_dec(v___x_128_);
lean_dec(v_publicTk_127_);
lean_dec(v_v_67_);
v___x_131_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8);
v___x_132_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(v___x_131_);
v___y_71_ = v___x_132_;
goto v___jp_70_;
}
else
{
lean_object* v___x_133_; lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_133_ = l_Lean_Syntax_getArg(v___x_128_, v___x_68_);
lean_dec(v___x_128_);
v___x_134_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12));
lean_inc(v___x_133_);
v___x_135_ = l_Lean_Syntax_isOfKind(v___x_133_, v___x_134_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; 
lean_dec(v___x_133_);
lean_dec(v_publicTk_127_);
lean_dec(v_v_67_);
v___x_136_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__8);
v___x_137_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__1(v___x_136_);
v___y_71_ = v___x_137_;
goto v___jp_70_;
}
else
{
lean_object* v_metaTk_138_; lean_object* v___x_139_; 
v_metaTk_138_ = l_Lean_Syntax_getArg(v___x_133_, v___x_68_);
lean_dec(v___x_133_);
v___x_139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_139_, 0, v_metaTk_138_);
v___y_110_ = v_publicTk_127_;
v_metaTk_111_ = v___x_139_;
goto v___jp_109_;
}
}
}
else
{
lean_object* v___x_140_; 
lean_dec(v___x_128_);
v___x_140_ = lean_box(0);
v___y_110_ = v_publicTk_127_;
v_metaTk_111_ = v___x_140_;
goto v___jp_109_;
}
}
}
v___jp_70_:
{
size_t v___x_72_; size_t v___x_73_; lean_object* v___x_74_; 
v___x_72_ = ((size_t)1ULL);
v___x_73_ = lean_usize_add(v_i_63_, v___x_72_);
v___x_74_ = lean_array_uset(v_bs_x27_69_, v_i_63_, v___y_71_);
v_i_63_ = v___x_73_;
v_bs_64_ = v___x_74_;
goto _start;
}
v___jp_76_:
{
if (!lean_is_scalar(v___y_80_))
{
lean_object* v___x_84_; 
lean_dec_ref_known(v___y_80_, 1);
v___x_84_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_84_, 0, v___y_79_);
lean_ctor_set_uint8(v___x_84_, sizeof(void*)*1, v___y_78_);
lean_ctor_set_uint8(v___x_84_, sizeof(void*)*1 + 1, v___y_81_);
lean_ctor_set_uint8(v___x_84_, sizeof(void*)*1 + 2, v___y_77_);
v___y_71_ = v___x_84_;
goto v___jp_70_;
}
else
{
uint8_t v___x_82_; lean_object* v___x_83_; 
v___x_82_ = 0;
v___x_83_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_83_, 0, v___y_79_);
lean_ctor_set_uint8(v___x_83_, sizeof(void*)*1, v___y_78_);
lean_ctor_set_uint8(v___x_83_, sizeof(void*)*1 + 1, v___y_81_);
lean_ctor_set_uint8(v___x_83_, sizeof(void*)*1 + 2, v___x_82_);
v___y_71_ = v___x_83_;
goto v___jp_70_;
}
}
v___jp_85_:
{
if (!lean_is_scalar(v___y_89_))
{
lean_dec_ref_known(v___y_89_, 1);
v___y_77_ = v___y_86_;
v___y_78_ = v___y_90_;
v___y_79_ = v___y_87_;
v___y_80_ = v___y_88_;
v___y_81_ = v___x_61_;
goto v___jp_76_;
}
else
{
if (!lean_is_scalar(v_moduleTk_60_))
{
uint8_t v___x_91_; 
v___x_91_ = 0;
v___y_77_ = v___y_86_;
v___y_78_ = v___y_90_;
v___y_79_ = v___y_87_;
v___y_80_ = v___y_88_;
v___y_81_ = v___x_91_;
goto v___jp_76_;
}
else
{
v___y_77_ = v___y_86_;
v___y_78_ = v___y_90_;
v___y_79_ = v___y_87_;
v___y_80_ = v___y_88_;
v___y_81_ = v___y_86_;
goto v___jp_76_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___boxed(lean_object* v_moduleTk_154_, lean_object* v___x_155_, lean_object* v_sz_156_, lean_object* v_i_157_, lean_object* v_bs_158_){
_start:
{
uint8_t v___x_1416__boxed_159_; size_t v_sz_boxed_160_; size_t v_i_boxed_161_; lean_object* v_res_162_; 
v___x_1416__boxed_159_ = lean_unbox(v___x_155_);
v_sz_boxed_160_ = lean_unbox_usize(v_sz_156_);
lean_dec(v_sz_156_);
v_i_boxed_161_ = lean_unbox_usize(v_i_157_);
lean_dec(v_i_157_);
v_res_162_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2(v_moduleTk_154_, v___x_1416__boxed_159_, v_sz_boxed_160_, v_i_boxed_161_, v_bs_158_);
lean_dec(v_moduleTk_154_);
return v_res_162_;
}
}
static lean_object* _init_l_Lean_Elab_HeaderSyntax_imports___closed__2(void){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_169_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__7));
v___x_170_ = lean_unsigned_to_nat(9u);
v___x_171_ = lean_unsigned_to_nat(42u);
v___x_172_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__6));
v___x_173_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__5));
v___x_174_ = l_mkPanicMessageWithDecl(v___x_173_, v___x_172_, v___x_171_, v___x_170_, v___x_169_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_imports(lean_object* v_stx_192_, uint8_t v_includeInit_193_){
_start:
{
lean_object* v___x_194_; uint8_t v___x_195_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_199_; 
v___x_194_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__1));
lean_inc(v_stx_192_);
v___x_195_ = l_Lean_Syntax_isOfKind(v_stx_192_, v___x_194_);
if (v___x_195_ == 0)
{
lean_object* v___x_204_; lean_object* v___x_205_; 
lean_dec(v_stx_192_);
v___x_204_ = lean_obj_once(&l_Lean_Elab_HeaderSyntax_imports___closed__2, &l_Lean_Elab_HeaderSyntax_imports___closed__2_once, _init_l_Lean_Elab_HeaderSyntax_imports___closed__2);
v___x_205_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0(v___x_204_);
return v___x_205_;
}
else
{
lean_object* v___x_206_; lean_object* v___y_208_; lean_object* v___y_209_; lean_object* v___y_212_; lean_object* v_preludeTk_213_; lean_object* v_moduleTk_225_; lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_206_ = lean_unsigned_to_nat(0u);
v___x_240_ = l_Lean_Syntax_getArg(v_stx_192_, v___x_206_);
v___x_241_ = l_Lean_Syntax_isNone(v___x_240_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_242_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_240_);
v___x_243_ = l_Lean_Syntax_matchesNull(v___x_240_, v___x_242_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; lean_object* v___x_245_; 
lean_dec(v___x_240_);
lean_dec(v_stx_192_);
v___x_244_ = lean_obj_once(&l_Lean_Elab_HeaderSyntax_imports___closed__2, &l_Lean_Elab_HeaderSyntax_imports___closed__2_once, _init_l_Lean_Elab_HeaderSyntax_imports___closed__2);
v___x_245_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0(v___x_244_);
return v___x_245_;
}
else
{
lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_246_ = l_Lean_Syntax_getArg(v___x_240_, v___x_206_);
lean_dec(v___x_240_);
v___x_247_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__9));
lean_inc(v___x_246_);
v___x_248_ = l_Lean_Syntax_isOfKind(v___x_246_, v___x_247_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; lean_object* v___x_250_; 
lean_dec(v___x_246_);
lean_dec(v_stx_192_);
v___x_249_ = lean_obj_once(&l_Lean_Elab_HeaderSyntax_imports___closed__2, &l_Lean_Elab_HeaderSyntax_imports___closed__2_once, _init_l_Lean_Elab_HeaderSyntax_imports___closed__2);
v___x_250_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0(v___x_249_);
return v___x_250_;
}
else
{
lean_object* v_moduleTk_251_; lean_object* v___x_252_; 
v_moduleTk_251_ = l_Lean_Syntax_getArg(v___x_246_, v___x_206_);
lean_dec(v___x_246_);
v___x_252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_252_, 0, v_moduleTk_251_);
v_moduleTk_225_ = v___x_252_;
goto v___jp_224_;
}
}
}
else
{
lean_object* v___x_253_; 
lean_dec(v___x_240_);
v___x_253_ = lean_box(0);
v_moduleTk_225_ = v___x_253_;
goto v___jp_224_;
}
v___jp_207_:
{
lean_object* v___x_210_; 
v___x_210_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__3));
v___y_197_ = v___y_208_;
v___y_198_ = v___y_209_;
v___y_199_ = v___x_210_;
goto v___jp_196_;
}
v___jp_211_:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v_importsStx_216_; 
v___x_214_ = lean_unsigned_to_nat(2u);
v___x_215_ = l_Lean_Syntax_getArg(v_stx_192_, v___x_214_);
lean_dec(v_stx_192_);
v_importsStx_216_ = l_Lean_Syntax_getArgs(v___x_215_);
lean_dec(v___x_215_);
if (!lean_is_scalar(v_preludeTk_213_))
{
lean_dec_ref_known(v_preludeTk_213_, 1);
v___y_208_ = v___y_212_;
v___y_209_ = v_importsStx_216_;
goto v___jp_207_;
}
else
{
if (v_includeInit_193_ == 0)
{
v___y_208_ = v___y_212_;
v___y_209_ = v_importsStx_216_;
goto v___jp_207_;
}
else
{
lean_object* v___x_217_; uint8_t v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_217_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__5));
v___x_218_ = 0;
v___x_219_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_219_, 0, v___x_217_);
lean_ctor_set_uint8(v___x_219_, sizeof(void*)*1, v___x_218_);
lean_ctor_set_uint8(v___x_219_, sizeof(void*)*1 + 1, v___x_195_);
lean_ctor_set_uint8(v___x_219_, sizeof(void*)*1 + 2, v___x_218_);
v___x_220_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_220_, 0, v___x_217_);
lean_ctor_set_uint8(v___x_220_, sizeof(void*)*1, v___x_218_);
lean_ctor_set_uint8(v___x_220_, sizeof(void*)*1 + 1, v___x_195_);
lean_ctor_set_uint8(v___x_220_, sizeof(void*)*1 + 2, v___x_195_);
v___x_221_ = lean_mk_empty_array_with_capacity(v___x_214_);
v___x_222_ = lean_array_push(v___x_221_, v___x_219_);
v___x_223_ = lean_array_push(v___x_222_, v___x_220_);
v___y_197_ = v___y_212_;
v___y_198_ = v_importsStx_216_;
v___y_199_ = v___x_223_;
goto v___jp_196_;
}
}
}
v___jp_224_:
{
lean_object* v___x_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_226_ = lean_unsigned_to_nat(1u);
v___x_227_ = l_Lean_Syntax_getArg(v_stx_192_, v___x_226_);
v___x_228_ = l_Lean_Syntax_isNone(v___x_227_);
if (v___x_228_ == 0)
{
uint8_t v___x_229_; 
lean_inc(v___x_227_);
v___x_229_ = l_Lean_Syntax_matchesNull(v___x_227_, v___x_226_);
if (v___x_229_ == 0)
{
lean_object* v___x_230_; lean_object* v___x_231_; 
lean_dec(v___x_227_);
lean_dec(v_moduleTk_225_);
lean_dec(v_stx_192_);
v___x_230_ = lean_obj_once(&l_Lean_Elab_HeaderSyntax_imports___closed__2, &l_Lean_Elab_HeaderSyntax_imports___closed__2_once, _init_l_Lean_Elab_HeaderSyntax_imports___closed__2);
v___x_231_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0(v___x_230_);
return v___x_231_;
}
else
{
lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_232_ = l_Lean_Syntax_getArg(v___x_227_, v___x_206_);
lean_dec(v___x_227_);
v___x_233_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__7));
lean_inc(v___x_232_);
v___x_234_ = l_Lean_Syntax_isOfKind(v___x_232_, v___x_233_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; lean_object* v___x_236_; 
lean_dec(v___x_232_);
lean_dec(v_moduleTk_225_);
lean_dec(v_stx_192_);
v___x_235_ = lean_obj_once(&l_Lean_Elab_HeaderSyntax_imports___closed__2, &l_Lean_Elab_HeaderSyntax_imports___closed__2_once, _init_l_Lean_Elab_HeaderSyntax_imports___closed__2);
v___x_236_ = l_panic___at___00Lean_Elab_HeaderSyntax_imports_spec__0(v___x_235_);
return v___x_236_;
}
else
{
lean_object* v_preludeTk_237_; lean_object* v___x_238_; 
v_preludeTk_237_ = l_Lean_Syntax_getArg(v___x_232_, v___x_206_);
lean_dec(v___x_232_);
v___x_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_238_, 0, v_preludeTk_237_);
v___y_212_ = v_moduleTk_225_;
v_preludeTk_213_ = v___x_238_;
goto v___jp_211_;
}
}
}
else
{
lean_object* v___x_239_; 
lean_dec(v___x_227_);
v___x_239_ = lean_box(0);
v___y_212_ = v_moduleTk_225_;
v_preludeTk_213_ = v___x_239_;
goto v___jp_211_;
}
}
}
v___jp_196_:
{
size_t v_sz_200_; size_t v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v_sz_200_ = lean_array_size(v___y_198_);
v___x_201_ = ((size_t)0ULL);
v___x_202_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2(v___y_197_, v___x_195_, v_sz_200_, v___x_201_, v___y_198_);
lean_dec(v___y_197_);
v___x_203_ = l_Array_append___redArg(v___y_199_, v___x_202_);
lean_dec_ref(v___x_202_);
return v___x_203_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_imports___boxed(lean_object* v_stx_254_, lean_object* v_includeInit_255_){
_start:
{
uint8_t v_includeInit_boxed_256_; lean_object* v_res_257_; 
v_includeInit_boxed_256_ = lean_unbox(v_includeInit_255_);
v_res_257_ = l_Lean_Elab_HeaderSyntax_imports(v_stx_254_, v_includeInit_boxed_256_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_HeaderSyntax_toModuleHeader(lean_object* v_stx_258_){
_start:
{
uint8_t v___x_259_; lean_object* v___x_260_; uint8_t v___x_261_; lean_object* v___x_262_; 
v___x_259_ = 1;
lean_inc(v_stx_258_);
v___x_260_ = l_Lean_Elab_HeaderSyntax_imports(v_stx_258_, v___x_259_);
v___x_261_ = l_Lean_Elab_HeaderSyntax_isModule(v_stx_258_);
lean_dec(v_stx_258_);
v___x_262_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_262_, 0, v___x_260_);
lean_ctor_set_uint8(v___x_262_, sizeof(void*)*1, v___x_261_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_headerToImports(lean_object* v_stx_263_, uint8_t v_includeInit_264_){
_start:
{
lean_object* v___x_265_; 
v___x_265_ = l_Lean_Elab_HeaderSyntax_imports(v_stx_263_, v_includeInit_264_);
return v___x_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_headerToImports___boxed(lean_object* v_stx_266_, lean_object* v_includeInit_267_){
_start:
{
uint8_t v_includeInit_boxed_268_; lean_object* v_res_269_; 
v_includeInit_boxed_268_ = lean_unbox(v_includeInit_267_);
v_res_269_ = l_Lean_Elab_headerToImports(v_stx_266_, v_includeInit_boxed_268_);
return v_res_269_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(lean_object* v_opts_270_, lean_object* v_opt_271_){
_start:
{
lean_object* v_name_272_; lean_object* v_defValue_273_; lean_object* v_map_274_; lean_object* v___x_275_; 
v_name_272_ = lean_ctor_get(v_opt_271_, 0);
v_defValue_273_ = lean_ctor_get(v_opt_271_, 1);
v_map_274_ = lean_ctor_get(v_opts_270_, 0);
v___x_275_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_274_, v_name_272_);
if (!lean_is_scalar(v___x_275_))
{
lean_object* v_val_277_; 
v_val_277_ = lean_ctor_get(v___x_275_, 0);
lean_inc(v_val_277_);
lean_dec_ref_known(v___x_275_, 1);
if (lean_obj_tag(v_val_277_) == 1)
{
uint8_t v_v_278_; 
v_v_278_ = lean_ctor_get_uint8(v_val_277_, 0);
lean_dec_ref_known(v_val_277_, 0);
return v_v_278_;
}
else
{
uint8_t v___x_279_; 
lean_dec(v_val_277_);
v___x_279_ = lean_unbox(v_defValue_273_);
return v___x_279_;
}
}
else
{
uint8_t v___x_276_; 
v___x_276_ = lean_unbox(v_defValue_273_);
return v___x_276_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0___boxed(lean_object* v_opts_280_, lean_object* v_opt_281_){
_start:
{
uint8_t v_res_282_; lean_object* v_r_283_; 
v_res_282_ = l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(v_opts_280_, v_opt_281_);
lean_dec_ref(v_opt_281_);
lean_dec_ref(v_opts_280_);
v_r_283_ = lean_box(v_res_282_);
return v_r_283_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___redArg(lean_object* v_s_284_, lean_object* v_a_285_, uint8_t v_b_286_){
_start:
{
uint8_t v___x_287_; 
v___x_287_ = 0;
switch(lean_obj_tag(v_a_285_))
{
case 0:
{
lean_object* v_pos_288_; lean_object* v_startInclusive_289_; lean_object* v_endExclusive_290_; lean_object* v___x_291_; uint8_t v_decide_292_; 
v_pos_288_ = lean_ctor_get(v_a_285_, 0);
lean_inc(v_pos_288_);
lean_dec_ref_known(v_a_285_, 1);
v_startInclusive_289_ = lean_ctor_get(v_s_284_, 1);
v_endExclusive_290_ = lean_ctor_get(v_s_284_, 2);
v___x_291_ = lean_nat_sub(v_endExclusive_290_, v_startInclusive_289_);
v_decide_292_ = lean_nat_dec_eq(v_pos_288_, v___x_291_);
lean_dec(v___x_291_);
lean_dec(v_pos_288_);
if (v_decide_292_ == 0)
{
uint8_t v___x_293_; 
v___x_293_ = 1;
return v___x_293_;
}
else
{
return v_decide_292_;
}
}
case 1:
{
lean_object* v_pos_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_307_; 
v_pos_294_ = lean_ctor_get(v_a_285_, 0);
v_isSharedCheck_307_ = !lean_is_exclusive(v_a_285_);
if (v_isSharedCheck_307_ == 0)
{
v___x_296_ = v_a_285_;
v_isShared_297_ = v_isSharedCheck_307_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_pos_294_);
lean_dec(v_a_285_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_307_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v_str_298_; lean_object* v_startInclusive_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_304_; 
v_str_298_ = lean_ctor_get(v_s_284_, 0);
v_startInclusive_299_ = lean_ctor_get(v_s_284_, 1);
v___x_300_ = lean_nat_add(v_startInclusive_299_, v_pos_294_);
lean_dec(v_pos_294_);
v___x_301_ = lean_string_utf8_next_fast(v_str_298_, v___x_300_);
lean_dec(v___x_300_);
v___x_302_ = lean_nat_sub(v___x_301_, v_startInclusive_299_);
if (v_isShared_297_ == 0)
{
lean_ctor_set_tag(v___x_296_, 0);
lean_ctor_set(v___x_296_, 0, v___x_302_);
v___x_304_ = v___x_296_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_302_);
v___x_304_ = v_reuseFailAlloc_306_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
v_a_285_ = v___x_304_;
v_b_286_ = v___x_287_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_308_; lean_object* v_table_309_; lean_object* v_stackPos_310_; lean_object* v_needlePos_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_364_; 
v_needle_308_ = lean_ctor_get(v_a_285_, 0);
v_table_309_ = lean_ctor_get(v_a_285_, 1);
v_stackPos_310_ = lean_ctor_get(v_a_285_, 2);
v_needlePos_311_ = lean_ctor_get(v_a_285_, 3);
v_isSharedCheck_364_ = !lean_is_exclusive(v_a_285_);
if (v_isSharedCheck_364_ == 0)
{
v___x_313_ = v_a_285_;
v_isShared_314_ = v_isSharedCheck_364_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_needlePos_311_);
lean_inc(v_stackPos_310_);
lean_inc(v_table_309_);
lean_inc(v_needle_308_);
lean_dec(v_a_285_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_364_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v_str_315_; lean_object* v_startInclusive_316_; lean_object* v_endExclusive_317_; lean_object* v_str_318_; lean_object* v_startInclusive_319_; lean_object* v_endExclusive_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; 
v_str_315_ = lean_ctor_get(v_needle_308_, 0);
v_startInclusive_316_ = lean_ctor_get(v_needle_308_, 1);
v_endExclusive_317_ = lean_ctor_get(v_needle_308_, 2);
v_str_318_ = lean_ctor_get(v_s_284_, 0);
v_startInclusive_319_ = lean_ctor_get(v_s_284_, 1);
v_endExclusive_320_ = lean_ctor_get(v_s_284_, 2);
v___x_321_ = lean_nat_sub(v_stackPos_310_, v_needlePos_311_);
v___x_322_ = lean_nat_sub(v_endExclusive_317_, v_startInclusive_316_);
v___x_323_ = lean_nat_add(v___x_321_, v___x_322_);
v___x_324_ = lean_nat_sub(v_endExclusive_320_, v_startInclusive_319_);
v___x_325_ = lean_nat_dec_le(v___x_323_, v___x_324_);
lean_dec(v___x_323_);
if (v___x_325_ == 0)
{
uint8_t v___x_326_; 
lean_dec(v___x_322_);
lean_del_object(v___x_313_);
lean_dec(v_needlePos_311_);
lean_dec(v_stackPos_310_);
lean_dec_ref(v_table_309_);
lean_dec_ref(v_needle_308_);
v___x_326_ = lean_nat_dec_lt(v___x_321_, v___x_324_);
lean_dec(v___x_324_);
lean_dec(v___x_321_);
if (v___x_326_ == 0)
{
return v_b_286_;
}
else
{
lean_object* v___x_327_; 
v___x_327_ = lean_box(3);
v_a_285_ = v___x_327_;
v_b_286_ = v___x_287_;
goto _start;
}
}
else
{
lean_object* v___x_329_; uint8_t v_stackByte_330_; lean_object* v___x_331_; uint8_t v_patByte_332_; uint8_t v___x_333_; 
lean_dec(v___x_324_);
lean_dec(v___x_321_);
v___x_329_ = lean_nat_add(v_startInclusive_319_, v_stackPos_310_);
v_stackByte_330_ = lean_string_get_byte_fast(v_str_318_, v___x_329_);
v___x_331_ = lean_nat_add(v_startInclusive_316_, v_needlePos_311_);
v_patByte_332_ = lean_string_get_byte_fast(v_str_315_, v___x_331_);
v___x_333_ = lean_uint8_dec_eq(v_stackByte_330_, v_patByte_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; uint8_t v_decide_335_; 
lean_dec(v___x_322_);
v___x_334_ = lean_unsigned_to_nat(0u);
v_decide_335_ = lean_nat_dec_eq(v_needlePos_311_, v___x_334_);
if (v_decide_335_ == 0)
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v_newNeedlePos_338_; uint8_t v___x_339_; 
v___x_336_ = lean_unsigned_to_nat(1u);
v___x_337_ = lean_nat_sub(v_needlePos_311_, v___x_336_);
lean_dec(v_needlePos_311_);
v_newNeedlePos_338_ = lean_array_fget_borrowed(v_table_309_, v___x_337_);
lean_dec(v___x_337_);
v___x_339_ = lean_nat_dec_eq(v_newNeedlePos_338_, v___x_334_);
if (v___x_339_ == 0)
{
lean_object* v___x_341_; 
lean_inc(v_newNeedlePos_338_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 3, v_newNeedlePos_338_);
v___x_341_ = v___x_313_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v_needle_308_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_table_309_);
lean_ctor_set(v_reuseFailAlloc_343_, 2, v_stackPos_310_);
lean_ctor_set(v_reuseFailAlloc_343_, 3, v_newNeedlePos_338_);
v___x_341_ = v_reuseFailAlloc_343_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
v_a_285_ = v___x_341_;
v_b_286_ = v___x_287_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_344_; lean_object* v___x_346_; 
v_nextStackPos_344_ = l_String_Slice_posGE___redArg(v_s_284_, v_stackPos_310_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 3, v___x_334_);
lean_ctor_set(v___x_313_, 2, v_nextStackPos_344_);
v___x_346_ = v___x_313_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_needle_308_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_table_309_);
lean_ctor_set(v_reuseFailAlloc_348_, 2, v_nextStackPos_344_);
lean_ctor_set(v_reuseFailAlloc_348_, 3, v___x_334_);
v___x_346_ = v_reuseFailAlloc_348_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
v_a_285_ = v___x_346_;
v_b_286_ = v___x_287_;
goto _start;
}
}
}
else
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v_nextStackPos_351_; lean_object* v___x_353_; 
lean_dec(v_needlePos_311_);
v___x_349_ = lean_unsigned_to_nat(1u);
v___x_350_ = lean_nat_add(v_stackPos_310_, v___x_349_);
lean_dec(v_stackPos_310_);
v_nextStackPos_351_ = l_String_Slice_posGE___redArg(v_s_284_, v___x_350_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 3, v___x_334_);
lean_ctor_set(v___x_313_, 2, v_nextStackPos_351_);
v___x_353_ = v___x_313_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_needle_308_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v_table_309_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v_nextStackPos_351_);
lean_ctor_set(v_reuseFailAlloc_355_, 3, v___x_334_);
v___x_353_ = v_reuseFailAlloc_355_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
v_a_285_ = v___x_353_;
v_b_286_ = v___x_287_;
goto _start;
}
}
}
else
{
lean_object* v___x_356_; lean_object* v_nextNeedlePos_357_; uint8_t v_decide_358_; 
v___x_356_ = lean_unsigned_to_nat(1u);
v_nextNeedlePos_357_ = lean_nat_add(v_needlePos_311_, v___x_356_);
lean_dec(v_needlePos_311_);
v_decide_358_ = lean_nat_dec_eq(v_nextNeedlePos_357_, v___x_322_);
lean_dec(v___x_322_);
if (v_decide_358_ == 0)
{
lean_object* v_nextStackPos_359_; lean_object* v___x_361_; 
v_nextStackPos_359_ = lean_nat_add(v_stackPos_310_, v___x_356_);
lean_dec(v_stackPos_310_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 3, v_nextNeedlePos_357_);
lean_ctor_set(v___x_313_, 2, v_nextStackPos_359_);
v___x_361_ = v___x_313_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_needle_308_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_table_309_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_nextStackPos_359_);
lean_ctor_set(v_reuseFailAlloc_363_, 3, v_nextNeedlePos_357_);
v___x_361_ = v_reuseFailAlloc_363_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
v_a_285_ = v___x_361_;
goto _start;
}
}
else
{
lean_dec(v_nextNeedlePos_357_);
lean_del_object(v___x_313_);
lean_dec(v_stackPos_310_);
lean_dec_ref(v_table_309_);
lean_dec_ref(v_needle_308_);
return v_decide_358_;
}
}
}
}
}
case 3:
{
return v_b_286_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___redArg___boxed(lean_object* v_s_365_, lean_object* v_a_366_, lean_object* v_b_367_){
_start:
{
uint8_t v_b_boxed_368_; uint8_t v_res_369_; lean_object* v_r_370_; 
v_b_boxed_368_ = lean_unbox(v_b_367_);
v_res_369_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___redArg(v_s_365_, v_a_366_, v_b_boxed_368_);
lean_dec_ref(v_s_365_);
v_r_370_ = lean_box(v_res_369_);
return v_r_370_;
}
}
static lean_object* _init_l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__2(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_376_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__1));
v___x_377_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_376_);
return v___x_377_;
}
}
static lean_object* _init_l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__3(void){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_378_ = lean_unsigned_to_nat(0u);
v___x_379_ = lean_obj_once(&l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__2, &l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__2_once, _init_l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__2);
v___x_380_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__1));
v___x_381_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set(v___x_381_, 1, v___x_379_);
lean_ctor_set(v___x_381_, 2, v___x_378_);
lean_ctor_set(v___x_381_, 3, v___x_378_);
return v___x_381_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2(lean_object* v_s_382_){
_start:
{
lean_object* v___x_383_; uint8_t v___x_384_; uint8_t v___x_385_; 
v___x_383_ = lean_obj_once(&l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__3, &l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__3_once, _init_l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___closed__3);
v___x_384_ = 0;
v___x_385_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___redArg(v_s_382_, v___x_383_, v___x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2___boxed(lean_object* v_s_386_){
_start:
{
uint8_t v_res_387_; lean_object* v_r_388_; 
v_res_387_ = l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2(v_s_386_);
lean_dec_ref(v_s_386_);
v_r_388_ = lean_box(v_res_387_);
return v_r_388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkDeprecatedImports_spec__3(lean_object* v_as_389_, size_t v_sz_390_, size_t v_i_391_, lean_object* v_b_392_){
_start:
{
lean_object* v_a_394_; uint8_t v___x_398_; 
v___x_398_ = lean_usize_dec_lt(v_i_391_, v_sz_390_);
if (v___x_398_ == 0)
{
return v_b_392_;
}
else
{
lean_object* v_fst_399_; lean_object* v_snd_400_; lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_475_; 
v_fst_399_ = lean_ctor_get(v_b_392_, 0);
v_snd_400_ = lean_ctor_get(v_b_392_, 1);
v_isSharedCheck_475_ = !lean_is_exclusive(v_b_392_);
if (v_isSharedCheck_475_ == 0)
{
v___x_402_ = v_b_392_;
v_isShared_403_ = v_isSharedCheck_475_;
goto v_resetjp_401_;
}
else
{
lean_inc(v_snd_400_);
lean_inc(v_fst_399_);
lean_dec(v_b_392_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_475_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v___x_404_; lean_object* v_a_405_; lean_object* v___y_407_; lean_object* v_ignoreDeprecatedImports_408_; uint8_t v___x_420_; 
v___x_404_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__4));
v_a_405_ = lean_array_uget_borrowed(v_as_389_, v_i_391_);
lean_inc(v_a_405_);
v___x_420_ = l_Lean_Syntax_isOfKind(v_a_405_, v___x_404_);
if (v___x_420_ == 0)
{
lean_object* v___x_421_; 
lean_del_object(v___x_402_);
v___x_421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_421_, 0, v_fst_399_);
lean_ctor_set(v___x_421_, 1, v_snd_400_);
v_a_394_ = v___x_421_;
goto v___jp_393_;
}
else
{
lean_object* v___x_422_; lean_object* v___x_447_; lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_447_ = lean_unsigned_to_nat(1u);
v___x_467_ = l_Lean_Syntax_getArg(v_a_405_, v___x_422_);
v___x_468_ = l_Lean_Syntax_isNone(v___x_467_);
if (v___x_468_ == 0)
{
uint8_t v___x_469_; 
lean_inc(v___x_467_);
v___x_469_ = l_Lean_Syntax_matchesNull(v___x_467_, v___x_447_);
if (v___x_469_ == 0)
{
lean_object* v___x_470_; 
lean_dec(v___x_467_);
lean_del_object(v___x_402_);
v___x_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_470_, 0, v_fst_399_);
lean_ctor_set(v___x_470_, 1, v_snd_400_);
v_a_394_ = v___x_470_;
goto v___jp_393_;
}
else
{
lean_object* v___x_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_471_ = l_Lean_Syntax_getArg(v___x_467_, v___x_422_);
lean_dec(v___x_467_);
v___x_472_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__14));
v___x_473_ = l_Lean_Syntax_isOfKind(v___x_471_, v___x_472_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; 
lean_del_object(v___x_402_);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v_fst_399_);
lean_ctor_set(v___x_474_, 1, v_snd_400_);
v_a_394_ = v___x_474_;
goto v___jp_393_;
}
else
{
goto v___jp_458_;
}
}
}
else
{
lean_dec(v___x_467_);
goto v___jp_458_;
}
v___jp_423_:
{
lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; 
v___x_424_ = lean_unsigned_to_nat(5u);
v___x_425_ = l_Lean_Syntax_getArg(v_a_405_, v___x_424_);
v___x_426_ = l_Lean_Syntax_matchesNull(v___x_425_, v___x_422_);
if (v___x_426_ == 0)
{
lean_object* v___x_427_; 
lean_del_object(v___x_402_);
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v_fst_399_);
lean_ctor_set(v___x_427_, 1, v_snd_400_);
v_a_394_ = v___x_427_;
goto v___jp_393_;
}
else
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_unsigned_to_nat(4u);
v___x_429_ = l_Lean_Syntax_getArg(v_a_405_, v___x_428_);
v___x_430_ = l_Lean_Syntax_getTrailing_x3f(v_a_405_);
if (!lean_is_scalar(v___x_430_))
{
lean_object* v_val_431_; lean_object* v_str_432_; lean_object* v_startPos_433_; lean_object* v_stopPos_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_446_; 
v_val_431_ = lean_ctor_get(v___x_430_, 0);
lean_inc(v_val_431_);
lean_dec_ref_known(v___x_430_, 1);
v_str_432_ = lean_ctor_get(v_val_431_, 0);
v_startPos_433_ = lean_ctor_get(v_val_431_, 1);
v_stopPos_434_ = lean_ctor_get(v_val_431_, 2);
v_isSharedCheck_446_ = !lean_is_exclusive(v_val_431_);
if (v_isSharedCheck_446_ == 0)
{
v___x_436_ = v_val_431_;
v_isShared_437_ = v_isSharedCheck_446_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_stopPos_434_);
lean_inc(v_startPos_433_);
lean_inc(v_str_432_);
lean_dec(v_val_431_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_446_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_438_ = lean_string_utf8_extract(v_str_432_, v_startPos_433_, v_stopPos_434_);
lean_dec(v_stopPos_434_);
lean_dec(v_startPos_433_);
lean_dec_ref(v_str_432_);
v___x_439_ = lean_string_utf8_byte_size(v___x_438_);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 2, v___x_439_);
lean_ctor_set(v___x_436_, 1, v___x_422_);
lean_ctor_set(v___x_436_, 0, v___x_438_);
v___x_441_ = v___x_436_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v___x_422_);
lean_ctor_set(v_reuseFailAlloc_445_, 2, v___x_439_);
v___x_441_ = v_reuseFailAlloc_445_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
uint8_t v___x_442_; 
v___x_442_ = l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2(v___x_441_);
lean_dec_ref(v___x_441_);
if (v___x_442_ == 0)
{
v___y_407_ = v___x_429_;
v_ignoreDeprecatedImports_408_ = v_fst_399_;
goto v___jp_406_;
}
else
{
lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_443_ = l_Lean_TSyntax_getId(v___x_429_);
v___x_444_ = l_Lean_NameSet_insert(v_fst_399_, v___x_443_);
v___y_407_ = v___x_429_;
v_ignoreDeprecatedImports_408_ = v___x_444_;
goto v___jp_406_;
}
}
}
}
else
{
v___y_407_ = v___x_429_;
v_ignoreDeprecatedImports_408_ = v_fst_399_;
goto v___jp_406_;
}
}
}
v___jp_448_:
{
lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_449_ = lean_unsigned_to_nat(3u);
v___x_450_ = l_Lean_Syntax_getArg(v_a_405_, v___x_449_);
v___x_451_ = l_Lean_Syntax_isNone(v___x_450_);
if (v___x_451_ == 0)
{
uint8_t v___x_452_; 
lean_inc(v___x_450_);
v___x_452_ = l_Lean_Syntax_matchesNull(v___x_450_, v___x_447_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; 
lean_dec(v___x_450_);
lean_del_object(v___x_402_);
v___x_453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_453_, 0, v_fst_399_);
lean_ctor_set(v___x_453_, 1, v_snd_400_);
v_a_394_ = v___x_453_;
goto v___jp_393_;
}
else
{
lean_object* v___x_454_; lean_object* v___x_455_; uint8_t v___x_456_; 
v___x_454_ = l_Lean_Syntax_getArg(v___x_450_, v___x_422_);
lean_dec(v___x_450_);
v___x_455_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__10));
v___x_456_ = l_Lean_Syntax_isOfKind(v___x_454_, v___x_455_);
if (v___x_456_ == 0)
{
lean_object* v___x_457_; 
lean_del_object(v___x_402_);
v___x_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_457_, 0, v_fst_399_);
lean_ctor_set(v___x_457_, 1, v_snd_400_);
v_a_394_ = v___x_457_;
goto v___jp_393_;
}
else
{
goto v___jp_423_;
}
}
}
else
{
lean_dec(v___x_450_);
goto v___jp_423_;
}
}
v___jp_458_:
{
lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_459_ = l_Lean_Syntax_getArg(v_a_405_, v___x_447_);
v___x_460_ = l_Lean_Syntax_isNone(v___x_459_);
if (v___x_460_ == 0)
{
uint8_t v___x_461_; 
lean_inc(v___x_459_);
v___x_461_ = l_Lean_Syntax_matchesNull(v___x_459_, v___x_447_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; 
lean_dec(v___x_459_);
lean_del_object(v___x_402_);
v___x_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_462_, 0, v_fst_399_);
lean_ctor_set(v___x_462_, 1, v_snd_400_);
v_a_394_ = v___x_462_;
goto v___jp_393_;
}
else
{
lean_object* v___x_463_; lean_object* v___x_464_; uint8_t v___x_465_; 
v___x_463_ = l_Lean_Syntax_getArg(v___x_459_, v___x_422_);
lean_dec(v___x_459_);
v___x_464_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__12));
v___x_465_ = l_Lean_Syntax_isOfKind(v___x_463_, v___x_464_);
if (v___x_465_ == 0)
{
lean_object* v___x_466_; 
lean_del_object(v___x_402_);
v___x_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_466_, 0, v_fst_399_);
lean_ctor_set(v___x_466_, 1, v_snd_400_);
v_a_394_ = v___x_466_;
goto v___jp_393_;
}
else
{
goto v___jp_448_;
}
}
}
else
{
lean_dec(v___x_459_);
goto v___jp_448_;
}
}
}
v___jp_406_:
{
uint8_t v___x_409_; lean_object* v___x_410_; 
v___x_409_ = 0;
v___x_410_ = l_Lean_Syntax_getPos_x3f(v_a_405_, v___x_409_);
if (lean_obj_tag(v___x_410_) == 1)
{
lean_object* v_val_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_415_; 
v_val_411_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_val_411_);
lean_dec_ref_known(v___x_410_, 1);
v___x_412_ = l_Lean_TSyntax_getId(v___y_407_);
lean_dec(v___y_407_);
v___x_413_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_412_, v_val_411_, v_snd_400_);
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 1, v___x_413_);
lean_ctor_set(v___x_402_, 0, v_ignoreDeprecatedImports_408_);
v___x_415_ = v___x_402_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v_ignoreDeprecatedImports_408_);
lean_ctor_set(v_reuseFailAlloc_416_, 1, v___x_413_);
v___x_415_ = v_reuseFailAlloc_416_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
v_a_394_ = v___x_415_;
goto v___jp_393_;
}
}
else
{
lean_object* v___x_418_; 
lean_dec(v___x_410_);
lean_dec(v___y_407_);
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 0, v_ignoreDeprecatedImports_408_);
v___x_418_ = v___x_402_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_ignoreDeprecatedImports_408_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_snd_400_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
v_a_394_ = v___x_418_;
goto v___jp_393_;
}
}
}
}
}
v___jp_393_:
{
size_t v___x_395_; size_t v___x_396_; 
v___x_395_ = ((size_t)1ULL);
v___x_396_ = lean_usize_add(v_i_391_, v___x_395_);
v_i_391_ = v___x_396_;
v_b_392_ = v_a_394_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkDeprecatedImports_spec__3___boxed(lean_object* v_as_476_, lean_object* v_sz_477_, lean_object* v_i_478_, lean_object* v_b_479_){
_start:
{
size_t v_sz_boxed_480_; size_t v_i_boxed_481_; lean_object* v_res_482_; 
v_sz_boxed_480_ = lean_unbox_usize(v_sz_477_);
lean_dec(v_sz_477_);
v_i_boxed_481_ = lean_unbox_usize(v_i_478_);
lean_dec(v_i_478_);
v_res_482_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkDeprecatedImports_spec__3(v_as_476_, v_sz_boxed_480_, v_i_boxed_481_, v_b_479_);
lean_dec_ref(v_as_476_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5(lean_object* v_o_486_, lean_object* v_k_487_, uint8_t v_v_488_){
_start:
{
lean_object* v_map_489_; uint8_t v_hasTrace_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_504_; 
v_map_489_ = lean_ctor_get(v_o_486_, 0);
v_hasTrace_490_ = lean_ctor_get_uint8(v_o_486_, sizeof(void*)*1);
v_isSharedCheck_504_ = !lean_is_exclusive(v_o_486_);
if (v_isSharedCheck_504_ == 0)
{
v___x_492_ = v_o_486_;
v_isShared_493_ = v_isSharedCheck_504_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_map_489_);
lean_dec(v_o_486_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_504_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_494_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_494_, 0, v_v_488_);
lean_inc(v_k_487_);
v___x_495_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_487_, v___x_494_, v_map_489_);
if (v_hasTrace_490_ == 0)
{
lean_object* v___x_496_; uint8_t v___x_497_; lean_object* v___x_499_; 
v___x_496_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___closed__1));
v___x_497_ = l_Lean_Name_isPrefixOf(v___x_496_, v_k_487_);
lean_dec(v_k_487_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 0, v___x_495_);
v___x_499_ = v___x_492_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v___x_495_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
lean_ctor_set_uint8(v___x_499_, sizeof(void*)*1, v___x_497_);
return v___x_499_;
}
}
else
{
lean_object* v___x_502_; 
lean_dec(v_k_487_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 0, v___x_495_);
v___x_502_ = v___x_492_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_503_, sizeof(void*)*1, v_hasTrace_490_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5___boxed(lean_object* v_o_505_, lean_object* v_k_506_, lean_object* v_v_507_){
_start:
{
uint8_t v_v_boxed_508_; lean_object* v_res_509_; 
v_v_boxed_508_ = lean_unbox(v_v_507_);
v_res_509_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5(v_o_505_, v_k_506_, v_v_boxed_508_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4(lean_object* v_opts_510_, lean_object* v_opt_511_, uint8_t v_val_512_){
_start:
{
lean_object* v_name_513_; lean_object* v___x_514_; 
v_name_513_ = lean_ctor_get(v_opt_511_, 0);
lean_inc(v_name_513_);
lean_dec_ref(v_opt_511_);
v___x_514_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4_spec__5(v_opts_510_, v_name_513_, v_val_512_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4___boxed(lean_object* v_opts_515_, lean_object* v_opt_516_, lean_object* v_val_517_){
_start:
{
uint8_t v_val_boxed_518_; lean_object* v_res_519_; 
v_val_boxed_518_ = lean_unbox(v_val_517_);
v_res_519_ = l_Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4(v_opts_515_, v_opt_516_, v_val_boxed_518_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1(lean_object* v_ignoreDeprecatedImports_525_, lean_object* v_env_526_, lean_object* v_inputCtx_527_, lean_object* v_importPositions_528_, lean_object* v_startPos_529_, lean_object* v_as_530_, size_t v_i_531_, size_t v_stop_532_, lean_object* v_b_533_){
_start:
{
lean_object* v___y_535_; uint8_t v___x_539_; 
v___x_539_ = lean_usize_dec_eq(v_i_531_, v_stop_532_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; lean_object* v_module_541_; uint8_t v___x_542_; 
v___x_540_ = lean_array_uget_borrowed(v_as_530_, v_i_531_);
v_module_541_ = lean_ctor_get(v___x_540_, 0);
v___x_542_ = l_Lean_NameSet_contains(v_ignoreDeprecatedImports_525_, v_module_541_);
if (v___x_542_ == 0)
{
lean_object* v___x_543_; 
v___x_543_ = l_Lean_Environment_getModuleIdx_x3f(v_env_526_, v_module_541_);
if (!lean_is_scalar(v___x_543_))
{
lean_object* v_val_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_575_; 
v_val_544_ = lean_ctor_get(v___x_543_, 0);
v_isSharedCheck_575_ = !lean_is_exclusive(v___x_543_);
if (v_isSharedCheck_575_ == 0)
{
v___x_546_ = v___x_543_;
v_isShared_547_ = v_isSharedCheck_575_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_val_544_);
lean_dec(v___x_543_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_575_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_548_; 
v___x_548_ = l_Lean_Environment_getDeprecatedModuleByIdx_x3f(v_env_526_, v_val_544_);
if (!lean_is_scalar(v___x_548_))
{
lean_object* v_val_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_574_; 
v_val_549_ = lean_ctor_get(v___x_548_, 0);
v_isSharedCheck_574_ = !lean_is_exclusive(v___x_548_);
if (v_isSharedCheck_574_ == 0)
{
v___x_551_ = v___x_548_;
v_isShared_552_ = v_isSharedCheck_574_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_val_549_);
lean_dec(v___x_548_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_574_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___y_554_; lean_object* v___x_572_; 
v___x_572_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_importPositions_528_, v_module_541_);
if (!lean_is_scalar(v___x_572_))
{
lean_object* v_val_573_; 
v_val_573_ = lean_ctor_get(v___x_572_, 0);
lean_inc(v_val_573_);
lean_dec_ref_known(v___x_572_, 1);
v___y_554_ = v_val_573_;
goto v___jp_553_;
}
else
{
lean_inc(v_startPos_529_);
v___y_554_ = v_startPos_529_;
goto v___jp_553_;
}
v___jp_553_:
{
lean_object* v_fileName_555_; lean_object* v_fileMap_556_; lean_object* v___x_557_; lean_object* v___x_558_; uint8_t v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_564_; 
v_fileName_555_ = lean_ctor_get(v_inputCtx_527_, 1);
v_fileMap_556_ = lean_ctor_get(v_inputCtx_527_, 2);
lean_inc_ref(v_fileMap_556_);
v___x_557_ = l_Lean_FileMap_toPosition(v_fileMap_556_, v___y_554_);
lean_dec(v___y_554_);
v___x_558_ = lean_box(0);
v___x_559_ = 1;
v___x_560_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0));
v___x_561_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__2));
lean_inc(v_module_541_);
v___x_562_ = l_Lean_formatDeprecatedModuleWarning(v_env_526_, v_val_544_, v_module_541_, v_val_549_);
lean_dec(v_val_544_);
if (v_isShared_552_ == 0)
{
lean_ctor_set_tag(v___x_551_, 3);
lean_ctor_set(v___x_551_, 0, v___x_562_);
v___x_564_ = v___x_551_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v___x_562_);
v___x_564_ = v_reuseFailAlloc_571_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v___x_566_; 
if (v_isShared_547_ == 0)
{
lean_ctor_set_tag(v___x_546_, 0);
lean_ctor_set(v___x_546_, 0, v___x_564_);
v___x_566_ = v___x_546_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_564_);
v___x_566_ = v_reuseFailAlloc_570_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_567_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_567_, 0, v___x_561_);
lean_ctor_set(v___x_567_, 1, v___x_566_);
lean_inc_ref(v_fileName_555_);
v___x_568_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_568_, 0, v_fileName_555_);
lean_ctor_set(v___x_568_, 1, v___x_557_);
lean_ctor_set(v___x_568_, 2, v___x_558_);
lean_ctor_set(v___x_568_, 3, v___x_560_);
lean_ctor_set(v___x_568_, 4, v___x_567_);
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*5, v___x_542_);
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*5 + 1, v___x_559_);
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*5 + 2, v___x_542_);
v___x_569_ = l_Lean_MessageLog_add(v___x_568_, v_b_533_);
v___y_535_ = v___x_569_;
goto v___jp_534_;
}
}
}
}
}
else
{
lean_del_object(v___x_546_);
lean_dec(v_val_544_);
v___y_535_ = v_b_533_;
goto v___jp_534_;
}
}
}
else
{
v___y_535_ = v_b_533_;
goto v___jp_534_;
}
}
else
{
v___y_535_ = v_b_533_;
goto v___jp_534_;
}
}
else
{
lean_dec(v_startPos_529_);
lean_dec_ref(v_inputCtx_527_);
return v_b_533_;
}
v___jp_534_:
{
size_t v___x_536_; size_t v___x_537_; 
v___x_536_ = ((size_t)1ULL);
v___x_537_ = lean_usize_add(v_i_531_, v___x_536_);
v_i_531_ = v___x_537_;
v_b_533_ = v___y_535_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___boxed(lean_object* v_ignoreDeprecatedImports_576_, lean_object* v_env_577_, lean_object* v_inputCtx_578_, lean_object* v_importPositions_579_, lean_object* v_startPos_580_, lean_object* v_as_581_, lean_object* v_i_582_, lean_object* v_stop_583_, lean_object* v_b_584_){
_start:
{
size_t v_i_boxed_585_; size_t v_stop_boxed_586_; lean_object* v_res_587_; 
v_i_boxed_585_ = lean_unbox_usize(v_i_582_);
lean_dec(v_i_582_);
v_stop_boxed_586_ = lean_unbox_usize(v_stop_583_);
lean_dec(v_stop_583_);
v_res_587_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1(v_ignoreDeprecatedImports_576_, v_env_577_, v_inputCtx_578_, v_importPositions_579_, v_startPos_580_, v_as_581_, v_i_boxed_585_, v_stop_boxed_586_, v_b_584_);
lean_dec_ref(v_as_581_);
lean_dec(v_importPositions_579_);
lean_dec_ref(v_env_577_);
lean_dec(v_ignoreDeprecatedImports_576_);
return v_res_587_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedImports___closed__0(void){
_start:
{
lean_object* v_importPositions_588_; lean_object* v_ignoreDeprecatedImports_589_; lean_object* v___x_590_; 
v_importPositions_588_ = lean_box(1);
v_ignoreDeprecatedImports_589_ = l_Lean_NameSet_empty;
v___x_590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_590_, 0, v_ignoreDeprecatedImports_589_);
lean_ctor_set(v___x_590_, 1, v_importPositions_588_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedImports(lean_object* v_env_591_, lean_object* v_imports_592_, lean_object* v_opts_593_, lean_object* v_inputCtx_594_, lean_object* v_startPos_595_, lean_object* v_messages_596_, lean_object* v_headerStx_x3f_597_, lean_object* v_origHeaderStx_x3f_598_){
_start:
{
lean_object* v_opts_600_; lean_object* v_ignoreDeprecatedImports_601_; lean_object* v_importPositions_602_; lean_object* v_ignoreDeprecatedImports_611_; lean_object* v_importPositions_612_; lean_object* v___y_614_; lean_object* v_opts_615_; lean_object* v___y_623_; lean_object* v___y_624_; lean_object* v___y_625_; lean_object* v___y_649_; lean_object* v___y_650_; lean_object* v___y_651_; lean_object* v___y_652_; lean_object* v___y_653_; lean_object* v_moduleTk_654_; lean_object* v_val_664_; 
v_ignoreDeprecatedImports_611_ = l_Lean_NameSet_empty;
v_importPositions_612_ = lean_box(1);
if (!lean_is_scalar(v_origHeaderStx_x3f_598_))
{
lean_object* v_val_682_; 
lean_dec(v_headerStx_x3f_597_);
v_val_682_ = lean_ctor_get(v_origHeaderStx_x3f_598_, 0);
lean_inc(v_val_682_);
lean_dec_ref_known(v_origHeaderStx_x3f_598_, 1);
v_val_664_ = v_val_682_;
goto v___jp_663_;
}
else
{
if (lean_obj_tag(v_headerStx_x3f_597_) == 1)
{
lean_object* v_val_681_; 
v_val_681_ = lean_ctor_get(v_headerStx_x3f_597_, 0);
lean_inc(v_val_681_);
lean_dec_ref_known(v_headerStx_x3f_597_, 1);
v_val_664_ = v_val_681_;
goto v___jp_663_;
}
else
{
lean_dec(v_headerStx_x3f_597_);
v_opts_600_ = v_opts_593_;
v_ignoreDeprecatedImports_601_ = v_ignoreDeprecatedImports_611_;
v_importPositions_602_ = v_importPositions_612_;
goto v___jp_599_;
}
}
v___jp_599_:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = l_Lean_linter_deprecated_module;
v___x_604_ = l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(v_opts_600_, v___x_603_);
lean_dec_ref(v_opts_600_);
if (v___x_604_ == 0)
{
lean_dec(v_importPositions_602_);
lean_dec(v_ignoreDeprecatedImports_601_);
lean_dec(v_startPos_595_);
lean_dec_ref(v_inputCtx_594_);
return v_messages_596_;
}
else
{
lean_object* v___x_605_; lean_object* v___x_606_; uint8_t v___x_607_; 
v___x_605_ = lean_unsigned_to_nat(0u);
v___x_606_ = lean_array_get_size(v_imports_592_);
v___x_607_ = lean_nat_dec_lt(v___x_605_, v___x_606_);
if (v___x_607_ == 0)
{
lean_dec(v_importPositions_602_);
lean_dec(v_ignoreDeprecatedImports_601_);
lean_dec(v_startPos_595_);
lean_dec_ref(v_inputCtx_594_);
return v_messages_596_;
}
else
{
size_t v___x_608_; size_t v___x_609_; lean_object* v___x_610_; 
v___x_608_ = ((size_t)0ULL);
v___x_609_ = lean_usize_of_nat(v___x_606_);
v___x_610_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1(v_ignoreDeprecatedImports_601_, v_env_591_, v_inputCtx_594_, v_importPositions_602_, v_startPos_595_, v_imports_592_, v___x_608_, v___x_609_, v_messages_596_);
lean_dec(v_importPositions_602_);
lean_dec(v_ignoreDeprecatedImports_601_);
return v___x_610_;
}
}
}
v___jp_613_:
{
lean_object* v___x_616_; size_t v_sz_617_; size_t v___x_618_; lean_object* v___x_619_; lean_object* v_fst_620_; lean_object* v_snd_621_; 
v___x_616_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedImports___closed__0, &l_Lean_Elab_checkDeprecatedImports___closed__0_once, _init_l_Lean_Elab_checkDeprecatedImports___closed__0);
v_sz_617_ = lean_array_size(v___y_614_);
v___x_618_ = ((size_t)0ULL);
v___x_619_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkDeprecatedImports_spec__3(v___y_614_, v_sz_617_, v___x_618_, v___x_616_);
lean_dec_ref(v___y_614_);
v_fst_620_ = lean_ctor_get(v___x_619_, 0);
lean_inc(v_fst_620_);
v_snd_621_ = lean_ctor_get(v___x_619_, 1);
lean_inc(v_snd_621_);
lean_dec_ref(v___x_619_);
v_opts_600_ = v_opts_615_;
v_ignoreDeprecatedImports_601_ = v_fst_620_;
v_importPositions_602_ = v_snd_621_;
goto v___jp_599_;
}
v___jp_622_:
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v_importsStx_628_; 
v___x_626_ = lean_unsigned_to_nat(2u);
v___x_627_ = l_Lean_Syntax_getArg(v___y_624_, v___x_626_);
lean_dec(v___y_624_);
v_importsStx_628_ = l_Lean_Syntax_getArgs(v___x_627_);
lean_dec(v___x_627_);
if (!lean_is_scalar(v___y_623_))
{
lean_object* v_val_629_; lean_object* v___x_630_; 
v_val_629_ = lean_ctor_get(v___y_623_, 0);
lean_inc(v_val_629_);
lean_dec_ref_known(v___y_623_, 1);
v___x_630_ = l_Lean_Syntax_getTrailing_x3f(v_val_629_);
lean_dec(v_val_629_);
if (!lean_is_scalar(v___x_630_))
{
lean_object* v_val_631_; lean_object* v_str_632_; lean_object* v_startPos_633_; lean_object* v_stopPos_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_647_; 
v_val_631_ = lean_ctor_get(v___x_630_, 0);
lean_inc(v_val_631_);
lean_dec_ref_known(v___x_630_, 1);
v_str_632_ = lean_ctor_get(v_val_631_, 0);
v_startPos_633_ = lean_ctor_get(v_val_631_, 1);
v_stopPos_634_ = lean_ctor_get(v_val_631_, 2);
v_isSharedCheck_647_ = !lean_is_exclusive(v_val_631_);
if (v_isSharedCheck_647_ == 0)
{
v___x_636_ = v_val_631_;
v_isShared_637_ = v_isSharedCheck_647_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_stopPos_634_);
lean_inc(v_startPos_633_);
lean_inc(v_str_632_);
lean_dec(v_val_631_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_647_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_641_; 
v___x_638_ = lean_string_utf8_extract(v_str_632_, v_startPos_633_, v_stopPos_634_);
lean_dec(v_stopPos_634_);
lean_dec(v_startPos_633_);
lean_dec_ref(v_str_632_);
v___x_639_ = lean_string_utf8_byte_size(v___x_638_);
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 2, v___x_639_);
lean_ctor_set(v___x_636_, 1, v___y_625_);
lean_ctor_set(v___x_636_, 0, v___x_638_);
v___x_641_ = v___x_636_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_638_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v___y_625_);
lean_ctor_set(v_reuseFailAlloc_646_, 2, v___x_639_);
v___x_641_ = v_reuseFailAlloc_646_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
uint8_t v___x_642_; 
v___x_642_ = l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2(v___x_641_);
lean_dec_ref(v___x_641_);
if (v___x_642_ == 0)
{
v___y_614_ = v_importsStx_628_;
v_opts_615_ = v_opts_593_;
goto v___jp_613_;
}
else
{
lean_object* v___x_643_; uint8_t v___x_644_; lean_object* v_opts_645_; 
v___x_643_ = l_Lean_linter_deprecated_module;
v___x_644_ = 0;
v_opts_645_ = l_Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4(v_opts_593_, v___x_643_, v___x_644_);
v___y_614_ = v_importsStx_628_;
v_opts_615_ = v_opts_645_;
goto v___jp_613_;
}
}
}
}
else
{
lean_dec(v___y_625_);
v___y_614_ = v_importsStx_628_;
v_opts_615_ = v_opts_593_;
goto v___jp_613_;
}
}
else
{
lean_dec(v___y_625_);
v___y_614_ = v_importsStx_628_;
v_opts_615_ = v_opts_593_;
goto v___jp_613_;
}
}
v___jp_648_:
{
lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_655_ = lean_unsigned_to_nat(1u);
v___x_656_ = l_Lean_Syntax_getArg(v___y_652_, v___x_655_);
v___x_657_ = l_Lean_Syntax_isNone(v___x_656_);
if (v___x_657_ == 0)
{
uint8_t v___x_658_; 
lean_inc(v___x_656_);
v___x_658_ = l_Lean_Syntax_matchesNull(v___x_656_, v___x_655_);
if (v___x_658_ == 0)
{
lean_dec(v___x_656_);
lean_dec(v_moduleTk_654_);
lean_dec(v___y_653_);
lean_dec(v___y_652_);
v_opts_600_ = v_opts_593_;
v_ignoreDeprecatedImports_601_ = v_ignoreDeprecatedImports_611_;
v_importPositions_602_ = v_importPositions_612_;
goto v___jp_599_;
}
else
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v___x_659_ = l_Lean_Syntax_getArg(v___x_656_, v___y_653_);
lean_dec(v___x_656_);
v___x_660_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__6));
lean_inc_ref(v___y_651_);
lean_inc_ref(v___y_650_);
lean_inc_ref(v___y_649_);
v___x_661_ = l_Lean_Name_mkStr4(v___y_649_, v___y_650_, v___y_651_, v___x_660_);
v___x_662_ = l_Lean_Syntax_isOfKind(v___x_659_, v___x_661_);
lean_dec(v___x_661_);
if (v___x_662_ == 0)
{
lean_dec(v_moduleTk_654_);
lean_dec(v___y_653_);
lean_dec(v___y_652_);
v_opts_600_ = v_opts_593_;
v_ignoreDeprecatedImports_601_ = v_ignoreDeprecatedImports_611_;
v_importPositions_602_ = v_importPositions_612_;
goto v___jp_599_;
}
else
{
v___y_623_ = v_moduleTk_654_;
v___y_624_ = v___y_652_;
v___y_625_ = v___y_653_;
goto v___jp_622_;
}
}
}
else
{
lean_dec(v___x_656_);
v___y_623_ = v_moduleTk_654_;
v___y_624_ = v___y_652_;
v___y_625_ = v___y_653_;
goto v___jp_622_;
}
}
v___jp_663_:
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; uint8_t v___x_669_; 
v___x_665_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0));
v___x_666_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1));
v___x_667_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2));
v___x_668_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__1));
lean_inc(v_val_664_);
v___x_669_ = l_Lean_Syntax_isOfKind(v_val_664_, v___x_668_);
if (v___x_669_ == 0)
{
lean_dec(v_val_664_);
v_opts_600_ = v_opts_593_;
v_ignoreDeprecatedImports_601_ = v_ignoreDeprecatedImports_611_;
v_importPositions_602_ = v_importPositions_612_;
goto v___jp_599_;
}
else
{
lean_object* v___x_670_; lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = l_Lean_Syntax_getArg(v_val_664_, v___x_670_);
v___x_672_ = l_Lean_Syntax_isNone(v___x_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; uint8_t v___x_674_; 
v___x_673_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_671_);
v___x_674_ = l_Lean_Syntax_matchesNull(v___x_671_, v___x_673_);
if (v___x_674_ == 0)
{
lean_dec(v___x_671_);
lean_dec(v_val_664_);
v_opts_600_ = v_opts_593_;
v_ignoreDeprecatedImports_601_ = v_ignoreDeprecatedImports_611_;
v_importPositions_602_ = v_importPositions_612_;
goto v___jp_599_;
}
else
{
lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v___x_675_ = l_Lean_Syntax_getArg(v___x_671_, v___x_670_);
lean_dec(v___x_671_);
v___x_676_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__9));
lean_inc(v___x_675_);
v___x_677_ = l_Lean_Syntax_isOfKind(v___x_675_, v___x_676_);
if (v___x_677_ == 0)
{
lean_dec(v___x_675_);
lean_dec(v_val_664_);
v_opts_600_ = v_opts_593_;
v_ignoreDeprecatedImports_601_ = v_ignoreDeprecatedImports_611_;
v_importPositions_602_ = v_importPositions_612_;
goto v___jp_599_;
}
else
{
lean_object* v_moduleTk_678_; lean_object* v___x_679_; 
v_moduleTk_678_ = l_Lean_Syntax_getArg(v___x_675_, v___x_670_);
lean_dec(v___x_675_);
v___x_679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_679_, 0, v_moduleTk_678_);
v___y_649_ = v___x_665_;
v___y_650_ = v___x_666_;
v___y_651_ = v___x_667_;
v___y_652_ = v_val_664_;
v___y_653_ = v___x_670_;
v_moduleTk_654_ = v___x_679_;
goto v___jp_648_;
}
}
}
else
{
lean_object* v___x_680_; 
lean_dec(v___x_671_);
v___x_680_ = lean_box(0);
v___y_649_ = v___x_665_;
v___y_650_ = v___x_666_;
v___y_651_ = v___x_667_;
v___y_652_ = v_val_664_;
v___y_653_ = v___x_670_;
v_moduleTk_654_ = v___x_680_;
goto v___jp_648_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedImports___boxed(lean_object* v_env_683_, lean_object* v_imports_684_, lean_object* v_opts_685_, lean_object* v_inputCtx_686_, lean_object* v_startPos_687_, lean_object* v_messages_688_, lean_object* v_headerStx_x3f_689_, lean_object* v_origHeaderStx_x3f_690_){
_start:
{
lean_object* v_res_691_; 
v_res_691_ = l_Lean_Elab_checkDeprecatedImports(v_env_683_, v_imports_684_, v_opts_685_, v_inputCtx_686_, v_startPos_687_, v_messages_688_, v_headerStx_x3f_689_, v_origHeaderStx_x3f_690_);
lean_dec_ref(v_imports_684_);
lean_dec_ref(v_env_683_);
return v_res_691_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2(lean_object* v_s_692_, lean_object* v_inst_693_, lean_object* v_R_694_, lean_object* v_a_695_, uint8_t v_b_696_, lean_object* v_c_697_){
_start:
{
uint8_t v___x_698_; 
v___x_698_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___redArg(v_s_692_, v_a_695_, v_b_696_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___boxed(lean_object* v_s_699_, lean_object* v_inst_700_, lean_object* v_R_701_, lean_object* v_a_702_, lean_object* v_b_703_, lean_object* v_c_704_){
_start:
{
uint8_t v_b_boxed_705_; uint8_t v_res_706_; lean_object* v_r_707_; 
v_b_boxed_705_ = lean_unbox(v_b_703_);
v_res_706_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2(v_s_699_, v_inst_700_, v_R_701_, v_a_702_, v_b_boxed_705_, v_c_704_);
lean_dec_ref(v_s_699_);
v_r_707_ = lean_box(v_res_706_);
return v_r_707_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_708_; lean_object* v___x_709_; 
v___x_708_ = 33;
v___x_709_ = lean_box_uint32(v___x_708_);
return v___x_709_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__2(void){
_start:
{
uint32_t v___x_710_; lean_object* v___x_711_; 
v___x_710_ = 42;
v___x_711_ = lean_box_uint32(v___x_710_);
return v___x_711_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__3(void){
_start:
{
uint32_t v___x_712_; lean_object* v___x_713_; 
v___x_712_ = 63;
v___x_713_ = lean_box_uint32(v___x_712_);
return v___x_713_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__4(void){
_start:
{
uint32_t v___x_714_; lean_object* v___x_715_; 
v___x_714_ = 124;
v___x_715_ = lean_box_uint32(v___x_714_);
return v___x_715_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__5(void){
_start:
{
uint32_t v___x_716_; lean_object* v___x_717_; 
v___x_716_ = 34;
v___x_717_ = lean_box_uint32(v___x_716_);
return v___x_717_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__6(void){
_start:
{
uint32_t v___x_718_; lean_object* v___x_719_; 
v___x_718_ = 62;
v___x_719_ = lean_box_uint32(v___x_718_);
return v___x_719_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__7(void){
_start:
{
uint32_t v___x_720_; lean_object* v___x_721_; 
v___x_720_ = 60;
v___x_721_ = lean_box_uint32(v___x_720_);
return v___x_721_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_722_ = lean_unsigned_to_nat(7u);
v___x_723_ = lean_mk_empty_array_with_capacity(v___x_722_);
v___x_724_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__7;
v___x_725_ = lean_array_push(v___x_723_, v___x_724_);
v___x_726_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__6;
v___x_727_ = lean_array_push(v___x_725_, v___x_726_);
v___x_728_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__5;
v___x_729_ = lean_array_push(v___x_727_, v___x_728_);
v___x_730_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__4;
v___x_731_ = lean_array_push(v___x_729_, v___x_730_);
v___x_732_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__3;
v___x_733_ = lean_array_push(v___x_731_, v___x_732_);
v___x_734_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__2;
v___x_735_ = lean_array_push(v___x_733_, v___x_734_);
v___x_736_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__1;
v___x_737_ = lean_array_push(v___x_735_, v___x_736_);
return v___x_737_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars(void){
_start:
{
lean_object* v___x_738_; 
v___x_738_ = lean_obj_once(&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0, &l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0_once, _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__0(lean_object* v_s_826_, lean_object* v_p_827_){
_start:
{
lean_object* v___y_829_; lean_object* v___y_830_; uint32_t v___y_834_; lean_object* v___x_846_; uint8_t v_decide_847_; 
v___x_846_ = lean_string_utf8_byte_size(v_s_826_);
v_decide_847_ = lean_nat_dec_eq(v_p_827_, v___x_846_);
if (v_decide_847_ == 0)
{
uint32_t v___x_848_; uint32_t v___x_849_; uint8_t v___x_850_; 
v___x_848_ = lean_string_utf8_get_fast(v_s_826_, v_p_827_);
v___x_849_ = 97;
v___x_850_ = lean_uint32_dec_le(v___x_849_, v___x_848_);
if (v___x_850_ == 0)
{
v___y_834_ = v___x_848_;
goto v___jp_833_;
}
else
{
uint32_t v___x_851_; uint8_t v___x_852_; 
v___x_851_ = 122;
v___x_852_ = lean_uint32_dec_le(v___x_848_, v___x_851_);
if (v___x_852_ == 0)
{
v___y_834_ = v___x_848_;
goto v___jp_833_;
}
else
{
uint32_t v___x_853_; uint32_t v___x_854_; 
v___x_853_ = 4294967264;
v___x_854_ = lean_uint32_add(v___x_848_, v___x_853_);
v___y_834_ = v___x_854_;
goto v___jp_833_;
}
}
}
else
{
lean_dec(v_p_827_);
return v_s_826_;
}
v___jp_828_:
{
lean_object* v___x_831_; 
v___x_831_ = lean_nat_add(v_p_827_, v___y_830_);
lean_dec(v_p_827_);
v_s_826_ = v___y_829_;
v_p_827_ = v___x_831_;
goto _start;
}
v___jp_833_:
{
lean_object* v___x_835_; uint32_t v___x_836_; uint8_t v___x_837_; 
lean_inc(v_p_827_);
v___x_835_ = lean_string_utf8_set(v_s_826_, v_p_827_, v___y_834_);
v___x_836_ = 127;
v___x_837_ = lean_uint32_dec_le(v___y_834_, v___x_836_);
if (v___x_837_ == 0)
{
uint32_t v___x_838_; uint8_t v___x_839_; 
v___x_838_ = 2047;
v___x_839_ = lean_uint32_dec_le(v___y_834_, v___x_838_);
if (v___x_839_ == 0)
{
uint32_t v___x_840_; uint8_t v___x_841_; 
v___x_840_ = 65535;
v___x_841_ = lean_uint32_dec_le(v___y_834_, v___x_840_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; 
v___x_842_ = lean_unsigned_to_nat(4u);
v___y_829_ = v___x_835_;
v___y_830_ = v___x_842_;
goto v___jp_828_;
}
else
{
lean_object* v___x_843_; 
v___x_843_ = lean_unsigned_to_nat(3u);
v___y_829_ = v___x_835_;
v___y_830_ = v___x_843_;
goto v___jp_828_;
}
}
else
{
lean_object* v___x_844_; 
v___x_844_ = lean_unsigned_to_nat(2u);
v___y_829_ = v___x_835_;
v___y_830_ = v___x_844_;
goto v___jp_828_;
}
}
else
{
lean_object* v___x_845_; 
v___x_845_ = lean_unsigned_to_nat(1u);
v___y_829_ = v___x_835_;
v___y_830_ = v___x_845_;
goto v___jp_828_;
}
}
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(lean_object* v_s_855_, uint32_t v_a_856_, lean_object* v_a_857_, uint8_t v_b_858_){
_start:
{
lean_object* v_str_859_; lean_object* v_startInclusive_860_; lean_object* v_endExclusive_861_; lean_object* v___x_862_; uint8_t v_decide_863_; 
v_str_859_ = lean_ctor_get(v_s_855_, 0);
v_startInclusive_860_ = lean_ctor_get(v_s_855_, 1);
v_endExclusive_861_ = lean_ctor_get(v_s_855_, 2);
v___x_862_ = lean_nat_sub(v_endExclusive_861_, v_startInclusive_860_);
v_decide_863_ = lean_nat_dec_eq(v_a_857_, v___x_862_);
lean_dec(v___x_862_);
if (v_decide_863_ == 0)
{
lean_object* v___x_864_; uint32_t v___x_865_; uint8_t v___x_866_; 
v___x_864_ = lean_nat_add(v_startInclusive_860_, v_a_857_);
lean_dec(v_a_857_);
v___x_865_ = lean_string_utf8_get_fast(v_str_859_, v___x_864_);
v___x_866_ = lean_uint32_dec_eq(v___x_865_, v_a_856_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_867_ = lean_string_utf8_next_fast(v_str_859_, v___x_864_);
lean_dec(v___x_864_);
v___x_868_ = lean_nat_sub(v___x_867_, v_startInclusive_860_);
v_a_857_ = v___x_868_;
v_b_858_ = v___x_866_;
goto _start;
}
else
{
lean_dec(v___x_864_);
return v___x_866_;
}
}
else
{
lean_dec(v_a_857_);
return v_b_858_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg___boxed(lean_object* v_s_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_b_873_){
_start:
{
uint32_t v_a_boxed_874_; uint8_t v_b_boxed_875_; uint8_t v_res_876_; lean_object* v_r_877_; 
v_a_boxed_874_ = lean_unbox_uint32(v_a_871_);
lean_dec(v_a_871_);
v_b_boxed_875_ = lean_unbox(v_b_873_);
v_res_876_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(v_s_870_, v_a_boxed_874_, v_a_872_, v_b_boxed_875_);
lean_dec_ref(v_s_870_);
v_r_877_ = lean_box(v_res_876_);
return v_r_877_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2(uint32_t v_a_878_, lean_object* v_s_879_){
_start:
{
lean_object* v_searcher_880_; uint8_t v___x_881_; uint8_t v___x_882_; 
v_searcher_880_ = lean_unsigned_to_nat(0u);
v___x_881_ = 0;
v___x_882_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(v_s_879_, v_a_878_, v_searcher_880_, v___x_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2___boxed(lean_object* v_a_883_, lean_object* v_s_884_){
_start:
{
uint32_t v_a_boxed_885_; uint8_t v_res_886_; lean_object* v_r_887_; 
v_a_boxed_885_ = lean_unbox_uint32(v_a_883_);
lean_dec(v_a_883_);
v_res_886_ = l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2(v_a_boxed_885_, v_s_884_);
lean_dec_ref(v_s_884_);
v_r_887_ = lean_box(v_res_886_);
return v_r_887_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3(lean_object* v_comp_891_, lean_object* v_as_892_, size_t v_sz_893_, size_t v_i_894_, lean_object* v_b_895_){
_start:
{
uint8_t v___x_896_; 
v___x_896_ = lean_usize_dec_lt(v_i_894_, v_sz_893_);
if (v___x_896_ == 0)
{
lean_dec_ref(v_comp_891_);
lean_inc_ref(v_b_895_);
return v_b_895_;
}
else
{
lean_object* v___x_897_; lean_object* v_a_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; uint32_t v___x_902_; uint8_t v___x_903_; 
v___x_897_ = lean_box(0);
v_a_898_ = lean_array_uget_borrowed(v_as_892_, v_i_894_);
v___x_899_ = lean_unsigned_to_nat(0u);
v___x_900_ = lean_string_utf8_byte_size(v_comp_891_);
lean_inc_ref(v_comp_891_);
v___x_901_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_901_, 0, v_comp_891_);
lean_ctor_set(v___x_901_, 1, v___x_899_);
lean_ctor_set(v___x_901_, 2, v___x_900_);
v___x_902_ = lean_unbox_uint32(v_a_898_);
v___x_903_ = l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2(v___x_902_, v___x_901_);
lean_dec_ref_known(v___x_901_, 3);
if (v___x_903_ == 0)
{
lean_object* v___x_904_; size_t v___x_905_; size_t v___x_906_; 
v___x_904_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___closed__0));
v___x_905_ = ((size_t)1ULL);
v___x_906_ = lean_usize_add(v_i_894_, v___x_905_);
v_i_894_ = v___x_906_;
v_b_895_ = v___x_904_;
goto _start;
}
else
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
lean_dec_ref(v_comp_891_);
lean_inc(v_a_898_);
v___x_908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_908_, 0, v_a_898_);
v___x_909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
v___x_910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_909_);
lean_ctor_set(v___x_910_, 1, v___x_897_);
return v___x_910_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___boxed(lean_object* v_comp_911_, lean_object* v_as_912_, lean_object* v_sz_913_, lean_object* v_i_914_, lean_object* v_b_915_){
_start:
{
size_t v_sz_boxed_916_; size_t v_i_boxed_917_; lean_object* v_res_918_; 
v_sz_boxed_916_ = lean_unbox_usize(v_sz_913_);
lean_dec(v_sz_913_);
v_i_boxed_917_ = lean_unbox_usize(v_i_914_);
lean_dec(v_i_914_);
v_res_918_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3(v_comp_911_, v_as_912_, v_sz_boxed_916_, v_i_boxed_917_, v_b_915_);
lean_dec_ref(v_b_915_);
lean_dec_ref(v_as_912_);
return v_res_918_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1(lean_object* v_a_919_, lean_object* v_as_920_, size_t v_i_921_, size_t v_stop_922_){
_start:
{
uint8_t v___x_923_; 
v___x_923_ = lean_usize_dec_eq(v_i_921_, v_stop_922_);
if (v___x_923_ == 0)
{
lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_924_ = lean_array_uget_borrowed(v_as_920_, v_i_921_);
v___x_925_ = lean_string_dec_eq(v_a_919_, v___x_924_);
if (v___x_925_ == 0)
{
size_t v___x_926_; size_t v___x_927_; 
v___x_926_ = ((size_t)1ULL);
v___x_927_ = lean_usize_add(v_i_921_, v___x_926_);
v_i_921_ = v___x_927_;
goto _start;
}
else
{
return v___x_925_;
}
}
else
{
uint8_t v___x_929_; 
v___x_929_ = 0;
return v___x_929_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1___boxed(lean_object* v_a_930_, lean_object* v_as_931_, lean_object* v_i_932_, lean_object* v_stop_933_){
_start:
{
size_t v_i_boxed_934_; size_t v_stop_boxed_935_; uint8_t v_res_936_; lean_object* v_r_937_; 
v_i_boxed_934_ = lean_unbox_usize(v_i_932_);
lean_dec(v_i_932_);
v_stop_boxed_935_ = lean_unbox_usize(v_stop_933_);
lean_dec(v_stop_933_);
v_res_936_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1(v_a_930_, v_as_931_, v_i_boxed_934_, v_stop_boxed_935_);
lean_dec_ref(v_as_931_);
lean_dec_ref(v_a_930_);
v_r_937_ = lean_box(v_res_936_);
return v_r_937_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1(lean_object* v_as_938_, lean_object* v_a_939_){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; uint8_t v___x_942_; 
v___x_940_ = lean_unsigned_to_nat(0u);
v___x_941_ = lean_array_get_size(v_as_938_);
v___x_942_ = lean_nat_dec_lt(v___x_940_, v___x_941_);
if (v___x_942_ == 0)
{
return v___x_942_;
}
else
{
size_t v___x_943_; size_t v___x_944_; uint8_t v___x_945_; 
v___x_943_ = ((size_t)0ULL);
v___x_944_ = lean_usize_of_nat(v___x_941_);
v___x_945_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1(v_a_939_, v_as_938_, v___x_943_, v___x_944_);
return v___x_945_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1___boxed(lean_object* v_as_946_, lean_object* v_a_947_){
_start:
{
uint8_t v_res_948_; lean_object* v_r_949_; 
v_res_948_ = l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1(v_as_946_, v_a_947_);
lean_dec_ref(v_a_947_);
lean_dec_ref(v_as_946_);
v_r_949_ = lean_box(v_res_948_);
return v_r_949_;
}
}
static size_t _init_l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0(void){
_start:
{
lean_object* v___x_950_; size_t v_sz_951_; 
v___x_950_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars;
v_sz_951_ = lean_array_size(v___x_950_);
return v_sz_951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability(lean_object* v_comp_956_){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_957_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames));
v___x_958_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_comp_956_);
v___x_959_ = l_String_mapAux___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__0(v_comp_956_, v___x_958_);
v___x_960_ = l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1(v___x_957_, v___x_959_);
lean_dec_ref(v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; size_t v_sz_964_; size_t v___x_965_; lean_object* v___x_966_; lean_object* v_fst_967_; 
v___x_961_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars;
v___x_962_ = lean_box(0);
v___x_963_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___closed__0));
v_sz_964_ = lean_usize_once(&l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0, &l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0_once, _init_l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0);
v___x_965_ = ((size_t)0ULL);
v___x_966_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3(v_comp_956_, v___x_961_, v_sz_964_, v___x_965_, v___x_963_);
v_fst_967_ = lean_ctor_get(v___x_966_, 0);
lean_inc(v_fst_967_);
lean_dec_ref(v___x_966_);
if (!lean_is_scalar(v_fst_967_))
{
lean_object* v_val_968_; 
v_val_968_ = lean_ctor_get(v_fst_967_, 0);
lean_inc(v_val_968_);
lean_dec_ref_known(v_fst_967_, 1);
if (lean_obj_tag(v_val_968_) == 1)
{
lean_object* v_val_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_983_; 
v_val_969_ = lean_ctor_get(v_val_968_, 0);
v_isSharedCheck_983_ = !lean_is_exclusive(v_val_968_);
if (v_isSharedCheck_983_ == 0)
{
v___x_971_ = v_val_968_;
v_isShared_972_ = v_isSharedCheck_983_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_val_969_);
lean_dec(v_val_968_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_983_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v___x_973_; lean_object* v___x_974_; uint32_t v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_981_; 
v___x_973_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__1));
v___x_974_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0));
v___x_975_ = lean_unbox_uint32(v_val_969_);
lean_dec(v_val_969_);
v___x_976_ = lean_string_push(v___x_974_, v___x_975_);
v___x_977_ = lean_string_append(v___x_973_, v___x_976_);
lean_dec_ref(v___x_976_);
v___x_978_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__2));
v___x_979_ = lean_string_append(v___x_977_, v___x_978_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 0, v___x_979_);
v___x_981_ = v___x_971_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v___x_979_);
v___x_981_ = v_reuseFailAlloc_982_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
return v___x_981_;
}
}
}
else
{
lean_dec(v_val_968_);
return v___x_962_;
}
}
else
{
return v___x_962_;
}
}
else
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_984_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__3));
v___x_985_ = lean_string_append(v___x_984_, v_comp_956_);
lean_dec_ref(v_comp_956_);
v___x_986_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__4));
v___x_987_ = lean_string_append(v___x_985_, v___x_986_);
v___x_988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_988_, 0, v___x_987_);
return v___x_988_;
}
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3(lean_object* v_s_989_, uint32_t v_a_990_, lean_object* v_inst_991_, lean_object* v_R_992_, lean_object* v_a_993_, uint8_t v_b_994_, lean_object* v_c_995_){
_start:
{
uint8_t v___x_996_; 
v___x_996_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(v_s_989_, v_a_990_, v_a_993_, v_b_994_);
return v___x_996_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___boxed(lean_object* v_s_997_, lean_object* v_a_998_, lean_object* v_inst_999_, lean_object* v_R_1000_, lean_object* v_a_1001_, lean_object* v_b_1002_, lean_object* v_c_1003_){
_start:
{
uint32_t v_a_boxed_1004_; uint8_t v_b_boxed_1005_; uint8_t v_res_1006_; lean_object* v_r_1007_; 
v_a_boxed_1004_ = lean_unbox_uint32(v_a_998_);
lean_dec(v_a_998_);
v_b_boxed_1005_ = lean_unbox(v_b_1002_);
v_res_1006_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3(v_s_997_, v_a_boxed_1004_, v_inst_999_, v_R_1000_, v_a_1001_, v_b_boxed_1005_, v_c_1003_);
lean_dec_ref(v_s_997_);
v_r_1007_ = lean_box(v_res_1006_);
return v_r_1007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(lean_object* v_mainModule_1010_, lean_object* v_inputCtx_1011_, lean_object* v_startPos_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_){
_start:
{
switch(lean_obj_tag(v_a_1013_))
{
case 0:
{
lean_dec_ref(v_inputCtx_1011_);
lean_dec(v_mainModule_1010_);
return v_a_1014_;
}
case 1:
{
lean_object* v_pre_1015_; lean_object* v_str_1016_; lean_object* v___x_1017_; 
v_pre_1015_ = lean_ctor_get(v_a_1013_, 0);
lean_inc(v_pre_1015_);
v_str_1016_ = lean_ctor_get(v_a_1013_, 1);
lean_inc_ref(v_str_1016_);
lean_dec_ref_known(v_a_1013_, 2);
v___x_1017_ = l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability(v_str_1016_);
if (!lean_is_scalar(v___x_1017_))
{
lean_object* v_val_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1044_; 
v_val_1019_ = lean_ctor_get(v___x_1017_, 0);
v_isSharedCheck_1044_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1044_ == 0)
{
v___x_1021_ = v___x_1017_;
v_isShared_1022_ = v_isSharedCheck_1044_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_val_1019_);
lean_dec(v___x_1017_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1044_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v_fileName_1023_; lean_object* v_fileMap_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; uint8_t v___x_1027_; uint8_t v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; uint8_t v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1038_; 
v_fileName_1023_ = lean_ctor_get(v_inputCtx_1011_, 1);
v_fileMap_1024_ = lean_ctor_get(v_inputCtx_1011_, 2);
lean_inc_ref(v_fileMap_1024_);
v___x_1025_ = l_Lean_FileMap_toPosition(v_fileMap_1024_, v_startPos_1012_);
v___x_1026_ = lean_box(0);
v___x_1027_ = 0;
v___x_1028_ = 2;
v___x_1029_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0));
v___x_1030_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__0));
v___x_1031_ = 1;
lean_inc(v_mainModule_1010_);
v___x_1032_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mainModule_1010_, v___x_1031_);
v___x_1033_ = lean_string_append(v___x_1030_, v___x_1032_);
lean_dec_ref(v___x_1032_);
v___x_1034_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__1));
v___x_1035_ = lean_string_append(v___x_1033_, v___x_1034_);
v___x_1036_ = lean_string_append(v___x_1035_, v_val_1019_);
lean_dec(v_val_1019_);
if (v_isShared_1022_ == 0)
{
lean_ctor_set_tag(v___x_1021_, 3);
lean_ctor_set(v___x_1021_, 0, v___x_1036_);
v___x_1038_ = v___x_1021_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v___x_1036_);
v___x_1038_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1038_);
lean_inc_ref(v_fileName_1023_);
v___x_1040_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1040_, 0, v_fileName_1023_);
lean_ctor_set(v___x_1040_, 1, v___x_1025_);
lean_ctor_set(v___x_1040_, 2, v___x_1026_);
lean_ctor_set(v___x_1040_, 3, v___x_1029_);
lean_ctor_set(v___x_1040_, 4, v___x_1039_);
lean_ctor_set_uint8(v___x_1040_, sizeof(void*)*5, v___x_1027_);
lean_ctor_set_uint8(v___x_1040_, sizeof(void*)*5 + 1, v___x_1028_);
lean_ctor_set_uint8(v___x_1040_, sizeof(void*)*5 + 2, v___x_1027_);
v___x_1041_ = l_Lean_MessageLog_add(v___x_1040_, v_a_1014_);
v_a_1013_ = v_pre_1015_;
v_a_1014_ = v___x_1041_;
goto _start;
}
}
}
else
{
v_a_1013_ = v_pre_1015_;
goto _start;
}
}
case 2:
{
lean_object* v_pre_1045_; 
v_pre_1045_ = lean_ctor_get(v_a_1013_, 0);
lean_inc(v_pre_1045_);
lean_dec_ref_known(v_a_1013_, 2);
v_a_1013_ = v_pre_1045_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___boxed(lean_object* v_mainModule_1047_, lean_object* v_inputCtx_1048_, lean_object* v_startPos_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(v_mainModule_1047_, v_inputCtx_1048_, v_startPos_1049_, v_a_1050_, v_a_1051_);
lean_dec(v_startPos_1049_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkModuleNamePortability(lean_object* v_mainModule_1053_, lean_object* v_inputCtx_1054_, lean_object* v_startPos_1055_, lean_object* v_messages_1056_){
_start:
{
lean_object* v___x_1057_; 
lean_inc(v_mainModule_1053_);
v___x_1057_ = l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(v_mainModule_1053_, v_inputCtx_1054_, v_startPos_1055_, v_mainModule_1053_, v_messages_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkModuleNamePortability___boxed(lean_object* v_mainModule_1058_, lean_object* v_inputCtx_1059_, lean_object* v_startPos_1060_, lean_object* v_messages_1061_){
_start:
{
lean_object* v_res_1062_; 
v_res_1062_ = l_Lean_Elab_checkModuleNamePortability(v_mainModule_1058_, v_inputCtx_1059_, v_startPos_1060_, v_messages_1061_);
lean_dec(v_startPos_1060_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore___lam__0(lean_object* v_package_x3f_1063_, lean_object* v_ps_1064_){
_start:
{
lean_object* v_importedEntries_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1072_; 
v_importedEntries_1065_ = lean_ctor_get(v_ps_1064_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_ps_1064_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v_ps_1064_, 1);
lean_dec(v_unused_1073_);
v___x_1067_ = v_ps_1064_;
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_importedEntries_1065_);
lean_dec(v_ps_1064_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1070_; 
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 1, v_package_x3f_1063_);
v___x_1070_ = v___x_1067_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_importedEntries_1065_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v_package_x3f_1063_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
return v___x_1070_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore(lean_object* v_startPos_1074_, lean_object* v_imports_1075_, uint8_t v_isModule_1076_, lean_object* v_opts_1077_, lean_object* v_messages_1078_, lean_object* v_inputCtx_1079_, uint32_t v_trustLevel_1080_, lean_object* v_plugins_1081_, uint8_t v_leakEnv_1082_, lean_object* v_mainModule_1083_, lean_object* v_package_x3f_1084_, lean_object* v_arts_1085_, lean_object* v_headerStx_x3f_1086_, lean_object* v_origHeaderStx_x3f_1087_){
_start:
{
lean_object* v___y_1090_; lean_object* v___y_1091_; lean_object* v___f_1096_; lean_object* v_fst_1098_; lean_object* v_snd_1099_; uint8_t v___x_1110_; uint8_t v___y_1112_; uint8_t v___y_1113_; uint8_t v___y_1147_; 
v___f_1096_ = lean_alloc_closure((void*)(l_Lean_Elab_processHeaderCore___lam__0), 2, 1);
lean_closure_set(v___f_1096_, 0, v_package_x3f_1084_);
v___x_1110_ = 1;
if (v_isModule_1076_ == 0)
{
uint8_t v___x_1155_; 
v___x_1155_ = 2;
v___y_1147_ = v___x_1155_;
goto v___jp_1146_;
}
else
{
lean_object* v___x_1156_; uint8_t v___x_1157_; 
v___x_1156_ = l_Lean_Elab_inServer;
v___x_1157_ = l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(v_opts_1077_, v___x_1156_);
if (v___x_1157_ == 0)
{
uint8_t v___x_1158_; 
v___x_1158_ = 0;
v___y_1147_ = v___x_1158_;
goto v___jp_1146_;
}
else
{
uint8_t v___x_1159_; 
v___x_1159_ = 1;
v___y_1147_ = v___x_1159_;
goto v___jp_1146_;
}
}
v___jp_1089_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
lean_inc(v_startPos_1074_);
lean_inc_ref(v_inputCtx_1079_);
v___x_1092_ = l_Lean_Elab_checkDeprecatedImports(v___y_1091_, v_imports_1075_, v_opts_1077_, v_inputCtx_1079_, v_startPos_1074_, v___y_1090_, v_headerStx_x3f_1086_, v_origHeaderStx_x3f_1087_);
lean_dec_ref(v_imports_1075_);
lean_inc(v_mainModule_1083_);
v___x_1093_ = l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(v_mainModule_1083_, v_inputCtx_1079_, v_startPos_1074_, v_mainModule_1083_, v___x_1092_);
lean_dec(v_startPos_1074_);
v___x_1094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___y_1091_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
v___x_1095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
return v___x_1095_;
}
v___jp_1097_:
{
lean_object* v___x_1100_; lean_object* v_toEnvExtension_1101_; lean_object* v_asyncMode_1102_; uint8_t v_logWrites_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1100_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_1101_ = lean_ctor_get(v___x_1100_, 0);
v_asyncMode_1102_ = lean_ctor_get(v_toEnvExtension_1101_, 2);
v_logWrites_1103_ = lean_ctor_get_uint8(v_toEnvExtension_1101_, sizeof(void*)*6);
lean_inc(v_mainModule_1083_);
v___x_1104_ = l_Lean_Environment_setMainModule(v_fst_1098_, v_mainModule_1083_);
v___x_1105_ = lean_box(0);
v___x_1106_ = 1;
if (v_logWrites_1103_ == 0)
{
lean_object* v___x_1107_; 
lean_inc_ref(v_toEnvExtension_1101_);
v___x_1107_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1101_, v___x_1104_, v___f_1096_, v_asyncMode_1102_, v___x_1105_, v___x_1106_);
v___y_1090_ = v_snd_1099_;
v___y_1091_ = v___x_1107_;
goto v___jp_1089_;
}
else
{
lean_object* v___x_1108_; lean_object* v___x_1109_; 
lean_inc_ref_n(v_toEnvExtension_1101_, 2);
v___x_1108_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1101_, v___x_1104_);
lean_dec_ref(v___x_1104_);
v___x_1109_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1101_, v___x_1108_, v___f_1096_, v_asyncMode_1102_, v___x_1105_, v___x_1106_);
v___y_1090_ = v_snd_1099_;
v___y_1091_ = v___x_1109_;
goto v___jp_1089_;
}
}
v___jp_1111_:
{
lean_object* v___x_1114_; 
lean_inc_ref(v_opts_1077_);
lean_inc_ref(v_imports_1075_);
v___x_1114_ = l_Lean_importModules(v_imports_1075_, v_opts_1077_, v_trustLevel_1080_, v_plugins_1081_, v_leakEnv_1082_, v___x_1110_, v___y_1112_, v_arts_1085_, v___y_1113_);
if (lean_ptr_tag(v___x_1114_) == 0)
{
lean_object* v_a_1115_; 
v_a_1115_ = lean_ctor_get(v___x_1114_, 0);
lean_inc(v_a_1115_);
lean_dec_ref_known(v___x_1114_, 1);
v_fst_1098_ = v_a_1115_;
v_snd_1099_ = v_messages_1078_;
goto v___jp_1097_;
}
else
{
lean_object* v_a_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1145_; 
v_a_1116_ = lean_ctor_get(v___x_1114_, 0);
v_isSharedCheck_1145_ = !lean_is_exclusive(v___x_1114_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1118_ = v___x_1114_;
v_isShared_1119_ = v_isSharedCheck_1145_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_a_1116_);
lean_dec(v___x_1114_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1145_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
uint32_t v___x_1120_; lean_object* v___x_1121_; 
v___x_1120_ = 0;
v___x_1121_ = l_Lean_mkEmptyEnvironment(v___x_1120_);
if (lean_ptr_tag(v___x_1121_) == 0)
{
lean_object* v_a_1122_; lean_object* v_fileName_1123_; lean_object* v_fileMap_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; uint8_t v___x_1127_; uint8_t v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1132_; 
v_a_1122_ = lean_ctor_get(v___x_1121_, 0);
lean_inc(v_a_1122_);
lean_dec_ref_known(v___x_1121_, 1);
v_fileName_1123_ = lean_ctor_get(v_inputCtx_1079_, 1);
v_fileMap_1124_ = lean_ctor_get(v_inputCtx_1079_, 2);
lean_inc_ref(v_fileMap_1124_);
v___x_1125_ = l_Lean_FileMap_toPosition(v_fileMap_1124_, v_startPos_1074_);
v___x_1126_ = lean_box(0);
v___x_1127_ = 0;
v___x_1128_ = 2;
v___x_1129_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0));
v___x_1130_ = lean_io_error_to_string(v_a_1116_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set_tag(v___x_1118_, 3);
lean_ctor_set(v___x_1118_, 0, v___x_1130_);
v___x_1132_ = v___x_1118_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v___x_1130_);
v___x_1132_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
lean_inc_ref(v_fileName_1123_);
v___x_1134_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1134_, 0, v_fileName_1123_);
lean_ctor_set(v___x_1134_, 1, v___x_1125_);
lean_ctor_set(v___x_1134_, 2, v___x_1126_);
lean_ctor_set(v___x_1134_, 3, v___x_1129_);
lean_ctor_set(v___x_1134_, 4, v___x_1133_);
lean_ctor_set_uint8(v___x_1134_, sizeof(void*)*5, v___x_1127_);
lean_ctor_set_uint8(v___x_1134_, sizeof(void*)*5 + 1, v___x_1128_);
lean_ctor_set_uint8(v___x_1134_, sizeof(void*)*5 + 2, v___x_1127_);
v___x_1135_ = l_Lean_MessageLog_add(v___x_1134_, v_messages_1078_);
v_fst_1098_ = v_a_1122_;
v_snd_1099_ = v___x_1135_;
goto v___jp_1097_;
}
}
else
{
lean_object* v_a_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1144_; 
lean_del_object(v___x_1118_);
lean_dec(v_a_1116_);
lean_dec_ref(v___f_1096_);
lean_dec(v_origHeaderStx_x3f_1087_);
lean_dec(v_headerStx_x3f_1086_);
lean_dec(v_mainModule_1083_);
lean_dec_ref(v_inputCtx_1079_);
lean_dec_ref(v_messages_1078_);
lean_dec_ref(v_opts_1077_);
lean_dec_ref(v_imports_1075_);
lean_dec(v_startPos_1074_);
v_a_1137_ = lean_ctor_get(v___x_1121_, 0);
v_isSharedCheck_1144_ = !lean_is_exclusive(v___x_1121_);
if (v_isSharedCheck_1144_ == 0)
{
v___x_1139_ = v___x_1121_;
v_isShared_1140_ = v_isSharedCheck_1144_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_a_1137_);
lean_dec(v___x_1121_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1144_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
lean_object* v___x_1142_; 
if (v_isShared_1140_ == 0)
{
v___x_1142_ = v___x_1139_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v_a_1137_);
v___x_1142_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
return v___x_1142_;
}
}
}
}
}
}
v___jp_1146_:
{
lean_object* v___x_1148_; uint8_t v___x_1149_; 
v___x_1148_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_1149_ = l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(v_opts_1077_, v___x_1148_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v___x_1150_ = lean_box(v___y_1147_);
v___x_1151_ = lean_obj_tag_nat(v___x_1150_);
lean_dec(v___x_1150_);
v___x_1152_ = lean_unsigned_to_nat(1u);
v___x_1153_ = lean_nat_dec_eq(v___x_1151_, v___x_1152_);
if (v___x_1153_ == 0)
{
v___y_1112_ = v___y_1147_;
v___y_1113_ = v___x_1110_;
goto v___jp_1111_;
}
else
{
v___y_1112_ = v___y_1147_;
v___y_1113_ = v___x_1149_;
goto v___jp_1111_;
}
}
else
{
uint8_t v___x_1154_; 
v___x_1154_ = 0;
v___y_1112_ = v___y_1147_;
v___y_1113_ = v___x_1154_;
goto v___jp_1111_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore___boxed(lean_object* v_startPos_1160_, lean_object* v_imports_1161_, lean_object* v_isModule_1162_, lean_object* v_opts_1163_, lean_object* v_messages_1164_, lean_object* v_inputCtx_1165_, lean_object* v_trustLevel_1166_, lean_object* v_plugins_1167_, lean_object* v_leakEnv_1168_, lean_object* v_mainModule_1169_, lean_object* v_package_x3f_1170_, lean_object* v_arts_1171_, lean_object* v_headerStx_x3f_1172_, lean_object* v_origHeaderStx_x3f_1173_, lean_object* v_a_1174_){
_start:
{
uint8_t v_isModule_boxed_1175_; uint32_t v_trustLevel_boxed_1176_; uint8_t v_leakEnv_boxed_1177_; lean_object* v_res_1178_; 
v_isModule_boxed_1175_ = lean_unbox(v_isModule_1162_);
v_trustLevel_boxed_1176_ = lean_unbox_uint32(v_trustLevel_1166_);
lean_dec(v_trustLevel_1166_);
v_leakEnv_boxed_1177_ = lean_unbox(v_leakEnv_1168_);
v_res_1178_ = l_Lean_Elab_processHeaderCore(v_startPos_1160_, v_imports_1161_, v_isModule_boxed_1175_, v_opts_1163_, v_messages_1164_, v_inputCtx_1165_, v_trustLevel_boxed_1176_, v_plugins_1167_, v_leakEnv_boxed_1177_, v_mainModule_1169_, v_package_x3f_1170_, v_arts_1171_, v_headerStx_x3f_1172_, v_origHeaderStx_x3f_1173_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeader(lean_object* v_header_1179_, lean_object* v_opts_1180_, lean_object* v_messages_1181_, lean_object* v_inputCtx_1182_, uint32_t v_trustLevel_1183_, lean_object* v_plugins_1184_, uint8_t v_leakEnv_1185_, lean_object* v_mainModule_1186_){
_start:
{
lean_object* v___x_1188_; uint8_t v___x_1189_; lean_object* v___x_1190_; uint8_t v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1188_ = l_Lean_Elab_HeaderSyntax_startPos(v_header_1179_);
v___x_1189_ = 1;
lean_inc(v_header_1179_);
v___x_1190_ = l_Lean_Elab_HeaderSyntax_imports(v_header_1179_, v___x_1189_);
v___x_1191_ = l_Lean_Elab_HeaderSyntax_isModule(v_header_1179_);
v___x_1192_ = lean_box(0);
v___x_1193_ = lean_box(1);
v___x_1194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1194_, 0, v_header_1179_);
v___x_1195_ = l_Lean_Elab_processHeaderCore(v___x_1188_, v___x_1190_, v___x_1191_, v_opts_1180_, v_messages_1181_, v_inputCtx_1182_, v_trustLevel_1183_, v_plugins_1184_, v_leakEnv_1185_, v_mainModule_1186_, v___x_1192_, v___x_1193_, v___x_1194_, v___x_1192_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeader___boxed(lean_object* v_header_1196_, lean_object* v_opts_1197_, lean_object* v_messages_1198_, lean_object* v_inputCtx_1199_, lean_object* v_trustLevel_1200_, lean_object* v_plugins_1201_, lean_object* v_leakEnv_1202_, lean_object* v_mainModule_1203_, lean_object* v_a_1204_){
_start:
{
uint32_t v_trustLevel_boxed_1205_; uint8_t v_leakEnv_boxed_1206_; lean_object* v_res_1207_; 
v_trustLevel_boxed_1205_ = lean_unbox_uint32(v_trustLevel_1200_);
lean_dec(v_trustLevel_1200_);
v_leakEnv_boxed_1206_ = lean_unbox(v_leakEnv_1202_);
v_res_1207_ = l_Lean_Elab_processHeader(v_header_1196_, v_opts_1197_, v_messages_1198_, v_inputCtx_1199_, v_trustLevel_boxed_1205_, v_plugins_1201_, v_leakEnv_boxed_1206_, v_mainModule_1203_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_parseImports(lean_object* v_input_1209_, lean_object* v_fileName_1210_){
_start:
{
lean_object* v___y_1213_; 
if (!lean_is_scalar(v_fileName_1210_))
{
lean_object* v_val_1260_; 
v_val_1260_ = lean_ctor_get(v_fileName_1210_, 0);
lean_inc(v_val_1260_);
lean_dec_ref_known(v_fileName_1210_, 1);
v___y_1213_ = v_val_1260_;
goto v___jp_1212_;
}
else
{
lean_object* v___x_1259_; 
v___x_1259_ = ((lean_object*)(l_Lean_Elab_parseImports___closed__0));
v___y_1213_ = v___x_1259_;
goto v___jp_1212_;
}
v___jp_1212_:
{
uint8_t v___x_1214_; lean_object* v___x_1215_; lean_object* v_inputCtx_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1214_ = 1;
v___x_1215_ = lean_string_utf8_byte_size(v_input_1209_);
v_inputCtx_1216_ = l_Lean_Parser_mkInputContext___redArg(v_input_1209_, v___y_1213_, v___x_1214_, v___x_1215_);
v___x_1217_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_inputCtx_1216_);
v___x_1218_ = l_Lean_Parser_parseHeader(v_inputCtx_1216_, v___x_1217_);
if (lean_ptr_tag(v___x_1218_) == 0)
{
lean_object* v_a_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1250_; 
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
v_isSharedCheck_1250_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1221_ = v___x_1218_;
v_isShared_1222_ = v_isSharedCheck_1250_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_a_1219_);
lean_dec(v___x_1218_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1250_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v_snd_1223_; lean_object* v_fst_1224_; lean_object* v_fst_1225_; lean_object* v___x_1227_; uint8_t v_isShared_1228_; uint8_t v_isSharedCheck_1248_; 
v_snd_1223_ = lean_ctor_get(v_a_1219_, 1);
lean_inc(v_snd_1223_);
v_fst_1224_ = lean_ctor_get(v_snd_1223_, 0);
lean_inc(v_fst_1224_);
v_fst_1225_ = lean_ctor_get(v_a_1219_, 0);
v_isSharedCheck_1248_ = !lean_is_exclusive(v_a_1219_);
if (v_isSharedCheck_1248_ == 0)
{
lean_object* v_unused_1249_; 
v_unused_1249_ = lean_ctor_get(v_a_1219_, 1);
lean_dec(v_unused_1249_);
v___x_1227_ = v_a_1219_;
v_isShared_1228_ = v_isSharedCheck_1248_;
goto v_resetjp_1226_;
}
else
{
lean_inc(v_fst_1225_);
lean_dec(v_a_1219_);
v___x_1227_ = lean_box(0);
v_isShared_1228_ = v_isSharedCheck_1248_;
goto v_resetjp_1226_;
}
v_resetjp_1226_:
{
lean_object* v_snd_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1246_; 
v_snd_1229_ = lean_ctor_get(v_snd_1223_, 1);
v_isSharedCheck_1246_ = !lean_is_exclusive(v_snd_1223_);
if (v_isSharedCheck_1246_ == 0)
{
lean_object* v_unused_1247_; 
v_unused_1247_ = lean_ctor_get(v_snd_1223_, 0);
lean_dec(v_unused_1247_);
v___x_1231_ = v_snd_1223_;
v_isShared_1232_ = v_isSharedCheck_1246_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_snd_1229_);
lean_dec(v_snd_1223_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1246_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v_fileMap_1233_; lean_object* v_pos_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1238_; 
v_fileMap_1233_ = lean_ctor_get(v_inputCtx_1216_, 2);
lean_inc_ref(v_fileMap_1233_);
lean_dec_ref(v_inputCtx_1216_);
v_pos_1234_ = lean_ctor_get(v_fst_1224_, 0);
lean_inc(v_pos_1234_);
lean_dec(v_fst_1224_);
v___x_1235_ = l_Lean_Elab_HeaderSyntax_imports(v_fst_1225_, v___x_1214_);
v___x_1236_ = l_Lean_FileMap_toPosition(v_fileMap_1233_, v_pos_1234_);
lean_dec(v_pos_1234_);
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 0, v___x_1236_);
v___x_1238_ = v___x_1231_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v___x_1236_);
lean_ctor_set(v_reuseFailAlloc_1245_, 1, v_snd_1229_);
v___x_1238_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
lean_object* v___x_1240_; 
if (v_isShared_1228_ == 0)
{
lean_ctor_set(v___x_1227_, 1, v___x_1238_);
lean_ctor_set(v___x_1227_, 0, v___x_1235_);
v___x_1240_ = v___x_1227_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v___x_1235_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v___x_1238_);
v___x_1240_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
lean_object* v___x_1242_; 
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 0, v___x_1240_);
v___x_1242_ = v___x_1221_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v___x_1240_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1258_; 
lean_dec_ref(v_inputCtx_1216_);
v_a_1251_ = lean_ctor_get(v___x_1218_, 0);
v_isSharedCheck_1258_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1258_ == 0)
{
v___x_1253_ = v___x_1218_;
v_isShared_1254_ = v_isSharedCheck_1258_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_a_1251_);
lean_dec(v___x_1218_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1258_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1256_; 
if (v_isShared_1254_ == 0)
{
v___x_1256_ = v___x_1253_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_a_1251_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_parseImports___boxed(lean_object* v_input_1261_, lean_object* v_fileName_1262_, lean_object* v_a_1263_){
_start:
{
lean_object* v_res_1264_; 
v_res_1264_ = l_Lean_Elab_parseImports(v_input_1261_, v_fileName_1262_);
return v_res_1264_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0(lean_object* v_s_1265_){
_start:
{
lean_object* v___x_1267_; lean_object* v_putStr_1268_; lean_object* v___x_1269_; 
v___x_1267_ = lean_get_stdout();
v_putStr_1268_ = lean_ctor_get(v___x_1267_, 4);
lean_inc_ref(v_putStr_1268_);
lean_dec_ref(v___x_1267_);
v___x_1269_ = lean_apply_2(v_putStr_1268_, v_s_1265_, lean_box(0));
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0___boxed(lean_object* v_s_1270_, lean_object* v_a_1271_){
_start:
{
lean_object* v_res_1272_; 
v_res_1272_ = l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0(v_s_1270_);
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_Elab_printImports_spec__0(lean_object* v_s_1273_){
_start:
{
uint32_t v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = 10;
v___x_1276_ = lean_string_push(v_s_1273_, v___x_1275_);
v___x_1277_ = l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0(v___x_1276_);
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_Elab_printImports_spec__0___boxed(lean_object* v_s_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = l_IO_println___at___00Lean_Elab_printImports_spec__0(v_s_1278_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1(lean_object* v_as_1281_, size_t v_sz_1282_, size_t v_i_1283_, lean_object* v_b_1284_){
_start:
{
uint8_t v___x_1286_; 
v___x_1286_ = lean_usize_dec_lt(v_i_1283_, v_sz_1282_);
if (v___x_1286_ == 0)
{
lean_object* v___x_1287_; 
v___x_1287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1287_, 0, v_b_1284_);
return v___x_1287_;
}
else
{
lean_object* v_a_1288_; lean_object* v_module_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v_a_1288_ = lean_array_uget_borrowed(v_as_1281_, v_i_1283_);
v_module_1289_ = lean_ctor_get(v_a_1288_, 0);
v___x_1290_ = lean_box(0);
lean_inc(v_module_1289_);
v___x_1291_ = l_Lean_findOLean(v_module_1289_);
if (lean_ptr_tag(v___x_1291_) == 0)
{
lean_object* v_a_1292_; lean_object* v___x_1293_; 
v_a_1292_ = lean_ctor_get(v___x_1291_, 0);
lean_inc(v_a_1292_);
lean_dec_ref_known(v___x_1291_, 1);
v___x_1293_ = l_IO_println___at___00Lean_Elab_printImports_spec__0(v_a_1292_);
if (lean_ptr_tag(v___x_1293_) == 0)
{
size_t v___x_1294_; size_t v___x_1295_; 
lean_dec_ref_known(v___x_1293_, 1);
v___x_1294_ = ((size_t)1ULL);
v___x_1295_ = lean_usize_add(v_i_1283_, v___x_1294_);
v_i_1283_ = v___x_1295_;
v_b_1284_ = v___x_1290_;
goto _start;
}
else
{
return v___x_1293_;
}
}
else
{
lean_object* v_a_1297_; lean_object* v___x_1299_; uint8_t v_isShared_1300_; uint8_t v_isSharedCheck_1304_; 
v_a_1297_ = lean_ctor_get(v___x_1291_, 0);
v_isSharedCheck_1304_ = !lean_is_exclusive(v___x_1291_);
if (v_isSharedCheck_1304_ == 0)
{
v___x_1299_ = v___x_1291_;
v_isShared_1300_ = v_isSharedCheck_1304_;
goto v_resetjp_1298_;
}
else
{
lean_inc(v_a_1297_);
lean_dec(v___x_1291_);
v___x_1299_ = lean_box(0);
v_isShared_1300_ = v_isSharedCheck_1304_;
goto v_resetjp_1298_;
}
v_resetjp_1298_:
{
lean_object* v___x_1302_; 
if (v_isShared_1300_ == 0)
{
v___x_1302_ = v___x_1299_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v_a_1297_);
v___x_1302_ = v_reuseFailAlloc_1303_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
return v___x_1302_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1___boxed(lean_object* v_as_1305_, lean_object* v_sz_1306_, lean_object* v_i_1307_, lean_object* v_b_1308_, lean_object* v___y_1309_){
_start:
{
size_t v_sz_boxed_1310_; size_t v_i_boxed_1311_; lean_object* v_res_1312_; 
v_sz_boxed_1310_ = lean_unbox_usize(v_sz_1306_);
lean_dec(v_sz_1306_);
v_i_boxed_1311_ = lean_unbox_usize(v_i_1307_);
lean_dec(v_i_1307_);
v_res_1312_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1(v_as_1305_, v_sz_boxed_1310_, v_i_boxed_1311_, v_b_1308_);
lean_dec_ref(v_as_1305_);
return v_res_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_printImports(lean_object* v_input_1313_, lean_object* v_fileName_1314_){
_start:
{
lean_object* v___x_1316_; 
v___x_1316_ = l_Lean_Elab_parseImports(v_input_1313_, v_fileName_1314_);
if (lean_ptr_tag(v___x_1316_) == 0)
{
lean_object* v_a_1317_; lean_object* v_fst_1318_; lean_object* v___x_1319_; size_t v_sz_1320_; size_t v___x_1321_; lean_object* v___x_1322_; 
v_a_1317_ = lean_ctor_get(v___x_1316_, 0);
lean_inc(v_a_1317_);
lean_dec_ref_known(v___x_1316_, 1);
v_fst_1318_ = lean_ctor_get(v_a_1317_, 0);
lean_inc(v_fst_1318_);
lean_dec(v_a_1317_);
v___x_1319_ = lean_box(0);
v_sz_1320_ = lean_array_size(v_fst_1318_);
v___x_1321_ = ((size_t)0ULL);
v___x_1322_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1(v_fst_1318_, v_sz_1320_, v___x_1321_, v___x_1319_);
lean_dec(v_fst_1318_);
if (lean_ptr_tag(v___x_1322_) == 0)
{
lean_object* v___x_1324_; uint8_t v_isShared_1325_; uint8_t v_isSharedCheck_1329_; 
v_isSharedCheck_1329_ = !lean_is_exclusive(v___x_1322_);
if (v_isSharedCheck_1329_ == 0)
{
lean_object* v_unused_1330_; 
v_unused_1330_ = lean_ctor_get(v___x_1322_, 0);
lean_dec(v_unused_1330_);
v___x_1324_ = v___x_1322_;
v_isShared_1325_ = v_isSharedCheck_1329_;
goto v_resetjp_1323_;
}
else
{
lean_dec(v___x_1322_);
v___x_1324_ = lean_box(0);
v_isShared_1325_ = v_isSharedCheck_1329_;
goto v_resetjp_1323_;
}
v_resetjp_1323_:
{
lean_object* v___x_1327_; 
if (v_isShared_1325_ == 0)
{
lean_ctor_set(v___x_1324_, 0, v___x_1319_);
v___x_1327_ = v___x_1324_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___x_1319_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
return v___x_1327_;
}
}
}
else
{
return v___x_1322_;
}
}
else
{
lean_object* v_a_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1338_; 
v_a_1331_ = lean_ctor_get(v___x_1316_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1316_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1333_ = v___x_1316_;
v_isShared_1334_ = v_isSharedCheck_1338_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_a_1331_);
lean_dec(v___x_1316_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1338_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1336_; 
if (v_isShared_1334_ == 0)
{
v___x_1336_ = v___x_1333_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_a_1331_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
return v___x_1336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_printImports___boxed(lean_object* v_input_1339_, lean_object* v_fileName_1340_, lean_object* v_a_1341_){
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l_Lean_Elab_printImports(v_input_1339_, v_fileName_1340_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0(lean_object* v_a_1343_, lean_object* v_as_1344_, size_t v_sz_1345_, size_t v_i_1346_, lean_object* v_b_1347_){
_start:
{
uint8_t v___x_1349_; 
v___x_1349_ = lean_usize_dec_lt(v_i_1346_, v_sz_1345_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; 
lean_dec(v_a_1343_);
v___x_1350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1350_, 0, v_b_1347_);
return v___x_1350_;
}
else
{
lean_object* v_a_1351_; lean_object* v_module_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v_a_1351_ = lean_array_uget_borrowed(v_as_1344_, v_i_1346_);
v_module_1352_ = lean_ctor_get(v_a_1351_, 0);
v___x_1353_ = lean_box(0);
lean_inc(v_module_1352_);
lean_inc(v_a_1343_);
v___x_1354_ = l_Lean_findLean(v_a_1343_, v_module_1352_);
if (lean_ptr_tag(v___x_1354_) == 0)
{
lean_object* v_a_1355_; lean_object* v___x_1356_; 
v_a_1355_ = lean_ctor_get(v___x_1354_, 0);
lean_inc(v_a_1355_);
lean_dec_ref_known(v___x_1354_, 1);
v___x_1356_ = l_IO_println___at___00Lean_Elab_printImports_spec__0(v_a_1355_);
if (lean_ptr_tag(v___x_1356_) == 0)
{
size_t v___x_1357_; size_t v___x_1358_; 
lean_dec_ref_known(v___x_1356_, 1);
v___x_1357_ = ((size_t)1ULL);
v___x_1358_ = lean_usize_add(v_i_1346_, v___x_1357_);
v_i_1346_ = v___x_1358_;
v_b_1347_ = v___x_1353_;
goto _start;
}
else
{
lean_dec(v_a_1343_);
return v___x_1356_;
}
}
else
{
lean_object* v_a_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1367_; 
lean_dec(v_a_1343_);
v_a_1360_ = lean_ctor_get(v___x_1354_, 0);
v_isSharedCheck_1367_ = !lean_is_exclusive(v___x_1354_);
if (v_isSharedCheck_1367_ == 0)
{
v___x_1362_ = v___x_1354_;
v_isShared_1363_ = v_isSharedCheck_1367_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_a_1360_);
lean_dec(v___x_1354_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1367_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v___x_1365_; 
if (v_isShared_1363_ == 0)
{
v___x_1365_ = v___x_1362_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v_a_1360_);
v___x_1365_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
return v___x_1365_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0___boxed(lean_object* v_a_1368_, lean_object* v_as_1369_, lean_object* v_sz_1370_, lean_object* v_i_1371_, lean_object* v_b_1372_, lean_object* v___y_1373_){
_start:
{
size_t v_sz_boxed_1374_; size_t v_i_boxed_1375_; lean_object* v_res_1376_; 
v_sz_boxed_1374_ = lean_unbox_usize(v_sz_1370_);
lean_dec(v_sz_1370_);
v_i_boxed_1375_ = lean_unbox_usize(v_i_1371_);
lean_dec(v_i_1371_);
v_res_1376_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0(v_a_1368_, v_as_1369_, v_sz_boxed_1374_, v_i_boxed_1375_, v_b_1372_);
lean_dec_ref(v_as_1369_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_printImportSrcs(lean_object* v_input_1377_, lean_object* v_fileName_1378_){
_start:
{
lean_object* v___x_1380_; 
v___x_1380_ = l_Lean_getSrcSearchPath();
if (lean_ptr_tag(v___x_1380_) == 0)
{
lean_object* v_a_1381_; lean_object* v___x_1382_; 
v_a_1381_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_a_1381_);
lean_dec_ref_known(v___x_1380_, 1);
v___x_1382_ = l_Lean_Elab_parseImports(v_input_1377_, v_fileName_1378_);
if (lean_ptr_tag(v___x_1382_) == 0)
{
lean_object* v_a_1383_; lean_object* v_fst_1384_; lean_object* v___x_1385_; size_t v_sz_1386_; size_t v___x_1387_; lean_object* v___x_1388_; 
v_a_1383_ = lean_ctor_get(v___x_1382_, 0);
lean_inc(v_a_1383_);
lean_dec_ref_known(v___x_1382_, 1);
v_fst_1384_ = lean_ctor_get(v_a_1383_, 0);
lean_inc(v_fst_1384_);
lean_dec(v_a_1383_);
v___x_1385_ = lean_box(0);
v_sz_1386_ = lean_array_size(v_fst_1384_);
v___x_1387_ = ((size_t)0ULL);
v___x_1388_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0(v_a_1381_, v_fst_1384_, v_sz_1386_, v___x_1387_, v___x_1385_);
lean_dec(v_fst_1384_);
if (lean_ptr_tag(v___x_1388_) == 0)
{
lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1395_; 
v_isSharedCheck_1395_ = !lean_is_exclusive(v___x_1388_);
if (v_isSharedCheck_1395_ == 0)
{
lean_object* v_unused_1396_; 
v_unused_1396_ = lean_ctor_get(v___x_1388_, 0);
lean_dec(v_unused_1396_);
v___x_1390_ = v___x_1388_;
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
else
{
lean_dec(v___x_1388_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v___x_1393_; 
if (v_isShared_1391_ == 0)
{
lean_ctor_set(v___x_1390_, 0, v___x_1385_);
v___x_1393_ = v___x_1390_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1394_; 
v_reuseFailAlloc_1394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1394_, 0, v___x_1385_);
v___x_1393_ = v_reuseFailAlloc_1394_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
return v___x_1393_;
}
}
}
else
{
return v___x_1388_;
}
}
else
{
lean_object* v_a_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1404_; 
lean_dec(v_a_1381_);
v_a_1397_ = lean_ctor_get(v___x_1382_, 0);
v_isSharedCheck_1404_ = !lean_is_exclusive(v___x_1382_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1399_ = v___x_1382_;
v_isShared_1400_ = v_isSharedCheck_1404_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_a_1397_);
lean_dec(v___x_1382_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1404_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___x_1402_; 
if (v_isShared_1400_ == 0)
{
v___x_1402_ = v___x_1399_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v_a_1397_);
v___x_1402_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
return v___x_1402_;
}
}
}
}
else
{
lean_object* v_a_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1412_; 
lean_dec(v_fileName_1378_);
lean_dec_ref(v_input_1377_);
v_a_1405_ = lean_ctor_get(v___x_1380_, 0);
v_isSharedCheck_1412_ = !lean_is_exclusive(v___x_1380_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1407_ = v___x_1380_;
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_a_1405_);
lean_dec(v___x_1380_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_a_1405_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
return v___x_1410_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_printImportSrcs___boxed(lean_object* v_input_1413_, lean_object* v_fileName_1414_, lean_object* v_a_1415_){
_start:
{
lean_object* v_res_1416_; 
v_res_1416_ = l_Lean_Elab_printImportSrcs(v_input_1413_, v_fileName_1414_);
return v_res_1416_;
}
}
lean_object* runtime_initialize_Lean_Parser_Module(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ModPkgExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* runtime_initialize_Lean_DeprecatedModule(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Modify(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Import(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ModPkgExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DeprecatedModule(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Modify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__1 = _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__1);
l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__2 = _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__2();
lean_mark_persistent(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__2);
l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__3 = _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__3();
lean_mark_persistent(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__3);
l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__4 = _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__4();
lean_mark_persistent(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__4);
l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__5 = _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__5();
lean_mark_persistent(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__5);
l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__6 = _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__6();
lean_mark_persistent(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__6);
l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__7 = _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__7();
lean_mark_persistent(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__7);
l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars = _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars();
lean_mark_persistent(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Module(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Import(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Parser_Module(uint8_t builtin);
lean_object* initialize_Lean_Parser_Module(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ModPkgExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* initialize_Lean_DeprecatedModule(uint8_t builtin);
lean_object* initialize_Init_Data_String_Modify(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Import(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ModPkgExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DeprecatedModule(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Modify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Import(builtin);
}
#ifdef __cplusplus
}
#endif
