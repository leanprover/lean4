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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* v_val_544_; lean_object* v___x_545_; 
v_val_544_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_val_544_);
lean_dec_ref_known(v___x_543_, 1);
v___x_545_ = l_Lean_Environment_getDeprecatedModuleByIdx_x3f(v_env_526_, v_val_544_);
if (!lean_is_scalar(v___x_545_))
{
lean_object* v_val_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_569_; 
v_val_546_ = lean_ctor_get(v___x_545_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_545_);
if (v_isSharedCheck_569_ == 0)
{
v___x_548_ = v___x_545_;
v_isShared_549_ = v_isSharedCheck_569_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_val_546_);
lean_dec(v___x_545_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_569_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___y_551_; lean_object* v___x_567_; 
v___x_567_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_importPositions_528_, v_module_541_);
if (!lean_is_scalar(v___x_567_))
{
lean_object* v_val_568_; 
v_val_568_ = lean_ctor_get(v___x_567_, 0);
lean_inc(v_val_568_);
lean_dec_ref_known(v___x_567_, 1);
v___y_551_ = v_val_568_;
goto v___jp_550_;
}
else
{
lean_inc(v_startPos_529_);
v___y_551_ = v_startPos_529_;
goto v___jp_550_;
}
v___jp_550_:
{
lean_object* v_fileName_552_; lean_object* v_fileMap_553_; lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_561_; 
v_fileName_552_ = lean_ctor_get(v_inputCtx_527_, 1);
v_fileMap_553_ = lean_ctor_get(v_inputCtx_527_, 2);
lean_inc_ref(v_fileMap_553_);
v___x_554_ = l_Lean_FileMap_toPosition(v_fileMap_553_, v___y_551_);
lean_dec(v___y_551_);
v___x_555_ = lean_box(0);
v___x_556_ = 1;
v___x_557_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0));
v___x_558_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__2));
lean_inc(v_module_541_);
v___x_559_ = l_Lean_formatDeprecatedModuleWarning(v_env_526_, v_val_544_, v_module_541_, v_val_546_);
lean_dec(v_val_544_);
if (v_isShared_549_ == 0)
{
lean_ctor_set_tag(v___x_548_, 3);
lean_ctor_set(v___x_548_, 0, v___x_559_);
v___x_561_ = v___x_548_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v___x_559_);
v___x_561_ = v_reuseFailAlloc_566_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_562_ = l_Lean_MessageData_ofFormat(v___x_561_);
v___x_563_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_563_, 0, v___x_558_);
lean_ctor_set(v___x_563_, 1, v___x_562_);
lean_inc_ref(v_fileName_552_);
v___x_564_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_564_, 0, v_fileName_552_);
lean_ctor_set(v___x_564_, 1, v___x_554_);
lean_ctor_set(v___x_564_, 2, v___x_555_);
lean_ctor_set(v___x_564_, 3, v___x_557_);
lean_ctor_set(v___x_564_, 4, v___x_563_);
lean_ctor_set_uint8(v___x_564_, sizeof(void*)*5, v___x_542_);
lean_ctor_set_uint8(v___x_564_, sizeof(void*)*5 + 1, v___x_556_);
lean_ctor_set_uint8(v___x_564_, sizeof(void*)*5 + 2, v___x_542_);
v___x_565_ = l_Lean_MessageLog_add(v___x_564_, v_b_533_);
v___y_535_ = v___x_565_;
goto v___jp_534_;
}
}
}
}
else
{
lean_dec(v_val_544_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___boxed(lean_object* v_ignoreDeprecatedImports_570_, lean_object* v_env_571_, lean_object* v_inputCtx_572_, lean_object* v_importPositions_573_, lean_object* v_startPos_574_, lean_object* v_as_575_, lean_object* v_i_576_, lean_object* v_stop_577_, lean_object* v_b_578_){
_start:
{
size_t v_i_boxed_579_; size_t v_stop_boxed_580_; lean_object* v_res_581_; 
v_i_boxed_579_ = lean_unbox_usize(v_i_576_);
lean_dec(v_i_576_);
v_stop_boxed_580_ = lean_unbox_usize(v_stop_577_);
lean_dec(v_stop_577_);
v_res_581_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1(v_ignoreDeprecatedImports_570_, v_env_571_, v_inputCtx_572_, v_importPositions_573_, v_startPos_574_, v_as_575_, v_i_boxed_579_, v_stop_boxed_580_, v_b_578_);
lean_dec_ref(v_as_575_);
lean_dec(v_importPositions_573_);
lean_dec_ref(v_env_571_);
lean_dec(v_ignoreDeprecatedImports_570_);
return v_res_581_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedImports___closed__0(void){
_start:
{
lean_object* v_importPositions_582_; lean_object* v_ignoreDeprecatedImports_583_; lean_object* v___x_584_; 
v_importPositions_582_ = lean_box(1);
v_ignoreDeprecatedImports_583_ = l_Lean_NameSet_empty;
v___x_584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_584_, 0, v_ignoreDeprecatedImports_583_);
lean_ctor_set(v___x_584_, 1, v_importPositions_582_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedImports(lean_object* v_env_585_, lean_object* v_imports_586_, lean_object* v_opts_587_, lean_object* v_inputCtx_588_, lean_object* v_startPos_589_, lean_object* v_messages_590_, lean_object* v_headerStx_x3f_591_, lean_object* v_origHeaderStx_x3f_592_){
_start:
{
lean_object* v_opts_594_; lean_object* v_ignoreDeprecatedImports_595_; lean_object* v_importPositions_596_; lean_object* v_ignoreDeprecatedImports_605_; lean_object* v_importPositions_606_; lean_object* v___y_608_; lean_object* v_opts_609_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v_moduleTk_648_; lean_object* v_val_658_; 
v_ignoreDeprecatedImports_605_ = l_Lean_NameSet_empty;
v_importPositions_606_ = lean_box(1);
if (!lean_is_scalar(v_origHeaderStx_x3f_592_))
{
lean_object* v_val_676_; 
lean_dec(v_headerStx_x3f_591_);
v_val_676_ = lean_ctor_get(v_origHeaderStx_x3f_592_, 0);
lean_inc(v_val_676_);
lean_dec_ref_known(v_origHeaderStx_x3f_592_, 1);
v_val_658_ = v_val_676_;
goto v___jp_657_;
}
else
{
if (lean_obj_tag(v_headerStx_x3f_591_) == 1)
{
lean_object* v_val_675_; 
v_val_675_ = lean_ctor_get(v_headerStx_x3f_591_, 0);
lean_inc(v_val_675_);
lean_dec_ref_known(v_headerStx_x3f_591_, 1);
v_val_658_ = v_val_675_;
goto v___jp_657_;
}
else
{
lean_dec(v_headerStx_x3f_591_);
v_opts_594_ = v_opts_587_;
v_ignoreDeprecatedImports_595_ = v_ignoreDeprecatedImports_605_;
v_importPositions_596_ = v_importPositions_606_;
goto v___jp_593_;
}
}
v___jp_593_:
{
lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_597_ = l_Lean_linter_deprecated_module;
v___x_598_ = l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(v_opts_594_, v___x_597_);
lean_dec_ref(v_opts_594_);
if (v___x_598_ == 0)
{
lean_dec(v_importPositions_596_);
lean_dec(v_ignoreDeprecatedImports_595_);
lean_dec(v_startPos_589_);
lean_dec_ref(v_inputCtx_588_);
return v_messages_590_;
}
else
{
lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_599_ = lean_unsigned_to_nat(0u);
v___x_600_ = lean_array_get_size(v_imports_586_);
v___x_601_ = lean_nat_dec_lt(v___x_599_, v___x_600_);
if (v___x_601_ == 0)
{
lean_dec(v_importPositions_596_);
lean_dec(v_ignoreDeprecatedImports_595_);
lean_dec(v_startPos_589_);
lean_dec_ref(v_inputCtx_588_);
return v_messages_590_;
}
else
{
size_t v___x_602_; size_t v___x_603_; lean_object* v___x_604_; 
v___x_602_ = ((size_t)0ULL);
v___x_603_ = lean_usize_of_nat(v___x_600_);
v___x_604_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1(v_ignoreDeprecatedImports_595_, v_env_585_, v_inputCtx_588_, v_importPositions_596_, v_startPos_589_, v_imports_586_, v___x_602_, v___x_603_, v_messages_590_);
lean_dec(v_importPositions_596_);
lean_dec(v_ignoreDeprecatedImports_595_);
return v___x_604_;
}
}
}
v___jp_607_:
{
lean_object* v___x_610_; size_t v_sz_611_; size_t v___x_612_; lean_object* v___x_613_; lean_object* v_fst_614_; lean_object* v_snd_615_; 
v___x_610_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedImports___closed__0, &l_Lean_Elab_checkDeprecatedImports___closed__0_once, _init_l_Lean_Elab_checkDeprecatedImports___closed__0);
v_sz_611_ = lean_array_size(v___y_608_);
v___x_612_ = ((size_t)0ULL);
v___x_613_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkDeprecatedImports_spec__3(v___y_608_, v_sz_611_, v___x_612_, v___x_610_);
lean_dec_ref(v___y_608_);
v_fst_614_ = lean_ctor_get(v___x_613_, 0);
lean_inc(v_fst_614_);
v_snd_615_ = lean_ctor_get(v___x_613_, 1);
lean_inc(v_snd_615_);
lean_dec_ref(v___x_613_);
v_opts_594_ = v_opts_609_;
v_ignoreDeprecatedImports_595_ = v_fst_614_;
v_importPositions_596_ = v_snd_615_;
goto v___jp_593_;
}
v___jp_616_:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v_importsStx_622_; 
v___x_620_ = lean_unsigned_to_nat(2u);
v___x_621_ = l_Lean_Syntax_getArg(v___y_617_, v___x_620_);
lean_dec(v___y_617_);
v_importsStx_622_ = l_Lean_Syntax_getArgs(v___x_621_);
lean_dec(v___x_621_);
if (!lean_is_scalar(v___y_619_))
{
lean_object* v_val_623_; lean_object* v___x_624_; 
v_val_623_ = lean_ctor_get(v___y_619_, 0);
lean_inc(v_val_623_);
lean_dec_ref_known(v___y_619_, 1);
v___x_624_ = l_Lean_Syntax_getTrailing_x3f(v_val_623_);
lean_dec(v_val_623_);
if (!lean_is_scalar(v___x_624_))
{
lean_object* v_val_625_; lean_object* v_str_626_; lean_object* v_startPos_627_; lean_object* v_stopPos_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_641_; 
v_val_625_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_val_625_);
lean_dec_ref_known(v___x_624_, 1);
v_str_626_ = lean_ctor_get(v_val_625_, 0);
v_startPos_627_ = lean_ctor_get(v_val_625_, 1);
v_stopPos_628_ = lean_ctor_get(v_val_625_, 2);
v_isSharedCheck_641_ = !lean_is_exclusive(v_val_625_);
if (v_isSharedCheck_641_ == 0)
{
v___x_630_ = v_val_625_;
v_isShared_631_ = v_isSharedCheck_641_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_stopPos_628_);
lean_inc(v_startPos_627_);
lean_inc(v_str_626_);
lean_dec(v_val_625_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_641_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_635_; 
v___x_632_ = lean_string_utf8_extract(v_str_626_, v_startPos_627_, v_stopPos_628_);
lean_dec(v_stopPos_628_);
lean_dec(v_startPos_627_);
lean_dec_ref(v_str_626_);
v___x_633_ = lean_string_utf8_byte_size(v___x_632_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 2, v___x_633_);
lean_ctor_set(v___x_630_, 1, v___y_618_);
lean_ctor_set(v___x_630_, 0, v___x_632_);
v___x_635_ = v___x_630_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_632_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v___y_618_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v___x_633_);
v___x_635_ = v_reuseFailAlloc_640_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
uint8_t v___x_636_; 
v___x_636_ = l_String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2(v___x_635_);
lean_dec_ref(v___x_635_);
if (v___x_636_ == 0)
{
v___y_608_ = v_importsStx_622_;
v_opts_609_ = v_opts_587_;
goto v___jp_607_;
}
else
{
lean_object* v___x_637_; uint8_t v___x_638_; lean_object* v_opts_639_; 
v___x_637_ = l_Lean_linter_deprecated_module;
v___x_638_ = 0;
v_opts_639_ = l_Lean_Option_set___at___00Lean_Elab_checkDeprecatedImports_spec__4(v_opts_587_, v___x_637_, v___x_638_);
v___y_608_ = v_importsStx_622_;
v_opts_609_ = v_opts_639_;
goto v___jp_607_;
}
}
}
}
else
{
lean_dec(v___y_618_);
v___y_608_ = v_importsStx_622_;
v_opts_609_ = v_opts_587_;
goto v___jp_607_;
}
}
else
{
lean_dec(v___y_618_);
v___y_608_ = v_importsStx_622_;
v_opts_609_ = v_opts_587_;
goto v___jp_607_;
}
}
v___jp_642_:
{
lean_object* v___x_649_; lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_649_ = lean_unsigned_to_nat(1u);
v___x_650_ = l_Lean_Syntax_getArg(v___y_643_, v___x_649_);
v___x_651_ = l_Lean_Syntax_isNone(v___x_650_);
if (v___x_651_ == 0)
{
uint8_t v___x_652_; 
lean_inc(v___x_650_);
v___x_652_ = l_Lean_Syntax_matchesNull(v___x_650_, v___x_649_);
if (v___x_652_ == 0)
{
lean_dec(v___x_650_);
lean_dec(v_moduleTk_648_);
lean_dec(v___y_644_);
lean_dec(v___y_643_);
v_opts_594_ = v_opts_587_;
v_ignoreDeprecatedImports_595_ = v_ignoreDeprecatedImports_605_;
v_importPositions_596_ = v_importPositions_606_;
goto v___jp_593_;
}
else
{
lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; uint8_t v___x_656_; 
v___x_653_ = l_Lean_Syntax_getArg(v___x_650_, v___y_644_);
lean_dec(v___x_650_);
v___x_654_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__6));
lean_inc_ref(v___y_645_);
lean_inc_ref(v___y_647_);
lean_inc_ref(v___y_646_);
v___x_655_ = l_Lean_Name_mkStr4(v___y_646_, v___y_647_, v___y_645_, v___x_654_);
v___x_656_ = l_Lean_Syntax_isOfKind(v___x_653_, v___x_655_);
lean_dec(v___x_655_);
if (v___x_656_ == 0)
{
lean_dec(v_moduleTk_648_);
lean_dec(v___y_644_);
lean_dec(v___y_643_);
v_opts_594_ = v_opts_587_;
v_ignoreDeprecatedImports_595_ = v_ignoreDeprecatedImports_605_;
v_importPositions_596_ = v_importPositions_606_;
goto v___jp_593_;
}
else
{
v___y_617_ = v___y_643_;
v___y_618_ = v___y_644_;
v___y_619_ = v_moduleTk_648_;
goto v___jp_616_;
}
}
}
else
{
lean_dec(v___x_650_);
v___y_617_ = v___y_643_;
v___y_618_ = v___y_644_;
v___y_619_ = v_moduleTk_648_;
goto v___jp_616_;
}
}
v___jp_657_:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_659_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__0));
v___x_660_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__1));
v___x_661_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_HeaderSyntax_imports_spec__2___closed__2));
v___x_662_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__1));
lean_inc(v_val_658_);
v___x_663_ = l_Lean_Syntax_isOfKind(v_val_658_, v___x_662_);
if (v___x_663_ == 0)
{
lean_dec(v_val_658_);
v_opts_594_ = v_opts_587_;
v_ignoreDeprecatedImports_595_ = v_ignoreDeprecatedImports_605_;
v_importPositions_596_ = v_importPositions_606_;
goto v___jp_593_;
}
else
{
lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v___x_666_; 
v___x_664_ = lean_unsigned_to_nat(0u);
v___x_665_ = l_Lean_Syntax_getArg(v_val_658_, v___x_664_);
v___x_666_ = l_Lean_Syntax_isNone(v___x_665_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_667_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_665_);
v___x_668_ = l_Lean_Syntax_matchesNull(v___x_665_, v___x_667_);
if (v___x_668_ == 0)
{
lean_dec(v___x_665_);
lean_dec(v_val_658_);
v_opts_594_ = v_opts_587_;
v_ignoreDeprecatedImports_595_ = v_ignoreDeprecatedImports_605_;
v_importPositions_596_ = v_importPositions_606_;
goto v___jp_593_;
}
else
{
lean_object* v___x_669_; lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_669_ = l_Lean_Syntax_getArg(v___x_665_, v___x_664_);
lean_dec(v___x_665_);
v___x_670_ = ((lean_object*)(l_Lean_Elab_HeaderSyntax_imports___closed__9));
lean_inc(v___x_669_);
v___x_671_ = l_Lean_Syntax_isOfKind(v___x_669_, v___x_670_);
if (v___x_671_ == 0)
{
lean_dec(v___x_669_);
lean_dec(v_val_658_);
v_opts_594_ = v_opts_587_;
v_ignoreDeprecatedImports_595_ = v_ignoreDeprecatedImports_605_;
v_importPositions_596_ = v_importPositions_606_;
goto v___jp_593_;
}
else
{
lean_object* v_moduleTk_672_; lean_object* v___x_673_; 
v_moduleTk_672_ = l_Lean_Syntax_getArg(v___x_669_, v___x_664_);
lean_dec(v___x_669_);
v___x_673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_673_, 0, v_moduleTk_672_);
v___y_643_ = v_val_658_;
v___y_644_ = v___x_664_;
v___y_645_ = v___x_661_;
v___y_646_ = v___x_659_;
v___y_647_ = v___x_660_;
v_moduleTk_648_ = v___x_673_;
goto v___jp_642_;
}
}
}
else
{
lean_object* v___x_674_; 
lean_dec(v___x_665_);
v___x_674_ = lean_box(0);
v___y_643_ = v_val_658_;
v___y_644_ = v___x_664_;
v___y_645_ = v___x_661_;
v___y_646_ = v___x_659_;
v___y_647_ = v___x_660_;
v_moduleTk_648_ = v___x_674_;
goto v___jp_642_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedImports___boxed(lean_object* v_env_677_, lean_object* v_imports_678_, lean_object* v_opts_679_, lean_object* v_inputCtx_680_, lean_object* v_startPos_681_, lean_object* v_messages_682_, lean_object* v_headerStx_x3f_683_, lean_object* v_origHeaderStx_x3f_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Lean_Elab_checkDeprecatedImports(v_env_677_, v_imports_678_, v_opts_679_, v_inputCtx_680_, v_startPos_681_, v_messages_682_, v_headerStx_x3f_683_, v_origHeaderStx_x3f_684_);
lean_dec_ref(v_imports_678_);
lean_dec_ref(v_env_677_);
return v_res_685_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2(lean_object* v_s_686_, lean_object* v_inst_687_, lean_object* v_R_688_, lean_object* v_a_689_, uint8_t v_b_690_, lean_object* v_c_691_){
_start:
{
uint8_t v___x_692_; 
v___x_692_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___redArg(v_s_686_, v_a_689_, v_b_690_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2___boxed(lean_object* v_s_693_, lean_object* v_inst_694_, lean_object* v_R_695_, lean_object* v_a_696_, lean_object* v_b_697_, lean_object* v_c_698_){
_start:
{
uint8_t v_b_boxed_699_; uint8_t v_res_700_; lean_object* v_r_701_; 
v_b_boxed_699_ = lean_unbox(v_b_697_);
v_res_700_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_checkDeprecatedImports_spec__2_spec__2(v_s_693_, v_inst_694_, v_R_695_, v_a_696_, v_b_boxed_699_, v_c_698_);
lean_dec_ref(v_s_693_);
v_r_701_ = lean_box(v_res_700_);
return v_r_701_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_702_; lean_object* v___x_703_; 
v___x_702_ = 33;
v___x_703_ = lean_box_uint32(v___x_702_);
return v___x_703_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__2(void){
_start:
{
uint32_t v___x_704_; lean_object* v___x_705_; 
v___x_704_ = 42;
v___x_705_ = lean_box_uint32(v___x_704_);
return v___x_705_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__3(void){
_start:
{
uint32_t v___x_706_; lean_object* v___x_707_; 
v___x_706_ = 63;
v___x_707_ = lean_box_uint32(v___x_706_);
return v___x_707_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__4(void){
_start:
{
uint32_t v___x_708_; lean_object* v___x_709_; 
v___x_708_ = 124;
v___x_709_ = lean_box_uint32(v___x_708_);
return v___x_709_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__5(void){
_start:
{
uint32_t v___x_710_; lean_object* v___x_711_; 
v___x_710_ = 34;
v___x_711_ = lean_box_uint32(v___x_710_);
return v___x_711_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__6(void){
_start:
{
uint32_t v___x_712_; lean_object* v___x_713_; 
v___x_712_ = 62;
v___x_713_ = lean_box_uint32(v___x_712_);
return v___x_713_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__7(void){
_start:
{
uint32_t v___x_714_; lean_object* v___x_715_; 
v___x_714_ = 60;
v___x_715_ = lean_box_uint32(v___x_714_);
return v___x_715_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0(void){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_716_ = lean_unsigned_to_nat(7u);
v___x_717_ = lean_mk_empty_array_with_capacity(v___x_716_);
v___x_718_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__7;
v___x_719_ = lean_array_push(v___x_717_, v___x_718_);
v___x_720_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__6;
v___x_721_ = lean_array_push(v___x_719_, v___x_720_);
v___x_722_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__5;
v___x_723_ = lean_array_push(v___x_721_, v___x_722_);
v___x_724_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__4;
v___x_725_ = lean_array_push(v___x_723_, v___x_724_);
v___x_726_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__3;
v___x_727_ = lean_array_push(v___x_725_, v___x_726_);
v___x_728_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__2;
v___x_729_ = lean_array_push(v___x_727_, v___x_728_);
v___x_730_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0___boxed__const__1;
v___x_731_ = lean_array_push(v___x_729_, v___x_730_);
return v___x_731_;
}
}
static lean_object* _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars(void){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = lean_obj_once(&l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0, &l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0_once, _init_l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars___closed__0);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__0(lean_object* v_s_820_, lean_object* v_p_821_){
_start:
{
lean_object* v___y_823_; lean_object* v___y_824_; uint32_t v___y_828_; lean_object* v___x_840_; uint8_t v_decide_841_; 
v___x_840_ = lean_string_utf8_byte_size(v_s_820_);
v_decide_841_ = lean_nat_dec_eq(v_p_821_, v___x_840_);
if (v_decide_841_ == 0)
{
uint32_t v___x_842_; uint32_t v___x_843_; uint8_t v___x_844_; 
v___x_842_ = lean_string_utf8_get_fast(v_s_820_, v_p_821_);
v___x_843_ = 97;
v___x_844_ = lean_uint32_dec_le(v___x_843_, v___x_842_);
if (v___x_844_ == 0)
{
v___y_828_ = v___x_842_;
goto v___jp_827_;
}
else
{
uint32_t v___x_845_; uint8_t v___x_846_; 
v___x_845_ = 122;
v___x_846_ = lean_uint32_dec_le(v___x_842_, v___x_845_);
if (v___x_846_ == 0)
{
v___y_828_ = v___x_842_;
goto v___jp_827_;
}
else
{
uint32_t v___x_847_; uint32_t v___x_848_; 
v___x_847_ = 4294967264;
v___x_848_ = lean_uint32_add(v___x_842_, v___x_847_);
v___y_828_ = v___x_848_;
goto v___jp_827_;
}
}
}
else
{
lean_dec(v_p_821_);
return v_s_820_;
}
v___jp_822_:
{
lean_object* v___x_825_; 
v___x_825_ = lean_nat_add(v_p_821_, v___y_824_);
lean_dec(v_p_821_);
v_s_820_ = v___y_823_;
v_p_821_ = v___x_825_;
goto _start;
}
v___jp_827_:
{
lean_object* v___x_829_; uint32_t v___x_830_; uint8_t v___x_831_; 
lean_inc(v_p_821_);
v___x_829_ = lean_string_utf8_set(v_s_820_, v_p_821_, v___y_828_);
v___x_830_ = 127;
v___x_831_ = lean_uint32_dec_le(v___y_828_, v___x_830_);
if (v___x_831_ == 0)
{
uint32_t v___x_832_; uint8_t v___x_833_; 
v___x_832_ = 2047;
v___x_833_ = lean_uint32_dec_le(v___y_828_, v___x_832_);
if (v___x_833_ == 0)
{
uint32_t v___x_834_; uint8_t v___x_835_; 
v___x_834_ = 65535;
v___x_835_ = lean_uint32_dec_le(v___y_828_, v___x_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; 
v___x_836_ = lean_unsigned_to_nat(4u);
v___y_823_ = v___x_829_;
v___y_824_ = v___x_836_;
goto v___jp_822_;
}
else
{
lean_object* v___x_837_; 
v___x_837_ = lean_unsigned_to_nat(3u);
v___y_823_ = v___x_829_;
v___y_824_ = v___x_837_;
goto v___jp_822_;
}
}
else
{
lean_object* v___x_838_; 
v___x_838_ = lean_unsigned_to_nat(2u);
v___y_823_ = v___x_829_;
v___y_824_ = v___x_838_;
goto v___jp_822_;
}
}
else
{
lean_object* v___x_839_; 
v___x_839_ = lean_unsigned_to_nat(1u);
v___y_823_ = v___x_829_;
v___y_824_ = v___x_839_;
goto v___jp_822_;
}
}
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(lean_object* v_s_849_, uint32_t v_a_850_, lean_object* v_a_851_, uint8_t v_b_852_){
_start:
{
lean_object* v_str_853_; lean_object* v_startInclusive_854_; lean_object* v_endExclusive_855_; lean_object* v___x_856_; uint8_t v_decide_857_; 
v_str_853_ = lean_ctor_get(v_s_849_, 0);
v_startInclusive_854_ = lean_ctor_get(v_s_849_, 1);
v_endExclusive_855_ = lean_ctor_get(v_s_849_, 2);
v___x_856_ = lean_nat_sub(v_endExclusive_855_, v_startInclusive_854_);
v_decide_857_ = lean_nat_dec_eq(v_a_851_, v___x_856_);
lean_dec(v___x_856_);
if (v_decide_857_ == 0)
{
lean_object* v___x_858_; uint32_t v___x_859_; uint8_t v___x_860_; 
v___x_858_ = lean_nat_add(v_startInclusive_854_, v_a_851_);
lean_dec(v_a_851_);
v___x_859_ = lean_string_utf8_get_fast(v_str_853_, v___x_858_);
v___x_860_ = lean_uint32_dec_eq(v___x_859_, v_a_850_);
if (v___x_860_ == 0)
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = lean_string_utf8_next_fast(v_str_853_, v___x_858_);
lean_dec(v___x_858_);
v___x_862_ = lean_nat_sub(v___x_861_, v_startInclusive_854_);
v_a_851_ = v___x_862_;
v_b_852_ = v___x_860_;
goto _start;
}
else
{
lean_dec(v___x_858_);
return v___x_860_;
}
}
else
{
lean_dec(v_a_851_);
return v_b_852_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg___boxed(lean_object* v_s_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_b_867_){
_start:
{
uint32_t v_a_boxed_868_; uint8_t v_b_boxed_869_; uint8_t v_res_870_; lean_object* v_r_871_; 
v_a_boxed_868_ = lean_unbox_uint32(v_a_865_);
lean_dec(v_a_865_);
v_b_boxed_869_ = lean_unbox(v_b_867_);
v_res_870_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(v_s_864_, v_a_boxed_868_, v_a_866_, v_b_boxed_869_);
lean_dec_ref(v_s_864_);
v_r_871_ = lean_box(v_res_870_);
return v_r_871_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2(uint32_t v_a_872_, lean_object* v_s_873_){
_start:
{
lean_object* v_searcher_874_; uint8_t v___x_875_; uint8_t v___x_876_; 
v_searcher_874_ = lean_unsigned_to_nat(0u);
v___x_875_ = 0;
v___x_876_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(v_s_873_, v_a_872_, v_searcher_874_, v___x_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2___boxed(lean_object* v_a_877_, lean_object* v_s_878_){
_start:
{
uint32_t v_a_boxed_879_; uint8_t v_res_880_; lean_object* v_r_881_; 
v_a_boxed_879_ = lean_unbox_uint32(v_a_877_);
lean_dec(v_a_877_);
v_res_880_ = l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2(v_a_boxed_879_, v_s_878_);
lean_dec_ref(v_s_878_);
v_r_881_ = lean_box(v_res_880_);
return v_r_881_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3(lean_object* v_comp_885_, lean_object* v_as_886_, size_t v_sz_887_, size_t v_i_888_, lean_object* v_b_889_){
_start:
{
uint8_t v___x_890_; 
v___x_890_ = lean_usize_dec_lt(v_i_888_, v_sz_887_);
if (v___x_890_ == 0)
{
lean_dec_ref(v_comp_885_);
lean_inc_ref(v_b_889_);
return v_b_889_;
}
else
{
lean_object* v___x_891_; lean_object* v_a_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; uint32_t v___x_896_; uint8_t v___x_897_; 
v___x_891_ = lean_box(0);
v_a_892_ = lean_array_uget_borrowed(v_as_886_, v_i_888_);
v___x_893_ = lean_unsigned_to_nat(0u);
v___x_894_ = lean_string_utf8_byte_size(v_comp_885_);
lean_inc_ref(v_comp_885_);
v___x_895_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_895_, 0, v_comp_885_);
lean_ctor_set(v___x_895_, 1, v___x_893_);
lean_ctor_set(v___x_895_, 2, v___x_894_);
v___x_896_ = lean_unbox_uint32(v_a_892_);
v___x_897_ = l_String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2(v___x_896_, v___x_895_);
lean_dec_ref_known(v___x_895_, 3);
if (v___x_897_ == 0)
{
lean_object* v___x_898_; size_t v___x_899_; size_t v___x_900_; 
v___x_898_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___closed__0));
v___x_899_ = ((size_t)1ULL);
v___x_900_ = lean_usize_add(v_i_888_, v___x_899_);
v_i_888_ = v___x_900_;
v_b_889_ = v___x_898_;
goto _start;
}
else
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
lean_dec_ref(v_comp_885_);
lean_inc(v_a_892_);
v___x_902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_902_, 0, v_a_892_);
v___x_903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
lean_ctor_set(v___x_904_, 1, v___x_891_);
return v___x_904_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___boxed(lean_object* v_comp_905_, lean_object* v_as_906_, lean_object* v_sz_907_, lean_object* v_i_908_, lean_object* v_b_909_){
_start:
{
size_t v_sz_boxed_910_; size_t v_i_boxed_911_; lean_object* v_res_912_; 
v_sz_boxed_910_ = lean_unbox_usize(v_sz_907_);
lean_dec(v_sz_907_);
v_i_boxed_911_ = lean_unbox_usize(v_i_908_);
lean_dec(v_i_908_);
v_res_912_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3(v_comp_905_, v_as_906_, v_sz_boxed_910_, v_i_boxed_911_, v_b_909_);
lean_dec_ref(v_b_909_);
lean_dec_ref(v_as_906_);
return v_res_912_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1(lean_object* v_a_913_, lean_object* v_as_914_, size_t v_i_915_, size_t v_stop_916_){
_start:
{
uint8_t v___x_917_; 
v___x_917_ = lean_usize_dec_eq(v_i_915_, v_stop_916_);
if (v___x_917_ == 0)
{
lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_918_ = lean_array_uget_borrowed(v_as_914_, v_i_915_);
v___x_919_ = lean_string_dec_eq(v_a_913_, v___x_918_);
if (v___x_919_ == 0)
{
size_t v___x_920_; size_t v___x_921_; 
v___x_920_ = ((size_t)1ULL);
v___x_921_ = lean_usize_add(v_i_915_, v___x_920_);
v_i_915_ = v___x_921_;
goto _start;
}
else
{
return v___x_919_;
}
}
else
{
uint8_t v___x_923_; 
v___x_923_ = 0;
return v___x_923_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1___boxed(lean_object* v_a_924_, lean_object* v_as_925_, lean_object* v_i_926_, lean_object* v_stop_927_){
_start:
{
size_t v_i_boxed_928_; size_t v_stop_boxed_929_; uint8_t v_res_930_; lean_object* v_r_931_; 
v_i_boxed_928_ = lean_unbox_usize(v_i_926_);
lean_dec(v_i_926_);
v_stop_boxed_929_ = lean_unbox_usize(v_stop_927_);
lean_dec(v_stop_927_);
v_res_930_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1(v_a_924_, v_as_925_, v_i_boxed_928_, v_stop_boxed_929_);
lean_dec_ref(v_as_925_);
lean_dec_ref(v_a_924_);
v_r_931_ = lean_box(v_res_930_);
return v_r_931_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1(lean_object* v_as_932_, lean_object* v_a_933_){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; uint8_t v___x_936_; 
v___x_934_ = lean_unsigned_to_nat(0u);
v___x_935_ = lean_array_get_size(v_as_932_);
v___x_936_ = lean_nat_dec_lt(v___x_934_, v___x_935_);
if (v___x_936_ == 0)
{
return v___x_936_;
}
else
{
size_t v___x_937_; size_t v___x_938_; uint8_t v___x_939_; 
v___x_937_ = ((size_t)0ULL);
v___x_938_ = lean_usize_of_nat(v___x_935_);
v___x_939_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1_spec__1(v_a_933_, v_as_932_, v___x_937_, v___x_938_);
return v___x_939_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1___boxed(lean_object* v_as_940_, lean_object* v_a_941_){
_start:
{
uint8_t v_res_942_; lean_object* v_r_943_; 
v_res_942_ = l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1(v_as_940_, v_a_941_);
lean_dec_ref(v_a_941_);
lean_dec_ref(v_as_940_);
v_r_943_ = lean_box(v_res_942_);
return v_r_943_;
}
}
static size_t _init_l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0(void){
_start:
{
lean_object* v___x_944_; size_t v_sz_945_; 
v___x_944_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars;
v_sz_945_ = lean_array_size(v___x_944_);
return v_sz_945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability(lean_object* v_comp_950_){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; uint8_t v___x_954_; 
v___x_951_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenNames));
v___x_952_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_comp_950_);
v___x_953_ = l_String_mapAux___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__0(v_comp_950_, v___x_952_);
v___x_954_ = l_Array_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__1(v___x_951_, v___x_953_);
lean_dec_ref(v___x_953_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; size_t v_sz_958_; size_t v___x_959_; lean_object* v___x_960_; lean_object* v_fst_961_; 
v___x_955_ = l___private_Lean_Elab_Import_0__Lean_Elab_osForbiddenChars;
v___x_956_ = lean_box(0);
v___x_957_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3___closed__0));
v_sz_958_ = lean_usize_once(&l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0, &l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0_once, _init_l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__0);
v___x_959_ = ((size_t)0ULL);
v___x_960_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__3(v_comp_950_, v___x_955_, v_sz_958_, v___x_959_, v___x_957_);
v_fst_961_ = lean_ctor_get(v___x_960_, 0);
lean_inc(v_fst_961_);
lean_dec_ref(v___x_960_);
if (!lean_is_scalar(v_fst_961_))
{
lean_object* v_val_962_; 
v_val_962_ = lean_ctor_get(v_fst_961_, 0);
lean_inc(v_val_962_);
lean_dec_ref_known(v_fst_961_, 1);
if (lean_obj_tag(v_val_962_) == 1)
{
lean_object* v_val_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_977_; 
v_val_963_ = lean_ctor_get(v_val_962_, 0);
v_isSharedCheck_977_ = !lean_is_exclusive(v_val_962_);
if (v_isSharedCheck_977_ == 0)
{
v___x_965_ = v_val_962_;
v_isShared_966_ = v_isSharedCheck_977_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_val_963_);
lean_dec(v_val_962_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_977_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_967_; lean_object* v___x_968_; uint32_t v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_975_; 
v___x_967_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__1));
v___x_968_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0));
v___x_969_ = lean_unbox_uint32(v_val_963_);
lean_dec(v_val_963_);
v___x_970_ = lean_string_push(v___x_968_, v___x_969_);
v___x_971_ = lean_string_append(v___x_967_, v___x_970_);
lean_dec_ref(v___x_970_);
v___x_972_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__2));
v___x_973_ = lean_string_append(v___x_971_, v___x_972_);
if (v_isShared_966_ == 0)
{
lean_ctor_set(v___x_965_, 0, v___x_973_);
v___x_975_ = v___x_965_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v___x_973_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
else
{
lean_dec(v_val_962_);
return v___x_956_;
}
}
else
{
return v___x_956_;
}
}
else
{
lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_978_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__3));
v___x_979_ = lean_string_append(v___x_978_, v_comp_950_);
lean_dec_ref(v_comp_950_);
v___x_980_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability___closed__4));
v___x_981_ = lean_string_append(v___x_979_, v___x_980_);
v___x_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_982_, 0, v___x_981_);
return v___x_982_;
}
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3(lean_object* v_s_983_, uint32_t v_a_984_, lean_object* v_inst_985_, lean_object* v_R_986_, lean_object* v_a_987_, uint8_t v_b_988_, lean_object* v_c_989_){
_start:
{
uint8_t v___x_990_; 
v___x_990_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___redArg(v_s_983_, v_a_984_, v_a_987_, v_b_988_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3___boxed(lean_object* v_s_991_, lean_object* v_a_992_, lean_object* v_inst_993_, lean_object* v_R_994_, lean_object* v_a_995_, lean_object* v_b_996_, lean_object* v_c_997_){
_start:
{
uint32_t v_a_boxed_998_; uint8_t v_b_boxed_999_; uint8_t v_res_1000_; lean_object* v_r_1001_; 
v_a_boxed_998_ = lean_unbox_uint32(v_a_992_);
lean_dec(v_a_992_);
v_b_boxed_999_ = lean_unbox(v_b_996_);
v_res_1000_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability_spec__2_spec__3(v_s_991_, v_a_boxed_998_, v_inst_993_, v_R_994_, v_a_995_, v_b_boxed_999_, v_c_997_);
lean_dec_ref(v_s_991_);
v_r_1001_ = lean_box(v_res_1000_);
return v_r_1001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(lean_object* v_mainModule_1004_, lean_object* v_inputCtx_1005_, lean_object* v_startPos_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_){
_start:
{
switch(lean_obj_tag(v_a_1007_))
{
case 0:
{
lean_dec_ref(v_inputCtx_1005_);
lean_dec(v_mainModule_1004_);
return v_a_1008_;
}
case 1:
{
lean_object* v_pre_1009_; lean_object* v_str_1010_; lean_object* v___x_1011_; 
v_pre_1009_ = lean_ctor_get(v_a_1007_, 0);
lean_inc(v_pre_1009_);
v_str_1010_ = lean_ctor_get(v_a_1007_, 1);
lean_inc_ref(v_str_1010_);
lean_dec_ref_known(v_a_1007_, 2);
v___x_1011_ = l___private_Lean_Elab_Import_0__Lean_Elab_checkComponentPortability(v_str_1010_);
if (!lean_is_scalar(v___x_1011_))
{
lean_object* v_val_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1038_; 
v_val_1013_ = lean_ctor_get(v___x_1011_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1011_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1015_ = v___x_1011_;
v_isShared_1016_ = v_isSharedCheck_1038_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_val_1013_);
lean_dec(v___x_1011_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1038_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v_fileName_1017_; lean_object* v_fileMap_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; uint8_t v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; uint8_t v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1032_; 
v_fileName_1017_ = lean_ctor_get(v_inputCtx_1005_, 1);
v_fileMap_1018_ = lean_ctor_get(v_inputCtx_1005_, 2);
lean_inc_ref(v_fileMap_1018_);
v___x_1019_ = l_Lean_FileMap_toPosition(v_fileMap_1018_, v_startPos_1006_);
v___x_1020_ = lean_box(0);
v___x_1021_ = 0;
v___x_1022_ = 2;
v___x_1023_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0));
v___x_1024_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__0));
v___x_1025_ = 1;
lean_inc(v_mainModule_1004_);
v___x_1026_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mainModule_1004_, v___x_1025_);
v___x_1027_ = lean_string_append(v___x_1024_, v___x_1026_);
lean_dec_ref(v___x_1026_);
v___x_1028_ = ((lean_object*)(l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___closed__1));
v___x_1029_ = lean_string_append(v___x_1027_, v___x_1028_);
v___x_1030_ = lean_string_append(v___x_1029_, v_val_1013_);
lean_dec(v_val_1013_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set_tag(v___x_1015_, 3);
lean_ctor_set(v___x_1015_, 0, v___x_1030_);
v___x_1032_ = v___x_1015_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___x_1030_);
v___x_1032_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1033_ = l_Lean_MessageData_ofFormat(v___x_1032_);
lean_inc_ref(v_fileName_1017_);
v___x_1034_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1034_, 0, v_fileName_1017_);
lean_ctor_set(v___x_1034_, 1, v___x_1019_);
lean_ctor_set(v___x_1034_, 2, v___x_1020_);
lean_ctor_set(v___x_1034_, 3, v___x_1023_);
lean_ctor_set(v___x_1034_, 4, v___x_1033_);
lean_ctor_set_uint8(v___x_1034_, sizeof(void*)*5, v___x_1021_);
lean_ctor_set_uint8(v___x_1034_, sizeof(void*)*5 + 1, v___x_1022_);
lean_ctor_set_uint8(v___x_1034_, sizeof(void*)*5 + 2, v___x_1021_);
v___x_1035_ = l_Lean_MessageLog_add(v___x_1034_, v_a_1008_);
v_a_1007_ = v_pre_1009_;
v_a_1008_ = v___x_1035_;
goto _start;
}
}
}
else
{
v_a_1007_ = v_pre_1009_;
goto _start;
}
}
case 2:
{
lean_object* v_pre_1039_; 
v_pre_1039_ = lean_ctor_get(v_a_1007_, 0);
lean_inc(v_pre_1039_);
lean_dec_ref_known(v_a_1007_, 2);
v_a_1007_ = v_pre_1039_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go___boxed(lean_object* v_mainModule_1041_, lean_object* v_inputCtx_1042_, lean_object* v_startPos_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(v_mainModule_1041_, v_inputCtx_1042_, v_startPos_1043_, v_a_1044_, v_a_1045_);
lean_dec(v_startPos_1043_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkModuleNamePortability(lean_object* v_mainModule_1047_, lean_object* v_inputCtx_1048_, lean_object* v_startPos_1049_, lean_object* v_messages_1050_){
_start:
{
lean_object* v___x_1051_; 
lean_inc(v_mainModule_1047_);
v___x_1051_ = l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(v_mainModule_1047_, v_inputCtx_1048_, v_startPos_1049_, v_mainModule_1047_, v_messages_1050_);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkModuleNamePortability___boxed(lean_object* v_mainModule_1052_, lean_object* v_inputCtx_1053_, lean_object* v_startPos_1054_, lean_object* v_messages_1055_){
_start:
{
lean_object* v_res_1056_; 
v_res_1056_ = l_Lean_Elab_checkModuleNamePortability(v_mainModule_1052_, v_inputCtx_1053_, v_startPos_1054_, v_messages_1055_);
lean_dec(v_startPos_1054_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore___lam__0(lean_object* v_package_x3f_1057_, lean_object* v_ps_1058_){
_start:
{
lean_object* v_importedEntries_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1066_; 
v_importedEntries_1059_ = lean_ctor_get(v_ps_1058_, 0);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_ps_1058_);
if (v_isSharedCheck_1066_ == 0)
{
lean_object* v_unused_1067_; 
v_unused_1067_ = lean_ctor_get(v_ps_1058_, 1);
lean_dec(v_unused_1067_);
v___x_1061_ = v_ps_1058_;
v_isShared_1062_ = v_isSharedCheck_1066_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_importedEntries_1059_);
lean_dec(v_ps_1058_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1066_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v___x_1064_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 1, v_package_x3f_1057_);
v___x_1064_ = v___x_1061_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_importedEntries_1059_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_package_x3f_1057_);
v___x_1064_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
return v___x_1064_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore(lean_object* v_startPos_1068_, lean_object* v_imports_1069_, uint8_t v_isModule_1070_, lean_object* v_opts_1071_, lean_object* v_messages_1072_, lean_object* v_inputCtx_1073_, uint32_t v_trustLevel_1074_, lean_object* v_plugins_1075_, uint8_t v_leakEnv_1076_, lean_object* v_mainModule_1077_, lean_object* v_package_x3f_1078_, lean_object* v_arts_1079_, lean_object* v_headerStx_x3f_1080_, lean_object* v_origHeaderStx_x3f_1081_){
_start:
{
lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___f_1090_; lean_object* v_fst_1092_; lean_object* v_snd_1093_; uint8_t v___x_1104_; uint8_t v___y_1106_; uint8_t v___y_1107_; uint8_t v___y_1141_; 
v___f_1090_ = lean_alloc_closure((void*)(l_Lean_Elab_processHeaderCore___lam__0), 2, 1);
lean_closure_set(v___f_1090_, 0, v_package_x3f_1078_);
v___x_1104_ = 1;
if (v_isModule_1070_ == 0)
{
uint8_t v___x_1149_; 
v___x_1149_ = 2;
v___y_1141_ = v___x_1149_;
goto v___jp_1140_;
}
else
{
lean_object* v___x_1150_; uint8_t v___x_1151_; 
v___x_1150_ = l_Lean_Elab_inServer;
v___x_1151_ = l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(v_opts_1071_, v___x_1150_);
if (v___x_1151_ == 0)
{
uint8_t v___x_1152_; 
v___x_1152_ = 0;
v___y_1141_ = v___x_1152_;
goto v___jp_1140_;
}
else
{
uint8_t v___x_1153_; 
v___x_1153_ = 1;
v___y_1141_ = v___x_1153_;
goto v___jp_1140_;
}
}
v___jp_1083_:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
lean_inc(v_startPos_1068_);
lean_inc_ref(v_inputCtx_1073_);
v___x_1086_ = l_Lean_Elab_checkDeprecatedImports(v___y_1085_, v_imports_1069_, v_opts_1071_, v_inputCtx_1073_, v_startPos_1068_, v___y_1084_, v_headerStx_x3f_1080_, v_origHeaderStx_x3f_1081_);
lean_dec_ref(v_imports_1069_);
lean_inc(v_mainModule_1077_);
v___x_1087_ = l___private_Lean_Elab_Import_0__Lean_Elab_checkModuleNamePortability_go(v_mainModule_1077_, v_inputCtx_1073_, v_startPos_1068_, v_mainModule_1077_, v___x_1086_);
lean_dec(v_startPos_1068_);
v___x_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1088_, 0, v___y_1085_);
lean_ctor_set(v___x_1088_, 1, v___x_1087_);
v___x_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
return v___x_1089_;
}
v___jp_1091_:
{
lean_object* v___x_1094_; lean_object* v_toEnvExtension_1095_; lean_object* v_asyncMode_1096_; uint8_t v_logWrites_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1094_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_1095_ = lean_ctor_get(v___x_1094_, 0);
v_asyncMode_1096_ = lean_ctor_get(v_toEnvExtension_1095_, 2);
v_logWrites_1097_ = lean_ctor_get_uint8(v_toEnvExtension_1095_, sizeof(void*)*6);
lean_inc(v_mainModule_1077_);
v___x_1098_ = l_Lean_Environment_setMainModule(v_fst_1092_, v_mainModule_1077_);
v___x_1099_ = lean_box(0);
v___x_1100_ = 1;
if (v_logWrites_1097_ == 0)
{
lean_object* v___x_1101_; 
lean_inc_ref(v_toEnvExtension_1095_);
v___x_1101_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1095_, v___x_1098_, v___f_1090_, v_asyncMode_1096_, v___x_1099_, v___x_1100_);
v___y_1084_ = v_snd_1093_;
v___y_1085_ = v___x_1101_;
goto v___jp_1083_;
}
else
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
lean_inc_ref_n(v_toEnvExtension_1095_, 2);
v___x_1102_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1095_, v___x_1098_);
lean_dec_ref(v___x_1098_);
v___x_1103_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1095_, v___x_1102_, v___f_1090_, v_asyncMode_1096_, v___x_1099_, v___x_1100_);
v___y_1084_ = v_snd_1093_;
v___y_1085_ = v___x_1103_;
goto v___jp_1083_;
}
}
v___jp_1105_:
{
lean_object* v___x_1108_; 
lean_inc_ref(v_opts_1071_);
lean_inc_ref(v_imports_1069_);
v___x_1108_ = l_Lean_importModules(v_imports_1069_, v_opts_1071_, v_trustLevel_1074_, v_plugins_1075_, v_leakEnv_1076_, v___x_1104_, v___y_1106_, v_arts_1079_, v___y_1107_);
if (lean_ptr_tag(v___x_1108_) == 0)
{
lean_object* v_a_1109_; 
v_a_1109_ = lean_ctor_get(v___x_1108_, 0);
lean_inc(v_a_1109_);
lean_dec_ref_known(v___x_1108_, 1);
v_fst_1092_ = v_a_1109_;
v_snd_1093_ = v_messages_1072_;
goto v___jp_1091_;
}
else
{
lean_object* v_a_1110_; lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1139_; 
v_a_1110_ = lean_ctor_get(v___x_1108_, 0);
v_isSharedCheck_1139_ = !lean_is_exclusive(v___x_1108_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1112_ = v___x_1108_;
v_isShared_1113_ = v_isSharedCheck_1139_;
goto v_resetjp_1111_;
}
else
{
lean_inc(v_a_1110_);
lean_dec(v___x_1108_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1139_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
uint32_t v___x_1114_; lean_object* v___x_1115_; 
v___x_1114_ = 0;
v___x_1115_ = l_Lean_mkEmptyEnvironment(v___x_1114_);
if (lean_ptr_tag(v___x_1115_) == 0)
{
lean_object* v_a_1116_; lean_object* v_fileName_1117_; lean_object* v_fileMap_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; uint8_t v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1126_; 
v_a_1116_ = lean_ctor_get(v___x_1115_, 0);
lean_inc(v_a_1116_);
lean_dec_ref_known(v___x_1115_, 1);
v_fileName_1117_ = lean_ctor_get(v_inputCtx_1073_, 1);
v_fileMap_1118_ = lean_ctor_get(v_inputCtx_1073_, 2);
lean_inc_ref(v_fileMap_1118_);
v___x_1119_ = l_Lean_FileMap_toPosition(v_fileMap_1118_, v_startPos_1068_);
v___x_1120_ = lean_box(0);
v___x_1121_ = 0;
v___x_1122_ = 2;
v___x_1123_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_checkDeprecatedImports_spec__1___closed__0));
v___x_1124_ = lean_io_error_to_string(v_a_1110_);
if (v_isShared_1113_ == 0)
{
lean_ctor_set_tag(v___x_1112_, 3);
lean_ctor_set(v___x_1112_, 0, v___x_1124_);
v___x_1126_ = v___x_1112_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v___x_1124_);
v___x_1126_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1127_ = l_Lean_MessageData_ofFormat(v___x_1126_);
lean_inc_ref(v_fileName_1117_);
v___x_1128_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1128_, 0, v_fileName_1117_);
lean_ctor_set(v___x_1128_, 1, v___x_1119_);
lean_ctor_set(v___x_1128_, 2, v___x_1120_);
lean_ctor_set(v___x_1128_, 3, v___x_1123_);
lean_ctor_set(v___x_1128_, 4, v___x_1127_);
lean_ctor_set_uint8(v___x_1128_, sizeof(void*)*5, v___x_1121_);
lean_ctor_set_uint8(v___x_1128_, sizeof(void*)*5 + 1, v___x_1122_);
lean_ctor_set_uint8(v___x_1128_, sizeof(void*)*5 + 2, v___x_1121_);
v___x_1129_ = l_Lean_MessageLog_add(v___x_1128_, v_messages_1072_);
v_fst_1092_ = v_a_1116_;
v_snd_1093_ = v___x_1129_;
goto v___jp_1091_;
}
}
else
{
lean_object* v_a_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1138_; 
lean_del_object(v___x_1112_);
lean_dec(v_a_1110_);
lean_dec_ref(v___f_1090_);
lean_dec(v_origHeaderStx_x3f_1081_);
lean_dec(v_headerStx_x3f_1080_);
lean_dec(v_mainModule_1077_);
lean_dec_ref(v_inputCtx_1073_);
lean_dec_ref(v_messages_1072_);
lean_dec_ref(v_opts_1071_);
lean_dec_ref(v_imports_1069_);
lean_dec(v_startPos_1068_);
v_a_1131_ = lean_ctor_get(v___x_1115_, 0);
v_isSharedCheck_1138_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1133_ = v___x_1115_;
v_isShared_1134_ = v_isSharedCheck_1138_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_a_1131_);
lean_dec(v___x_1115_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1138_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v___x_1136_; 
if (v_isShared_1134_ == 0)
{
v___x_1136_ = v___x_1133_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v_a_1131_);
v___x_1136_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
return v___x_1136_;
}
}
}
}
}
}
v___jp_1140_:
{
lean_object* v___x_1142_; uint8_t v___x_1143_; 
v___x_1142_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_1143_ = l_Lean_Option_get___at___00Lean_Elab_checkDeprecatedImports_spec__0(v_opts_1071_, v___x_1142_);
if (v___x_1143_ == 0)
{
lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; 
v___x_1144_ = lean_box(v___y_1141_);
v___x_1145_ = lean_obj_tag_nat(v___x_1144_);
lean_dec(v___x_1144_);
v___x_1146_ = lean_unsigned_to_nat(1u);
v___x_1147_ = lean_nat_dec_eq(v___x_1145_, v___x_1146_);
if (v___x_1147_ == 0)
{
v___y_1106_ = v___y_1141_;
v___y_1107_ = v___x_1104_;
goto v___jp_1105_;
}
else
{
v___y_1106_ = v___y_1141_;
v___y_1107_ = v___x_1143_;
goto v___jp_1105_;
}
}
else
{
uint8_t v___x_1148_; 
v___x_1148_ = 0;
v___y_1106_ = v___y_1141_;
v___y_1107_ = v___x_1148_;
goto v___jp_1105_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeaderCore___boxed(lean_object* v_startPos_1154_, lean_object* v_imports_1155_, lean_object* v_isModule_1156_, lean_object* v_opts_1157_, lean_object* v_messages_1158_, lean_object* v_inputCtx_1159_, lean_object* v_trustLevel_1160_, lean_object* v_plugins_1161_, lean_object* v_leakEnv_1162_, lean_object* v_mainModule_1163_, lean_object* v_package_x3f_1164_, lean_object* v_arts_1165_, lean_object* v_headerStx_x3f_1166_, lean_object* v_origHeaderStx_x3f_1167_, lean_object* v_a_1168_){
_start:
{
uint8_t v_isModule_boxed_1169_; uint32_t v_trustLevel_boxed_1170_; uint8_t v_leakEnv_boxed_1171_; lean_object* v_res_1172_; 
v_isModule_boxed_1169_ = lean_unbox(v_isModule_1156_);
v_trustLevel_boxed_1170_ = lean_unbox_uint32(v_trustLevel_1160_);
lean_dec(v_trustLevel_1160_);
v_leakEnv_boxed_1171_ = lean_unbox(v_leakEnv_1162_);
v_res_1172_ = l_Lean_Elab_processHeaderCore(v_startPos_1154_, v_imports_1155_, v_isModule_boxed_1169_, v_opts_1157_, v_messages_1158_, v_inputCtx_1159_, v_trustLevel_boxed_1170_, v_plugins_1161_, v_leakEnv_boxed_1171_, v_mainModule_1163_, v_package_x3f_1164_, v_arts_1165_, v_headerStx_x3f_1166_, v_origHeaderStx_x3f_1167_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeader(lean_object* v_header_1173_, lean_object* v_opts_1174_, lean_object* v_messages_1175_, lean_object* v_inputCtx_1176_, uint32_t v_trustLevel_1177_, lean_object* v_plugins_1178_, uint8_t v_leakEnv_1179_, lean_object* v_mainModule_1180_){
_start:
{
lean_object* v___x_1182_; uint8_t v___x_1183_; lean_object* v___x_1184_; uint8_t v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1182_ = l_Lean_Elab_HeaderSyntax_startPos(v_header_1173_);
v___x_1183_ = 1;
lean_inc(v_header_1173_);
v___x_1184_ = l_Lean_Elab_HeaderSyntax_imports(v_header_1173_, v___x_1183_);
v___x_1185_ = l_Lean_Elab_HeaderSyntax_isModule(v_header_1173_);
v___x_1186_ = lean_box(0);
v___x_1187_ = lean_box(1);
v___x_1188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1188_, 0, v_header_1173_);
v___x_1189_ = l_Lean_Elab_processHeaderCore(v___x_1182_, v___x_1184_, v___x_1185_, v_opts_1174_, v_messages_1175_, v_inputCtx_1176_, v_trustLevel_1177_, v_plugins_1178_, v_leakEnv_1179_, v_mainModule_1180_, v___x_1186_, v___x_1187_, v___x_1188_, v___x_1186_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_processHeader___boxed(lean_object* v_header_1190_, lean_object* v_opts_1191_, lean_object* v_messages_1192_, lean_object* v_inputCtx_1193_, lean_object* v_trustLevel_1194_, lean_object* v_plugins_1195_, lean_object* v_leakEnv_1196_, lean_object* v_mainModule_1197_, lean_object* v_a_1198_){
_start:
{
uint32_t v_trustLevel_boxed_1199_; uint8_t v_leakEnv_boxed_1200_; lean_object* v_res_1201_; 
v_trustLevel_boxed_1199_ = lean_unbox_uint32(v_trustLevel_1194_);
lean_dec(v_trustLevel_1194_);
v_leakEnv_boxed_1200_ = lean_unbox(v_leakEnv_1196_);
v_res_1201_ = l_Lean_Elab_processHeader(v_header_1190_, v_opts_1191_, v_messages_1192_, v_inputCtx_1193_, v_trustLevel_boxed_1199_, v_plugins_1195_, v_leakEnv_boxed_1200_, v_mainModule_1197_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_parseImports(lean_object* v_input_1203_, lean_object* v_fileName_1204_){
_start:
{
lean_object* v___y_1207_; 
if (!lean_is_scalar(v_fileName_1204_))
{
lean_object* v_val_1254_; 
v_val_1254_ = lean_ctor_get(v_fileName_1204_, 0);
lean_inc(v_val_1254_);
lean_dec_ref_known(v_fileName_1204_, 1);
v___y_1207_ = v_val_1254_;
goto v___jp_1206_;
}
else
{
lean_object* v___x_1253_; 
v___x_1253_ = ((lean_object*)(l_Lean_Elab_parseImports___closed__0));
v___y_1207_ = v___x_1253_;
goto v___jp_1206_;
}
v___jp_1206_:
{
uint8_t v___x_1208_; lean_object* v___x_1209_; lean_object* v_inputCtx_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1208_ = 1;
v___x_1209_ = lean_string_utf8_byte_size(v_input_1203_);
v_inputCtx_1210_ = l_Lean_Parser_mkInputContext___redArg(v_input_1203_, v___y_1207_, v___x_1208_, v___x_1209_);
v___x_1211_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_inputCtx_1210_);
v___x_1212_ = l_Lean_Parser_parseHeader(v_inputCtx_1210_, v___x_1211_);
if (lean_ptr_tag(v___x_1212_) == 0)
{
lean_object* v_a_1213_; lean_object* v___x_1215_; uint8_t v_isShared_1216_; uint8_t v_isSharedCheck_1244_; 
v_a_1213_ = lean_ctor_get(v___x_1212_, 0);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1212_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1215_ = v___x_1212_;
v_isShared_1216_ = v_isSharedCheck_1244_;
goto v_resetjp_1214_;
}
else
{
lean_inc(v_a_1213_);
lean_dec(v___x_1212_);
v___x_1215_ = lean_box(0);
v_isShared_1216_ = v_isSharedCheck_1244_;
goto v_resetjp_1214_;
}
v_resetjp_1214_:
{
lean_object* v_snd_1217_; lean_object* v_fst_1218_; lean_object* v_fst_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1242_; 
v_snd_1217_ = lean_ctor_get(v_a_1213_, 1);
lean_inc(v_snd_1217_);
v_fst_1218_ = lean_ctor_get(v_snd_1217_, 0);
lean_inc(v_fst_1218_);
v_fst_1219_ = lean_ctor_get(v_a_1213_, 0);
v_isSharedCheck_1242_ = !lean_is_exclusive(v_a_1213_);
if (v_isSharedCheck_1242_ == 0)
{
lean_object* v_unused_1243_; 
v_unused_1243_ = lean_ctor_get(v_a_1213_, 1);
lean_dec(v_unused_1243_);
v___x_1221_ = v_a_1213_;
v_isShared_1222_ = v_isSharedCheck_1242_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_fst_1219_);
lean_dec(v_a_1213_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1242_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v_snd_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1240_; 
v_snd_1223_ = lean_ctor_get(v_snd_1217_, 1);
v_isSharedCheck_1240_ = !lean_is_exclusive(v_snd_1217_);
if (v_isSharedCheck_1240_ == 0)
{
lean_object* v_unused_1241_; 
v_unused_1241_ = lean_ctor_get(v_snd_1217_, 0);
lean_dec(v_unused_1241_);
v___x_1225_ = v_snd_1217_;
v_isShared_1226_ = v_isSharedCheck_1240_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_snd_1223_);
lean_dec(v_snd_1217_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1240_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v_fileMap_1227_; lean_object* v_pos_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1232_; 
v_fileMap_1227_ = lean_ctor_get(v_inputCtx_1210_, 2);
lean_inc_ref(v_fileMap_1227_);
lean_dec_ref(v_inputCtx_1210_);
v_pos_1228_ = lean_ctor_get(v_fst_1218_, 0);
lean_inc(v_pos_1228_);
lean_dec(v_fst_1218_);
v___x_1229_ = l_Lean_Elab_HeaderSyntax_imports(v_fst_1219_, v___x_1208_);
v___x_1230_ = l_Lean_FileMap_toPosition(v_fileMap_1227_, v_pos_1228_);
lean_dec(v_pos_1228_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 0, v___x_1230_);
v___x_1232_ = v___x_1225_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v___x_1230_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_snd_1223_);
v___x_1232_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1234_; 
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 1, v___x_1232_);
lean_ctor_set(v___x_1221_, 0, v___x_1229_);
v___x_1234_ = v___x_1221_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v___x_1229_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v___x_1232_);
v___x_1234_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
lean_object* v___x_1236_; 
if (v_isShared_1216_ == 0)
{
lean_ctor_set(v___x_1215_, 0, v___x_1234_);
v___x_1236_ = v___x_1215_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v___x_1234_);
v___x_1236_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
return v___x_1236_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1252_; 
lean_dec_ref(v_inputCtx_1210_);
v_a_1245_ = lean_ctor_get(v___x_1212_, 0);
v_isSharedCheck_1252_ = !lean_is_exclusive(v___x_1212_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1247_ = v___x_1212_;
v_isShared_1248_ = v_isSharedCheck_1252_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_a_1245_);
lean_dec(v___x_1212_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1252_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v___x_1250_; 
if (v_isShared_1248_ == 0)
{
v___x_1250_ = v___x_1247_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_a_1245_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
return v___x_1250_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_parseImports___boxed(lean_object* v_input_1255_, lean_object* v_fileName_1256_, lean_object* v_a_1257_){
_start:
{
lean_object* v_res_1258_; 
v_res_1258_ = l_Lean_Elab_parseImports(v_input_1255_, v_fileName_1256_);
return v_res_1258_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0(lean_object* v_s_1259_){
_start:
{
lean_object* v___x_1261_; lean_object* v_putStr_1262_; lean_object* v___x_1263_; 
v___x_1261_ = lean_get_stdout();
v_putStr_1262_ = lean_ctor_get(v___x_1261_, 4);
lean_inc_ref(v_putStr_1262_);
lean_dec_ref(v___x_1261_);
v___x_1263_ = lean_apply_2(v_putStr_1262_, v_s_1259_, lean_box(0));
return v___x_1263_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0___boxed(lean_object* v_s_1264_, lean_object* v_a_1265_){
_start:
{
lean_object* v_res_1266_; 
v_res_1266_ = l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0(v_s_1264_);
return v_res_1266_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_Elab_printImports_spec__0(lean_object* v_s_1267_){
_start:
{
uint32_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1269_ = 10;
v___x_1270_ = lean_string_push(v_s_1267_, v___x_1269_);
v___x_1271_ = l_IO_print___at___00IO_println___at___00Lean_Elab_printImports_spec__0_spec__0(v___x_1270_);
return v___x_1271_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_Elab_printImports_spec__0___boxed(lean_object* v_s_1272_, lean_object* v_a_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l_IO_println___at___00Lean_Elab_printImports_spec__0(v_s_1272_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1(lean_object* v_as_1275_, size_t v_sz_1276_, size_t v_i_1277_, lean_object* v_b_1278_){
_start:
{
uint8_t v___x_1280_; 
v___x_1280_ = lean_usize_dec_lt(v_i_1277_, v_sz_1276_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; 
v___x_1281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1281_, 0, v_b_1278_);
return v___x_1281_;
}
else
{
lean_object* v_a_1282_; lean_object* v_module_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; 
v_a_1282_ = lean_array_uget_borrowed(v_as_1275_, v_i_1277_);
v_module_1283_ = lean_ctor_get(v_a_1282_, 0);
v___x_1284_ = lean_box(0);
lean_inc(v_module_1283_);
v___x_1285_ = l_Lean_findOLean(v_module_1283_);
if (lean_ptr_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; lean_object* v___x_1287_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_a_1286_);
lean_dec_ref_known(v___x_1285_, 1);
v___x_1287_ = l_IO_println___at___00Lean_Elab_printImports_spec__0(v_a_1286_);
if (lean_ptr_tag(v___x_1287_) == 0)
{
size_t v___x_1288_; size_t v___x_1289_; 
lean_dec_ref_known(v___x_1287_, 1);
v___x_1288_ = ((size_t)1ULL);
v___x_1289_ = lean_usize_add(v_i_1277_, v___x_1288_);
v_i_1277_ = v___x_1289_;
v_b_1278_ = v___x_1284_;
goto _start;
}
else
{
return v___x_1287_;
}
}
else
{
lean_object* v_a_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1298_; 
v_a_1291_ = lean_ctor_get(v___x_1285_, 0);
v_isSharedCheck_1298_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1298_ == 0)
{
v___x_1293_ = v___x_1285_;
v_isShared_1294_ = v_isSharedCheck_1298_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_a_1291_);
lean_dec(v___x_1285_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1298_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v___x_1296_; 
if (v_isShared_1294_ == 0)
{
v___x_1296_ = v___x_1293_;
goto v_reusejp_1295_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v_a_1291_);
v___x_1296_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1295_;
}
v_reusejp_1295_:
{
return v___x_1296_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1___boxed(lean_object* v_as_1299_, lean_object* v_sz_1300_, lean_object* v_i_1301_, lean_object* v_b_1302_, lean_object* v___y_1303_){
_start:
{
size_t v_sz_boxed_1304_; size_t v_i_boxed_1305_; lean_object* v_res_1306_; 
v_sz_boxed_1304_ = lean_unbox_usize(v_sz_1300_);
lean_dec(v_sz_1300_);
v_i_boxed_1305_ = lean_unbox_usize(v_i_1301_);
lean_dec(v_i_1301_);
v_res_1306_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1(v_as_1299_, v_sz_boxed_1304_, v_i_boxed_1305_, v_b_1302_);
lean_dec_ref(v_as_1299_);
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_printImports(lean_object* v_input_1307_, lean_object* v_fileName_1308_){
_start:
{
lean_object* v___x_1310_; 
v___x_1310_ = l_Lean_Elab_parseImports(v_input_1307_, v_fileName_1308_);
if (lean_ptr_tag(v___x_1310_) == 0)
{
lean_object* v_a_1311_; lean_object* v_fst_1312_; lean_object* v___x_1313_; size_t v_sz_1314_; size_t v___x_1315_; lean_object* v___x_1316_; 
v_a_1311_ = lean_ctor_get(v___x_1310_, 0);
lean_inc(v_a_1311_);
lean_dec_ref_known(v___x_1310_, 1);
v_fst_1312_ = lean_ctor_get(v_a_1311_, 0);
lean_inc(v_fst_1312_);
lean_dec(v_a_1311_);
v___x_1313_ = lean_box(0);
v_sz_1314_ = lean_array_size(v_fst_1312_);
v___x_1315_ = ((size_t)0ULL);
v___x_1316_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImports_spec__1(v_fst_1312_, v_sz_1314_, v___x_1315_, v___x_1313_);
lean_dec(v_fst_1312_);
if (lean_ptr_tag(v___x_1316_) == 0)
{
lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1323_; 
v_isSharedCheck_1323_ = !lean_is_exclusive(v___x_1316_);
if (v_isSharedCheck_1323_ == 0)
{
lean_object* v_unused_1324_; 
v_unused_1324_ = lean_ctor_get(v___x_1316_, 0);
lean_dec(v_unused_1324_);
v___x_1318_ = v___x_1316_;
v_isShared_1319_ = v_isSharedCheck_1323_;
goto v_resetjp_1317_;
}
else
{
lean_dec(v___x_1316_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1323_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___x_1321_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 0, v___x_1313_);
v___x_1321_ = v___x_1318_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v___x_1313_);
v___x_1321_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
return v___x_1321_;
}
}
}
else
{
return v___x_1316_;
}
}
else
{
lean_object* v_a_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1332_; 
v_a_1325_ = lean_ctor_get(v___x_1310_, 0);
v_isSharedCheck_1332_ = !lean_is_exclusive(v___x_1310_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1327_ = v___x_1310_;
v_isShared_1328_ = v_isSharedCheck_1332_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_a_1325_);
lean_dec(v___x_1310_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1332_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v___x_1330_; 
if (v_isShared_1328_ == 0)
{
v___x_1330_ = v___x_1327_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_a_1325_);
v___x_1330_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
return v___x_1330_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_printImports___boxed(lean_object* v_input_1333_, lean_object* v_fileName_1334_, lean_object* v_a_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Lean_Elab_printImports(v_input_1333_, v_fileName_1334_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0(lean_object* v_a_1337_, lean_object* v_as_1338_, size_t v_sz_1339_, size_t v_i_1340_, lean_object* v_b_1341_){
_start:
{
uint8_t v___x_1343_; 
v___x_1343_ = lean_usize_dec_lt(v_i_1340_, v_sz_1339_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; 
lean_dec(v_a_1337_);
v___x_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1344_, 0, v_b_1341_);
return v___x_1344_;
}
else
{
lean_object* v_a_1345_; lean_object* v_module_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v_a_1345_ = lean_array_uget_borrowed(v_as_1338_, v_i_1340_);
v_module_1346_ = lean_ctor_get(v_a_1345_, 0);
v___x_1347_ = lean_box(0);
lean_inc(v_module_1346_);
lean_inc(v_a_1337_);
v___x_1348_ = l_Lean_findLean(v_a_1337_, v_module_1346_);
if (lean_ptr_tag(v___x_1348_) == 0)
{
lean_object* v_a_1349_; lean_object* v___x_1350_; 
v_a_1349_ = lean_ctor_get(v___x_1348_, 0);
lean_inc(v_a_1349_);
lean_dec_ref_known(v___x_1348_, 1);
v___x_1350_ = l_IO_println___at___00Lean_Elab_printImports_spec__0(v_a_1349_);
if (lean_ptr_tag(v___x_1350_) == 0)
{
size_t v___x_1351_; size_t v___x_1352_; 
lean_dec_ref_known(v___x_1350_, 1);
v___x_1351_ = ((size_t)1ULL);
v___x_1352_ = lean_usize_add(v_i_1340_, v___x_1351_);
v_i_1340_ = v___x_1352_;
v_b_1341_ = v___x_1347_;
goto _start;
}
else
{
lean_dec(v_a_1337_);
return v___x_1350_;
}
}
else
{
lean_object* v_a_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1361_; 
lean_dec(v_a_1337_);
v_a_1354_ = lean_ctor_get(v___x_1348_, 0);
v_isSharedCheck_1361_ = !lean_is_exclusive(v___x_1348_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1356_ = v___x_1348_;
v_isShared_1357_ = v_isSharedCheck_1361_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_a_1354_);
lean_dec(v___x_1348_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1361_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v___x_1359_; 
if (v_isShared_1357_ == 0)
{
v___x_1359_ = v___x_1356_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_a_1354_);
v___x_1359_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
return v___x_1359_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0___boxed(lean_object* v_a_1362_, lean_object* v_as_1363_, lean_object* v_sz_1364_, lean_object* v_i_1365_, lean_object* v_b_1366_, lean_object* v___y_1367_){
_start:
{
size_t v_sz_boxed_1368_; size_t v_i_boxed_1369_; lean_object* v_res_1370_; 
v_sz_boxed_1368_ = lean_unbox_usize(v_sz_1364_);
lean_dec(v_sz_1364_);
v_i_boxed_1369_ = lean_unbox_usize(v_i_1365_);
lean_dec(v_i_1365_);
v_res_1370_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0(v_a_1362_, v_as_1363_, v_sz_boxed_1368_, v_i_boxed_1369_, v_b_1366_);
lean_dec_ref(v_as_1363_);
return v_res_1370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_printImportSrcs(lean_object* v_input_1371_, lean_object* v_fileName_1372_){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = l_Lean_getSrcSearchPath();
if (lean_ptr_tag(v___x_1374_) == 0)
{
lean_object* v_a_1375_; lean_object* v___x_1376_; 
v_a_1375_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_a_1375_);
lean_dec_ref_known(v___x_1374_, 1);
v___x_1376_ = l_Lean_Elab_parseImports(v_input_1371_, v_fileName_1372_);
if (lean_ptr_tag(v___x_1376_) == 0)
{
lean_object* v_a_1377_; lean_object* v_fst_1378_; lean_object* v___x_1379_; size_t v_sz_1380_; size_t v___x_1381_; lean_object* v___x_1382_; 
v_a_1377_ = lean_ctor_get(v___x_1376_, 0);
lean_inc(v_a_1377_);
lean_dec_ref_known(v___x_1376_, 1);
v_fst_1378_ = lean_ctor_get(v_a_1377_, 0);
lean_inc(v_fst_1378_);
lean_dec(v_a_1377_);
v___x_1379_ = lean_box(0);
v_sz_1380_ = lean_array_size(v_fst_1378_);
v___x_1381_ = ((size_t)0ULL);
v___x_1382_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_printImportSrcs_spec__0(v_a_1375_, v_fst_1378_, v_sz_1380_, v___x_1381_, v___x_1379_);
lean_dec(v_fst_1378_);
if (lean_ptr_tag(v___x_1382_) == 0)
{
lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1389_; 
v_isSharedCheck_1389_ = !lean_is_exclusive(v___x_1382_);
if (v_isSharedCheck_1389_ == 0)
{
lean_object* v_unused_1390_; 
v_unused_1390_ = lean_ctor_get(v___x_1382_, 0);
lean_dec(v_unused_1390_);
v___x_1384_ = v___x_1382_;
v_isShared_1385_ = v_isSharedCheck_1389_;
goto v_resetjp_1383_;
}
else
{
lean_dec(v___x_1382_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1389_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v___x_1387_; 
if (v_isShared_1385_ == 0)
{
lean_ctor_set(v___x_1384_, 0, v___x_1379_);
v___x_1387_ = v___x_1384_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v___x_1379_);
v___x_1387_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
return v___x_1387_;
}
}
}
else
{
return v___x_1382_;
}
}
else
{
lean_object* v_a_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1398_; 
lean_dec(v_a_1375_);
v_a_1391_ = lean_ctor_get(v___x_1376_, 0);
v_isSharedCheck_1398_ = !lean_is_exclusive(v___x_1376_);
if (v_isSharedCheck_1398_ == 0)
{
v___x_1393_ = v___x_1376_;
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_a_1391_);
lean_dec(v___x_1376_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1396_; 
if (v_isShared_1394_ == 0)
{
v___x_1396_ = v___x_1393_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_a_1391_);
v___x_1396_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
return v___x_1396_;
}
}
}
}
else
{
lean_object* v_a_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1406_; 
lean_dec(v_fileName_1372_);
lean_dec_ref(v_input_1371_);
v_a_1399_ = lean_ctor_get(v___x_1374_, 0);
v_isSharedCheck_1406_ = !lean_is_exclusive(v___x_1374_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1401_ = v___x_1374_;
v_isShared_1402_ = v_isSharedCheck_1406_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_a_1399_);
lean_dec(v___x_1374_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1406_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1404_; 
if (v_isShared_1402_ == 0)
{
v___x_1404_ = v___x_1401_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_a_1399_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
return v___x_1404_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_printImportSrcs___boxed(lean_object* v_input_1407_, lean_object* v_fileName_1408_, lean_object* v_a_1409_){
_start:
{
lean_object* v_res_1410_; 
v_res_1410_ = l_Lean_Elab_printImportSrcs(v_input_1407_, v_fileName_1408_);
return v_res_1410_;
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
