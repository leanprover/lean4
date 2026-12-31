// Lean compiler output
// Module: Std.Time.Zoned.Database.TZdb
// Imports: public import Std.Time.Zoned.Database.Basic import Init.Data.String.TakeDrop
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
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_getenv(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_io_realpath(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_System_FilePath_components(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_FS_readBinFile(lean_object*);
lean_object* l_Std_Time_TimeZone_TZif_parse(lean_object*);
struct lean_results_1 l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Std_Time_TimeZone_convertTZif(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
static const lean_closure_object l_Std_Time_Database_TZdb_parseTZif___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_TimeZone_TZif_parse, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Database_TZdb_parseTZif___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_parseTZif___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_parseTZif(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_parseTZif___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "unable to locate "};
static const lean_object* l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__0_value;
static const lean_string_object l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = " in the local timezone database at '"};
static const lean_object* l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__1 = (const lean_object*)&l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__1_value;
static const lean_string_object l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__2 = (const lean_object*)&l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_parseTZIfFromDisk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_parseTZIfFromDisk___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Std_Time_Database_TZdb_idFromPath_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "zoneinfo"};
static const lean_object* l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__0 = (const lean_object*)&l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__0_value;
static const lean_array_object l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__1 = (const lean_object*)&l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__2 = (const lean_object*)&l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Std_Time_Database_TZdb_idFromPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Std_Time_Database_TZdb_idFromPath___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_idFromPath___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_idFromPath(lean_object*);
static const lean_string_object l_Std_Time_Database_TZdb_localRules___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "cannot read the id of the path."};
static const lean_object* l_Std_Time_Database_TZdb_localRules___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_localRules___closed__0_value;
static lean_once_cell_t l_Std_Time_Database_TZdb_localRules___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_Database_TZdb_localRules___closed__1;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_localRules(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_localRules___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_readRulesFromDisk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_readRulesFromDisk___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_filePath_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_filePath_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_zoneId_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_zoneId_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Std.Time.Database.TZdb.TZSpec.filePath"};
static const lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__0_value)}};
static const lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__1 = (const lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__1_value;
static const lean_ctor_object l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__2 = (const lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__2_value;
static lean_once_cell_t l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3;
static lean_once_cell_t l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4;
static const lean_string_object l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Time.Database.TZdb.TZSpec.zoneId"};
static const lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__5 = (const lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__5_value;
static const lean_ctor_object l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__5_value)}};
static const lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__6 = (const lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__6_value;
static const lean_ctor_object l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__7 = (const lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_Database_TZdb_instReprTZSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Database_TZdb_instReprTZSpec_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Database_TZdb_instReprTZSpec___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_Database_TZdb_instReprTZSpec = (const lean_object*)&l_Std_Time_Database_TZdb_instReprTZSpec___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_Database_TZdb_instBEqTZSpec_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_instBEqTZSpec_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_Database_TZdb_instBEqTZSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Database_TZdb_instBEqTZSpec_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Database_TZdb_instBEqTZSpec___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_instBEqTZSpec___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_Database_TZdb_instBEqTZSpec = (const lean_object*)&l_Std_Time_Database_TZdb_instBEqTZSpec___closed__0_value;
static const lean_string_object l_Std_Time_Database_TZdb_parseTZValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Std_Time_Database_TZdb_parseTZValue___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_parseTZValue___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_parseTZValue(lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_findInPaths(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_findInPaths___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_Database_TZdb_resolveLocalPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "TZ"};
static const lean_object* l_Std_Time_Database_TZdb_resolveLocalPath___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_resolveLocalPath___closed__0_value;
static const lean_string_object l_Std_Time_Database_TZdb_resolveLocalPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "/etc/localtime"};
static const lean_object* l_Std_Time_Database_TZdb_resolveLocalPath___closed__1 = (const lean_object*)&l_Std_Time_Database_TZdb_resolveLocalPath___closed__1_value;
static const lean_string_object l_Std_Time_Database_TZdb_resolveLocalPath___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "TZ='"};
static const lean_object* l_Std_Time_Database_TZdb_resolveLocalPath___closed__2 = (const lean_object*)&l_Std_Time_Database_TZdb_resolveLocalPath___closed__2_value;
static const lean_string_object l_Std_Time_Database_TZdb_resolveLocalPath___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "': path '"};
static const lean_object* l_Std_Time_Database_TZdb_resolveLocalPath___closed__3 = (const lean_object*)&l_Std_Time_Database_TZdb_resolveLocalPath___closed__3_value;
static const lean_string_object l_Std_Time_Database_TZdb_resolveLocalPath___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "' not found in any zoneinfo directory"};
static const lean_object* l_Std_Time_Database_TZdb_resolveLocalPath___closed__4 = (const lean_object*)&l_Std_Time_Database_TZdb_resolveLocalPath___closed__4_value;
static const lean_string_object l_Std_Time_Database_TZdb_resolveLocalPath___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "': timezone not found in any zoneinfo directory"};
static const lean_object* l_Std_Time_Database_TZdb_resolveLocalPath___closed__5 = (const lean_object*)&l_Std_Time_Database_TZdb_resolveLocalPath___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_resolveLocalPath(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_resolveLocalPath___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Time_Database_TZdb_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "/usr/share/zoneinfo"};
static const lean_object* l_Std_Time_Database_TZdb_default___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_default___closed__0_value;
static const lean_string_object l_Std_Time_Database_TZdb_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "/share/zoneinfo"};
static const lean_object* l_Std_Time_Database_TZdb_default___closed__1 = (const lean_object*)&l_Std_Time_Database_TZdb_default___closed__1_value;
static const lean_string_object l_Std_Time_Database_TZdb_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "/etc/zoneinfo"};
static const lean_object* l_Std_Time_Database_TZdb_default___closed__2 = (const lean_object*)&l_Std_Time_Database_TZdb_default___closed__2_value;
static const lean_string_object l_Std_Time_Database_TZdb_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "/usr/share/lib/zoneinfo"};
static const lean_object* l_Std_Time_Database_TZdb_default___closed__3 = (const lean_object*)&l_Std_Time_Database_TZdb_default___closed__3_value;
static const lean_array_object l_Std_Time_Database_TZdb_default___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l_Std_Time_Database_TZdb_default___closed__0_value),((lean_object*)&l_Std_Time_Database_TZdb_default___closed__1_value),((lean_object*)&l_Std_Time_Database_TZdb_default___closed__2_value),((lean_object*)&l_Std_Time_Database_TZdb_default___closed__3_value)}};
static const lean_object* l_Std_Time_Database_TZdb_default___closed__4 = (const lean_object*)&l_Std_Time_Database_TZdb_default___closed__4_value;
LEAN_EXPORT const lean_object* l_Std_Time_Database_TZdb_default = (const lean_object*)&l_Std_Time_Database_TZdb_default___closed__4_value;
static const lean_string_object l_Std_Time_Database_TZdb_resolveZonesPaths___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "TZDIR"};
static const lean_object* l_Std_Time_Database_TZdb_resolveZonesPaths___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_resolveZonesPaths___closed__0_value;
static const lean_string_object l_Std_Time_Database_TZdb_resolveZonesPaths___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Time_Database_TZdb_resolveZonesPaths___closed__1 = (const lean_object*)&l_Std_Time_Database_TZdb_resolveZonesPaths___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_resolveZonesPaths(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_resolveZonesPaths___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_getLocalZoneRules(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_getLocalZoneRules___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_Database_TZdb_getZoneRules___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "cannot find "};
static const lean_object* l_Std_Time_Database_TZdb_getZoneRules___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_getZoneRules___closed__0_value;
static const lean_string_object l_Std_Time_Database_TZdb_getZoneRules___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = " in the local timezone database"};
static const lean_object* l_Std_Time_Database_TZdb_getZoneRules___closed__1 = (const lean_object*)&l_Std_Time_Database_TZdb_getZoneRules___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_getZoneRules(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_getZoneRules___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_Database_TZdb_inst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Database_TZdb_getZoneRules___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Database_TZdb_inst___closed__0 = (const lean_object*)&l_Std_Time_Database_TZdb_inst___closed__0_value;
static const lean_closure_object l_Std_Time_Database_TZdb_inst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Database_TZdb_getLocalZoneRules___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Database_TZdb_inst___closed__1 = (const lean_object*)&l_Std_Time_Database_TZdb_inst___closed__1_value;
static const lean_ctor_object l_Std_Time_Database_TZdb_inst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Time_Database_TZdb_inst___closed__0_value),((lean_object*)&l_Std_Time_Database_TZdb_inst___closed__1_value)}};
static const lean_object* l_Std_Time_Database_TZdb_inst___closed__2 = (const lean_object*)&l_Std_Time_Database_TZdb_inst___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Time_Database_TZdb_inst = (const lean_object*)&l_Std_Time_Database_TZdb_inst___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_parseTZif(lean_object* v_bin_2_, lean_object* v_id_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___y_5_; uint8_t v___y_6_; 
v___x_4_ = ((lean_object*)(l_Std_Time_Database_TZdb_parseTZif___closed__0));
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___x_4_, v_bin_2_);
v___y_5_ = _res.v0;
v___y_6_ = _res.v1;
}
if (v___y_6_ == 0)
{
uint8_t v_tag_7_; 
lean_dec_ref(v_id_3_);
v_tag_7_ = 0;
struct lean_results_1 _res = {v___y_5_, v_tag_7_};
return _res;
}
else
{
return l_Std_Time_TimeZone_convertTZif(v___y_5_, v_id_3_);
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_parseTZif___boxed(lean_object* v_bin_10_, lean_object* v_id_11_){
_start:
{
lean_object* v_res_12_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_parseTZif(v_bin_10_, v_id_11_);
v_res_12_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_12_, 0, _res.v0);
}
return v_res_12_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___redArg(lean_object* v_e_13_){
_start:
{
if (lean_ptr_tag(v_e_13_) == 0)
{
lean_object* v_a_15_; lean_object* v___x_16_; uint8_t v_tag_17_; 
v_a_15_ = lean_ctor_get(v_e_13_, 0);
lean_inc(v_a_15_);
lean_dec_ref_known(v_e_13_, 1);
v___x_16_ = lean_mk_io_user_error(v_a_15_);
v_tag_17_ = 1;
struct lean_results_1 _res = {v___x_16_, v_tag_17_};
return _res;
}
else
{
lean_object* v_a_18_; uint8_t v_tag_19_; 
v_a_18_ = lean_ctor_get(v_e_13_, 0);
lean_inc(v_a_18_);
lean_dec_ref_known(v_e_13_, 1);
v_tag_19_ = 0;
struct lean_results_1 _res = {v_a_18_, v_tag_19_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___redArg___boxed(lean_object* v_e_20_, lean_object* v_a_21_){
_start:
{
lean_object* v_res_22_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___redArg(v_e_20_);
v_res_22_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_22_, 0, _res.v0);
}
return v_res_22_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0(lean_object* v_00_u03b1_23_, lean_object* v_e_24_){
_start:
{
return l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___redArg(v_e_24_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___boxed(lean_object* v_00_u03b1_28_, lean_object* v_e_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0(v_00_u03b1_28_, v_e_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_parseTZIfFromDisk(lean_object* v_path_35_, lean_object* v_id_36_){
_start:
{
lean_object* v___y_38_; uint8_t v___y_39_; 
{
struct lean_results_1 _res = l_IO_FS_readBinFile(v_path_35_);
v___y_38_ = _res.v0;
v___y_39_ = _res.v1;
}
if (v___y_39_ == 0)
{
lean_object* v___x_40_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_parseTZif(v___y_38_, v_id_36_);
v___x_40_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_40_, 0, _res.v0);
}
return l_IO_ofExcept___at___00Std_Time_Database_TZdb_parseTZIfFromDisk_spec__0___redArg(v___x_40_);
}
else
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v_tag_51_; 
lean_dec(v___y_38_);
v___x_43_ = ((lean_object*)(l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__0));
v___x_44_ = lean_string_append(v___x_43_, v_id_36_);
lean_dec_ref(v_id_36_);
v___x_45_ = ((lean_object*)(l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__1));
v___x_46_ = lean_string_append(v___x_44_, v___x_45_);
v___x_47_ = lean_string_append(v___x_46_, v_path_35_);
v___x_48_ = ((lean_object*)(l_Std_Time_Database_TZdb_parseTZIfFromDisk___closed__2));
v___x_49_ = lean_string_append(v___x_47_, v___x_48_);
v___x_50_ = lean_mk_io_user_error(v___x_49_);
v_tag_51_ = 1;
struct lean_results_1 _res = {v___x_50_, v_tag_51_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_parseTZIfFromDisk___boxed(lean_object* v_path_52_, lean_object* v_id_53_, lean_object* v_a_54_){
_start:
{
lean_object* v_res_55_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_parseTZIfFromDisk(v_path_52_, v_id_53_);
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
lean_dec_ref(v_path_52_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Std_Time_Database_TZdb_idFromPath_spec__0(lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
if (!lean_is_scalar(v_a_56_))
{
lean_object* v_head_59_; lean_object* v_tail_60_; lean_object* v___x_62_; uint8_t v_isShared_63_; uint8_t v_isSharedCheck_76_; 
v_head_59_ = lean_ctor_get(v_a_56_, 0);
v_tail_60_ = lean_ctor_get(v_a_56_, 1);
v_isSharedCheck_76_ = !lean_is_exclusive(v_a_56_);
if (v_isSharedCheck_76_ == 0)
{
v___x_62_ = v_a_56_;
v_isShared_63_ = v_isSharedCheck_76_;
goto v_resetjp_61_;
}
else
{
lean_inc(v_tail_60_);
lean_inc(v_head_59_);
lean_dec(v_a_56_);
v___x_62_ = lean_box(0);
v_isShared_63_ = v_isSharedCheck_76_;
goto v_resetjp_61_;
}
v_resetjp_61_:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v_str_68_; lean_object* v_startInclusive_69_; lean_object* v_endExclusive_70_; lean_object* v___x_71_; lean_object* v___x_73_; 
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = lean_string_utf8_byte_size(v_head_59_);
v___x_66_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_66_, 0, v_head_59_);
lean_ctor_set(v___x_66_, 1, v___x_64_);
lean_ctor_set(v___x_66_, 2, v___x_65_);
v___x_67_ = l_String_Slice_trimAscii(v___x_66_);
v_str_68_ = lean_ctor_get(v___x_67_, 0);
lean_inc_ref(v_str_68_);
v_startInclusive_69_ = lean_ctor_get(v___x_67_, 1);
lean_inc(v_startInclusive_69_);
v_endExclusive_70_ = lean_ctor_get(v___x_67_, 2);
lean_inc(v_endExclusive_70_);
lean_dec_ref(v___x_67_);
v___x_71_ = lean_string_utf8_extract_fast(v_str_68_, v_startInclusive_69_, v_endExclusive_70_);
lean_dec(v_endExclusive_70_);
lean_dec(v_startInclusive_69_);
lean_dec_ref(v_str_68_);
if (v_isShared_63_ == 0)
{
lean_ctor_set(v___x_62_, 1, v_a_57_);
lean_ctor_set(v___x_62_, 0, v___x_71_);
v___x_73_ = v___x_62_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v___x_71_);
lean_ctor_set(v_reuseFailAlloc_75_, 1, v_a_57_);
v___x_73_ = v_reuseFailAlloc_75_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
v_a_56_ = v_tail_60_;
v_a_57_ = v___x_73_;
goto _start;
}
}
}
else
{
lean_object* v___x_58_; 
v___x_58_ = l_List_reverse___redArg(v_a_57_);
return v___x_58_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1(lean_object* v_x_82_, lean_object* v_x_83_){
_start:
{
if (!lean_is_scalar(v_x_83_))
{
lean_object* v_head_84_; lean_object* v_tail_85_; lean_object* v___x_86_; uint8_t v___x_87_; 
v_head_84_ = lean_ctor_get(v_x_83_, 0);
lean_inc(v_head_84_);
v_tail_85_ = lean_ctor_get(v_x_83_, 1);
lean_inc(v_tail_85_);
lean_dec_ref_known(v_x_83_, 2);
v___x_86_ = ((lean_object*)(l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__0));
v___x_87_ = lean_string_dec_eq(v_head_84_, v___x_86_);
if (v___x_87_ == 0)
{
if (!lean_is_scalar(v_x_82_))
{
lean_object* v_val_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_98_; 
v_val_89_ = lean_ctor_get(v_x_82_, 0);
v_isSharedCheck_98_ = !lean_is_exclusive(v_x_82_);
if (v_isSharedCheck_98_ == 0)
{
v___x_91_ = v_x_82_;
v_isShared_92_ = v_isSharedCheck_98_;
goto v_resetjp_90_;
}
else
{
lean_inc(v_val_89_);
lean_dec(v_x_82_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_98_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v___x_93_; lean_object* v___x_95_; 
v___x_93_ = lean_array_push(v_val_89_, v_head_84_);
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 0, v___x_93_);
v___x_95_ = v___x_91_;
goto v_reusejp_94_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v___x_93_);
v___x_95_ = v_reuseFailAlloc_97_;
goto v_reusejp_94_;
}
v_reusejp_94_:
{
v_x_82_ = v___x_95_;
v_x_83_ = v_tail_85_;
goto _start;
}
}
}
else
{
lean_dec(v_head_84_);
v_x_83_ = v_tail_85_;
goto _start;
}
}
else
{
lean_object* v___x_99_; 
lean_dec(v_head_84_);
lean_dec(v_x_82_);
v___x_99_ = ((lean_object*)(l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1___closed__2));
v_x_82_ = v___x_99_;
v_x_83_ = v_tail_85_;
goto _start;
}
}
else
{
return v_x_82_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_idFromPath(lean_object* v_path_102_){
_start:
{
lean_object* v___y_104_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v_components_112_; lean_object* v___x_113_; lean_object* v_afterZoneinfo_114_; 
v___x_110_ = l_System_FilePath_components(v_path_102_);
v___x_111_ = lean_box(0);
v_components_112_ = l_List_mapTR_loop___at___00Std_Time_Database_TZdb_idFromPath_spec__0(v___x_110_, v___x_111_);
v___x_113_ = lean_box(0);
lean_inc(v_components_112_);
v_afterZoneinfo_114_ = l_List_foldl___at___00Std_Time_Database_TZdb_idFromPath_spec__1(v___x_113_, v_components_112_);
if (!lean_is_scalar(v_afterZoneinfo_114_))
{
lean_object* v_val_119_; lean_object* v___x_120_; 
lean_dec(v_components_112_);
v_val_119_ = lean_ctor_get(v_afterZoneinfo_114_, 0);
lean_inc(v_val_119_);
lean_dec_ref_known(v_afterZoneinfo_114_, 1);
v___x_120_ = lean_array_to_list(v_val_119_);
v___y_104_ = v___x_120_;
goto v___jp_103_;
}
else
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_115_ = l_List_lengthTR___redArg(v_components_112_);
v___x_116_ = lean_unsigned_to_nat(2u);
v___x_117_ = lean_nat_sub(v___x_115_, v___x_116_);
lean_dec(v___x_115_);
v___x_118_ = l_List_drop___redArg(v___x_117_, v_components_112_);
lean_dec(v_components_112_);
v___y_104_ = v___x_118_;
goto v___jp_103_;
}
v___jp_103_:
{
uint8_t v___x_105_; 
v___x_105_ = l_List_isEmpty___redArg(v___y_104_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_106_ = ((lean_object*)(l_Std_Time_Database_TZdb_idFromPath___closed__0));
v___x_107_ = l_String_intercalate(v___x_106_, v___y_104_);
v___x_108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
return v___x_108_;
}
else
{
lean_object* v___x_109_; 
lean_dec(v___y_104_);
v___x_109_ = lean_box(0);
return v___x_109_;
}
}
}
}
static lean_object* _init_l_Std_Time_Database_TZdb_localRules___closed__1(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = ((lean_object*)(l_Std_Time_Database_TZdb_localRules___closed__0));
v___x_123_ = lean_mk_io_user_error(v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_localRules(lean_object* v_path_124_){
_start:
{
lean_object* v___x_126_; 
lean_inc_ref(v_path_124_);
v___x_126_ = lean_io_realpath(v_path_124_);
if (lean_ptr_tag(v___x_126_) == 0)
{
lean_object* v_a_127_; lean_object* v___x_128_; 
v_a_127_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_a_127_);
lean_dec_ref_known(v___x_126_, 1);
v___x_128_ = l_Std_Time_Database_TZdb_idFromPath(v_a_127_);
if (!lean_is_scalar(v___x_128_))
{
lean_object* v_val_131_; lean_object* v___y_132_; uint8_t v___y_133_; 
v_val_131_ = lean_ctor_get(v___x_128_, 0);
lean_inc(v_val_131_);
lean_dec_ref_known(v___x_128_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_parseTZIfFromDisk(v_path_124_, v_val_131_);
v___y_132_ = _res.v0;
v___y_133_ = _res.v1;
}
lean_dec_ref(v_path_124_);
struct lean_results_1 _res = {v___y_132_, v___y_133_};
return _res;
}
else
{
lean_object* v___x_129_; uint8_t v_tag_130_; 
lean_dec_ref(v_path_124_);
v___x_129_ = lean_obj_once(&l_Std_Time_Database_TZdb_localRules___closed__1, &l_Std_Time_Database_TZdb_localRules___closed__1_once, _init_l_Std_Time_Database_TZdb_localRules___closed__1);
v_tag_130_ = 1;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
else
{
lean_object* v_a_134_; uint8_t v_tag_135_; 
lean_dec_ref(v_path_124_);
v_a_134_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_a_134_);
lean_dec_ref_known(v___x_126_, 1);
v_tag_135_ = 1;
struct lean_results_1 _res = {v_a_134_, v_tag_135_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_localRules___boxed(lean_object* v_path_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_localRules(v_path_136_);
v_res_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_138_, 0, _res.v0);
}
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_readRulesFromDisk(lean_object* v_path_139_, lean_object* v_id_140_){
_start:
{
lean_object* v___x_142_; lean_object* v___y_143_; uint8_t v___y_144_; 
lean_inc_ref(v_id_140_);
v___x_142_ = l_System_FilePath_join(v_path_139_, v_id_140_);
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_parseTZIfFromDisk(v___x_142_, v_id_140_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
lean_dec_ref(v___x_142_);
struct lean_results_1 _res = {v___y_143_, v___y_144_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_readRulesFromDisk___boxed(lean_object* v_path_145_, lean_object* v_id_146_, lean_object* v_a_147_){
_start:
{
lean_object* v_res_148_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_readRulesFromDisk(v_path_145_, v_id_146_);
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorIdx___impl(lean_object* v_x_149_){
_start:
{
lean_object* v___x_150_; 
v___x_150_ = lean_obj_tag_nat(v_x_149_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorIdx___impl___boxed(lean_object* v_x_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l_Std_Time_Database_TZdb_TZSpec_ctorIdx___impl(v_x_151_);
lean_dec_ref(v_x_151_);
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorElim___redArg(lean_object* v_t_153_, lean_object* v_k_154_){
_start:
{
lean_object* v_p_155_; lean_object* v___x_156_; 
v_p_155_ = lean_ctor_get(v_t_153_, 0);
lean_inc_ref(v_p_155_);
lean_dec_ref(v_t_153_);
v___x_156_ = lean_apply_1(v_k_154_, v_p_155_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorElim(lean_object* v_motive_157_, lean_object* v_ctorIdx_158_, lean_object* v_t_159_, lean_object* v_h_160_, lean_object* v_k_161_){
_start:
{
lean_object* v___x_162_; 
v___x_162_ = l_Std_Time_Database_TZdb_TZSpec_ctorElim___redArg(v_t_159_, v_k_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_ctorElim___boxed(lean_object* v_motive_163_, lean_object* v_ctorIdx_164_, lean_object* v_t_165_, lean_object* v_h_166_, lean_object* v_k_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Std_Time_Database_TZdb_TZSpec_ctorElim(v_motive_163_, v_ctorIdx_164_, v_t_165_, v_h_166_, v_k_167_);
lean_dec(v_ctorIdx_164_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_filePath_elim___redArg(lean_object* v_t_169_, lean_object* v_filePath_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = l_Std_Time_Database_TZdb_TZSpec_ctorElim___redArg(v_t_169_, v_filePath_170_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_filePath_elim(lean_object* v_motive_172_, lean_object* v_t_173_, lean_object* v_h_174_, lean_object* v_filePath_175_){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Std_Time_Database_TZdb_TZSpec_ctorElim___redArg(v_t_173_, v_filePath_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_zoneId_elim___redArg(lean_object* v_t_177_, lean_object* v_zoneId_178_){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = l_Std_Time_Database_TZdb_TZSpec_ctorElim___redArg(v_t_177_, v_zoneId_178_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_TZSpec_zoneId_elim(lean_object* v_motive_180_, lean_object* v_t_181_, lean_object* v_h_182_, lean_object* v_zoneId_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = l_Std_Time_Database_TZdb_TZSpec_ctorElim___redArg(v_t_181_, v_zoneId_183_);
return v___x_184_;
}
}
static lean_object* _init_l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = lean_unsigned_to_nat(2u);
v___x_192_ = lean_nat_to_int(v___x_191_);
return v___x_192_;
}
}
static lean_object* _init_l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4(void){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_193_ = lean_unsigned_to_nat(1u);
v___x_194_ = lean_nat_to_int(v___x_193_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr(lean_object* v_x_201_, lean_object* v_prec_202_){
_start:
{
if (lean_ptr_tag(v_x_201_) == 0)
{
lean_object* v_p_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_223_; 
v_p_203_ = lean_ctor_get(v_x_201_, 0);
v_isSharedCheck_223_ = !lean_is_exclusive(v_x_201_);
if (v_isSharedCheck_223_ == 0)
{
v___x_205_ = v_x_201_;
v_isShared_206_ = v_isSharedCheck_223_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_p_203_);
lean_dec(v_x_201_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_223_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v___y_208_; lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_219_ = lean_unsigned_to_nat(1024u);
v___x_220_ = lean_nat_dec_le(v___x_219_, v_prec_202_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; 
v___x_221_ = lean_obj_once(&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3, &l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3_once, _init_l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3);
v___y_208_ = v___x_221_;
goto v___jp_207_;
}
else
{
lean_object* v___x_222_; 
v___x_222_ = lean_obj_once(&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4, &l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4_once, _init_l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4);
v___y_208_ = v___x_222_;
goto v___jp_207_;
}
v___jp_207_:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_212_; 
v___x_209_ = ((lean_object*)(l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__2));
v___x_210_ = l_String_quote(v_p_203_);
if (v_isShared_206_ == 0)
{
lean_ctor_set_tag(v___x_205_, 3);
lean_ctor_set(v___x_205_, 0, v___x_210_);
v___x_212_ = v___x_205_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_210_);
v___x_212_ = v_reuseFailAlloc_218_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_213_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_209_);
lean_ctor_set(v___x_213_, 1, v___x_212_);
lean_inc(v___y_208_);
v___x_214_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_214_, 0, v___y_208_);
lean_ctor_set(v___x_214_, 1, v___x_213_);
v___x_215_ = 0;
v___x_216_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_216_, 0, v___x_214_);
lean_ctor_set_uint8(v___x_216_, sizeof(void*)*1, v___x_215_);
v___x_217_ = l_Repr_addAppParen(v___x_216_, v_prec_202_);
return v___x_217_;
}
}
}
}
else
{
lean_object* v_id_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_244_; 
v_id_224_ = lean_ctor_get(v_x_201_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v_x_201_);
if (v_isSharedCheck_244_ == 0)
{
v___x_226_ = v_x_201_;
v_isShared_227_ = v_isSharedCheck_244_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_id_224_);
lean_dec(v_x_201_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_244_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___y_229_; lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_240_ = lean_unsigned_to_nat(1024u);
v___x_241_ = lean_nat_dec_le(v___x_240_, v_prec_202_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; 
v___x_242_ = lean_obj_once(&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3, &l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3_once, _init_l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__3);
v___y_229_ = v___x_242_;
goto v___jp_228_;
}
else
{
lean_object* v___x_243_; 
v___x_243_ = lean_obj_once(&l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4, &l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4_once, _init_l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__4);
v___y_229_ = v___x_243_;
goto v___jp_228_;
}
v___jp_228_:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_230_ = ((lean_object*)(l_Std_Time_Database_TZdb_instReprTZSpec_repr___closed__7));
v___x_231_ = l_String_quote(v_id_224_);
if (v_isShared_227_ == 0)
{
lean_ctor_set_tag(v___x_226_, 3);
lean_ctor_set(v___x_226_, 0, v___x_231_);
v___x_233_ = v___x_226_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_231_);
v___x_233_ = v_reuseFailAlloc_239_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_234_; lean_object* v___x_235_; uint8_t v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_234_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_234_, 0, v___x_230_);
lean_ctor_set(v___x_234_, 1, v___x_233_);
lean_inc(v___y_229_);
v___x_235_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_235_, 0, v___y_229_);
lean_ctor_set(v___x_235_, 1, v___x_234_);
v___x_236_ = 0;
v___x_237_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_237_, 0, v___x_235_);
lean_ctor_set_uint8(v___x_237_, sizeof(void*)*1, v___x_236_);
v___x_238_ = l_Repr_addAppParen(v___x_237_, v_prec_202_);
return v___x_238_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_instReprTZSpec_repr___boxed(lean_object* v_x_245_, lean_object* v_prec_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Std_Time_Database_TZdb_instReprTZSpec_repr(v_x_245_, v_prec_246_);
lean_dec(v_prec_246_);
return v_res_247_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_Database_TZdb_instBEqTZSpec_beq(lean_object* v_x_250_, lean_object* v_x_251_){
_start:
{
if (lean_ptr_tag(v_x_250_) == 0)
{
if (lean_ptr_tag(v_x_251_) == 0)
{
lean_object* v_p_252_; lean_object* v_p_253_; uint8_t v___x_254_; 
v_p_252_ = lean_ctor_get(v_x_250_, 0);
v_p_253_ = lean_ctor_get(v_x_251_, 0);
v___x_254_ = lean_string_dec_eq(v_p_252_, v_p_253_);
return v___x_254_;
}
else
{
uint8_t v___x_255_; 
v___x_255_ = 0;
return v___x_255_;
}
}
else
{
if (lean_ptr_tag(v_x_251_) == 0)
{
uint8_t v___x_256_; 
v___x_256_ = 0;
return v___x_256_;
}
else
{
lean_object* v_id_257_; lean_object* v_id_258_; uint8_t v___x_259_; 
v_id_257_ = lean_ctor_get(v_x_250_, 0);
v_id_258_ = lean_ctor_get(v_x_251_, 0);
v___x_259_ = lean_string_dec_eq(v_id_257_, v_id_258_);
return v___x_259_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_instBEqTZSpec_beq___boxed(lean_object* v_x_260_, lean_object* v_x_261_){
_start:
{
uint8_t v_res_262_; lean_object* v_r_263_; 
v_res_262_ = l_Std_Time_Database_TZdb_instBEqTZSpec_beq(v_x_260_, v_x_261_);
lean_dec_ref(v_x_261_);
lean_dec_ref(v_x_260_);
v_r_263_ = lean_box(v_res_262_);
return v_r_263_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_parseTZValue(lean_object* v_tz_267_){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_275_ = lean_string_utf8_byte_size(v_tz_267_);
v___x_276_ = lean_unsigned_to_nat(1u);
v___x_277_ = lean_nat_dec_le(v___x_276_, v___x_275_);
if (v___x_277_ == 0)
{
goto v___jp_268_;
}
else
{
lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_278_ = ((lean_object*)(l_Std_Time_Database_TZdb_parseTZValue___closed__0));
v___x_279_ = lean_unsigned_to_nat(0u);
v___x_280_ = lean_string_memcmp(v_tz_267_, v___x_278_, v___x_279_, v___x_279_, v___x_276_);
if (v___x_280_ == 0)
{
goto v___jp_268_;
}
else
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v_p_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
lean_inc_ref(v_tz_267_);
v___x_281_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_281_, 0, v_tz_267_);
lean_ctor_set(v___x_281_, 1, v___x_279_);
lean_ctor_set(v___x_281_, 2, v___x_275_);
v___x_282_ = l_String_Slice_Pos_nextn(v___x_281_, v___x_279_, v___x_276_);
lean_dec_ref_known(v___x_281_, 3);
v___x_283_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_283_, 0, v_tz_267_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
lean_ctor_set(v___x_283_, 2, v___x_275_);
v_p_284_ = l_String_Slice_toString(v___x_283_);
lean_dec_ref_known(v___x_283_, 3);
v___x_285_ = lean_string_utf8_byte_size(v_p_284_);
v___x_286_ = lean_nat_dec_eq(v___x_285_, v___x_279_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_287_, 0, v_p_284_);
v___x_288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
return v___x_288_;
}
else
{
lean_object* v___x_289_; 
lean_dec_ref(v_p_284_);
v___x_289_ = lean_box(0);
return v___x_289_;
}
}
}
v___jp_268_:
{
lean_object* v___x_269_; lean_object* v___x_270_; uint8_t v___x_271_; 
v___x_269_ = lean_string_utf8_byte_size(v_tz_267_);
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = lean_nat_dec_eq(v___x_269_, v___x_270_);
if (v___x_271_ == 0)
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_272_, 0, v_tz_267_);
v___x_273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_273_, 0, v___x_272_);
return v___x_273_;
}
else
{
lean_object* v___x_274_; 
lean_dec_ref(v_tz_267_);
v___x_274_ = lean_box(0);
return v___x_274_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0(lean_object* v_rel_293_, lean_object* v_as_294_, size_t v_sz_295_, size_t v_i_296_, lean_object* v_b_297_){
_start:
{
uint8_t v___x_299_; 
v___x_299_ = lean_usize_dec_lt(v_i_296_, v_sz_295_);
if (v___x_299_ == 0)
{
uint8_t v_tag_300_; 
lean_dec_ref(v_rel_293_);
v_tag_300_ = 0;
struct lean_results_1 _res = {v_b_297_, v_tag_300_};
return _res;
}
else
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v_a_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
lean_dec_ref(v_b_297_);
v___x_301_ = lean_box(0);
v___x_302_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0___closed__0));
v_a_303_ = lean_array_uget_borrowed(v_as_294_, v_i_296_);
lean_inc_ref(v_rel_293_);
lean_inc(v_a_303_);
v___x_304_ = l_System_FilePath_join(v_a_303_, v_rel_293_);
v___x_305_ = l_System_FilePath_pathExists(v___x_304_);
if (v___x_305_ == 0)
{
size_t v___x_306_; size_t v___x_307_; 
lean_dec_ref(v___x_304_);
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_add(v_i_296_, v___x_306_);
v_i_296_ = v___x_307_;
v_b_297_ = v___x_302_;
goto _start;
}
else
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; uint8_t v_tag_313_; 
lean_dec_ref(v_rel_293_);
v___x_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_310_, 0, v___x_304_);
v___x_311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
v___x_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v___x_301_);
v_tag_313_ = 0;
struct lean_results_1 _res = {v___x_312_, v_tag_313_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0___boxed(lean_object* v_rel_314_, lean_object* v_as_315_, lean_object* v_sz_316_, lean_object* v_i_317_, lean_object* v_b_318_, lean_object* v___y_319_){
_start:
{
size_t v_sz_boxed_320_; size_t v_i_boxed_321_; lean_object* v_res_322_; 
v_sz_boxed_320_ = lean_unbox_usize(v_sz_316_);
lean_dec(v_sz_316_);
v_i_boxed_321_ = lean_unbox_usize(v_i_317_);
lean_dec(v_i_317_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0(v_rel_314_, v_as_315_, v_sz_boxed_320_, v_i_boxed_321_, v_b_318_);
v_res_322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_322_, 0, _res.v0);
}
lean_dec_ref(v_as_315_);
return v_res_322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_findInPaths(lean_object* v_searchPaths_323_, lean_object* v_rel_324_){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; size_t v_sz_328_; size_t v___x_329_; lean_object* v___y_330_; uint8_t v___y_331_; 
v___x_326_ = lean_box(0);
v___x_327_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0___closed__0));
v_sz_328_ = lean_array_size(v_searchPaths_323_);
v___x_329_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_findInPaths_spec__0(v_rel_324_, v_searchPaths_323_, v_sz_328_, v___x_329_, v___x_327_);
v___y_330_ = _res.v0;
v___y_331_ = _res.v1;
}
if (v___y_331_ == 0)
{
lean_object* v_fst_332_; 
v_fst_332_ = lean_ctor_get(v___y_330_, 0);
lean_inc(v_fst_332_);
lean_dec(v___y_330_);
if (!lean_is_scalar(v_fst_332_))
{
lean_object* v_val_334_; uint8_t v_tag_335_; 
v_val_334_ = lean_ctor_get(v_fst_332_, 0);
lean_inc(v_val_334_);
lean_dec_ref_known(v_fst_332_, 1);
v_tag_335_ = 0;
struct lean_results_1 _res = {v_val_334_, v_tag_335_};
return _res;
}
else
{
uint8_t v_tag_333_; 
v_tag_333_ = 0;
struct lean_results_1 _res = {v___x_326_, v_tag_333_};
return _res;
}
}
else
{
uint8_t v_tag_336_; 
v_tag_336_ = 1;
struct lean_results_1 _res = {v___y_330_, v_tag_336_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_findInPaths___boxed(lean_object* v_searchPaths_337_, lean_object* v_rel_338_, lean_object* v_a_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_findInPaths(v_searchPaths_337_, v_rel_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec_ref(v_searchPaths_337_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_resolveLocalPath(lean_object* v_zonesPaths_347_){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_349_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveLocalPath___closed__0));
v___x_350_ = lean_io_getenv(v___x_349_);
if (!lean_is_scalar(v___x_350_))
{
lean_object* v_val_353_; lean_object* v___x_354_; 
v_val_353_ = lean_ctor_get(v___x_350_, 0);
lean_inc_n(v_val_353_, 2);
lean_dec_ref_known(v___x_350_, 1);
v___x_354_ = l_Std_Time_Database_TZdb_parseTZValue(v_val_353_);
if (!lean_is_scalar(v___x_354_))
{
lean_object* v_val_357_; 
v_val_357_ = lean_ctor_get(v___x_354_, 0);
lean_inc(v_val_357_);
lean_dec_ref_known(v___x_354_, 1);
if (lean_obj_tag(v_val_357_) == 0)
{
lean_object* v_p_358_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v_p_358_ = lean_ctor_get(v_val_357_, 0);
lean_inc_ref(v_p_358_);
lean_dec_ref_known(v_val_357_, 1);
v___x_374_ = lean_string_utf8_byte_size(v_p_358_);
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_dec_le(v___x_375_, v___x_374_);
if (v___x_376_ == 0)
{
goto v___jp_359_;
}
else
{
lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_377_ = ((lean_object*)(l_Std_Time_Database_TZdb_idFromPath___closed__0));
v___x_378_ = lean_unsigned_to_nat(0u);
v___x_379_ = lean_string_memcmp(v_p_358_, v___x_377_, v___x_378_, v___x_378_, v___x_375_);
if (v___x_379_ == 0)
{
goto v___jp_359_;
}
else
{
uint8_t v_tag_380_; 
lean_dec(v_val_353_);
v_tag_380_ = 0;
struct lean_results_1 _res = {v_p_358_, v_tag_380_};
return _res;
}
}
v___jp_359_:
{
lean_object* v___y_360_; uint8_t v___y_361_; 
lean_inc_ref(v_p_358_);
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_findInPaths(v_zonesPaths_347_, v_p_358_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
if (!lean_is_scalar(v___y_360_))
{
lean_object* v_val_371_; uint8_t v_tag_372_; 
lean_dec_ref(v_p_358_);
lean_dec(v_val_353_);
v_val_371_ = lean_ctor_get(v___y_360_, 0);
lean_inc(v_val_371_);
lean_dec_ref_known(v___y_360_, 1);
v_tag_372_ = 0;
struct lean_results_1 _res = {v_val_371_, v_tag_372_};
return _res;
}
else
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; uint8_t v_tag_370_; 
v___x_362_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveLocalPath___closed__2));
v___x_363_ = lean_string_append(v___x_362_, v_val_353_);
lean_dec(v_val_353_);
v___x_364_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveLocalPath___closed__3));
v___x_365_ = lean_string_append(v___x_363_, v___x_364_);
v___x_366_ = lean_string_append(v___x_365_, v_p_358_);
lean_dec_ref(v_p_358_);
v___x_367_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveLocalPath___closed__4));
v___x_368_ = lean_string_append(v___x_366_, v___x_367_);
v___x_369_ = lean_mk_io_user_error(v___x_368_);
v_tag_370_ = 1;
struct lean_results_1 _res = {v___x_369_, v_tag_370_};
return _res;
}
}
else
{
uint8_t v_tag_373_; 
lean_dec_ref(v_p_358_);
lean_dec(v_val_353_);
v_tag_373_ = 1;
struct lean_results_1 _res = {v___y_360_, v_tag_373_};
return _res;
}
}
}
else
{
lean_object* v_id_381_; lean_object* v___y_382_; uint8_t v___y_383_; 
v_id_381_ = lean_ctor_get(v_val_357_, 0);
lean_inc_ref(v_id_381_);
lean_dec_ref_known(v_val_357_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_findInPaths(v_zonesPaths_347_, v_id_381_);
v___y_382_ = _res.v0;
v___y_383_ = _res.v1;
}
if (v___y_383_ == 0)
{
if (!lean_is_scalar(v___y_382_))
{
lean_object* v_val_390_; uint8_t v_tag_391_; 
lean_dec(v_val_353_);
v_val_390_ = lean_ctor_get(v___y_382_, 0);
lean_inc(v_val_390_);
lean_dec_ref_known(v___y_382_, 1);
v_tag_391_ = 0;
struct lean_results_1 _res = {v_val_390_, v_tag_391_};
return _res;
}
else
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v_tag_389_; 
v___x_384_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveLocalPath___closed__2));
v___x_385_ = lean_string_append(v___x_384_, v_val_353_);
lean_dec(v_val_353_);
v___x_386_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveLocalPath___closed__5));
v___x_387_ = lean_string_append(v___x_385_, v___x_386_);
v___x_388_ = lean_mk_io_user_error(v___x_387_);
v_tag_389_ = 1;
struct lean_results_1 _res = {v___x_388_, v_tag_389_};
return _res;
}
}
else
{
uint8_t v_tag_392_; 
lean_dec(v_val_353_);
v_tag_392_ = 1;
struct lean_results_1 _res = {v___y_382_, v_tag_392_};
return _res;
}
}
}
else
{
lean_object* v___x_355_; uint8_t v_tag_356_; 
lean_dec(v_val_353_);
v___x_355_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveLocalPath___closed__1));
v_tag_356_ = 0;
struct lean_results_1 _res = {v___x_355_, v_tag_356_};
return _res;
}
}
else
{
lean_object* v___x_351_; uint8_t v_tag_352_; 
v___x_351_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveLocalPath___closed__1));
v_tag_352_ = 0;
struct lean_results_1 _res = {v___x_351_, v_tag_352_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_resolveLocalPath___boxed(lean_object* v_zonesPaths_393_, lean_object* v_a_394_){
_start:
{
lean_object* v_res_395_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_resolveLocalPath(v_zonesPaths_393_);
v_res_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_395_, 0, _res.v0);
}
lean_dec_ref(v_zonesPaths_393_);
return v_res_395_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_resolveZonesPaths(lean_object* v_db_413_){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_415_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveZonesPaths___closed__0));
v___x_416_ = lean_io_getenv(v___x_415_);
if (!lean_is_scalar(v___x_416_))
{
lean_object* v_val_418_; lean_object* v___x_419_; uint8_t v___x_420_; 
v_val_418_ = lean_ctor_get(v___x_416_, 0);
lean_inc(v_val_418_);
lean_dec_ref_known(v___x_416_, 1);
v___x_419_ = ((lean_object*)(l_Std_Time_Database_TZdb_resolveZonesPaths___closed__1));
v___x_420_ = lean_string_dec_eq(v_val_418_, v___x_419_);
if (v___x_420_ == 0)
{
uint8_t v___x_421_; 
v___x_421_ = l_System_FilePath_pathExists(v_val_418_);
if (v___x_421_ == 0)
{
uint8_t v_tag_422_; 
lean_dec(v_val_418_);
v_tag_422_ = 0;
struct lean_results_1 _res = {v_db_413_, v_tag_422_};
return _res;
}
else
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; uint8_t v_tag_427_; 
v___x_423_ = lean_unsigned_to_nat(1u);
v___x_424_ = lean_mk_empty_array_with_capacity(v___x_423_);
v___x_425_ = lean_array_push(v___x_424_, v_val_418_);
v___x_426_ = l_Array_append___redArg(v___x_425_, v_db_413_);
lean_dec_ref(v_db_413_);
v_tag_427_ = 0;
struct lean_results_1 _res = {v___x_426_, v_tag_427_};
return _res;
}
}
else
{
uint8_t v_tag_428_; 
lean_dec(v_val_418_);
v_tag_428_ = 0;
struct lean_results_1 _res = {v_db_413_, v_tag_428_};
return _res;
}
}
else
{
uint8_t v_tag_417_; 
v_tag_417_ = 0;
struct lean_results_1 _res = {v_db_413_, v_tag_417_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_resolveZonesPaths___boxed(lean_object* v_db_429_, lean_object* v_a_430_){
_start:
{
lean_object* v_res_431_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_resolveZonesPaths(v_db_429_);
v_res_431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_431_, 0, _res.v0);
}
return v_res_431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_getLocalZoneRules(lean_object* v_db_432_){
_start:
{
lean_object* v___y_434_; uint8_t v___y_435_; lean_object* v___y_436_; uint8_t v___y_437_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_resolveZonesPaths(v_db_432_);
v___y_434_ = _res.v0;
v___y_435_ = _res.v1;
}
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_resolveLocalPath(v___y_434_);
v___y_436_ = _res.v0;
v___y_437_ = _res.v1;
}
lean_dec(v___y_434_);
if (v___y_437_ == 0)
{
return l_Std_Time_Database_TZdb_localRules(v___y_436_);
}
else
{
uint8_t v_tag_440_; 
v_tag_440_ = 1;
struct lean_results_1 _res = {v___y_436_, v_tag_440_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_getLocalZoneRules___boxed(lean_object* v_db_441_, lean_object* v_a_442_){
_start:
{
lean_object* v_res_443_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_getLocalZoneRules(v_db_441_);
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
return v_res_443_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0(lean_object* v_id_447_, lean_object* v_as_448_, size_t v_sz_449_, size_t v_i_450_, lean_object* v_b_451_){
_start:
{
uint8_t v___x_453_; 
v___x_453_ = lean_usize_dec_lt(v_i_450_, v_sz_449_);
if (v___x_453_ == 0)
{
uint8_t v_tag_454_; 
lean_dec_ref(v_id_447_);
v_tag_454_ = 0;
struct lean_results_1 _res = {v_b_451_, v_tag_454_};
return _res;
}
else
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_a_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
lean_dec_ref(v_b_451_);
v___x_455_ = lean_box(0);
v___x_456_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0___closed__0));
v_a_457_ = lean_array_uget_borrowed(v_as_448_, v_i_450_);
lean_inc_ref(v_id_447_);
lean_inc(v_a_457_);
v___x_458_ = l_System_FilePath_join(v_a_457_, v_id_447_);
v___x_459_ = l_System_FilePath_pathExists(v___x_458_);
lean_dec_ref(v___x_458_);
if (v___x_459_ == 0)
{
size_t v___x_460_; size_t v___x_461_; 
v___x_460_ = ((size_t)1ULL);
v___x_461_ = lean_usize_add(v_i_450_, v___x_460_);
v_i_450_ = v___x_461_;
v_b_451_ = v___x_456_;
goto _start;
}
else
{
lean_object* v___y_464_; uint8_t v___y_465_; 
lean_inc(v_a_457_);
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_readRulesFromDisk(v_a_457_, v_id_447_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
if (v___y_465_ == 0)
{
lean_object* v___x_466_; lean_object* v___x_467_; uint8_t v_tag_468_; 
v___x_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_466_, 0, v___y_464_);
v___x_467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_467_, 0, v___x_466_);
lean_ctor_set(v___x_467_, 1, v___x_455_);
v_tag_468_ = 0;
struct lean_results_1 _res = {v___x_467_, v_tag_468_};
return _res;
}
else
{
uint8_t v_tag_469_; 
v_tag_469_ = 1;
struct lean_results_1 _res = {v___y_464_, v_tag_469_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0___boxed(lean_object* v_id_470_, lean_object* v_as_471_, lean_object* v_sz_472_, lean_object* v_i_473_, lean_object* v_b_474_, lean_object* v___y_475_){
_start:
{
size_t v_sz_boxed_476_; size_t v_i_boxed_477_; lean_object* v_res_478_; 
v_sz_boxed_476_ = lean_unbox_usize(v_sz_472_);
lean_dec(v_sz_472_);
v_i_boxed_477_ = lean_unbox_usize(v_i_473_);
lean_dec(v_i_473_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0(v_id_470_, v_as_471_, v_sz_boxed_476_, v_i_boxed_477_, v_b_474_);
v_res_478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_478_, 0, _res.v0);
}
lean_dec_ref(v_as_471_);
return v_res_478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_TZdb_getZoneRules(lean_object* v_db_481_, lean_object* v_id_482_){
_start:
{
lean_object* v___y_484_; uint8_t v___y_485_; lean_object* v___x_486_; size_t v_sz_487_; size_t v___x_488_; lean_object* v___y_489_; uint8_t v___y_490_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_resolveZonesPaths(v_db_481_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
v___x_486_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0___closed__0));
v_sz_487_ = lean_array_size(v___y_484_);
v___x_488_ = ((size_t)0ULL);
lean_inc_ref(v_id_482_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Time_Database_TZdb_getZoneRules_spec__0(v_id_482_, v___y_484_, v_sz_487_, v___x_488_, v___x_486_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
lean_dec(v___y_484_);
if (v___y_490_ == 0)
{
lean_object* v_fst_491_; 
v_fst_491_ = lean_ctor_get(v___y_489_, 0);
lean_inc(v_fst_491_);
lean_dec(v___y_489_);
if (!lean_is_scalar(v_fst_491_))
{
lean_object* v_val_498_; uint8_t v_tag_499_; 
lean_dec_ref(v_id_482_);
v_val_498_ = lean_ctor_get(v_fst_491_, 0);
lean_inc(v_val_498_);
lean_dec_ref_known(v_fst_491_, 1);
v_tag_499_ = 0;
struct lean_results_1 _res = {v_val_498_, v_tag_499_};
return _res;
}
else
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; uint8_t v_tag_497_; 
v___x_492_ = ((lean_object*)(l_Std_Time_Database_TZdb_getZoneRules___closed__0));
v___x_493_ = lean_string_append(v___x_492_, v_id_482_);
lean_dec_ref(v_id_482_);
v___x_494_ = ((lean_object*)(l_Std_Time_Database_TZdb_getZoneRules___closed__1));
v___x_495_ = lean_string_append(v___x_493_, v___x_494_);
v___x_496_ = lean_mk_io_user_error(v___x_495_);
v_tag_497_ = 1;
struct lean_results_1 _res = {v___x_496_, v_tag_497_};
return _res;
}
}
else
{
uint8_t v_tag_500_; 
lean_dec_ref(v_id_482_);
v_tag_500_ = 1;
struct lean_results_1 _res = {v___y_489_, v_tag_500_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_TZdb_getZoneRules___boxed(lean_object* v_db_501_, lean_object* v_id_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Std_Time_Database_TZdb_getZoneRules(v_db_501_, v_id_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
return v_res_504_;
}
}
lean_object* runtime_initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Zoned_Database_TZdb(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time_Zoned_Database_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Zoned_Database_TZdb(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Zoned_Database_TZdb(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time_Zoned_Database_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_TZdb(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Zoned_Database_TZdb(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Zoned_Database_TZdb(builtin);
}
#ifdef __cplusplus
}
#endif
