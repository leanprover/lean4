// Lean compiler output
// Module: Init.Meta.Defs
// Imports: import all Init.Prelude public import Init.Data.Array.Basic public import Init.MetaTypes import Init.Data.Array.GetLit import Init.Data.Char.Basic meta import Init.MetaTypes import Init.WFTactics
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
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_string_any(lean_object*, lean_object*);
lean_object* lean_substring_drop(lean_object*, lean_object*);
uint8_t lean_substring_all(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_string_contains(lean_object*, uint32_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
uint8_t lean_string_isprefixof(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_string_isempty(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isMissing(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
uint32_t l_Char_ofNat(lean_object*);
lean_object* lean_string_nextwhile(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instReprSourceInfo_repr(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* lean_substring_tostring(lean_object*);
lean_object* l_Lean_mkAtomFrom(lean_object*, lean_object*, uint8_t);
uint32_t lean_substring_front(lean_object*);
uint8_t lean_substring_isempty(lean_object*);
lean_object* lean_substring_takewhile(lean_object*, lean_object*);
lean_object* lean_substring_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_pos_min(lean_object*, lean_object*);
lean_object* lean_substring_prev(lean_object*, lean_object*);
uint32_t lean_substring_get(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint32_t lean_string_front(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___at___00__private_Init_Prelude_0__Lean_assembleParts_spec__0(lean_object*);
lean_object* lean_string_drop(lean_object*, lean_object*);
lean_object* lean_string_dropright(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_substring_beq(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Macro_expandMacro_x3f(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Macro_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* lean_nat_pred(lean_object*);
extern lean_object* l_ByteArray_empty;
uint8_t lean_uint8_of_nat(lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_getTrailingTailPos_x3f(lean_object*, uint8_t);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Char_quote(uint32_t);
lean_object* lean_string_trim(lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_SourceInfo_getPos_x3f(lean_object*, uint8_t);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_string_intercalate(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_getLeading_x3f(lean_object*);
lean_object* l_Lean_SourceInfo_getTrailing_x3f(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntaxArray_mkImpl___boxed(lean_object*, lean_object*);
lean_object* lean_string_capitalize(lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
lean_object* lean_version_get_major(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_version_getMajor___boxed(lean_object*);
static lean_once_cell_t l_Lean_version_major___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_version_major___closed__0;
LEAN_EXPORT lean_object* l_Lean_version_major;
lean_object* lean_version_get_minor(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_version_getMinor___boxed(lean_object*);
static lean_once_cell_t l_Lean_version_minor___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_version_minor___closed__0;
LEAN_EXPORT lean_object* l_Lean_version_minor;
lean_object* lean_version_get_patch(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_version_getPatch___boxed(lean_object*);
static lean_once_cell_t l_Lean_version_patch___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_version_patch___closed__0;
LEAN_EXPORT lean_object* l_Lean_version_patch;
lean_object* lean_get_githash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getGithash___boxed(lean_object*);
static lean_once_cell_t l_Lean_githash___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_githash___closed__0;
LEAN_EXPORT lean_object* l_Lean_githash;
uint8_t lean_version_get_is_release(lean_object*);
LEAN_EXPORT lean_object* l_Lean_version_getIsRelease___boxed(lean_object*);
static lean_once_cell_t l_Lean_version_isRelease___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_version_isRelease___closed__0;
LEAN_EXPORT uint8_t l_Lean_version_isRelease;
lean_object* lean_version_get_special_desc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_version_getSpecialDesc___boxed(lean_object*);
static lean_once_cell_t l_Lean_version_specialDesc___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_version_specialDesc___closed__0;
LEAN_EXPORT lean_object* l_Lean_version_specialDesc;
static lean_once_cell_t l_Lean_versionStringCore___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionStringCore___closed__0;
static const lean_string_object l_Lean_versionStringCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_versionStringCore___closed__1 = (const lean_object*)&l_Lean_versionStringCore___closed__1_value;
static lean_once_cell_t l_Lean_versionStringCore___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionStringCore___closed__2;
static lean_once_cell_t l_Lean_versionStringCore___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionStringCore___closed__3;
static lean_once_cell_t l_Lean_versionStringCore___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionStringCore___closed__4;
static lean_once_cell_t l_Lean_versionStringCore___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionStringCore___closed__5;
static lean_once_cell_t l_Lean_versionStringCore___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionStringCore___closed__6;
static lean_once_cell_t l_Lean_versionStringCore___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionStringCore___closed__7;
LEAN_EXPORT lean_object* l_Lean_versionStringCore;
static const lean_string_object l_Lean_versionString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_versionString___closed__0 = (const lean_object*)&l_Lean_versionString___closed__0_value;
static lean_once_cell_t l_Lean_versionString___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_versionString___closed__1;
static const lean_string_object l_Lean_versionString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lean_versionString___closed__2 = (const lean_object*)&l_Lean_versionString___closed__2_value;
static lean_once_cell_t l_Lean_versionString___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionString___closed__3;
static lean_once_cell_t l_Lean_versionString___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionString___closed__4;
static const lean_string_object l_Lean_versionString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", commit "};
static const lean_object* l_Lean_versionString___closed__5 = (const lean_object*)&l_Lean_versionString___closed__5_value;
static lean_once_cell_t l_Lean_versionString___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionString___closed__6;
static lean_once_cell_t l_Lean_versionString___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_versionString___closed__7;
LEAN_EXPORT lean_object* l_Lean_versionString;
static const lean_string_object l_Lean_origin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "leanprover/lean4"};
static const lean_object* l_Lean_origin___closed__0 = (const lean_object*)&l_Lean_origin___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_origin = (const lean_object*)&l_Lean_origin___closed__0_value;
static const lean_string_object l_Lean_toolchain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_toolchain___closed__0 = (const lean_object*)&l_Lean_toolchain___closed__0_value;
static lean_once_cell_t l_Lean_toolchain___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_toolchain___closed__1;
static lean_once_cell_t l_Lean_toolchain___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_toolchain___closed__2;
static const lean_string_object l_Lean_toolchain___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":v"};
static const lean_object* l_Lean_toolchain___closed__3 = (const lean_object*)&l_Lean_toolchain___closed__3_value;
static lean_once_cell_t l_Lean_toolchain___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_toolchain___closed__4;
static lean_once_cell_t l_Lean_toolchain___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_toolchain___closed__5;
static lean_once_cell_t l_Lean_toolchain___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_toolchain___closed__6;
static lean_once_cell_t l_Lean_toolchain___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_toolchain___closed__7;
LEAN_EXPORT lean_object* l_Lean_toolchain;
uint8_t lean_internal_is_stage0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Internal_isStage0___boxed(lean_object*);
uint8_t lean_internal_has_llvm_backend(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Internal_hasLLVMBackend___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isGreek(uint32_t);
LEAN_EXPORT lean_object* l_Lean_isGreek___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isLetterLike(uint32_t);
LEAN_EXPORT lean_object* l_Lean_isLetterLike___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isNumericSubscript(uint32_t);
LEAN_EXPORT lean_object* l_Lean_isNumericSubscript___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isSubScriptAlnum(uint32_t);
LEAN_EXPORT lean_object* l_Lean_isSubScriptAlnum___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isIdFirst(uint32_t);
LEAN_EXPORT lean_object* l_Lean_isIdFirst___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_isAlphaAscii(uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_isAlphaAscii___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isIdFirstAscii(uint8_t);
LEAN_EXPORT lean_object* l_Lean_isIdFirstAscii___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_isAlphanumAscii(uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_isAlphanumAscii___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isIdRest(uint32_t);
LEAN_EXPORT lean_object* l_Lean_isIdRest___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isIdRestAscii(uint8_t);
LEAN_EXPORT lean_object* l_Lean_isIdRestAscii___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Lean_idBeginEscape;
LEAN_EXPORT uint32_t l_Lean_idEndEscape;
LEAN_EXPORT uint8_t l_Lean_isIdBeginEscape(uint32_t);
LEAN_EXPORT lean_object* l_Lean_isIdBeginEscape___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isIdEndEscape(uint32_t);
LEAN_EXPORT lean_object* l_Lean_isIdEndEscape___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_getRoot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_getRoot___boxed(lean_object*);
static const lean_string_object l_Lean_Name_isInaccessibleUserName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "_inaccessible"};
static const lean_object* l_Lean_Name_isInaccessibleUserName___closed__0 = (const lean_object*)&l_Lean_Name_isInaccessibleUserName___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Name_isInaccessibleUserName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isInaccessibleUserName___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_isIdRest___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg___closed__0_value;
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "«"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0_value;
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "»"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_escape(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_escape___boxed(lean_object*);
static const lean_closure_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_isIdEndEscape___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__0(uint32_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__1(uint32_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__1___boxed(lean_object*);
static const lean_closure_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__0_value;
static const lean_closure_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__1 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___lam__0___boxed(lean_object*);
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__0_value;
static const lean_closure_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__1 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0_value;
static const lean_ctor_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__1 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__1_value;
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__2 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__2_value;
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__3 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__3_value;
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_hasNum(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_hasNum___boxed(lean_object*);
static const lean_string_object l_Lean_Name_reprPrec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Name.anonymous"};
static const lean_object* l_Lean_Name_reprPrec___closed__0 = (const lean_object*)&l_Lean_Name_reprPrec___closed__0_value;
static const lean_ctor_object l_Lean_Name_reprPrec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Name_reprPrec___closed__0_value)}};
static const lean_object* l_Lean_Name_reprPrec___closed__1 = (const lean_object*)&l_Lean_Name_reprPrec___closed__1_value;
static const lean_string_object l_Lean_Name_reprPrec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Name_reprPrec___closed__2 = (const lean_object*)&l_Lean_Name_reprPrec___closed__2_value;
static const lean_ctor_object l_Lean_Name_reprPrec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Name_reprPrec___closed__2_value)}};
static const lean_object* l_Lean_Name_reprPrec___closed__3 = (const lean_object*)&l_Lean_Name_reprPrec___closed__3_value;
static const lean_string_object l_Lean_Name_reprPrec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Name.mkStr "};
static const lean_object* l_Lean_Name_reprPrec___closed__4 = (const lean_object*)&l_Lean_Name_reprPrec___closed__4_value;
static const lean_ctor_object l_Lean_Name_reprPrec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Name_reprPrec___closed__4_value)}};
static const lean_object* l_Lean_Name_reprPrec___closed__5 = (const lean_object*)&l_Lean_Name_reprPrec___closed__5_value;
static const lean_string_object l_Lean_Name_reprPrec___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Name_reprPrec___closed__6 = (const lean_object*)&l_Lean_Name_reprPrec___closed__6_value;
static const lean_ctor_object l_Lean_Name_reprPrec___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Name_reprPrec___closed__6_value)}};
static const lean_object* l_Lean_Name_reprPrec___closed__7 = (const lean_object*)&l_Lean_Name_reprPrec___closed__7_value;
static const lean_string_object l_Lean_Name_reprPrec___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Name.mkNum "};
static const lean_object* l_Lean_Name_reprPrec___closed__8 = (const lean_object*)&l_Lean_Name_reprPrec___closed__8_value;
static const lean_ctor_object l_Lean_Name_reprPrec___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Name_reprPrec___closed__8_value)}};
static const lean_object* l_Lean_Name_reprPrec___closed__9 = (const lean_object*)&l_Lean_Name_reprPrec___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_reprPrec___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Name_instRepr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_reprPrec___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Name_instRepr___closed__0 = (const lean_object*)&l_Lean_Name_instRepr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Name_instRepr = (const lean_object*)&l_Lean_Name_instRepr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Name_capitalize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_replacePrefix___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_eraseSuffix_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_eraseSuffix_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_modifyBase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_appendAfter___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_name_append_after(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_appendIndexAfter___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_appendIndexAfter___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_name_append_index_after(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_appendBefore___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_appendBefore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_beq_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_beq_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_instDecidableEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_instDecidableEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameGenerator_curr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameGenerator_next(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameGenerator_mkChild(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_byteStrLitKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "byteStr"};
static const lean_object* l_Lean_byteStrLitKind___closed__0 = (const lean_object*)&l_Lean_byteStrLitKind___closed__0_value;
static const lean_ctor_object l_Lean_byteStrLitKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_byteStrLitKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 72, 254, 84, 252, 92, 86, 27)}};
static const lean_object* l_Lean_byteStrLitKind___closed__1 = (const lean_object*)&l_Lean_byteStrLitKind___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_byteStrLitKind = (const lean_object*)&l_Lean_byteStrLitKind___closed__1_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__0 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__0_value)}};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1_value;
static const lean_string_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__2 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__2_value;
static const lean_string_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__3 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__3_value;
static const lean_ctor_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__3_value)}};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4_value;
static const lean_ctor_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5_value;
static const lean_string_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__6 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7;
static lean_once_cell_t l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8;
static const lean_ctor_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__2_value)}};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9_value;
static const lean_ctor_object l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__6_value)}};
static const lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10 = (const lean_object*)&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(lean_object*);
static const lean_string_object l_Lean_Syntax_instReprPreresolved_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Syntax.Preresolved.namespace"};
static const lean_object* l_Lean_Syntax_instReprPreresolved_repr___closed__0 = (const lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_instReprPreresolved_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__0_value)}};
static const lean_object* l_Lean_Syntax_instReprPreresolved_repr___closed__1 = (const lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__1_value;
static const lean_ctor_object l_Lean_Syntax_instReprPreresolved_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_instReprPreresolved_repr___closed__2 = (const lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__2_value;
static lean_once_cell_t l_Lean_Syntax_instReprPreresolved_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprPreresolved_repr___closed__3;
static lean_once_cell_t l_Lean_Syntax_instReprPreresolved_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprPreresolved_repr___closed__4;
static const lean_string_object l_Lean_Syntax_instReprPreresolved_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Syntax.Preresolved.decl"};
static const lean_object* l_Lean_Syntax_instReprPreresolved_repr___closed__5 = (const lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__5_value;
static const lean_ctor_object l_Lean_Syntax_instReprPreresolved_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__5_value)}};
static const lean_object* l_Lean_Syntax_instReprPreresolved_repr___closed__6 = (const lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__6_value;
static const lean_ctor_object l_Lean_Syntax_instReprPreresolved_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_instReprPreresolved_repr___closed__7 = (const lean_object*)&l_Lean_Syntax_instReprPreresolved_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprPreresolved_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprPreresolved_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Syntax_instReprPreresolved___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instReprPreresolved_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instReprPreresolved___closed__0 = (const lean_object*)&l_Lean_Syntax_instReprPreresolved___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instReprPreresolved = (const lean_object*)&l_Lean_Syntax_instReprPreresolved___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(lean_object*);
static const lean_string_object l_Lean_Syntax_instRepr_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Syntax.missing"};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__0 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_instRepr_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instRepr_repr___closed__0_value)}};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__1 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__1_value;
static const lean_string_object l_Lean_Syntax_instRepr_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Syntax.node"};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__2 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__2_value;
static const lean_ctor_object l_Lean_Syntax_instRepr_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instRepr_repr___closed__2_value)}};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__3 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__3_value;
static const lean_ctor_object l_Lean_Syntax_instRepr_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Syntax_instRepr_repr___closed__3_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__4 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__4_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__0 = (const lean_object*)&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__0_value;
static lean_once_cell_t l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1;
static lean_once_cell_t l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2;
static const lean_ctor_object l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__3 = (const lean_object*)&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__3_value;
static const lean_string_object l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__4 = (const lean_object*)&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__4_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__4_value)}};
static const lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__5 = (const lean_object*)&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__5_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Syntax_instRepr_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Syntax.atom"};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__5 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__5_value;
static const lean_ctor_object l_Lean_Syntax_instRepr_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instRepr_repr___closed__5_value)}};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__6 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__6_value;
static const lean_ctor_object l_Lean_Syntax_instRepr_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Syntax_instRepr_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__7 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__7_value;
static const lean_string_object l_Lean_Syntax_instRepr_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Syntax.ident"};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__8 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__8_value;
static const lean_ctor_object l_Lean_Syntax_instRepr_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instRepr_repr___closed__8_value)}};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__9 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__9_value;
static const lean_ctor_object l_Lean_Syntax_instRepr_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Syntax_instRepr_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__10 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__10_value;
static const lean_string_object l_Lean_Syntax_instRepr_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = ".toRawSubstring"};
static const lean_object* l_Lean_Syntax_instRepr_repr___closed__11 = (const lean_object*)&l_Lean_Syntax_instRepr_repr___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instRepr_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instRepr_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Syntax_instRepr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instRepr_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instRepr___closed__0 = (const lean_object*)&l_Lean_Syntax_instRepr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instRepr = (const lean_object*)&l_Lean_Syntax_instRepr___closed__0_value;
static const lean_string_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "raw"};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7;
static const lean_string_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9;
static lean_once_cell_t l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10;
static const lean_ctor_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0 = (const lean_object*)&l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg();
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg();
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeIdentTerm___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeIdentTerm___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_TSyntax_instCoeIdentTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_TSyntax_instCoeIdentTerm___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_TSyntax_instCoeIdentTerm___closed__0 = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeIdentTerm = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeDepTermMkIdentIdent(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeStrLitTerm = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeNameLitTerm = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeScientificLitTerm = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeNumLitTerm = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeCharLitTerm = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeByteStrLitTerm = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeIdentLevel = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeNumLitPrio = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_TSyntax_instCoeNumLitPrec = (const lean_object*)&l_Lean_TSyntax_instCoeIdentTerm___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg();
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSyntaxArray(lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_instBEqPreresolved_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqPreresolved_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Syntax_instBEqPreresolved___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instBEqPreresolved_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instBEqPreresolved___closed__0 = (const lean_object*)&l_Lean_Syntax_instBEqPreresolved___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instBEqPreresolved = (const lean_object*)&l_Lean_Syntax_instBEqPreresolved___closed__0_value;
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_structEq_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_structEq_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_structEq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_structEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Syntax_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_structEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instBEq___closed__0 = (const lean_object*)&l_Lean_Syntax_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instBEq = (const lean_object*)&l_Lean_Syntax_instBEq___closed__0_value;
static const lean_closure_object l_Lean_Syntax_instBEqTSyntax___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_structEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instBEqTSyntax___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_instBEqTSyntax___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___redArg();
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfoAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_unsetTrailing(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfoAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_setInfo(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_getHead_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSynthetic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_expandMacros___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_expandMacros___lam__0___closed__0 = (const lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value;
static const lean_string_object l_Lean_expandMacros___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_expandMacros___lam__0___closed__1 = (const lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value;
static const lean_string_object l_Lean_expandMacros___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_expandMacros___lam__0___closed__2 = (const lean_object*)&l_Lean_expandMacros___lam__0___closed__2_value;
static const lean_string_object l_Lean_expandMacros___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "byTactic"};
static const lean_object* l_Lean_expandMacros___lam__0___closed__3 = (const lean_object*)&l_Lean_expandMacros___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_expandMacros___lam__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_expandMacros___lam__0___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_expandMacros___lam__0___closed__4_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_expandMacros___lam__0___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_expandMacros___lam__0___closed__4_value_aux_1),((lean_object*)&l_Lean_expandMacros___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_expandMacros___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_expandMacros___lam__0___closed__4_value_aux_2),((lean_object*)&l_Lean_expandMacros___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(187, 150, 238, 148, 228, 221, 116, 224)}};
static const lean_object* l_Lean_expandMacros___lam__0___closed__4 = (const lean_object*)&l_Lean_expandMacros___lam__0___closed__4_value;
LEAN_EXPORT uint8_t l_Lean_expandMacros___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_expandMacros___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_expandMacros___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_expandMacros___closed__0 = (const lean_object*)&l_Lean_expandMacros___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_expandMacros(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkMarkdownDocCommentFrom___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_mkMarkdownDocCommentFrom___closed__0 = (const lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__0_value;
static const lean_string_object l_Lean_mkMarkdownDocCommentFrom___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "commentBody"};
static const lean_object* l_Lean_mkMarkdownDocCommentFrom___closed__1 = (const lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__1_value;
static const lean_ctor_object l_Lean_mkMarkdownDocCommentFrom___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_mkMarkdownDocCommentFrom___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__2_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_mkMarkdownDocCommentFrom___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__2_value_aux_1),((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_mkMarkdownDocCommentFrom___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__2_value_aux_2),((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__1_value),LEAN_SCALAR_PTR_LITERAL(181, 50, 60, 220, 73, 28, 0, 197)}};
static const lean_object* l_Lean_mkMarkdownDocCommentFrom___closed__2 = (const lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__2_value;
static const lean_string_object l_Lean_mkMarkdownDocCommentFrom___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-/"};
static const lean_object* l_Lean_mkMarkdownDocCommentFrom___closed__3 = (const lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__3_value;
static const lean_string_object l_Lean_mkMarkdownDocCommentFrom___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_mkMarkdownDocCommentFrom___closed__4 = (const lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__4_value;
static const lean_ctor_object l_Lean_mkMarkdownDocCommentFrom___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_mkMarkdownDocCommentFrom___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__5_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_mkMarkdownDocCommentFrom___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__5_value_aux_1),((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_mkMarkdownDocCommentFrom___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__5_value_aux_2),((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__4_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_mkMarkdownDocCommentFrom___closed__5 = (const lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__5_value;
static const lean_string_object l_Lean_mkMarkdownDocCommentFrom___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "/--"};
static const lean_object* l_Lean_mkMarkdownDocCommentFrom___closed__6 = (const lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocComment(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkCIdentFrom___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_internal"};
static const lean_object* l_Lean_mkCIdentFrom___closed__0 = (const lean_object*)&l_Lean_mkCIdentFrom___closed__0_value;
static const lean_ctor_object l_Lean_mkCIdentFrom___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCIdentFrom___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 131, 204, 40, 20, 233, 244, 88)}};
static const lean_object* l_Lean_mkCIdentFrom___closed__1 = (const lean_object*)&l_Lean_mkCIdentFrom___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCIdent(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIdent(lean_object*);
static const lean_string_object l_Lean_mkGroupNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_mkGroupNode___closed__0 = (const lean_object*)&l_Lean_mkGroupNode___closed__0_value;
static const lean_ctor_object l_Lean_mkGroupNode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkGroupNode___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_mkGroupNode___closed__1 = (const lean_object*)&l_Lean_mkGroupNode___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkGroupNode(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_mkSepArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_mkSepArray___closed__0 = (const lean_object*)&l_Lean_mkSepArray___closed__0_value;
static const lean_ctor_object l_Lean_mkSepArray___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkSepArray___closed__0_value)}};
static const lean_object* l_Lean_mkSepArray___closed__1 = (const lean_object*)&l_Lean_mkSepArray___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkSepArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkSepArray___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkOptionalNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_mkOptionalNode___closed__0 = (const lean_object*)&l_Lean_mkOptionalNode___closed__0_value;
static const lean_ctor_object l_Lean_mkOptionalNode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkOptionalNode___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_mkOptionalNode___closed__1 = (const lean_object*)&l_Lean_mkOptionalNode___closed__1_value;
static const lean_ctor_object l_Lean_mkOptionalNode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_mkOptionalNode___closed__1_value),((lean_object*)&l_Lean_mkSepArray___closed__0_value)}};
static const lean_object* l_Lean_mkOptionalNode___closed__2 = (const lean_object*)&l_Lean_mkOptionalNode___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_mkOptionalNode(lean_object*);
static const lean_string_object l_Lean_mkHole___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Lean_mkHole___closed__0 = (const lean_object*)&l_Lean_mkHole___closed__0_value;
static const lean_ctor_object l_Lean_mkHole___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_mkHole___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkHole___closed__1_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_mkHole___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkHole___closed__1_value_aux_1),((lean_object*)&l_Lean_expandMacros___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_mkHole___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkHole___closed__1_value_aux_2),((lean_object*)&l_Lean_mkHole___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_mkHole___closed__1 = (const lean_object*)&l_Lean_mkHole___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkHole(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkHole___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Syntax_SepArray_ofElems___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Syntax_SepArray_ofElems___closed__0 = (const lean_object*)&l_Lean_Syntax_SepArray_ofElems___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_SepArray_ofElems___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_mkOptionalNode___closed__1_value),((lean_object*)&l_Lean_Syntax_SepArray_ofElems___closed__0_value)}};
static const lean_object* l_Lean_Syntax_SepArray_ofElems___closed__1 = (const lean_object*)&l_Lean_Syntax_SepArray_ofElems___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayTSepArray(lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_mkApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Syntax_mkApp___closed__0 = (const lean_object*)&l_Lean_Syntax_mkApp___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_mkApp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Syntax_mkApp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_mkApp___closed__1_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Syntax_mkApp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_mkApp___closed__1_value_aux_1),((lean_object*)&l_Lean_expandMacros___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Syntax_mkApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_mkApp___closed__1_value_aux_2),((lean_object*)&l_Lean_Syntax_mkApp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Lean_Syntax_mkApp___closed__1 = (const lean_object*)&l_Lean_Syntax_mkApp___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkApp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCApp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkLit(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_mkCharLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "char"};
static const lean_object* l_Lean_Syntax_mkCharLit___closed__0 = (const lean_object*)&l_Lean_Syntax_mkCharLit___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_mkCharLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkCharLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 243, 213, 66, 253, 140, 152, 232)}};
static const lean_object* l_Lean_Syntax_mkCharLit___closed__1 = (const lean_object*)&l_Lean_Syntax_mkCharLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_mkStrLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Syntax_mkStrLit___closed__0 = (const lean_object*)&l_Lean_Syntax_mkStrLit___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_mkStrLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkStrLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Syntax_mkStrLit___closed__1 = (const lean_object*)&l_Lean_Syntax_mkStrLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkStrLit(lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_mkNumLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Syntax_mkNumLit___closed__0 = (const lean_object*)&l_Lean_Syntax_mkNumLit___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_mkNumLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkNumLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Syntax_mkNumLit___closed__1 = (const lean_object*)&l_Lean_Syntax_mkNumLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNumLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_mkScientificLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "scientific"};
static const lean_object* l_Lean_Syntax_mkScientificLit___closed__0 = (const lean_object*)&l_Lean_Syntax_mkScientificLit___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_mkScientificLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkScientificLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(219, 104, 254, 176, 65, 57, 101, 179)}};
static const lean_object* l_Lean_Syntax_mkScientificLit___closed__1 = (const lean_object*)&l_Lean_Syntax_mkScientificLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkScientificLit(lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_mkNameLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_Syntax_mkNameLit___closed__0 = (const lean_object*)&l_Lean_Syntax_mkNameLit___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_mkNameLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkNameLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l_Lean_Syntax_mkNameLit___closed__1 = (const lean_object*)&l_Lean_Syntax_mkNameLit___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNameLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_decode_decimal_lit(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Syntax_decodeNatLitVal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_decodeNatLitVal_x3f___closed__0 = (const lean_object*)&l_Lean_Syntax_decodeNatLitVal_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNatLitVal_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Syntax_isFieldIdx_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fieldIdx"};
static const lean_object* l_Lean_Syntax_isFieldIdx_x3f___closed__0 = (const lean_object*)&l_Lean_Syntax_isFieldIdx_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_isFieldIdx_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_isFieldIdx_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 141, 165, 29, 238, 211, 61, 163)}};
static const lean_object* l_Lean_Syntax_isFieldIdx_x3f___closed__1 = (const lean_object*)&l_Lean_Syntax_isFieldIdx_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isIdOrAtom_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed__const__1;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed__const__2;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed__const__3;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed__const__4;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed__const__5;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed__const__6;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_decodeStringGap___lam__0(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Syntax_decodeStringGap___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_decodeStringGap___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_decodeStringGap___closed__0 = (const lean_object*)&l_Lean_Syntax_decodeStringGap___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeByteStrLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeByteStrLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isByteStrLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isByteStrLit_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(uint32_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(uint32_t, uint32_t, uint32_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(uint8_t, uint8_t, uint32_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2;
static lean_once_cell_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_splitNameLit(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Init.Meta.Defs"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Substring.Raw.toName"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_toName(lean_object*);
LEAN_EXPORT lean_object* l_String_toName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNameLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_hasArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_hasArgs___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_isAtom(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isAtom___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_isToken(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isToken___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_isNone(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isNone___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_findAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_find_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat___boxed(lean_object*);
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hexnum"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__0_value;
static const lean_ctor_object l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 252, 51, 178, 203, 245, 189, 159)}};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId___boxed(lean_object*);
static const lean_ctor_object l_Lean_TSyntax_getScientific___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_TSyntax_getScientific___closed__0 = (const lean_object*)&l_Lean_TSyntax_getScientific___closed__0_value;
static const lean_ctor_object l_Lean_TSyntax_getScientific___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_TSyntax_getScientific___closed__0_value)}};
static const lean_object* l_Lean_TSyntax_getScientific___closed__1 = (const lean_object*)&l_Lean_TSyntax_getScientific___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Lean_TSyntax_getChar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getChar___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getByteArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getByteArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instQuoteTermMkStr1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_instQuoteTermMkStr1___closed__0 = (const lean_object*)&l_Lean_instQuoteTermMkStr1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instQuoteTermMkStr1 = (const lean_object*)&l_Lean_instQuoteTermMkStr1___closed__0_value;
static const lean_string_object l_Lean_instQuoteBoolMkStr1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___closed__0 = (const lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__0_value;
static const lean_string_object l_Lean_instQuoteBoolMkStr1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___closed__1 = (const lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_instQuoteBoolMkStr1___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_instQuoteBoolMkStr1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___closed__2 = (const lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_instQuoteBoolMkStr1___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___closed__3;
static const lean_string_object l_Lean_instQuoteBoolMkStr1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___closed__4 = (const lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_instQuoteBoolMkStr1___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_instQuoteBoolMkStr1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__5_value_aux_0),((lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___closed__5 = (const lean_object*)&l_Lean_instQuoteBoolMkStr1___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_instQuoteBoolMkStr1___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___closed__6;
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instQuoteBoolMkStr1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instQuoteBoolMkStr1___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instQuoteBoolMkStr1___closed__0 = (const lean_object*)&l_Lean_instQuoteBoolMkStr1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instQuoteBoolMkStr1 = (const lean_object*)&l_Lean_instQuoteBoolMkStr1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0(uint32_t);
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instQuoteCharCharLitKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instQuoteCharCharLitKind___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instQuoteCharCharLitKind___closed__0 = (const lean_object*)&l_Lean_instQuoteCharCharLitKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instQuoteCharCharLitKind = (const lean_object*)&l_Lean_instQuoteCharCharLitKind___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instQuoteStringStrLitKind___lam__0(lean_object*);
static const lean_closure_object l_Lean_instQuoteStringStrLitKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instQuoteStringStrLitKind___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instQuoteStringStrLitKind___closed__0 = (const lean_object*)&l_Lean_instQuoteStringStrLitKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instQuoteStringStrLitKind = (const lean_object*)&l_Lean_instQuoteStringStrLitKind___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instQuoteNatNumLitKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instQuoteNatNumLitKind___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instQuoteNatNumLitKind___closed__0 = (const lean_object*)&l_Lean_instQuoteNatNumLitKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instQuoteNatNumLitKind = (const lean_object*)&l_Lean_instQuoteNatNumLitKind___closed__0_value;
static const lean_string_object l_Lean_instQuoteRawMkStr1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_Lean_instQuoteRawMkStr1___lam__0___closed__0 = (const lean_object*)&l_Lean_instQuoteRawMkStr1___lam__0___closed__0_value;
static const lean_string_object l_Lean_instQuoteRawMkStr1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "toRawSubstring'"};
static const lean_object* l_Lean_instQuoteRawMkStr1___lam__0___closed__1 = (const lean_object*)&l_Lean_instQuoteRawMkStr1___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_instQuoteRawMkStr1___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instQuoteRawMkStr1___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_ctor_object l_Lean_instQuoteRawMkStr1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instQuoteRawMkStr1___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_instQuoteRawMkStr1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(190, 31, 121, 163, 121, 213, 247, 150)}};
static const lean_object* l_Lean_instQuoteRawMkStr1___lam__0___closed__2 = (const lean_object*)&l_Lean_instQuoteRawMkStr1___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_instQuoteRawMkStr1___lam__0(lean_object*);
static const lean_closure_object l_Lean_instQuoteRawMkStr1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instQuoteRawMkStr1___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instQuoteRawMkStr1___closed__0 = (const lean_object*)&l_Lean_instQuoteRawMkStr1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instQuoteRawMkStr1 = (const lean_object*)&l_Lean_instQuoteRawMkStr1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_object*, lean_object*);
static const lean_string_object l_Lean_quoteNameMk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Name"};
static const lean_object* l_Lean_quoteNameMk___closed__0 = (const lean_object*)&l_Lean_quoteNameMk___closed__0_value;
static const lean_string_object l_Lean_quoteNameMk___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "anonymous"};
static const lean_object* l_Lean_quoteNameMk___closed__1 = (const lean_object*)&l_Lean_quoteNameMk___closed__1_value;
static const lean_ctor_object l_Lean_quoteNameMk___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_quoteNameMk___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_quoteNameMk___closed__2_value_aux_0),((lean_object*)&l_Lean_quoteNameMk___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_ctor_object l_Lean_quoteNameMk___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_quoteNameMk___closed__2_value_aux_1),((lean_object*)&l_Lean_quoteNameMk___closed__1_value),LEAN_SCALAR_PTR_LITERAL(155, 163, 3, 148, 15, 163, 84, 121)}};
static const lean_object* l_Lean_quoteNameMk___closed__2 = (const lean_object*)&l_Lean_quoteNameMk___closed__2_value;
static lean_once_cell_t l_Lean_quoteNameMk___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_quoteNameMk___closed__3;
static const lean_string_object l_Lean_quoteNameMk___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mkStr"};
static const lean_object* l_Lean_quoteNameMk___closed__4 = (const lean_object*)&l_Lean_quoteNameMk___closed__4_value;
static const lean_ctor_object l_Lean_quoteNameMk___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_quoteNameMk___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_quoteNameMk___closed__5_value_aux_0),((lean_object*)&l_Lean_quoteNameMk___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_ctor_object l_Lean_quoteNameMk___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_quoteNameMk___closed__5_value_aux_1),((lean_object*)&l_Lean_quoteNameMk___closed__4_value),LEAN_SCALAR_PTR_LITERAL(66, 239, 13, 154, 0, 241, 98, 75)}};
static const lean_object* l_Lean_quoteNameMk___closed__5 = (const lean_object*)&l_Lean_quoteNameMk___closed__5_value;
static const lean_string_object l_Lean_quoteNameMk___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mkNum"};
static const lean_object* l_Lean_quoteNameMk___closed__6 = (const lean_object*)&l_Lean_quoteNameMk___closed__6_value;
static const lean_ctor_object l_Lean_quoteNameMk___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_quoteNameMk___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_quoteNameMk___closed__7_value_aux_0),((lean_object*)&l_Lean_quoteNameMk___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_ctor_object l_Lean_quoteNameMk___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_quoteNameMk___closed__7_value_aux_1),((lean_object*)&l_Lean_quoteNameMk___closed__6_value),LEAN_SCALAR_PTR_LITERAL(247, 141, 7, 17, 149, 107, 178, 15)}};
static const lean_object* l_Lean_quoteNameMk___closed__7 = (const lean_object*)&l_Lean_quoteNameMk___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_quoteNameMk(lean_object*);
static const lean_string_object l_Lean_instQuoteNameMkStr1___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "quotedName"};
static const lean_object* l_Lean_instQuoteNameMkStr1___private__1___closed__0 = (const lean_object*)&l_Lean_instQuoteNameMkStr1___private__1___closed__0_value;
static const lean_ctor_object l_Lean_instQuoteNameMkStr1___private__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instQuoteNameMkStr1___private__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instQuoteNameMkStr1___private__1___closed__1_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_instQuoteNameMkStr1___private__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instQuoteNameMkStr1___private__1___closed__1_value_aux_1),((lean_object*)&l_Lean_expandMacros___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_instQuoteNameMkStr1___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instQuoteNameMkStr1___private__1___closed__1_value_aux_2),((lean_object*)&l_Lean_instQuoteNameMkStr1___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 120, 158, 75, 195, 162, 2, 130)}};
static const lean_object* l_Lean_instQuoteNameMkStr1___private__1___closed__1 = (const lean_object*)&l_Lean_instQuoteNameMkStr1___private__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___private__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___lam__0(lean_object*);
static const lean_closure_object l_Lean_instQuoteNameMkStr1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instQuoteNameMkStr1___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instQuoteNameMkStr1___closed__0 = (const lean_object*)&l_Lean_instQuoteNameMkStr1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instQuoteNameMkStr1 = (const lean_object*)&l_Lean_instQuoteNameMkStr1___closed__0_value;
static const lean_string_object l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prod"};
static const lean_object* l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 121, 37, 123, 104, 28, 189, 89)}};
static const lean_object* l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__0_value;
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__1 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3;
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__4 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__0_value;
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mkArray"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__1 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toArray"};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__0 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 54, 189, 64, 249, 49, 198, 116)}};
static const lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1 = (const lean_object*)&l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1(lean_object*, lean_object*);
static const lean_string_object l_Lean_Option_hasQuote___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l_Lean_Option_hasQuote___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_Option_hasQuote___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_Option_hasQuote___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Option_hasQuote___redArg___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Option_hasQuote___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* l_Lean_Option_hasQuote___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Option_hasQuote___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Option_hasQuote___redArg___lam__0___closed__3;
static const lean_string_object l_Lean_Option_hasQuote___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "some"};
static const lean_object* l_Lean_Option_hasQuote___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Option_hasQuote___redArg___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Option_hasQuote___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__5_value_aux_0),((lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(89, 148, 40, 55, 221, 242, 231, 67)}};
static const lean_object* l_Lean_Option_hasQuote___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_evalPrec___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalPrec___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_evalPrec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_evalPrec___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_evalPrec___closed__0 = (const lean_object*)&l_Lean_evalPrec___closed__0_value;
static const lean_string_object l_Lean_evalPrec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unexpected precedence"};
static const lean_object* l_Lean_evalPrec___closed__1 = (const lean_object*)&l_Lean_evalPrec___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_evalPrec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalPrec___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_evalPrio___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "unexpected priority"};
static const lean_object* l_Lean_evalPrio___closed__0 = (const lean_object*)&l_Lean_evalPrio___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_evalPrio(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalPrio___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalOptPrio(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalOptPrio___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_getSepElems___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_getSepElems___redArg___closed__0 = (const lean_object*)&l_Array_getSepElems___redArg___closed__0_value;
static const lean_closure_object l_Array_getSepElems___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_getSepElems___redArg___closed__1 = (const lean_object*)&l_Array_getSepElems___redArg___closed__1_value;
static const lean_closure_object l_Array_getSepElems___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_getSepElems___redArg___closed__2 = (const lean_object*)&l_Array_getSepElems___redArg___closed__2_value;
static const lean_closure_object l_Array_getSepElems___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_getSepElems___redArg___closed__3 = (const lean_object*)&l_Array_getSepElems___redArg___closed__3_value;
static const lean_closure_object l_Array_getSepElems___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_getSepElems___redArg___closed__4 = (const lean_object*)&l_Array_getSepElems___redArg___closed__4_value;
static const lean_closure_object l_Array_getSepElems___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_getSepElems___redArg___closed__5 = (const lean_object*)&l_Array_getSepElems___redArg___closed__5_value;
static const lean_closure_object l_Array_getSepElems___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_getSepElems___redArg___closed__6 = (const lean_object*)&l_Array_getSepElems___redArg___closed__6_value;
static const lean_closure_object l_Array_getSepElems___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_getSepElems___redArg___closed__7 = (const lean_object*)&l_Array_getSepElems___redArg___closed__7_value;
static const lean_ctor_object l_Array_getSepElems___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_getSepElems___redArg___closed__1_value),((lean_object*)&l_Array_getSepElems___redArg___closed__2_value)}};
static const lean_object* l_Array_getSepElems___redArg___closed__8 = (const lean_object*)&l_Array_getSepElems___redArg___closed__8_value;
static const lean_ctor_object l_Array_getSepElems___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_getSepElems___redArg___closed__8_value),((lean_object*)&l_Array_getSepElems___redArg___closed__3_value),((lean_object*)&l_Array_getSepElems___redArg___closed__4_value),((lean_object*)&l_Array_getSepElems___redArg___closed__5_value),((lean_object*)&l_Array_getSepElems___redArg___closed__6_value)}};
static const lean_object* l_Array_getSepElems___redArg___closed__9 = (const lean_object*)&l_Array_getSepElems___redArg___closed__9_value;
static const lean_ctor_object l_Array_getSepElems___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_getSepElems___redArg___closed__9_value),((lean_object*)&l_Array_getSepElems___redArg___closed__7_value)}};
static const lean_object* l_Array_getSepElems___redArg___closed__10 = (const lean_object*)&l_Array_getSepElems___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_getSepElems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterSepElemsM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_filterSepElems___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterSepElems___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterSepElems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterSepElems___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapSepElemsM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapSepElems___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapSepElems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapSepElems___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Syntax_instEmptyCollectionSepArray___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___closed__0;
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0;
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg();
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArrayTSyntaxArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg();
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___boxed(lean_object*);
static const lean_string_object l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "declId"};
static const lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__0 = (const lean_object*)&l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1_value_aux_1),((lean_object*)&l_Lean_mkMarkdownDocCommentFrom___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1_value_aux_2),((lean_object*)&l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 92, 136, 33, 216, 98, 92, 25)}};
static const lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1 = (const lean_object*)&l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0(lean_object*);
static const lean_closure_object l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___closed__0 = (const lean_object*)&l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil = (const lean_object*)&l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instCoeTermTSyntaxConsSyntaxNodeKindMkStr4Nil = (const lean_object*)&l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(lean_object*);
static const lean_string_object l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "interpolatedStrLitKind"};
static const lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__0 = (const lean_object*)&l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 181, 130, 246, 88, 58, 26, 43)}};
static const lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__1 = (const lean_object*)&l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_++_"};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__0 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 69, 86, 178, 149, 48, 216, 23)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__1 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__1_value;
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "++"};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__2 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_TSyntax_expandInterpolatedStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_TSyntax_expandInterpolatedStr___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__0 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__0_value;
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "typeAscription"};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__1 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__1_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__2_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__2_value_aux_1),((lean_object*)&l_Lean_expandMacros___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__2_value_aux_2),((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(247, 209, 88, 141, 5, 195, 49, 74)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__2 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__2_value;
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__3 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__3_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__4_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__4_value_aux_1),((lean_object*)&l_Lean_expandMacros___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__4_value_aux_2),((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__4 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__4_value;
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__5 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__5_value;
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__6 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__6_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__6_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__7 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__7_value;
static lean_once_cell_t l_Lean_TSyntax_expandInterpolatedStr___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__8;
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "TSyntax"};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__9 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__9_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__10_value_aux_0),((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__9_value),LEAN_SCALAR_PTR_LITERAL(208, 86, 51, 178, 37, 75, 0, 6)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__10 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__10_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__10_value)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__11 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__11_value;
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Compat"};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__12 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__12_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__13_value_aux_0),((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__9_value),LEAN_SCALAR_PTR_LITERAL(208, 86, 51, 178, 37, 75, 0, 6)}};
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__13_value_aux_1),((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__12_value),LEAN_SCALAR_PTR_LITERAL(233, 134, 124, 217, 96, 118, 79, 86)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__13 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__13_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__13_value)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__14 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__14_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__15 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__15_value;
static const lean_ctor_object l_Lean_TSyntax_expandInterpolatedStr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__11_value),((lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__15_value)}};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__16 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__16_value;
static const lean_string_object l_Lean_TSyntax_expandInterpolatedStr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_TSyntax_expandInterpolatedStr___closed__17 = (const lean_object*)&l_Lean_TSyntax_expandInterpolatedStr___closed__17_value;
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_instReprTransparencyMode_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.TransparencyMode.all"};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__0 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instReprTransparencyMode_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__0_value)}};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__1 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__1_value;
static const lean_string_object l_Lean_Meta_instReprTransparencyMode_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Meta.TransparencyMode.default"};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__2 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__2_value;
static const lean_ctor_object l_Lean_Meta_instReprTransparencyMode_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__2_value)}};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__3 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__3_value;
static const lean_string_object l_Lean_Meta_instReprTransparencyMode_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Meta.TransparencyMode.reducible"};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__4 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__4_value;
static const lean_ctor_object l_Lean_Meta_instReprTransparencyMode_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__4_value)}};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__5 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__5_value;
static const lean_string_object l_Lean_Meta_instReprTransparencyMode_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Meta.TransparencyMode.instances"};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__6 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__6_value;
static const lean_ctor_object l_Lean_Meta_instReprTransparencyMode_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__6_value)}};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__7 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__7_value;
static const lean_string_object l_Lean_Meta_instReprTransparencyMode_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.TransparencyMode.none"};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__8 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__8_value;
static const lean_ctor_object l_Lean_Meta_instReprTransparencyMode_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__8_value)}};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__9 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__9_value;
static const lean_string_object l_Lean_Meta_instReprTransparencyMode_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.TransparencyMode.implicit"};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__10 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__10_value;
static const lean_ctor_object l_Lean_Meta_instReprTransparencyMode_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__10_value)}};
static const lean_object* l_Lean_Meta_instReprTransparencyMode_repr___closed__11 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode_repr___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReprTransparencyMode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReprTransparencyMode_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReprTransparencyMode___closed__0 = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReprTransparencyMode = (const lean_object*)&l_Lean_Meta_instReprTransparencyMode___closed__0_value;
static const lean_string_object l_Lean_Meta_instReprEtaStructMode_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Meta.EtaStructMode.all"};
static const lean_object* l_Lean_Meta_instReprEtaStructMode_repr___closed__0 = (const lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instReprEtaStructMode_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__0_value)}};
static const lean_object* l_Lean_Meta_instReprEtaStructMode_repr___closed__1 = (const lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__1_value;
static const lean_string_object l_Lean_Meta_instReprEtaStructMode_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Meta.EtaStructMode.notClasses"};
static const lean_object* l_Lean_Meta_instReprEtaStructMode_repr___closed__2 = (const lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__2_value;
static const lean_ctor_object l_Lean_Meta_instReprEtaStructMode_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__2_value)}};
static const lean_object* l_Lean_Meta_instReprEtaStructMode_repr___closed__3 = (const lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__3_value;
static const lean_string_object l_Lean_Meta_instReprEtaStructMode_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Meta.EtaStructMode.none"};
static const lean_object* l_Lean_Meta_instReprEtaStructMode_repr___closed__4 = (const lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__4_value;
static const lean_ctor_object l_Lean_Meta_instReprEtaStructMode_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__4_value)}};
static const lean_object* l_Lean_Meta_instReprEtaStructMode_repr___closed__5 = (const lean_object*)&l_Lean_Meta_instReprEtaStructMode_repr___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReprEtaStructMode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReprEtaStructMode_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReprEtaStructMode___closed__0 = (const lean_object*)&l_Lean_Meta_instReprEtaStructMode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReprEtaStructMode = (const lean_object*)&l_Lean_Meta_instReprEtaStructMode___closed__0_value;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zeta"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__2_value),((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__4;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "beta"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__6_value;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "eta"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__8_value;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "etaStruct"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__9_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__10_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__11;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "iota"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__12_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__12_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__13_value;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__14_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__15_value;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__16 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__16_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__17 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__17_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__18;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "autoUnfold"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__19 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__19_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__19_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__20 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__20_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__21;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "failIfUnchanged"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__22 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__22_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__22_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__23 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__23_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__24;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "unfoldPartialApp"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__25 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__25_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__25_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__26 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__26_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__27;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "zetaDelta"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__28 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__28_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__28_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__29 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__29_value;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "index"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__30 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__30_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__30_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__31 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__31_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__32;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "zetaUnused"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__33 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__33_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__33_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__34 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__34_value;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "zetaHave"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__35 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__35_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__35_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__36 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__36_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__37;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "locals"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__38 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__38_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__38_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__39 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__39_value;
static const lean_string_object l_Lean_Meta_instReprConfig_repr___redArg___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instances"};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__40 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__40_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig_repr___redArg___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__40_value)}};
static const lean_object* l_Lean_Meta_instReprConfig_repr___redArg___closed__41 = (const lean_object*)&l_Lean_Meta_instReprConfig_repr___redArg___closed__41_value;
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReprConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReprConfig_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReprConfig___closed__0 = (const lean_object*)&l_Lean_Meta_instReprConfig___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReprConfig = (const lean_object*)&l_Lean_Meta_instReprConfig___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Option_hasQuote___redArg___lam__0___closed__1_value)}};
static const lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__0_value;
static const lean_string_object l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__1_value;
static const lean_ctor_object l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__1_value)}};
static const lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "maxSteps"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__2_value),((lean_object*)&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "maxDischargeDepth"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "contextual"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__8_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "memoize"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__9_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__10_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "singlePass"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__12_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__12_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__13_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "arith"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__14_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__15_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "dsimp"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__16 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__16_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__17 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__17_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ground"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__18 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__18_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__18_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__19 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__19_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "implicitDefEqProofs"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__20 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__20_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__20_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__21 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__21_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "catchRuntime"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__23 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__23_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__23_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__24 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__24_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letToHave"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__26 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__26_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__26_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__27 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__27_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "congrConsts"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__28 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__28_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__28_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__29 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__29_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "bitVecOfNat"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__31 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__31_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__31_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__32 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__32_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "warnExponents"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__33 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__33_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__33_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__34 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__34_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "suggestions"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__36 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__36_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__36_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__37 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__37_value;
static const lean_string_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "maxSuggestions"};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__38 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__38_value;
static const lean_ctor_object l_Lean_Meta_instReprConfig__1_repr___redArg___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__38_value)}};
static const lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__39 = (const lean_object*)&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__39_value;
static lean_once_cell_t l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40;
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReprConfig__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReprConfig__1_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReprConfig__1___closed__0 = (const lean_object*)&l_Lean_Meta_instReprConfig__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReprConfig__1 = (const lean_object*)&l_Lean_Meta_instReprConfig__1___closed__0_value;
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_isAll(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_isAll___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_Tactic_getConfigItems___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Parser_Tactic_getConfigItems___closed__1 = (const lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__1_value;
static const lean_string_object l_Lean_Parser_Tactic_getConfigItems___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Parser_Tactic_getConfigItems___closed__0 = (const lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__0_value;
static const lean_ctor_object l_Lean_Parser_Tactic_getConfigItems___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_Tactic_getConfigItems___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__2_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_Tactic_getConfigItems___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__2_value_aux_1),((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_Tactic_getConfigItems___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__2_value_aux_2),((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__1_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Parser_Tactic_getConfigItems___closed__2 = (const lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__2_value;
static const lean_string_object l_Lean_Parser_Tactic_getConfigItems___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "config"};
static const lean_object* l_Lean_Parser_Tactic_getConfigItems___closed__3 = (const lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__3_value;
static const lean_ctor_object l_Lean_Parser_Tactic_getConfigItems___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_expandMacros___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_Tactic_getConfigItems___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__4_value_aux_0),((lean_object*)&l_Lean_expandMacros___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_Tactic_getConfigItems___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__4_value_aux_1),((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_Tactic_getConfigItems___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__4_value_aux_2),((lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__3_value),LEAN_SCALAR_PTR_LITERAL(230, 254, 59, 95, 54, 234, 162, 220)}};
static const lean_object* l_Lean_Parser_Tactic_getConfigItems___closed__4 = (const lean_object*)&l_Lean_Parser_Tactic_getConfigItems___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_getConfigItems(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_mkOptConfig(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_appendConfig(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_version_getMajor___boxed(lean_object* v_u_2_){
_start:
{
lean_object* v_res_3_; 
v_res_3_ = lean_version_get_major(v_u_2_);
return v_res_3_;
}
}
static lean_object* _init_l_Lean_version_major___closed__0(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_box(0);
v___x_5_ = lean_version_get_major(v___x_4_);
return v___x_5_;
}
}
static lean_object* _init_l_Lean_version_major(void){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_obj_once(&l_Lean_version_major___closed__0, &l_Lean_version_major___closed__0_once, _init_l_Lean_version_major___closed__0);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_version_getMinor___boxed(lean_object* v_u_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = lean_version_get_minor(v_u_8_);
return v_res_9_;
}
}
static lean_object* _init_l_Lean_version_minor___closed__0(void){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_10_ = lean_box(0);
v___x_11_ = lean_version_get_minor(v___x_10_);
return v___x_11_;
}
}
static lean_object* _init_l_Lean_version_minor(void){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = lean_obj_once(&l_Lean_version_minor___closed__0, &l_Lean_version_minor___closed__0_once, _init_l_Lean_version_minor___closed__0);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_version_getPatch___boxed(lean_object* v_u_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = lean_version_get_patch(v_u_14_);
return v_res_15_;
}
}
static lean_object* _init_l_Lean_version_patch___closed__0(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_box(0);
v___x_17_ = lean_version_get_patch(v___x_16_);
return v___x_17_;
}
}
static lean_object* _init_l_Lean_version_patch(void){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = lean_obj_once(&l_Lean_version_patch___closed__0, &l_Lean_version_patch___closed__0_once, _init_l_Lean_version_patch___closed__0);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_getGithash___boxed(lean_object* v_u_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = lean_get_githash(v_u_20_);
return v_res_21_;
}
}
static lean_object* _init_l_Lean_githash___closed__0(void){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_22_ = lean_box(0);
v___x_23_ = lean_get_githash(v___x_22_);
return v___x_23_;
}
}
static lean_object* _init_l_Lean_githash(void){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = lean_obj_once(&l_Lean_githash___closed__0, &l_Lean_githash___closed__0_once, _init_l_Lean_githash___closed__0);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_version_getIsRelease___boxed(lean_object* v_u_26_){
_start:
{
uint8_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = lean_version_get_is_release(v_u_26_);
v_r_28_ = lean_box(v_res_27_);
return v_r_28_;
}
}
static uint8_t _init_l_Lean_version_isRelease___closed__0(void){
_start:
{
lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_29_ = lean_box(0);
v___x_30_ = lean_version_get_is_release(v___x_29_);
return v___x_30_;
}
}
static uint8_t _init_l_Lean_version_isRelease(void){
_start:
{
uint8_t v___x_31_; 
v___x_31_ = lean_uint8_once(&l_Lean_version_isRelease___closed__0, &l_Lean_version_isRelease___closed__0_once, _init_l_Lean_version_isRelease___closed__0);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_version_getSpecialDesc___boxed(lean_object* v_u_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = lean_version_get_special_desc(v_u_33_);
return v_res_34_;
}
}
static lean_object* _init_l_Lean_version_specialDesc___closed__0(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = lean_box(0);
v___x_36_ = lean_version_get_special_desc(v___x_35_);
return v___x_36_;
}
}
static lean_object* _init_l_Lean_version_specialDesc(void){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lean_obj_once(&l_Lean_version_specialDesc___closed__0, &l_Lean_version_specialDesc___closed__0_once, _init_l_Lean_version_specialDesc___closed__0);
return v___x_37_;
}
}
static lean_object* _init_l_Lean_versionStringCore___closed__0(void){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = l_Lean_version_major;
v___x_39_ = l_Nat_reprFast(v___x_38_);
return v___x_39_;
}
}
static lean_object* _init_l_Lean_versionStringCore___closed__2(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_41_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_42_ = lean_obj_once(&l_Lean_versionStringCore___closed__0, &l_Lean_versionStringCore___closed__0_once, _init_l_Lean_versionStringCore___closed__0);
v___x_43_ = lean_string_append(v___x_42_, v___x_41_);
return v___x_43_;
}
}
static lean_object* _init_l_Lean_versionStringCore___closed__3(void){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = l_Lean_version_minor;
v___x_45_ = l_Nat_reprFast(v___x_44_);
return v___x_45_;
}
}
static lean_object* _init_l_Lean_versionStringCore___closed__4(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_46_ = lean_obj_once(&l_Lean_versionStringCore___closed__3, &l_Lean_versionStringCore___closed__3_once, _init_l_Lean_versionStringCore___closed__3);
v___x_47_ = lean_obj_once(&l_Lean_versionStringCore___closed__2, &l_Lean_versionStringCore___closed__2_once, _init_l_Lean_versionStringCore___closed__2);
v___x_48_ = lean_string_append(v___x_47_, v___x_46_);
return v___x_48_;
}
}
static lean_object* _init_l_Lean_versionStringCore___closed__5(void){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_49_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_50_ = lean_obj_once(&l_Lean_versionStringCore___closed__4, &l_Lean_versionStringCore___closed__4_once, _init_l_Lean_versionStringCore___closed__4);
v___x_51_ = lean_string_append(v___x_50_, v___x_49_);
return v___x_51_;
}
}
static lean_object* _init_l_Lean_versionStringCore___closed__6(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = l_Lean_version_patch;
v___x_53_ = l_Nat_reprFast(v___x_52_);
return v___x_53_;
}
}
static lean_object* _init_l_Lean_versionStringCore___closed__7(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_54_ = lean_obj_once(&l_Lean_versionStringCore___closed__6, &l_Lean_versionStringCore___closed__6_once, _init_l_Lean_versionStringCore___closed__6);
v___x_55_ = lean_obj_once(&l_Lean_versionStringCore___closed__5, &l_Lean_versionStringCore___closed__5_once, _init_l_Lean_versionStringCore___closed__5);
v___x_56_ = lean_string_append(v___x_55_, v___x_54_);
return v___x_56_;
}
}
static lean_object* _init_l_Lean_versionStringCore(void){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = lean_obj_once(&l_Lean_versionStringCore___closed__7, &l_Lean_versionStringCore___closed__7_once, _init_l_Lean_versionStringCore___closed__7);
return v___x_57_;
}
}
static uint8_t _init_l_Lean_versionString___closed__1(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; uint8_t v___x_61_; 
v___x_59_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_60_ = l_Lean_version_specialDesc;
v___x_61_ = lean_string_dec_eq(v___x_60_, v___x_59_);
return v___x_61_;
}
}
static lean_object* _init_l_Lean_versionString___closed__3(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_63_ = ((lean_object*)(l_Lean_versionString___closed__2));
v___x_64_ = l_Lean_versionStringCore;
v___x_65_ = lean_string_append(v___x_64_, v___x_63_);
return v___x_65_;
}
}
static lean_object* _init_l_Lean_versionString___closed__4(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_66_ = l_Lean_version_specialDesc;
v___x_67_ = lean_obj_once(&l_Lean_versionString___closed__3, &l_Lean_versionString___closed__3_once, _init_l_Lean_versionString___closed__3);
v___x_68_ = lean_string_append(v___x_67_, v___x_66_);
return v___x_68_;
}
}
static lean_object* _init_l_Lean_versionString___closed__6(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_70_ = ((lean_object*)(l_Lean_versionString___closed__5));
v___x_71_ = l_Lean_versionStringCore;
v___x_72_ = lean_string_append(v___x_71_, v___x_70_);
return v___x_72_;
}
}
static lean_object* _init_l_Lean_versionString___closed__7(void){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_73_ = l_Lean_githash;
v___x_74_ = lean_obj_once(&l_Lean_versionString___closed__6, &l_Lean_versionString___closed__6_once, _init_l_Lean_versionString___closed__6);
v___x_75_ = lean_string_append(v___x_74_, v___x_73_);
return v___x_75_;
}
}
static lean_object* _init_l_Lean_versionString(void){
_start:
{
uint8_t v___x_76_; 
v___x_76_ = lean_uint8_once(&l_Lean_versionString___closed__1, &l_Lean_versionString___closed__1_once, _init_l_Lean_versionString___closed__1);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; 
v___x_77_ = lean_obj_once(&l_Lean_versionString___closed__4, &l_Lean_versionString___closed__4_once, _init_l_Lean_versionString___closed__4);
return v___x_77_;
}
else
{
uint8_t v___x_78_; 
v___x_78_ = l_Lean_version_isRelease;
if (v___x_78_ == 0)
{
lean_object* v___x_79_; 
v___x_79_ = lean_obj_once(&l_Lean_versionString___closed__7, &l_Lean_versionString___closed__7_once, _init_l_Lean_versionString___closed__7);
return v___x_79_;
}
else
{
lean_object* v___x_80_; 
v___x_80_ = l_Lean_versionStringCore;
return v___x_80_;
}
}
}
}
static lean_object* _init_l_Lean_toolchain___closed__1(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_84_ = ((lean_object*)(l_Lean_toolchain___closed__0));
v___x_85_ = ((lean_object*)(l_Lean_origin___closed__0));
v___x_86_ = lean_string_append(v___x_85_, v___x_84_);
return v___x_86_;
}
}
static lean_object* _init_l_Lean_toolchain___closed__2(void){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_87_ = l_Lean_version_specialDesc;
v___x_88_ = lean_obj_once(&l_Lean_toolchain___closed__1, &l_Lean_toolchain___closed__1_once, _init_l_Lean_toolchain___closed__1);
v___x_89_ = lean_string_append(v___x_88_, v___x_87_);
return v___x_89_;
}
}
static lean_object* _init_l_Lean_toolchain___closed__4(void){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_91_ = ((lean_object*)(l_Lean_toolchain___closed__3));
v___x_92_ = ((lean_object*)(l_Lean_origin___closed__0));
v___x_93_ = lean_string_append(v___x_92_, v___x_91_);
return v___x_93_;
}
}
static lean_object* _init_l_Lean_toolchain___closed__5(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = l_Lean_versionStringCore;
v___x_95_ = lean_obj_once(&l_Lean_toolchain___closed__4, &l_Lean_toolchain___closed__4_once, _init_l_Lean_toolchain___closed__4);
v___x_96_ = lean_string_append(v___x_95_, v___x_94_);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_toolchain___closed__6(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = ((lean_object*)(l_Lean_versionString___closed__2));
v___x_98_ = lean_obj_once(&l_Lean_toolchain___closed__5, &l_Lean_toolchain___closed__5_once, _init_l_Lean_toolchain___closed__5);
v___x_99_ = lean_string_append(v___x_98_, v___x_97_);
return v___x_99_;
}
}
static lean_object* _init_l_Lean_toolchain___closed__7(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_100_ = l_Lean_version_specialDesc;
v___x_101_ = lean_obj_once(&l_Lean_toolchain___closed__6, &l_Lean_toolchain___closed__6_once, _init_l_Lean_toolchain___closed__6);
v___x_102_ = lean_string_append(v___x_101_, v___x_100_);
return v___x_102_;
}
}
static lean_object* _init_l_Lean_toolchain(void){
_start:
{
lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_103_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_104_ = lean_uint8_once(&l_Lean_versionString___closed__1, &l_Lean_versionString___closed__1_once, _init_l_Lean_versionString___closed__1);
if (v___x_104_ == 0)
{
uint8_t v___x_105_; 
v___x_105_ = l_Lean_version_isRelease;
if (v___x_105_ == 0)
{
lean_object* v___x_106_; 
v___x_106_ = lean_obj_once(&l_Lean_toolchain___closed__2, &l_Lean_toolchain___closed__2_once, _init_l_Lean_toolchain___closed__2);
return v___x_106_;
}
else
{
lean_object* v___x_107_; 
v___x_107_ = lean_obj_once(&l_Lean_toolchain___closed__7, &l_Lean_toolchain___closed__7_once, _init_l_Lean_toolchain___closed__7);
return v___x_107_;
}
}
else
{
uint8_t v___x_108_; 
v___x_108_ = l_Lean_version_isRelease;
if (v___x_108_ == 0)
{
return v___x_103_;
}
else
{
lean_object* v___x_109_; 
v___x_109_ = lean_obj_once(&l_Lean_toolchain___closed__5, &l_Lean_toolchain___closed__5_once, _init_l_Lean_toolchain___closed__5);
return v___x_109_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_isStage0___boxed(lean_object* v_u_111_){
_start:
{
uint8_t v_res_112_; lean_object* v_r_113_; 
v_res_112_ = lean_internal_is_stage0(v_u_111_);
v_r_113_ = lean_box(v_res_112_);
return v_r_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_hasLLVMBackend___boxed(lean_object* v_u_115_){
_start:
{
uint8_t v_res_116_; lean_object* v_r_117_; 
v_res_116_ = lean_internal_has_llvm_backend(v_u_115_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT uint8_t l_Lean_isGreek(uint32_t v_c_118_){
_start:
{
uint32_t v___x_119_; uint8_t v___x_120_; 
v___x_119_ = 913;
v___x_120_ = lean_uint32_dec_le(v___x_119_, v_c_118_);
if (v___x_120_ == 0)
{
return v___x_120_;
}
else
{
uint32_t v___x_121_; uint8_t v___x_122_; 
v___x_121_ = 989;
v___x_122_ = lean_uint32_dec_le(v_c_118_, v___x_121_);
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isGreek___boxed(lean_object* v_c_123_){
_start:
{
uint32_t v_c_boxed_124_; uint8_t v_res_125_; lean_object* v_r_126_; 
v_c_boxed_124_ = lean_unbox_uint32(v_c_123_);
lean_dec(v_c_123_);
v_res_125_ = l_Lean_isGreek(v_c_boxed_124_);
v_r_126_ = lean_box(v_res_125_);
return v_r_126_;
}
}
LEAN_EXPORT uint8_t l_Lean_isLetterLike(uint32_t v_c_127_){
_start:
{
uint32_t v___x_171_; uint8_t v___x_172_; 
v___x_171_ = 945;
v___x_172_ = lean_uint32_dec_le(v___x_171_, v_c_127_);
if (v___x_172_ == 0)
{
goto v___jp_162_;
}
else
{
uint32_t v___x_173_; uint8_t v___x_174_; 
v___x_173_ = 969;
v___x_174_ = lean_uint32_dec_le(v_c_127_, v___x_173_);
if (v___x_174_ == 0)
{
goto v___jp_162_;
}
else
{
uint32_t v___x_175_; uint8_t v___x_176_; 
v___x_175_ = 955;
v___x_176_ = lean_uint32_dec_eq(v_c_127_, v___x_175_);
if (v___x_176_ == 0)
{
return v___x_174_;
}
else
{
goto v___jp_162_;
}
}
}
v___jp_128_:
{
uint32_t v___x_129_; uint8_t v___x_130_; 
v___x_129_ = 256;
v___x_130_ = lean_uint32_dec_le(v___x_129_, v_c_127_);
if (v___x_130_ == 0)
{
return v___x_130_;
}
else
{
uint32_t v___x_131_; uint8_t v___x_132_; 
v___x_131_ = 383;
v___x_132_ = lean_uint32_dec_le(v_c_127_, v___x_131_);
return v___x_132_;
}
}
v___jp_133_:
{
uint32_t v___x_134_; uint8_t v___x_135_; 
v___x_134_ = 192;
v___x_135_ = lean_uint32_dec_le(v___x_134_, v_c_127_);
if (v___x_135_ == 0)
{
goto v___jp_128_;
}
else
{
uint32_t v___x_136_; uint8_t v___x_137_; 
v___x_136_ = 255;
v___x_137_ = lean_uint32_dec_le(v_c_127_, v___x_136_);
if (v___x_137_ == 0)
{
goto v___jp_128_;
}
else
{
uint32_t v___x_138_; uint8_t v___x_139_; 
v___x_138_ = 215;
v___x_139_ = lean_uint32_dec_eq(v_c_127_, v___x_138_);
if (v___x_139_ == 0)
{
uint32_t v___x_140_; uint8_t v___x_141_; 
v___x_140_ = 247;
v___x_141_ = lean_uint32_dec_eq(v_c_127_, v___x_140_);
if (v___x_141_ == 0)
{
return v___x_137_;
}
else
{
goto v___jp_128_;
}
}
else
{
goto v___jp_128_;
}
}
}
}
v___jp_142_:
{
uint32_t v___x_143_; uint8_t v___x_144_; 
v___x_143_ = 119964;
v___x_144_ = lean_uint32_dec_le(v___x_143_, v_c_127_);
if (v___x_144_ == 0)
{
goto v___jp_133_;
}
else
{
uint32_t v___x_145_; uint8_t v___x_146_; 
v___x_145_ = 120223;
v___x_146_ = lean_uint32_dec_le(v_c_127_, v___x_145_);
if (v___x_146_ == 0)
{
goto v___jp_133_;
}
else
{
return v___x_146_;
}
}
}
v___jp_147_:
{
uint32_t v___x_148_; uint8_t v___x_149_; 
v___x_148_ = 8448;
v___x_149_ = lean_uint32_dec_le(v___x_148_, v_c_127_);
if (v___x_149_ == 0)
{
goto v___jp_142_;
}
else
{
uint32_t v___x_150_; uint8_t v___x_151_; 
v___x_150_ = 8527;
v___x_151_ = lean_uint32_dec_le(v_c_127_, v___x_150_);
if (v___x_151_ == 0)
{
goto v___jp_142_;
}
else
{
return v___x_151_;
}
}
}
v___jp_152_:
{
uint32_t v___x_153_; uint8_t v___x_154_; 
v___x_153_ = 7936;
v___x_154_ = lean_uint32_dec_le(v___x_153_, v_c_127_);
if (v___x_154_ == 0)
{
goto v___jp_147_;
}
else
{
uint32_t v___x_155_; uint8_t v___x_156_; 
v___x_155_ = 8190;
v___x_156_ = lean_uint32_dec_le(v_c_127_, v___x_155_);
if (v___x_156_ == 0)
{
goto v___jp_147_;
}
else
{
return v___x_156_;
}
}
}
v___jp_157_:
{
uint32_t v___x_158_; uint8_t v___x_159_; 
v___x_158_ = 970;
v___x_159_ = lean_uint32_dec_le(v___x_158_, v_c_127_);
if (v___x_159_ == 0)
{
goto v___jp_152_;
}
else
{
uint32_t v___x_160_; uint8_t v___x_161_; 
v___x_160_ = 1019;
v___x_161_ = lean_uint32_dec_le(v_c_127_, v___x_160_);
if (v___x_161_ == 0)
{
goto v___jp_152_;
}
else
{
return v___x_161_;
}
}
}
v___jp_162_:
{
uint32_t v___x_163_; uint8_t v___x_164_; 
v___x_163_ = 913;
v___x_164_ = lean_uint32_dec_le(v___x_163_, v_c_127_);
if (v___x_164_ == 0)
{
goto v___jp_157_;
}
else
{
uint32_t v___x_165_; uint8_t v___x_166_; 
v___x_165_ = 937;
v___x_166_ = lean_uint32_dec_le(v_c_127_, v___x_165_);
if (v___x_166_ == 0)
{
goto v___jp_157_;
}
else
{
uint32_t v___x_167_; uint8_t v___x_168_; 
v___x_167_ = 928;
v___x_168_ = lean_uint32_dec_eq(v_c_127_, v___x_167_);
if (v___x_168_ == 0)
{
uint32_t v___x_169_; uint8_t v___x_170_; 
v___x_169_ = 931;
v___x_170_ = lean_uint32_dec_eq(v_c_127_, v___x_169_);
if (v___x_170_ == 0)
{
return v___x_166_;
}
else
{
goto v___jp_157_;
}
}
else
{
goto v___jp_157_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLetterLike___boxed(lean_object* v_c_177_){
_start:
{
uint32_t v_c_boxed_178_; uint8_t v_res_179_; lean_object* v_r_180_; 
v_c_boxed_178_ = lean_unbox_uint32(v_c_177_);
lean_dec(v_c_177_);
v_res_179_ = l_Lean_isLetterLike(v_c_boxed_178_);
v_r_180_ = lean_box(v_res_179_);
return v_r_180_;
}
}
LEAN_EXPORT uint8_t l_Lean_isNumericSubscript(uint32_t v_c_181_){
_start:
{
uint32_t v___x_182_; uint8_t v___x_183_; 
v___x_182_ = 8320;
v___x_183_ = lean_uint32_dec_le(v___x_182_, v_c_181_);
if (v___x_183_ == 0)
{
return v___x_183_;
}
else
{
uint32_t v___x_184_; uint8_t v___x_185_; 
v___x_184_ = 8329;
v___x_185_ = lean_uint32_dec_le(v_c_181_, v___x_184_);
return v___x_185_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isNumericSubscript___boxed(lean_object* v_c_186_){
_start:
{
uint32_t v_c_boxed_187_; uint8_t v_res_188_; lean_object* v_r_189_; 
v_c_boxed_187_ = lean_unbox_uint32(v_c_186_);
lean_dec(v_c_186_);
v_res_188_ = l_Lean_isNumericSubscript(v_c_boxed_187_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
LEAN_EXPORT uint8_t l_Lean_isSubScriptAlnum(uint32_t v_c_190_){
_start:
{
uint32_t v___x_204_; uint8_t v___x_205_; 
v___x_204_ = 8320;
v___x_205_ = lean_uint32_dec_le(v___x_204_, v_c_190_);
if (v___x_205_ == 0)
{
goto v___jp_199_;
}
else
{
uint32_t v___x_206_; uint8_t v___x_207_; 
v___x_206_ = 8329;
v___x_207_ = lean_uint32_dec_le(v_c_190_, v___x_206_);
if (v___x_207_ == 0)
{
goto v___jp_199_;
}
else
{
return v___x_207_;
}
}
v___jp_191_:
{
uint32_t v___x_192_; uint8_t v___x_193_; 
v___x_192_ = 11388;
v___x_193_ = lean_uint32_dec_eq(v_c_190_, v___x_192_);
return v___x_193_;
}
v___jp_194_:
{
uint32_t v___x_195_; uint8_t v___x_196_; 
v___x_195_ = 7522;
v___x_196_ = lean_uint32_dec_le(v___x_195_, v_c_190_);
if (v___x_196_ == 0)
{
goto v___jp_191_;
}
else
{
uint32_t v___x_197_; uint8_t v___x_198_; 
v___x_197_ = 7530;
v___x_198_ = lean_uint32_dec_le(v_c_190_, v___x_197_);
if (v___x_198_ == 0)
{
goto v___jp_191_;
}
else
{
return v___x_198_;
}
}
}
v___jp_199_:
{
uint32_t v___x_200_; uint8_t v___x_201_; 
v___x_200_ = 8336;
v___x_201_ = lean_uint32_dec_le(v___x_200_, v_c_190_);
if (v___x_201_ == 0)
{
goto v___jp_194_;
}
else
{
uint32_t v___x_202_; uint8_t v___x_203_; 
v___x_202_ = 8348;
v___x_203_ = lean_uint32_dec_le(v_c_190_, v___x_202_);
if (v___x_203_ == 0)
{
goto v___jp_194_;
}
else
{
return v___x_203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isSubScriptAlnum___boxed(lean_object* v_c_208_){
_start:
{
uint32_t v_c_boxed_209_; uint8_t v_res_210_; lean_object* v_r_211_; 
v_c_boxed_209_ = lean_unbox_uint32(v_c_208_);
lean_dec(v_c_208_);
v_res_210_ = l_Lean_isSubScriptAlnum(v_c_boxed_209_);
v_r_211_ = lean_box(v_res_210_);
return v_r_211_;
}
}
LEAN_EXPORT uint8_t l_Lean_isIdFirst(uint32_t v_c_212_){
_start:
{
uint32_t v___x_222_; uint8_t v___x_223_; 
v___x_222_ = 65;
v___x_223_ = lean_uint32_dec_le(v___x_222_, v_c_212_);
if (v___x_223_ == 0)
{
goto v___jp_217_;
}
else
{
uint32_t v___x_224_; uint8_t v___x_225_; 
v___x_224_ = 90;
v___x_225_ = lean_uint32_dec_le(v_c_212_, v___x_224_);
if (v___x_225_ == 0)
{
goto v___jp_217_;
}
else
{
return v___x_225_;
}
}
v___jp_213_:
{
uint32_t v___x_214_; uint8_t v___x_215_; 
v___x_214_ = 95;
v___x_215_ = lean_uint32_dec_eq(v_c_212_, v___x_214_);
if (v___x_215_ == 0)
{
uint8_t v___x_216_; 
v___x_216_ = l_Lean_isLetterLike(v_c_212_);
return v___x_216_;
}
else
{
return v___x_215_;
}
}
v___jp_217_:
{
uint32_t v___x_218_; uint8_t v___x_219_; 
v___x_218_ = 97;
v___x_219_ = lean_uint32_dec_le(v___x_218_, v_c_212_);
if (v___x_219_ == 0)
{
goto v___jp_213_;
}
else
{
uint32_t v___x_220_; uint8_t v___x_221_; 
v___x_220_ = 122;
v___x_221_ = lean_uint32_dec_le(v_c_212_, v___x_220_);
if (v___x_221_ == 0)
{
goto v___jp_213_;
}
else
{
return v___x_221_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isIdFirst___boxed(lean_object* v_c_226_){
_start:
{
uint32_t v_c_boxed_227_; uint8_t v_res_228_; lean_object* v_r_229_; 
v_c_boxed_227_ = lean_unbox_uint32(v_c_226_);
lean_dec(v_c_226_);
v_res_228_ = l_Lean_isIdFirst(v_c_boxed_227_);
v_r_229_ = lean_box(v_res_228_);
return v_r_229_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_isAlphaAscii(uint8_t v_c_230_){
_start:
{
uint8_t v___x_236_; uint8_t v___x_237_; 
v___x_236_ = 97;
v___x_237_ = lean_uint8_dec_le(v___x_236_, v_c_230_);
if (v___x_237_ == 0)
{
goto v___jp_231_;
}
else
{
uint8_t v___x_238_; uint8_t v___x_239_; 
v___x_238_ = 122;
v___x_239_ = lean_uint8_dec_le(v_c_230_, v___x_238_);
if (v___x_239_ == 0)
{
goto v___jp_231_;
}
else
{
return v___x_239_;
}
}
v___jp_231_:
{
uint8_t v___x_232_; uint8_t v___x_233_; 
v___x_232_ = 65;
v___x_233_ = lean_uint8_dec_le(v___x_232_, v_c_230_);
if (v___x_233_ == 0)
{
return v___x_233_;
}
else
{
uint8_t v___x_234_; uint8_t v___x_235_; 
v___x_234_ = 90;
v___x_235_ = lean_uint8_dec_le(v_c_230_, v___x_234_);
return v___x_235_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_isAlphaAscii___boxed(lean_object* v_c_240_){
_start:
{
uint8_t v_c_boxed_241_; uint8_t v_res_242_; lean_object* v_r_243_; 
v_c_boxed_241_ = lean_unbox(v_c_240_);
v_res_242_ = l___private_Init_Meta_Defs_0__Lean_isAlphaAscii(v_c_boxed_241_);
v_r_243_ = lean_box(v_res_242_);
return v_r_243_;
}
}
LEAN_EXPORT uint8_t l_Lean_isIdFirstAscii(uint8_t v_c_244_){
_start:
{
uint8_t v___x_253_; uint8_t v___x_254_; 
v___x_253_ = 97;
v___x_254_ = lean_uint8_dec_le(v___x_253_, v_c_244_);
if (v___x_254_ == 0)
{
goto v___jp_248_;
}
else
{
uint8_t v___x_255_; uint8_t v___x_256_; 
v___x_255_ = 122;
v___x_256_ = lean_uint8_dec_le(v_c_244_, v___x_255_);
if (v___x_256_ == 0)
{
goto v___jp_248_;
}
else
{
return v___x_256_;
}
}
v___jp_245_:
{
uint8_t v___x_246_; uint8_t v___x_247_; 
v___x_246_ = 95;
v___x_247_ = lean_uint8_dec_eq(v_c_244_, v___x_246_);
return v___x_247_;
}
v___jp_248_:
{
uint8_t v___x_249_; uint8_t v___x_250_; 
v___x_249_ = 65;
v___x_250_ = lean_uint8_dec_le(v___x_249_, v_c_244_);
if (v___x_250_ == 0)
{
goto v___jp_245_;
}
else
{
uint8_t v___x_251_; uint8_t v___x_252_; 
v___x_251_ = 90;
v___x_252_ = lean_uint8_dec_le(v_c_244_, v___x_251_);
if (v___x_252_ == 0)
{
goto v___jp_245_;
}
else
{
return v___x_252_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isIdFirstAscii___boxed(lean_object* v_c_257_){
_start:
{
uint8_t v_c_boxed_258_; uint8_t v_res_259_; lean_object* v_r_260_; 
v_c_boxed_258_ = lean_unbox(v_c_257_);
v_res_259_ = l_Lean_isIdFirstAscii(v_c_boxed_258_);
v_r_260_ = lean_box(v_res_259_);
return v_r_260_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_isAlphanumAscii(uint8_t v_c_261_){
_start:
{
uint8_t v___x_272_; uint8_t v___x_273_; 
v___x_272_ = 97;
v___x_273_ = lean_uint8_dec_le(v___x_272_, v_c_261_);
if (v___x_273_ == 0)
{
goto v___jp_267_;
}
else
{
uint8_t v___x_274_; uint8_t v___x_275_; 
v___x_274_ = 122;
v___x_275_ = lean_uint8_dec_le(v_c_261_, v___x_274_);
if (v___x_275_ == 0)
{
goto v___jp_267_;
}
else
{
return v___x_275_;
}
}
v___jp_262_:
{
uint8_t v___x_263_; uint8_t v___x_264_; 
v___x_263_ = 48;
v___x_264_ = lean_uint8_dec_le(v___x_263_, v_c_261_);
if (v___x_264_ == 0)
{
return v___x_264_;
}
else
{
uint8_t v___x_265_; uint8_t v___x_266_; 
v___x_265_ = 57;
v___x_266_ = lean_uint8_dec_le(v_c_261_, v___x_265_);
return v___x_266_;
}
}
v___jp_267_:
{
uint8_t v___x_268_; uint8_t v___x_269_; 
v___x_268_ = 65;
v___x_269_ = lean_uint8_dec_le(v___x_268_, v_c_261_);
if (v___x_269_ == 0)
{
goto v___jp_262_;
}
else
{
uint8_t v___x_270_; uint8_t v___x_271_; 
v___x_270_ = 90;
v___x_271_ = lean_uint8_dec_le(v_c_261_, v___x_270_);
if (v___x_271_ == 0)
{
goto v___jp_262_;
}
else
{
return v___x_271_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_isAlphanumAscii___boxed(lean_object* v_c_276_){
_start:
{
uint8_t v_c_boxed_277_; uint8_t v_res_278_; lean_object* v_r_279_; 
v_c_boxed_277_ = lean_unbox(v_c_276_);
v_res_278_ = l___private_Init_Meta_Defs_0__Lean_isAlphanumAscii(v_c_boxed_277_);
v_r_279_ = lean_box(v_res_278_);
return v_r_279_;
}
}
LEAN_EXPORT uint8_t l_Lean_isIdRest(uint32_t v_c_280_){
_start:
{
uint32_t v___x_302_; uint8_t v___x_303_; 
v___x_302_ = 65;
v___x_303_ = lean_uint32_dec_le(v___x_302_, v_c_280_);
if (v___x_303_ == 0)
{
goto v___jp_297_;
}
else
{
uint32_t v___x_304_; uint8_t v___x_305_; 
v___x_304_ = 90;
v___x_305_ = lean_uint32_dec_le(v_c_280_, v___x_304_);
if (v___x_305_ == 0)
{
goto v___jp_297_;
}
else
{
return v___x_305_;
}
}
v___jp_281_:
{
uint32_t v___x_282_; uint8_t v___x_283_; 
v___x_282_ = 95;
v___x_283_ = lean_uint32_dec_eq(v_c_280_, v___x_282_);
if (v___x_283_ == 0)
{
uint32_t v___x_284_; uint8_t v___x_285_; 
v___x_284_ = 39;
v___x_285_ = lean_uint32_dec_eq(v_c_280_, v___x_284_);
if (v___x_285_ == 0)
{
uint32_t v___x_286_; uint8_t v___x_287_; 
v___x_286_ = 33;
v___x_287_ = lean_uint32_dec_eq(v_c_280_, v___x_286_);
if (v___x_287_ == 0)
{
uint32_t v___x_288_; uint8_t v___x_289_; 
v___x_288_ = 63;
v___x_289_ = lean_uint32_dec_eq(v_c_280_, v___x_288_);
if (v___x_289_ == 0)
{
uint8_t v___x_290_; 
v___x_290_ = l_Lean_isLetterLike(v_c_280_);
if (v___x_290_ == 0)
{
uint8_t v___x_291_; 
v___x_291_ = l_Lean_isSubScriptAlnum(v_c_280_);
return v___x_291_;
}
else
{
return v___x_290_;
}
}
else
{
return v___x_289_;
}
}
else
{
return v___x_287_;
}
}
else
{
return v___x_285_;
}
}
else
{
return v___x_283_;
}
}
v___jp_292_:
{
uint32_t v___x_293_; uint8_t v___x_294_; 
v___x_293_ = 48;
v___x_294_ = lean_uint32_dec_le(v___x_293_, v_c_280_);
if (v___x_294_ == 0)
{
goto v___jp_281_;
}
else
{
uint32_t v___x_295_; uint8_t v___x_296_; 
v___x_295_ = 57;
v___x_296_ = lean_uint32_dec_le(v_c_280_, v___x_295_);
if (v___x_296_ == 0)
{
goto v___jp_281_;
}
else
{
return v___x_296_;
}
}
}
v___jp_297_:
{
uint32_t v___x_298_; uint8_t v___x_299_; 
v___x_298_ = 97;
v___x_299_ = lean_uint32_dec_le(v___x_298_, v_c_280_);
if (v___x_299_ == 0)
{
goto v___jp_292_;
}
else
{
uint32_t v___x_300_; uint8_t v___x_301_; 
v___x_300_ = 122;
v___x_301_ = lean_uint32_dec_le(v_c_280_, v___x_300_);
if (v___x_301_ == 0)
{
goto v___jp_292_;
}
else
{
return v___x_301_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isIdRest___boxed(lean_object* v_c_306_){
_start:
{
uint32_t v_c_boxed_307_; uint8_t v_res_308_; lean_object* v_r_309_; 
v_c_boxed_307_ = lean_unbox_uint32(v_c_306_);
lean_dec(v_c_306_);
v_res_308_ = l_Lean_isIdRest(v_c_boxed_307_);
v_r_309_ = lean_box(v_res_308_);
return v_r_309_;
}
}
LEAN_EXPORT uint8_t l_Lean_isIdRestAscii(uint8_t v_c_310_){
_start:
{
uint8_t v___x_330_; uint8_t v___x_331_; 
v___x_330_ = 97;
v___x_331_ = lean_uint8_dec_le(v___x_330_, v_c_310_);
if (v___x_331_ == 0)
{
goto v___jp_325_;
}
else
{
uint8_t v___x_332_; uint8_t v___x_333_; 
v___x_332_ = 122;
v___x_333_ = lean_uint8_dec_le(v_c_310_, v___x_332_);
if (v___x_333_ == 0)
{
goto v___jp_325_;
}
else
{
return v___x_333_;
}
}
v___jp_311_:
{
uint8_t v___x_312_; uint8_t v___x_313_; 
v___x_312_ = 95;
v___x_313_ = lean_uint8_dec_eq(v_c_310_, v___x_312_);
if (v___x_313_ == 0)
{
uint8_t v___x_314_; uint8_t v___x_315_; 
v___x_314_ = 39;
v___x_315_ = lean_uint8_dec_eq(v_c_310_, v___x_314_);
if (v___x_315_ == 0)
{
uint8_t v___x_316_; uint8_t v___x_317_; 
v___x_316_ = 33;
v___x_317_ = lean_uint8_dec_eq(v_c_310_, v___x_316_);
if (v___x_317_ == 0)
{
uint8_t v___x_318_; uint8_t v___x_319_; 
v___x_318_ = 63;
v___x_319_ = lean_uint8_dec_eq(v_c_310_, v___x_318_);
return v___x_319_;
}
else
{
return v___x_317_;
}
}
else
{
return v___x_315_;
}
}
else
{
return v___x_313_;
}
}
v___jp_320_:
{
uint8_t v___x_321_; uint8_t v___x_322_; 
v___x_321_ = 48;
v___x_322_ = lean_uint8_dec_le(v___x_321_, v_c_310_);
if (v___x_322_ == 0)
{
goto v___jp_311_;
}
else
{
uint8_t v___x_323_; uint8_t v___x_324_; 
v___x_323_ = 57;
v___x_324_ = lean_uint8_dec_le(v_c_310_, v___x_323_);
if (v___x_324_ == 0)
{
goto v___jp_311_;
}
else
{
return v___x_324_;
}
}
}
v___jp_325_:
{
uint8_t v___x_326_; uint8_t v___x_327_; 
v___x_326_ = 65;
v___x_327_ = lean_uint8_dec_le(v___x_326_, v_c_310_);
if (v___x_327_ == 0)
{
goto v___jp_320_;
}
else
{
uint8_t v___x_328_; uint8_t v___x_329_; 
v___x_328_ = 90;
v___x_329_ = lean_uint8_dec_le(v_c_310_, v___x_328_);
if (v___x_329_ == 0)
{
goto v___jp_320_;
}
else
{
return v___x_329_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isIdRestAscii___boxed(lean_object* v_c_334_){
_start:
{
uint8_t v_c_boxed_335_; uint8_t v_res_336_; lean_object* v_r_337_; 
v_c_boxed_335_ = lean_unbox(v_c_334_);
v_res_336_ = l_Lean_isIdRestAscii(v_c_boxed_335_);
v_r_337_ = lean_box(v_res_336_);
return v_r_337_;
}
}
static uint32_t _init_l_Lean_idBeginEscape(void){
_start:
{
uint32_t v___x_338_; 
v___x_338_ = 171;
return v___x_338_;
}
}
static uint32_t _init_l_Lean_idEndEscape(void){
_start:
{
uint32_t v___x_339_; 
v___x_339_ = 187;
return v___x_339_;
}
}
LEAN_EXPORT uint8_t l_Lean_isIdBeginEscape(uint32_t v_c_340_){
_start:
{
uint32_t v___x_341_; uint8_t v___x_342_; 
v___x_341_ = 171;
v___x_342_ = lean_uint32_dec_eq(v_c_340_, v___x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_isIdBeginEscape___boxed(lean_object* v_c_343_){
_start:
{
uint32_t v_c_boxed_344_; uint8_t v_res_345_; lean_object* v_r_346_; 
v_c_boxed_344_ = lean_unbox_uint32(v_c_343_);
lean_dec(v_c_343_);
v_res_345_ = l_Lean_isIdBeginEscape(v_c_boxed_344_);
v_r_346_ = lean_box(v_res_345_);
return v_r_346_;
}
}
LEAN_EXPORT uint8_t l_Lean_isIdEndEscape(uint32_t v_c_347_){
_start:
{
uint32_t v___x_348_; uint8_t v___x_349_; 
v___x_348_ = 187;
v___x_349_ = lean_uint32_dec_eq(v_c_347_, v___x_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_isIdEndEscape___boxed(lean_object* v_c_350_){
_start:
{
uint32_t v_c_boxed_351_; uint8_t v_res_352_; lean_object* v_r_353_; 
v_c_boxed_351_ = lean_unbox_uint32(v_c_350_);
lean_dec(v_c_350_);
v_res_352_ = l_Lean_isIdEndEscape(v_c_boxed_351_);
v_r_353_ = lean_box(v_res_352_);
return v_r_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_getRoot(lean_object* v_x_354_){
_start:
{
if (lean_obj_tag(v_x_354_) == 0)
{
return v_x_354_;
}
else
{
lean_object* v_pre_355_; 
v_pre_355_ = lean_ctor_get(v_x_354_, 0);
if (lean_obj_tag(v_pre_355_) == 0)
{
lean_inc(v_x_354_);
return v_x_354_;
}
else
{
v_x_354_ = v_pre_355_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_getRoot___boxed(lean_object* v_x_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Lean_Name_getRoot(v_x_357_);
lean_dec(v_x_357_);
return v_res_358_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isInaccessibleUserName(lean_object* v_x_360_){
_start:
{
switch(lean_obj_tag(v_x_360_))
{
case 1:
{
lean_object* v_str_361_; uint32_t v___x_362_; uint8_t v___x_363_; 
v_str_361_ = lean_ctor_get(v_x_360_, 1);
lean_inc_ref_n(v_str_361_, 2);
lean_dec_ref_known(v_x_360_, 2);
v___x_362_ = 10013;
v___x_363_ = lean_string_contains(v_str_361_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; uint8_t v___x_365_; 
v___x_364_ = ((lean_object*)(l_Lean_Name_isInaccessibleUserName___closed__0));
v___x_365_ = lean_string_dec_eq(v_str_361_, v___x_364_);
lean_dec_ref(v_str_361_);
return v___x_365_;
}
else
{
lean_dec_ref(v_str_361_);
return v___x_363_;
}
}
case 2:
{
lean_object* v_pre_366_; 
v_pre_366_ = lean_ctor_get(v_x_360_, 0);
lean_inc(v_pre_366_);
lean_dec_ref_known(v_x_360_, 2);
v_x_360_ = v_pre_366_;
goto _start;
}
default: 
{
uint8_t v___x_368_; 
lean_dec(v_x_360_);
v___x_368_ = 0;
return v___x_368_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isInaccessibleUserName___boxed(lean_object* v_x_369_){
_start:
{
uint8_t v_res_370_; lean_object* v_r_371_; 
v_res_370_ = l_Lean_Name_isInaccessibleUserName(v_x_369_);
v_r_371_ = lean_box(v_res_370_);
return v_r_371_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(lean_object* v_s_372_, lean_object* v_i_373_){
_start:
{
lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_378_ = lean_string_utf8_byte_size(v_s_372_);
v___x_379_ = lean_nat_dec_lt(v_i_373_, v___x_378_);
if (v___x_379_ == 0)
{
uint8_t v___x_380_; 
lean_dec(v_i_373_);
v___x_380_ = 1;
return v___x_380_;
}
else
{
uint8_t v_c_381_; uint8_t v___x_401_; uint8_t v___x_402_; 
lean_inc(v_i_373_);
v_c_381_ = lean_string_get_byte_fast(v_s_372_, v_i_373_);
v___x_401_ = 97;
v___x_402_ = lean_uint8_dec_le(v___x_401_, v_c_381_);
if (v___x_402_ == 0)
{
goto v___jp_396_;
}
else
{
uint8_t v___x_403_; uint8_t v___x_404_; 
v___x_403_ = 122;
v___x_404_ = lean_uint8_dec_le(v_c_381_, v___x_403_);
if (v___x_404_ == 0)
{
goto v___jp_396_;
}
else
{
goto v___jp_374_;
}
}
v___jp_382_:
{
uint8_t v___x_383_; uint8_t v___x_384_; 
v___x_383_ = 95;
v___x_384_ = lean_uint8_dec_eq(v_c_381_, v___x_383_);
if (v___x_384_ == 0)
{
uint8_t v___x_385_; uint8_t v___x_386_; 
v___x_385_ = 39;
v___x_386_ = lean_uint8_dec_eq(v_c_381_, v___x_385_);
if (v___x_386_ == 0)
{
uint8_t v___x_387_; uint8_t v___x_388_; 
v___x_387_ = 33;
v___x_388_ = lean_uint8_dec_eq(v_c_381_, v___x_387_);
if (v___x_388_ == 0)
{
uint8_t v___x_389_; uint8_t v___x_390_; 
v___x_389_ = 63;
v___x_390_ = lean_uint8_dec_eq(v_c_381_, v___x_389_);
if (v___x_390_ == 0)
{
lean_dec(v_i_373_);
return v___x_390_;
}
else
{
goto v___jp_374_;
}
}
else
{
goto v___jp_374_;
}
}
else
{
goto v___jp_374_;
}
}
else
{
goto v___jp_374_;
}
}
v___jp_391_:
{
uint8_t v___x_392_; uint8_t v___x_393_; 
v___x_392_ = 48;
v___x_393_ = lean_uint8_dec_le(v___x_392_, v_c_381_);
if (v___x_393_ == 0)
{
goto v___jp_382_;
}
else
{
uint8_t v___x_394_; uint8_t v___x_395_; 
v___x_394_ = 57;
v___x_395_ = lean_uint8_dec_le(v_c_381_, v___x_394_);
if (v___x_395_ == 0)
{
goto v___jp_382_;
}
else
{
goto v___jp_374_;
}
}
}
v___jp_396_:
{
uint8_t v___x_397_; uint8_t v___x_398_; 
v___x_397_ = 65;
v___x_398_ = lean_uint8_dec_le(v___x_397_, v_c_381_);
if (v___x_398_ == 0)
{
goto v___jp_391_;
}
else
{
uint8_t v___x_399_; uint8_t v___x_400_; 
v___x_399_ = 90;
v___x_400_ = lean_uint8_dec_le(v_c_381_, v___x_399_);
if (v___x_400_ == 0)
{
goto v___jp_391_;
}
else
{
goto v___jp_374_;
}
}
}
}
v___jp_374_:
{
lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_add(v_i_373_, v___x_375_);
lean_dec(v_i_373_);
v_i_373_ = v___x_376_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest___boxed(lean_object* v_s_405_, lean_object* v_i_406_){
_start:
{
uint8_t v_res_407_; lean_object* v_r_408_; 
v_res_407_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_s_405_, v_i_406_);
lean_dec_ref(v_s_405_);
v_r_408_ = lean_box(v_res_407_);
return v_r_408_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii___redArg(lean_object* v_s_409_){
_start:
{
lean_object* v___x_413_; uint8_t v_c_414_; uint8_t v___x_423_; uint8_t v___x_424_; 
v___x_413_ = lean_unsigned_to_nat(0u);
v_c_414_ = lean_string_get_byte_fast(v_s_409_, v___x_413_);
v___x_423_ = 97;
v___x_424_ = lean_uint8_dec_le(v___x_423_, v_c_414_);
if (v___x_424_ == 0)
{
goto v___jp_418_;
}
else
{
uint8_t v___x_425_; uint8_t v___x_426_; 
v___x_425_ = 122;
v___x_426_ = lean_uint8_dec_le(v_c_414_, v___x_425_);
if (v___x_426_ == 0)
{
goto v___jp_418_;
}
else
{
goto v___jp_410_;
}
}
v___jp_410_:
{
lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_411_ = lean_unsigned_to_nat(1u);
v___x_412_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_s_409_, v___x_411_);
return v___x_412_;
}
v___jp_415_:
{
uint8_t v___x_416_; uint8_t v___x_417_; 
v___x_416_ = 95;
v___x_417_ = lean_uint8_dec_eq(v_c_414_, v___x_416_);
if (v___x_417_ == 0)
{
return v___x_417_;
}
else
{
goto v___jp_410_;
}
}
v___jp_418_:
{
uint8_t v___x_419_; uint8_t v___x_420_; 
v___x_419_ = 65;
v___x_420_ = lean_uint8_dec_le(v___x_419_, v_c_414_);
if (v___x_420_ == 0)
{
goto v___jp_415_;
}
else
{
uint8_t v___x_421_; uint8_t v___x_422_; 
v___x_421_ = 90;
v___x_422_ = lean_uint8_dec_le(v_c_414_, v___x_421_);
if (v___x_422_ == 0)
{
goto v___jp_415_;
}
else
{
goto v___jp_410_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii___redArg___boxed(lean_object* v_s_427_){
_start:
{
uint8_t v_res_428_; lean_object* v_r_429_; 
v_res_428_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii___redArg(v_s_427_);
lean_dec_ref(v_s_427_);
v_r_429_ = lean_box(v_res_428_);
return v_r_429_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii(lean_object* v_s_430_, lean_object* v_h_431_){
_start:
{
lean_object* v___x_435_; uint8_t v_c_436_; uint8_t v___x_445_; uint8_t v___x_446_; 
v___x_435_ = lean_unsigned_to_nat(0u);
v_c_436_ = lean_string_get_byte_fast(v_s_430_, v___x_435_);
v___x_445_ = 97;
v___x_446_ = lean_uint8_dec_le(v___x_445_, v_c_436_);
if (v___x_446_ == 0)
{
goto v___jp_440_;
}
else
{
uint8_t v___x_447_; uint8_t v___x_448_; 
v___x_447_ = 122;
v___x_448_ = lean_uint8_dec_le(v_c_436_, v___x_447_);
if (v___x_448_ == 0)
{
goto v___jp_440_;
}
else
{
goto v___jp_432_;
}
}
v___jp_432_:
{
lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_433_ = lean_unsigned_to_nat(1u);
v___x_434_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_s_430_, v___x_433_);
return v___x_434_;
}
v___jp_437_:
{
uint8_t v___x_438_; uint8_t v___x_439_; 
v___x_438_ = 95;
v___x_439_ = lean_uint8_dec_eq(v_c_436_, v___x_438_);
if (v___x_439_ == 0)
{
return v___x_439_;
}
else
{
goto v___jp_432_;
}
}
v___jp_440_:
{
uint8_t v___x_441_; uint8_t v___x_442_; 
v___x_441_ = 65;
v___x_442_ = lean_uint8_dec_le(v___x_441_, v_c_436_);
if (v___x_442_ == 0)
{
goto v___jp_437_;
}
else
{
uint8_t v___x_443_; uint8_t v___x_444_; 
v___x_443_ = 90;
v___x_444_ = lean_uint8_dec_le(v_c_436_, v___x_443_);
if (v___x_444_ == 0)
{
goto v___jp_437_;
}
else
{
goto v___jp_432_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii___boxed(lean_object* v_s_449_, lean_object* v_h_450_){
_start:
{
uint8_t v_res_451_; lean_object* v_r_452_; 
v_res_451_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAscii(v_s_449_, v_h_450_);
lean_dec_ref(v_s_449_);
v_r_452_ = lean_box(v_res_451_);
return v_r_452_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg(lean_object* v_s_454_){
_start:
{
uint32_t v___y_464_; uint32_t v___y_469_; lean_object* v___x_484_; uint8_t v_c_485_; uint8_t v___x_494_; uint8_t v___x_495_; 
v___x_484_ = lean_unsigned_to_nat(0u);
v_c_485_ = lean_string_get_byte_fast(v_s_454_, v___x_484_);
v___x_494_ = 97;
v___x_495_ = lean_uint8_dec_le(v___x_494_, v_c_485_);
if (v___x_495_ == 0)
{
goto v___jp_489_;
}
else
{
uint8_t v___x_496_; uint8_t v___x_497_; 
v___x_496_ = 122;
v___x_497_ = lean_uint8_dec_le(v_c_485_, v___x_496_);
if (v___x_497_ == 0)
{
goto v___jp_489_;
}
else
{
goto v___jp_481_;
}
}
v___jp_455_:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_456_ = lean_unsigned_to_nat(0u);
v___x_457_ = lean_string_utf8_byte_size(v_s_454_);
v___x_458_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_458_, 0, v_s_454_);
lean_ctor_set(v___x_458_, 1, v___x_456_);
lean_ctor_set(v___x_458_, 2, v___x_457_);
v___x_459_ = lean_unsigned_to_nat(1u);
v___x_460_ = lean_substring_drop(v___x_458_, v___x_459_);
v___x_461_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg___closed__0));
v___x_462_ = lean_substring_all(v___x_460_, v___x_461_);
return v___x_462_;
}
v___jp_463_:
{
uint32_t v___x_465_; uint8_t v___x_466_; 
v___x_465_ = 95;
v___x_466_ = lean_uint32_dec_eq(v___y_464_, v___x_465_);
if (v___x_466_ == 0)
{
uint8_t v___x_467_; 
v___x_467_ = l_Lean_isLetterLike(v___y_464_);
if (v___x_467_ == 0)
{
lean_dec_ref(v_s_454_);
return v___x_467_;
}
else
{
goto v___jp_455_;
}
}
else
{
goto v___jp_455_;
}
}
v___jp_468_:
{
uint32_t v___x_470_; uint8_t v___x_471_; 
v___x_470_ = 97;
v___x_471_ = lean_uint32_dec_le(v___x_470_, v___y_469_);
if (v___x_471_ == 0)
{
v___y_464_ = v___y_469_;
goto v___jp_463_;
}
else
{
uint32_t v___x_472_; uint8_t v___x_473_; 
v___x_472_ = 122;
v___x_473_ = lean_uint32_dec_le(v___y_469_, v___x_472_);
if (v___x_473_ == 0)
{
v___y_464_ = v___y_469_;
goto v___jp_463_;
}
else
{
goto v___jp_455_;
}
}
}
v___jp_474_:
{
lean_object* v___x_475_; uint32_t v___x_476_; uint32_t v___x_477_; uint8_t v___x_478_; 
v___x_475_ = lean_unsigned_to_nat(0u);
v___x_476_ = lean_string_utf8_get(v_s_454_, v___x_475_);
v___x_477_ = 65;
v___x_478_ = lean_uint32_dec_le(v___x_477_, v___x_476_);
if (v___x_478_ == 0)
{
v___y_469_ = v___x_476_;
goto v___jp_468_;
}
else
{
uint32_t v___x_479_; uint8_t v___x_480_; 
v___x_479_ = 90;
v___x_480_ = lean_uint32_dec_le(v___x_476_, v___x_479_);
if (v___x_480_ == 0)
{
v___y_469_ = v___x_476_;
goto v___jp_468_;
}
else
{
goto v___jp_455_;
}
}
}
v___jp_481_:
{
lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_482_ = lean_unsigned_to_nat(1u);
v___x_483_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_s_454_, v___x_482_);
if (v___x_483_ == 0)
{
goto v___jp_474_;
}
else
{
lean_dec_ref(v_s_454_);
return v___x_483_;
}
}
v___jp_486_:
{
uint8_t v___x_487_; uint8_t v___x_488_; 
v___x_487_ = 95;
v___x_488_ = lean_uint8_dec_eq(v_c_485_, v___x_487_);
if (v___x_488_ == 0)
{
goto v___jp_474_;
}
else
{
goto v___jp_481_;
}
}
v___jp_489_:
{
uint8_t v___x_490_; uint8_t v___x_491_; 
v___x_490_ = 65;
v___x_491_ = lean_uint8_dec_le(v___x_490_, v_c_485_);
if (v___x_491_ == 0)
{
goto v___jp_486_;
}
else
{
uint8_t v___x_492_; uint8_t v___x_493_; 
v___x_492_ = 90;
v___x_493_ = lean_uint8_dec_le(v_c_485_, v___x_492_);
if (v___x_493_ == 0)
{
goto v___jp_486_;
}
else
{
goto v___jp_481_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg___boxed(lean_object* v_s_498_){
_start:
{
uint8_t v_res_499_; lean_object* v_r_500_; 
v_res_499_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg(v_s_498_);
v_r_500_ = lean_box(v_res_499_);
return v_r_500_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape(lean_object* v_s_501_, lean_object* v_h_502_){
_start:
{
uint32_t v___y_512_; uint32_t v___y_517_; lean_object* v___x_532_; uint8_t v_c_533_; uint8_t v___x_542_; uint8_t v___x_543_; 
v___x_532_ = lean_unsigned_to_nat(0u);
v_c_533_ = lean_string_get_byte_fast(v_s_501_, v___x_532_);
v___x_542_ = 97;
v___x_543_ = lean_uint8_dec_le(v___x_542_, v_c_533_);
if (v___x_543_ == 0)
{
goto v___jp_537_;
}
else
{
uint8_t v___x_544_; uint8_t v___x_545_; 
v___x_544_ = 122;
v___x_545_ = lean_uint8_dec_le(v_c_533_, v___x_544_);
if (v___x_545_ == 0)
{
goto v___jp_537_;
}
else
{
goto v___jp_529_;
}
}
v___jp_503_:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_504_ = lean_unsigned_to_nat(0u);
v___x_505_ = lean_string_utf8_byte_size(v_s_501_);
v___x_506_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_506_, 0, v_s_501_);
lean_ctor_set(v___x_506_, 1, v___x_504_);
lean_ctor_set(v___x_506_, 2, v___x_505_);
v___x_507_ = lean_unsigned_to_nat(1u);
v___x_508_ = lean_substring_drop(v___x_506_, v___x_507_);
v___x_509_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg___closed__0));
v___x_510_ = lean_substring_all(v___x_508_, v___x_509_);
return v___x_510_;
}
v___jp_511_:
{
uint32_t v___x_513_; uint8_t v___x_514_; 
v___x_513_ = 95;
v___x_514_ = lean_uint32_dec_eq(v___y_512_, v___x_513_);
if (v___x_514_ == 0)
{
uint8_t v___x_515_; 
v___x_515_ = l_Lean_isLetterLike(v___y_512_);
if (v___x_515_ == 0)
{
lean_dec_ref(v_s_501_);
return v___x_515_;
}
else
{
goto v___jp_503_;
}
}
else
{
goto v___jp_503_;
}
}
v___jp_516_:
{
uint32_t v___x_518_; uint8_t v___x_519_; 
v___x_518_ = 97;
v___x_519_ = lean_uint32_dec_le(v___x_518_, v___y_517_);
if (v___x_519_ == 0)
{
v___y_512_ = v___y_517_;
goto v___jp_511_;
}
else
{
uint32_t v___x_520_; uint8_t v___x_521_; 
v___x_520_ = 122;
v___x_521_ = lean_uint32_dec_le(v___y_517_, v___x_520_);
if (v___x_521_ == 0)
{
v___y_512_ = v___y_517_;
goto v___jp_511_;
}
else
{
goto v___jp_503_;
}
}
}
v___jp_522_:
{
lean_object* v___x_523_; uint32_t v___x_524_; uint32_t v___x_525_; uint8_t v___x_526_; 
v___x_523_ = lean_unsigned_to_nat(0u);
v___x_524_ = lean_string_utf8_get(v_s_501_, v___x_523_);
v___x_525_ = 65;
v___x_526_ = lean_uint32_dec_le(v___x_525_, v___x_524_);
if (v___x_526_ == 0)
{
v___y_517_ = v___x_524_;
goto v___jp_516_;
}
else
{
uint32_t v___x_527_; uint8_t v___x_528_; 
v___x_527_ = 90;
v___x_528_ = lean_uint32_dec_le(v___x_524_, v___x_527_);
if (v___x_528_ == 0)
{
v___y_517_ = v___x_524_;
goto v___jp_516_;
}
else
{
goto v___jp_503_;
}
}
}
v___jp_529_:
{
lean_object* v___x_530_; uint8_t v___x_531_; 
v___x_530_ = lean_unsigned_to_nat(1u);
v___x_531_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_s_501_, v___x_530_);
if (v___x_531_ == 0)
{
goto v___jp_522_;
}
else
{
lean_dec_ref(v_s_501_);
return v___x_531_;
}
}
v___jp_534_:
{
uint8_t v___x_535_; uint8_t v___x_536_; 
v___x_535_ = 95;
v___x_536_ = lean_uint8_dec_eq(v_c_533_, v___x_535_);
if (v___x_536_ == 0)
{
goto v___jp_522_;
}
else
{
goto v___jp_529_;
}
}
v___jp_537_:
{
uint8_t v___x_538_; uint8_t v___x_539_; 
v___x_538_ = 65;
v___x_539_ = lean_uint8_dec_le(v___x_538_, v_c_533_);
if (v___x_539_ == 0)
{
goto v___jp_534_;
}
else
{
uint8_t v___x_540_; uint8_t v___x_541_; 
v___x_540_ = 90;
v___x_541_ = lean_uint8_dec_le(v_c_533_, v___x_540_);
if (v___x_541_ == 0)
{
goto v___jp_534_;
}
else
{
goto v___jp_529_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___boxed(lean_object* v_s_546_, lean_object* v_h_547_){
_start:
{
uint8_t v_res_548_; lean_object* v_r_549_; 
v_res_548_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape(v_s_546_, v_h_547_);
v_r_549_ = lean_box(v_res_548_);
return v_r_549_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_escape(lean_object* v_s_552_){
_start:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_553_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_554_ = lean_string_append(v___x_553_, v_s_552_);
v___x_555_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_556_ = lean_string_append(v___x_554_, v___x_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_escape___boxed(lean_object* v_s_557_){
_start:
{
lean_object* v_res_558_; 
v_res_558_ = l___private_Init_Meta_Defs_0__Lean_Name_escape(v_s_557_);
lean_dec_ref(v_s_557_);
return v_res_558_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart(lean_object* v_s_560_, uint8_t v_force_561_){
_start:
{
uint32_t v___y_581_; uint32_t v___y_586_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_602_ = lean_unsigned_to_nat(0u);
v___x_603_ = lean_string_utf8_byte_size(v_s_560_);
v___x_604_ = lean_nat_dec_lt(v___x_602_, v___x_603_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_605_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_606_ = lean_string_append(v___x_605_, v_s_560_);
lean_dec_ref(v_s_560_);
v___x_607_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_608_ = lean_string_append(v___x_606_, v___x_607_);
v___x_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_609_, 0, v___x_608_);
return v___x_609_;
}
else
{
if (v_force_561_ == 0)
{
uint8_t v_c_610_; uint8_t v___x_619_; uint8_t v___x_620_; 
v_c_610_ = lean_string_get_byte_fast(v_s_560_, v___x_602_);
v___x_619_ = 97;
v___x_620_ = lean_uint8_dec_le(v___x_619_, v_c_610_);
if (v___x_620_ == 0)
{
goto v___jp_614_;
}
else
{
uint8_t v___x_621_; uint8_t v___x_622_; 
v___x_621_ = 122;
v___x_622_ = lean_uint8_dec_le(v_c_610_, v___x_621_);
if (v___x_622_ == 0)
{
goto v___jp_614_;
}
else
{
goto v___jp_598_;
}
}
v___jp_611_:
{
uint8_t v___x_612_; uint8_t v___x_613_; 
v___x_612_ = 95;
v___x_613_ = lean_uint8_dec_eq(v_c_610_, v___x_612_);
if (v___x_613_ == 0)
{
goto v___jp_591_;
}
else
{
goto v___jp_598_;
}
}
v___jp_614_:
{
uint8_t v___x_615_; uint8_t v___x_616_; 
v___x_615_ = 65;
v___x_616_ = lean_uint8_dec_le(v___x_615_, v_c_610_);
if (v___x_616_ == 0)
{
goto v___jp_611_;
}
else
{
uint8_t v___x_617_; uint8_t v___x_618_; 
v___x_617_ = 90;
v___x_618_ = lean_uint8_dec_le(v_c_610_, v___x_617_);
if (v___x_618_ == 0)
{
goto v___jp_611_;
}
else
{
goto v___jp_598_;
}
}
}
}
else
{
goto v___jp_562_;
}
}
v___jp_562_:
{
lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_563_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart___closed__0));
lean_inc_ref(v_s_560_);
v___x_564_ = lean_string_any(v_s_560_, v___x_563_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_565_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_566_ = lean_string_append(v___x_565_, v_s_560_);
lean_dec_ref(v_s_560_);
v___x_567_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_568_ = lean_string_append(v___x_566_, v___x_567_);
v___x_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
return v___x_569_;
}
else
{
lean_object* v___x_570_; 
lean_dec_ref(v_s_560_);
v___x_570_ = lean_box(0);
return v___x_570_;
}
}
v___jp_571_:
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_572_ = lean_unsigned_to_nat(0u);
v___x_573_ = lean_string_utf8_byte_size(v_s_560_);
lean_inc_ref(v_s_560_);
v___x_574_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_574_, 0, v_s_560_);
lean_ctor_set(v___x_574_, 1, v___x_572_);
lean_ctor_set(v___x_574_, 2, v___x_573_);
v___x_575_ = lean_unsigned_to_nat(1u);
v___x_576_ = lean_substring_drop(v___x_574_, v___x_575_);
v___x_577_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscape___redArg___closed__0));
v___x_578_ = lean_substring_all(v___x_576_, v___x_577_);
if (v___x_578_ == 0)
{
goto v___jp_562_;
}
else
{
lean_object* v___x_579_; 
v___x_579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_579_, 0, v_s_560_);
return v___x_579_;
}
}
v___jp_580_:
{
uint32_t v___x_582_; uint8_t v___x_583_; 
v___x_582_ = 95;
v___x_583_ = lean_uint32_dec_eq(v___y_581_, v___x_582_);
if (v___x_583_ == 0)
{
uint8_t v___x_584_; 
v___x_584_ = l_Lean_isLetterLike(v___y_581_);
if (v___x_584_ == 0)
{
goto v___jp_562_;
}
else
{
goto v___jp_571_;
}
}
else
{
goto v___jp_571_;
}
}
v___jp_585_:
{
uint32_t v___x_587_; uint8_t v___x_588_; 
v___x_587_ = 97;
v___x_588_ = lean_uint32_dec_le(v___x_587_, v___y_586_);
if (v___x_588_ == 0)
{
v___y_581_ = v___y_586_;
goto v___jp_580_;
}
else
{
uint32_t v___x_589_; uint8_t v___x_590_; 
v___x_589_ = 122;
v___x_590_ = lean_uint32_dec_le(v___y_586_, v___x_589_);
if (v___x_590_ == 0)
{
v___y_581_ = v___y_586_;
goto v___jp_580_;
}
else
{
goto v___jp_571_;
}
}
}
v___jp_591_:
{
lean_object* v___x_592_; uint32_t v___x_593_; uint32_t v___x_594_; uint8_t v___x_595_; 
v___x_592_ = lean_unsigned_to_nat(0u);
v___x_593_ = lean_string_utf8_get(v_s_560_, v___x_592_);
v___x_594_ = 65;
v___x_595_ = lean_uint32_dec_le(v___x_594_, v___x_593_);
if (v___x_595_ == 0)
{
v___y_586_ = v___x_593_;
goto v___jp_585_;
}
else
{
uint32_t v___x_596_; uint8_t v___x_597_; 
v___x_596_ = 90;
v___x_597_ = lean_uint32_dec_le(v___x_593_, v___x_596_);
if (v___x_597_ == 0)
{
v___y_586_ = v___x_593_;
goto v___jp_585_;
}
else
{
goto v___jp_571_;
}
}
}
v___jp_598_:
{
lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_599_ = lean_unsigned_to_nat(1u);
v___x_600_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_s_560_, v___x_599_);
if (v___x_600_ == 0)
{
goto v___jp_591_;
}
else
{
lean_object* v___x_601_; 
v___x_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_601_, 0, v_s_560_);
return v___x_601_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart___boxed(lean_object* v_s_623_, lean_object* v_force_624_){
_start:
{
uint8_t v_force_boxed_625_; lean_object* v_res_626_; 
v_force_boxed_625_ = lean_unbox(v_force_624_);
v_res_626_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_escapePart(v_s_623_, v_force_boxed_625_);
return v_res_626_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__0(uint32_t v___y_627_){
_start:
{
uint32_t v___x_628_; uint8_t v___x_629_; 
v___x_628_ = 187;
v___x_629_ = lean_uint32_dec_eq(v___y_627_, v___x_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__0___boxed(lean_object* v___y_630_){
_start:
{
uint32_t v___y_271__boxed_631_; uint8_t v_res_632_; lean_object* v_r_633_; 
v___y_271__boxed_631_ = lean_unbox_uint32(v___y_630_);
lean_dec(v___y_630_);
v_res_632_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__0(v___y_271__boxed_631_);
v_r_633_ = lean_box(v_res_632_);
return v_r_633_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__1(uint32_t v___y_634_){
_start:
{
uint32_t v___x_656_; uint8_t v___x_657_; 
v___x_656_ = 65;
v___x_657_ = lean_uint32_dec_le(v___x_656_, v___y_634_);
if (v___x_657_ == 0)
{
goto v___jp_651_;
}
else
{
uint32_t v___x_658_; uint8_t v___x_659_; 
v___x_658_ = 90;
v___x_659_ = lean_uint32_dec_le(v___y_634_, v___x_658_);
if (v___x_659_ == 0)
{
goto v___jp_651_;
}
else
{
return v___x_659_;
}
}
v___jp_635_:
{
uint32_t v___x_636_; uint8_t v___x_637_; 
v___x_636_ = 95;
v___x_637_ = lean_uint32_dec_eq(v___y_634_, v___x_636_);
if (v___x_637_ == 0)
{
uint32_t v___x_638_; uint8_t v___x_639_; 
v___x_638_ = 39;
v___x_639_ = lean_uint32_dec_eq(v___y_634_, v___x_638_);
if (v___x_639_ == 0)
{
uint32_t v___x_640_; uint8_t v___x_641_; 
v___x_640_ = 33;
v___x_641_ = lean_uint32_dec_eq(v___y_634_, v___x_640_);
if (v___x_641_ == 0)
{
uint32_t v___x_642_; uint8_t v___x_643_; 
v___x_642_ = 63;
v___x_643_ = lean_uint32_dec_eq(v___y_634_, v___x_642_);
if (v___x_643_ == 0)
{
uint8_t v___x_644_; 
v___x_644_ = l_Lean_isLetterLike(v___y_634_);
if (v___x_644_ == 0)
{
uint8_t v___x_645_; 
v___x_645_ = l_Lean_isSubScriptAlnum(v___y_634_);
return v___x_645_;
}
else
{
return v___x_644_;
}
}
else
{
return v___x_643_;
}
}
else
{
return v___x_641_;
}
}
else
{
return v___x_639_;
}
}
else
{
return v___x_637_;
}
}
v___jp_646_:
{
uint32_t v___x_647_; uint8_t v___x_648_; 
v___x_647_ = 48;
v___x_648_ = lean_uint32_dec_le(v___x_647_, v___y_634_);
if (v___x_648_ == 0)
{
goto v___jp_635_;
}
else
{
uint32_t v___x_649_; uint8_t v___x_650_; 
v___x_649_ = 57;
v___x_650_ = lean_uint32_dec_le(v___y_634_, v___x_649_);
if (v___x_650_ == 0)
{
goto v___jp_635_;
}
else
{
return v___x_650_;
}
}
}
v___jp_651_:
{
uint32_t v___x_652_; uint8_t v___x_653_; 
v___x_652_ = 97;
v___x_653_ = lean_uint32_dec_le(v___x_652_, v___y_634_);
if (v___x_653_ == 0)
{
goto v___jp_646_;
}
else
{
uint32_t v___x_654_; uint8_t v___x_655_; 
v___x_654_ = 122;
v___x_655_ = lean_uint32_dec_le(v___y_634_, v___x_654_);
if (v___x_655_ == 0)
{
goto v___jp_646_;
}
else
{
return v___x_655_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__1___boxed(lean_object* v___y_660_){
_start:
{
uint32_t v___y_278__boxed_661_; uint8_t v_res_662_; lean_object* v_r_663_; 
v___y_278__boxed_661_ = lean_unbox_uint32(v___y_660_);
lean_dec(v___y_660_);
v_res_662_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___lam__1(v___y_278__boxed_661_);
v_r_663_ = lean_box(v_res_662_);
return v_r_663_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(uint8_t v_escape_666_, lean_object* v_s_667_, uint8_t v_force_668_){
_start:
{
if (v_escape_666_ == 0)
{
return v_s_667_;
}
else
{
lean_object* v___x_669_; lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_669_ = lean_unsigned_to_nat(0u);
v___x_670_ = lean_string_utf8_byte_size(v_s_667_);
v___x_671_ = lean_nat_dec_lt(v___x_669_, v___x_670_);
if (v___x_671_ == 0)
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_672_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_673_ = lean_string_append(v___x_672_, v_s_667_);
lean_dec_ref(v_s_667_);
v___x_674_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_675_ = lean_string_append(v___x_673_, v___x_674_);
return v___x_675_;
}
else
{
lean_object* v___f_676_; 
v___f_676_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__0));
if (v_force_668_ == 0)
{
lean_object* v___f_683_; uint32_t v___y_690_; uint32_t v___y_695_; uint8_t v_c_709_; uint8_t v___x_718_; uint8_t v___x_719_; 
v___f_683_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__1));
v_c_709_ = lean_string_get_byte_fast(v_s_667_, v___x_669_);
v___x_718_ = 97;
v___x_719_ = lean_uint8_dec_le(v___x_718_, v_c_709_);
if (v___x_719_ == 0)
{
goto v___jp_713_;
}
else
{
uint8_t v___x_720_; uint8_t v___x_721_; 
v___x_720_ = 122;
v___x_721_ = lean_uint8_dec_le(v_c_709_, v___x_720_);
if (v___x_721_ == 0)
{
goto v___jp_713_;
}
else
{
goto v___jp_706_;
}
}
v___jp_684_:
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
lean_inc_ref(v_s_667_);
v___x_685_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_685_, 0, v_s_667_);
lean_ctor_set(v___x_685_, 1, v___x_669_);
lean_ctor_set(v___x_685_, 2, v___x_670_);
v___x_686_ = lean_unsigned_to_nat(1u);
v___x_687_ = lean_substring_drop(v___x_685_, v___x_686_);
v___x_688_ = lean_substring_all(v___x_687_, v___f_683_);
if (v___x_688_ == 0)
{
goto v___jp_677_;
}
else
{
return v_s_667_;
}
}
v___jp_689_:
{
uint32_t v___x_691_; uint8_t v___x_692_; 
v___x_691_ = 95;
v___x_692_ = lean_uint32_dec_eq(v___y_690_, v___x_691_);
if (v___x_692_ == 0)
{
uint8_t v___x_693_; 
v___x_693_ = l_Lean_isLetterLike(v___y_690_);
if (v___x_693_ == 0)
{
goto v___jp_677_;
}
else
{
goto v___jp_684_;
}
}
else
{
goto v___jp_684_;
}
}
v___jp_694_:
{
uint32_t v___x_696_; uint8_t v___x_697_; 
v___x_696_ = 97;
v___x_697_ = lean_uint32_dec_le(v___x_696_, v___y_695_);
if (v___x_697_ == 0)
{
v___y_690_ = v___y_695_;
goto v___jp_689_;
}
else
{
uint32_t v___x_698_; uint8_t v___x_699_; 
v___x_698_ = 122;
v___x_699_ = lean_uint32_dec_le(v___y_695_, v___x_698_);
if (v___x_699_ == 0)
{
v___y_690_ = v___y_695_;
goto v___jp_689_;
}
else
{
goto v___jp_684_;
}
}
}
v___jp_700_:
{
uint32_t v___x_701_; uint32_t v___x_702_; uint8_t v___x_703_; 
v___x_701_ = lean_string_utf8_get(v_s_667_, v___x_669_);
v___x_702_ = 65;
v___x_703_ = lean_uint32_dec_le(v___x_702_, v___x_701_);
if (v___x_703_ == 0)
{
v___y_695_ = v___x_701_;
goto v___jp_694_;
}
else
{
uint32_t v___x_704_; uint8_t v___x_705_; 
v___x_704_ = 90;
v___x_705_ = lean_uint32_dec_le(v___x_701_, v___x_704_);
if (v___x_705_ == 0)
{
v___y_695_ = v___x_701_;
goto v___jp_694_;
}
else
{
goto v___jp_684_;
}
}
}
v___jp_706_:
{
lean_object* v___x_707_; uint8_t v___x_708_; 
v___x_707_ = lean_unsigned_to_nat(1u);
v___x_708_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_s_667_, v___x_707_);
if (v___x_708_ == 0)
{
goto v___jp_700_;
}
else
{
return v_s_667_;
}
}
v___jp_710_:
{
uint8_t v___x_711_; uint8_t v___x_712_; 
v___x_711_ = 95;
v___x_712_ = lean_uint8_dec_eq(v_c_709_, v___x_711_);
if (v___x_712_ == 0)
{
goto v___jp_700_;
}
else
{
goto v___jp_706_;
}
}
v___jp_713_:
{
uint8_t v___x_714_; uint8_t v___x_715_; 
v___x_714_ = 65;
v___x_715_ = lean_uint8_dec_le(v___x_714_, v_c_709_);
if (v___x_715_ == 0)
{
goto v___jp_710_;
}
else
{
uint8_t v___x_716_; uint8_t v___x_717_; 
v___x_716_ = 90;
v___x_717_ = lean_uint8_dec_le(v_c_709_, v___x_716_);
if (v___x_717_ == 0)
{
goto v___jp_710_;
}
else
{
goto v___jp_706_;
}
}
}
}
else
{
goto v___jp_677_;
}
v___jp_677_:
{
uint8_t v___x_678_; 
lean_inc_ref(v_s_667_);
v___x_678_ = lean_string_any(v_s_667_, v___f_676_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_679_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_680_ = lean_string_append(v___x_679_, v_s_667_);
lean_dec_ref(v_s_667_);
v___x_681_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_682_ = lean_string_append(v___x_680_, v___x_681_);
return v___x_682_;
}
else
{
return v_s_667_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___boxed(lean_object* v_escape_722_, lean_object* v_s_723_, lean_object* v_force_724_){
_start:
{
uint8_t v_escape_boxed_725_; uint8_t v_force_boxed_726_; lean_object* v_res_727_; 
v_escape_boxed_725_ = lean_unbox(v_escape_722_);
v_force_boxed_726_ = lean_unbox(v_force_724_);
v_res_727_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_boxed_725_, v_s_723_, v_force_boxed_726_);
return v_res_727_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___lam__0(lean_object* v_x_728_){
_start:
{
uint8_t v___x_729_; 
v___x_729_ = 0;
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___lam__0___boxed(lean_object* v_x_730_){
_start:
{
uint8_t v_res_731_; lean_object* v_r_732_; 
v_res_731_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___lam__0(v_x_730_);
lean_dec_ref(v_x_730_);
v_r_732_ = lean_box(v_res_731_);
return v_r_732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(lean_object* v_sep_735_, uint8_t v_escape_736_, lean_object* v_n_737_, lean_object* v_isToken_738_){
_start:
{
switch(lean_obj_tag(v_n_737_))
{
case 0:
{
lean_object* v___x_739_; 
lean_dec_ref(v_isToken_738_);
v___x_739_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__0));
return v___x_739_;
}
case 1:
{
lean_object* v_pre_740_; 
v_pre_740_ = lean_ctor_get(v_n_737_, 0);
if (lean_obj_tag(v_pre_740_) == 0)
{
lean_object* v_str_741_; lean_object* v___x_742_; uint8_t v___x_743_; lean_object* v___x_744_; 
v_str_741_ = lean_ctor_get(v_n_737_, 1);
lean_inc_ref_n(v_str_741_, 2);
lean_dec_ref_known(v_n_737_, 2);
v___x_742_ = lean_apply_1(v_isToken_738_, v_str_741_);
v___x_743_ = lean_unbox(v___x_742_);
v___x_744_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_736_, v_str_741_, v___x_743_);
return v___x_744_;
}
else
{
lean_object* v_str_745_; lean_object* v_r_746_; lean_object* v___x_747_; uint8_t v___x_748_; lean_object* v___x_749_; lean_object* v_r_x27_750_; 
lean_inc(v_pre_740_);
v_str_745_ = lean_ctor_get(v_n_737_, 1);
lean_inc_ref_n(v_str_745_, 2);
lean_dec_ref_known(v_n_737_, 2);
lean_inc_ref(v_isToken_738_);
v_r_746_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v_sep_735_, v_escape_736_, v_pre_740_, v_isToken_738_);
v___x_747_ = lean_string_append(v_r_746_, v_sep_735_);
v___x_748_ = 0;
v___x_749_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_736_, v_str_745_, v___x_748_);
lean_inc_ref(v___x_747_);
v_r_x27_750_ = lean_string_append(v___x_747_, v___x_749_);
lean_dec_ref(v___x_749_);
if (v_escape_736_ == 0)
{
lean_dec_ref(v___x_747_);
lean_dec_ref(v_str_745_);
lean_dec_ref(v_isToken_738_);
return v_r_x27_750_;
}
else
{
lean_object* v___x_751_; uint8_t v___x_752_; 
lean_inc_ref(v_r_x27_750_);
v___x_751_ = lean_apply_1(v_isToken_738_, v_r_x27_750_);
v___x_752_ = lean_unbox(v___x_751_);
if (v___x_752_ == 0)
{
lean_dec_ref(v___x_747_);
lean_dec_ref(v_str_745_);
return v_r_x27_750_;
}
else
{
lean_object* v___x_753_; lean_object* v___x_754_; 
lean_dec_ref(v_r_x27_750_);
v___x_753_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_736_, v_str_745_, v_escape_736_);
v___x_754_ = lean_string_append(v___x_747_, v___x_753_);
lean_dec_ref(v___x_753_);
return v___x_754_;
}
}
}
}
default: 
{
lean_object* v_pre_755_; 
lean_dec_ref(v_isToken_738_);
v_pre_755_ = lean_ctor_get(v_n_737_, 0);
if (lean_obj_tag(v_pre_755_) == 0)
{
lean_object* v_i_756_; lean_object* v___x_757_; 
v_i_756_ = lean_ctor_get(v_n_737_, 1);
lean_inc(v_i_756_);
lean_dec_ref_known(v_n_737_, 2);
v___x_757_ = l_Nat_reprFast(v_i_756_);
lean_dec(v_i_756_);
return v___x_757_;
}
else
{
lean_object* v_i_758_; lean_object* v___f_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
lean_inc(v_pre_755_);
v_i_758_ = lean_ctor_get(v_n_737_, 1);
lean_inc(v_i_758_);
lean_dec_ref_known(v_n_737_, 2);
v___f_759_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__1));
v___x_760_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v_sep_735_, v_escape_736_, v_pre_755_, v___f_759_);
v___x_761_ = lean_string_append(v___x_760_, v_sep_735_);
v___x_762_ = l_Nat_reprFast(v_i_758_);
lean_dec(v_i_758_);
v___x_763_ = lean_string_append(v___x_761_, v___x_762_);
lean_dec_ref(v___x_762_);
return v___x_763_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___boxed(lean_object* v_sep_764_, lean_object* v_escape_765_, lean_object* v_n_766_, lean_object* v_isToken_767_){
_start:
{
uint8_t v_escape_boxed_768_; lean_object* v_res_769_; 
v_escape_boxed_768_ = lean_unbox(v_escape_765_);
v_res_769_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v_sep_764_, v_escape_boxed_768_, v_n_766_, v_isToken_767_);
lean_dec_ref(v_sep_764_);
return v_res_769_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax(lean_object* v_n_775_){
_start:
{
lean_object* v___x_776_; uint8_t v___x_777_; uint8_t v___x_778_; 
v___x_776_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__1));
v___x_777_ = lean_name_eq(v_n_775_, v___x_776_);
v___x_778_ = 1;
if (v___x_777_ == 0)
{
lean_object* v___x_779_; 
v___x_779_ = l_Lean_Name_getRoot(v_n_775_);
if (lean_obj_tag(v___x_779_) == 1)
{
lean_object* v_str_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v_str_780_ = lean_ctor_get(v___x_779_, 1);
lean_inc_ref_n(v_str_780_, 2);
lean_dec_ref_known(v___x_779_, 2);
v___x_781_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__2));
v___x_782_ = lean_string_isprefixof(v___x_781_, v_str_780_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; uint8_t v___x_784_; 
v___x_783_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__3));
v___x_784_ = lean_string_isprefixof(v___x_783_, v_str_780_);
return v___x_784_;
}
else
{
lean_dec_ref(v_str_780_);
return v___x_778_;
}
}
else
{
lean_dec(v___x_779_);
return v___x_777_;
}
}
else
{
return v___x_778_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___boxed(lean_object* v_n_785_){
_start:
{
uint8_t v_res_786_; lean_object* v_r_787_; 
v_res_786_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax(v_n_785_);
lean_dec(v_n_785_);
v_r_787_ = lean_box(v_res_786_);
return v_r_787_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken(lean_object* v_n_788_, uint8_t v_escape_789_, lean_object* v_isToken_790_){
_start:
{
lean_object* v___x_791_; 
v___x_791_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
if (v_escape_789_ == 0)
{
lean_object* v___x_792_; 
v___x_792_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v___x_791_, v_escape_789_, v_n_788_, v_isToken_790_);
return v___x_792_;
}
else
{
uint8_t v___x_793_; 
lean_inc(v_n_788_);
v___x_793_ = l_Lean_Name_isInaccessibleUserName(v_n_788_);
if (v___x_793_ == 0)
{
uint8_t v___x_794_; 
v___x_794_ = l_Lean_Name_hasMacroScopes(v_n_788_);
if (v___x_794_ == 0)
{
uint8_t v___x_795_; 
v___x_795_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax(v_n_788_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; 
v___x_796_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v___x_791_, v_escape_789_, v_n_788_, v_isToken_790_);
return v___x_796_;
}
else
{
lean_object* v___x_797_; 
v___x_797_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v___x_791_, v___x_794_, v_n_788_, v_isToken_790_);
return v___x_797_;
}
}
else
{
lean_object* v___x_798_; 
v___x_798_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v___x_791_, v___x_793_, v_n_788_, v_isToken_790_);
return v___x_798_;
}
}
else
{
uint8_t v___x_799_; lean_object* v___x_800_; 
v___x_799_ = 0;
v___x_800_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v___x_791_, v___x_799_, v_n_788_, v_isToken_790_);
return v___x_800_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___boxed(lean_object* v_n_801_, lean_object* v_escape_802_, lean_object* v_isToken_803_){
_start:
{
uint8_t v_escape_boxed_804_; lean_object* v_res_805_; 
v_escape_boxed_804_ = lean_unbox(v_escape_802_);
v_res_805_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken(v_n_801_, v_escape_boxed_804_, v_isToken_803_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(lean_object* v_sep_806_, uint8_t v_escape_807_, lean_object* v_n_808_){
_start:
{
switch(lean_obj_tag(v_n_808_))
{
case 0:
{
lean_object* v___x_809_; 
v___x_809_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__0));
return v___x_809_;
}
case 1:
{
lean_object* v_pre_810_; 
v_pre_810_ = lean_ctor_get(v_n_808_, 0);
if (lean_obj_tag(v_pre_810_) == 0)
{
lean_object* v_str_811_; uint8_t v___x_812_; lean_object* v___x_813_; 
v_str_811_ = lean_ctor_get(v_n_808_, 1);
lean_inc_ref(v_str_811_);
lean_dec_ref_known(v_n_808_, 2);
v___x_812_ = 0;
v___x_813_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_807_, v_str_811_, v___x_812_);
return v___x_813_;
}
else
{
lean_object* v_str_814_; lean_object* v_r_815_; lean_object* v___x_816_; uint8_t v___x_817_; lean_object* v___x_818_; lean_object* v_r_x27_819_; 
lean_inc(v_pre_810_);
v_str_814_ = lean_ctor_get(v_n_808_, 1);
lean_inc_ref(v_str_814_);
lean_dec_ref_known(v_n_808_, 2);
v_r_815_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v_sep_806_, v_escape_807_, v_pre_810_);
v___x_816_ = lean_string_append(v_r_815_, v_sep_806_);
v___x_817_ = 0;
v___x_818_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_807_, v_str_814_, v___x_817_);
v_r_x27_819_ = lean_string_append(v___x_816_, v___x_818_);
lean_dec_ref(v___x_818_);
return v_r_x27_819_;
}
}
default: 
{
lean_object* v_pre_820_; 
v_pre_820_ = lean_ctor_get(v_n_808_, 0);
if (lean_obj_tag(v_pre_820_) == 0)
{
lean_object* v_i_821_; lean_object* v___x_822_; 
v_i_821_ = lean_ctor_get(v_n_808_, 1);
lean_inc(v_i_821_);
lean_dec_ref_known(v_n_808_, 2);
v___x_822_ = l_Nat_reprFast(v_i_821_);
lean_dec(v_i_821_);
return v___x_822_;
}
else
{
lean_object* v_i_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
lean_inc(v_pre_820_);
v_i_823_ = lean_ctor_get(v_n_808_, 1);
lean_inc(v_i_823_);
lean_dec_ref_known(v_n_808_, 2);
v___x_824_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v_sep_806_, v_escape_807_, v_pre_820_);
v___x_825_ = lean_string_append(v___x_824_, v_sep_806_);
v___x_826_ = l_Nat_reprFast(v_i_823_);
lean_dec(v_i_823_);
v___x_827_ = lean_string_append(v___x_825_, v___x_826_);
lean_dec_ref(v___x_826_);
return v___x_827_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0___boxed(lean_object* v_sep_828_, lean_object* v_escape_829_, lean_object* v_n_830_){
_start:
{
uint8_t v_escape_boxed_831_; lean_object* v_res_832_; 
v_escape_boxed_831_ = lean_unbox(v_escape_829_);
v_res_832_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v_sep_828_, v_escape_boxed_831_, v_n_830_);
lean_dec_ref(v_sep_828_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(lean_object* v_n_833_, uint8_t v_escape_834_){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
if (v_escape_834_ == 0)
{
lean_object* v___x_836_; 
v___x_836_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v___x_835_, v_escape_834_, v_n_833_);
return v___x_836_;
}
else
{
uint8_t v___x_837_; 
lean_inc(v_n_833_);
v___x_837_ = l_Lean_Name_isInaccessibleUserName(v_n_833_);
if (v___x_837_ == 0)
{
uint8_t v___x_838_; 
v___x_838_ = l_Lean_Name_hasMacroScopes(v_n_833_);
if (v___x_838_ == 0)
{
uint8_t v___x_839_; 
v___x_839_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax(v_n_833_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; 
v___x_840_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v___x_835_, v_escape_834_, v_n_833_);
return v___x_840_;
}
else
{
lean_object* v___x_841_; 
v___x_841_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v___x_835_, v___x_838_, v_n_833_);
return v___x_841_;
}
}
else
{
lean_object* v___x_842_; 
v___x_842_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v___x_835_, v___x_837_, v_n_833_);
return v___x_842_;
}
}
else
{
uint8_t v___x_843_; lean_object* v___x_844_; 
v___x_843_ = 0;
v___x_844_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v___x_835_, v___x_843_, v_n_833_);
return v___x_844_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0___boxed(lean_object* v_n_845_, lean_object* v_escape_846_){
_start:
{
uint8_t v_escape_boxed_847_; lean_object* v_res_848_; 
v_escape_boxed_847_ = lean_unbox(v_escape_846_);
v_res_848_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_n_845_, v_escape_boxed_847_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString(lean_object* v_n_849_, uint8_t v_escape_850_){
_start:
{
lean_object* v___x_851_; 
v___x_851_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_n_849_, v_escape_850_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString___boxed(lean_object* v_n_852_, lean_object* v_escape_853_){
_start:
{
uint8_t v_escape_boxed_854_; lean_object* v_res_855_; 
v_escape_boxed_854_ = lean_unbox(v_escape_853_);
v_res_855_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString(v_n_852_, v_escape_boxed_854_);
return v_res_855_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_hasNum(lean_object* v_x_856_){
_start:
{
switch(lean_obj_tag(v_x_856_))
{
case 0:
{
uint8_t v___x_857_; 
v___x_857_ = 0;
return v___x_857_;
}
case 1:
{
lean_object* v_pre_858_; 
v_pre_858_ = lean_ctor_get(v_x_856_, 0);
v_x_856_ = v_pre_858_;
goto _start;
}
default: 
{
uint8_t v___x_860_; 
v___x_860_ = 1;
return v___x_860_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_hasNum___boxed(lean_object* v_x_861_){
_start:
{
uint8_t v_res_862_; lean_object* v_r_863_; 
v_res_862_ = l_Lean_Name_hasNum(v_x_861_);
lean_dec(v_x_861_);
v_r_863_ = lean_box(v_res_862_);
return v_r_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_reprPrec(lean_object* v_n_879_, lean_object* v_prec_880_){
_start:
{
switch(lean_obj_tag(v_n_879_))
{
case 0:
{
lean_object* v___x_881_; 
v___x_881_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__1));
return v___x_881_;
}
case 1:
{
lean_object* v_pre_882_; lean_object* v_str_883_; uint8_t v___x_884_; 
v_pre_882_ = lean_ctor_get(v_n_879_, 0);
v_str_883_ = lean_ctor_get(v_n_879_, 1);
v___x_884_ = l_Lean_Name_hasNum(v_pre_882_);
if (v___x_884_ == 0)
{
uint8_t v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_885_ = 1;
v___x_886_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__3));
v___x_887_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_n_879_, v___x_885_);
v___x_888_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
v___x_889_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_886_);
lean_ctor_set(v___x_889_, 1, v___x_888_);
return v___x_889_;
}
else
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
lean_inc_ref(v_str_883_);
lean_inc(v_pre_882_);
lean_dec_ref_known(v_n_879_, 2);
v___x_890_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__5));
v___x_891_ = lean_unsigned_to_nat(1024u);
v___x_892_ = l_Lean_Name_reprPrec(v_pre_882_, v___x_891_);
v___x_893_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_893_, 0, v___x_890_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
v___x_894_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__7));
v___x_895_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_895_, 0, v___x_893_);
lean_ctor_set(v___x_895_, 1, v___x_894_);
v___x_896_ = l_String_quote(v_str_883_);
v___x_897_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
v___x_898_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_895_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
v___x_899_ = l_Repr_addAppParen(v___x_898_, v_prec_880_);
return v___x_899_;
}
}
default: 
{
lean_object* v_pre_900_; lean_object* v_i_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v_pre_900_ = lean_ctor_get(v_n_879_, 0);
lean_inc(v_pre_900_);
v_i_901_ = lean_ctor_get(v_n_879_, 1);
lean_inc(v_i_901_);
lean_dec_ref_known(v_n_879_, 2);
v___x_902_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__9));
v___x_903_ = lean_unsigned_to_nat(1024u);
v___x_904_ = l_Lean_Name_reprPrec(v_pre_900_, v___x_903_);
v___x_905_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_902_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
v___x_906_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__7));
v___x_907_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_905_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
v___x_908_ = l_Nat_reprFast(v_i_901_);
lean_dec(v_i_901_);
v___x_909_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
v___x_910_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_907_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v___x_911_ = l_Repr_addAppParen(v___x_910_, v_prec_880_);
return v___x_911_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_reprPrec___boxed(lean_object* v_n_912_, lean_object* v_prec_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Lean_Name_reprPrec(v_n_912_, v_prec_913_);
lean_dec(v_prec_913_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_capitalize(lean_object* v_x_917_){
_start:
{
if (lean_obj_tag(v_x_917_) == 1)
{
lean_object* v_pre_918_; lean_object* v_str_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
v_pre_918_ = lean_ctor_get(v_x_917_, 0);
lean_inc(v_pre_918_);
v_str_919_ = lean_ctor_get(v_x_917_, 1);
lean_inc_ref(v_str_919_);
lean_dec_ref_known(v_x_917_, 2);
v___x_920_ = lean_string_capitalize(v_str_919_);
v___x_921_ = l_Lean_Name_str___override(v_pre_918_, v___x_920_);
return v___x_921_;
}
else
{
return v_x_917_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_replacePrefix(lean_object* v_x_922_, lean_object* v_x_923_, lean_object* v_x_924_){
_start:
{
switch(lean_obj_tag(v_x_922_))
{
case 0:
{
if (lean_obj_tag(v_x_923_) == 0)
{
lean_inc(v_x_924_);
return v_x_924_;
}
else
{
return v_x_922_;
}
}
case 1:
{
lean_object* v_pre_925_; lean_object* v_str_926_; uint8_t v___x_927_; 
v_pre_925_ = lean_ctor_get(v_x_922_, 0);
lean_inc(v_pre_925_);
v_str_926_ = lean_ctor_get(v_x_922_, 1);
lean_inc_ref(v_str_926_);
v___x_927_ = lean_name_eq(v_x_922_, v_x_923_);
lean_dec_ref_known(v_x_922_, 2);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_928_ = l_Lean_Name_replacePrefix(v_pre_925_, v_x_923_, v_x_924_);
v___x_929_ = l_Lean_Name_str___override(v___x_928_, v_str_926_);
return v___x_929_;
}
else
{
lean_dec_ref(v_str_926_);
lean_dec(v_pre_925_);
lean_inc(v_x_924_);
return v_x_924_;
}
}
default: 
{
lean_object* v_pre_930_; lean_object* v_i_931_; uint8_t v___x_932_; 
v_pre_930_ = lean_ctor_get(v_x_922_, 0);
lean_inc(v_pre_930_);
v_i_931_ = lean_ctor_get(v_x_922_, 1);
lean_inc(v_i_931_);
v___x_932_ = lean_name_eq(v_x_922_, v_x_923_);
lean_dec_ref_known(v_x_922_, 2);
if (v___x_932_ == 0)
{
lean_object* v___x_933_; lean_object* v___x_934_; 
v___x_933_ = l_Lean_Name_replacePrefix(v_pre_930_, v_x_923_, v_x_924_);
v___x_934_ = l_Lean_Name_num___override(v___x_933_, v_i_931_);
return v___x_934_;
}
else
{
lean_dec(v_i_931_);
lean_dec(v_pre_930_);
lean_inc(v_x_924_);
return v_x_924_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_replacePrefix___boxed(lean_object* v_x_935_, lean_object* v_x_936_, lean_object* v_x_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l_Lean_Name_replacePrefix(v_x_935_, v_x_936_, v_x_937_);
lean_dec(v_x_937_);
lean_dec(v_x_936_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_eraseSuffix_x3f(lean_object* v_x_939_, lean_object* v_x_940_){
_start:
{
switch(lean_obj_tag(v_x_940_))
{
case 0:
{
lean_object* v___x_941_; 
v___x_941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_941_, 0, v_x_939_);
return v___x_941_;
}
case 1:
{
if (lean_obj_tag(v_x_939_) == 1)
{
lean_object* v_pre_942_; lean_object* v_str_943_; lean_object* v_pre_944_; lean_object* v_str_945_; uint8_t v___x_946_; 
v_pre_942_ = lean_ctor_get(v_x_940_, 0);
v_str_943_ = lean_ctor_get(v_x_940_, 1);
v_pre_944_ = lean_ctor_get(v_x_939_, 0);
lean_inc(v_pre_944_);
v_str_945_ = lean_ctor_get(v_x_939_, 1);
lean_inc_ref(v_str_945_);
lean_dec_ref_known(v_x_939_, 2);
v___x_946_ = lean_string_dec_eq(v_str_945_, v_str_943_);
lean_dec_ref(v_str_945_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; 
lean_dec(v_pre_944_);
v___x_947_ = lean_box(0);
return v___x_947_;
}
else
{
v_x_939_ = v_pre_944_;
v_x_940_ = v_pre_942_;
goto _start;
}
}
else
{
lean_object* v___x_949_; 
lean_dec(v_x_939_);
v___x_949_ = lean_box(0);
return v___x_949_;
}
}
default: 
{
if (lean_obj_tag(v_x_939_) == 2)
{
lean_object* v_pre_950_; lean_object* v_i_951_; lean_object* v_pre_952_; lean_object* v_i_953_; uint8_t v___x_954_; 
v_pre_950_ = lean_ctor_get(v_x_940_, 0);
v_i_951_ = lean_ctor_get(v_x_940_, 1);
v_pre_952_ = lean_ctor_get(v_x_939_, 0);
lean_inc(v_pre_952_);
v_i_953_ = lean_ctor_get(v_x_939_, 1);
lean_inc(v_i_953_);
lean_dec_ref_known(v_x_939_, 2);
v___x_954_ = lean_nat_dec_eq(v_i_953_, v_i_951_);
lean_dec(v_i_953_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; 
lean_dec(v_pre_952_);
v___x_955_ = lean_box(0);
return v___x_955_;
}
else
{
v_x_939_ = v_pre_952_;
v_x_940_ = v_pre_950_;
goto _start;
}
}
else
{
lean_object* v___x_957_; 
lean_dec(v_x_939_);
v___x_957_ = lean_box(0);
return v___x_957_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_eraseSuffix_x3f___boxed(lean_object* v_x_958_, lean_object* v_x_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Lean_Name_eraseSuffix_x3f(v_x_958_, v_x_959_);
lean_dec(v_x_959_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_modifyBase(lean_object* v_n_961_, lean_object* v_f_962_){
_start:
{
uint8_t v___x_963_; 
v___x_963_ = l_Lean_Name_hasMacroScopes(v_n_961_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; 
v___x_964_ = lean_apply_1(v_f_962_, v_n_961_);
return v___x_964_;
}
else
{
lean_object* v_view_965_; lean_object* v_name_966_; lean_object* v_imported_967_; lean_object* v_ctx_968_; lean_object* v_scopes_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_978_; 
v_view_965_ = l_Lean_extractMacroScopes(v_n_961_);
v_name_966_ = lean_ctor_get(v_view_965_, 0);
v_imported_967_ = lean_ctor_get(v_view_965_, 1);
v_ctx_968_ = lean_ctor_get(v_view_965_, 2);
v_scopes_969_ = lean_ctor_get(v_view_965_, 3);
v_isSharedCheck_978_ = !lean_is_exclusive(v_view_965_);
if (v_isSharedCheck_978_ == 0)
{
v___x_971_ = v_view_965_;
v_isShared_972_ = v_isSharedCheck_978_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_scopes_969_);
lean_inc(v_ctx_968_);
lean_inc(v_imported_967_);
lean_inc(v_name_966_);
lean_dec(v_view_965_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_978_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v___x_973_; lean_object* v___x_975_; 
v___x_973_ = lean_apply_1(v_f_962_, v_name_966_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 0, v___x_973_);
v___x_975_ = v___x_971_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_imported_967_);
lean_ctor_set(v_reuseFailAlloc_977_, 2, v_ctx_968_);
lean_ctor_set(v_reuseFailAlloc_977_, 3, v_scopes_969_);
v___x_975_ = v_reuseFailAlloc_977_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
lean_object* v___x_976_; 
v___x_976_ = l_Lean_MacroScopesView_review(v___x_975_);
return v___x_976_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_appendAfter___lam__0(lean_object* v_suffix_979_, lean_object* v_x_980_){
_start:
{
if (lean_obj_tag(v_x_980_) == 1)
{
lean_object* v_pre_981_; lean_object* v_str_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v_pre_981_ = lean_ctor_get(v_x_980_, 0);
lean_inc(v_pre_981_);
v_str_982_ = lean_ctor_get(v_x_980_, 1);
lean_inc_ref(v_str_982_);
lean_dec_ref_known(v_x_980_, 2);
v___x_983_ = lean_string_append(v_str_982_, v_suffix_979_);
lean_dec_ref(v_suffix_979_);
v___x_984_ = l_Lean_Name_str___override(v_pre_981_, v___x_983_);
return v___x_984_;
}
else
{
lean_object* v___x_985_; 
v___x_985_ = l_Lean_Name_str___override(v_x_980_, v_suffix_979_);
return v___x_985_;
}
}
}
LEAN_EXPORT lean_object* lean_name_append_after(lean_object* v_n_986_, lean_object* v_suffix_987_){
_start:
{
uint8_t v___x_988_; 
v___x_988_ = l_Lean_Name_hasMacroScopes(v_n_986_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; 
v___x_989_ = l_Lean_Name_appendAfter___lam__0(v_suffix_987_, v_n_986_);
return v___x_989_;
}
else
{
lean_object* v_view_990_; lean_object* v_name_991_; lean_object* v_imported_992_; lean_object* v_ctx_993_; lean_object* v_scopes_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1003_; 
v_view_990_ = l_Lean_extractMacroScopes(v_n_986_);
v_name_991_ = lean_ctor_get(v_view_990_, 0);
v_imported_992_ = lean_ctor_get(v_view_990_, 1);
v_ctx_993_ = lean_ctor_get(v_view_990_, 2);
v_scopes_994_ = lean_ctor_get(v_view_990_, 3);
v_isSharedCheck_1003_ = !lean_is_exclusive(v_view_990_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_996_ = v_view_990_;
v_isShared_997_ = v_isSharedCheck_1003_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_scopes_994_);
lean_inc(v_ctx_993_);
lean_inc(v_imported_992_);
lean_inc(v_name_991_);
lean_dec(v_view_990_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1003_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
lean_object* v___x_998_; lean_object* v___x_1000_; 
v___x_998_ = l_Lean_Name_appendAfter___lam__0(v_suffix_987_, v_name_991_);
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 0, v___x_998_);
v___x_1000_ = v___x_996_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v___x_998_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v_imported_992_);
lean_ctor_set(v_reuseFailAlloc_1002_, 2, v_ctx_993_);
lean_ctor_set(v_reuseFailAlloc_1002_, 3, v_scopes_994_);
v___x_1000_ = v_reuseFailAlloc_1002_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
lean_object* v___x_1001_; 
v___x_1001_ = l_Lean_MacroScopesView_review(v___x_1000_);
return v___x_1001_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_appendIndexAfter___lam__0(lean_object* v_idx_1004_, lean_object* v_x_1005_){
_start:
{
if (lean_obj_tag(v_x_1005_) == 1)
{
lean_object* v_pre_1006_; lean_object* v_str_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v_pre_1006_ = lean_ctor_get(v_x_1005_, 0);
lean_inc(v_pre_1006_);
v_str_1007_ = lean_ctor_get(v_x_1005_, 1);
lean_inc_ref(v_str_1007_);
lean_dec_ref_known(v_x_1005_, 2);
v___x_1008_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0));
v___x_1009_ = lean_string_append(v_str_1007_, v___x_1008_);
v___x_1010_ = l_Nat_reprFast(v_idx_1004_);
v___x_1011_ = lean_string_append(v___x_1009_, v___x_1010_);
lean_dec_ref(v___x_1010_);
v___x_1012_ = l_Lean_Name_str___override(v_pre_1006_, v___x_1011_);
return v___x_1012_;
}
else
{
lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1013_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0));
v___x_1014_ = l_Nat_reprFast(v_idx_1004_);
v___x_1015_ = lean_string_append(v___x_1013_, v___x_1014_);
lean_dec_ref(v___x_1014_);
v___x_1016_ = l_Lean_Name_str___override(v_x_1005_, v___x_1015_);
return v___x_1016_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_appendIndexAfter___lam__0___boxed(lean_object* v_idx_1017_, lean_object* v_x_1018_){
_start:
{
lean_object* v_res_1019_; 
v_res_1019_ = l_Lean_Name_appendIndexAfter___lam__0(v_idx_1017_, v_x_1018_);
lean_dec(v_idx_1017_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* lean_name_append_index_after(lean_object* v_n_1020_, lean_object* v_idx_1021_){
_start:
{
uint8_t v___x_1022_; 
v___x_1022_ = l_Lean_Name_hasMacroScopes(v_n_1020_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; 
v___x_1023_ = l_Lean_Name_appendIndexAfter___lam__0(v_idx_1021_, v_n_1020_);
lean_dec(v_idx_1021_);
return v___x_1023_;
}
else
{
lean_object* v_view_1024_; lean_object* v_name_1025_; lean_object* v_imported_1026_; lean_object* v_ctx_1027_; lean_object* v_scopes_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1037_; 
v_view_1024_ = l_Lean_extractMacroScopes(v_n_1020_);
v_name_1025_ = lean_ctor_get(v_view_1024_, 0);
v_imported_1026_ = lean_ctor_get(v_view_1024_, 1);
v_ctx_1027_ = lean_ctor_get(v_view_1024_, 2);
v_scopes_1028_ = lean_ctor_get(v_view_1024_, 3);
v_isSharedCheck_1037_ = !lean_is_exclusive(v_view_1024_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_1030_ = v_view_1024_;
v_isShared_1031_ = v_isSharedCheck_1037_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_scopes_1028_);
lean_inc(v_ctx_1027_);
lean_inc(v_imported_1026_);
lean_inc(v_name_1025_);
lean_dec(v_view_1024_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1037_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1032_; lean_object* v___x_1034_; 
v___x_1032_ = l_Lean_Name_appendIndexAfter___lam__0(v_idx_1021_, v_name_1025_);
lean_dec(v_idx_1021_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 0, v___x_1032_);
v___x_1034_ = v___x_1030_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v___x_1032_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v_imported_1026_);
lean_ctor_set(v_reuseFailAlloc_1036_, 2, v_ctx_1027_);
lean_ctor_set(v_reuseFailAlloc_1036_, 3, v_scopes_1028_);
v___x_1034_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
lean_object* v___x_1035_; 
v___x_1035_ = l_Lean_MacroScopesView_review(v___x_1034_);
return v___x_1035_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_appendBefore___lam__0(lean_object* v_pre_1038_, lean_object* v_x_1039_){
_start:
{
switch(lean_obj_tag(v_x_1039_))
{
case 0:
{
lean_object* v___x_1040_; 
v___x_1040_ = l_Lean_Name_str___override(v_x_1039_, v_pre_1038_);
return v___x_1040_;
}
case 1:
{
lean_object* v_pre_1041_; lean_object* v_str_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; 
v_pre_1041_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_pre_1041_);
v_str_1042_ = lean_ctor_get(v_x_1039_, 1);
lean_inc_ref(v_str_1042_);
lean_dec_ref_known(v_x_1039_, 2);
v___x_1043_ = lean_string_append(v_pre_1038_, v_str_1042_);
lean_dec_ref(v_str_1042_);
v___x_1044_ = l_Lean_Name_str___override(v_pre_1041_, v___x_1043_);
return v___x_1044_;
}
default: 
{
lean_object* v_pre_1045_; lean_object* v_i_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; 
v_pre_1045_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_pre_1045_);
v_i_1046_ = lean_ctor_get(v_x_1039_, 1);
lean_inc(v_i_1046_);
lean_dec_ref_known(v_x_1039_, 2);
v___x_1047_ = l_Lean_Name_str___override(v_pre_1045_, v_pre_1038_);
v___x_1048_ = l_Lean_Name_num___override(v___x_1047_, v_i_1046_);
return v___x_1048_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_appendBefore(lean_object* v_n_1049_, lean_object* v_pre_1050_){
_start:
{
uint8_t v___x_1051_; 
v___x_1051_ = l_Lean_Name_hasMacroScopes(v_n_1049_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; 
v___x_1052_ = l_Lean_Name_appendBefore___lam__0(v_pre_1050_, v_n_1049_);
return v___x_1052_;
}
else
{
lean_object* v_view_1053_; lean_object* v_name_1054_; lean_object* v_imported_1055_; lean_object* v_ctx_1056_; lean_object* v_scopes_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1066_; 
v_view_1053_ = l_Lean_extractMacroScopes(v_n_1049_);
v_name_1054_ = lean_ctor_get(v_view_1053_, 0);
v_imported_1055_ = lean_ctor_get(v_view_1053_, 1);
v_ctx_1056_ = lean_ctor_get(v_view_1053_, 2);
v_scopes_1057_ = lean_ctor_get(v_view_1053_, 3);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_view_1053_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1059_ = v_view_1053_;
v_isShared_1060_ = v_isSharedCheck_1066_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_scopes_1057_);
lean_inc(v_ctx_1056_);
lean_inc(v_imported_1055_);
lean_inc(v_name_1054_);
lean_dec(v_view_1053_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1066_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1061_; lean_object* v___x_1063_; 
v___x_1061_ = l_Lean_Name_appendBefore___lam__0(v_pre_1050_, v_name_1054_);
if (v_isShared_1060_ == 0)
{
lean_ctor_set(v___x_1059_, 0, v___x_1061_);
v___x_1063_ = v___x_1059_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v___x_1061_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_imported_1055_);
lean_ctor_set(v_reuseFailAlloc_1065_, 2, v_ctx_1056_);
lean_ctor_set(v_reuseFailAlloc_1065_, 3, v_scopes_1057_);
v___x_1063_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
lean_object* v___x_1064_; 
v___x_1064_ = l_Lean_MacroScopesView_review(v___x_1063_);
return v___x_1064_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_beq_match__1_splitter___redArg(lean_object* v_x_1067_, lean_object* v_x_1068_, lean_object* v_h__1_1069_, lean_object* v_h__2_1070_, lean_object* v_h__3_1071_, lean_object* v_h__4_1072_){
_start:
{
switch(lean_obj_tag(v_x_1067_))
{
case 0:
{
lean_dec(v_h__3_1071_);
lean_dec(v_h__2_1070_);
if (lean_obj_tag(v_x_1068_) == 0)
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
lean_dec(v_h__4_1072_);
v___x_1073_ = lean_box(0);
v___x_1074_ = lean_apply_1(v_h__1_1069_, v___x_1073_);
return v___x_1074_;
}
else
{
lean_object* v___x_1075_; 
lean_dec(v_h__1_1069_);
v___x_1075_ = lean_apply_5(v_h__4_1072_, v_x_1067_, v_x_1068_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1075_;
}
}
case 1:
{
lean_dec(v_h__3_1071_);
lean_dec(v_h__1_1069_);
if (lean_obj_tag(v_x_1068_) == 1)
{
lean_object* v_pre_1076_; lean_object* v_str_1077_; lean_object* v_pre_1078_; lean_object* v_str_1079_; lean_object* v___x_1080_; 
lean_dec(v_h__4_1072_);
v_pre_1076_ = lean_ctor_get(v_x_1067_, 0);
lean_inc(v_pre_1076_);
v_str_1077_ = lean_ctor_get(v_x_1067_, 1);
lean_inc_ref(v_str_1077_);
lean_dec_ref_known(v_x_1067_, 2);
v_pre_1078_ = lean_ctor_get(v_x_1068_, 0);
lean_inc(v_pre_1078_);
v_str_1079_ = lean_ctor_get(v_x_1068_, 1);
lean_inc_ref(v_str_1079_);
lean_dec_ref_known(v_x_1068_, 2);
v___x_1080_ = lean_apply_4(v_h__2_1070_, v_pre_1076_, v_str_1077_, v_pre_1078_, v_str_1079_);
return v___x_1080_;
}
else
{
lean_object* v___x_1081_; 
lean_dec(v_h__2_1070_);
v___x_1081_ = lean_apply_5(v_h__4_1072_, v_x_1067_, v_x_1068_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1081_;
}
}
default: 
{
lean_dec(v_h__2_1070_);
lean_dec(v_h__1_1069_);
if (lean_obj_tag(v_x_1068_) == 2)
{
lean_object* v_pre_1082_; lean_object* v_i_1083_; lean_object* v_pre_1084_; lean_object* v_i_1085_; lean_object* v___x_1086_; 
lean_dec(v_h__4_1072_);
v_pre_1082_ = lean_ctor_get(v_x_1067_, 0);
lean_inc(v_pre_1082_);
v_i_1083_ = lean_ctor_get(v_x_1067_, 1);
lean_inc(v_i_1083_);
lean_dec_ref_known(v_x_1067_, 2);
v_pre_1084_ = lean_ctor_get(v_x_1068_, 0);
lean_inc(v_pre_1084_);
v_i_1085_ = lean_ctor_get(v_x_1068_, 1);
lean_inc(v_i_1085_);
lean_dec_ref_known(v_x_1068_, 2);
v___x_1086_ = lean_apply_4(v_h__3_1071_, v_pre_1082_, v_i_1083_, v_pre_1084_, v_i_1085_);
return v___x_1086_;
}
else
{
lean_object* v___x_1087_; 
lean_dec(v_h__3_1071_);
v___x_1087_ = lean_apply_5(v_h__4_1072_, v_x_1067_, v_x_1068_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1087_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Name_beq_match__1_splitter(lean_object* v_motive_1088_, lean_object* v_x_1089_, lean_object* v_x_1090_, lean_object* v_h__1_1091_, lean_object* v_h__2_1092_, lean_object* v_h__3_1093_, lean_object* v_h__4_1094_){
_start:
{
switch(lean_obj_tag(v_x_1089_))
{
case 0:
{
lean_dec(v_h__3_1093_);
lean_dec(v_h__2_1092_);
if (lean_obj_tag(v_x_1090_) == 0)
{
lean_object* v___x_1095_; lean_object* v___x_1096_; 
lean_dec(v_h__4_1094_);
v___x_1095_ = lean_box(0);
v___x_1096_ = lean_apply_1(v_h__1_1091_, v___x_1095_);
return v___x_1096_;
}
else
{
lean_object* v___x_1097_; 
lean_dec(v_h__1_1091_);
v___x_1097_ = lean_apply_5(v_h__4_1094_, v_x_1089_, v_x_1090_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1097_;
}
}
case 1:
{
lean_dec(v_h__3_1093_);
lean_dec(v_h__1_1091_);
if (lean_obj_tag(v_x_1090_) == 1)
{
lean_object* v_pre_1098_; lean_object* v_str_1099_; lean_object* v_pre_1100_; lean_object* v_str_1101_; lean_object* v___x_1102_; 
lean_dec(v_h__4_1094_);
v_pre_1098_ = lean_ctor_get(v_x_1089_, 0);
lean_inc(v_pre_1098_);
v_str_1099_ = lean_ctor_get(v_x_1089_, 1);
lean_inc_ref(v_str_1099_);
lean_dec_ref_known(v_x_1089_, 2);
v_pre_1100_ = lean_ctor_get(v_x_1090_, 0);
lean_inc(v_pre_1100_);
v_str_1101_ = lean_ctor_get(v_x_1090_, 1);
lean_inc_ref(v_str_1101_);
lean_dec_ref_known(v_x_1090_, 2);
v___x_1102_ = lean_apply_4(v_h__2_1092_, v_pre_1098_, v_str_1099_, v_pre_1100_, v_str_1101_);
return v___x_1102_;
}
else
{
lean_object* v___x_1103_; 
lean_dec(v_h__2_1092_);
v___x_1103_ = lean_apply_5(v_h__4_1094_, v_x_1089_, v_x_1090_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1103_;
}
}
default: 
{
lean_dec(v_h__2_1092_);
lean_dec(v_h__1_1091_);
if (lean_obj_tag(v_x_1090_) == 2)
{
lean_object* v_pre_1104_; lean_object* v_i_1105_; lean_object* v_pre_1106_; lean_object* v_i_1107_; lean_object* v___x_1108_; 
lean_dec(v_h__4_1094_);
v_pre_1104_ = lean_ctor_get(v_x_1089_, 0);
lean_inc(v_pre_1104_);
v_i_1105_ = lean_ctor_get(v_x_1089_, 1);
lean_inc(v_i_1105_);
lean_dec_ref_known(v_x_1089_, 2);
v_pre_1106_ = lean_ctor_get(v_x_1090_, 0);
lean_inc(v_pre_1106_);
v_i_1107_ = lean_ctor_get(v_x_1090_, 1);
lean_inc(v_i_1107_);
lean_dec_ref_known(v_x_1090_, 2);
v___x_1108_ = lean_apply_4(v_h__3_1093_, v_pre_1104_, v_i_1105_, v_pre_1106_, v_i_1107_);
return v___x_1108_;
}
else
{
lean_object* v___x_1109_; 
lean_dec(v_h__3_1093_);
v___x_1109_ = lean_apply_5(v_h__4_1094_, v_x_1089_, v_x_1090_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1109_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Name_instDecidableEq(lean_object* v_a_1110_, lean_object* v_b_1111_){
_start:
{
uint8_t v___x_1112_; 
v___x_1112_ = lean_name_eq(v_a_1110_, v_b_1111_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_instDecidableEq___boxed(lean_object* v_a_1113_, lean_object* v_b_1114_){
_start:
{
uint8_t v_res_1115_; lean_object* v_r_1116_; 
v_res_1115_ = l_Lean_Name_instDecidableEq(v_a_1113_, v_b_1114_);
lean_dec(v_b_1114_);
lean_dec(v_a_1113_);
v_r_1116_ = lean_box(v_res_1115_);
return v_r_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameGenerator_curr(lean_object* v_g_1117_){
_start:
{
lean_object* v_namePrefix_1118_; lean_object* v_idx_1119_; lean_object* v___x_1120_; 
v_namePrefix_1118_ = lean_ctor_get(v_g_1117_, 0);
lean_inc(v_namePrefix_1118_);
v_idx_1119_ = lean_ctor_get(v_g_1117_, 1);
lean_inc(v_idx_1119_);
lean_dec_ref(v_g_1117_);
v___x_1120_ = l_Lean_Name_num___override(v_namePrefix_1118_, v_idx_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameGenerator_next(lean_object* v_g_1121_){
_start:
{
lean_object* v_namePrefix_1122_; lean_object* v_idx_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1132_; 
v_namePrefix_1122_ = lean_ctor_get(v_g_1121_, 0);
v_idx_1123_ = lean_ctor_get(v_g_1121_, 1);
v_isSharedCheck_1132_ = !lean_is_exclusive(v_g_1121_);
if (v_isSharedCheck_1132_ == 0)
{
v___x_1125_ = v_g_1121_;
v_isShared_1126_ = v_isSharedCheck_1132_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_idx_1123_);
lean_inc(v_namePrefix_1122_);
lean_dec(v_g_1121_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1132_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1130_; 
v___x_1127_ = lean_unsigned_to_nat(1u);
v___x_1128_ = lean_nat_add(v_idx_1123_, v___x_1127_);
lean_dec(v_idx_1123_);
if (v_isShared_1126_ == 0)
{
lean_ctor_set(v___x_1125_, 1, v___x_1128_);
v___x_1130_ = v___x_1125_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1131_; 
v_reuseFailAlloc_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1131_, 0, v_namePrefix_1122_);
lean_ctor_set(v_reuseFailAlloc_1131_, 1, v___x_1128_);
v___x_1130_ = v_reuseFailAlloc_1131_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
return v___x_1130_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameGenerator_mkChild(lean_object* v_g_1133_){
_start:
{
lean_object* v_namePrefix_1134_; lean_object* v_idx_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1147_; 
v_namePrefix_1134_ = lean_ctor_get(v_g_1133_, 0);
v_idx_1135_ = lean_ctor_get(v_g_1133_, 1);
v_isSharedCheck_1147_ = !lean_is_exclusive(v_g_1133_);
if (v_isSharedCheck_1147_ == 0)
{
v___x_1137_ = v_g_1133_;
v_isShared_1138_ = v_isSharedCheck_1147_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_idx_1135_);
lean_inc(v_namePrefix_1134_);
lean_dec(v_g_1133_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1147_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1142_; 
lean_inc(v_idx_1135_);
lean_inc(v_namePrefix_1134_);
v___x_1139_ = l_Lean_Name_num___override(v_namePrefix_1134_, v_idx_1135_);
v___x_1140_ = lean_unsigned_to_nat(1u);
if (v_isShared_1138_ == 0)
{
lean_ctor_set(v___x_1137_, 1, v___x_1140_);
lean_ctor_set(v___x_1137_, 0, v___x_1139_);
v___x_1142_ = v___x_1137_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v___x_1139_);
lean_ctor_set(v_reuseFailAlloc_1146_, 1, v___x_1140_);
v___x_1142_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1143_ = lean_nat_add(v_idx_1135_, v___x_1140_);
lean_dec(v_idx_1135_);
v___x_1144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1144_, 0, v_namePrefix_1134_);
lean_ctor_set(v___x_1144_, 1, v___x_1143_);
v___x_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1142_);
lean_ctor_set(v___x_1145_, 1, v___x_1144_);
return v___x_1145_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg___lam__0(lean_object* v_toPure_1148_, lean_object* v_r_1149_, lean_object* v_____r_1150_){
_start:
{
lean_object* v___x_1151_; 
v___x_1151_ = lean_apply_2(v_toPure_1148_, lean_box(0), v_r_1149_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg___lam__1(lean_object* v_toPure_1152_, lean_object* v_setNGen_1153_, lean_object* v_toBind_1154_, lean_object* v_ngen_1155_){
_start:
{
lean_object* v_namePrefix_1156_; lean_object* v_idx_1157_; lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1170_; 
v_namePrefix_1156_ = lean_ctor_get(v_ngen_1155_, 0);
v_idx_1157_ = lean_ctor_get(v_ngen_1155_, 1);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_ngen_1155_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1159_ = v_ngen_1155_;
v_isShared_1160_ = v_isSharedCheck_1170_;
goto v_resetjp_1158_;
}
else
{
lean_inc(v_idx_1157_);
lean_inc(v_namePrefix_1156_);
lean_dec(v_ngen_1155_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1170_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v_r_1161_; lean_object* v___f_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1166_; 
lean_inc(v_idx_1157_);
lean_inc(v_namePrefix_1156_);
v_r_1161_ = l_Lean_Name_num___override(v_namePrefix_1156_, v_idx_1157_);
v___f_1162_ = lean_alloc_closure((void*)(l_Lean_mkFreshId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1162_, 0, v_toPure_1152_);
lean_closure_set(v___f_1162_, 1, v_r_1161_);
v___x_1163_ = lean_unsigned_to_nat(1u);
v___x_1164_ = lean_nat_add(v_idx_1157_, v___x_1163_);
lean_dec(v_idx_1157_);
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 1, v___x_1164_);
v___x_1166_ = v___x_1159_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_namePrefix_1156_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v___x_1164_);
v___x_1166_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1167_ = lean_apply_1(v_setNGen_1153_, v___x_1166_);
v___x_1168_ = lean_apply_4(v_toBind_1154_, lean_box(0), lean_box(0), v___x_1167_, v___f_1162_);
return v___x_1168_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg(lean_object* v_inst_1171_, lean_object* v_inst_1172_){
_start:
{
lean_object* v_toApplicative_1173_; lean_object* v_toBind_1174_; lean_object* v_getNGen_1175_; lean_object* v_setNGen_1176_; lean_object* v_toPure_1177_; lean_object* v___f_1178_; lean_object* v___x_1179_; 
v_toApplicative_1173_ = lean_ctor_get(v_inst_1171_, 0);
lean_inc_ref(v_toApplicative_1173_);
v_toBind_1174_ = lean_ctor_get(v_inst_1171_, 1);
lean_inc_n(v_toBind_1174_, 2);
lean_dec_ref(v_inst_1171_);
v_getNGen_1175_ = lean_ctor_get(v_inst_1172_, 0);
lean_inc(v_getNGen_1175_);
v_setNGen_1176_ = lean_ctor_get(v_inst_1172_, 1);
lean_inc(v_setNGen_1176_);
lean_dec_ref(v_inst_1172_);
v_toPure_1177_ = lean_ctor_get(v_toApplicative_1173_, 1);
lean_inc(v_toPure_1177_);
lean_dec_ref(v_toApplicative_1173_);
v___f_1178_ = lean_alloc_closure((void*)(l_Lean_mkFreshId___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1178_, 0, v_toPure_1177_);
lean_closure_set(v___f_1178_, 1, v_setNGen_1176_);
lean_closure_set(v___f_1178_, 2, v_toBind_1174_);
v___x_1179_ = lean_apply_4(v_toBind_1174_, lean_box(0), lean_box(0), v_getNGen_1175_, v___f_1178_);
return v___x_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId(lean_object* v_m_1180_, lean_object* v_inst_1181_, lean_object* v_inst_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l_Lean_mkFreshId___redArg(v_inst_1181_, v_inst_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift___redArg___lam__0(lean_object* v_setNGen_1184_, lean_object* v_inst_1185_, lean_object* v_ngen_1186_){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = lean_apply_1(v_setNGen_1184_, v_ngen_1186_);
v___x_1188_ = lean_apply_2(v_inst_1185_, lean_box(0), v___x_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift___redArg(lean_object* v_inst_1189_, lean_object* v_inst_1190_){
_start:
{
lean_object* v_getNGen_1191_; lean_object* v_setNGen_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1201_; 
v_getNGen_1191_ = lean_ctor_get(v_inst_1190_, 0);
v_setNGen_1192_ = lean_ctor_get(v_inst_1190_, 1);
v_isSharedCheck_1201_ = !lean_is_exclusive(v_inst_1190_);
if (v_isSharedCheck_1201_ == 0)
{
v___x_1194_ = v_inst_1190_;
v_isShared_1195_ = v_isSharedCheck_1201_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_setNGen_1192_);
lean_inc(v_getNGen_1191_);
lean_dec(v_inst_1190_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1201_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___f_1196_; lean_object* v___x_1197_; lean_object* v___x_1199_; 
lean_inc(v_inst_1189_);
v___f_1196_ = lean_alloc_closure((void*)(l_Lean_monadNameGeneratorLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1196_, 0, v_setNGen_1192_);
lean_closure_set(v___f_1196_, 1, v_inst_1189_);
v___x_1197_ = lean_apply_2(v_inst_1189_, lean_box(0), v_getNGen_1191_);
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 1, v___f_1196_);
lean_ctor_set(v___x_1194_, 0, v___x_1197_);
v___x_1199_ = v___x_1194_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v___x_1197_);
lean_ctor_set(v_reuseFailAlloc_1200_, 1, v___f_1196_);
v___x_1199_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
return v___x_1199_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift(lean_object* v_m_1202_, lean_object* v_n_1203_, lean_object* v_inst_1204_, lean_object* v_inst_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l_Lean_monadNameGeneratorLift___redArg(v_inst_1204_, v_inst_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1211_, lean_object* v_x_1212_, lean_object* v_x_1213_){
_start:
{
if (lean_obj_tag(v_x_1213_) == 0)
{
lean_dec(v_x_1211_);
return v_x_1212_;
}
else
{
lean_object* v_head_1214_; lean_object* v_tail_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1226_; 
v_head_1214_ = lean_ctor_get(v_x_1213_, 0);
v_tail_1215_ = lean_ctor_get(v_x_1213_, 1);
v_isSharedCheck_1226_ = !lean_is_exclusive(v_x_1213_);
if (v_isSharedCheck_1226_ == 0)
{
v___x_1217_ = v_x_1213_;
v_isShared_1218_ = v_isSharedCheck_1226_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_tail_1215_);
lean_inc(v_head_1214_);
lean_dec(v_x_1213_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1226_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v___x_1220_; 
lean_inc(v_x_1211_);
if (v_isShared_1218_ == 0)
{
lean_ctor_set_tag(v___x_1217_, 5);
lean_ctor_set(v___x_1217_, 1, v_x_1211_);
lean_ctor_set(v___x_1217_, 0, v_x_1212_);
v___x_1220_ = v___x_1217_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_x_1212_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_x_1211_);
v___x_1220_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; 
v___x_1221_ = l_String_quote(v_head_1214_);
v___x_1222_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1222_, 0, v___x_1221_);
v___x_1223_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1223_, 0, v___x_1220_);
lean_ctor_set(v___x_1223_, 1, v___x_1222_);
v_x_1212_ = v___x_1223_;
v_x_1213_ = v_tail_1215_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1(lean_object* v_x_1227_, lean_object* v_x_1228_, lean_object* v_x_1229_){
_start:
{
if (lean_obj_tag(v_x_1229_) == 0)
{
lean_dec(v_x_1227_);
return v_x_1228_;
}
else
{
lean_object* v_head_1230_; lean_object* v_tail_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1242_; 
v_head_1230_ = lean_ctor_get(v_x_1229_, 0);
v_tail_1231_ = lean_ctor_get(v_x_1229_, 1);
v_isSharedCheck_1242_ = !lean_is_exclusive(v_x_1229_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1233_ = v_x_1229_;
v_isShared_1234_ = v_isSharedCheck_1242_;
goto v_resetjp_1232_;
}
else
{
lean_inc(v_tail_1231_);
lean_inc(v_head_1230_);
lean_dec(v_x_1229_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1242_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
lean_object* v___x_1236_; 
lean_inc(v_x_1227_);
if (v_isShared_1234_ == 0)
{
lean_ctor_set_tag(v___x_1233_, 5);
lean_ctor_set(v___x_1233_, 1, v_x_1227_);
lean_ctor_set(v___x_1233_, 0, v_x_1228_);
v___x_1236_ = v___x_1233_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_x_1228_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v_x_1227_);
v___x_1236_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; 
v___x_1237_ = l_String_quote(v_head_1230_);
v___x_1238_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1238_, 0, v___x_1237_);
v___x_1239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1236_);
lean_ctor_set(v___x_1239_, 1, v___x_1238_);
v___x_1240_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1_spec__3(v_x_1227_, v___x_1239_, v_tail_1231_);
return v___x_1240_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(lean_object* v___y_1243_){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1244_ = l_String_quote(v___y_1243_);
v___x_1245_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1244_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0(lean_object* v_x_1246_, lean_object* v_x_1247_){
_start:
{
if (lean_obj_tag(v_x_1246_) == 0)
{
lean_object* v___x_1248_; 
lean_dec(v_x_1247_);
v___x_1248_ = lean_box(0);
return v___x_1248_;
}
else
{
lean_object* v_tail_1249_; 
v_tail_1249_ = lean_ctor_get(v_x_1246_, 1);
if (lean_obj_tag(v_tail_1249_) == 0)
{
lean_object* v_head_1250_; lean_object* v___x_1251_; 
lean_dec(v_x_1247_);
v_head_1250_ = lean_ctor_get(v_x_1246_, 0);
lean_inc(v_head_1250_);
lean_dec_ref_known(v_x_1246_, 2);
v___x_1251_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(v_head_1250_);
return v___x_1251_;
}
else
{
lean_object* v_head_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; 
lean_inc(v_tail_1249_);
v_head_1252_ = lean_ctor_get(v_x_1246_, 0);
lean_inc(v_head_1252_);
lean_dec_ref_known(v_x_1246_, 2);
v___x_1253_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(v_head_1252_);
v___x_1254_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1(v_x_1247_, v___x_1253_, v_tail_1249_);
return v___x_1254_;
}
}
}
}
static lean_object* _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1266_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__2));
v___x_1267_ = lean_string_length(v___x_1266_);
return v___x_1267_;
}
}
static lean_object* _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1268_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7);
v___x_1269_ = lean_nat_to_int(v___x_1268_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(lean_object* v_a_1274_){
_start:
{
if (lean_obj_tag(v_a_1274_) == 0)
{
lean_object* v___x_1275_; 
v___x_1275_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1));
return v___x_1275_;
}
else
{
lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1276_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1277_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0(v_a_1274_, v___x_1276_);
v___x_1278_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8);
v___x_1279_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9));
v___x_1280_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v___x_1277_);
v___x_1281_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1280_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
v___x_1283_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1278_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
v___x_1284_ = l_Std_Format_fill(v___x_1283_);
return v___x_1284_;
}
}
}
static lean_object* _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3(void){
_start:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1291_ = lean_unsigned_to_nat(2u);
v___x_1292_ = lean_nat_to_int(v___x_1291_);
return v___x_1292_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4(void){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1293_ = lean_unsigned_to_nat(1u);
v___x_1294_ = lean_nat_to_int(v___x_1293_);
return v___x_1294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprPreresolved_repr(lean_object* v_x_1301_, lean_object* v_prec_1302_){
_start:
{
if (lean_obj_tag(v_x_1301_) == 0)
{
lean_object* v_ns_1303_; lean_object* v___y_1305_; lean_object* v___x_1314_; uint8_t v___x_1315_; 
v_ns_1303_ = lean_ctor_get(v_x_1301_, 0);
lean_inc(v_ns_1303_);
lean_dec_ref_known(v_x_1301_, 1);
v___x_1314_ = lean_unsigned_to_nat(1024u);
v___x_1315_ = lean_nat_dec_le(v___x_1314_, v_prec_1302_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; 
v___x_1316_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1305_ = v___x_1316_;
goto v___jp_1304_;
}
else
{
lean_object* v___x_1317_; 
v___x_1317_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1305_ = v___x_1317_;
goto v___jp_1304_;
}
v___jp_1304_:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1306_ = ((lean_object*)(l_Lean_Syntax_instReprPreresolved_repr___closed__2));
v___x_1307_ = lean_unsigned_to_nat(1024u);
v___x_1308_ = l_Lean_Name_reprPrec(v_ns_1303_, v___x_1307_);
v___x_1309_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1306_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
lean_inc(v___y_1305_);
v___x_1310_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1310_, 0, v___y_1305_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
v___x_1311_ = 0;
v___x_1312_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1312_, 0, v___x_1310_);
lean_ctor_set_uint8(v___x_1312_, sizeof(void*)*1, v___x_1311_);
v___x_1313_ = l_Repr_addAppParen(v___x_1312_, v_prec_1302_);
return v___x_1313_;
}
}
else
{
lean_object* v_n_1318_; lean_object* v_fields_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1343_; 
v_n_1318_ = lean_ctor_get(v_x_1301_, 0);
v_fields_1319_ = lean_ctor_get(v_x_1301_, 1);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_x_1301_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1321_ = v_x_1301_;
v_isShared_1322_ = v_isSharedCheck_1343_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_fields_1319_);
lean_inc(v_n_1318_);
lean_dec(v_x_1301_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1343_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v___y_1324_; lean_object* v___x_1339_; uint8_t v___x_1340_; 
v___x_1339_ = lean_unsigned_to_nat(1024u);
v___x_1340_ = lean_nat_dec_le(v___x_1339_, v_prec_1302_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; 
v___x_1341_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1324_ = v___x_1341_;
goto v___jp_1323_;
}
else
{
lean_object* v___x_1342_; 
v___x_1342_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1324_ = v___x_1342_;
goto v___jp_1323_;
}
v___jp_1323_:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1330_; 
v___x_1325_ = lean_box(1);
v___x_1326_ = ((lean_object*)(l_Lean_Syntax_instReprPreresolved_repr___closed__7));
v___x_1327_ = lean_unsigned_to_nat(1024u);
v___x_1328_ = l_Lean_Name_reprPrec(v_n_1318_, v___x_1327_);
if (v_isShared_1322_ == 0)
{
lean_ctor_set_tag(v___x_1321_, 5);
lean_ctor_set(v___x_1321_, 1, v___x_1328_);
lean_ctor_set(v___x_1321_, 0, v___x_1326_);
v___x_1330_ = v___x_1321_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v___x_1326_);
lean_ctor_set(v_reuseFailAlloc_1338_, 1, v___x_1328_);
v___x_1330_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1331_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1330_);
lean_ctor_set(v___x_1331_, 1, v___x_1325_);
v___x_1332_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(v_fields_1319_);
v___x_1333_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1331_);
lean_ctor_set(v___x_1333_, 1, v___x_1332_);
lean_inc(v___y_1324_);
v___x_1334_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1334_, 0, v___y_1324_);
lean_ctor_set(v___x_1334_, 1, v___x_1333_);
v___x_1335_ = 0;
v___x_1336_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1336_, 0, v___x_1334_);
lean_ctor_set_uint8(v___x_1336_, sizeof(void*)*1, v___x_1335_);
v___x_1337_ = l_Repr_addAppParen(v___x_1336_, v_prec_1302_);
return v___x_1337_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprPreresolved_repr___boxed(lean_object* v_x_1344_, lean_object* v_prec_1345_){
_start:
{
lean_object* v_res_1346_; 
v_res_1346_ = l_Lean_Syntax_instReprPreresolved_repr(v_x_1344_, v_prec_1345_);
lean_dec(v_prec_1345_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__1(lean_object* v_a_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = lean_nat_to_int(v_a_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0(lean_object* v_a_1349_, lean_object* v_n_1350_){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(v_a_1349_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___boxed(lean_object* v_a_1352_, lean_object* v_n_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0(v_a_1352_, v_n_1353_);
lean_dec(v_n_1353_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(lean_object* v___y_1357_){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = lean_unsigned_to_nat(0u);
v___x_1359_ = l_Lean_Syntax_instReprPreresolved_repr(v___y_1357_, v___x_1358_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4_spec__6(lean_object* v_x_1360_, lean_object* v_x_1361_, lean_object* v_x_1362_){
_start:
{
if (lean_obj_tag(v_x_1362_) == 0)
{
lean_dec(v_x_1360_);
return v_x_1361_;
}
else
{
lean_object* v_head_1363_; lean_object* v_tail_1364_; lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1375_; 
v_head_1363_ = lean_ctor_get(v_x_1362_, 0);
v_tail_1364_ = lean_ctor_get(v_x_1362_, 1);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_x_1362_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1366_ = v_x_1362_;
v_isShared_1367_ = v_isSharedCheck_1375_;
goto v_resetjp_1365_;
}
else
{
lean_inc(v_tail_1364_);
lean_inc(v_head_1363_);
lean_dec(v_x_1362_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1375_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
lean_object* v___x_1369_; 
lean_inc(v_x_1360_);
if (v_isShared_1367_ == 0)
{
lean_ctor_set_tag(v___x_1366_, 5);
lean_ctor_set(v___x_1366_, 1, v_x_1360_);
lean_ctor_set(v___x_1366_, 0, v_x_1361_);
v___x_1369_ = v___x_1366_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v_x_1361_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_x_1360_);
v___x_1369_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1370_ = lean_unsigned_to_nat(0u);
v___x_1371_ = l_Lean_Syntax_instReprPreresolved_repr(v_head_1363_, v___x_1370_);
v___x_1372_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1369_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
v_x_1361_ = v___x_1372_;
v_x_1362_ = v_tail_1364_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4(lean_object* v_x_1376_, lean_object* v_x_1377_, lean_object* v_x_1378_){
_start:
{
if (lean_obj_tag(v_x_1378_) == 0)
{
lean_dec(v_x_1376_);
return v_x_1377_;
}
else
{
lean_object* v_head_1379_; lean_object* v_tail_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1391_; 
v_head_1379_ = lean_ctor_get(v_x_1378_, 0);
v_tail_1380_ = lean_ctor_get(v_x_1378_, 1);
v_isSharedCheck_1391_ = !lean_is_exclusive(v_x_1378_);
if (v_isSharedCheck_1391_ == 0)
{
v___x_1382_ = v_x_1378_;
v_isShared_1383_ = v_isSharedCheck_1391_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_tail_1380_);
lean_inc(v_head_1379_);
lean_dec(v_x_1378_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1391_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1385_; 
lean_inc(v_x_1376_);
if (v_isShared_1383_ == 0)
{
lean_ctor_set_tag(v___x_1382_, 5);
lean_ctor_set(v___x_1382_, 1, v_x_1376_);
lean_ctor_set(v___x_1382_, 0, v_x_1377_);
v___x_1385_ = v___x_1382_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v_x_1377_);
lean_ctor_set(v_reuseFailAlloc_1390_, 1, v_x_1376_);
v___x_1385_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v___x_1386_ = lean_unsigned_to_nat(0u);
v___x_1387_ = l_Lean_Syntax_instReprPreresolved_repr(v_head_1379_, v___x_1386_);
v___x_1388_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1385_);
lean_ctor_set(v___x_1388_, 1, v___x_1387_);
v___x_1389_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4_spec__6(v_x_1376_, v___x_1388_, v_tail_1380_);
return v___x_1389_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2(lean_object* v_x_1392_, lean_object* v_x_1393_){
_start:
{
if (lean_obj_tag(v_x_1392_) == 0)
{
lean_object* v___x_1394_; 
lean_dec(v_x_1393_);
v___x_1394_ = lean_box(0);
return v___x_1394_;
}
else
{
lean_object* v_tail_1395_; 
v_tail_1395_ = lean_ctor_get(v_x_1392_, 1);
if (lean_obj_tag(v_tail_1395_) == 0)
{
lean_object* v_head_1396_; lean_object* v___x_1397_; 
lean_dec(v_x_1393_);
v_head_1396_ = lean_ctor_get(v_x_1392_, 0);
lean_inc(v_head_1396_);
lean_dec_ref_known(v_x_1392_, 2);
v___x_1397_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(v_head_1396_);
return v___x_1397_;
}
else
{
lean_object* v_head_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; 
lean_inc(v_tail_1395_);
v_head_1398_ = lean_ctor_get(v_x_1392_, 0);
lean_inc(v_head_1398_);
lean_dec_ref_known(v_x_1392_, 2);
v___x_1399_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(v_head_1398_);
v___x_1400_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4(v_x_1393_, v___x_1399_, v_tail_1395_);
return v___x_1400_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(lean_object* v_a_1401_){
_start:
{
if (lean_obj_tag(v_a_1401_) == 0)
{
lean_object* v___x_1402_; 
v___x_1402_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1));
return v___x_1402_;
}
else
{
lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; uint8_t v___x_1411_; lean_object* v___x_1412_; 
v___x_1403_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1404_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2(v_a_1401_, v___x_1403_);
v___x_1405_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8);
v___x_1406_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9));
v___x_1407_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
lean_ctor_set(v___x_1407_, 1, v___x_1404_);
v___x_1408_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1409_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1407_);
lean_ctor_set(v___x_1409_, 1, v___x_1408_);
v___x_1410_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1405_);
lean_ctor_set(v___x_1410_, 1, v___x_1409_);
v___x_1411_ = 0;
v___x_1412_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1412_, 0, v___x_1410_);
lean_ctor_set_uint8(v___x_1412_, sizeof(void*)*1, v___x_1411_);
return v___x_1412_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1422_, lean_object* v_x_1423_, lean_object* v_x_1424_){
_start:
{
if (lean_obj_tag(v_x_1424_) == 0)
{
lean_dec(v_x_1422_);
return v_x_1423_;
}
else
{
lean_object* v_head_1425_; lean_object* v_tail_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1437_; 
v_head_1425_ = lean_ctor_get(v_x_1424_, 0);
v_tail_1426_ = lean_ctor_get(v_x_1424_, 1);
v_isSharedCheck_1437_ = !lean_is_exclusive(v_x_1424_);
if (v_isSharedCheck_1437_ == 0)
{
v___x_1428_ = v_x_1424_;
v_isShared_1429_ = v_isSharedCheck_1437_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_tail_1426_);
lean_inc(v_head_1425_);
lean_dec(v_x_1424_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1437_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1431_; 
lean_inc(v_x_1422_);
if (v_isShared_1429_ == 0)
{
lean_ctor_set_tag(v___x_1428_, 5);
lean_ctor_set(v___x_1428_, 1, v_x_1422_);
lean_ctor_set(v___x_1428_, 0, v_x_1423_);
v___x_1431_ = v___x_1428_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_x_1423_);
lean_ctor_set(v_reuseFailAlloc_1436_, 1, v_x_1422_);
v___x_1431_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1432_ = lean_unsigned_to_nat(0u);
v___x_1433_ = l_Lean_Syntax_instRepr_repr(v_head_1425_, v___x_1432_);
v___x_1434_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1434_, 0, v___x_1431_);
lean_ctor_set(v___x_1434_, 1, v___x_1433_);
v_x_1423_ = v___x_1434_;
v_x_1424_ = v_tail_1426_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1(lean_object* v_x_1438_, lean_object* v_x_1439_, lean_object* v_x_1440_){
_start:
{
if (lean_obj_tag(v_x_1440_) == 0)
{
lean_dec(v_x_1438_);
return v_x_1439_;
}
else
{
lean_object* v_head_1441_; lean_object* v_tail_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1453_; 
v_head_1441_ = lean_ctor_get(v_x_1440_, 0);
v_tail_1442_ = lean_ctor_get(v_x_1440_, 1);
v_isSharedCheck_1453_ = !lean_is_exclusive(v_x_1440_);
if (v_isSharedCheck_1453_ == 0)
{
v___x_1444_ = v_x_1440_;
v_isShared_1445_ = v_isSharedCheck_1453_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_tail_1442_);
lean_inc(v_head_1441_);
lean_dec(v_x_1440_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1453_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1447_; 
lean_inc(v_x_1438_);
if (v_isShared_1445_ == 0)
{
lean_ctor_set_tag(v___x_1444_, 5);
lean_ctor_set(v___x_1444_, 1, v_x_1438_);
lean_ctor_set(v___x_1444_, 0, v_x_1439_);
v___x_1447_ = v___x_1444_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_x_1439_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v_x_1438_);
v___x_1447_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1448_ = lean_unsigned_to_nat(0u);
v___x_1449_ = l_Lean_Syntax_instRepr_repr(v_head_1441_, v___x_1448_);
v___x_1450_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1450_, 0, v___x_1447_);
lean_ctor_set(v___x_1450_, 1, v___x_1449_);
v___x_1451_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1_spec__3(v_x_1438_, v___x_1450_, v_tail_1442_);
return v___x_1451_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0(lean_object* v_x_1454_, lean_object* v_x_1455_){
_start:
{
if (lean_obj_tag(v_x_1454_) == 0)
{
lean_object* v___x_1456_; 
lean_dec(v_x_1455_);
v___x_1456_ = lean_box(0);
return v___x_1456_;
}
else
{
lean_object* v_tail_1457_; 
v_tail_1457_ = lean_ctor_get(v_x_1454_, 1);
if (lean_obj_tag(v_tail_1457_) == 0)
{
lean_object* v_head_1458_; lean_object* v___x_1459_; 
lean_dec(v_x_1455_);
v_head_1458_ = lean_ctor_get(v_x_1454_, 0);
lean_inc(v_head_1458_);
lean_dec_ref_known(v_x_1454_, 2);
v___x_1459_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(v_head_1458_);
return v___x_1459_;
}
else
{
lean_object* v_head_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; 
lean_inc(v_tail_1457_);
v_head_1460_ = lean_ctor_get(v_x_1454_, 0);
lean_inc(v_head_1460_);
lean_dec_ref_known(v_x_1454_, 2);
v___x_1461_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(v_head_1460_);
v___x_1462_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1(v_x_1455_, v___x_1461_, v_tail_1457_);
return v___x_1462_;
}
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1464_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__0));
v___x_1465_ = lean_string_length(v___x_1464_);
return v___x_1465_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1466_ = lean_obj_once(&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1, &l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1_once, _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1);
v___x_1467_ = lean_nat_to_int(v___x_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0(lean_object* v_xs_1473_){
_start:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; uint8_t v___x_1476_; 
v___x_1474_ = lean_array_get_size(v_xs_1473_);
v___x_1475_ = lean_unsigned_to_nat(0u);
v___x_1476_ = lean_nat_dec_eq(v___x_1474_, v___x_1475_);
if (v___x_1476_ == 0)
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; 
v___x_1477_ = lean_array_to_list(v_xs_1473_);
v___x_1478_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1479_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0(v___x_1477_, v___x_1478_);
v___x_1480_ = lean_obj_once(&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2, &l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2_once, _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2);
v___x_1481_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__3));
v___x_1482_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
lean_ctor_set(v___x_1482_, 1, v___x_1479_);
v___x_1483_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1484_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1482_);
lean_ctor_set(v___x_1484_, 1, v___x_1483_);
v___x_1485_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1480_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
v___x_1486_ = l_Std_Format_fill(v___x_1485_);
return v___x_1486_;
}
else
{
lean_object* v___x_1487_; 
lean_dec_ref(v_xs_1473_);
v___x_1487_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__5));
return v___x_1487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instRepr_repr(lean_object* v_x_1501_, lean_object* v_prec_1502_){
_start:
{
lean_object* v___y_1504_; 
switch(lean_obj_tag(v_x_1501_))
{
case 0:
{
lean_object* v___x_1510_; uint8_t v___x_1511_; 
v___x_1510_ = lean_unsigned_to_nat(1024u);
v___x_1511_ = lean_nat_dec_le(v___x_1510_, v_prec_1502_);
if (v___x_1511_ == 0)
{
lean_object* v___x_1512_; 
v___x_1512_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1504_ = v___x_1512_;
goto v___jp_1503_;
}
else
{
lean_object* v___x_1513_; 
v___x_1513_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1504_ = v___x_1513_;
goto v___jp_1503_;
}
}
case 1:
{
lean_object* v_info_1514_; lean_object* v_kind_1515_; lean_object* v_args_1516_; lean_object* v___y_1518_; lean_object* v___x_1534_; uint8_t v___x_1535_; 
v_info_1514_ = lean_ctor_get(v_x_1501_, 0);
lean_inc(v_info_1514_);
v_kind_1515_ = lean_ctor_get(v_x_1501_, 1);
lean_inc(v_kind_1515_);
v_args_1516_ = lean_ctor_get(v_x_1501_, 2);
lean_inc_ref(v_args_1516_);
lean_dec_ref_known(v_x_1501_, 3);
v___x_1534_ = lean_unsigned_to_nat(1024u);
v___x_1535_ = lean_nat_dec_le(v___x_1534_, v_prec_1502_);
if (v___x_1535_ == 0)
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1518_ = v___x_1536_;
goto v___jp_1517_;
}
else
{
lean_object* v___x_1537_; 
v___x_1537_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1518_ = v___x_1537_;
goto v___jp_1517_;
}
v___jp_1517_:
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; uint8_t v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___x_1519_ = lean_box(1);
v___x_1520_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__4));
v___x_1521_ = lean_unsigned_to_nat(1024u);
v___x_1522_ = l_instReprSourceInfo_repr(v_info_1514_, v___x_1521_);
v___x_1523_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1520_);
lean_ctor_set(v___x_1523_, 1, v___x_1522_);
v___x_1524_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1523_);
lean_ctor_set(v___x_1524_, 1, v___x_1519_);
v___x_1525_ = l_Lean_Name_reprPrec(v_kind_1515_, v___x_1521_);
v___x_1526_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1524_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
v___x_1527_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1526_);
lean_ctor_set(v___x_1527_, 1, v___x_1519_);
v___x_1528_ = l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0(v_args_1516_);
v___x_1529_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1527_);
lean_ctor_set(v___x_1529_, 1, v___x_1528_);
lean_inc(v___y_1518_);
v___x_1530_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___y_1518_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
v___x_1531_ = 0;
v___x_1532_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1532_, 0, v___x_1530_);
lean_ctor_set_uint8(v___x_1532_, sizeof(void*)*1, v___x_1531_);
v___x_1533_ = l_Repr_addAppParen(v___x_1532_, v_prec_1502_);
return v___x_1533_;
}
}
case 2:
{
lean_object* v_info_1538_; lean_object* v_val_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1564_; 
v_info_1538_ = lean_ctor_get(v_x_1501_, 0);
v_val_1539_ = lean_ctor_get(v_x_1501_, 1);
v_isSharedCheck_1564_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1541_ = v_x_1501_;
v_isShared_1542_ = v_isSharedCheck_1564_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_val_1539_);
lean_inc(v_info_1538_);
lean_dec(v_x_1501_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1564_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___y_1544_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1560_ = lean_unsigned_to_nat(1024u);
v___x_1561_ = lean_nat_dec_le(v___x_1560_, v_prec_1502_);
if (v___x_1561_ == 0)
{
lean_object* v___x_1562_; 
v___x_1562_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1544_ = v___x_1562_;
goto v___jp_1543_;
}
else
{
lean_object* v___x_1563_; 
v___x_1563_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1544_ = v___x_1563_;
goto v___jp_1543_;
}
v___jp_1543_:
{
lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1550_; 
v___x_1545_ = lean_box(1);
v___x_1546_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__7));
v___x_1547_ = lean_unsigned_to_nat(1024u);
v___x_1548_ = l_instReprSourceInfo_repr(v_info_1538_, v___x_1547_);
if (v_isShared_1542_ == 0)
{
lean_ctor_set_tag(v___x_1541_, 5);
lean_ctor_set(v___x_1541_, 1, v___x_1548_);
lean_ctor_set(v___x_1541_, 0, v___x_1546_);
v___x_1550_ = v___x_1541_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v___x_1546_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v___x_1548_);
v___x_1550_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; uint8_t v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1551_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1550_);
lean_ctor_set(v___x_1551_, 1, v___x_1545_);
v___x_1552_ = l_String_quote(v_val_1539_);
v___x_1553_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
v___x_1554_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1551_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
lean_inc(v___y_1544_);
v___x_1555_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1555_, 0, v___y_1544_);
lean_ctor_set(v___x_1555_, 1, v___x_1554_);
v___x_1556_ = 0;
v___x_1557_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1557_, 0, v___x_1555_);
lean_ctor_set_uint8(v___x_1557_, sizeof(void*)*1, v___x_1556_);
v___x_1558_ = l_Repr_addAppParen(v___x_1557_, v_prec_1502_);
return v___x_1558_;
}
}
}
}
default: 
{
lean_object* v_info_1565_; lean_object* v_rawVal_1566_; lean_object* v_val_1567_; lean_object* v_preresolved_1568_; lean_object* v___y_1570_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v_info_1565_ = lean_ctor_get(v_x_1501_, 0);
lean_inc(v_info_1565_);
v_rawVal_1566_ = lean_ctor_get(v_x_1501_, 1);
lean_inc_ref(v_rawVal_1566_);
v_val_1567_ = lean_ctor_get(v_x_1501_, 2);
lean_inc(v_val_1567_);
v_preresolved_1568_ = lean_ctor_get(v_x_1501_, 3);
lean_inc(v_preresolved_1568_);
lean_dec_ref_known(v_x_1501_, 4);
v___x_1593_ = lean_unsigned_to_nat(1024u);
v___x_1594_ = lean_nat_dec_le(v___x_1593_, v_prec_1502_);
if (v___x_1594_ == 0)
{
lean_object* v___x_1595_; 
v___x_1595_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1570_ = v___x_1595_;
goto v___jp_1569_;
}
else
{
lean_object* v___x_1596_; 
v___x_1596_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1570_ = v___x_1596_;
goto v___jp_1569_;
}
v___jp_1569_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1571_ = lean_box(1);
v___x_1572_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__10));
v___x_1573_ = lean_unsigned_to_nat(1024u);
v___x_1574_ = l_instReprSourceInfo_repr(v_info_1565_, v___x_1573_);
v___x_1575_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1572_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v___x_1576_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1575_);
lean_ctor_set(v___x_1576_, 1, v___x_1571_);
v___x_1577_ = lean_substring_tostring(v_rawVal_1566_);
v___x_1578_ = l_String_quote(v___x_1577_);
v___x_1579_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__11));
v___x_1580_ = lean_string_append(v___x_1578_, v___x_1579_);
v___x_1581_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1580_);
v___x_1582_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1576_);
lean_ctor_set(v___x_1582_, 1, v___x_1581_);
v___x_1583_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1582_);
lean_ctor_set(v___x_1583_, 1, v___x_1571_);
v___x_1584_ = l_Lean_Name_reprPrec(v_val_1567_, v___x_1573_);
v___x_1585_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1583_);
lean_ctor_set(v___x_1585_, 1, v___x_1584_);
v___x_1586_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1586_, 0, v___x_1585_);
lean_ctor_set(v___x_1586_, 1, v___x_1571_);
v___x_1587_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(v_preresolved_1568_);
v___x_1588_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1586_);
lean_ctor_set(v___x_1588_, 1, v___x_1587_);
lean_inc(v___y_1570_);
v___x_1589_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1589_, 0, v___y_1570_);
lean_ctor_set(v___x_1589_, 1, v___x_1588_);
v___x_1590_ = 0;
v___x_1591_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1591_, 0, v___x_1589_);
lean_ctor_set_uint8(v___x_1591_, sizeof(void*)*1, v___x_1590_);
v___x_1592_ = l_Repr_addAppParen(v___x_1591_, v_prec_1502_);
return v___x_1592_;
}
}
}
v___jp_1503_:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; uint8_t v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1505_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__1));
lean_inc(v___y_1504_);
v___x_1506_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1506_, 0, v___y_1504_);
lean_ctor_set(v___x_1506_, 1, v___x_1505_);
v___x_1507_ = 0;
v___x_1508_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1508_, 0, v___x_1506_);
lean_ctor_set_uint8(v___x_1508_, sizeof(void*)*1, v___x_1507_);
v___x_1509_ = l_Repr_addAppParen(v___x_1508_, v_prec_1502_);
return v___x_1509_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(lean_object* v___y_1597_){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1598_ = lean_unsigned_to_nat(0u);
v___x_1599_ = l_Lean_Syntax_instRepr_repr(v___y_1597_, v___x_1598_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instRepr_repr___boxed(lean_object* v_x_1600_, lean_object* v_prec_1601_){
_start:
{
lean_object* v_res_1602_; 
v_res_1602_ = l_Lean_Syntax_instRepr_repr(v_x_1600_, v_prec_1601_);
lean_dec(v_prec_1601_);
return v_res_1602_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1(lean_object* v_a_1603_, lean_object* v_n_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(v_a_1603_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___boxed(lean_object* v_a_1606_, lean_object* v_n_1607_){
_start:
{
lean_object* v_res_1608_; 
v_res_1608_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1(v_a_1606_, v_n_1607_);
lean_dec(v_n_1607_);
return v_res_1608_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = lean_unsigned_to_nat(7u);
v___x_1625_ = lean_nat_to_int(v___x_1624_);
return v___x_1625_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__0));
v___x_1628_ = lean_string_length(v___x_1627_);
return v___x_1628_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1629_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9);
v___x_1630_ = lean_nat_to_int(v___x_1629_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg(lean_object* v_x_1635_){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; uint8_t v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1636_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__6));
v___x_1637_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_1638_ = lean_unsigned_to_nat(0u);
v___x_1639_ = l_Lean_Syntax_instRepr_repr(v_x_1635_, v___x_1638_);
v___x_1640_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1637_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
v___x_1641_ = 0;
v___x_1642_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1642_, 0, v___x_1640_);
lean_ctor_set_uint8(v___x_1642_, sizeof(void*)*1, v___x_1641_);
v___x_1643_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1643_, 0, v___x_1636_);
lean_ctor_set(v___x_1643_, 1, v___x_1642_);
v___x_1644_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_1645_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_1646_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1645_);
lean_ctor_set(v___x_1646_, 1, v___x_1643_);
v___x_1647_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_1648_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1646_);
lean_ctor_set(v___x_1648_, 1, v___x_1647_);
v___x_1649_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1644_);
lean_ctor_set(v___x_1649_, 1, v___x_1648_);
v___x_1650_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1650_, 0, v___x_1649_);
lean_ctor_set_uint8(v___x_1650_, sizeof(void*)*1, v___x_1641_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr(lean_object* v_ks_1651_, lean_object* v_x_1652_, lean_object* v_prec_1653_){
_start:
{
lean_object* v___x_1654_; 
v___x_1654_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_x_1652_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr___boxed(lean_object* v_ks_1655_, lean_object* v_x_1656_, lean_object* v_prec_1657_){
_start:
{
lean_object* v_res_1658_; 
v_res_1658_ = l_Lean_Syntax_instReprTSyntax_repr(v_ks_1655_, v_x_1656_, v_prec_1657_);
lean_dec(v_prec_1657_);
lean_dec(v_ks_1655_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax(lean_object* v_ks_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = lean_alloc_closure((void*)(l_Lean_Syntax_instReprTSyntax_repr___boxed), 3, 1);
lean_closure_set(v___x_1660_, 0, v_ks_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0(lean_object* v_stx_1661_){
_start:
{
lean_inc(v_stx_1661_);
return v_stx_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0___boxed(lean_object* v_stx_1662_){
_start:
{
lean_object* v_res_1663_; 
v_res_1663_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0(v_stx_1662_);
lean_dec(v_stx_1662_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg(){
_start:
{
lean_object* v___f_1666_; 
v___f_1666_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___boxed(lean_object* v___dummy_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg();
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil(lean_object* v_k_1669_, lean_object* v_ks_1670_){
_start:
{
lean_object* v___f_1671_; 
v___f_1671_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___boxed(lean_object* v_k_1672_, lean_object* v_ks_1673_){
_start:
{
lean_object* v_res_1674_; 
v_res_1674_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil(v_k_1672_, v_ks_1673_);
lean_dec(v_ks_1673_);
lean_dec(v_k_1672_);
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg(){
_start:
{
lean_object* v___f_1676_; 
v___f_1676_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1676_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg___boxed(lean_object* v___dummy_1677_){
_start:
{
lean_object* v_res_1678_; 
v_res_1678_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg();
return v_res_1678_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind(lean_object* v_ks_1679_, lean_object* v_k_x27_1680_){
_start:
{
lean_object* v___f_1681_; 
v___f_1681_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___boxed(lean_object* v_ks_1682_, lean_object* v_k_x27_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKind(v_ks_1682_, v_k_x27_1683_);
lean_dec(v_k_x27_1683_);
lean_dec(v_ks_1682_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeIdentTerm___lam__0(lean_object* v_s_1685_){
_start:
{
lean_inc(v_s_1685_);
return v_s_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeIdentTerm___lam__0___boxed(lean_object* v_s_1686_){
_start:
{
lean_object* v_res_1687_; 
v_res_1687_ = l_Lean_TSyntax_instCoeIdentTerm___lam__0(v_s_1686_);
lean_dec(v_s_1686_);
return v_res_1687_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeDepTermMkIdentIdent(lean_object* v_info_1690_, lean_object* v_ss_1691_, lean_object* v_n_1692_, lean_object* v_res_1693_){
_start:
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1694_, 0, v_info_1690_);
lean_ctor_set(v___x_1694_, 1, v_ss_1691_);
lean_ctor_set(v___x_1694_, 2, v_n_1692_);
lean_ctor_set(v___x_1694_, 3, v_res_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg(){
_start:
{
lean_object* v___f_1705_; 
v___f_1705_ = ((lean_object*)(l_Lean_TSyntax_instCoeIdentTerm___closed__0));
return v___f_1705_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg___boxed(lean_object* v___dummy_1706_){
_start:
{
lean_object* v_res_1707_; 
v_res_1707_ = l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg();
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax(lean_object* v_k_1708_){
_start:
{
lean_object* v___f_1709_; 
v___f_1709_ = ((lean_object*)(l_Lean_TSyntax_instCoeIdentTerm___closed__0));
return v___f_1709_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___boxed(lean_object* v_k_1710_){
_start:
{
lean_object* v_res_1711_; 
v_res_1711_ = l_Lean_TSyntax_Compat_instCoeTailSyntax(v_k_1710_);
lean_dec(v_k_1710_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSyntaxArray(lean_object* v_k_1712_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_alloc_closure((void*)(l_Lean_TSyntaxArray_mkImpl___boxed), 2, 1);
lean_closure_set(v___x_1713_, 0, v_k_1712_);
return v___x_1713_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(lean_object* v_x_1714_, lean_object* v_x_1715_){
_start:
{
if (lean_obj_tag(v_x_1714_) == 0)
{
if (lean_obj_tag(v_x_1715_) == 0)
{
uint8_t v___x_1716_; 
v___x_1716_ = 1;
return v___x_1716_;
}
else
{
uint8_t v___x_1717_; 
v___x_1717_ = 0;
return v___x_1717_;
}
}
else
{
if (lean_obj_tag(v_x_1715_) == 0)
{
uint8_t v___x_1718_; 
v___x_1718_ = 0;
return v___x_1718_;
}
else
{
lean_object* v_head_1719_; lean_object* v_tail_1720_; lean_object* v_head_1721_; lean_object* v_tail_1722_; uint8_t v___x_1723_; 
v_head_1719_ = lean_ctor_get(v_x_1714_, 0);
v_tail_1720_ = lean_ctor_get(v_x_1714_, 1);
v_head_1721_ = lean_ctor_get(v_x_1715_, 0);
v_tail_1722_ = lean_ctor_get(v_x_1715_, 1);
v___x_1723_ = lean_string_dec_eq(v_head_1719_, v_head_1721_);
if (v___x_1723_ == 0)
{
return v___x_1723_;
}
else
{
v_x_1714_ = v_tail_1720_;
v_x_1715_ = v_tail_1722_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0___boxed(lean_object* v_x_1725_, lean_object* v_x_1726_){
_start:
{
uint8_t v_res_1727_; lean_object* v_r_1728_; 
v_res_1727_ = l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(v_x_1725_, v_x_1726_);
lean_dec(v_x_1726_);
lean_dec(v_x_1725_);
v_r_1728_ = lean_box(v_res_1727_);
return v_r_1728_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_instBEqPreresolved_beq(lean_object* v_x_1729_, lean_object* v_x_1730_){
_start:
{
if (lean_obj_tag(v_x_1729_) == 0)
{
if (lean_obj_tag(v_x_1730_) == 0)
{
lean_object* v_ns_1731_; lean_object* v_ns_1732_; uint8_t v___x_1733_; 
v_ns_1731_ = lean_ctor_get(v_x_1729_, 0);
v_ns_1732_ = lean_ctor_get(v_x_1730_, 0);
v___x_1733_ = lean_name_eq(v_ns_1731_, v_ns_1732_);
return v___x_1733_;
}
else
{
uint8_t v___x_1734_; 
v___x_1734_ = 0;
return v___x_1734_;
}
}
else
{
if (lean_obj_tag(v_x_1730_) == 1)
{
lean_object* v_n_1735_; lean_object* v_fields_1736_; lean_object* v_n_1737_; lean_object* v_fields_1738_; uint8_t v___x_1739_; 
v_n_1735_ = lean_ctor_get(v_x_1729_, 0);
v_fields_1736_ = lean_ctor_get(v_x_1729_, 1);
v_n_1737_ = lean_ctor_get(v_x_1730_, 0);
v_fields_1738_ = lean_ctor_get(v_x_1730_, 1);
v___x_1739_ = lean_name_eq(v_n_1735_, v_n_1737_);
if (v___x_1739_ == 0)
{
return v___x_1739_;
}
else
{
uint8_t v___x_1740_; 
v___x_1740_ = l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(v_fields_1736_, v_fields_1738_);
return v___x_1740_;
}
}
else
{
uint8_t v___x_1741_; 
v___x_1741_ = 0;
return v___x_1741_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqPreresolved_beq___boxed(lean_object* v_x_1742_, lean_object* v_x_1743_){
_start:
{
uint8_t v_res_1744_; lean_object* v_r_1745_; 
v_res_1744_ = l_Lean_Syntax_instBEqPreresolved_beq(v_x_1742_, v_x_1743_);
lean_dec_ref(v_x_1743_);
lean_dec_ref(v_x_1742_);
v_r_1745_ = lean_box(v_res_1744_);
return v_r_1745_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_structEq_spec__1(lean_object* v_x_1748_, lean_object* v_x_1749_){
_start:
{
if (lean_obj_tag(v_x_1748_) == 0)
{
if (lean_obj_tag(v_x_1749_) == 0)
{
uint8_t v___x_1750_; 
v___x_1750_ = 1;
return v___x_1750_;
}
else
{
uint8_t v___x_1751_; 
v___x_1751_ = 0;
return v___x_1751_;
}
}
else
{
if (lean_obj_tag(v_x_1749_) == 0)
{
uint8_t v___x_1752_; 
v___x_1752_ = 0;
return v___x_1752_;
}
else
{
lean_object* v_head_1753_; lean_object* v_tail_1754_; lean_object* v_head_1755_; lean_object* v_tail_1756_; uint8_t v___x_1757_; 
v_head_1753_ = lean_ctor_get(v_x_1748_, 0);
v_tail_1754_ = lean_ctor_get(v_x_1748_, 1);
v_head_1755_ = lean_ctor_get(v_x_1749_, 0);
v_tail_1756_ = lean_ctor_get(v_x_1749_, 1);
v___x_1757_ = l_Lean_Syntax_instBEqPreresolved_beq(v_head_1753_, v_head_1755_);
if (v___x_1757_ == 0)
{
return v___x_1757_;
}
else
{
v_x_1748_ = v_tail_1754_;
v_x_1749_ = v_tail_1756_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_structEq_spec__1___boxed(lean_object* v_x_1759_, lean_object* v_x_1760_){
_start:
{
uint8_t v_res_1761_; lean_object* v_r_1762_; 
v_res_1761_ = l_List_beq___at___00Lean_Syntax_structEq_spec__1(v_x_1759_, v_x_1760_);
lean_dec(v_x_1760_);
lean_dec(v_x_1759_);
v_r_1762_ = lean_box(v_res_1761_);
return v_r_1762_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structEq(lean_object* v_x_1763_, lean_object* v_x_1764_){
_start:
{
switch(lean_obj_tag(v_x_1763_))
{
case 0:
{
if (lean_obj_tag(v_x_1764_) == 0)
{
uint8_t v___x_1765_; 
v___x_1765_ = 1;
return v___x_1765_;
}
else
{
uint8_t v___x_1766_; 
v___x_1766_ = 0;
return v___x_1766_;
}
}
case 1:
{
if (lean_obj_tag(v_x_1764_) == 1)
{
lean_object* v_kind_1767_; lean_object* v_args_1768_; lean_object* v_kind_1769_; lean_object* v_args_1770_; uint8_t v___x_1771_; 
v_kind_1767_ = lean_ctor_get(v_x_1763_, 1);
v_args_1768_ = lean_ctor_get(v_x_1763_, 2);
v_kind_1769_ = lean_ctor_get(v_x_1764_, 1);
v_args_1770_ = lean_ctor_get(v_x_1764_, 2);
v___x_1771_ = lean_name_eq(v_kind_1767_, v_kind_1769_);
if (v___x_1771_ == 0)
{
return v___x_1771_;
}
else
{
lean_object* v___x_1772_; lean_object* v___x_1773_; uint8_t v___x_1774_; 
v___x_1772_ = lean_array_get_size(v_args_1768_);
v___x_1773_ = lean_array_get_size(v_args_1770_);
v___x_1774_ = lean_nat_dec_eq(v___x_1772_, v___x_1773_);
if (v___x_1774_ == 0)
{
return v___x_1774_;
}
else
{
uint8_t v___x_1775_; 
v___x_1775_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_args_1768_, v_args_1770_, v___x_1772_);
return v___x_1775_;
}
}
}
else
{
uint8_t v___x_1776_; 
v___x_1776_ = 0;
return v___x_1776_;
}
}
case 2:
{
if (lean_obj_tag(v_x_1764_) == 2)
{
lean_object* v_val_1777_; lean_object* v_val_1778_; uint8_t v___x_1779_; 
v_val_1777_ = lean_ctor_get(v_x_1763_, 1);
v_val_1778_ = lean_ctor_get(v_x_1764_, 1);
v___x_1779_ = lean_string_dec_eq(v_val_1777_, v_val_1778_);
return v___x_1779_;
}
else
{
uint8_t v___x_1780_; 
v___x_1780_ = 0;
return v___x_1780_;
}
}
default: 
{
if (lean_obj_tag(v_x_1764_) == 3)
{
lean_object* v_rawVal_1781_; lean_object* v_val_1782_; lean_object* v_preresolved_1783_; lean_object* v_rawVal_1784_; lean_object* v_val_1785_; lean_object* v_preresolved_1786_; uint8_t v___x_1787_; 
v_rawVal_1781_ = lean_ctor_get(v_x_1763_, 1);
v_val_1782_ = lean_ctor_get(v_x_1763_, 2);
v_preresolved_1783_ = lean_ctor_get(v_x_1763_, 3);
v_rawVal_1784_ = lean_ctor_get(v_x_1764_, 1);
v_val_1785_ = lean_ctor_get(v_x_1764_, 2);
v_preresolved_1786_ = lean_ctor_get(v_x_1764_, 3);
lean_inc_ref(v_rawVal_1784_);
lean_inc_ref(v_rawVal_1781_);
v___x_1787_ = lean_substring_beq(v_rawVal_1781_, v_rawVal_1784_);
if (v___x_1787_ == 0)
{
return v___x_1787_;
}
else
{
uint8_t v___x_1788_; 
v___x_1788_ = lean_name_eq(v_val_1782_, v_val_1785_);
if (v___x_1788_ == 0)
{
return v___x_1788_;
}
else
{
uint8_t v___x_1789_; 
v___x_1789_ = l_List_beq___at___00Lean_Syntax_structEq_spec__1(v_preresolved_1783_, v_preresolved_1786_);
return v___x_1789_;
}
}
}
else
{
uint8_t v___x_1790_; 
v___x_1790_ = 0;
return v___x_1790_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(lean_object* v_xs_1791_, lean_object* v_ys_1792_, lean_object* v_x_1793_){
_start:
{
lean_object* v_zero_1794_; uint8_t v_isZero_1795_; 
v_zero_1794_ = lean_unsigned_to_nat(0u);
v_isZero_1795_ = lean_nat_dec_eq(v_x_1793_, v_zero_1794_);
if (v_isZero_1795_ == 1)
{
lean_dec(v_x_1793_);
return v_isZero_1795_;
}
else
{
lean_object* v_one_1796_; lean_object* v_n_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v_one_1796_ = lean_unsigned_to_nat(1u);
v_n_1797_ = lean_nat_sub(v_x_1793_, v_one_1796_);
lean_dec(v_x_1793_);
v___x_1798_ = lean_array_fget_borrowed(v_xs_1791_, v_n_1797_);
v___x_1799_ = lean_array_fget_borrowed(v_ys_1792_, v_n_1797_);
v___x_1800_ = l_Lean_Syntax_structEq(v___x_1798_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_dec(v_n_1797_);
return v___x_1800_;
}
else
{
v_x_1793_ = v_n_1797_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg___boxed(lean_object* v_xs_1802_, lean_object* v_ys_1803_, lean_object* v_x_1804_){
_start:
{
uint8_t v_res_1805_; lean_object* v_r_1806_; 
v_res_1805_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_xs_1802_, v_ys_1803_, v_x_1804_);
lean_dec_ref(v_ys_1803_);
lean_dec_ref(v_xs_1802_);
v_r_1806_ = lean_box(v_res_1805_);
return v_r_1806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structEq___boxed(lean_object* v_x_1807_, lean_object* v_x_1808_){
_start:
{
uint8_t v_res_1809_; lean_object* v_r_1810_; 
v_res_1809_ = l_Lean_Syntax_structEq(v_x_1807_, v_x_1808_);
lean_dec(v_x_1808_);
lean_dec(v_x_1807_);
v_r_1810_ = lean_box(v_res_1809_);
return v_r_1810_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0(lean_object* v_xs_1811_, lean_object* v_ys_1812_, lean_object* v_hsz_1813_, lean_object* v_x_1814_, lean_object* v_x_1815_){
_start:
{
uint8_t v___x_1816_; 
v___x_1816_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_xs_1811_, v_ys_1812_, v_x_1814_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___boxed(lean_object* v_xs_1817_, lean_object* v_ys_1818_, lean_object* v_hsz_1819_, lean_object* v_x_1820_, lean_object* v_x_1821_){
_start:
{
uint8_t v_res_1822_; lean_object* v_r_1823_; 
v_res_1822_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0(v_xs_1817_, v_ys_1818_, v_hsz_1819_, v_x_1820_, v_x_1821_);
lean_dec_ref(v_ys_1818_);
lean_dec_ref(v_xs_1817_);
v_r_1823_ = lean_box(v_res_1822_);
return v_r_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___redArg(){
_start:
{
lean_object* v___f_1828_; 
v___f_1828_ = ((lean_object*)(l_Lean_Syntax_instBEqTSyntax___redArg___closed__0));
return v___f_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___redArg___boxed(lean_object* v___dummy_1829_){
_start:
{
lean_object* v_res_1830_; 
v_res_1830_ = l_Lean_Syntax_instBEqTSyntax___redArg();
return v_res_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax(lean_object* v_k_1831_){
_start:
{
lean_object* v___f_1832_; 
v___f_1832_ = ((lean_object*)(l_Lean_Syntax_instBEqTSyntax___redArg___closed__0));
return v___f_1832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___boxed(lean_object* v_k_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l_Lean_Syntax_instBEqTSyntax(v_k_1833_);
lean_dec(v_k_1833_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(lean_object* v_as_1835_, lean_object* v_i_1836_){
_start:
{
lean_object* v_zero_1837_; uint8_t v_isZero_1838_; 
v_zero_1837_ = lean_unsigned_to_nat(0u);
v_isZero_1838_ = lean_nat_dec_eq(v_i_1836_, v_zero_1837_);
if (v_isZero_1838_ == 1)
{
lean_object* v___x_1839_; 
lean_dec(v_i_1836_);
v___x_1839_ = lean_box(0);
return v___x_1839_;
}
else
{
lean_object* v_one_1840_; lean_object* v_n_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
v_one_1840_ = lean_unsigned_to_nat(1u);
v_n_1841_ = lean_nat_sub(v_i_1836_, v_one_1840_);
lean_dec(v_i_1836_);
v___x_1842_ = lean_array_fget_borrowed(v_as_1835_, v_n_1841_);
v___x_1843_ = l_Lean_Syntax_getTailInfo_x3f(v___x_1842_);
if (lean_obj_tag(v___x_1843_) == 0)
{
v_i_1836_ = v_n_1841_;
goto _start;
}
else
{
lean_dec(v_n_1841_);
return v___x_1843_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f(lean_object* v_x_1845_){
_start:
{
switch(lean_obj_tag(v_x_1845_))
{
case 2:
{
lean_object* v_info_1846_; lean_object* v___x_1847_; 
v_info_1846_ = lean_ctor_get(v_x_1845_, 0);
lean_inc(v_info_1846_);
v___x_1847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1847_, 0, v_info_1846_);
return v___x_1847_;
}
case 3:
{
lean_object* v_info_1848_; lean_object* v___x_1849_; 
v_info_1848_ = lean_ctor_get(v_x_1845_, 0);
lean_inc(v_info_1848_);
v___x_1849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1849_, 0, v_info_1848_);
return v___x_1849_;
}
case 1:
{
lean_object* v_info_1850_; 
v_info_1850_ = lean_ctor_get(v_x_1845_, 0);
if (lean_obj_tag(v_info_1850_) == 2)
{
lean_object* v_args_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; 
v_args_1851_ = lean_ctor_get(v_x_1845_, 2);
v___x_1852_ = lean_array_get_size(v_args_1851_);
v___x_1853_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_args_1851_, v___x_1852_);
return v___x_1853_;
}
else
{
lean_object* v___x_1854_; 
lean_inc(v_info_1850_);
v___x_1854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1854_, 0, v_info_1850_);
return v___x_1854_;
}
}
default: 
{
lean_object* v___x_1855_; 
v___x_1855_ = lean_box(0);
return v___x_1855_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f___boxed(lean_object* v_x_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = l_Lean_Syntax_getTailInfo_x3f(v_x_1856_);
lean_dec(v_x_1856_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg___boxed(lean_object* v_as_1858_, lean_object* v_i_1859_){
_start:
{
lean_object* v_res_1860_; 
v_res_1860_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_as_1858_, v_i_1859_);
lean_dec_ref(v_as_1858_);
return v_res_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(lean_object* v_as_1861_, lean_object* v_i_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v___x_1864_; 
v___x_1864_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_as_1861_, v_i_1862_);
return v___x_1864_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___boxed(lean_object* v_as_1865_, lean_object* v_i_1866_, lean_object* v_a_1867_){
_start:
{
lean_object* v_res_1868_; 
v_res_1868_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(v_as_1865_, v_i_1866_, v_a_1867_);
lean_dec_ref(v_as_1865_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo(lean_object* v_stx_1869_){
_start:
{
lean_object* v___x_1870_; 
v___x_1870_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_1869_);
if (lean_obj_tag(v___x_1870_) == 0)
{
lean_object* v___x_1871_; 
v___x_1871_ = lean_box(2);
return v___x_1871_;
}
else
{
lean_object* v_val_1872_; 
v_val_1872_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_val_1872_);
lean_dec_ref_known(v___x_1870_, 1);
return v_val_1872_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo___boxed(lean_object* v_stx_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_Syntax_getTailInfo(v_stx_1873_);
lean_dec(v_stx_1873_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize(lean_object* v_stx_1875_){
_start:
{
lean_object* v___x_1876_; 
v___x_1876_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_1875_);
if (lean_obj_tag(v___x_1876_) == 1)
{
lean_object* v_val_1877_; 
v_val_1877_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_val_1877_);
lean_dec_ref_known(v___x_1876_, 1);
if (lean_obj_tag(v_val_1877_) == 0)
{
lean_object* v_trailing_1878_; lean_object* v_startPos_1879_; lean_object* v_stopPos_1880_; lean_object* v___x_1881_; 
v_trailing_1878_ = lean_ctor_get(v_val_1877_, 2);
lean_inc_ref(v_trailing_1878_);
lean_dec_ref_known(v_val_1877_, 4);
v_startPos_1879_ = lean_ctor_get(v_trailing_1878_, 1);
lean_inc(v_startPos_1879_);
v_stopPos_1880_ = lean_ctor_get(v_trailing_1878_, 2);
lean_inc(v_stopPos_1880_);
lean_dec_ref(v_trailing_1878_);
v___x_1881_ = lean_nat_sub(v_stopPos_1880_, v_startPos_1879_);
lean_dec(v_startPos_1879_);
lean_dec(v_stopPos_1880_);
return v___x_1881_;
}
else
{
lean_object* v___x_1882_; 
lean_dec(v_val_1877_);
v___x_1882_ = lean_unsigned_to_nat(0u);
return v___x_1882_;
}
}
else
{
lean_object* v___x_1883_; 
lean_dec(v___x_1876_);
v___x_1883_ = lean_unsigned_to_nat(0u);
return v___x_1883_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize___boxed(lean_object* v_stx_1884_){
_start:
{
lean_object* v_res_1885_; 
v_res_1885_ = l_Lean_Syntax_getTrailingSize(v_stx_1884_);
lean_dec(v_stx_1884_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f(lean_object* v_stx_1886_){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1887_ = l_Lean_Syntax_getHeadInfo(v_stx_1886_);
v___x_1888_ = l_Lean_SourceInfo_getLeading_x3f(v___x_1887_);
lean_dec(v___x_1887_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f___boxed(lean_object* v_stx_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = l_Lean_Syntax_getLeading_x3f(v_stx_1889_);
lean_dec(v_stx_1889_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f(lean_object* v_stx_1891_){
_start:
{
lean_object* v___x_1892_; lean_object* v___x_1893_; 
v___x_1892_ = l_Lean_Syntax_getTailInfo(v_stx_1891_);
v___x_1893_ = l_Lean_SourceInfo_getTrailing_x3f(v___x_1892_);
lean_dec(v___x_1892_);
return v___x_1893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f___boxed(lean_object* v_stx_1894_){
_start:
{
lean_object* v_res_1895_; 
v_res_1895_ = l_Lean_Syntax_getTrailing_x3f(v_stx_1894_);
lean_dec(v_stx_1894_);
return v_res_1895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f(lean_object* v_stx_1896_, uint8_t v_canonicalOnly_1897_){
_start:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; 
v___x_1898_ = l_Lean_Syntax_getTailInfo(v_stx_1896_);
v___x_1899_ = l_Lean_SourceInfo_getTrailingTailPos_x3f(v___x_1898_, v_canonicalOnly_1897_);
lean_dec(v___x_1898_);
return v___x_1899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f___boxed(lean_object* v_stx_1900_, lean_object* v_canonicalOnly_1901_){
_start:
{
uint8_t v_canonicalOnly_boxed_1902_; lean_object* v_res_1903_; 
v_canonicalOnly_boxed_1902_ = lean_unbox(v_canonicalOnly_1901_);
v_res_1903_ = l_Lean_Syntax_getTrailingTailPos_x3f(v_stx_1900_, v_canonicalOnly_boxed_1902_);
lean_dec(v_stx_1900_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object* v_stx_1904_, uint8_t v_withLeading_1905_, uint8_t v_withTrailing_1906_){
_start:
{
lean_object* v___x_1907_; 
v___x_1907_ = l_Lean_Syntax_getHeadInfo(v_stx_1904_);
if (lean_obj_tag(v___x_1907_) == 0)
{
lean_object* v_leading_1908_; lean_object* v_pos_1909_; lean_object* v___x_1910_; 
v_leading_1908_ = lean_ctor_get(v___x_1907_, 0);
lean_inc_ref(v_leading_1908_);
v_pos_1909_ = lean_ctor_get(v___x_1907_, 1);
lean_inc(v_pos_1909_);
lean_dec_ref_known(v___x_1907_, 4);
v___x_1910_ = l_Lean_Syntax_getTailInfo(v_stx_1904_);
if (lean_obj_tag(v___x_1910_) == 0)
{
lean_object* v_trailing_1911_; lean_object* v_endPos_1912_; lean_object* v_str_1913_; lean_object* v_startPos_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1928_; 
v_trailing_1911_ = lean_ctor_get(v___x_1910_, 2);
lean_inc_ref(v_trailing_1911_);
v_endPos_1912_ = lean_ctor_get(v___x_1910_, 3);
lean_inc(v_endPos_1912_);
lean_dec_ref_known(v___x_1910_, 4);
v_str_1913_ = lean_ctor_get(v_leading_1908_, 0);
v_startPos_1914_ = lean_ctor_get(v_leading_1908_, 1);
v_isSharedCheck_1928_ = !lean_is_exclusive(v_leading_1908_);
if (v_isSharedCheck_1928_ == 0)
{
lean_object* v_unused_1929_; 
v_unused_1929_ = lean_ctor_get(v_leading_1908_, 2);
lean_dec(v_unused_1929_);
v___x_1916_ = v_leading_1908_;
v_isShared_1917_ = v_isSharedCheck_1928_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_startPos_1914_);
lean_inc(v_str_1913_);
lean_dec(v_leading_1908_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1928_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
lean_object* v___y_1919_; lean_object* v___y_1920_; lean_object* v___y_1926_; 
if (v_withLeading_1905_ == 0)
{
lean_dec(v_startPos_1914_);
v___y_1926_ = v_pos_1909_;
goto v___jp_1925_;
}
else
{
lean_dec(v_pos_1909_);
v___y_1926_ = v_startPos_1914_;
goto v___jp_1925_;
}
v___jp_1918_:
{
lean_object* v___x_1922_; 
if (v_isShared_1917_ == 0)
{
lean_ctor_set(v___x_1916_, 2, v___y_1920_);
lean_ctor_set(v___x_1916_, 1, v___y_1919_);
v___x_1922_ = v___x_1916_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_str_1913_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v___y_1919_);
lean_ctor_set(v_reuseFailAlloc_1924_, 2, v___y_1920_);
v___x_1922_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
lean_object* v___x_1923_; 
v___x_1923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1922_);
return v___x_1923_;
}
}
v___jp_1925_:
{
if (v_withTrailing_1906_ == 0)
{
lean_dec_ref(v_trailing_1911_);
v___y_1919_ = v___y_1926_;
v___y_1920_ = v_endPos_1912_;
goto v___jp_1918_;
}
else
{
lean_object* v_stopPos_1927_; 
lean_dec(v_endPos_1912_);
v_stopPos_1927_ = lean_ctor_get(v_trailing_1911_, 2);
lean_inc(v_stopPos_1927_);
lean_dec_ref(v_trailing_1911_);
v___y_1919_ = v___y_1926_;
v___y_1920_ = v_stopPos_1927_;
goto v___jp_1918_;
}
}
}
}
else
{
lean_object* v___x_1930_; 
lean_dec(v___x_1910_);
lean_dec(v_pos_1909_);
lean_dec_ref(v_leading_1908_);
v___x_1930_ = lean_box(0);
return v___x_1930_;
}
}
else
{
lean_object* v___x_1931_; 
lean_dec(v___x_1907_);
v___x_1931_ = lean_box(0);
return v___x_1931_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f___boxed(lean_object* v_stx_1932_, lean_object* v_withLeading_1933_, lean_object* v_withTrailing_1934_){
_start:
{
uint8_t v_withLeading_boxed_1935_; uint8_t v_withTrailing_boxed_1936_; lean_object* v_res_1937_; 
v_withLeading_boxed_1935_ = lean_unbox(v_withLeading_1933_);
v_withTrailing_boxed_1936_ = lean_unbox(v_withTrailing_1934_);
v_res_1937_ = l_Lean_Syntax_getSubstring_x3f(v_stx_1932_, v_withLeading_boxed_1935_, v_withTrailing_boxed_1936_);
lean_dec(v_stx_1932_);
return v_res_1937_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(lean_object* v_a_1938_, lean_object* v_f_1939_, lean_object* v_i_1940_){
_start:
{
lean_object* v_zero_1941_; uint8_t v_isZero_1942_; 
v_zero_1941_ = lean_unsigned_to_nat(0u);
v_isZero_1942_ = lean_nat_dec_eq(v_i_1940_, v_zero_1941_);
if (v_isZero_1942_ == 1)
{
lean_object* v___x_1943_; 
lean_dec(v_i_1940_);
lean_dec_ref(v_f_1939_);
lean_dec_ref(v_a_1938_);
v___x_1943_ = lean_box(0);
return v___x_1943_;
}
else
{
lean_object* v_one_1944_; lean_object* v_n_1945_; lean_object* v_v_1946_; lean_object* v___x_1947_; 
v_one_1944_ = lean_unsigned_to_nat(1u);
v_n_1945_ = lean_nat_sub(v_i_1940_, v_one_1944_);
lean_dec(v_i_1940_);
v_v_1946_ = lean_array_fget_borrowed(v_a_1938_, v_n_1945_);
lean_inc_ref(v_f_1939_);
lean_inc(v_v_1946_);
v___x_1947_ = lean_apply_1(v_f_1939_, v_v_1946_);
if (lean_obj_tag(v___x_1947_) == 0)
{
v_i_1940_ = v_n_1945_;
goto _start;
}
else
{
lean_object* v_val_1949_; lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_1957_; 
lean_dec_ref(v_f_1939_);
v_val_1949_ = lean_ctor_get(v___x_1947_, 0);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1947_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1951_ = v___x_1947_;
v_isShared_1952_ = v_isSharedCheck_1957_;
goto v_resetjp_1950_;
}
else
{
lean_inc(v_val_1949_);
lean_dec(v___x_1947_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_1957_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1953_; lean_object* v___x_1955_; 
v___x_1953_ = lean_array_fset(v_a_1938_, v_n_1945_, v_val_1949_);
lean_dec(v_n_1945_);
if (v_isShared_1952_ == 0)
{
lean_ctor_set(v___x_1951_, 0, v___x_1953_);
v___x_1955_ = v___x_1951_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___x_1953_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast(lean_object* v_00_u03b1_1958_, lean_object* v_a_1959_, lean_object* v_f_1960_, lean_object* v_i_1961_){
_start:
{
lean_object* v___x_1962_; 
v___x_1962_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(v_a_1959_, v_f_1960_, v_i_1961_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfoAux(lean_object* v_info_1963_, lean_object* v_x_1964_){
_start:
{
switch(lean_obj_tag(v_x_1964_))
{
case 2:
{
lean_object* v_val_1965_; lean_object* v___x_1967_; uint8_t v_isShared_1968_; uint8_t v_isSharedCheck_1973_; 
v_val_1965_ = lean_ctor_get(v_x_1964_, 1);
v_isSharedCheck_1973_ = !lean_is_exclusive(v_x_1964_);
if (v_isSharedCheck_1973_ == 0)
{
lean_object* v_unused_1974_; 
v_unused_1974_ = lean_ctor_get(v_x_1964_, 0);
lean_dec(v_unused_1974_);
v___x_1967_ = v_x_1964_;
v_isShared_1968_ = v_isSharedCheck_1973_;
goto v_resetjp_1966_;
}
else
{
lean_inc(v_val_1965_);
lean_dec(v_x_1964_);
v___x_1967_ = lean_box(0);
v_isShared_1968_ = v_isSharedCheck_1973_;
goto v_resetjp_1966_;
}
v_resetjp_1966_:
{
lean_object* v___x_1970_; 
if (v_isShared_1968_ == 0)
{
lean_ctor_set(v___x_1967_, 0, v_info_1963_);
v___x_1970_ = v___x_1967_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1972_; 
v_reuseFailAlloc_1972_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1972_, 0, v_info_1963_);
lean_ctor_set(v_reuseFailAlloc_1972_, 1, v_val_1965_);
v___x_1970_ = v_reuseFailAlloc_1972_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
lean_object* v___x_1971_; 
v___x_1971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1970_);
return v___x_1971_;
}
}
}
case 3:
{
lean_object* v_rawVal_1975_; lean_object* v_val_1976_; lean_object* v_preresolved_1977_; lean_object* v___x_1979_; uint8_t v_isShared_1980_; uint8_t v_isSharedCheck_1985_; 
v_rawVal_1975_ = lean_ctor_get(v_x_1964_, 1);
v_val_1976_ = lean_ctor_get(v_x_1964_, 2);
v_preresolved_1977_ = lean_ctor_get(v_x_1964_, 3);
v_isSharedCheck_1985_ = !lean_is_exclusive(v_x_1964_);
if (v_isSharedCheck_1985_ == 0)
{
lean_object* v_unused_1986_; 
v_unused_1986_ = lean_ctor_get(v_x_1964_, 0);
lean_dec(v_unused_1986_);
v___x_1979_ = v_x_1964_;
v_isShared_1980_ = v_isSharedCheck_1985_;
goto v_resetjp_1978_;
}
else
{
lean_inc(v_preresolved_1977_);
lean_inc(v_val_1976_);
lean_inc(v_rawVal_1975_);
lean_dec(v_x_1964_);
v___x_1979_ = lean_box(0);
v_isShared_1980_ = v_isSharedCheck_1985_;
goto v_resetjp_1978_;
}
v_resetjp_1978_:
{
lean_object* v___x_1982_; 
if (v_isShared_1980_ == 0)
{
lean_ctor_set(v___x_1979_, 0, v_info_1963_);
v___x_1982_ = v___x_1979_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v_info_1963_);
lean_ctor_set(v_reuseFailAlloc_1984_, 1, v_rawVal_1975_);
lean_ctor_set(v_reuseFailAlloc_1984_, 2, v_val_1976_);
lean_ctor_set(v_reuseFailAlloc_1984_, 3, v_preresolved_1977_);
v___x_1982_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
lean_object* v___x_1983_; 
v___x_1983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
return v___x_1983_;
}
}
}
case 1:
{
lean_object* v_info_1987_; lean_object* v_kind_1988_; lean_object* v_args_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_2007_; 
v_info_1987_ = lean_ctor_get(v_x_1964_, 0);
v_kind_1988_ = lean_ctor_get(v_x_1964_, 1);
v_args_1989_ = lean_ctor_get(v_x_1964_, 2);
v_isSharedCheck_2007_ = !lean_is_exclusive(v_x_1964_);
if (v_isSharedCheck_2007_ == 0)
{
v___x_1991_ = v_x_1964_;
v_isShared_1992_ = v_isSharedCheck_2007_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_args_1989_);
lean_inc(v_kind_1988_);
lean_inc(v_info_1987_);
lean_dec(v_x_1964_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_2007_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1993_ = lean_array_get_size(v_args_1989_);
v___x_1994_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(v_info_1963_, v_args_1989_, v___x_1993_);
if (lean_obj_tag(v___x_1994_) == 0)
{
lean_object* v___x_1995_; 
lean_del_object(v___x_1991_);
lean_dec(v_kind_1988_);
lean_dec(v_info_1987_);
v___x_1995_ = lean_box(0);
return v___x_1995_;
}
else
{
lean_object* v_val_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2006_; 
v_val_1996_ = lean_ctor_get(v___x_1994_, 0);
v_isSharedCheck_2006_ = !lean_is_exclusive(v___x_1994_);
if (v_isSharedCheck_2006_ == 0)
{
v___x_1998_ = v___x_1994_;
v_isShared_1999_ = v_isSharedCheck_2006_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_val_1996_);
lean_dec(v___x_1994_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2006_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2001_; 
if (v_isShared_1992_ == 0)
{
lean_ctor_set(v___x_1991_, 2, v_val_1996_);
v___x_2001_ = v___x_1991_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2005_; 
v_reuseFailAlloc_2005_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2005_, 0, v_info_1987_);
lean_ctor_set(v_reuseFailAlloc_2005_, 1, v_kind_1988_);
lean_ctor_set(v_reuseFailAlloc_2005_, 2, v_val_1996_);
v___x_2001_ = v_reuseFailAlloc_2005_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
lean_object* v___x_2003_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 0, v___x_2001_);
v___x_2003_ = v___x_1998_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v___x_2001_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
return v___x_2003_;
}
}
}
}
}
}
default: 
{
lean_object* v___x_2008_; 
lean_dec(v_x_1964_);
lean_dec(v_info_1963_);
v___x_2008_ = lean_box(0);
return v___x_2008_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(lean_object* v_info_2009_, lean_object* v_a_2010_, lean_object* v_i_2011_){
_start:
{
lean_object* v_zero_2012_; uint8_t v_isZero_2013_; 
v_zero_2012_ = lean_unsigned_to_nat(0u);
v_isZero_2013_ = lean_nat_dec_eq(v_i_2011_, v_zero_2012_);
if (v_isZero_2013_ == 1)
{
lean_object* v___x_2014_; 
lean_dec(v_i_2011_);
lean_dec_ref(v_a_2010_);
lean_dec(v_info_2009_);
v___x_2014_ = lean_box(0);
return v___x_2014_;
}
else
{
lean_object* v_one_2015_; lean_object* v_n_2016_; lean_object* v_v_2017_; lean_object* v___x_2018_; 
v_one_2015_ = lean_unsigned_to_nat(1u);
v_n_2016_ = lean_nat_sub(v_i_2011_, v_one_2015_);
lean_dec(v_i_2011_);
v_v_2017_ = lean_array_fget_borrowed(v_a_2010_, v_n_2016_);
lean_inc(v_v_2017_);
lean_inc(v_info_2009_);
v___x_2018_ = l_Lean_Syntax_setTailInfoAux(v_info_2009_, v_v_2017_);
if (lean_obj_tag(v___x_2018_) == 0)
{
v_i_2011_ = v_n_2016_;
goto _start;
}
else
{
lean_object* v_val_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2028_; 
lean_dec(v_info_2009_);
v_val_2020_ = lean_ctor_get(v___x_2018_, 0);
v_isSharedCheck_2028_ = !lean_is_exclusive(v___x_2018_);
if (v_isSharedCheck_2028_ == 0)
{
v___x_2022_ = v___x_2018_;
v_isShared_2023_ = v_isSharedCheck_2028_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_val_2020_);
lean_dec(v___x_2018_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2028_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v___x_2024_; lean_object* v___x_2026_; 
v___x_2024_ = lean_array_fset(v_a_2010_, v_n_2016_, v_val_2020_);
lean_dec(v_n_2016_);
if (v_isShared_2023_ == 0)
{
lean_ctor_set(v___x_2022_, 0, v___x_2024_);
v___x_2026_ = v___x_2022_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v___x_2024_);
v___x_2026_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
return v___x_2026_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfo(lean_object* v_stx_2029_, lean_object* v_info_2030_){
_start:
{
lean_object* v___x_2031_; 
lean_inc(v_stx_2029_);
v___x_2031_ = l_Lean_Syntax_setTailInfoAux(v_info_2030_, v_stx_2029_);
if (lean_obj_tag(v___x_2031_) == 0)
{
return v_stx_2029_;
}
else
{
lean_object* v_val_2032_; 
lean_dec(v_stx_2029_);
v_val_2032_ = lean_ctor_get(v___x_2031_, 0);
lean_inc(v_val_2032_);
lean_dec_ref_known(v___x_2031_, 1);
return v_val_2032_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_unsetTrailing(lean_object* v_stx_2033_){
_start:
{
lean_object* v___x_2034_; 
v___x_2034_ = l_Lean_Syntax_getTailInfo(v_stx_2033_);
if (lean_obj_tag(v___x_2034_) == 0)
{
lean_object* v_trailing_2035_; lean_object* v_leading_2036_; lean_object* v_pos_2037_; lean_object* v_endPos_2038_; lean_object* v___x_2040_; uint8_t v_isShared_2041_; uint8_t v_isSharedCheck_2056_; 
v_trailing_2035_ = lean_ctor_get(v___x_2034_, 2);
v_leading_2036_ = lean_ctor_get(v___x_2034_, 0);
v_pos_2037_ = lean_ctor_get(v___x_2034_, 1);
v_endPos_2038_ = lean_ctor_get(v___x_2034_, 3);
v_isSharedCheck_2056_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2056_ == 0)
{
v___x_2040_ = v___x_2034_;
v_isShared_2041_ = v_isSharedCheck_2056_;
goto v_resetjp_2039_;
}
else
{
lean_inc(v_endPos_2038_);
lean_inc(v_trailing_2035_);
lean_inc(v_pos_2037_);
lean_inc(v_leading_2036_);
lean_dec(v___x_2034_);
v___x_2040_ = lean_box(0);
v_isShared_2041_ = v_isSharedCheck_2056_;
goto v_resetjp_2039_;
}
v_resetjp_2039_:
{
lean_object* v_str_2042_; lean_object* v_startPos_2043_; lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2054_; 
v_str_2042_ = lean_ctor_get(v_trailing_2035_, 0);
v_startPos_2043_ = lean_ctor_get(v_trailing_2035_, 1);
v_isSharedCheck_2054_ = !lean_is_exclusive(v_trailing_2035_);
if (v_isSharedCheck_2054_ == 0)
{
lean_object* v_unused_2055_; 
v_unused_2055_ = lean_ctor_get(v_trailing_2035_, 2);
lean_dec(v_unused_2055_);
v___x_2045_ = v_trailing_2035_;
v_isShared_2046_ = v_isSharedCheck_2054_;
goto v_resetjp_2044_;
}
else
{
lean_inc(v_startPos_2043_);
lean_inc(v_str_2042_);
lean_dec(v_trailing_2035_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2054_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
lean_object* v___x_2048_; 
lean_inc(v_startPos_2043_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 2, v_startPos_2043_);
v___x_2048_ = v___x_2045_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2053_; 
v_reuseFailAlloc_2053_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2053_, 0, v_str_2042_);
lean_ctor_set(v_reuseFailAlloc_2053_, 1, v_startPos_2043_);
lean_ctor_set(v_reuseFailAlloc_2053_, 2, v_startPos_2043_);
v___x_2048_ = v_reuseFailAlloc_2053_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
lean_object* v___x_2050_; 
if (v_isShared_2041_ == 0)
{
lean_ctor_set(v___x_2040_, 2, v___x_2048_);
v___x_2050_ = v___x_2040_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v_leading_2036_);
lean_ctor_set(v_reuseFailAlloc_2052_, 1, v_pos_2037_);
lean_ctor_set(v_reuseFailAlloc_2052_, 2, v___x_2048_);
lean_ctor_set(v_reuseFailAlloc_2052_, 3, v_endPos_2038_);
v___x_2050_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
lean_object* v___x_2051_; 
v___x_2051_ = l_Lean_Syntax_setTailInfo(v_stx_2033_, v___x_2050_);
return v___x_2051_;
}
}
}
}
}
else
{
lean_dec(v___x_2034_);
return v_stx_2033_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(lean_object* v_a_2057_, lean_object* v_f_2058_, lean_object* v_i_2059_){
_start:
{
lean_object* v___x_2060_; uint8_t v___x_2061_; 
v___x_2060_ = lean_array_get_size(v_a_2057_);
v___x_2061_ = lean_nat_dec_lt(v_i_2059_, v___x_2060_);
if (v___x_2061_ == 0)
{
lean_object* v___x_2062_; 
lean_dec(v_i_2059_);
lean_dec_ref(v_f_2058_);
lean_dec_ref(v_a_2057_);
v___x_2062_ = lean_box(0);
return v___x_2062_;
}
else
{
lean_object* v_v_2063_; lean_object* v___x_2064_; 
v_v_2063_ = lean_array_fget_borrowed(v_a_2057_, v_i_2059_);
lean_inc_ref(v_f_2058_);
lean_inc(v_v_2063_);
v___x_2064_ = lean_apply_1(v_f_2058_, v_v_2063_);
if (lean_obj_tag(v___x_2064_) == 0)
{
lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2065_ = lean_unsigned_to_nat(1u);
v___x_2066_ = lean_nat_add(v_i_2059_, v___x_2065_);
lean_dec(v_i_2059_);
v_i_2059_ = v___x_2066_;
goto _start;
}
else
{
lean_object* v_val_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2076_; 
lean_dec_ref(v_f_2058_);
v_val_2068_ = lean_ctor_get(v___x_2064_, 0);
v_isSharedCheck_2076_ = !lean_is_exclusive(v___x_2064_);
if (v_isSharedCheck_2076_ == 0)
{
v___x_2070_ = v___x_2064_;
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_val_2068_);
lean_dec(v___x_2064_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2072_; lean_object* v___x_2074_; 
v___x_2072_ = lean_array_fset(v_a_2057_, v_i_2059_, v_val_2068_);
lean_dec(v_i_2059_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 0, v___x_2072_);
v___x_2074_ = v___x_2070_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2072_);
v___x_2074_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
return v___x_2074_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(lean_object* v_00_u03b1_2077_, lean_object* v_inst_2078_, lean_object* v_a_2079_, lean_object* v_f_2080_, lean_object* v_i_2081_){
_start:
{
lean_object* v___x_2082_; 
v___x_2082_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(v_a_2079_, v_f_2080_, v_i_2081_);
return v___x_2082_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___boxed(lean_object* v_00_u03b1_2083_, lean_object* v_inst_2084_, lean_object* v_a_2085_, lean_object* v_f_2086_, lean_object* v_i_2087_){
_start:
{
lean_object* v_res_2088_; 
v_res_2088_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(v_00_u03b1_2083_, v_inst_2084_, v_a_2085_, v_f_2086_, v_i_2087_);
lean_dec(v_inst_2084_);
return v_res_2088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfoAux(lean_object* v_info_2089_, lean_object* v_x_2090_){
_start:
{
switch(lean_obj_tag(v_x_2090_))
{
case 2:
{
lean_object* v_val_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2099_; 
v_val_2091_ = lean_ctor_get(v_x_2090_, 1);
v_isSharedCheck_2099_ = !lean_is_exclusive(v_x_2090_);
if (v_isSharedCheck_2099_ == 0)
{
lean_object* v_unused_2100_; 
v_unused_2100_ = lean_ctor_get(v_x_2090_, 0);
lean_dec(v_unused_2100_);
v___x_2093_ = v_x_2090_;
v_isShared_2094_ = v_isSharedCheck_2099_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_val_2091_);
lean_dec(v_x_2090_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2099_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
lean_object* v___x_2096_; 
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 0, v_info_2089_);
v___x_2096_ = v___x_2093_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v_info_2089_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v_val_2091_);
v___x_2096_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
lean_object* v___x_2097_; 
v___x_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2097_, 0, v___x_2096_);
return v___x_2097_;
}
}
}
case 3:
{
lean_object* v_rawVal_2101_; lean_object* v_val_2102_; lean_object* v_preresolved_2103_; lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2111_; 
v_rawVal_2101_ = lean_ctor_get(v_x_2090_, 1);
v_val_2102_ = lean_ctor_get(v_x_2090_, 2);
v_preresolved_2103_ = lean_ctor_get(v_x_2090_, 3);
v_isSharedCheck_2111_ = !lean_is_exclusive(v_x_2090_);
if (v_isSharedCheck_2111_ == 0)
{
lean_object* v_unused_2112_; 
v_unused_2112_ = lean_ctor_get(v_x_2090_, 0);
lean_dec(v_unused_2112_);
v___x_2105_ = v_x_2090_;
v_isShared_2106_ = v_isSharedCheck_2111_;
goto v_resetjp_2104_;
}
else
{
lean_inc(v_preresolved_2103_);
lean_inc(v_val_2102_);
lean_inc(v_rawVal_2101_);
lean_dec(v_x_2090_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2111_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v___x_2108_; 
if (v_isShared_2106_ == 0)
{
lean_ctor_set(v___x_2105_, 0, v_info_2089_);
v___x_2108_ = v___x_2105_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_info_2089_);
lean_ctor_set(v_reuseFailAlloc_2110_, 1, v_rawVal_2101_);
lean_ctor_set(v_reuseFailAlloc_2110_, 2, v_val_2102_);
lean_ctor_set(v_reuseFailAlloc_2110_, 3, v_preresolved_2103_);
v___x_2108_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
lean_object* v___x_2109_; 
v___x_2109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2108_);
return v___x_2109_;
}
}
}
case 1:
{
lean_object* v_info_2113_; lean_object* v_kind_2114_; lean_object* v_args_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2133_; 
v_info_2113_ = lean_ctor_get(v_x_2090_, 0);
v_kind_2114_ = lean_ctor_get(v_x_2090_, 1);
v_args_2115_ = lean_ctor_get(v_x_2090_, 2);
v_isSharedCheck_2133_ = !lean_is_exclusive(v_x_2090_);
if (v_isSharedCheck_2133_ == 0)
{
v___x_2117_ = v_x_2090_;
v_isShared_2118_ = v_isSharedCheck_2133_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_args_2115_);
lean_inc(v_kind_2114_);
lean_inc(v_info_2113_);
lean_dec(v_x_2090_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2133_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2119_; lean_object* v___x_2120_; 
v___x_2119_ = lean_unsigned_to_nat(0u);
v___x_2120_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(v_info_2089_, v_args_2115_, v___x_2119_);
if (lean_obj_tag(v___x_2120_) == 1)
{
lean_object* v_val_2121_; lean_object* v___x_2123_; uint8_t v_isShared_2124_; uint8_t v_isSharedCheck_2131_; 
v_val_2121_ = lean_ctor_get(v___x_2120_, 0);
v_isSharedCheck_2131_ = !lean_is_exclusive(v___x_2120_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2123_ = v___x_2120_;
v_isShared_2124_ = v_isSharedCheck_2131_;
goto v_resetjp_2122_;
}
else
{
lean_inc(v_val_2121_);
lean_dec(v___x_2120_);
v___x_2123_ = lean_box(0);
v_isShared_2124_ = v_isSharedCheck_2131_;
goto v_resetjp_2122_;
}
v_resetjp_2122_:
{
lean_object* v___x_2126_; 
if (v_isShared_2118_ == 0)
{
lean_ctor_set(v___x_2117_, 2, v_val_2121_);
v___x_2126_ = v___x_2117_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v_info_2113_);
lean_ctor_set(v_reuseFailAlloc_2130_, 1, v_kind_2114_);
lean_ctor_set(v_reuseFailAlloc_2130_, 2, v_val_2121_);
v___x_2126_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
lean_object* v___x_2128_; 
if (v_isShared_2124_ == 0)
{
lean_ctor_set(v___x_2123_, 0, v___x_2126_);
v___x_2128_ = v___x_2123_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v___x_2126_);
v___x_2128_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
return v___x_2128_;
}
}
}
}
else
{
lean_object* v___x_2132_; 
lean_dec(v___x_2120_);
lean_del_object(v___x_2117_);
lean_dec(v_kind_2114_);
lean_dec(v_info_2113_);
v___x_2132_ = lean_box(0);
return v___x_2132_;
}
}
}
default: 
{
lean_object* v___x_2134_; 
lean_dec(v_x_2090_);
lean_dec(v_info_2089_);
v___x_2134_ = lean_box(0);
return v___x_2134_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(lean_object* v_info_2135_, lean_object* v_a_2136_, lean_object* v_i_2137_){
_start:
{
lean_object* v___x_2138_; uint8_t v___x_2139_; 
v___x_2138_ = lean_array_get_size(v_a_2136_);
v___x_2139_ = lean_nat_dec_lt(v_i_2137_, v___x_2138_);
if (v___x_2139_ == 0)
{
lean_object* v___x_2140_; 
lean_dec(v_i_2137_);
lean_dec_ref(v_a_2136_);
lean_dec(v_info_2135_);
v___x_2140_ = lean_box(0);
return v___x_2140_;
}
else
{
lean_object* v_v_2141_; lean_object* v___x_2142_; 
v_v_2141_ = lean_array_fget_borrowed(v_a_2136_, v_i_2137_);
lean_inc(v_v_2141_);
lean_inc(v_info_2135_);
v___x_2142_ = l_Lean_Syntax_setHeadInfoAux(v_info_2135_, v_v_2141_);
if (lean_obj_tag(v___x_2142_) == 0)
{
lean_object* v___x_2143_; lean_object* v___x_2144_; 
v___x_2143_ = lean_unsigned_to_nat(1u);
v___x_2144_ = lean_nat_add(v_i_2137_, v___x_2143_);
lean_dec(v_i_2137_);
v_i_2137_ = v___x_2144_;
goto _start;
}
else
{
lean_object* v_val_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2154_; 
lean_dec(v_info_2135_);
v_val_2146_ = lean_ctor_get(v___x_2142_, 0);
v_isSharedCheck_2154_ = !lean_is_exclusive(v___x_2142_);
if (v_isSharedCheck_2154_ == 0)
{
v___x_2148_ = v___x_2142_;
v_isShared_2149_ = v_isSharedCheck_2154_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_val_2146_);
lean_dec(v___x_2142_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2154_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2150_; lean_object* v___x_2152_; 
v___x_2150_ = lean_array_fset(v_a_2136_, v_i_2137_, v_val_2146_);
lean_dec(v_i_2137_);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 0, v___x_2150_);
v___x_2152_ = v___x_2148_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v___x_2150_);
v___x_2152_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
return v___x_2152_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfo(lean_object* v_stx_2155_, lean_object* v_info_2156_){
_start:
{
lean_object* v___x_2157_; 
lean_inc(v_stx_2155_);
v___x_2157_ = l_Lean_Syntax_setHeadInfoAux(v_info_2156_, v_stx_2155_);
if (lean_obj_tag(v___x_2157_) == 0)
{
return v_stx_2155_;
}
else
{
lean_object* v_val_2158_; 
lean_dec(v_stx_2155_);
v_val_2158_ = lean_ctor_get(v___x_2157_, 0);
lean_inc(v_val_2158_);
lean_dec_ref_known(v___x_2157_, 1);
return v_val_2158_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setInfo(lean_object* v_info_2159_, lean_object* v_x_2160_){
_start:
{
switch(lean_obj_tag(v_x_2160_))
{
case 0:
{
lean_dec(v_info_2159_);
return v_x_2160_;
}
case 1:
{
lean_object* v_kind_2161_; lean_object* v_args_2162_; lean_object* v___x_2164_; uint8_t v_isShared_2165_; uint8_t v_isSharedCheck_2169_; 
v_kind_2161_ = lean_ctor_get(v_x_2160_, 1);
v_args_2162_ = lean_ctor_get(v_x_2160_, 2);
v_isSharedCheck_2169_ = !lean_is_exclusive(v_x_2160_);
if (v_isSharedCheck_2169_ == 0)
{
lean_object* v_unused_2170_; 
v_unused_2170_ = lean_ctor_get(v_x_2160_, 0);
lean_dec(v_unused_2170_);
v___x_2164_ = v_x_2160_;
v_isShared_2165_ = v_isSharedCheck_2169_;
goto v_resetjp_2163_;
}
else
{
lean_inc(v_args_2162_);
lean_inc(v_kind_2161_);
lean_dec(v_x_2160_);
v___x_2164_ = lean_box(0);
v_isShared_2165_ = v_isSharedCheck_2169_;
goto v_resetjp_2163_;
}
v_resetjp_2163_:
{
lean_object* v___x_2167_; 
if (v_isShared_2165_ == 0)
{
lean_ctor_set(v___x_2164_, 0, v_info_2159_);
v___x_2167_ = v___x_2164_;
goto v_reusejp_2166_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v_info_2159_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v_kind_2161_);
lean_ctor_set(v_reuseFailAlloc_2168_, 2, v_args_2162_);
v___x_2167_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2166_;
}
v_reusejp_2166_:
{
return v___x_2167_;
}
}
}
case 2:
{
lean_object* v_val_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2178_; 
v_val_2171_ = lean_ctor_get(v_x_2160_, 1);
v_isSharedCheck_2178_ = !lean_is_exclusive(v_x_2160_);
if (v_isSharedCheck_2178_ == 0)
{
lean_object* v_unused_2179_; 
v_unused_2179_ = lean_ctor_get(v_x_2160_, 0);
lean_dec(v_unused_2179_);
v___x_2173_ = v_x_2160_;
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_val_2171_);
lean_dec(v_x_2160_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2176_; 
if (v_isShared_2174_ == 0)
{
lean_ctor_set(v___x_2173_, 0, v_info_2159_);
v___x_2176_ = v___x_2173_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v_info_2159_);
lean_ctor_set(v_reuseFailAlloc_2177_, 1, v_val_2171_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
return v___x_2176_;
}
}
}
default: 
{
lean_object* v_rawVal_2180_; lean_object* v_val_2181_; lean_object* v_preresolved_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2189_; 
v_rawVal_2180_ = lean_ctor_get(v_x_2160_, 1);
v_val_2181_ = lean_ctor_get(v_x_2160_, 2);
v_preresolved_2182_ = lean_ctor_get(v_x_2160_, 3);
v_isSharedCheck_2189_ = !lean_is_exclusive(v_x_2160_);
if (v_isSharedCheck_2189_ == 0)
{
lean_object* v_unused_2190_; 
v_unused_2190_ = lean_ctor_get(v_x_2160_, 0);
lean_dec(v_unused_2190_);
v___x_2184_ = v_x_2160_;
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_preresolved_2182_);
lean_inc(v_val_2181_);
lean_inc(v_rawVal_2180_);
lean_dec(v_x_2160_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2187_; 
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 0, v_info_2159_);
v___x_2187_ = v___x_2184_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v_info_2159_);
lean_ctor_set(v_reuseFailAlloc_2188_, 1, v_rawVal_2180_);
lean_ctor_set(v_reuseFailAlloc_2188_, 2, v_val_2181_);
lean_ctor_set(v_reuseFailAlloc_2188_, 3, v_preresolved_2182_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getHead_x3f(lean_object* v_x_2194_){
_start:
{
switch(lean_obj_tag(v_x_2194_))
{
case 2:
{
lean_object* v_info_2195_; uint8_t v___x_2196_; lean_object* v___x_2197_; 
v_info_2195_ = lean_ctor_get(v_x_2194_, 0);
v___x_2196_ = 0;
v___x_2197_ = l_Lean_SourceInfo_getPos_x3f(v_info_2195_, v___x_2196_);
if (lean_obj_tag(v___x_2197_) == 0)
{
lean_object* v___x_2198_; 
lean_dec_ref_known(v_x_2194_, 2);
v___x_2198_ = lean_box(0);
return v___x_2198_;
}
else
{
lean_object* v___x_2200_; uint8_t v_isShared_2201_; uint8_t v_isSharedCheck_2205_; 
v_isSharedCheck_2205_ = !lean_is_exclusive(v___x_2197_);
if (v_isSharedCheck_2205_ == 0)
{
lean_object* v_unused_2206_; 
v_unused_2206_ = lean_ctor_get(v___x_2197_, 0);
lean_dec(v_unused_2206_);
v___x_2200_ = v___x_2197_;
v_isShared_2201_ = v_isSharedCheck_2205_;
goto v_resetjp_2199_;
}
else
{
lean_dec(v___x_2197_);
v___x_2200_ = lean_box(0);
v_isShared_2201_ = v_isSharedCheck_2205_;
goto v_resetjp_2199_;
}
v_resetjp_2199_:
{
lean_object* v___x_2203_; 
if (v_isShared_2201_ == 0)
{
lean_ctor_set(v___x_2200_, 0, v_x_2194_);
v___x_2203_ = v___x_2200_;
goto v_reusejp_2202_;
}
else
{
lean_object* v_reuseFailAlloc_2204_; 
v_reuseFailAlloc_2204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2204_, 0, v_x_2194_);
v___x_2203_ = v_reuseFailAlloc_2204_;
goto v_reusejp_2202_;
}
v_reusejp_2202_:
{
return v___x_2203_;
}
}
}
}
case 3:
{
lean_object* v_info_2207_; uint8_t v___x_2208_; lean_object* v___x_2209_; 
v_info_2207_ = lean_ctor_get(v_x_2194_, 0);
v___x_2208_ = 0;
v___x_2209_ = l_Lean_SourceInfo_getPos_x3f(v_info_2207_, v___x_2208_);
if (lean_obj_tag(v___x_2209_) == 0)
{
lean_object* v___x_2210_; 
lean_dec_ref_known(v_x_2194_, 4);
v___x_2210_ = lean_box(0);
return v___x_2210_;
}
else
{
lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2217_; 
v_isSharedCheck_2217_ = !lean_is_exclusive(v___x_2209_);
if (v_isSharedCheck_2217_ == 0)
{
lean_object* v_unused_2218_; 
v_unused_2218_ = lean_ctor_get(v___x_2209_, 0);
lean_dec(v_unused_2218_);
v___x_2212_ = v___x_2209_;
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
else
{
lean_dec(v___x_2209_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v___x_2215_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set(v___x_2212_, 0, v_x_2194_);
v___x_2215_ = v___x_2212_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v_x_2194_);
v___x_2215_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
return v___x_2215_;
}
}
}
}
case 1:
{
lean_object* v_info_2219_; 
v_info_2219_ = lean_ctor_get(v_x_2194_, 0);
if (lean_obj_tag(v_info_2219_) == 2)
{
lean_object* v_args_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; size_t v_sz_2223_; size_t v___x_2224_; lean_object* v___x_2225_; lean_object* v_fst_2226_; 
v_args_2220_ = lean_ctor_get(v_x_2194_, 2);
lean_inc_ref(v_args_2220_);
lean_dec_ref_known(v_x_2194_, 3);
v___x_2221_ = lean_box(0);
v___x_2222_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v_sz_2223_ = lean_array_size(v_args_2220_);
v___x_2224_ = ((size_t)0ULL);
v___x_2225_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(v_args_2220_, v_sz_2223_, v___x_2224_, v___x_2222_);
lean_dec_ref(v_args_2220_);
v_fst_2226_ = lean_ctor_get(v___x_2225_, 0);
lean_inc(v_fst_2226_);
lean_dec_ref(v___x_2225_);
if (lean_obj_tag(v_fst_2226_) == 0)
{
return v___x_2221_;
}
else
{
lean_object* v_val_2227_; 
v_val_2227_ = lean_ctor_get(v_fst_2226_, 0);
lean_inc(v_val_2227_);
lean_dec_ref_known(v_fst_2226_, 1);
return v_val_2227_;
}
}
else
{
lean_object* v___x_2228_; 
v___x_2228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2228_, 0, v_x_2194_);
return v___x_2228_;
}
}
default: 
{
lean_object* v___x_2229_; 
lean_dec(v_x_2194_);
v___x_2229_ = lean_box(0);
return v___x_2229_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(lean_object* v_as_2230_, size_t v_sz_2231_, size_t v_i_2232_, lean_object* v_b_2233_){
_start:
{
uint8_t v___x_2234_; 
v___x_2234_ = lean_usize_dec_lt(v_i_2232_, v_sz_2231_);
if (v___x_2234_ == 0)
{
lean_inc_ref(v_b_2233_);
return v_b_2233_;
}
else
{
lean_object* v___x_2235_; lean_object* v_a_2236_; lean_object* v___x_2237_; 
v___x_2235_ = lean_box(0);
v_a_2236_ = lean_array_uget_borrowed(v_as_2230_, v_i_2232_);
lean_inc(v_a_2236_);
v___x_2237_ = l_Lean_Syntax_getHead_x3f(v_a_2236_);
if (lean_obj_tag(v___x_2237_) == 1)
{
lean_object* v___x_2238_; lean_object* v___x_2239_; 
v___x_2238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2237_);
v___x_2239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2239_, 0, v___x_2238_);
lean_ctor_set(v___x_2239_, 1, v___x_2235_);
return v___x_2239_;
}
else
{
lean_object* v___x_2240_; size_t v___x_2241_; size_t v___x_2242_; 
lean_dec(v___x_2237_);
v___x_2240_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v___x_2241_ = ((size_t)1ULL);
v___x_2242_ = lean_usize_add(v_i_2232_, v___x_2241_);
v_i_2232_ = v___x_2242_;
v_b_2233_ = v___x_2240_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___boxed(lean_object* v_as_2244_, lean_object* v_sz_2245_, lean_object* v_i_2246_, lean_object* v_b_2247_){
_start:
{
size_t v_sz_boxed_2248_; size_t v_i_boxed_2249_; lean_object* v_res_2250_; 
v_sz_boxed_2248_ = lean_unbox_usize(v_sz_2245_);
lean_dec(v_sz_2245_);
v_i_boxed_2249_ = lean_unbox_usize(v_i_2246_);
lean_dec(v_i_2246_);
v_res_2250_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(v_as_2244_, v_sz_boxed_2248_, v_i_boxed_2249_, v_b_2247_);
lean_dec_ref(v_b_2247_);
lean_dec_ref(v_as_2244_);
return v_res_2250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom(lean_object* v_target_2251_, lean_object* v_source_2252_){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2253_ = l_Lean_Syntax_getHeadInfo(v_source_2252_);
v___x_2254_ = l_Lean_Syntax_setHeadInfo(v_target_2251_, v___x_2253_);
v___x_2255_ = l_Lean_Syntax_getTailInfo(v_source_2252_);
v___x_2256_ = l_Lean_Syntax_setTailInfo(v___x_2254_, v___x_2255_);
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom___boxed(lean_object* v_target_2257_, lean_object* v_source_2258_){
_start:
{
lean_object* v_res_2259_; 
v_res_2259_ = l_Lean_Syntax_copyHeadTailInfoFrom(v_target_2257_, v_source_2258_);
lean_dec(v_source_2258_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSynthetic(lean_object* v_stx_2260_){
_start:
{
uint8_t v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2261_ = 0;
v___x_2262_ = l_Lean_SourceInfo_fromRef(v_stx_2260_, v___x_2261_);
v___x_2263_ = l_Lean_Syntax_setHeadInfo(v_stx_2260_, v___x_2262_);
return v___x_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0(lean_object* v_val_2264_, lean_object* v_withRef_2265_, lean_object* v_x_2266_, lean_object* v_oldRef_2267_){
_start:
{
lean_object* v_ref_2268_; lean_object* v___x_2269_; 
v_ref_2268_ = l_Lean_replaceRef(v_val_2264_, v_oldRef_2267_);
v___x_2269_ = lean_apply_3(v_withRef_2265_, lean_box(0), v_ref_2268_, v_x_2266_);
return v___x_2269_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0___boxed(lean_object* v_val_2270_, lean_object* v_withRef_2271_, lean_object* v_x_2272_, lean_object* v_oldRef_2273_){
_start:
{
lean_object* v_res_2274_; 
v_res_2274_ = l_Lean_withHeadRefOnly___redArg___lam__0(v_val_2270_, v_withRef_2271_, v_x_2272_, v_oldRef_2273_);
lean_dec(v_oldRef_2273_);
lean_dec(v_val_2270_);
return v_res_2274_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__1(lean_object* v_x_2275_, lean_object* v_withRef_2276_, lean_object* v_toBind_2277_, lean_object* v_getRef_2278_, lean_object* v_____do__lift_2279_){
_start:
{
lean_object* v___x_2280_; 
v___x_2280_ = l_Lean_Syntax_getHead_x3f(v_____do__lift_2279_);
if (lean_obj_tag(v___x_2280_) == 0)
{
lean_dec(v_getRef_2278_);
lean_dec(v_toBind_2277_);
lean_dec(v_withRef_2276_);
return v_x_2275_;
}
else
{
lean_object* v_val_2281_; lean_object* v___f_2282_; lean_object* v___x_2283_; 
v_val_2281_ = lean_ctor_get(v___x_2280_, 0);
lean_inc(v_val_2281_);
lean_dec_ref_known(v___x_2280_, 1);
v___f_2282_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2282_, 0, v_val_2281_);
lean_closure_set(v___f_2282_, 1, v_withRef_2276_);
lean_closure_set(v___f_2282_, 2, v_x_2275_);
v___x_2283_ = lean_apply_4(v_toBind_2277_, lean_box(0), lean_box(0), v_getRef_2278_, v___f_2282_);
return v___x_2283_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg(lean_object* v_inst_2284_, lean_object* v_inst_2285_, lean_object* v_x_2286_){
_start:
{
lean_object* v_toBind_2287_; lean_object* v_getRef_2288_; lean_object* v_withRef_2289_; lean_object* v___f_2290_; lean_object* v___x_2291_; 
v_toBind_2287_ = lean_ctor_get(v_inst_2284_, 1);
lean_inc_n(v_toBind_2287_, 2);
lean_dec_ref(v_inst_2284_);
v_getRef_2288_ = lean_ctor_get(v_inst_2285_, 0);
lean_inc_n(v_getRef_2288_, 2);
v_withRef_2289_ = lean_ctor_get(v_inst_2285_, 1);
lean_inc(v_withRef_2289_);
lean_dec_ref(v_inst_2285_);
v___f_2290_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__1), 5, 4);
lean_closure_set(v___f_2290_, 0, v_x_2286_);
lean_closure_set(v___f_2290_, 1, v_withRef_2289_);
lean_closure_set(v___f_2290_, 2, v_toBind_2287_);
lean_closure_set(v___f_2290_, 3, v_getRef_2288_);
v___x_2291_ = lean_apply_4(v_toBind_2287_, lean_box(0), lean_box(0), v_getRef_2288_, v___f_2290_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly(lean_object* v_m_2292_, lean_object* v_inst_2293_, lean_object* v_inst_2294_, lean_object* v_00_u03b1_2295_, lean_object* v_x_2296_){
_start:
{
lean_object* v_toBind_2297_; lean_object* v_getRef_2298_; lean_object* v_withRef_2299_; lean_object* v___f_2300_; lean_object* v___x_2301_; 
v_toBind_2297_ = lean_ctor_get(v_inst_2293_, 1);
lean_inc_n(v_toBind_2297_, 2);
lean_dec_ref(v_inst_2293_);
v_getRef_2298_ = lean_ctor_get(v_inst_2294_, 0);
lean_inc_n(v_getRef_2298_, 2);
v_withRef_2299_ = lean_ctor_get(v_inst_2294_, 1);
lean_inc(v_withRef_2299_);
lean_dec_ref(v_inst_2294_);
v___f_2300_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__1), 5, 4);
lean_closure_set(v___f_2300_, 0, v_x_2296_);
lean_closure_set(v___f_2300_, 1, v_withRef_2299_);
lean_closure_set(v___f_2300_, 2, v_toBind_2297_);
lean_closure_set(v___f_2300_, 3, v_getRef_2298_);
v___x_2301_ = lean_apply_4(v_toBind_2297_, lean_box(0), lean_box(0), v_getRef_2298_, v___f_2300_);
return v___x_2301_;
}
}
LEAN_EXPORT uint8_t l_Lean_expandMacros___lam__0(uint8_t v___x_2311_, lean_object* v_k_2312_){
_start:
{
lean_object* v___x_2313_; uint8_t v___x_2314_; 
v___x_2313_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__4));
v___x_2314_ = lean_name_eq(v_k_2312_, v___x_2313_);
if (v___x_2314_ == 0)
{
return v___x_2311_;
}
else
{
uint8_t v___x_2315_; 
v___x_2315_ = 0;
return v___x_2315_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_expandMacros___lam__0___boxed(lean_object* v___x_2316_, lean_object* v_k_2317_){
_start:
{
uint8_t v___x_1884__boxed_2318_; uint8_t v_res_2319_; lean_object* v_r_2320_; 
v___x_1884__boxed_2318_ = lean_unbox(v___x_2316_);
v_res_2319_ = l_Lean_expandMacros___lam__0(v___x_1884__boxed_2318_, v_k_2317_);
lean_dec(v_k_2317_);
v_r_2320_ = lean_box(v_res_2319_);
return v_r_2320_;
}
}
LEAN_EXPORT lean_object* l_Lean_expandMacros(lean_object* v_stx_2322_, lean_object* v_p_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_){
_start:
{
if (lean_obj_tag(v_stx_2322_) == 1)
{
lean_object* v_info_2326_; lean_object* v_kind_2327_; lean_object* v_args_2328_; lean_object* v___x_2329_; lean_object* v_methods_2331_; lean_object* v_quotContext_2332_; lean_object* v_currMacroScope_2333_; lean_object* v_currRecDepth_2334_; lean_object* v_maxRecDepth_2335_; lean_object* v_ref_2336_; lean_object* v___y_2337_; uint8_t v___x_2364_; 
v_info_2326_ = lean_ctor_get(v_stx_2322_, 0);
v_kind_2327_ = lean_ctor_get(v_stx_2322_, 1);
v_args_2328_ = lean_ctor_get(v_stx_2322_, 2);
lean_inc(v_kind_2327_);
v___x_2329_ = lean_apply_1(v_p_2323_, v_kind_2327_);
v___x_2364_ = lean_unbox(v___x_2329_);
if (v___x_2364_ == 0)
{
lean_object* v___x_2365_; 
lean_dec_ref(v_a_2324_);
v___x_2365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2365_, 0, v_stx_2322_);
lean_ctor_set(v___x_2365_, 1, v_a_2325_);
return v___x_2365_;
}
else
{
lean_object* v_methods_2366_; lean_object* v_quotContext_2367_; lean_object* v_currMacroScope_2368_; lean_object* v_currRecDepth_2369_; lean_object* v_maxRecDepth_2370_; lean_object* v_ref_2371_; lean_object* v_ref_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
v_methods_2366_ = lean_ctor_get(v_a_2324_, 0);
lean_inc_n(v_methods_2366_, 2);
v_quotContext_2367_ = lean_ctor_get(v_a_2324_, 1);
lean_inc_n(v_quotContext_2367_, 2);
v_currMacroScope_2368_ = lean_ctor_get(v_a_2324_, 2);
lean_inc_n(v_currMacroScope_2368_, 2);
v_currRecDepth_2369_ = lean_ctor_get(v_a_2324_, 3);
lean_inc_n(v_currRecDepth_2369_, 2);
v_maxRecDepth_2370_ = lean_ctor_get(v_a_2324_, 4);
lean_inc_n(v_maxRecDepth_2370_, 2);
v_ref_2371_ = lean_ctor_get(v_a_2324_, 5);
lean_inc(v_ref_2371_);
lean_dec_ref(v_a_2324_);
v_ref_2372_ = l_Lean_replaceRef(v_stx_2322_, v_ref_2371_);
lean_dec(v_ref_2371_);
lean_inc(v_ref_2372_);
v___x_2373_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2373_, 0, v_methods_2366_);
lean_ctor_set(v___x_2373_, 1, v_quotContext_2367_);
lean_ctor_set(v___x_2373_, 2, v_currMacroScope_2368_);
lean_ctor_set(v___x_2373_, 3, v_currRecDepth_2369_);
lean_ctor_set(v___x_2373_, 4, v_maxRecDepth_2370_);
lean_ctor_set(v___x_2373_, 5, v_ref_2372_);
lean_inc_ref(v_stx_2322_);
v___x_2374_ = l_Lean_Macro_expandMacro_x3f(v_stx_2322_, v___x_2373_, v_a_2325_);
if (lean_obj_tag(v___x_2374_) == 0)
{
lean_object* v_a_2375_; 
v_a_2375_ = lean_ctor_get(v___x_2374_, 0);
if (lean_obj_tag(v_a_2375_) == 0)
{
lean_object* v_a_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2388_; 
lean_dec_ref_known(v___x_2373_, 6);
v_a_2376_ = lean_ctor_get(v___x_2374_, 1);
v_isSharedCheck_2388_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2388_ == 0)
{
lean_object* v_unused_2389_; 
v_unused_2389_ = lean_ctor_get(v___x_2374_, 0);
lean_dec(v_unused_2389_);
v___x_2378_ = v___x_2374_;
v_isShared_2379_ = v_isSharedCheck_2388_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_a_2376_);
lean_dec(v___x_2374_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2388_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2380_; uint8_t v___x_2381_; 
v___x_2380_ = lean_unsigned_to_nat(0u);
v___x_2381_ = lean_nat_dec_eq(v_maxRecDepth_2370_, v___x_2380_);
if (v___x_2381_ == 0)
{
uint8_t v___x_2382_; 
v___x_2382_ = lean_nat_dec_eq(v_currRecDepth_2369_, v_maxRecDepth_2370_);
if (v___x_2382_ == 0)
{
lean_inc_ref(v_args_2328_);
lean_inc(v_kind_2327_);
lean_inc(v_info_2326_);
lean_del_object(v___x_2378_);
lean_dec_ref_known(v_stx_2322_, 3);
v_methods_2331_ = v_methods_2366_;
v_quotContext_2332_ = v_quotContext_2367_;
v_currMacroScope_2333_ = v_currMacroScope_2368_;
v_currRecDepth_2334_ = v_currRecDepth_2369_;
v_maxRecDepth_2335_ = v_maxRecDepth_2370_;
v_ref_2336_ = v_ref_2372_;
v___y_2337_ = v_a_2376_;
goto v___jp_2330_;
}
else
{
lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2386_; 
lean_dec(v_ref_2372_);
lean_dec(v_maxRecDepth_2370_);
lean_dec(v_currRecDepth_2369_);
lean_dec(v_currMacroScope_2368_);
lean_dec(v_quotContext_2367_);
lean_dec(v_methods_2366_);
v___x_2383_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_2384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2384_, 0, v_stx_2322_);
lean_ctor_set(v___x_2384_, 1, v___x_2383_);
if (v_isShared_2379_ == 0)
{
lean_ctor_set_tag(v___x_2378_, 1);
lean_ctor_set(v___x_2378_, 0, v___x_2384_);
v___x_2386_ = v___x_2378_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v___x_2384_);
lean_ctor_set(v_reuseFailAlloc_2387_, 1, v_a_2376_);
v___x_2386_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
return v___x_2386_;
}
}
}
else
{
lean_inc_ref(v_args_2328_);
lean_inc(v_kind_2327_);
lean_inc(v_info_2326_);
lean_del_object(v___x_2378_);
lean_dec_ref_known(v_stx_2322_, 3);
v_methods_2331_ = v_methods_2366_;
v_quotContext_2332_ = v_quotContext_2367_;
v_currMacroScope_2333_ = v_currMacroScope_2368_;
v_currRecDepth_2334_ = v_currRecDepth_2369_;
v_maxRecDepth_2335_ = v_maxRecDepth_2370_;
v_ref_2336_ = v_ref_2372_;
v___y_2337_ = v_a_2376_;
goto v___jp_2330_;
}
}
}
else
{
lean_object* v_a_2390_; lean_object* v_val_2391_; lean_object* v___f_2392_; 
lean_inc_ref(v_a_2375_);
lean_dec(v_ref_2372_);
lean_dec(v_maxRecDepth_2370_);
lean_dec(v_currRecDepth_2369_);
lean_dec(v_currMacroScope_2368_);
lean_dec(v_quotContext_2367_);
lean_dec(v_methods_2366_);
lean_dec_ref_known(v_stx_2322_, 3);
v_a_2390_ = lean_ctor_get(v___x_2374_, 1);
lean_inc(v_a_2390_);
lean_dec_ref_known(v___x_2374_, 2);
v_val_2391_ = lean_ctor_get(v_a_2375_, 0);
lean_inc(v_val_2391_);
lean_dec_ref_known(v_a_2375_, 1);
v___f_2392_ = lean_alloc_closure((void*)(l_Lean_expandMacros___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2392_, 0, v___x_2329_);
v_stx_2322_ = v_val_2391_;
v_p_2323_ = v___f_2392_;
v_a_2324_ = v___x_2373_;
v_a_2325_ = v_a_2390_;
goto _start;
}
}
else
{
lean_object* v_a_2394_; lean_object* v_a_2395_; lean_object* v___x_2397_; uint8_t v_isShared_2398_; uint8_t v_isSharedCheck_2402_; 
lean_dec_ref_known(v___x_2373_, 6);
lean_dec(v_ref_2372_);
lean_dec(v_maxRecDepth_2370_);
lean_dec(v_currRecDepth_2369_);
lean_dec(v_currMacroScope_2368_);
lean_dec(v_quotContext_2367_);
lean_dec(v_methods_2366_);
lean_dec_ref_known(v_stx_2322_, 3);
v_a_2394_ = lean_ctor_get(v___x_2374_, 0);
v_a_2395_ = lean_ctor_get(v___x_2374_, 1);
v_isSharedCheck_2402_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2402_ == 0)
{
v___x_2397_ = v___x_2374_;
v_isShared_2398_ = v_isSharedCheck_2402_;
goto v_resetjp_2396_;
}
else
{
lean_inc(v_a_2395_);
lean_inc(v_a_2394_);
lean_dec(v___x_2374_);
v___x_2397_ = lean_box(0);
v_isShared_2398_ = v_isSharedCheck_2402_;
goto v_resetjp_2396_;
}
v_resetjp_2396_:
{
lean_object* v___x_2400_; 
if (v_isShared_2398_ == 0)
{
v___x_2400_ = v___x_2397_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v_a_2394_);
lean_ctor_set(v_reuseFailAlloc_2401_, 1, v_a_2395_);
v___x_2400_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
return v___x_2400_;
}
}
}
}
v___jp_2330_:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; size_t v_sz_2341_; size_t v___x_2342_; uint8_t v___x_2343_; lean_object* v___x_2344_; 
v___x_2338_ = lean_unsigned_to_nat(1u);
v___x_2339_ = lean_nat_add(v_currRecDepth_2334_, v___x_2338_);
lean_dec(v_currRecDepth_2334_);
v___x_2340_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2340_, 0, v_methods_2331_);
lean_ctor_set(v___x_2340_, 1, v_quotContext_2332_);
lean_ctor_set(v___x_2340_, 2, v_currMacroScope_2333_);
lean_ctor_set(v___x_2340_, 3, v___x_2339_);
lean_ctor_set(v___x_2340_, 4, v_maxRecDepth_2335_);
lean_ctor_set(v___x_2340_, 5, v_ref_2336_);
v_sz_2341_ = lean_array_size(v_args_2328_);
v___x_2342_ = ((size_t)0ULL);
v___x_2343_ = lean_unbox(v___x_2329_);
v___x_2344_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(v___x_2343_, v_sz_2341_, v___x_2342_, v_args_2328_, v___x_2340_, v___y_2337_);
lean_dec_ref_known(v___x_2340_, 6);
if (lean_obj_tag(v___x_2344_) == 0)
{
lean_object* v_a_2345_; lean_object* v_a_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2354_; 
v_a_2345_ = lean_ctor_get(v___x_2344_, 0);
v_a_2346_ = lean_ctor_get(v___x_2344_, 1);
v_isSharedCheck_2354_ = !lean_is_exclusive(v___x_2344_);
if (v_isSharedCheck_2354_ == 0)
{
v___x_2348_ = v___x_2344_;
v_isShared_2349_ = v_isSharedCheck_2354_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_a_2346_);
lean_inc(v_a_2345_);
lean_dec(v___x_2344_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2354_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2350_; lean_object* v___x_2352_; 
v___x_2350_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2350_, 0, v_info_2326_);
lean_ctor_set(v___x_2350_, 1, v_kind_2327_);
lean_ctor_set(v___x_2350_, 2, v_a_2345_);
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 0, v___x_2350_);
v___x_2352_ = v___x_2348_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v___x_2350_);
lean_ctor_set(v_reuseFailAlloc_2353_, 1, v_a_2346_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
}
else
{
lean_object* v_a_2355_; lean_object* v_a_2356_; lean_object* v___x_2358_; uint8_t v_isShared_2359_; uint8_t v_isSharedCheck_2363_; 
lean_dec(v_kind_2327_);
lean_dec(v_info_2326_);
v_a_2355_ = lean_ctor_get(v___x_2344_, 0);
v_a_2356_ = lean_ctor_get(v___x_2344_, 1);
v_isSharedCheck_2363_ = !lean_is_exclusive(v___x_2344_);
if (v_isSharedCheck_2363_ == 0)
{
v___x_2358_ = v___x_2344_;
v_isShared_2359_ = v_isSharedCheck_2363_;
goto v_resetjp_2357_;
}
else
{
lean_inc(v_a_2356_);
lean_inc(v_a_2355_);
lean_dec(v___x_2344_);
v___x_2358_ = lean_box(0);
v_isShared_2359_ = v_isSharedCheck_2363_;
goto v_resetjp_2357_;
}
v_resetjp_2357_:
{
lean_object* v___x_2361_; 
if (v_isShared_2359_ == 0)
{
v___x_2361_ = v___x_2358_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2362_; 
v_reuseFailAlloc_2362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2362_, 0, v_a_2355_);
lean_ctor_set(v_reuseFailAlloc_2362_, 1, v_a_2356_);
v___x_2361_ = v_reuseFailAlloc_2362_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
return v___x_2361_;
}
}
}
}
}
else
{
lean_object* v___x_2403_; 
lean_dec_ref(v_a_2324_);
lean_dec_ref(v_p_2323_);
v___x_2403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2403_, 0, v_stx_2322_);
lean_ctor_set(v___x_2403_, 1, v_a_2325_);
return v___x_2403_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(uint8_t v___x_2404_, size_t v_sz_2405_, size_t v_i_2406_, lean_object* v_bs_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_){
_start:
{
uint8_t v___x_2410_; 
v___x_2410_ = lean_usize_dec_lt(v_i_2406_, v_sz_2405_);
if (v___x_2410_ == 0)
{
lean_object* v___x_2411_; 
v___x_2411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2411_, 0, v_bs_2407_);
lean_ctor_set(v___x_2411_, 1, v___y_2409_);
return v___x_2411_;
}
else
{
lean_object* v___x_2412_; lean_object* v___f_2413_; lean_object* v_v_2414_; lean_object* v___x_2415_; 
v___x_2412_ = lean_box(v___x_2404_);
v___f_2413_ = lean_alloc_closure((void*)(l_Lean_expandMacros___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2413_, 0, v___x_2412_);
v_v_2414_ = lean_array_uget_borrowed(v_bs_2407_, v_i_2406_);
lean_inc_ref(v___y_2408_);
lean_inc(v_v_2414_);
v___x_2415_ = l_Lean_expandMacros(v_v_2414_, v___f_2413_, v___y_2408_, v___y_2409_);
if (lean_obj_tag(v___x_2415_) == 0)
{
lean_object* v_a_2416_; lean_object* v_a_2417_; lean_object* v___x_2418_; lean_object* v_bs_x27_2419_; size_t v___x_2420_; size_t v___x_2421_; lean_object* v___x_2422_; 
v_a_2416_ = lean_ctor_get(v___x_2415_, 0);
lean_inc(v_a_2416_);
v_a_2417_ = lean_ctor_get(v___x_2415_, 1);
lean_inc(v_a_2417_);
lean_dec_ref_known(v___x_2415_, 2);
v___x_2418_ = lean_unsigned_to_nat(0u);
v_bs_x27_2419_ = lean_array_uset(v_bs_2407_, v_i_2406_, v___x_2418_);
v___x_2420_ = ((size_t)1ULL);
v___x_2421_ = lean_usize_add(v_i_2406_, v___x_2420_);
v___x_2422_ = lean_array_uset(v_bs_x27_2419_, v_i_2406_, v_a_2416_);
v_i_2406_ = v___x_2421_;
v_bs_2407_ = v___x_2422_;
v___y_2409_ = v_a_2417_;
goto _start;
}
else
{
lean_object* v_a_2424_; lean_object* v_a_2425_; lean_object* v___x_2427_; uint8_t v_isShared_2428_; uint8_t v_isSharedCheck_2432_; 
lean_dec_ref(v_bs_2407_);
v_a_2424_ = lean_ctor_get(v___x_2415_, 0);
v_a_2425_ = lean_ctor_get(v___x_2415_, 1);
v_isSharedCheck_2432_ = !lean_is_exclusive(v___x_2415_);
if (v_isSharedCheck_2432_ == 0)
{
v___x_2427_ = v___x_2415_;
v_isShared_2428_ = v_isSharedCheck_2432_;
goto v_resetjp_2426_;
}
else
{
lean_inc(v_a_2425_);
lean_inc(v_a_2424_);
lean_dec(v___x_2415_);
v___x_2427_ = lean_box(0);
v_isShared_2428_ = v_isSharedCheck_2432_;
goto v_resetjp_2426_;
}
v_resetjp_2426_:
{
lean_object* v___x_2430_; 
if (v_isShared_2428_ == 0)
{
v___x_2430_ = v___x_2427_;
goto v_reusejp_2429_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v_a_2424_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v_a_2425_);
v___x_2430_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2429_;
}
v_reusejp_2429_:
{
return v___x_2430_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0___boxed(lean_object* v___x_2433_, lean_object* v_sz_2434_, lean_object* v_i_2435_, lean_object* v_bs_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
uint8_t v___x_1903__boxed_2439_; size_t v_sz_boxed_2440_; size_t v_i_boxed_2441_; lean_object* v_res_2442_; 
v___x_1903__boxed_2439_ = lean_unbox(v___x_2433_);
v_sz_boxed_2440_ = lean_unbox_usize(v_sz_2434_);
lean_dec(v_sz_2434_);
v_i_boxed_2441_ = lean_unbox_usize(v_i_2435_);
lean_dec(v_i_2435_);
v_res_2442_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(v___x_1903__boxed_2439_, v_sz_boxed_2440_, v_i_boxed_2441_, v_bs_2436_, v___y_2437_, v___y_2438_);
lean_dec_ref(v___y_2437_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom(lean_object* v_src_2443_, lean_object* v_val_2444_, uint8_t v_canonical_2445_){
_start:
{
lean_object* v___x_2446_; uint8_t v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; 
v___x_2446_ = l_Lean_SourceInfo_fromRef(v_src_2443_, v_canonical_2445_);
v___x_2447_ = 1;
lean_inc(v_val_2444_);
v___x_2448_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_2444_, v___x_2447_);
v___x_2449_ = lean_unsigned_to_nat(0u);
v___x_2450_ = lean_string_utf8_byte_size(v___x_2448_);
v___x_2451_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2451_, 0, v___x_2448_);
lean_ctor_set(v___x_2451_, 1, v___x_2449_);
lean_ctor_set(v___x_2451_, 2, v___x_2450_);
v___x_2452_ = lean_box(0);
v___x_2453_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2446_);
lean_ctor_set(v___x_2453_, 1, v___x_2451_);
lean_ctor_set(v___x_2453_, 2, v_val_2444_);
lean_ctor_set(v___x_2453_, 3, v___x_2452_);
return v___x_2453_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom___boxed(lean_object* v_src_2454_, lean_object* v_val_2455_, lean_object* v_canonical_2456_){
_start:
{
uint8_t v_canonical_boxed_2457_; lean_object* v_res_2458_; 
v_canonical_boxed_2457_ = lean_unbox(v_canonical_2456_);
v_res_2458_ = l_Lean_mkIdentFrom(v_src_2454_, v_val_2455_, v_canonical_boxed_2457_);
lean_dec(v_src_2454_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom(lean_object* v_src_2474_, lean_object* v_text_2475_, uint8_t v_canonical_2476_){
_start:
{
lean_object* v_info_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v_body_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; 
v_info_2477_ = l_Lean_SourceInfo_fromRef(v_src_2474_, v_canonical_2476_);
v___x_2478_ = lean_box(2);
v___x_2479_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__2));
lean_inc_n(v_info_2477_, 2);
v___x_2480_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2480_, 0, v_info_2477_);
lean_ctor_set(v___x_2480_, 1, v_text_2475_);
v___x_2481_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__3));
v___x_2482_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2482_, 0, v_info_2477_);
lean_ctor_set(v___x_2482_, 1, v___x_2481_);
v___x_2483_ = lean_unsigned_to_nat(2u);
v___x_2484_ = lean_mk_empty_array_with_capacity(v___x_2483_);
lean_inc_ref(v___x_2484_);
v___x_2485_ = lean_array_push(v___x_2484_, v___x_2480_);
v___x_2486_ = lean_array_push(v___x_2485_, v___x_2482_);
v_body_2487_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_body_2487_, 0, v___x_2478_);
lean_ctor_set(v_body_2487_, 1, v___x_2479_);
lean_ctor_set(v_body_2487_, 2, v___x_2486_);
v___x_2488_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__5));
v___x_2489_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__6));
v___x_2490_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2490_, 0, v_info_2477_);
lean_ctor_set(v___x_2490_, 1, v___x_2489_);
v___x_2491_ = lean_array_push(v___x_2484_, v___x_2490_);
v___x_2492_ = lean_array_push(v___x_2491_, v_body_2487_);
v___x_2493_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2478_);
lean_ctor_set(v___x_2493_, 1, v___x_2488_);
lean_ctor_set(v___x_2493_, 2, v___x_2492_);
return v___x_2493_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom___boxed(lean_object* v_src_2494_, lean_object* v_text_2495_, lean_object* v_canonical_2496_){
_start:
{
uint8_t v_canonical_boxed_2497_; lean_object* v_res_2498_; 
v_canonical_boxed_2497_ = lean_unbox(v_canonical_2496_);
v_res_2498_ = l_Lean_mkMarkdownDocCommentFrom(v_src_2494_, v_text_2495_, v_canonical_boxed_2497_);
lean_dec(v_src_2494_);
return v_res_2498_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocComment(lean_object* v_text_2499_){
_start:
{
lean_object* v___x_2500_; uint8_t v___x_2501_; lean_object* v___x_2502_; 
v___x_2500_ = lean_box(0);
v___x_2501_ = 0;
v___x_2502_ = l_Lean_mkMarkdownDocCommentFrom(v___x_2500_, v_text_2499_, v___x_2501_);
return v___x_2502_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0(lean_object* v_val_2503_, uint8_t v_canonical_2504_, lean_object* v_toPure_2505_, lean_object* v_____do__lift_2506_){
_start:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; 
v___x_2507_ = l_Lean_mkIdentFrom(v_____do__lift_2506_, v_val_2503_, v_canonical_2504_);
v___x_2508_ = lean_apply_2(v_toPure_2505_, lean_box(0), v___x_2507_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0___boxed(lean_object* v_val_2509_, lean_object* v_canonical_2510_, lean_object* v_toPure_2511_, lean_object* v_____do__lift_2512_){
_start:
{
uint8_t v_canonical_boxed_2513_; lean_object* v_res_2514_; 
v_canonical_boxed_2513_ = lean_unbox(v_canonical_2510_);
v_res_2514_ = l_Lean_mkIdentFromRef___redArg___lam__0(v_val_2509_, v_canonical_boxed_2513_, v_toPure_2511_, v_____do__lift_2512_);
lean_dec(v_____do__lift_2512_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg(lean_object* v_inst_2515_, lean_object* v_inst_2516_, lean_object* v_val_2517_, uint8_t v_canonical_2518_){
_start:
{
lean_object* v_toApplicative_2519_; lean_object* v_toBind_2520_; lean_object* v_getRef_2521_; lean_object* v_toPure_2522_; lean_object* v___x_2523_; lean_object* v___f_2524_; lean_object* v___x_2525_; 
v_toApplicative_2519_ = lean_ctor_get(v_inst_2515_, 0);
lean_inc_ref(v_toApplicative_2519_);
v_toBind_2520_ = lean_ctor_get(v_inst_2515_, 1);
lean_inc(v_toBind_2520_);
lean_dec_ref(v_inst_2515_);
v_getRef_2521_ = lean_ctor_get(v_inst_2516_, 0);
lean_inc(v_getRef_2521_);
lean_dec_ref(v_inst_2516_);
v_toPure_2522_ = lean_ctor_get(v_toApplicative_2519_, 1);
lean_inc(v_toPure_2522_);
lean_dec_ref(v_toApplicative_2519_);
v___x_2523_ = lean_box(v_canonical_2518_);
v___f_2524_ = lean_alloc_closure((void*)(l_Lean_mkIdentFromRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2524_, 0, v_val_2517_);
lean_closure_set(v___f_2524_, 1, v___x_2523_);
lean_closure_set(v___f_2524_, 2, v_toPure_2522_);
v___x_2525_ = lean_apply_4(v_toBind_2520_, lean_box(0), lean_box(0), v_getRef_2521_, v___f_2524_);
return v___x_2525_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___boxed(lean_object* v_inst_2526_, lean_object* v_inst_2527_, lean_object* v_val_2528_, lean_object* v_canonical_2529_){
_start:
{
uint8_t v_canonical_boxed_2530_; lean_object* v_res_2531_; 
v_canonical_boxed_2530_ = lean_unbox(v_canonical_2529_);
v_res_2531_ = l_Lean_mkIdentFromRef___redArg(v_inst_2526_, v_inst_2527_, v_val_2528_, v_canonical_boxed_2530_);
return v_res_2531_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef(lean_object* v_m_2532_, lean_object* v_inst_2533_, lean_object* v_inst_2534_, lean_object* v_val_2535_, uint8_t v_canonical_2536_){
_start:
{
lean_object* v___x_2537_; 
v___x_2537_ = l_Lean_mkIdentFromRef___redArg(v_inst_2533_, v_inst_2534_, v_val_2535_, v_canonical_2536_);
return v___x_2537_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___boxed(lean_object* v_m_2538_, lean_object* v_inst_2539_, lean_object* v_inst_2540_, lean_object* v_val_2541_, lean_object* v_canonical_2542_){
_start:
{
uint8_t v_canonical_boxed_2543_; lean_object* v_res_2544_; 
v_canonical_boxed_2543_ = lean_unbox(v_canonical_2542_);
v_res_2544_ = l_Lean_mkIdentFromRef(v_m_2538_, v_inst_2539_, v_inst_2540_, v_val_2541_, v_canonical_boxed_2543_);
return v_res_2544_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom(lean_object* v_src_2548_, lean_object* v_c_2549_, uint8_t v_canonical_2550_){
_start:
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v_id_2553_; lean_object* v___x_2554_; uint8_t v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2551_ = ((lean_object*)(l_Lean_mkCIdentFrom___closed__1));
v___x_2552_ = lean_unsigned_to_nat(0u);
lean_inc(v_c_2549_);
v_id_2553_ = l_Lean_addMacroScope(v___x_2551_, v_c_2549_, v___x_2552_);
v___x_2554_ = l_Lean_SourceInfo_fromRef(v_src_2548_, v_canonical_2550_);
v___x_2555_ = 1;
lean_inc(v_id_2553_);
v___x_2556_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_id_2553_, v___x_2555_);
v___x_2557_ = lean_string_utf8_byte_size(v___x_2556_);
v___x_2558_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2558_, 0, v___x_2556_);
lean_ctor_set(v___x_2558_, 1, v___x_2552_);
lean_ctor_set(v___x_2558_, 2, v___x_2557_);
v___x_2559_ = lean_box(0);
v___x_2560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2560_, 0, v_c_2549_);
lean_ctor_set(v___x_2560_, 1, v___x_2559_);
v___x_2561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2561_, 0, v___x_2560_);
lean_ctor_set(v___x_2561_, 1, v___x_2559_);
v___x_2562_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2562_, 0, v___x_2554_);
lean_ctor_set(v___x_2562_, 1, v___x_2558_);
lean_ctor_set(v___x_2562_, 2, v_id_2553_);
lean_ctor_set(v___x_2562_, 3, v___x_2561_);
return v___x_2562_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom___boxed(lean_object* v_src_2563_, lean_object* v_c_2564_, lean_object* v_canonical_2565_){
_start:
{
uint8_t v_canonical_boxed_2566_; lean_object* v_res_2567_; 
v_canonical_boxed_2566_ = lean_unbox(v_canonical_2565_);
v_res_2567_ = l_Lean_mkCIdentFrom(v_src_2563_, v_c_2564_, v_canonical_boxed_2566_);
lean_dec(v_src_2563_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0(lean_object* v_c_2568_, uint8_t v_canonical_2569_, lean_object* v_toPure_2570_, lean_object* v_____do__lift_2571_){
_start:
{
lean_object* v___x_2572_; lean_object* v___x_2573_; 
v___x_2572_ = l_Lean_mkCIdentFrom(v_____do__lift_2571_, v_c_2568_, v_canonical_2569_);
v___x_2573_ = lean_apply_2(v_toPure_2570_, lean_box(0), v___x_2572_);
return v___x_2573_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0___boxed(lean_object* v_c_2574_, lean_object* v_canonical_2575_, lean_object* v_toPure_2576_, lean_object* v_____do__lift_2577_){
_start:
{
uint8_t v_canonical_boxed_2578_; lean_object* v_res_2579_; 
v_canonical_boxed_2578_ = lean_unbox(v_canonical_2575_);
v_res_2579_ = l_Lean_mkCIdentFromRef___redArg___lam__0(v_c_2574_, v_canonical_boxed_2578_, v_toPure_2576_, v_____do__lift_2577_);
lean_dec(v_____do__lift_2577_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg(lean_object* v_inst_2580_, lean_object* v_inst_2581_, lean_object* v_c_2582_, uint8_t v_canonical_2583_){
_start:
{
lean_object* v_toApplicative_2584_; lean_object* v_toBind_2585_; lean_object* v_getRef_2586_; lean_object* v_toPure_2587_; lean_object* v___x_2588_; lean_object* v___f_2589_; lean_object* v___x_2590_; 
v_toApplicative_2584_ = lean_ctor_get(v_inst_2580_, 0);
lean_inc_ref(v_toApplicative_2584_);
v_toBind_2585_ = lean_ctor_get(v_inst_2580_, 1);
lean_inc(v_toBind_2585_);
lean_dec_ref(v_inst_2580_);
v_getRef_2586_ = lean_ctor_get(v_inst_2581_, 0);
lean_inc(v_getRef_2586_);
lean_dec_ref(v_inst_2581_);
v_toPure_2587_ = lean_ctor_get(v_toApplicative_2584_, 1);
lean_inc(v_toPure_2587_);
lean_dec_ref(v_toApplicative_2584_);
v___x_2588_ = lean_box(v_canonical_2583_);
v___f_2589_ = lean_alloc_closure((void*)(l_Lean_mkCIdentFromRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2589_, 0, v_c_2582_);
lean_closure_set(v___f_2589_, 1, v___x_2588_);
lean_closure_set(v___f_2589_, 2, v_toPure_2587_);
v___x_2590_ = lean_apply_4(v_toBind_2585_, lean_box(0), lean_box(0), v_getRef_2586_, v___f_2589_);
return v___x_2590_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___boxed(lean_object* v_inst_2591_, lean_object* v_inst_2592_, lean_object* v_c_2593_, lean_object* v_canonical_2594_){
_start:
{
uint8_t v_canonical_boxed_2595_; lean_object* v_res_2596_; 
v_canonical_boxed_2595_ = lean_unbox(v_canonical_2594_);
v_res_2596_ = l_Lean_mkCIdentFromRef___redArg(v_inst_2591_, v_inst_2592_, v_c_2593_, v_canonical_boxed_2595_);
return v_res_2596_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef(lean_object* v_m_2597_, lean_object* v_inst_2598_, lean_object* v_inst_2599_, lean_object* v_c_2600_, uint8_t v_canonical_2601_){
_start:
{
lean_object* v___x_2602_; 
v___x_2602_ = l_Lean_mkCIdentFromRef___redArg(v_inst_2598_, v_inst_2599_, v_c_2600_, v_canonical_2601_);
return v___x_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___boxed(lean_object* v_m_2603_, lean_object* v_inst_2604_, lean_object* v_inst_2605_, lean_object* v_c_2606_, lean_object* v_canonical_2607_){
_start:
{
uint8_t v_canonical_boxed_2608_; lean_object* v_res_2609_; 
v_canonical_boxed_2608_ = lean_unbox(v_canonical_2607_);
v_res_2609_ = l_Lean_mkCIdentFromRef(v_m_2603_, v_inst_2604_, v_inst_2605_, v_c_2606_, v_canonical_boxed_2608_);
return v_res_2609_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdent(lean_object* v_c_2610_){
_start:
{
lean_object* v___x_2611_; uint8_t v___x_2612_; lean_object* v___x_2613_; 
v___x_2611_ = lean_box(0);
v___x_2612_ = 0;
v___x_2613_ = l_Lean_mkCIdentFrom(v___x_2611_, v_c_2610_, v___x_2612_);
return v___x_2613_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdent(lean_object* v_val_2614_){
_start:
{
lean_object* v___x_2615_; uint8_t v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2615_ = lean_box(2);
v___x_2616_ = 1;
lean_inc(v_val_2614_);
v___x_2617_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_2614_, v___x_2616_);
v___x_2618_ = lean_unsigned_to_nat(0u);
v___x_2619_ = lean_string_utf8_byte_size(v___x_2617_);
v___x_2620_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2620_, 0, v___x_2617_);
lean_ctor_set(v___x_2620_, 1, v___x_2618_);
lean_ctor_set(v___x_2620_, 2, v___x_2619_);
v___x_2621_ = lean_box(0);
v___x_2622_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2615_);
lean_ctor_set(v___x_2622_, 1, v___x_2620_);
lean_ctor_set(v___x_2622_, 2, v_val_2614_);
lean_ctor_set(v___x_2622_, 3, v___x_2621_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkGroupNode(lean_object* v_args_2626_){
_start:
{
lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; 
v___x_2627_ = ((lean_object*)(l_Lean_mkGroupNode___closed__1));
v___x_2628_ = lean_box(2);
v___x_2629_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2628_);
lean_ctor_set(v___x_2629_, 1, v___x_2627_);
lean_ctor_set(v___x_2629_, 2, v_args_2626_);
return v___x_2629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(lean_object* v_sep_2630_, lean_object* v_as_2631_, size_t v_sz_2632_, size_t v_i_2633_, lean_object* v_b_2634_){
_start:
{
uint8_t v___x_2635_; 
v___x_2635_ = lean_usize_dec_lt(v_i_2633_, v_sz_2632_);
if (v___x_2635_ == 0)
{
lean_dec(v_sep_2630_);
return v_b_2634_;
}
else
{
lean_object* v_fst_2636_; lean_object* v_snd_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2657_; 
v_fst_2636_ = lean_ctor_get(v_b_2634_, 0);
v_snd_2637_ = lean_ctor_get(v_b_2634_, 1);
v_isSharedCheck_2657_ = !lean_is_exclusive(v_b_2634_);
if (v_isSharedCheck_2657_ == 0)
{
v___x_2639_ = v_b_2634_;
v_isShared_2640_ = v_isSharedCheck_2657_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_snd_2637_);
lean_inc(v_fst_2636_);
lean_dec(v_b_2634_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2657_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v_r_2642_; lean_object* v_i_2651_; lean_object* v_a_2652_; uint8_t v___x_2653_; 
v_i_2651_ = lean_unsigned_to_nat(0u);
v_a_2652_ = lean_array_uget_borrowed(v_as_2631_, v_i_2633_);
v___x_2653_ = lean_nat_dec_lt(v_i_2651_, v_fst_2636_);
if (v___x_2653_ == 0)
{
lean_object* v___x_2654_; 
lean_inc(v_a_2652_);
v___x_2654_ = lean_array_push(v_snd_2637_, v_a_2652_);
v_r_2642_ = v___x_2654_;
goto v___jp_2641_;
}
else
{
lean_object* v___x_2655_; lean_object* v___x_2656_; 
lean_inc(v_sep_2630_);
v___x_2655_ = lean_array_push(v_snd_2637_, v_sep_2630_);
lean_inc(v_a_2652_);
v___x_2656_ = lean_array_push(v___x_2655_, v_a_2652_);
v_r_2642_ = v___x_2656_;
goto v___jp_2641_;
}
v___jp_2641_:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2646_; 
v___x_2643_ = lean_unsigned_to_nat(1u);
v___x_2644_ = lean_nat_add(v_fst_2636_, v___x_2643_);
lean_dec(v_fst_2636_);
if (v_isShared_2640_ == 0)
{
lean_ctor_set(v___x_2639_, 1, v_r_2642_);
lean_ctor_set(v___x_2639_, 0, v___x_2644_);
v___x_2646_ = v___x_2639_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2650_; 
v_reuseFailAlloc_2650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2650_, 0, v___x_2644_);
lean_ctor_set(v_reuseFailAlloc_2650_, 1, v_r_2642_);
v___x_2646_ = v_reuseFailAlloc_2650_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
size_t v___x_2647_; size_t v___x_2648_; 
v___x_2647_ = ((size_t)1ULL);
v___x_2648_ = lean_usize_add(v_i_2633_, v___x_2647_);
v_i_2633_ = v___x_2648_;
v_b_2634_ = v___x_2646_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0___boxed(lean_object* v_sep_2658_, lean_object* v_as_2659_, lean_object* v_sz_2660_, lean_object* v_i_2661_, lean_object* v_b_2662_){
_start:
{
size_t v_sz_boxed_2663_; size_t v_i_boxed_2664_; lean_object* v_res_2665_; 
v_sz_boxed_2663_ = lean_unbox_usize(v_sz_2660_);
lean_dec(v_sz_2660_);
v_i_boxed_2664_ = lean_unbox_usize(v_i_2661_);
lean_dec(v_i_2661_);
v_res_2665_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(v_sep_2658_, v_as_2659_, v_sz_boxed_2663_, v_i_boxed_2664_, v_b_2662_);
lean_dec_ref(v_as_2659_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSepArray(lean_object* v_as_2671_, lean_object* v_sep_2672_){
_start:
{
lean_object* v___x_2673_; size_t v_sz_2674_; size_t v___x_2675_; lean_object* v___x_2676_; lean_object* v_snd_2677_; 
v___x_2673_ = ((lean_object*)(l_Lean_mkSepArray___closed__1));
v_sz_2674_ = lean_array_size(v_as_2671_);
v___x_2675_ = ((size_t)0ULL);
v___x_2676_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(v_sep_2672_, v_as_2671_, v_sz_2674_, v___x_2675_, v___x_2673_);
v_snd_2677_ = lean_ctor_get(v___x_2676_, 1);
lean_inc(v_snd_2677_);
lean_dec_ref(v___x_2676_);
return v_snd_2677_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSepArray___boxed(lean_object* v_as_2678_, lean_object* v_sep_2679_){
_start:
{
lean_object* v_res_2680_; 
v_res_2680_ = l_Lean_mkSepArray(v_as_2678_, v_sep_2679_);
lean_dec_ref(v_as_2678_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkOptionalNode(lean_object* v_arg_2688_){
_start:
{
if (lean_obj_tag(v_arg_2688_) == 0)
{
lean_object* v___x_2689_; 
v___x_2689_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__2));
return v___x_2689_;
}
else
{
lean_object* v_val_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; 
v_val_2690_ = lean_ctor_get(v_arg_2688_, 0);
lean_inc(v_val_2690_);
lean_dec_ref_known(v_arg_2688_, 1);
v___x_2691_ = lean_unsigned_to_nat(1u);
v___x_2692_ = lean_mk_empty_array_with_capacity(v___x_2691_);
v___x_2693_ = lean_array_push(v___x_2692_, v_val_2690_);
v___x_2694_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2695_ = lean_box(2);
v___x_2696_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2696_, 0, v___x_2695_);
lean_ctor_set(v___x_2696_, 1, v___x_2694_);
lean_ctor_set(v___x_2696_, 2, v___x_2693_);
return v___x_2696_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkHole(lean_object* v_ref_2703_, uint8_t v_canonical_2704_){
_start:
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; 
v___x_2705_ = ((lean_object*)(l_Lean_mkHole___closed__1));
v___x_2706_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0));
v___x_2707_ = l_Lean_mkAtomFrom(v_ref_2703_, v___x_2706_, v_canonical_2704_);
v___x_2708_ = lean_unsigned_to_nat(1u);
v___x_2709_ = lean_mk_empty_array_with_capacity(v___x_2708_);
v___x_2710_ = lean_array_push(v___x_2709_, v___x_2707_);
v___x_2711_ = lean_box(2);
v___x_2712_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2712_, 0, v___x_2711_);
lean_ctor_set(v___x_2712_, 1, v___x_2705_);
lean_ctor_set(v___x_2712_, 2, v___x_2710_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHole___boxed(lean_object* v_ref_2713_, lean_object* v_canonical_2714_){
_start:
{
uint8_t v_canonical_boxed_2715_; lean_object* v_res_2716_; 
v_canonical_boxed_2715_ = lean_unbox(v_canonical_2714_);
v_res_2716_ = l_Lean_mkHole(v_ref_2713_, v_canonical_boxed_2715_);
lean_dec(v_ref_2713_);
return v_res_2716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep(lean_object* v_a_2717_, lean_object* v_sep_2718_){
_start:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2719_ = l_Lean_mkSepArray(v_a_2717_, v_sep_2718_);
v___x_2720_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2721_ = lean_box(2);
v___x_2722_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2722_, 0, v___x_2721_);
lean_ctor_set(v___x_2722_, 1, v___x_2720_);
lean_ctor_set(v___x_2722_, 2, v___x_2719_);
return v___x_2722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep___boxed(lean_object* v_a_2723_, lean_object* v_sep_2724_){
_start:
{
lean_object* v_res_2725_; 
v_res_2725_ = l_Lean_Syntax_mkSep(v_a_2723_, v_sep_2724_);
lean_dec_ref(v_a_2723_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object* v_sep_2732_, lean_object* v_elems_2733_){
_start:
{
uint8_t v___x_2734_; 
lean_inc_ref(v_sep_2732_);
v___x_2734_ = lean_string_isempty(v_sep_2732_);
if (v___x_2734_ == 0)
{
lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2735_ = l_Lean_mkAtom(v_sep_2732_);
v___x_2736_ = l_Lean_mkSepArray(v_elems_2733_, v___x_2735_);
return v___x_2736_;
}
else
{
lean_object* v___x_2737_; lean_object* v___x_2738_; 
lean_dec_ref(v_sep_2732_);
v___x_2737_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__1));
v___x_2738_ = l_Lean_mkSepArray(v_elems_2733_, v___x_2737_);
return v___x_2738_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems___boxed(lean_object* v_sep_2739_, lean_object* v_elems_2740_){
_start:
{
lean_object* v_res_2741_; 
v_res_2741_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2739_, v_elems_2740_);
lean_dec_ref(v_elems_2740_);
return v_res_2741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(lean_object* v_elems_2742_, lean_object* v_toPure_2743_, lean_object* v_sep_2744_, lean_object* v_ref_2745_){
_start:
{
lean_object* v___y_2747_; uint8_t v___x_2750_; 
lean_inc_ref(v_sep_2744_);
v___x_2750_ = lean_string_isempty(v_sep_2744_);
if (v___x_2750_ == 0)
{
lean_object* v___x_2751_; 
v___x_2751_ = l_Lean_mkAtomFrom(v_ref_2745_, v_sep_2744_, v___x_2750_);
v___y_2747_ = v___x_2751_;
goto v___jp_2746_;
}
else
{
lean_object* v___x_2752_; 
lean_dec_ref(v_sep_2744_);
v___x_2752_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__1));
v___y_2747_ = v___x_2752_;
goto v___jp_2746_;
}
v___jp_2746_:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; 
v___x_2748_ = l_Lean_mkSepArray(v_elems_2742_, v___y_2747_);
v___x_2749_ = lean_apply_2(v_toPure_2743_, lean_box(0), v___x_2748_);
return v___x_2749_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed(lean_object* v_elems_2753_, lean_object* v_toPure_2754_, lean_object* v_sep_2755_, lean_object* v_ref_2756_){
_start:
{
lean_object* v_res_2757_; 
v_res_2757_ = l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(v_elems_2753_, v_toPure_2754_, v_sep_2755_, v_ref_2756_);
lean_dec(v_ref_2756_);
lean_dec_ref(v_elems_2753_);
return v_res_2757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(lean_object* v_inst_2758_, lean_object* v_inst_2759_, lean_object* v_sep_2760_, lean_object* v_elems_2761_){
_start:
{
lean_object* v_toApplicative_2762_; lean_object* v_toBind_2763_; lean_object* v_getRef_2764_; lean_object* v_toPure_2765_; lean_object* v___f_2766_; lean_object* v___x_2767_; 
v_toApplicative_2762_ = lean_ctor_get(v_inst_2758_, 0);
lean_inc_ref(v_toApplicative_2762_);
v_toBind_2763_ = lean_ctor_get(v_inst_2758_, 1);
lean_inc(v_toBind_2763_);
lean_dec_ref(v_inst_2758_);
v_getRef_2764_ = lean_ctor_get(v_inst_2759_, 0);
lean_inc(v_getRef_2764_);
lean_dec_ref(v_inst_2759_);
v_toPure_2765_ = lean_ctor_get(v_toApplicative_2762_, 1);
lean_inc(v_toPure_2765_);
lean_dec_ref(v_toApplicative_2762_);
v___f_2766_ = lean_alloc_closure((void*)(l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2766_, 0, v_elems_2761_);
lean_closure_set(v___f_2766_, 1, v_toPure_2765_);
lean_closure_set(v___f_2766_, 2, v_sep_2760_);
v___x_2767_ = lean_apply_4(v_toBind_2763_, lean_box(0), lean_box(0), v_getRef_2764_, v___f_2766_);
return v___x_2767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef(lean_object* v_m_2768_, lean_object* v_inst_2769_, lean_object* v_inst_2770_, lean_object* v_sep_2771_, lean_object* v_elems_2772_){
_start:
{
lean_object* v___x_2773_; 
v___x_2773_ = l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(v_inst_2769_, v_inst_2770_, v_sep_2771_, v_elems_2772_);
return v___x_2773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg(lean_object* v_sep_2774_, lean_object* v_elems_2775_){
_start:
{
lean_object* v___x_2776_; 
v___x_2776_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2774_, v_elems_2775_);
return v___x_2776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg___boxed(lean_object* v_sep_2777_, lean_object* v_elems_2778_){
_start:
{
lean_object* v_res_2779_; 
v_res_2779_ = l_Lean_Syntax_TSepArray_ofElems___redArg(v_sep_2777_, v_elems_2778_);
lean_dec_ref(v_elems_2778_);
return v_res_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems(lean_object* v_k_2780_, lean_object* v_sep_2781_, lean_object* v_elems_2782_){
_start:
{
lean_object* v___x_2783_; 
v___x_2783_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2781_, v_elems_2782_);
return v___x_2783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___boxed(lean_object* v_k_2784_, lean_object* v_sep_2785_, lean_object* v_elems_2786_){
_start:
{
lean_object* v_res_2787_; 
v_res_2787_ = l_Lean_Syntax_TSepArray_ofElems(v_k_2784_, v_sep_2785_, v_elems_2786_);
lean_dec_ref(v_elems_2786_);
lean_dec(v_k_2784_);
return v_res_2787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayTSepArray(lean_object* v_k_2788_, lean_object* v_sep_2789_){
_start:
{
lean_object* v___x_2790_; 
v___x_2790_ = lean_alloc_closure((void*)(l_Lean_Syntax_TSepArray_ofElems___boxed), 3, 2);
lean_closure_set(v___x_2790_, 0, v_k_2788_);
lean_closure_set(v___x_2790_, 1, v_sep_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkApp(lean_object* v_fn_2797_, lean_object* v_x_2798_){
_start:
{
lean_object* v___x_2799_; lean_object* v___x_2800_; uint8_t v___x_2801_; 
v___x_2799_ = lean_array_get_size(v_x_2798_);
v___x_2800_ = lean_unsigned_to_nat(0u);
v___x_2801_ = lean_nat_dec_eq(v___x_2799_, v___x_2800_);
if (v___x_2801_ == 0)
{
lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2802_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_2803_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2804_ = lean_box(2);
v___x_2805_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2805_, 0, v___x_2804_);
lean_ctor_set(v___x_2805_, 1, v___x_2803_);
lean_ctor_set(v___x_2805_, 2, v_x_2798_);
v___x_2806_ = lean_unsigned_to_nat(2u);
v___x_2807_ = lean_mk_empty_array_with_capacity(v___x_2806_);
v___x_2808_ = lean_array_push(v___x_2807_, v_fn_2797_);
v___x_2809_ = lean_array_push(v___x_2808_, v___x_2805_);
v___x_2810_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2810_, 0, v___x_2804_);
lean_ctor_set(v___x_2810_, 1, v___x_2802_);
lean_ctor_set(v___x_2810_, 2, v___x_2809_);
return v___x_2810_;
}
else
{
lean_dec_ref(v_x_2798_);
return v_fn_2797_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCApp(lean_object* v_fn_2811_, lean_object* v_args_2812_){
_start:
{
lean_object* v___x_2813_; lean_object* v___x_2814_; 
v___x_2813_ = l_Lean_mkCIdent(v_fn_2811_);
v___x_2814_ = l_Lean_Syntax_mkApp(v___x_2813_, v_args_2812_);
return v___x_2814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkLit(lean_object* v_kind_2815_, lean_object* v_val_2816_, lean_object* v_info_2817_){
_start:
{
lean_object* v_atom_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; 
v_atom_2818_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_2818_, 0, v_info_2817_);
lean_ctor_set(v_atom_2818_, 1, v_val_2816_);
v___x_2819_ = lean_unsigned_to_nat(1u);
v___x_2820_ = lean_mk_empty_array_with_capacity(v___x_2819_);
v___x_2821_ = lean_array_push(v___x_2820_, v_atom_2818_);
v___x_2822_ = lean_box(2);
v___x_2823_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2823_, 0, v___x_2822_);
lean_ctor_set(v___x_2823_, 1, v_kind_2815_);
lean_ctor_set(v___x_2823_, 2, v___x_2821_);
return v___x_2823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit(uint32_t v_val_2827_, lean_object* v_info_2828_){
_start:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; 
v___x_2829_ = ((lean_object*)(l_Lean_Syntax_mkCharLit___closed__1));
v___x_2830_ = l_Char_quote(v_val_2827_);
v___x_2831_ = l_Lean_Syntax_mkLit(v___x_2829_, v___x_2830_, v_info_2828_);
return v___x_2831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit___boxed(lean_object* v_val_2832_, lean_object* v_info_2833_){
_start:
{
uint32_t v_val_boxed_2834_; lean_object* v_res_2835_; 
v_val_boxed_2834_ = lean_unbox_uint32(v_val_2832_);
lean_dec(v_val_2832_);
v_res_2835_ = l_Lean_Syntax_mkCharLit(v_val_boxed_2834_, v_info_2833_);
return v_res_2835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkStrLit(lean_object* v_val_2839_, lean_object* v_info_2840_){
_start:
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; 
v___x_2841_ = ((lean_object*)(l_Lean_Syntax_mkStrLit___closed__1));
v___x_2842_ = l_String_quote(v_val_2839_);
v___x_2843_ = l_Lean_Syntax_mkLit(v___x_2841_, v___x_2842_, v_info_2840_);
return v___x_2843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNumLit(lean_object* v_val_2847_, lean_object* v_info_2848_){
_start:
{
lean_object* v___x_2849_; lean_object* v___x_2850_; 
v___x_2849_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_2850_ = l_Lean_Syntax_mkLit(v___x_2849_, v_val_2847_, v_info_2848_);
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit(lean_object* v_val_2851_, lean_object* v_info_2852_){
_start:
{
lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; 
v___x_2853_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_2854_ = l_Nat_reprFast(v_val_2851_);
v___x_2855_ = l_Lean_Syntax_mkLit(v___x_2853_, v___x_2854_, v_info_2852_);
return v___x_2855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit___boxed(lean_object* v_val_2856_, lean_object* v_info_2857_){
_start:
{
lean_object* v_res_2858_; 
v_res_2858_ = l_Lean_Syntax_mkNatLit(v_val_2856_, v_info_2857_);
lean_dec(v_val_2856_);
return v_res_2858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkScientificLit(lean_object* v_val_2862_, lean_object* v_info_2863_){
_start:
{
lean_object* v___x_2864_; lean_object* v___x_2865_; 
v___x_2864_ = ((lean_object*)(l_Lean_Syntax_mkScientificLit___closed__1));
v___x_2865_ = l_Lean_Syntax_mkLit(v___x_2864_, v_val_2862_, v_info_2863_);
return v___x_2865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNameLit(lean_object* v_val_2869_, lean_object* v_info_2870_){
_start:
{
lean_object* v___x_2871_; lean_object* v___x_2872_; 
v___x_2871_ = ((lean_object*)(l_Lean_Syntax_mkNameLit___closed__1));
v___x_2872_ = l_Lean_Syntax_mkLit(v___x_2871_, v_val_2869_, v_info_2870_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(lean_object* v_s_2873_, lean_object* v_i_2874_, lean_object* v_val_2875_){
_start:
{
uint8_t v___x_2876_; 
v___x_2876_ = lean_string_utf8_at_end(v_s_2873_, v_i_2874_);
if (v___x_2876_ == 0)
{
uint32_t v_c_2877_; uint32_t v___x_2878_; uint8_t v___x_2879_; 
v_c_2877_ = lean_string_utf8_get(v_s_2873_, v_i_2874_);
v___x_2878_ = 48;
v___x_2879_ = lean_uint32_dec_eq(v_c_2877_, v___x_2878_);
if (v___x_2879_ == 0)
{
uint32_t v___x_2880_; uint8_t v___x_2881_; 
v___x_2880_ = 49;
v___x_2881_ = lean_uint32_dec_eq(v_c_2877_, v___x_2880_);
if (v___x_2881_ == 0)
{
uint32_t v___x_2882_; uint8_t v___x_2883_; 
v___x_2882_ = 95;
v___x_2883_ = lean_uint32_dec_eq(v_c_2877_, v___x_2882_);
if (v___x_2883_ == 0)
{
lean_object* v___x_2884_; 
lean_dec(v_val_2875_);
lean_dec(v_i_2874_);
v___x_2884_ = lean_box(0);
return v___x_2884_;
}
else
{
lean_object* v___x_2885_; 
v___x_2885_ = lean_string_utf8_next(v_s_2873_, v_i_2874_);
lean_dec(v_i_2874_);
v_i_2874_ = v___x_2885_;
goto _start;
}
}
else
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; 
v___x_2887_ = lean_string_utf8_next(v_s_2873_, v_i_2874_);
lean_dec(v_i_2874_);
v___x_2888_ = lean_unsigned_to_nat(2u);
v___x_2889_ = lean_nat_mul(v___x_2888_, v_val_2875_);
lean_dec(v_val_2875_);
v___x_2890_ = lean_unsigned_to_nat(1u);
v___x_2891_ = lean_nat_add(v___x_2889_, v___x_2890_);
lean_dec(v___x_2889_);
v_i_2874_ = v___x_2887_;
v_val_2875_ = v___x_2891_;
goto _start;
}
}
else
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2893_ = lean_string_utf8_next(v_s_2873_, v_i_2874_);
lean_dec(v_i_2874_);
v___x_2894_ = lean_unsigned_to_nat(2u);
v___x_2895_ = lean_nat_mul(v___x_2894_, v_val_2875_);
lean_dec(v_val_2875_);
v_i_2874_ = v___x_2893_;
v_val_2875_ = v___x_2895_;
goto _start;
}
}
else
{
lean_object* v___x_2897_; 
lean_dec(v_i_2874_);
v___x_2897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2897_, 0, v_val_2875_);
return v___x_2897_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux___boxed(lean_object* v_s_2898_, lean_object* v_i_2899_, lean_object* v_val_2900_){
_start:
{
lean_object* v_res_2901_; 
v_res_2901_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(v_s_2898_, v_i_2899_, v_val_2900_);
lean_dec_ref(v_s_2898_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(lean_object* v_s_2902_, lean_object* v_i_2903_, lean_object* v_val_2904_){
_start:
{
uint8_t v___x_2905_; 
v___x_2905_ = lean_string_utf8_at_end(v_s_2902_, v_i_2903_);
if (v___x_2905_ == 0)
{
uint32_t v_c_2906_; uint32_t v___x_2913_; uint8_t v___x_2914_; 
v_c_2906_ = lean_string_utf8_get(v_s_2902_, v_i_2903_);
v___x_2913_ = 48;
v___x_2914_ = lean_uint32_dec_le(v___x_2913_, v_c_2906_);
if (v___x_2914_ == 0)
{
goto v___jp_2907_;
}
else
{
uint32_t v___x_2915_; uint8_t v___x_2916_; 
v___x_2915_ = 55;
v___x_2916_ = lean_uint32_dec_le(v_c_2906_, v___x_2915_);
if (v___x_2916_ == 0)
{
goto v___jp_2907_;
}
else
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; 
v___x_2917_ = lean_string_utf8_next(v_s_2902_, v_i_2903_);
lean_dec(v_i_2903_);
v___x_2918_ = lean_unsigned_to_nat(8u);
v___x_2919_ = lean_nat_mul(v___x_2918_, v_val_2904_);
lean_dec(v_val_2904_);
v___x_2920_ = lean_uint32_to_nat(v_c_2906_);
v___x_2921_ = lean_nat_add(v___x_2919_, v___x_2920_);
lean_dec(v___x_2920_);
lean_dec(v___x_2919_);
v___x_2922_ = lean_unsigned_to_nat(48u);
v___x_2923_ = lean_nat_sub(v___x_2921_, v___x_2922_);
lean_dec(v___x_2921_);
v_i_2903_ = v___x_2917_;
v_val_2904_ = v___x_2923_;
goto _start;
}
}
v___jp_2907_:
{
uint32_t v___x_2908_; uint8_t v___x_2909_; 
v___x_2908_ = 95;
v___x_2909_ = lean_uint32_dec_eq(v_c_2906_, v___x_2908_);
if (v___x_2909_ == 0)
{
lean_object* v___x_2910_; 
lean_dec(v_val_2904_);
lean_dec(v_i_2903_);
v___x_2910_ = lean_box(0);
return v___x_2910_;
}
else
{
lean_object* v___x_2911_; 
v___x_2911_ = lean_string_utf8_next(v_s_2902_, v_i_2903_);
lean_dec(v_i_2903_);
v_i_2903_ = v___x_2911_;
goto _start;
}
}
}
else
{
lean_object* v___x_2925_; 
lean_dec(v_i_2903_);
v___x_2925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2925_, 0, v_val_2904_);
return v___x_2925_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux___boxed(lean_object* v_s_2926_, lean_object* v_i_2927_, lean_object* v_val_2928_){
_start:
{
lean_object* v_res_2929_; 
v_res_2929_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(v_s_2926_, v_i_2927_, v_val_2928_);
lean_dec_ref(v_s_2926_);
return v_res_2929_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(lean_object* v_s_2930_, lean_object* v_i_2931_){
_start:
{
uint32_t v_c_2932_; lean_object* v_i_2933_; uint32_t v___x_2960_; uint8_t v___x_2961_; 
v_c_2932_ = lean_string_utf8_get(v_s_2930_, v_i_2931_);
v_i_2933_ = lean_string_utf8_next(v_s_2930_, v_i_2931_);
v___x_2960_ = 48;
v___x_2961_ = lean_uint32_dec_le(v___x_2960_, v_c_2932_);
if (v___x_2961_ == 0)
{
goto v___jp_2948_;
}
else
{
uint32_t v___x_2962_; uint8_t v___x_2963_; 
v___x_2962_ = 57;
v___x_2963_ = lean_uint32_dec_le(v_c_2932_, v___x_2962_);
if (v___x_2963_ == 0)
{
goto v___jp_2948_;
}
else
{
lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; 
v___x_2964_ = lean_uint32_to_nat(v_c_2932_);
v___x_2965_ = lean_unsigned_to_nat(48u);
v___x_2966_ = lean_nat_sub(v___x_2964_, v___x_2965_);
lean_dec(v___x_2964_);
v___x_2967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2967_, 0, v___x_2966_);
lean_ctor_set(v___x_2967_, 1, v_i_2933_);
v___x_2968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2968_, 0, v___x_2967_);
return v___x_2968_;
}
}
v___jp_2934_:
{
uint32_t v___x_2935_; uint8_t v___x_2936_; 
v___x_2935_ = 65;
v___x_2936_ = lean_uint32_dec_le(v___x_2935_, v_c_2932_);
if (v___x_2936_ == 0)
{
lean_object* v___x_2937_; 
lean_dec(v_i_2933_);
v___x_2937_ = lean_box(0);
return v___x_2937_;
}
else
{
uint32_t v___x_2938_; uint8_t v___x_2939_; 
v___x_2938_ = 70;
v___x_2939_ = lean_uint32_dec_le(v_c_2932_, v___x_2938_);
if (v___x_2939_ == 0)
{
lean_object* v___x_2940_; 
lean_dec(v_i_2933_);
v___x_2940_ = lean_box(0);
return v___x_2940_;
}
else
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2941_ = lean_unsigned_to_nat(10u);
v___x_2942_ = lean_uint32_to_nat(v_c_2932_);
v___x_2943_ = lean_nat_add(v___x_2941_, v___x_2942_);
lean_dec(v___x_2942_);
v___x_2944_ = lean_unsigned_to_nat(65u);
v___x_2945_ = lean_nat_sub(v___x_2943_, v___x_2944_);
lean_dec(v___x_2943_);
v___x_2946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2945_);
lean_ctor_set(v___x_2946_, 1, v_i_2933_);
v___x_2947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2946_);
return v___x_2947_;
}
}
}
v___jp_2948_:
{
uint32_t v___x_2949_; uint8_t v___x_2950_; 
v___x_2949_ = 97;
v___x_2950_ = lean_uint32_dec_le(v___x_2949_, v_c_2932_);
if (v___x_2950_ == 0)
{
goto v___jp_2934_;
}
else
{
uint32_t v___x_2951_; uint8_t v___x_2952_; 
v___x_2951_ = 102;
v___x_2952_ = lean_uint32_dec_le(v_c_2932_, v___x_2951_);
if (v___x_2952_ == 0)
{
goto v___jp_2934_;
}
else
{
lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; 
v___x_2953_ = lean_unsigned_to_nat(10u);
v___x_2954_ = lean_uint32_to_nat(v_c_2932_);
v___x_2955_ = lean_nat_add(v___x_2953_, v___x_2954_);
lean_dec(v___x_2954_);
v___x_2956_ = lean_unsigned_to_nat(97u);
v___x_2957_ = lean_nat_sub(v___x_2955_, v___x_2956_);
lean_dec(v___x_2955_);
v___x_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2957_);
lean_ctor_set(v___x_2958_, 1, v_i_2933_);
v___x_2959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2958_);
return v___x_2959_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit___boxed(lean_object* v_s_2969_, lean_object* v_i_2970_){
_start:
{
lean_object* v_res_2971_; 
v_res_2971_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_2969_, v_i_2970_);
lean_dec(v_i_2970_);
lean_dec_ref(v_s_2969_);
return v_res_2971_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(lean_object* v_s_2972_, lean_object* v_i_2973_, lean_object* v_val_2974_){
_start:
{
uint8_t v___x_2975_; 
v___x_2975_ = lean_string_utf8_at_end(v_s_2972_, v_i_2973_);
if (v___x_2975_ == 0)
{
lean_object* v___x_2976_; 
v___x_2976_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_2972_, v_i_2973_);
if (lean_obj_tag(v___x_2976_) == 0)
{
uint32_t v___x_2977_; uint32_t v___x_2978_; uint8_t v___x_2979_; 
v___x_2977_ = lean_string_utf8_get(v_s_2972_, v_i_2973_);
v___x_2978_ = 95;
v___x_2979_ = lean_uint32_dec_eq(v___x_2977_, v___x_2978_);
if (v___x_2979_ == 0)
{
lean_object* v___x_2980_; 
lean_dec(v_val_2974_);
lean_dec(v_i_2973_);
v___x_2980_ = lean_box(0);
return v___x_2980_;
}
else
{
lean_object* v___x_2981_; 
v___x_2981_ = lean_string_utf8_next(v_s_2972_, v_i_2973_);
lean_dec(v_i_2973_);
v_i_2973_ = v___x_2981_;
goto _start;
}
}
else
{
lean_object* v_val_2983_; lean_object* v_fst_2984_; lean_object* v_snd_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; 
lean_dec(v_i_2973_);
v_val_2983_ = lean_ctor_get(v___x_2976_, 0);
lean_inc(v_val_2983_);
lean_dec_ref_known(v___x_2976_, 1);
v_fst_2984_ = lean_ctor_get(v_val_2983_, 0);
lean_inc(v_fst_2984_);
v_snd_2985_ = lean_ctor_get(v_val_2983_, 1);
lean_inc(v_snd_2985_);
lean_dec(v_val_2983_);
v___x_2986_ = lean_unsigned_to_nat(16u);
v___x_2987_ = lean_nat_mul(v___x_2986_, v_val_2974_);
lean_dec(v_val_2974_);
v___x_2988_ = lean_nat_add(v___x_2987_, v_fst_2984_);
lean_dec(v_fst_2984_);
lean_dec(v___x_2987_);
v_i_2973_ = v_snd_2985_;
v_val_2974_ = v___x_2988_;
goto _start;
}
}
else
{
lean_object* v___x_2990_; 
lean_dec(v_i_2973_);
v___x_2990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2990_, 0, v_val_2974_);
return v___x_2990_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux___boxed(lean_object* v_s_2991_, lean_object* v_i_2992_, lean_object* v_val_2993_){
_start:
{
lean_object* v_res_2994_; 
v_res_2994_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_s_2991_, v_i_2992_, v_val_2993_);
lean_dec_ref(v_s_2991_);
return v_res_2994_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLit___boxed(lean_object* v_s_2996_){
_start:
{
lean_object* v_res_2997_; 
v_res_2997_ = lean_decode_decimal_lit(v_s_2996_);
return v_res_2997_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(lean_object* v_s_2998_, lean_object* v_i_2999_, lean_object* v_val_3000_){
_start:
{
uint32_t v___y_3002_; lean_object* v___x_3024_; uint8_t v___x_3025_; 
v___x_3024_ = lean_unsigned_to_nat(0u);
v___x_3025_ = lean_nat_dec_eq(v_i_2999_, v___x_3024_);
if (v___x_3025_ == 0)
{
goto v___jp_3008_;
}
else
{
uint8_t v___x_3026_; 
v___x_3026_ = lean_nat_dec_eq(v_val_3000_, v___x_3024_);
if (v___x_3026_ == 0)
{
goto v___jp_3008_;
}
else
{
lean_object* v___x_3027_; 
lean_dec(v_val_3000_);
lean_dec(v_i_2999_);
v___x_3027_ = lean_decode_decimal_lit(v_s_2998_);
return v___x_3027_;
}
}
v___jp_3001_:
{
uint32_t v___x_3003_; uint8_t v___x_3004_; 
v___x_3003_ = 95;
v___x_3004_ = lean_uint32_dec_eq(v___y_3002_, v___x_3003_);
if (v___x_3004_ == 0)
{
lean_object* v___x_3005_; 
lean_dec(v_val_3000_);
lean_dec(v_i_2999_);
lean_dec_ref(v_s_2998_);
v___x_3005_ = lean_box(0);
return v___x_3005_;
}
else
{
lean_object* v___x_3006_; 
v___x_3006_ = lean_string_utf8_next(v_s_2998_, v_i_2999_);
lean_dec(v_i_2999_);
v_i_2999_ = v___x_3006_;
goto _start;
}
}
v___jp_3008_:
{
uint8_t v___x_3009_; 
v___x_3009_ = lean_string_utf8_at_end(v_s_2998_, v_i_2999_);
if (v___x_3009_ == 0)
{
uint32_t v_c_3010_; uint32_t v___x_3011_; uint8_t v___x_3012_; 
v_c_3010_ = lean_string_utf8_get(v_s_2998_, v_i_2999_);
v___x_3011_ = 48;
v___x_3012_ = lean_uint32_dec_le(v___x_3011_, v_c_3010_);
if (v___x_3012_ == 0)
{
v___y_3002_ = v_c_3010_;
goto v___jp_3001_;
}
else
{
uint32_t v___x_3013_; uint8_t v___x_3014_; 
v___x_3013_ = 57;
v___x_3014_ = lean_uint32_dec_le(v_c_3010_, v___x_3013_);
if (v___x_3014_ == 0)
{
v___y_3002_ = v_c_3010_;
goto v___jp_3001_;
}
else
{
lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; 
v___x_3015_ = lean_string_utf8_next(v_s_2998_, v_i_2999_);
lean_dec(v_i_2999_);
v___x_3016_ = lean_unsigned_to_nat(10u);
v___x_3017_ = lean_nat_mul(v___x_3016_, v_val_3000_);
lean_dec(v_val_3000_);
v___x_3018_ = lean_uint32_to_nat(v_c_3010_);
v___x_3019_ = lean_nat_add(v___x_3017_, v___x_3018_);
lean_dec(v___x_3018_);
lean_dec(v___x_3017_);
v___x_3020_ = lean_unsigned_to_nat(48u);
v___x_3021_ = lean_nat_sub(v___x_3019_, v___x_3020_);
lean_dec(v___x_3019_);
v_i_2999_ = v___x_3015_;
v_val_3000_ = v___x_3021_;
goto _start;
}
}
}
else
{
lean_object* v___x_3023_; 
lean_dec(v_i_2999_);
lean_dec_ref(v_s_2998_);
v___x_3023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3023_, 0, v_val_3000_);
return v___x_3023_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNatLitVal_x3f(lean_object* v_s_3030_){
_start:
{
lean_object* v_len_3031_; lean_object* v___x_3032_; uint8_t v___x_3042_; 
v_len_3031_ = lean_string_length(v_s_3030_);
v___x_3032_ = lean_unsigned_to_nat(0u);
v___x_3042_ = lean_nat_dec_eq(v_len_3031_, v___x_3032_);
if (v___x_3042_ == 0)
{
uint32_t v_c_3043_; uint32_t v___x_3044_; uint8_t v___x_3045_; 
v_c_3043_ = lean_string_utf8_get(v_s_3030_, v___x_3032_);
v___x_3044_ = 48;
v___x_3045_ = lean_uint32_dec_eq(v_c_3043_, v___x_3044_);
if (v___x_3045_ == 0)
{
uint8_t v___x_3046_; 
lean_dec(v_len_3031_);
v___x_3046_ = lean_uint32_dec_le(v___x_3044_, v_c_3043_);
if (v___x_3046_ == 0)
{
lean_object* v___x_3047_; 
lean_dec_ref(v_s_3030_);
v___x_3047_ = lean_box(0);
return v___x_3047_;
}
else
{
uint32_t v___x_3048_; uint8_t v___x_3049_; 
v___x_3048_ = 57;
v___x_3049_ = lean_uint32_dec_le(v_c_3043_, v___x_3048_);
if (v___x_3049_ == 0)
{
lean_object* v___x_3050_; 
lean_dec_ref(v_s_3030_);
v___x_3050_ = lean_box(0);
return v___x_3050_;
}
else
{
lean_object* v___x_3051_; 
v___x_3051_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_3030_, v___x_3032_, v___x_3032_);
return v___x_3051_;
}
}
}
else
{
lean_object* v___x_3052_; uint8_t v___x_3053_; 
v___x_3052_ = lean_unsigned_to_nat(1u);
v___x_3053_ = lean_nat_dec_eq(v_len_3031_, v___x_3052_);
lean_dec(v_len_3031_);
if (v___x_3053_ == 0)
{
uint32_t v_c_3054_; uint32_t v___x_3055_; uint8_t v___x_3056_; 
v_c_3054_ = lean_string_utf8_get(v_s_3030_, v___x_3052_);
v___x_3055_ = 120;
v___x_3056_ = lean_uint32_dec_eq(v_c_3054_, v___x_3055_);
if (v___x_3056_ == 0)
{
uint32_t v___x_3057_; uint8_t v___x_3058_; 
v___x_3057_ = 88;
v___x_3058_ = lean_uint32_dec_eq(v_c_3054_, v___x_3057_);
if (v___x_3058_ == 0)
{
uint32_t v___x_3059_; uint8_t v___x_3060_; 
v___x_3059_ = 98;
v___x_3060_ = lean_uint32_dec_eq(v_c_3054_, v___x_3059_);
if (v___x_3060_ == 0)
{
uint32_t v___x_3061_; uint8_t v___x_3062_; 
v___x_3061_ = 66;
v___x_3062_ = lean_uint32_dec_eq(v_c_3054_, v___x_3061_);
if (v___x_3062_ == 0)
{
uint32_t v___x_3063_; uint8_t v___x_3064_; 
v___x_3063_ = 111;
v___x_3064_ = lean_uint32_dec_eq(v_c_3054_, v___x_3063_);
if (v___x_3064_ == 0)
{
uint32_t v___x_3065_; uint8_t v___x_3066_; 
v___x_3065_ = 79;
v___x_3066_ = lean_uint32_dec_eq(v_c_3054_, v___x_3065_);
if (v___x_3066_ == 0)
{
uint8_t v___x_3067_; 
v___x_3067_ = lean_uint32_dec_le(v___x_3044_, v_c_3054_);
if (v___x_3067_ == 0)
{
lean_object* v___x_3068_; 
lean_dec_ref(v_s_3030_);
v___x_3068_ = lean_box(0);
return v___x_3068_;
}
else
{
uint32_t v___x_3069_; uint8_t v___x_3070_; 
v___x_3069_ = 57;
v___x_3070_ = lean_uint32_dec_le(v_c_3054_, v___x_3069_);
if (v___x_3070_ == 0)
{
lean_object* v___x_3071_; 
lean_dec_ref(v_s_3030_);
v___x_3071_ = lean_box(0);
return v___x_3071_;
}
else
{
lean_object* v___x_3072_; 
v___x_3072_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_3030_, v___x_3032_, v___x_3032_);
return v___x_3072_;
}
}
}
else
{
goto v___jp_3033_;
}
}
else
{
goto v___jp_3033_;
}
}
else
{
goto v___jp_3036_;
}
}
else
{
goto v___jp_3036_;
}
}
else
{
goto v___jp_3039_;
}
}
else
{
goto v___jp_3039_;
}
}
else
{
lean_object* v___x_3073_; 
lean_dec_ref(v_s_3030_);
v___x_3073_ = ((lean_object*)(l_Lean_Syntax_decodeNatLitVal_x3f___closed__0));
return v___x_3073_;
}
}
}
else
{
lean_object* v___x_3074_; 
lean_dec(v_len_3031_);
lean_dec_ref(v_s_3030_);
v___x_3074_ = lean_box(0);
return v___x_3074_;
}
v___jp_3033_:
{
lean_object* v___x_3034_; lean_object* v___x_3035_; 
v___x_3034_ = lean_unsigned_to_nat(2u);
v___x_3035_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(v_s_3030_, v___x_3034_, v___x_3032_);
lean_dec_ref(v_s_3030_);
return v___x_3035_;
}
v___jp_3036_:
{
lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3037_ = lean_unsigned_to_nat(2u);
v___x_3038_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(v_s_3030_, v___x_3037_, v___x_3032_);
lean_dec_ref(v_s_3030_);
return v___x_3038_;
}
v___jp_3039_:
{
lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3040_ = lean_unsigned_to_nat(2u);
v___x_3041_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_s_3030_, v___x_3040_, v___x_3032_);
lean_dec_ref(v_s_3030_);
return v___x_3041_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f(lean_object* v_litKind_3075_, lean_object* v_stx_3076_){
_start:
{
if (lean_obj_tag(v_stx_3076_) == 1)
{
lean_object* v_kind_3077_; lean_object* v_args_3078_; uint8_t v___x_3079_; 
v_kind_3077_ = lean_ctor_get(v_stx_3076_, 1);
v_args_3078_ = lean_ctor_get(v_stx_3076_, 2);
v___x_3079_ = lean_name_eq(v_kind_3077_, v_litKind_3075_);
if (v___x_3079_ == 0)
{
lean_object* v___x_3080_; 
v___x_3080_ = lean_box(0);
return v___x_3080_;
}
else
{
lean_object* v___x_3081_; lean_object* v___x_3082_; uint8_t v___x_3083_; 
v___x_3081_ = lean_array_get_size(v_args_3078_);
v___x_3082_ = lean_unsigned_to_nat(1u);
v___x_3083_ = lean_nat_dec_eq(v___x_3081_, v___x_3082_);
if (v___x_3083_ == 0)
{
lean_object* v___x_3084_; 
v___x_3084_ = lean_box(0);
return v___x_3084_;
}
else
{
lean_object* v___x_3085_; lean_object* v___x_3086_; 
v___x_3085_ = lean_unsigned_to_nat(0u);
v___x_3086_ = lean_array_fget_borrowed(v_args_3078_, v___x_3085_);
if (lean_obj_tag(v___x_3086_) == 2)
{
lean_object* v_val_3087_; lean_object* v___x_3088_; 
v_val_3087_ = lean_ctor_get(v___x_3086_, 1);
lean_inc_ref(v_val_3087_);
v___x_3088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3088_, 0, v_val_3087_);
return v___x_3088_;
}
else
{
lean_object* v___x_3089_; 
v___x_3089_ = lean_box(0);
return v___x_3089_;
}
}
}
}
else
{
lean_object* v___x_3090_; 
v___x_3090_ = lean_box(0);
return v___x_3090_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f___boxed(lean_object* v_litKind_3091_, lean_object* v_stx_3092_){
_start:
{
lean_object* v_res_3093_; 
v_res_3093_ = l_Lean_Syntax_isLit_x3f(v_litKind_3091_, v_stx_3092_);
lean_dec(v_stx_3092_);
lean_dec(v_litKind_3091_);
return v_res_3093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(lean_object* v_litKind_3094_, lean_object* v_stx_3095_){
_start:
{
lean_object* v___x_3096_; 
v___x_3096_ = l_Lean_Syntax_isLit_x3f(v_litKind_3094_, v_stx_3095_);
if (lean_obj_tag(v___x_3096_) == 1)
{
lean_object* v_val_3097_; lean_object* v___x_3098_; 
v_val_3097_ = lean_ctor_get(v___x_3096_, 0);
lean_inc(v_val_3097_);
lean_dec_ref_known(v___x_3096_, 1);
v___x_3098_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_val_3097_);
return v___x_3098_;
}
else
{
lean_object* v___x_3099_; 
lean_dec(v___x_3096_);
v___x_3099_ = lean_box(0);
return v___x_3099_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux___boxed(lean_object* v_litKind_3100_, lean_object* v_stx_3101_){
_start:
{
lean_object* v_res_3102_; 
v_res_3102_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v_litKind_3100_, v_stx_3101_);
lean_dec(v_stx_3101_);
lean_dec(v_litKind_3100_);
return v_res_3102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object* v_s_3103_){
_start:
{
lean_object* v___x_3104_; lean_object* v___x_3105_; 
v___x_3104_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_3105_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v___x_3104_, v_s_3103_);
return v___x_3105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f___boxed(lean_object* v_s_3106_){
_start:
{
lean_object* v_res_3107_; 
v_res_3107_ = l_Lean_Syntax_isNatLit_x3f(v_s_3106_);
lean_dec(v_s_3106_);
return v_res_3107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f(lean_object* v_s_3111_){
_start:
{
lean_object* v___x_3112_; lean_object* v___x_3113_; 
v___x_3112_ = ((lean_object*)(l_Lean_Syntax_isFieldIdx_x3f___closed__1));
v___x_3113_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v___x_3112_, v_s_3111_);
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f___boxed(lean_object* v_s_3114_){
_start:
{
lean_object* v_res_3115_; 
v_res_3115_ = l_Lean_Syntax_isFieldIdx_x3f(v_s_3114_);
lean_dec(v_s_3114_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(lean_object* v_s_3116_, lean_object* v_i_3117_, lean_object* v_val_3118_, lean_object* v_e_3119_, uint8_t v_sign_3120_, lean_object* v_exp_3121_){
_start:
{
uint8_t v___x_3122_; 
v___x_3122_ = lean_string_utf8_at_end(v_s_3116_, v_i_3117_);
if (v___x_3122_ == 0)
{
uint32_t v_c_3123_; uint32_t v___x_3130_; uint8_t v___x_3131_; 
v_c_3123_ = lean_string_utf8_get(v_s_3116_, v_i_3117_);
v___x_3130_ = 48;
v___x_3131_ = lean_uint32_dec_le(v___x_3130_, v_c_3123_);
if (v___x_3131_ == 0)
{
goto v___jp_3124_;
}
else
{
uint32_t v___x_3132_; uint8_t v___x_3133_; 
v___x_3132_ = 57;
v___x_3133_ = lean_uint32_dec_le(v_c_3123_, v___x_3132_);
if (v___x_3133_ == 0)
{
goto v___jp_3124_;
}
else
{
lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; 
v___x_3134_ = lean_string_utf8_next(v_s_3116_, v_i_3117_);
lean_dec(v_i_3117_);
v___x_3135_ = lean_unsigned_to_nat(10u);
v___x_3136_ = lean_nat_mul(v___x_3135_, v_exp_3121_);
lean_dec(v_exp_3121_);
v___x_3137_ = lean_uint32_to_nat(v_c_3123_);
v___x_3138_ = lean_nat_add(v___x_3136_, v___x_3137_);
lean_dec(v___x_3137_);
lean_dec(v___x_3136_);
v___x_3139_ = lean_unsigned_to_nat(48u);
v___x_3140_ = lean_nat_sub(v___x_3138_, v___x_3139_);
lean_dec(v___x_3138_);
v_i_3117_ = v___x_3134_;
v_exp_3121_ = v___x_3140_;
goto _start;
}
}
v___jp_3124_:
{
uint32_t v___x_3125_; uint8_t v___x_3126_; 
v___x_3125_ = 95;
v___x_3126_ = lean_uint32_dec_eq(v_c_3123_, v___x_3125_);
if (v___x_3126_ == 0)
{
lean_object* v___x_3127_; 
lean_dec(v_exp_3121_);
lean_dec(v_val_3118_);
lean_dec(v_i_3117_);
v___x_3127_ = lean_box(0);
return v___x_3127_;
}
else
{
lean_object* v___x_3128_; 
v___x_3128_ = lean_string_utf8_next(v_s_3116_, v_i_3117_);
lean_dec(v_i_3117_);
v_i_3117_ = v___x_3128_;
goto _start;
}
}
}
else
{
lean_dec(v_i_3117_);
if (v_sign_3120_ == 0)
{
uint8_t v___x_3142_; 
v___x_3142_ = lean_nat_dec_le(v_e_3119_, v_exp_3121_);
if (v___x_3142_ == 0)
{
lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; 
v___x_3143_ = lean_nat_sub(v_e_3119_, v_exp_3121_);
lean_dec(v_exp_3121_);
v___x_3144_ = lean_box(v___x_3122_);
v___x_3145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3145_, 0, v___x_3144_);
lean_ctor_set(v___x_3145_, 1, v___x_3143_);
v___x_3146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3146_, 0, v_val_3118_);
lean_ctor_set(v___x_3146_, 1, v___x_3145_);
v___x_3147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3147_, 0, v___x_3146_);
return v___x_3147_;
}
else
{
lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; 
v___x_3148_ = lean_nat_sub(v_exp_3121_, v_e_3119_);
lean_dec(v_exp_3121_);
v___x_3149_ = lean_box(v_sign_3120_);
v___x_3150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3150_, 0, v___x_3149_);
lean_ctor_set(v___x_3150_, 1, v___x_3148_);
v___x_3151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3151_, 0, v_val_3118_);
lean_ctor_set(v___x_3151_, 1, v___x_3150_);
v___x_3152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3152_, 0, v___x_3151_);
return v___x_3152_;
}
}
else
{
lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3153_ = lean_nat_add(v_exp_3121_, v_e_3119_);
lean_dec(v_exp_3121_);
v___x_3154_ = lean_box(v_sign_3120_);
v___x_3155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3155_, 0, v___x_3154_);
lean_ctor_set(v___x_3155_, 1, v___x_3153_);
v___x_3156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3156_, 0, v_val_3118_);
lean_ctor_set(v___x_3156_, 1, v___x_3155_);
v___x_3157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3156_);
return v___x_3157_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp___boxed(lean_object* v_s_3158_, lean_object* v_i_3159_, lean_object* v_val_3160_, lean_object* v_e_3161_, lean_object* v_sign_3162_, lean_object* v_exp_3163_){
_start:
{
uint8_t v_sign_boxed_3164_; lean_object* v_res_3165_; 
v_sign_boxed_3164_ = lean_unbox(v_sign_3162_);
v_res_3165_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3158_, v_i_3159_, v_val_3160_, v_e_3161_, v_sign_boxed_3164_, v_exp_3163_);
lean_dec(v_e_3161_);
lean_dec_ref(v_s_3158_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(lean_object* v_s_3166_, lean_object* v_i_3167_, lean_object* v_val_3168_, lean_object* v_e_3169_){
_start:
{
uint8_t v___x_3170_; 
v___x_3170_ = lean_string_utf8_at_end(v_s_3166_, v_i_3167_);
if (v___x_3170_ == 0)
{
uint32_t v_c_3171_; uint32_t v___x_3172_; uint8_t v___x_3173_; 
v_c_3171_ = lean_string_utf8_get(v_s_3166_, v_i_3167_);
v___x_3172_ = 45;
v___x_3173_ = lean_uint32_dec_eq(v_c_3171_, v___x_3172_);
if (v___x_3173_ == 0)
{
uint32_t v___x_3174_; uint8_t v___x_3175_; 
v___x_3174_ = 43;
v___x_3175_ = lean_uint32_dec_eq(v_c_3171_, v___x_3174_);
if (v___x_3175_ == 0)
{
lean_object* v___x_3176_; lean_object* v___x_3177_; 
v___x_3176_ = lean_unsigned_to_nat(0u);
v___x_3177_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3166_, v_i_3167_, v_val_3168_, v_e_3169_, v___x_3175_, v___x_3176_);
return v___x_3177_;
}
else
{
lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; 
v___x_3178_ = lean_string_utf8_next(v_s_3166_, v_i_3167_);
lean_dec(v_i_3167_);
v___x_3179_ = lean_unsigned_to_nat(0u);
v___x_3180_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3166_, v___x_3178_, v_val_3168_, v_e_3169_, v___x_3173_, v___x_3179_);
return v___x_3180_;
}
}
else
{
lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; 
v___x_3181_ = lean_string_utf8_next(v_s_3166_, v_i_3167_);
lean_dec(v_i_3167_);
v___x_3182_ = lean_unsigned_to_nat(0u);
v___x_3183_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3166_, v___x_3181_, v_val_3168_, v_e_3169_, v___x_3173_, v___x_3182_);
return v___x_3183_;
}
}
else
{
lean_object* v___x_3184_; 
lean_dec(v_val_3168_);
lean_dec(v_i_3167_);
v___x_3184_ = lean_box(0);
return v___x_3184_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp___boxed(lean_object* v_s_3185_, lean_object* v_i_3186_, lean_object* v_val_3187_, lean_object* v_e_3188_){
_start:
{
lean_object* v_res_3189_; 
v_res_3189_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3185_, v_i_3186_, v_val_3187_, v_e_3188_);
lean_dec(v_e_3188_);
lean_dec_ref(v_s_3185_);
return v_res_3189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(lean_object* v_s_3190_, lean_object* v_i_3191_, lean_object* v_val_3192_, lean_object* v_e_3193_){
_start:
{
uint8_t v___x_3197_; 
v___x_3197_ = lean_string_utf8_at_end(v_s_3190_, v_i_3191_);
if (v___x_3197_ == 0)
{
uint32_t v_c_3198_; uint32_t v___x_3209_; uint8_t v___x_3210_; 
v_c_3198_ = lean_string_utf8_get(v_s_3190_, v_i_3191_);
v___x_3209_ = 48;
v___x_3210_ = lean_uint32_dec_le(v___x_3209_, v_c_3198_);
if (v___x_3210_ == 0)
{
goto v___jp_3199_;
}
else
{
uint32_t v___x_3211_; uint8_t v___x_3212_; 
v___x_3211_ = 57;
v___x_3212_ = lean_uint32_dec_le(v_c_3198_, v___x_3211_);
if (v___x_3212_ == 0)
{
goto v___jp_3199_;
}
else
{
lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3213_ = lean_string_utf8_next(v_s_3190_, v_i_3191_);
lean_dec(v_i_3191_);
v___x_3214_ = lean_unsigned_to_nat(10u);
v___x_3215_ = lean_nat_mul(v___x_3214_, v_val_3192_);
lean_dec(v_val_3192_);
v___x_3216_ = lean_uint32_to_nat(v_c_3198_);
v___x_3217_ = lean_nat_add(v___x_3215_, v___x_3216_);
lean_dec(v___x_3216_);
lean_dec(v___x_3215_);
v___x_3218_ = lean_unsigned_to_nat(48u);
v___x_3219_ = lean_nat_sub(v___x_3217_, v___x_3218_);
lean_dec(v___x_3217_);
v___x_3220_ = lean_unsigned_to_nat(1u);
v___x_3221_ = lean_nat_add(v_e_3193_, v___x_3220_);
lean_dec(v_e_3193_);
v_i_3191_ = v___x_3213_;
v_val_3192_ = v___x_3219_;
v_e_3193_ = v___x_3221_;
goto _start;
}
}
v___jp_3199_:
{
uint32_t v___x_3200_; uint8_t v___x_3201_; 
v___x_3200_ = 95;
v___x_3201_ = lean_uint32_dec_eq(v_c_3198_, v___x_3200_);
if (v___x_3201_ == 0)
{
uint32_t v___x_3202_; uint8_t v___x_3203_; 
v___x_3202_ = 101;
v___x_3203_ = lean_uint32_dec_eq(v_c_3198_, v___x_3202_);
if (v___x_3203_ == 0)
{
uint32_t v___x_3204_; uint8_t v___x_3205_; 
v___x_3204_ = 69;
v___x_3205_ = lean_uint32_dec_eq(v_c_3198_, v___x_3204_);
if (v___x_3205_ == 0)
{
lean_object* v___x_3206_; 
lean_dec(v_e_3193_);
lean_dec(v_val_3192_);
lean_dec(v_i_3191_);
v___x_3206_ = lean_box(0);
return v___x_3206_;
}
else
{
goto v___jp_3194_;
}
}
else
{
goto v___jp_3194_;
}
}
else
{
lean_object* v___x_3207_; 
v___x_3207_ = lean_string_utf8_next(v_s_3190_, v_i_3191_);
lean_dec(v_i_3191_);
v_i_3191_ = v___x_3207_;
goto _start;
}
}
}
else
{
lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; 
lean_dec(v_i_3191_);
v___x_3223_ = lean_box(v___x_3197_);
v___x_3224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3224_, 0, v___x_3223_);
lean_ctor_set(v___x_3224_, 1, v_e_3193_);
v___x_3225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3225_, 0, v_val_3192_);
lean_ctor_set(v___x_3225_, 1, v___x_3224_);
v___x_3226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3226_, 0, v___x_3225_);
return v___x_3226_;
}
v___jp_3194_:
{
lean_object* v___x_3195_; lean_object* v___x_3196_; 
v___x_3195_ = lean_string_utf8_next(v_s_3190_, v_i_3191_);
lean_dec(v_i_3191_);
v___x_3196_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3190_, v___x_3195_, v_val_3192_, v_e_3193_);
lean_dec(v_e_3193_);
return v___x_3196_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot___boxed(lean_object* v_s_3227_, lean_object* v_i_3228_, lean_object* v_val_3229_, lean_object* v_e_3230_){
_start:
{
lean_object* v_res_3231_; 
v_res_3231_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(v_s_3227_, v_i_3228_, v_val_3229_, v_e_3230_);
lean_dec_ref(v_s_3227_);
return v_res_3231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(lean_object* v_s_3232_, lean_object* v_i_3233_, lean_object* v_val_3234_){
_start:
{
uint8_t v___x_3239_; 
v___x_3239_ = lean_string_utf8_at_end(v_s_3232_, v_i_3233_);
if (v___x_3239_ == 0)
{
uint32_t v_c_3240_; uint32_t v___x_3256_; uint8_t v___x_3257_; 
v_c_3240_ = lean_string_utf8_get(v_s_3232_, v_i_3233_);
v___x_3256_ = 48;
v___x_3257_ = lean_uint32_dec_le(v___x_3256_, v_c_3240_);
if (v___x_3257_ == 0)
{
goto v___jp_3241_;
}
else
{
uint32_t v___x_3258_; uint8_t v___x_3259_; 
v___x_3258_ = 57;
v___x_3259_ = lean_uint32_dec_le(v_c_3240_, v___x_3258_);
if (v___x_3259_ == 0)
{
goto v___jp_3241_;
}
else
{
lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; 
v___x_3260_ = lean_string_utf8_next(v_s_3232_, v_i_3233_);
lean_dec(v_i_3233_);
v___x_3261_ = lean_unsigned_to_nat(10u);
v___x_3262_ = lean_nat_mul(v___x_3261_, v_val_3234_);
lean_dec(v_val_3234_);
v___x_3263_ = lean_uint32_to_nat(v_c_3240_);
v___x_3264_ = lean_nat_add(v___x_3262_, v___x_3263_);
lean_dec(v___x_3263_);
lean_dec(v___x_3262_);
v___x_3265_ = lean_unsigned_to_nat(48u);
v___x_3266_ = lean_nat_sub(v___x_3264_, v___x_3265_);
lean_dec(v___x_3264_);
v_i_3233_ = v___x_3260_;
v_val_3234_ = v___x_3266_;
goto _start;
}
}
v___jp_3241_:
{
uint32_t v___x_3242_; uint8_t v___x_3243_; 
v___x_3242_ = 95;
v___x_3243_ = lean_uint32_dec_eq(v_c_3240_, v___x_3242_);
if (v___x_3243_ == 0)
{
uint32_t v___x_3244_; uint8_t v___x_3245_; 
v___x_3244_ = 46;
v___x_3245_ = lean_uint32_dec_eq(v_c_3240_, v___x_3244_);
if (v___x_3245_ == 0)
{
uint32_t v___x_3246_; uint8_t v___x_3247_; 
v___x_3246_ = 101;
v___x_3247_ = lean_uint32_dec_eq(v_c_3240_, v___x_3246_);
if (v___x_3247_ == 0)
{
uint32_t v___x_3248_; uint8_t v___x_3249_; 
v___x_3248_ = 69;
v___x_3249_ = lean_uint32_dec_eq(v_c_3240_, v___x_3248_);
if (v___x_3249_ == 0)
{
lean_object* v___x_3250_; 
lean_dec(v_val_3234_);
lean_dec(v_i_3233_);
v___x_3250_ = lean_box(0);
return v___x_3250_;
}
else
{
goto v___jp_3235_;
}
}
else
{
goto v___jp_3235_;
}
}
else
{
lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; 
v___x_3251_ = lean_string_utf8_next(v_s_3232_, v_i_3233_);
lean_dec(v_i_3233_);
v___x_3252_ = lean_unsigned_to_nat(0u);
v___x_3253_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(v_s_3232_, v___x_3251_, v_val_3234_, v___x_3252_);
return v___x_3253_;
}
}
else
{
lean_object* v___x_3254_; 
v___x_3254_ = lean_string_utf8_next(v_s_3232_, v_i_3233_);
lean_dec(v_i_3233_);
v_i_3233_ = v___x_3254_;
goto _start;
}
}
}
else
{
lean_object* v___x_3268_; 
lean_dec(v_val_3234_);
lean_dec(v_i_3233_);
v___x_3268_ = lean_box(0);
return v___x_3268_;
}
v___jp_3235_:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; 
v___x_3236_ = lean_string_utf8_next(v_s_3232_, v_i_3233_);
lean_dec(v_i_3233_);
v___x_3237_ = lean_unsigned_to_nat(0u);
v___x_3238_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3232_, v___x_3236_, v_val_3234_, v___x_3237_);
return v___x_3238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode___boxed(lean_object* v_s_3269_, lean_object* v_i_3270_, lean_object* v_val_3271_){
_start:
{
lean_object* v_res_3272_; 
v_res_3272_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(v_s_3269_, v_i_3270_, v_val_3271_);
lean_dec_ref(v_s_3269_);
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f(lean_object* v_s_3273_){
_start:
{
lean_object* v_len_3274_; lean_object* v___x_3275_; uint8_t v___x_3276_; 
v_len_3274_ = lean_string_length(v_s_3273_);
v___x_3275_ = lean_unsigned_to_nat(0u);
v___x_3276_ = lean_nat_dec_eq(v_len_3274_, v___x_3275_);
lean_dec(v_len_3274_);
if (v___x_3276_ == 0)
{
uint32_t v_c_3277_; uint32_t v___x_3278_; uint8_t v___x_3279_; 
v_c_3277_ = lean_string_utf8_get(v_s_3273_, v___x_3275_);
v___x_3278_ = 48;
v___x_3279_ = lean_uint32_dec_le(v___x_3278_, v_c_3277_);
if (v___x_3279_ == 0)
{
lean_object* v___x_3280_; 
v___x_3280_ = lean_box(0);
return v___x_3280_;
}
else
{
uint32_t v___x_3281_; uint8_t v___x_3282_; 
v___x_3281_ = 57;
v___x_3282_ = lean_uint32_dec_le(v_c_3277_, v___x_3281_);
if (v___x_3282_ == 0)
{
lean_object* v___x_3283_; 
v___x_3283_ = lean_box(0);
return v___x_3283_;
}
else
{
lean_object* v___x_3284_; 
v___x_3284_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(v_s_3273_, v___x_3275_, v___x_3275_);
return v___x_3284_;
}
}
}
else
{
lean_object* v___x_3285_; 
v___x_3285_ = lean_box(0);
return v___x_3285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f___boxed(lean_object* v_s_3286_){
_start:
{
lean_object* v_res_3287_; 
v_res_3287_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v_s_3286_);
lean_dec_ref(v_s_3286_);
return v_res_3287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f(lean_object* v_stx_3288_){
_start:
{
lean_object* v___x_3289_; lean_object* v___x_3290_; 
v___x_3289_ = ((lean_object*)(l_Lean_Syntax_mkScientificLit___closed__1));
v___x_3290_ = l_Lean_Syntax_isLit_x3f(v___x_3289_, v_stx_3288_);
if (lean_obj_tag(v___x_3290_) == 1)
{
lean_object* v_val_3291_; lean_object* v___x_3292_; 
v_val_3291_ = lean_ctor_get(v___x_3290_, 0);
lean_inc(v_val_3291_);
lean_dec_ref_known(v___x_3290_, 1);
v___x_3292_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v_val_3291_);
lean_dec(v_val_3291_);
return v___x_3292_;
}
else
{
lean_object* v___x_3293_; 
lean_dec(v___x_3290_);
v___x_3293_ = lean_box(0);
return v___x_3293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f___boxed(lean_object* v_stx_3294_){
_start:
{
lean_object* v_res_3295_; 
v_res_3295_ = l_Lean_Syntax_isScientificLit_x3f(v_stx_3294_);
lean_dec(v_stx_3294_);
return v_res_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isIdOrAtom_x3f(lean_object* v_x_3296_){
_start:
{
switch(lean_obj_tag(v_x_3296_))
{
case 2:
{
lean_object* v_val_3297_; lean_object* v___x_3298_; 
v_val_3297_ = lean_ctor_get(v_x_3296_, 1);
lean_inc_ref(v_val_3297_);
lean_dec_ref_known(v_x_3296_, 2);
v___x_3298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3298_, 0, v_val_3297_);
return v___x_3298_;
}
case 3:
{
lean_object* v_rawVal_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
v_rawVal_3299_ = lean_ctor_get(v_x_3296_, 1);
lean_inc_ref(v_rawVal_3299_);
lean_dec_ref_known(v_x_3296_, 4);
v___x_3300_ = lean_substring_tostring(v_rawVal_3299_);
v___x_3301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3301_, 0, v___x_3300_);
return v___x_3301_;
}
default: 
{
lean_object* v___x_3302_; 
lean_dec(v_x_3296_);
v___x_3302_ = lean_box(0);
return v___x_3302_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat(lean_object* v_stx_3303_){
_start:
{
lean_object* v___x_3304_; 
v___x_3304_ = l_Lean_Syntax_isNatLit_x3f(v_stx_3303_);
if (lean_obj_tag(v___x_3304_) == 0)
{
lean_object* v___x_3305_; 
v___x_3305_ = lean_unsigned_to_nat(0u);
return v___x_3305_;
}
else
{
lean_object* v_val_3306_; 
v_val_3306_ = lean_ctor_get(v___x_3304_, 0);
lean_inc(v_val_3306_);
lean_dec_ref_known(v___x_3304_, 1);
return v_val_3306_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat___boxed(lean_object* v_stx_3307_){
_start:
{
lean_object* v_res_3308_; 
v_res_3308_ = l_Lean_Syntax_toNat(v_stx_3307_);
lean_dec(v_stx_3307_);
return v_res_3308_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_3309_; lean_object* v___x_3310_; 
v___x_3309_ = 9;
v___x_3310_ = lean_box_uint32(v___x_3309_);
return v___x_3310_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__2(void){
_start:
{
uint32_t v___x_3311_; lean_object* v___x_3312_; 
v___x_3311_ = 10;
v___x_3312_ = lean_box_uint32(v___x_3311_);
return v___x_3312_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__3(void){
_start:
{
uint32_t v___x_3313_; lean_object* v___x_3314_; 
v___x_3313_ = 13;
v___x_3314_ = lean_box_uint32(v___x_3313_);
return v___x_3314_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__4(void){
_start:
{
uint32_t v___x_3315_; lean_object* v___x_3316_; 
v___x_3315_ = 39;
v___x_3316_ = lean_box_uint32(v___x_3315_);
return v___x_3316_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__5(void){
_start:
{
uint32_t v___x_3317_; lean_object* v___x_3318_; 
v___x_3317_ = 34;
v___x_3318_ = lean_box_uint32(v___x_3317_);
return v___x_3318_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__6(void){
_start:
{
uint32_t v___x_3319_; lean_object* v___x_3320_; 
v___x_3319_ = 92;
v___x_3320_ = lean_box_uint32(v___x_3319_);
return v___x_3320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar(lean_object* v_s_3321_, lean_object* v_i_3322_){
_start:
{
uint32_t v_c_3323_; lean_object* v_i_3324_; uint32_t v___x_3325_; uint8_t v___x_3326_; 
v_c_3323_ = lean_string_utf8_get(v_s_3321_, v_i_3322_);
v_i_3324_ = lean_string_utf8_next(v_s_3321_, v_i_3322_);
v___x_3325_ = 92;
v___x_3326_ = lean_uint32_dec_eq(v_c_3323_, v___x_3325_);
if (v___x_3326_ == 0)
{
uint32_t v___x_3327_; uint8_t v___x_3328_; 
v___x_3327_ = 34;
v___x_3328_ = lean_uint32_dec_eq(v_c_3323_, v___x_3327_);
if (v___x_3328_ == 0)
{
uint32_t v___x_3329_; uint8_t v___x_3330_; 
v___x_3329_ = 39;
v___x_3330_ = lean_uint32_dec_eq(v_c_3323_, v___x_3329_);
if (v___x_3330_ == 0)
{
uint32_t v___x_3331_; uint8_t v___x_3332_; 
v___x_3331_ = 114;
v___x_3332_ = lean_uint32_dec_eq(v_c_3323_, v___x_3331_);
if (v___x_3332_ == 0)
{
uint32_t v___x_3333_; uint8_t v___x_3334_; 
v___x_3333_ = 110;
v___x_3334_ = lean_uint32_dec_eq(v_c_3323_, v___x_3333_);
if (v___x_3334_ == 0)
{
uint32_t v___x_3335_; uint8_t v___x_3336_; 
v___x_3335_ = 116;
v___x_3336_ = lean_uint32_dec_eq(v_c_3323_, v___x_3335_);
if (v___x_3336_ == 0)
{
uint32_t v___x_3337_; uint8_t v___x_3338_; 
v___x_3337_ = 120;
v___x_3338_ = lean_uint32_dec_eq(v_c_3323_, v___x_3337_);
if (v___x_3338_ == 0)
{
uint32_t v___x_3339_; uint8_t v___x_3340_; 
v___x_3339_ = 117;
v___x_3340_ = lean_uint32_dec_eq(v_c_3323_, v___x_3339_);
if (v___x_3340_ == 0)
{
lean_object* v___x_3341_; 
lean_dec(v_i_3324_);
v___x_3341_ = lean_box(0);
return v___x_3341_;
}
else
{
lean_object* v___x_3342_; 
v___x_3342_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3321_, v_i_3324_);
lean_dec(v_i_3324_);
if (lean_obj_tag(v___x_3342_) == 0)
{
lean_object* v___x_3343_; 
v___x_3343_ = lean_box(0);
return v___x_3343_;
}
else
{
lean_object* v_val_3344_; lean_object* v_fst_3345_; lean_object* v_snd_3346_; lean_object* v___x_3347_; 
v_val_3344_ = lean_ctor_get(v___x_3342_, 0);
lean_inc(v_val_3344_);
lean_dec_ref_known(v___x_3342_, 1);
v_fst_3345_ = lean_ctor_get(v_val_3344_, 0);
lean_inc(v_fst_3345_);
v_snd_3346_ = lean_ctor_get(v_val_3344_, 1);
lean_inc(v_snd_3346_);
lean_dec(v_val_3344_);
v___x_3347_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3321_, v_snd_3346_);
lean_dec(v_snd_3346_);
if (lean_obj_tag(v___x_3347_) == 0)
{
lean_object* v___x_3348_; 
lean_dec(v_fst_3345_);
v___x_3348_ = lean_box(0);
return v___x_3348_;
}
else
{
lean_object* v_val_3349_; lean_object* v_fst_3350_; lean_object* v_snd_3351_; lean_object* v___x_3352_; 
v_val_3349_ = lean_ctor_get(v___x_3347_, 0);
lean_inc(v_val_3349_);
lean_dec_ref_known(v___x_3347_, 1);
v_fst_3350_ = lean_ctor_get(v_val_3349_, 0);
lean_inc(v_fst_3350_);
v_snd_3351_ = lean_ctor_get(v_val_3349_, 1);
lean_inc(v_snd_3351_);
lean_dec(v_val_3349_);
v___x_3352_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3321_, v_snd_3351_);
lean_dec(v_snd_3351_);
if (lean_obj_tag(v___x_3352_) == 0)
{
lean_object* v___x_3353_; 
lean_dec(v_fst_3350_);
lean_dec(v_fst_3345_);
v___x_3353_ = lean_box(0);
return v___x_3353_;
}
else
{
lean_object* v_val_3354_; lean_object* v_fst_3355_; lean_object* v_snd_3356_; lean_object* v___x_3357_; 
v_val_3354_ = lean_ctor_get(v___x_3352_, 0);
lean_inc(v_val_3354_);
lean_dec_ref_known(v___x_3352_, 1);
v_fst_3355_ = lean_ctor_get(v_val_3354_, 0);
lean_inc(v_fst_3355_);
v_snd_3356_ = lean_ctor_get(v_val_3354_, 1);
lean_inc(v_snd_3356_);
lean_dec(v_val_3354_);
v___x_3357_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3321_, v_snd_3356_);
lean_dec(v_snd_3356_);
if (lean_obj_tag(v___x_3357_) == 0)
{
lean_object* v___x_3358_; 
lean_dec(v_fst_3355_);
lean_dec(v_fst_3350_);
lean_dec(v_fst_3345_);
v___x_3358_ = lean_box(0);
return v___x_3358_;
}
else
{
lean_object* v_val_3359_; lean_object* v___x_3361_; uint8_t v_isShared_3362_; uint8_t v_isSharedCheck_3384_; 
v_val_3359_ = lean_ctor_get(v___x_3357_, 0);
v_isSharedCheck_3384_ = !lean_is_exclusive(v___x_3357_);
if (v_isSharedCheck_3384_ == 0)
{
v___x_3361_ = v___x_3357_;
v_isShared_3362_ = v_isSharedCheck_3384_;
goto v_resetjp_3360_;
}
else
{
lean_inc(v_val_3359_);
lean_dec(v___x_3357_);
v___x_3361_ = lean_box(0);
v_isShared_3362_ = v_isSharedCheck_3384_;
goto v_resetjp_3360_;
}
v_resetjp_3360_:
{
lean_object* v_fst_3363_; lean_object* v_snd_3364_; lean_object* v___x_3366_; uint8_t v_isShared_3367_; uint8_t v_isSharedCheck_3383_; 
v_fst_3363_ = lean_ctor_get(v_val_3359_, 0);
v_snd_3364_ = lean_ctor_get(v_val_3359_, 1);
v_isSharedCheck_3383_ = !lean_is_exclusive(v_val_3359_);
if (v_isSharedCheck_3383_ == 0)
{
v___x_3366_ = v_val_3359_;
v_isShared_3367_ = v_isSharedCheck_3383_;
goto v_resetjp_3365_;
}
else
{
lean_inc(v_snd_3364_);
lean_inc(v_fst_3363_);
lean_dec(v_val_3359_);
v___x_3366_ = lean_box(0);
v_isShared_3367_ = v_isSharedCheck_3383_;
goto v_resetjp_3365_;
}
v_resetjp_3365_:
{
lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; uint32_t v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3378_; 
v___x_3368_ = lean_unsigned_to_nat(16u);
v___x_3369_ = lean_nat_mul(v___x_3368_, v_fst_3345_);
lean_dec(v_fst_3345_);
v___x_3370_ = lean_nat_add(v___x_3369_, v_fst_3350_);
lean_dec(v_fst_3350_);
lean_dec(v___x_3369_);
v___x_3371_ = lean_nat_mul(v___x_3368_, v___x_3370_);
lean_dec(v___x_3370_);
v___x_3372_ = lean_nat_add(v___x_3371_, v_fst_3355_);
lean_dec(v_fst_3355_);
lean_dec(v___x_3371_);
v___x_3373_ = lean_nat_mul(v___x_3368_, v___x_3372_);
lean_dec(v___x_3372_);
v___x_3374_ = lean_nat_add(v___x_3373_, v_fst_3363_);
lean_dec(v_fst_3363_);
lean_dec(v___x_3373_);
v___x_3375_ = l_Char_ofNat(v___x_3374_);
lean_dec(v___x_3374_);
v___x_3376_ = lean_box_uint32(v___x_3375_);
if (v_isShared_3367_ == 0)
{
lean_ctor_set(v___x_3366_, 0, v___x_3376_);
v___x_3378_ = v___x_3366_;
goto v_reusejp_3377_;
}
else
{
lean_object* v_reuseFailAlloc_3382_; 
v_reuseFailAlloc_3382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3382_, 0, v___x_3376_);
lean_ctor_set(v_reuseFailAlloc_3382_, 1, v_snd_3364_);
v___x_3378_ = v_reuseFailAlloc_3382_;
goto v_reusejp_3377_;
}
v_reusejp_3377_:
{
lean_object* v___x_3380_; 
if (v_isShared_3362_ == 0)
{
lean_ctor_set(v___x_3361_, 0, v___x_3378_);
v___x_3380_ = v___x_3361_;
goto v_reusejp_3379_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v___x_3378_);
v___x_3380_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3379_;
}
v_reusejp_3379_:
{
return v___x_3380_;
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_3385_; 
v___x_3385_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3321_, v_i_3324_);
lean_dec(v_i_3324_);
if (lean_obj_tag(v___x_3385_) == 0)
{
lean_object* v___x_3386_; 
v___x_3386_ = lean_box(0);
return v___x_3386_;
}
else
{
lean_object* v_val_3387_; lean_object* v_fst_3388_; lean_object* v_snd_3389_; lean_object* v___x_3390_; 
v_val_3387_ = lean_ctor_get(v___x_3385_, 0);
lean_inc(v_val_3387_);
lean_dec_ref_known(v___x_3385_, 1);
v_fst_3388_ = lean_ctor_get(v_val_3387_, 0);
lean_inc(v_fst_3388_);
v_snd_3389_ = lean_ctor_get(v_val_3387_, 1);
lean_inc(v_snd_3389_);
lean_dec(v_val_3387_);
v___x_3390_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3321_, v_snd_3389_);
lean_dec(v_snd_3389_);
if (lean_obj_tag(v___x_3390_) == 0)
{
lean_object* v___x_3391_; 
lean_dec(v_fst_3388_);
v___x_3391_ = lean_box(0);
return v___x_3391_;
}
else
{
lean_object* v_val_3392_; lean_object* v___x_3394_; uint8_t v_isShared_3395_; uint8_t v_isSharedCheck_3413_; 
v_val_3392_ = lean_ctor_get(v___x_3390_, 0);
v_isSharedCheck_3413_ = !lean_is_exclusive(v___x_3390_);
if (v_isSharedCheck_3413_ == 0)
{
v___x_3394_ = v___x_3390_;
v_isShared_3395_ = v_isSharedCheck_3413_;
goto v_resetjp_3393_;
}
else
{
lean_inc(v_val_3392_);
lean_dec(v___x_3390_);
v___x_3394_ = lean_box(0);
v_isShared_3395_ = v_isSharedCheck_3413_;
goto v_resetjp_3393_;
}
v_resetjp_3393_:
{
lean_object* v_fst_3396_; lean_object* v_snd_3397_; lean_object* v___x_3399_; uint8_t v_isShared_3400_; uint8_t v_isSharedCheck_3412_; 
v_fst_3396_ = lean_ctor_get(v_val_3392_, 0);
v_snd_3397_ = lean_ctor_get(v_val_3392_, 1);
v_isSharedCheck_3412_ = !lean_is_exclusive(v_val_3392_);
if (v_isSharedCheck_3412_ == 0)
{
v___x_3399_ = v_val_3392_;
v_isShared_3400_ = v_isSharedCheck_3412_;
goto v_resetjp_3398_;
}
else
{
lean_inc(v_snd_3397_);
lean_inc(v_fst_3396_);
lean_dec(v_val_3392_);
v___x_3399_ = lean_box(0);
v_isShared_3400_ = v_isSharedCheck_3412_;
goto v_resetjp_3398_;
}
v_resetjp_3398_:
{
lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; uint32_t v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3407_; 
v___x_3401_ = lean_unsigned_to_nat(16u);
v___x_3402_ = lean_nat_mul(v___x_3401_, v_fst_3388_);
lean_dec(v_fst_3388_);
v___x_3403_ = lean_nat_add(v___x_3402_, v_fst_3396_);
lean_dec(v_fst_3396_);
lean_dec(v___x_3402_);
v___x_3404_ = l_Char_ofNat(v___x_3403_);
lean_dec(v___x_3403_);
v___x_3405_ = lean_box_uint32(v___x_3404_);
if (v_isShared_3400_ == 0)
{
lean_ctor_set(v___x_3399_, 0, v___x_3405_);
v___x_3407_ = v___x_3399_;
goto v_reusejp_3406_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v___x_3405_);
lean_ctor_set(v_reuseFailAlloc_3411_, 1, v_snd_3397_);
v___x_3407_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3406_;
}
v_reusejp_3406_:
{
lean_object* v___x_3409_; 
if (v_isShared_3395_ == 0)
{
lean_ctor_set(v___x_3394_, 0, v___x_3407_);
v___x_3409_ = v___x_3394_;
goto v_reusejp_3408_;
}
else
{
lean_object* v_reuseFailAlloc_3410_; 
v_reuseFailAlloc_3410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3410_, 0, v___x_3407_);
v___x_3409_ = v_reuseFailAlloc_3410_;
goto v_reusejp_3408_;
}
v_reusejp_3408_:
{
return v___x_3409_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; 
v___x_3414_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__1;
v___x_3415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3415_, 0, v___x_3414_);
lean_ctor_set(v___x_3415_, 1, v_i_3324_);
v___x_3416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3416_, 0, v___x_3415_);
return v___x_3416_;
}
}
else
{
lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; 
v___x_3417_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__2;
v___x_3418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3418_, 0, v___x_3417_);
lean_ctor_set(v___x_3418_, 1, v_i_3324_);
v___x_3419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3418_);
return v___x_3419_;
}
}
else
{
lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; 
v___x_3420_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__3;
v___x_3421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3421_, 0, v___x_3420_);
lean_ctor_set(v___x_3421_, 1, v_i_3324_);
v___x_3422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3422_, 0, v___x_3421_);
return v___x_3422_;
}
}
else
{
lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; 
v___x_3423_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__4;
v___x_3424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3424_, 0, v___x_3423_);
lean_ctor_set(v___x_3424_, 1, v_i_3324_);
v___x_3425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3425_, 0, v___x_3424_);
return v___x_3425_;
}
}
else
{
lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; 
v___x_3426_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__5;
v___x_3427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3427_, 0, v___x_3426_);
lean_ctor_set(v___x_3427_, 1, v_i_3324_);
v___x_3428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3428_, 0, v___x_3427_);
return v___x_3428_;
}
}
else
{
lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; 
v___x_3429_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__6;
v___x_3430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3429_);
lean_ctor_set(v___x_3430_, 1, v_i_3324_);
v___x_3431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3431_, 0, v___x_3430_);
return v___x_3431_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed(lean_object* v_s_3432_, lean_object* v_i_3433_){
_start:
{
lean_object* v_res_3434_; 
v_res_3434_ = l_Lean_Syntax_decodeQuotedChar(v_s_3432_, v_i_3433_);
lean_dec(v_i_3433_);
lean_dec_ref(v_s_3432_);
return v_res_3434_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_decodeStringGap___lam__0(uint32_t v___y_3435_){
_start:
{
uint32_t v___x_3436_; uint8_t v___x_3437_; 
v___x_3436_ = 32;
v___x_3437_ = lean_uint32_dec_eq(v___y_3435_, v___x_3436_);
if (v___x_3437_ == 0)
{
uint32_t v___x_3438_; uint8_t v___x_3439_; 
v___x_3438_ = 9;
v___x_3439_ = lean_uint32_dec_eq(v___y_3435_, v___x_3438_);
if (v___x_3439_ == 0)
{
uint32_t v___x_3440_; uint8_t v___x_3441_; 
v___x_3440_ = 13;
v___x_3441_ = lean_uint32_dec_eq(v___y_3435_, v___x_3440_);
if (v___x_3441_ == 0)
{
uint32_t v___x_3442_; uint8_t v___x_3443_; 
v___x_3442_ = 10;
v___x_3443_ = lean_uint32_dec_eq(v___y_3435_, v___x_3442_);
return v___x_3443_;
}
else
{
return v___x_3441_;
}
}
else
{
return v___x_3439_;
}
}
else
{
return v___x_3437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___lam__0___boxed(lean_object* v___y_3444_){
_start:
{
uint32_t v___y_270__boxed_3445_; uint8_t v_res_3446_; lean_object* v_r_3447_; 
v___y_270__boxed_3445_ = lean_unbox_uint32(v___y_3444_);
lean_dec(v___y_3444_);
v_res_3446_ = l_Lean_Syntax_decodeStringGap___lam__0(v___y_270__boxed_3445_);
v_r_3447_ = lean_box(v_res_3446_);
return v_r_3447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap(lean_object* v_s_3449_, lean_object* v_i_3450_){
_start:
{
lean_object* v___f_3451_; uint32_t v___x_3456_; uint32_t v___x_3457_; uint8_t v___x_3458_; 
v___f_3451_ = ((lean_object*)(l_Lean_Syntax_decodeStringGap___closed__0));
v___x_3456_ = lean_string_utf8_get(v_s_3449_, v_i_3450_);
v___x_3457_ = 32;
v___x_3458_ = lean_uint32_dec_eq(v___x_3456_, v___x_3457_);
if (v___x_3458_ == 0)
{
uint32_t v___x_3459_; uint8_t v___x_3460_; 
v___x_3459_ = 9;
v___x_3460_ = lean_uint32_dec_eq(v___x_3456_, v___x_3459_);
if (v___x_3460_ == 0)
{
uint32_t v___x_3461_; uint8_t v___x_3462_; 
v___x_3461_ = 13;
v___x_3462_ = lean_uint32_dec_eq(v___x_3456_, v___x_3461_);
if (v___x_3462_ == 0)
{
uint32_t v___x_3463_; uint8_t v___x_3464_; 
v___x_3463_ = 10;
v___x_3464_ = lean_uint32_dec_eq(v___x_3456_, v___x_3463_);
if (v___x_3464_ == 0)
{
lean_object* v___x_3465_; 
lean_dec_ref(v_s_3449_);
v___x_3465_ = lean_box(0);
return v___x_3465_;
}
else
{
goto v___jp_3452_;
}
}
else
{
goto v___jp_3452_;
}
}
else
{
goto v___jp_3452_;
}
}
else
{
goto v___jp_3452_;
}
v___jp_3452_:
{
lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; 
v___x_3453_ = lean_string_utf8_next(v_s_3449_, v_i_3450_);
v___x_3454_ = lean_string_nextwhile(v_s_3449_, v___f_3451_, v___x_3453_);
v___x_3455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3455_, 0, v___x_3454_);
return v___x_3455_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___boxed(lean_object* v_s_3466_, lean_object* v_i_3467_){
_start:
{
lean_object* v_res_3468_; 
v_res_3468_ = l_Lean_Syntax_decodeStringGap(v_s_3466_, v_i_3467_);
lean_dec(v_i_3467_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLitAux(lean_object* v_s_3469_, lean_object* v_i_3470_, lean_object* v_acc_3471_){
_start:
{
uint32_t v_c_3472_; uint32_t v___x_3473_; uint8_t v___x_3474_; 
v_c_3472_ = lean_string_utf8_get(v_s_3469_, v_i_3470_);
v___x_3473_ = 34;
v___x_3474_ = lean_uint32_dec_eq(v_c_3472_, v___x_3473_);
if (v___x_3474_ == 0)
{
lean_object* v_i_3475_; uint8_t v___x_3476_; 
v_i_3475_ = lean_string_utf8_next(v_s_3469_, v_i_3470_);
lean_dec(v_i_3470_);
v___x_3476_ = lean_string_utf8_at_end(v_s_3469_, v_i_3475_);
if (v___x_3476_ == 0)
{
uint32_t v___x_3477_; uint8_t v___x_3478_; 
v___x_3477_ = 92;
v___x_3478_ = lean_uint32_dec_eq(v_c_3472_, v___x_3477_);
if (v___x_3478_ == 0)
{
lean_object* v___x_3479_; 
v___x_3479_ = lean_string_push(v_acc_3471_, v_c_3472_);
v_i_3470_ = v_i_3475_;
v_acc_3471_ = v___x_3479_;
goto _start;
}
else
{
lean_object* v___x_3481_; 
v___x_3481_ = l_Lean_Syntax_decodeQuotedChar(v_s_3469_, v_i_3475_);
if (lean_obj_tag(v___x_3481_) == 1)
{
lean_object* v_val_3482_; lean_object* v_fst_3483_; lean_object* v_snd_3484_; uint32_t v___x_3485_; lean_object* v___x_3486_; 
lean_dec(v_i_3475_);
v_val_3482_ = lean_ctor_get(v___x_3481_, 0);
lean_inc(v_val_3482_);
lean_dec_ref_known(v___x_3481_, 1);
v_fst_3483_ = lean_ctor_get(v_val_3482_, 0);
lean_inc(v_fst_3483_);
v_snd_3484_ = lean_ctor_get(v_val_3482_, 1);
lean_inc(v_snd_3484_);
lean_dec(v_val_3482_);
v___x_3485_ = lean_unbox_uint32(v_fst_3483_);
lean_dec(v_fst_3483_);
v___x_3486_ = lean_string_push(v_acc_3471_, v___x_3485_);
v_i_3470_ = v_snd_3484_;
v_acc_3471_ = v___x_3486_;
goto _start;
}
else
{
lean_object* v___x_3488_; 
lean_dec(v___x_3481_);
lean_inc_ref(v_s_3469_);
v___x_3488_ = l_Lean_Syntax_decodeStringGap(v_s_3469_, v_i_3475_);
lean_dec(v_i_3475_);
if (lean_obj_tag(v___x_3488_) == 1)
{
lean_object* v_val_3489_; 
v_val_3489_ = lean_ctor_get(v___x_3488_, 0);
lean_inc(v_val_3489_);
lean_dec_ref_known(v___x_3488_, 1);
v_i_3470_ = v_val_3489_;
goto _start;
}
else
{
lean_object* v___x_3491_; 
lean_dec(v___x_3488_);
lean_dec_ref(v_acc_3471_);
lean_dec_ref(v_s_3469_);
v___x_3491_ = lean_box(0);
return v___x_3491_;
}
}
}
}
else
{
lean_object* v___x_3492_; 
lean_dec(v_i_3475_);
lean_dec_ref(v_acc_3471_);
lean_dec_ref(v_s_3469_);
v___x_3492_ = lean_box(0);
return v___x_3492_;
}
}
else
{
lean_object* v___x_3493_; 
lean_dec(v_i_3470_);
lean_dec_ref(v_s_3469_);
v___x_3493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3493_, 0, v_acc_3471_);
return v___x_3493_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux(lean_object* v_s_3494_, lean_object* v_i_3495_, lean_object* v_num_3496_){
_start:
{
uint32_t v_c_3497_; lean_object* v_i_3498_; uint32_t v___x_3499_; uint8_t v___x_3500_; 
v_c_3497_ = lean_string_utf8_get(v_s_3494_, v_i_3495_);
v_i_3498_ = lean_string_utf8_next(v_s_3494_, v_i_3495_);
lean_dec(v_i_3495_);
v___x_3499_ = 35;
v___x_3500_ = lean_uint32_dec_eq(v_c_3497_, v___x_3499_);
if (v___x_3500_ == 0)
{
lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; 
v___x_3501_ = lean_string_utf8_byte_size(v_s_3494_);
v___x_3502_ = lean_unsigned_to_nat(1u);
v___x_3503_ = lean_nat_add(v_num_3496_, v___x_3502_);
lean_dec(v_num_3496_);
v___x_3504_ = lean_nat_sub(v___x_3501_, v___x_3503_);
lean_dec(v___x_3503_);
v___x_3505_ = lean_string_utf8_extract(v_s_3494_, v_i_3498_, v___x_3504_);
lean_dec(v___x_3504_);
lean_dec(v_i_3498_);
return v___x_3505_;
}
else
{
lean_object* v___x_3506_; lean_object* v___x_3507_; 
v___x_3506_ = lean_unsigned_to_nat(1u);
v___x_3507_ = lean_nat_add(v_num_3496_, v___x_3506_);
lean_dec(v_num_3496_);
v_i_3495_ = v_i_3498_;
v_num_3496_ = v___x_3507_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux___boxed(lean_object* v_s_3509_, lean_object* v_i_3510_, lean_object* v_num_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l_Lean_Syntax_decodeRawStrLitAux(v_s_3509_, v_i_3510_, v_num_3511_);
lean_dec_ref(v_s_3509_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLit(lean_object* v_s_3513_){
_start:
{
lean_object* v___x_3514_; uint32_t v___x_3515_; uint32_t v___x_3516_; uint8_t v___x_3517_; 
v___x_3514_ = lean_unsigned_to_nat(0u);
v___x_3515_ = lean_string_utf8_get(v_s_3513_, v___x_3514_);
v___x_3516_ = 114;
v___x_3517_ = lean_uint32_dec_eq(v___x_3515_, v___x_3516_);
if (v___x_3517_ == 0)
{
lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; 
v___x_3518_ = lean_unsigned_to_nat(1u);
v___x_3519_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_3520_ = l_Lean_Syntax_decodeStrLitAux(v_s_3513_, v___x_3518_, v___x_3519_);
return v___x_3520_;
}
else
{
lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; 
v___x_3521_ = lean_unsigned_to_nat(1u);
v___x_3522_ = l_Lean_Syntax_decodeRawStrLitAux(v_s_3513_, v___x_3521_, v___x_3514_);
lean_dec_ref(v_s_3513_);
v___x_3523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3523_, 0, v___x_3522_);
return v___x_3523_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f(lean_object* v_stx_3524_){
_start:
{
lean_object* v___x_3525_; lean_object* v___x_3526_; 
v___x_3525_ = ((lean_object*)(l_Lean_Syntax_mkStrLit___closed__1));
v___x_3526_ = l_Lean_Syntax_isLit_x3f(v___x_3525_, v_stx_3524_);
if (lean_obj_tag(v___x_3526_) == 1)
{
lean_object* v_val_3527_; lean_object* v___x_3528_; 
v_val_3527_ = lean_ctor_get(v___x_3526_, 0);
lean_inc(v_val_3527_);
lean_dec_ref_known(v___x_3526_, 1);
v___x_3528_ = l_Lean_Syntax_decodeStrLit(v_val_3527_);
return v___x_3528_;
}
else
{
lean_object* v___x_3529_; 
lean_dec(v___x_3526_);
v___x_3529_ = lean_box(0);
return v___x_3529_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f___boxed(lean_object* v_stx_3530_){
_start:
{
lean_object* v_res_3531_; 
v_res_3531_ = l_Lean_Syntax_isStrLit_x3f(v_stx_3530_);
lean_dec(v_stx_3530_);
return v_res_3531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit(lean_object* v_s_3532_){
_start:
{
lean_object* v___x_3533_; uint32_t v_c_3534_; uint32_t v___x_3535_; uint8_t v___x_3536_; 
v___x_3533_ = lean_unsigned_to_nat(1u);
v_c_3534_ = lean_string_utf8_get(v_s_3532_, v___x_3533_);
v___x_3535_ = 92;
v___x_3536_ = lean_uint32_dec_eq(v_c_3534_, v___x_3535_);
if (v___x_3536_ == 0)
{
lean_object* v___x_3537_; lean_object* v___x_3538_; 
v___x_3537_ = lean_box_uint32(v_c_3534_);
v___x_3538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3537_);
return v___x_3538_;
}
else
{
lean_object* v___x_3539_; lean_object* v___x_3540_; 
v___x_3539_ = lean_unsigned_to_nat(2u);
v___x_3540_ = l_Lean_Syntax_decodeQuotedChar(v_s_3532_, v___x_3539_);
if (lean_obj_tag(v___x_3540_) == 0)
{
lean_object* v___x_3541_; 
v___x_3541_ = lean_box(0);
return v___x_3541_;
}
else
{
lean_object* v_val_3542_; lean_object* v___x_3544_; uint8_t v_isShared_3545_; uint8_t v_isSharedCheck_3550_; 
v_val_3542_ = lean_ctor_get(v___x_3540_, 0);
v_isSharedCheck_3550_ = !lean_is_exclusive(v___x_3540_);
if (v_isSharedCheck_3550_ == 0)
{
v___x_3544_ = v___x_3540_;
v_isShared_3545_ = v_isSharedCheck_3550_;
goto v_resetjp_3543_;
}
else
{
lean_inc(v_val_3542_);
lean_dec(v___x_3540_);
v___x_3544_ = lean_box(0);
v_isShared_3545_ = v_isSharedCheck_3550_;
goto v_resetjp_3543_;
}
v_resetjp_3543_:
{
lean_object* v_fst_3546_; lean_object* v___x_3548_; 
v_fst_3546_ = lean_ctor_get(v_val_3542_, 0);
lean_inc(v_fst_3546_);
lean_dec(v_val_3542_);
if (v_isShared_3545_ == 0)
{
lean_ctor_set(v___x_3544_, 0, v_fst_3546_);
v___x_3548_ = v___x_3544_;
goto v_reusejp_3547_;
}
else
{
lean_object* v_reuseFailAlloc_3549_; 
v_reuseFailAlloc_3549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3549_, 0, v_fst_3546_);
v___x_3548_ = v_reuseFailAlloc_3549_;
goto v_reusejp_3547_;
}
v_reusejp_3547_:
{
return v___x_3548_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit___boxed(lean_object* v_s_3551_){
_start:
{
lean_object* v_res_3552_; 
v_res_3552_ = l_Lean_Syntax_decodeCharLit(v_s_3551_);
lean_dec_ref(v_s_3551_);
return v_res_3552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f(lean_object* v_stx_3553_){
_start:
{
lean_object* v___x_3554_; lean_object* v___x_3555_; 
v___x_3554_ = ((lean_object*)(l_Lean_Syntax_mkCharLit___closed__1));
v___x_3555_ = l_Lean_Syntax_isLit_x3f(v___x_3554_, v_stx_3553_);
if (lean_obj_tag(v___x_3555_) == 1)
{
lean_object* v_val_3556_; lean_object* v___x_3557_; 
v_val_3556_ = lean_ctor_get(v___x_3555_, 0);
lean_inc(v_val_3556_);
lean_dec_ref_known(v___x_3555_, 1);
v___x_3557_ = l_Lean_Syntax_decodeCharLit(v_val_3556_);
lean_dec(v_val_3556_);
return v___x_3557_;
}
else
{
lean_object* v___x_3558_; 
lean_dec(v___x_3555_);
v___x_3558_ = lean_box(0);
return v___x_3558_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f___boxed(lean_object* v_stx_3559_){
_start:
{
lean_object* v_res_3560_; 
v_res_3560_ = l_Lean_Syntax_isCharLit_x3f(v_stx_3559_);
lean_dec(v_stx_3559_);
return v_res_3560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeByteStrLitAux(lean_object* v_s_3561_, lean_object* v_i_3562_, lean_object* v_acc_3563_){
_start:
{
uint32_t v_c_3564_; uint32_t v___x_3565_; uint8_t v___x_3566_; 
v_c_3564_ = lean_string_utf8_get(v_s_3561_, v_i_3562_);
v___x_3565_ = 34;
v___x_3566_ = lean_uint32_dec_eq(v_c_3564_, v___x_3565_);
if (v___x_3566_ == 0)
{
lean_object* v_i_3567_; uint8_t v___x_3568_; 
v_i_3567_ = lean_string_utf8_next(v_s_3561_, v_i_3562_);
lean_dec(v_i_3562_);
v___x_3568_ = lean_string_utf8_at_end(v_s_3561_, v_i_3567_);
if (v___x_3568_ == 0)
{
uint32_t v___x_3569_; uint8_t v___x_3570_; 
v___x_3569_ = 92;
v___x_3570_ = lean_uint32_dec_eq(v_c_3564_, v___x_3569_);
if (v___x_3570_ == 0)
{
lean_object* v___x_3571_; lean_object* v___x_3572_; uint8_t v___x_3573_; 
v___x_3571_ = lean_uint32_to_nat(v_c_3564_);
v___x_3572_ = lean_unsigned_to_nat(128u);
v___x_3573_ = lean_nat_dec_lt(v___x_3571_, v___x_3572_);
if (v___x_3573_ == 0)
{
lean_object* v___x_3574_; 
lean_dec(v___x_3571_);
lean_dec(v_i_3567_);
lean_dec_ref(v_acc_3563_);
lean_dec_ref(v_s_3561_);
v___x_3574_ = lean_box(0);
return v___x_3574_;
}
else
{
uint8_t v___x_3575_; lean_object* v___x_3576_; 
v___x_3575_ = lean_uint8_of_nat(v___x_3571_);
lean_dec(v___x_3571_);
v___x_3576_ = lean_byte_array_push(v_acc_3563_, v___x_3575_);
v_i_3562_ = v_i_3567_;
v_acc_3563_ = v___x_3576_;
goto _start;
}
}
else
{
uint32_t v___x_3578_; uint32_t v___x_3579_; uint8_t v___x_3580_; 
v___x_3578_ = lean_string_utf8_get(v_s_3561_, v_i_3567_);
v___x_3579_ = 117;
v___x_3580_ = lean_uint32_dec_eq(v___x_3578_, v___x_3579_);
if (v___x_3580_ == 0)
{
lean_object* v___x_3581_; 
v___x_3581_ = l_Lean_Syntax_decodeQuotedChar(v_s_3561_, v_i_3567_);
if (lean_obj_tag(v___x_3581_) == 1)
{
lean_object* v_val_3582_; lean_object* v_fst_3583_; lean_object* v_snd_3584_; uint32_t v___x_3585_; lean_object* v___x_3586_; uint8_t v___x_3587_; lean_object* v___x_3588_; 
lean_dec(v_i_3567_);
v_val_3582_ = lean_ctor_get(v___x_3581_, 0);
lean_inc(v_val_3582_);
lean_dec_ref_known(v___x_3581_, 1);
v_fst_3583_ = lean_ctor_get(v_val_3582_, 0);
lean_inc(v_fst_3583_);
v_snd_3584_ = lean_ctor_get(v_val_3582_, 1);
lean_inc(v_snd_3584_);
lean_dec(v_val_3582_);
v___x_3585_ = lean_unbox_uint32(v_fst_3583_);
lean_dec(v_fst_3583_);
v___x_3586_ = lean_uint32_to_nat(v___x_3585_);
v___x_3587_ = lean_uint8_of_nat(v___x_3586_);
lean_dec(v___x_3586_);
v___x_3588_ = lean_byte_array_push(v_acc_3563_, v___x_3587_);
v_i_3562_ = v_snd_3584_;
v_acc_3563_ = v___x_3588_;
goto _start;
}
else
{
lean_object* v___x_3590_; 
lean_dec(v___x_3581_);
lean_inc_ref(v_s_3561_);
v___x_3590_ = l_Lean_Syntax_decodeStringGap(v_s_3561_, v_i_3567_);
lean_dec(v_i_3567_);
if (lean_obj_tag(v___x_3590_) == 1)
{
lean_object* v_val_3591_; 
v_val_3591_ = lean_ctor_get(v___x_3590_, 0);
lean_inc(v_val_3591_);
lean_dec_ref_known(v___x_3590_, 1);
v_i_3562_ = v_val_3591_;
goto _start;
}
else
{
lean_object* v___x_3593_; 
lean_dec(v___x_3590_);
lean_dec_ref(v_acc_3563_);
lean_dec_ref(v_s_3561_);
v___x_3593_ = lean_box(0);
return v___x_3593_;
}
}
}
else
{
lean_object* v___x_3594_; 
lean_dec(v_i_3567_);
lean_dec_ref(v_acc_3563_);
lean_dec_ref(v_s_3561_);
v___x_3594_ = lean_box(0);
return v___x_3594_;
}
}
}
else
{
lean_object* v___x_3595_; 
lean_dec(v_i_3567_);
lean_dec_ref(v_acc_3563_);
lean_dec_ref(v_s_3561_);
v___x_3595_ = lean_box(0);
return v___x_3595_;
}
}
else
{
lean_object* v___x_3596_; 
lean_dec(v_i_3562_);
lean_dec_ref(v_s_3561_);
v___x_3596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3596_, 0, v_acc_3563_);
return v___x_3596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeByteStrLit(lean_object* v_s_3597_){
_start:
{
lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; 
v___x_3598_ = lean_unsigned_to_nat(2u);
v___x_3599_ = l_ByteArray_empty;
v___x_3600_ = l_Lean_Syntax_decodeByteStrLitAux(v_s_3597_, v___x_3598_, v___x_3599_);
return v___x_3600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isByteStrLit_x3f(lean_object* v_stx_3601_){
_start:
{
lean_object* v___x_3602_; lean_object* v___x_3603_; 
v___x_3602_ = ((lean_object*)(l_Lean_byteStrLitKind___closed__1));
v___x_3603_ = l_Lean_Syntax_isLit_x3f(v___x_3602_, v_stx_3601_);
if (lean_obj_tag(v___x_3603_) == 1)
{
lean_object* v_val_3604_; lean_object* v___x_3605_; 
v_val_3604_ = lean_ctor_get(v___x_3603_, 0);
lean_inc(v_val_3604_);
lean_dec_ref_known(v___x_3603_, 1);
v___x_3605_ = l_Lean_Syntax_decodeByteStrLit(v_val_3604_);
return v___x_3605_;
}
else
{
lean_object* v___x_3606_; 
lean_dec(v___x_3603_);
v___x_3606_ = lean_box(0);
return v___x_3606_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isByteStrLit_x3f___boxed(lean_object* v_stx_3607_){
_start:
{
lean_object* v_res_3608_; 
v_res_3608_ = l_Lean_Syntax_isByteStrLit_x3f(v_stx_3607_);
lean_dec(v_stx_3607_);
return v_res_3608_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(uint32_t v___y_3609_){
_start:
{
uint32_t v___x_3631_; uint8_t v___x_3632_; 
v___x_3631_ = 65;
v___x_3632_ = lean_uint32_dec_le(v___x_3631_, v___y_3609_);
if (v___x_3632_ == 0)
{
goto v___jp_3626_;
}
else
{
uint32_t v___x_3633_; uint8_t v___x_3634_; 
v___x_3633_ = 90;
v___x_3634_ = lean_uint32_dec_le(v___y_3609_, v___x_3633_);
if (v___x_3634_ == 0)
{
goto v___jp_3626_;
}
else
{
return v___x_3634_;
}
}
v___jp_3610_:
{
uint32_t v___x_3611_; uint8_t v___x_3612_; 
v___x_3611_ = 95;
v___x_3612_ = lean_uint32_dec_eq(v___y_3609_, v___x_3611_);
if (v___x_3612_ == 0)
{
uint32_t v___x_3613_; uint8_t v___x_3614_; 
v___x_3613_ = 39;
v___x_3614_ = lean_uint32_dec_eq(v___y_3609_, v___x_3613_);
if (v___x_3614_ == 0)
{
uint32_t v___x_3615_; uint8_t v___x_3616_; 
v___x_3615_ = 33;
v___x_3616_ = lean_uint32_dec_eq(v___y_3609_, v___x_3615_);
if (v___x_3616_ == 0)
{
uint32_t v___x_3617_; uint8_t v___x_3618_; 
v___x_3617_ = 63;
v___x_3618_ = lean_uint32_dec_eq(v___y_3609_, v___x_3617_);
if (v___x_3618_ == 0)
{
uint8_t v___x_3619_; 
v___x_3619_ = l_Lean_isLetterLike(v___y_3609_);
if (v___x_3619_ == 0)
{
uint8_t v___x_3620_; 
v___x_3620_ = l_Lean_isSubScriptAlnum(v___y_3609_);
return v___x_3620_;
}
else
{
return v___x_3619_;
}
}
else
{
return v___x_3618_;
}
}
else
{
return v___x_3616_;
}
}
else
{
return v___x_3614_;
}
}
else
{
return v___x_3612_;
}
}
v___jp_3621_:
{
uint32_t v___x_3622_; uint8_t v___x_3623_; 
v___x_3622_ = 48;
v___x_3623_ = lean_uint32_dec_le(v___x_3622_, v___y_3609_);
if (v___x_3623_ == 0)
{
goto v___jp_3610_;
}
else
{
uint32_t v___x_3624_; uint8_t v___x_3625_; 
v___x_3624_ = 57;
v___x_3625_ = lean_uint32_dec_le(v___y_3609_, v___x_3624_);
if (v___x_3625_ == 0)
{
goto v___jp_3610_;
}
else
{
return v___x_3625_;
}
}
}
v___jp_3626_:
{
uint32_t v___x_3627_; uint8_t v___x_3628_; 
v___x_3627_ = 97;
v___x_3628_ = lean_uint32_dec_le(v___x_3627_, v___y_3609_);
if (v___x_3628_ == 0)
{
goto v___jp_3621_;
}
else
{
uint32_t v___x_3629_; uint8_t v___x_3630_; 
v___x_3629_ = 122;
v___x_3630_ = lean_uint32_dec_le(v___y_3609_, v___x_3629_);
if (v___x_3630_ == 0)
{
goto v___jp_3621_;
}
else
{
return v___x_3630_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0___boxed(lean_object* v___y_3635_){
_start:
{
uint32_t v___y_513__boxed_3636_; uint8_t v_res_3637_; lean_object* v_r_3638_; 
v___y_513__boxed_3636_ = lean_unbox_uint32(v___y_3635_);
lean_dec(v___y_3635_);
v_res_3637_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(v___y_513__boxed_3636_);
v_r_3638_ = lean_box(v_res_3637_);
return v_r_3638_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(uint32_t v___x_3639_, uint32_t v___x_3640_, uint32_t v___y_3641_){
_start:
{
uint8_t v___x_3642_; 
v___x_3642_ = lean_uint32_dec_le(v___x_3639_, v___y_3641_);
if (v___x_3642_ == 0)
{
return v___x_3642_;
}
else
{
uint8_t v___x_3643_; 
v___x_3643_ = lean_uint32_dec_le(v___y_3641_, v___x_3640_);
return v___x_3643_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed(lean_object* v___x_3644_, lean_object* v___x_3645_, lean_object* v___y_3646_){
_start:
{
uint32_t v___x_566__boxed_3647_; uint32_t v___x_567__boxed_3648_; uint32_t v___y_568__boxed_3649_; uint8_t v_res_3650_; lean_object* v_r_3651_; 
v___x_566__boxed_3647_ = lean_unbox_uint32(v___x_3644_);
lean_dec(v___x_3644_);
v___x_567__boxed_3648_ = lean_unbox_uint32(v___x_3645_);
lean_dec(v___x_3645_);
v___y_568__boxed_3649_ = lean_unbox_uint32(v___y_3646_);
lean_dec(v___y_3646_);
v_res_3650_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(v___x_566__boxed_3647_, v___x_567__boxed_3648_, v___y_568__boxed_3649_);
v_r_3651_ = lean_box(v_res_3650_);
return v_r_3651_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(uint8_t v___x_3652_, uint8_t v___x_3653_, uint32_t v_x_3654_){
_start:
{
uint32_t v___x_3655_; uint8_t v___x_3656_; 
v___x_3655_ = 187;
v___x_3656_ = lean_uint32_dec_eq(v_x_3654_, v___x_3655_);
if (v___x_3656_ == 0)
{
return v___x_3652_;
}
else
{
return v___x_3653_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed(lean_object* v___x_3657_, lean_object* v___x_3658_, lean_object* v_x_3659_){
_start:
{
uint8_t v___x_579__boxed_3660_; uint8_t v___x_580__boxed_3661_; uint32_t v_x_581__boxed_3662_; uint8_t v_res_3663_; lean_object* v_r_3664_; 
v___x_579__boxed_3660_ = lean_unbox(v___x_3657_);
v___x_580__boxed_3661_ = lean_unbox(v___x_3658_);
v_x_581__boxed_3662_ = lean_unbox_uint32(v_x_3659_);
lean_dec(v_x_3659_);
v_res_3663_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(v___x_579__boxed_3660_, v___x_580__boxed_3661_, v_x_581__boxed_3662_);
v_r_3664_ = lean_box(v_res_3663_);
return v_r_3664_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_3666_; lean_object* v___x_3667_; 
v___x_3666_ = 48;
v___x_3667_ = lean_box_uint32(v___x_3666_);
return v___x_3667_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2(void){
_start:
{
uint32_t v___x_3668_; lean_object* v___x_3669_; 
v___x_3668_ = 57;
v___x_3669_ = lean_box_uint32(v___x_3668_);
return v___x_3669_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1(void){
_start:
{
lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___f_3672_; 
v___x_3670_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1;
v___x_3671_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2;
v___f_3672_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3672_, 0, v___x_3670_);
lean_closure_set(v___f_3672_, 1, v___x_3671_);
return v___f_3672_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(lean_object* v_ss_3673_, lean_object* v_acc_3674_){
_start:
{
lean_object* v_ss_3676_; lean_object* v_acc_3677_; uint8_t v___x_3686_; 
lean_inc_ref(v_ss_3673_);
v___x_3686_ = lean_substring_isempty(v_ss_3673_);
if (v___x_3686_ == 0)
{
uint32_t v_curr_3687_; uint32_t v___x_3688_; uint8_t v___x_3689_; 
lean_inc_ref(v_ss_3673_);
v_curr_3687_ = lean_substring_front(v_ss_3673_);
v___x_3688_ = 171;
v___x_3689_ = lean_uint32_dec_eq(v_curr_3687_, v___x_3688_);
if (v___x_3689_ == 0)
{
lean_object* v___f_3690_; uint32_t v___x_3726_; uint8_t v___x_3727_; 
v___f_3690_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__0));
v___x_3726_ = 65;
v___x_3727_ = lean_uint32_dec_le(v___x_3726_, v_curr_3687_);
if (v___x_3727_ == 0)
{
goto v___jp_3721_;
}
else
{
uint32_t v___x_3728_; uint8_t v___x_3729_; 
v___x_3728_ = 90;
v___x_3729_ = lean_uint32_dec_le(v_curr_3687_, v___x_3728_);
if (v___x_3729_ == 0)
{
goto v___jp_3721_;
}
else
{
goto v___jp_3691_;
}
}
v___jp_3691_:
{
lean_object* v_idPart_3692_; lean_object* v_startPos_3693_; lean_object* v_stopPos_3694_; lean_object* v_startPos_3695_; lean_object* v_stopPos_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; 
lean_inc_ref(v_ss_3673_);
v_idPart_3692_ = lean_substring_takewhile(v_ss_3673_, v___f_3690_);
v_startPos_3693_ = lean_ctor_get(v_idPart_3692_, 1);
v_stopPos_3694_ = lean_ctor_get(v_idPart_3692_, 2);
v_startPos_3695_ = lean_ctor_get(v_ss_3673_, 1);
v_stopPos_3696_ = lean_ctor_get(v_ss_3673_, 2);
v___x_3697_ = lean_nat_sub(v_stopPos_3694_, v_startPos_3693_);
v___x_3698_ = lean_nat_sub(v_stopPos_3696_, v_startPos_3695_);
v___x_3699_ = lean_substring_extract(v_ss_3673_, v___x_3697_, v___x_3698_);
v___x_3700_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3700_, 0, v_idPart_3692_);
lean_ctor_set(v___x_3700_, 1, v_acc_3674_);
v_ss_3676_ = v___x_3699_;
v_acc_3677_ = v___x_3700_;
goto v___jp_3675_;
}
v___jp_3701_:
{
uint32_t v___x_3702_; uint8_t v___x_3703_; 
v___x_3702_ = 95;
v___x_3703_ = lean_uint32_dec_eq(v_curr_3687_, v___x_3702_);
if (v___x_3703_ == 0)
{
uint8_t v___x_3704_; 
v___x_3704_ = l_Lean_isLetterLike(v_curr_3687_);
if (v___x_3704_ == 0)
{
uint32_t v___x_3705_; uint8_t v___x_3706_; 
v___x_3705_ = 48;
v___x_3706_ = lean_uint32_dec_le(v___x_3705_, v_curr_3687_);
if (v___x_3706_ == 0)
{
lean_object* v___x_3707_; 
lean_dec(v_acc_3674_);
lean_dec_ref(v_ss_3673_);
v___x_3707_ = lean_box(0);
return v___x_3707_;
}
else
{
uint32_t v___x_3708_; uint8_t v___x_3709_; 
v___x_3708_ = 57;
v___x_3709_ = lean_uint32_dec_le(v_curr_3687_, v___x_3708_);
if (v___x_3709_ == 0)
{
lean_object* v___x_3710_; 
lean_dec(v_acc_3674_);
lean_dec_ref(v_ss_3673_);
v___x_3710_ = lean_box(0);
return v___x_3710_;
}
else
{
lean_object* v___f_3711_; lean_object* v_idPart_3712_; lean_object* v_startPos_3713_; lean_object* v_stopPos_3714_; lean_object* v_startPos_3715_; lean_object* v_stopPos_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; 
v___f_3711_ = lean_obj_once(&l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1, &l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1_once, _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1);
lean_inc_ref(v_ss_3673_);
v_idPart_3712_ = lean_substring_takewhile(v_ss_3673_, v___f_3711_);
v_startPos_3713_ = lean_ctor_get(v_idPart_3712_, 1);
v_stopPos_3714_ = lean_ctor_get(v_idPart_3712_, 2);
v_startPos_3715_ = lean_ctor_get(v_ss_3673_, 1);
v_stopPos_3716_ = lean_ctor_get(v_ss_3673_, 2);
v___x_3717_ = lean_nat_sub(v_stopPos_3714_, v_startPos_3713_);
v___x_3718_ = lean_nat_sub(v_stopPos_3716_, v_startPos_3715_);
v___x_3719_ = lean_substring_extract(v_ss_3673_, v___x_3717_, v___x_3718_);
v___x_3720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3720_, 0, v_idPart_3712_);
lean_ctor_set(v___x_3720_, 1, v_acc_3674_);
v_ss_3676_ = v___x_3719_;
v_acc_3677_ = v___x_3720_;
goto v___jp_3675_;
}
}
}
else
{
goto v___jp_3691_;
}
}
else
{
goto v___jp_3691_;
}
}
v___jp_3721_:
{
uint32_t v___x_3722_; uint8_t v___x_3723_; 
v___x_3722_ = 97;
v___x_3723_ = lean_uint32_dec_le(v___x_3722_, v_curr_3687_);
if (v___x_3723_ == 0)
{
goto v___jp_3701_;
}
else
{
uint32_t v___x_3724_; uint8_t v___x_3725_; 
v___x_3724_ = 122;
v___x_3725_ = lean_uint32_dec_le(v_curr_3687_, v___x_3724_);
if (v___x_3725_ == 0)
{
goto v___jp_3701_;
}
else
{
goto v___jp_3691_;
}
}
}
}
else
{
lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___f_3732_; lean_object* v_escapedPart_3733_; lean_object* v_str_3734_; lean_object* v_startPos_3735_; lean_object* v_stopPos_3736_; lean_object* v___x_3738_; uint8_t v_isShared_3739_; uint8_t v_isSharedCheck_3756_; 
v___x_3730_ = lean_box(v___x_3689_);
v___x_3731_ = lean_box(v___x_3686_);
v___f_3732_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed), 3, 2);
lean_closure_set(v___f_3732_, 0, v___x_3730_);
lean_closure_set(v___f_3732_, 1, v___x_3731_);
lean_inc_ref(v_ss_3673_);
v_escapedPart_3733_ = lean_substring_takewhile(v_ss_3673_, v___f_3732_);
v_str_3734_ = lean_ctor_get(v_escapedPart_3733_, 0);
v_startPos_3735_ = lean_ctor_get(v_escapedPart_3733_, 1);
v_stopPos_3736_ = lean_ctor_get(v_escapedPart_3733_, 2);
v_isSharedCheck_3756_ = !lean_is_exclusive(v_escapedPart_3733_);
if (v_isSharedCheck_3756_ == 0)
{
v___x_3738_ = v_escapedPart_3733_;
v_isShared_3739_ = v_isSharedCheck_3756_;
goto v_resetjp_3737_;
}
else
{
lean_inc(v_stopPos_3736_);
lean_inc(v_startPos_3735_);
lean_inc(v_str_3734_);
lean_dec(v_escapedPart_3733_);
v___x_3738_ = lean_box(0);
v_isShared_3739_ = v_isSharedCheck_3756_;
goto v_resetjp_3737_;
}
v_resetjp_3737_:
{
lean_object* v_startPos_3740_; lean_object* v_stopPos_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v_escapedPart_3745_; 
v_startPos_3740_ = lean_ctor_get(v_ss_3673_, 1);
v_stopPos_3741_ = lean_ctor_get(v_ss_3673_, 2);
v___x_3742_ = lean_string_utf8_next(v_str_3734_, v_stopPos_3736_);
lean_dec(v_stopPos_3736_);
lean_inc(v_stopPos_3741_);
v___x_3743_ = lean_string_pos_min(v_stopPos_3741_, v___x_3742_);
lean_inc(v___x_3743_);
lean_inc(v_startPos_3735_);
if (v_isShared_3739_ == 0)
{
lean_ctor_set(v___x_3738_, 2, v___x_3743_);
v_escapedPart_3745_ = v___x_3738_;
goto v_reusejp_3744_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v_str_3734_);
lean_ctor_set(v_reuseFailAlloc_3755_, 1, v_startPos_3735_);
lean_ctor_set(v_reuseFailAlloc_3755_, 2, v___x_3743_);
v_escapedPart_3745_ = v_reuseFailAlloc_3755_;
goto v_reusejp_3744_;
}
v_reusejp_3744_:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; uint32_t v___x_3748_; uint32_t v___x_3749_; uint8_t v___x_3750_; 
v___x_3746_ = lean_nat_sub(v___x_3743_, v_startPos_3735_);
lean_dec(v_startPos_3735_);
lean_dec(v___x_3743_);
lean_inc(v___x_3746_);
lean_inc_ref_n(v_escapedPart_3745_, 2);
v___x_3747_ = lean_substring_prev(v_escapedPart_3745_, v___x_3746_);
v___x_3748_ = lean_substring_get(v_escapedPart_3745_, v___x_3747_);
v___x_3749_ = 187;
v___x_3750_ = lean_uint32_dec_eq(v___x_3748_, v___x_3749_);
if (v___x_3750_ == 0)
{
lean_object* v___x_3751_; 
lean_dec(v___x_3746_);
lean_dec_ref(v_escapedPart_3745_);
lean_dec(v_acc_3674_);
lean_dec_ref(v_ss_3673_);
v___x_3751_ = lean_box(0);
return v___x_3751_;
}
else
{
lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; 
v___x_3752_ = lean_nat_sub(v_stopPos_3741_, v_startPos_3740_);
v___x_3753_ = lean_substring_extract(v_ss_3673_, v___x_3746_, v___x_3752_);
v___x_3754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3754_, 0, v_escapedPart_3745_);
lean_ctor_set(v___x_3754_, 1, v_acc_3674_);
v_ss_3676_ = v___x_3753_;
v_acc_3677_ = v___x_3754_;
goto v___jp_3675_;
}
}
}
}
}
else
{
lean_object* v___x_3757_; 
lean_dec(v_acc_3674_);
lean_dec_ref(v_ss_3673_);
v___x_3757_ = lean_box(0);
return v___x_3757_;
}
v___jp_3675_:
{
uint32_t v___x_3678_; uint32_t v___x_3679_; uint8_t v___x_3680_; 
lean_inc_ref(v_ss_3676_);
v___x_3678_ = lean_substring_front(v_ss_3676_);
v___x_3679_ = 46;
v___x_3680_ = lean_uint32_dec_eq(v___x_3678_, v___x_3679_);
if (v___x_3680_ == 0)
{
uint8_t v___x_3681_; 
v___x_3681_ = lean_substring_isempty(v_ss_3676_);
if (v___x_3681_ == 0)
{
lean_object* v___x_3682_; 
lean_dec(v_acc_3677_);
v___x_3682_ = lean_box(0);
return v___x_3682_;
}
else
{
return v_acc_3677_;
}
}
else
{
lean_object* v___x_3683_; lean_object* v___x_3684_; 
v___x_3683_ = lean_unsigned_to_nat(1u);
v___x_3684_ = lean_substring_drop(v_ss_3676_, v___x_3683_);
v_ss_3673_ = v___x_3684_;
v_acc_3674_ = v_acc_3677_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_splitNameLit(lean_object* v_ss_3758_){
_start:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; 
v___x_3759_ = lean_box(0);
v___x_3760_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(v_ss_3758_, v___x_3759_);
v___x_3761_ = l_List_reverse___redArg(v___x_3760_);
return v___x_3761_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3(void){
_start:
{
lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; 
v___x_3765_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__2));
v___x_3766_ = lean_unsigned_to_nat(10u);
v___x_3767_ = lean_unsigned_to_nat(1322u);
v___x_3768_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__1));
v___x_3769_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__0));
v___x_3770_ = l_mkPanicMessageWithDecl(v___x_3769_, v___x_3768_, v___x_3767_, v___x_3766_, v___x_3765_);
return v___x_3770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(lean_object* v_as_3771_, size_t v_i_3772_, size_t v_stop_3773_, lean_object* v_b_3774_){
_start:
{
uint8_t v___x_3775_; 
v___x_3775_ = lean_usize_dec_eq(v_i_3772_, v_stop_3773_);
if (v___x_3775_ == 0)
{
size_t v___x_3776_; size_t v___x_3777_; lean_object* v___x_3778_; lean_object* v_comp_3779_; uint32_t v___x_3780_; uint32_t v___x_3781_; uint8_t v___x_3782_; 
v___x_3776_ = ((size_t)1ULL);
v___x_3777_ = lean_usize_sub(v_i_3772_, v___x_3776_);
v___x_3778_ = lean_array_uget_borrowed(v_as_3771_, v___x_3777_);
lean_inc(v___x_3778_);
v_comp_3779_ = lean_substring_tostring(v___x_3778_);
lean_inc_ref(v_comp_3779_);
v___x_3780_ = lean_string_front(v_comp_3779_);
v___x_3781_ = 171;
v___x_3782_ = lean_uint32_dec_eq(v___x_3780_, v___x_3781_);
if (v___x_3782_ == 0)
{
uint32_t v___x_3783_; uint8_t v___x_3784_; 
v___x_3783_ = 48;
v___x_3784_ = lean_uint32_dec_le(v___x_3783_, v___x_3780_);
if (v___x_3784_ == 0)
{
lean_object* v___x_3785_; 
v___x_3785_ = l_Lean_Name_str___override(v_b_3774_, v_comp_3779_);
v_i_3772_ = v___x_3777_;
v_b_3774_ = v___x_3785_;
goto _start;
}
else
{
uint32_t v___x_3787_; uint8_t v___x_3788_; 
v___x_3787_ = 57;
v___x_3788_ = lean_uint32_dec_le(v___x_3780_, v___x_3787_);
if (v___x_3788_ == 0)
{
lean_object* v___x_3789_; 
v___x_3789_ = l_Lean_Name_str___override(v_b_3774_, v_comp_3779_);
v_i_3772_ = v___x_3777_;
v_b_3774_ = v___x_3789_;
goto _start;
}
else
{
lean_object* v___x_3791_; 
v___x_3791_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_comp_3779_);
if (lean_obj_tag(v___x_3791_) == 1)
{
lean_object* v_val_3792_; lean_object* v___x_3793_; 
v_val_3792_ = lean_ctor_get(v___x_3791_, 0);
lean_inc(v_val_3792_);
lean_dec_ref_known(v___x_3791_, 1);
v___x_3793_ = l_Lean_Name_num___override(v_b_3774_, v_val_3792_);
v_i_3772_ = v___x_3777_;
v_b_3774_ = v___x_3793_;
goto _start;
}
else
{
lean_object* v___x_3795_; lean_object* v___x_3796_; 
lean_dec(v___x_3791_);
lean_dec(v_b_3774_);
v___x_3795_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3);
v___x_3796_ = l_panic___at___00__private_Init_Prelude_0__Lean_assembleParts_spec__0(v___x_3795_);
v_i_3772_ = v___x_3777_;
v_b_3774_ = v___x_3796_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; 
v___x_3798_ = lean_unsigned_to_nat(1u);
v___x_3799_ = lean_string_drop(v_comp_3779_, v___x_3798_);
v___x_3800_ = lean_string_dropright(v___x_3799_, v___x_3798_);
v___x_3801_ = l_Lean_Name_str___override(v_b_3774_, v___x_3800_);
v_i_3772_ = v___x_3777_;
v_b_3774_ = v___x_3801_;
goto _start;
}
}
else
{
return v_b_3774_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___boxed(lean_object* v_as_3803_, lean_object* v_i_3804_, lean_object* v_stop_3805_, lean_object* v_b_3806_){
_start:
{
size_t v_i_boxed_3807_; size_t v_stop_boxed_3808_; lean_object* v_res_3809_; 
v_i_boxed_3807_ = lean_unbox_usize(v_i_3804_);
lean_dec(v_i_3804_);
v_stop_boxed_3808_ = lean_unbox_usize(v_stop_3805_);
lean_dec(v_stop_3805_);
v_res_3809_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(v_as_3803_, v_i_boxed_3807_, v_stop_boxed_3808_, v_b_3806_);
lean_dec_ref(v_as_3803_);
return v_res_3809_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toName(lean_object* v_s_3810_){
_start:
{
lean_object* v___x_3811_; lean_object* v___x_3812_; 
v___x_3811_ = lean_box(0);
v___x_3812_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(v_s_3810_, v___x_3811_);
if (lean_obj_tag(v___x_3812_) == 0)
{
lean_object* v___x_3813_; 
v___x_3813_ = lean_box(0);
return v___x_3813_;
}
else
{
lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; uint8_t v___x_3818_; 
v___x_3814_ = lean_box(0);
v___x_3815_ = lean_array_mk(v___x_3812_);
v___x_3816_ = lean_array_get_size(v___x_3815_);
v___x_3817_ = lean_unsigned_to_nat(0u);
v___x_3818_ = lean_nat_dec_lt(v___x_3817_, v___x_3816_);
if (v___x_3818_ == 0)
{
lean_dec_ref(v___x_3815_);
return v___x_3814_;
}
else
{
size_t v___x_3819_; size_t v___x_3820_; lean_object* v___x_3821_; 
v___x_3819_ = lean_usize_of_nat(v___x_3816_);
v___x_3820_ = ((size_t)0ULL);
v___x_3821_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(v___x_3815_, v___x_3819_, v___x_3820_, v___x_3814_);
lean_dec_ref(v___x_3815_);
return v___x_3821_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_toName(lean_object* v_s_3822_){
_start:
{
lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; lean_object* v___x_3826_; 
v___x_3823_ = lean_unsigned_to_nat(0u);
v___x_3824_ = lean_string_utf8_byte_size(v_s_3822_);
v___x_3825_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3825_, 0, v_s_3822_);
lean_ctor_set(v___x_3825_, 1, v___x_3823_);
lean_ctor_set(v___x_3825_, 2, v___x_3824_);
v___x_3826_ = l_Substring_Raw_toName(v___x_3825_);
return v___x_3826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNameLit(lean_object* v_s_3827_){
_start:
{
lean_object* v___x_3828_; uint32_t v___x_3829_; uint32_t v___x_3830_; uint8_t v___x_3831_; 
v___x_3828_ = lean_unsigned_to_nat(0u);
v___x_3829_ = lean_string_utf8_get(v_s_3827_, v___x_3828_);
v___x_3830_ = 96;
v___x_3831_ = lean_uint32_dec_eq(v___x_3829_, v___x_3830_);
if (v___x_3831_ == 0)
{
lean_object* v___x_3832_; 
lean_dec_ref(v_s_3827_);
v___x_3832_ = lean_box(0);
return v___x_3832_;
}
else
{
lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; 
v___x_3833_ = lean_string_utf8_byte_size(v_s_3827_);
v___x_3834_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3834_, 0, v_s_3827_);
lean_ctor_set(v___x_3834_, 1, v___x_3828_);
lean_ctor_set(v___x_3834_, 2, v___x_3833_);
v___x_3835_ = lean_unsigned_to_nat(1u);
v___x_3836_ = lean_substring_drop(v___x_3834_, v___x_3835_);
v___x_3837_ = l_Substring_Raw_toName(v___x_3836_);
if (lean_obj_tag(v___x_3837_) == 0)
{
lean_object* v___x_3838_; 
v___x_3838_ = lean_box(0);
return v___x_3838_;
}
else
{
lean_object* v___x_3839_; 
v___x_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3839_, 0, v___x_3837_);
return v___x_3839_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f(lean_object* v_stx_3840_){
_start:
{
lean_object* v___x_3841_; lean_object* v___x_3842_; 
v___x_3841_ = ((lean_object*)(l_Lean_Syntax_mkNameLit___closed__1));
v___x_3842_ = l_Lean_Syntax_isLit_x3f(v___x_3841_, v_stx_3840_);
if (lean_obj_tag(v___x_3842_) == 1)
{
lean_object* v_val_3843_; lean_object* v___x_3844_; 
v_val_3843_ = lean_ctor_get(v___x_3842_, 0);
lean_inc(v_val_3843_);
lean_dec_ref_known(v___x_3842_, 1);
v___x_3844_ = l_Lean_Syntax_decodeNameLit(v_val_3843_);
return v___x_3844_;
}
else
{
lean_object* v___x_3845_; 
lean_dec(v___x_3842_);
v___x_3845_ = lean_box(0);
return v___x_3845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f___boxed(lean_object* v_stx_3846_){
_start:
{
lean_object* v_res_3847_; 
v_res_3847_ = l_Lean_Syntax_isNameLit_x3f(v_stx_3846_);
lean_dec(v_stx_3846_);
return v_res_3847_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasArgs(lean_object* v_x_3848_){
_start:
{
if (lean_obj_tag(v_x_3848_) == 1)
{
lean_object* v_args_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; uint8_t v___x_3852_; 
v_args_3849_ = lean_ctor_get(v_x_3848_, 2);
v___x_3850_ = lean_unsigned_to_nat(0u);
v___x_3851_ = lean_array_get_size(v_args_3849_);
v___x_3852_ = lean_nat_dec_lt(v___x_3850_, v___x_3851_);
return v___x_3852_;
}
else
{
uint8_t v___x_3853_; 
v___x_3853_ = 0;
return v___x_3853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasArgs___boxed(lean_object* v_x_3854_){
_start:
{
uint8_t v_res_3855_; lean_object* v_r_3856_; 
v_res_3855_ = l_Lean_Syntax_hasArgs(v_x_3854_);
lean_dec(v_x_3854_);
v_r_3856_ = lean_box(v_res_3855_);
return v_r_3856_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAtom(lean_object* v_x_3857_){
_start:
{
if (lean_obj_tag(v_x_3857_) == 2)
{
uint8_t v___x_3858_; 
v___x_3858_ = 1;
return v___x_3858_;
}
else
{
uint8_t v___x_3859_; 
v___x_3859_ = 0;
return v___x_3859_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAtom___boxed(lean_object* v_x_3860_){
_start:
{
uint8_t v_res_3861_; lean_object* v_r_3862_; 
v_res_3861_ = l_Lean_Syntax_isAtom(v_x_3860_);
lean_dec(v_x_3860_);
v_r_3862_ = lean_box(v_res_3861_);
return v_r_3862_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isToken(lean_object* v_token_3863_, lean_object* v_x_3864_){
_start:
{
if (lean_obj_tag(v_x_3864_) == 2)
{
lean_object* v_val_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; uint8_t v___x_3868_; 
v_val_3865_ = lean_ctor_get(v_x_3864_, 1);
lean_inc_ref(v_val_3865_);
lean_dec_ref_known(v_x_3864_, 2);
v___x_3866_ = lean_string_trim(v_val_3865_);
v___x_3867_ = lean_string_trim(v_token_3863_);
v___x_3868_ = lean_string_dec_eq(v___x_3866_, v___x_3867_);
lean_dec_ref(v___x_3867_);
lean_dec_ref(v___x_3866_);
return v___x_3868_;
}
else
{
uint8_t v___x_3869_; 
lean_dec(v_x_3864_);
lean_dec_ref(v_token_3863_);
v___x_3869_ = 0;
return v___x_3869_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isToken___boxed(lean_object* v_token_3870_, lean_object* v_x_3871_){
_start:
{
uint8_t v_res_3872_; lean_object* v_r_3873_; 
v_res_3872_ = l_Lean_Syntax_isToken(v_token_3870_, v_x_3871_);
v_r_3873_ = lean_box(v_res_3872_);
return v_r_3873_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isNone(lean_object* v_stx_3874_){
_start:
{
switch(lean_obj_tag(v_stx_3874_))
{
case 1:
{
lean_object* v_kind_3875_; lean_object* v_args_3876_; lean_object* v___x_3877_; uint8_t v___x_3878_; 
v_kind_3875_ = lean_ctor_get(v_stx_3874_, 1);
v_args_3876_ = lean_ctor_get(v_stx_3874_, 2);
v___x_3877_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_3878_ = lean_name_eq(v_kind_3875_, v___x_3877_);
if (v___x_3878_ == 0)
{
return v___x_3878_;
}
else
{
lean_object* v___x_3879_; lean_object* v___x_3880_; uint8_t v___x_3881_; 
v___x_3879_ = lean_array_get_size(v_args_3876_);
v___x_3880_ = lean_unsigned_to_nat(0u);
v___x_3881_ = lean_nat_dec_eq(v___x_3879_, v___x_3880_);
return v___x_3881_;
}
}
case 0:
{
uint8_t v___x_3882_; 
v___x_3882_ = 1;
return v___x_3882_;
}
default: 
{
uint8_t v___x_3883_; 
v___x_3883_ = 0;
return v___x_3883_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNone___boxed(lean_object* v_stx_3884_){
_start:
{
uint8_t v_res_3885_; lean_object* v_r_3886_; 
v_res_3885_ = l_Lean_Syntax_isNone(v_stx_3884_);
lean_dec(v_stx_3884_);
v_r_3886_ = lean_box(v_res_3885_);
return v_r_3886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f(lean_object* v_stx_3887_){
_start:
{
lean_object* v___x_3888_; 
v___x_3888_ = l_Lean_Syntax_getOptional_x3f(v_stx_3887_);
if (lean_obj_tag(v___x_3888_) == 0)
{
lean_object* v___x_3889_; 
v___x_3889_ = lean_box(0);
return v___x_3889_;
}
else
{
lean_object* v_val_3890_; lean_object* v___x_3892_; uint8_t v_isShared_3893_; uint8_t v_isSharedCheck_3898_; 
v_val_3890_ = lean_ctor_get(v___x_3888_, 0);
v_isSharedCheck_3898_ = !lean_is_exclusive(v___x_3888_);
if (v_isSharedCheck_3898_ == 0)
{
v___x_3892_ = v___x_3888_;
v_isShared_3893_ = v_isSharedCheck_3898_;
goto v_resetjp_3891_;
}
else
{
lean_inc(v_val_3890_);
lean_dec(v___x_3888_);
v___x_3892_ = lean_box(0);
v_isShared_3893_ = v_isSharedCheck_3898_;
goto v_resetjp_3891_;
}
v_resetjp_3891_:
{
lean_object* v___x_3894_; lean_object* v___x_3896_; 
v___x_3894_ = l_Lean_Syntax_getId(v_val_3890_);
lean_dec(v_val_3890_);
if (v_isShared_3893_ == 0)
{
lean_ctor_set(v___x_3892_, 0, v___x_3894_);
v___x_3896_ = v___x_3892_;
goto v_reusejp_3895_;
}
else
{
lean_object* v_reuseFailAlloc_3897_; 
v_reuseFailAlloc_3897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3897_, 0, v___x_3894_);
v___x_3896_ = v_reuseFailAlloc_3897_;
goto v_reusejp_3895_;
}
v_reusejp_3895_:
{
return v___x_3896_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f___boxed(lean_object* v_stx_3899_){
_start:
{
lean_object* v_res_3900_; 
v_res_3900_ = l_Lean_Syntax_getOptionalIdent_x3f(v_stx_3899_);
lean_dec(v_stx_3899_);
return v_res_3900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_findAux(lean_object* v_p_3901_, lean_object* v_x_3902_){
_start:
{
if (lean_obj_tag(v_x_3902_) == 1)
{
lean_object* v_args_3903_; lean_object* v___x_3904_; uint8_t v___x_3905_; 
v_args_3903_ = lean_ctor_get(v_x_3902_, 2);
lean_inc_ref(v_p_3901_);
lean_inc_ref(v_x_3902_);
v___x_3904_ = lean_apply_1(v_p_3901_, v_x_3902_);
v___x_3905_ = lean_unbox(v___x_3904_);
if (v___x_3905_ == 0)
{
lean_object* v___x_3906_; lean_object* v___x_3907_; size_t v_sz_3908_; size_t v___x_3909_; lean_object* v___x_3910_; lean_object* v_fst_3911_; 
lean_inc_ref(v_args_3903_);
lean_dec_ref_known(v_x_3902_, 3);
v___x_3906_ = lean_box(0);
v___x_3907_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v_sz_3908_ = lean_array_size(v_args_3903_);
v___x_3909_ = ((size_t)0ULL);
v___x_3910_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(v_p_3901_, v_args_3903_, v_sz_3908_, v___x_3909_, v___x_3907_);
lean_dec_ref(v_args_3903_);
v_fst_3911_ = lean_ctor_get(v___x_3910_, 0);
lean_inc(v_fst_3911_);
lean_dec_ref(v___x_3910_);
if (lean_obj_tag(v_fst_3911_) == 0)
{
return v___x_3906_;
}
else
{
lean_object* v_val_3912_; 
v_val_3912_ = lean_ctor_get(v_fst_3911_, 0);
lean_inc(v_val_3912_);
lean_dec_ref_known(v_fst_3911_, 1);
return v_val_3912_;
}
}
else
{
lean_object* v___x_3913_; 
lean_dec_ref(v_p_3901_);
v___x_3913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3913_, 0, v_x_3902_);
return v___x_3913_;
}
}
else
{
lean_object* v___x_3914_; uint8_t v___x_3915_; 
lean_inc(v_x_3902_);
v___x_3914_ = lean_apply_1(v_p_3901_, v_x_3902_);
v___x_3915_ = lean_unbox(v___x_3914_);
if (v___x_3915_ == 0)
{
lean_object* v___x_3916_; 
lean_dec(v_x_3902_);
v___x_3916_ = lean_box(0);
return v___x_3916_;
}
else
{
lean_object* v___x_3917_; 
v___x_3917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3917_, 0, v_x_3902_);
return v___x_3917_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(lean_object* v_p_3918_, lean_object* v_as_3919_, size_t v_sz_3920_, size_t v_i_3921_, lean_object* v_b_3922_){
_start:
{
uint8_t v___x_3923_; 
v___x_3923_ = lean_usize_dec_lt(v_i_3921_, v_sz_3920_);
if (v___x_3923_ == 0)
{
lean_dec_ref(v_p_3918_);
lean_inc_ref(v_b_3922_);
return v_b_3922_;
}
else
{
lean_object* v___x_3924_; lean_object* v_a_3925_; lean_object* v___x_3926_; 
v___x_3924_ = lean_box(0);
v_a_3925_ = lean_array_uget_borrowed(v_as_3919_, v_i_3921_);
lean_inc(v_a_3925_);
lean_inc_ref(v_p_3918_);
v___x_3926_ = l_Lean_Syntax_findAux(v_p_3918_, v_a_3925_);
if (lean_obj_tag(v___x_3926_) == 1)
{
lean_object* v___x_3927_; lean_object* v___x_3928_; 
lean_dec_ref(v_p_3918_);
v___x_3927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3927_, 0, v___x_3926_);
v___x_3928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3928_, 0, v___x_3927_);
lean_ctor_set(v___x_3928_, 1, v___x_3924_);
return v___x_3928_;
}
else
{
lean_object* v___x_3929_; size_t v___x_3930_; size_t v___x_3931_; 
lean_dec(v___x_3926_);
v___x_3929_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v___x_3930_ = ((size_t)1ULL);
v___x_3931_ = lean_usize_add(v_i_3921_, v___x_3930_);
v_i_3921_ = v___x_3931_;
v_b_3922_ = v___x_3929_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0___boxed(lean_object* v_p_3933_, lean_object* v_as_3934_, lean_object* v_sz_3935_, lean_object* v_i_3936_, lean_object* v_b_3937_){
_start:
{
size_t v_sz_boxed_3938_; size_t v_i_boxed_3939_; lean_object* v_res_3940_; 
v_sz_boxed_3938_ = lean_unbox_usize(v_sz_3935_);
lean_dec(v_sz_3935_);
v_i_boxed_3939_ = lean_unbox_usize(v_i_3936_);
lean_dec(v_i_3936_);
v_res_3940_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(v_p_3933_, v_as_3934_, v_sz_boxed_3938_, v_i_boxed_3939_, v_b_3937_);
lean_dec_ref(v_b_3937_);
lean_dec_ref(v_as_3934_);
return v_res_3940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_find_x3f(lean_object* v_stx_3941_, lean_object* v_p_3942_){
_start:
{
lean_object* v___x_3943_; 
v___x_3943_ = l_Lean_Syntax_findAux(v_p_3942_, v_stx_3941_);
return v___x_3943_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat(lean_object* v_s_3944_){
_start:
{
lean_object* v___x_3945_; 
v___x_3945_ = l_Lean_Syntax_isNatLit_x3f(v_s_3944_);
if (lean_obj_tag(v___x_3945_) == 0)
{
lean_object* v___x_3946_; 
v___x_3946_ = lean_unsigned_to_nat(0u);
return v___x_3946_;
}
else
{
lean_object* v_val_3947_; 
v_val_3947_ = lean_ctor_get(v___x_3945_, 0);
lean_inc(v_val_3947_);
lean_dec_ref_known(v___x_3945_, 1);
return v_val_3947_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat___boxed(lean_object* v_s_3948_){
_start:
{
lean_object* v_res_3949_; 
v_res_3949_ = l_Lean_TSyntax_getNat(v_s_3948_);
lean_dec(v_s_3948_);
return v_res_3949_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(lean_object* v_stx_3953_){
_start:
{
lean_object* v___x_3954_; lean_object* v___x_3955_; 
v___x_3954_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1));
v___x_3955_ = l_Lean_Syntax_isLit_x3f(v___x_3954_, v_stx_3953_);
if (lean_obj_tag(v___x_3955_) == 1)
{
lean_object* v_val_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
v_val_3956_ = lean_ctor_get(v___x_3955_, 0);
lean_inc(v_val_3956_);
lean_dec_ref_known(v___x_3955_, 1);
v___x_3957_ = lean_unsigned_to_nat(0u);
v___x_3958_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_val_3956_, v___x_3957_, v___x_3957_);
lean_dec(v_val_3956_);
return v___x_3958_;
}
else
{
lean_object* v___x_3959_; 
lean_dec(v___x_3955_);
v___x_3959_ = lean_box(0);
return v___x_3959_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___boxed(lean_object* v_stx_3960_){
_start:
{
lean_object* v_res_3961_; 
v_res_3961_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(v_stx_3960_);
lean_dec(v_stx_3960_);
return v_res_3961_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal(lean_object* v_s_3962_){
_start:
{
lean_object* v___x_3963_; 
v___x_3963_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(v_s_3962_);
if (lean_obj_tag(v___x_3963_) == 0)
{
lean_object* v___x_3964_; 
v___x_3964_ = lean_unsigned_to_nat(0u);
return v___x_3964_;
}
else
{
lean_object* v_val_3965_; 
v_val_3965_ = lean_ctor_get(v___x_3963_, 0);
lean_inc(v_val_3965_);
lean_dec_ref_known(v___x_3963_, 1);
return v_val_3965_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal___boxed(lean_object* v_s_3966_){
_start:
{
lean_object* v_res_3967_; 
v_res_3967_ = l_Lean_TSyntax_getHexNumVal(v_s_3966_);
lean_dec(v_s_3966_);
return v_res_3967_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(lean_object* v_s_3968_, lean_object* v_p_3969_, lean_object* v_n_3970_){
_start:
{
uint8_t v___x_3971_; 
v___x_3971_ = lean_string_utf8_at_end(v_s_3968_, v_p_3969_);
if (v___x_3971_ == 0)
{
lean_object* v___x_3972_; uint32_t v___x_3973_; uint32_t v___x_3974_; uint8_t v___x_3975_; 
v___x_3972_ = lean_string_utf8_next(v_s_3968_, v_p_3969_);
v___x_3973_ = lean_string_utf8_get(v_s_3968_, v_p_3969_);
lean_dec(v_p_3969_);
v___x_3974_ = 95;
v___x_3975_ = lean_uint32_dec_eq(v___x_3973_, v___x_3974_);
if (v___x_3975_ == 0)
{
lean_object* v___x_3976_; lean_object* v___x_3977_; 
v___x_3976_ = lean_unsigned_to_nat(1u);
v___x_3977_ = lean_nat_add(v_n_3970_, v___x_3976_);
lean_dec(v_n_3970_);
v_p_3969_ = v___x_3972_;
v_n_3970_ = v___x_3977_;
goto _start;
}
else
{
v_p_3969_ = v___x_3972_;
goto _start;
}
}
else
{
lean_dec(v_p_3969_);
return v_n_3970_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go___boxed(lean_object* v_s_3980_, lean_object* v_p_3981_, lean_object* v_n_3982_){
_start:
{
lean_object* v_res_3983_; 
v_res_3983_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(v_s_3980_, v_p_3981_, v_n_3982_);
lean_dec_ref(v_s_3980_);
return v_res_3983_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize(lean_object* v_s_3984_){
_start:
{
lean_object* v___x_3985_; lean_object* v___x_3986_; 
v___x_3985_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1));
v___x_3986_ = l_Lean_Syntax_isLit_x3f(v___x_3985_, v_s_3984_);
if (lean_obj_tag(v___x_3986_) == 1)
{
lean_object* v_val_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; 
v_val_3987_ = lean_ctor_get(v___x_3986_, 0);
lean_inc(v_val_3987_);
lean_dec_ref_known(v___x_3986_, 1);
v___x_3988_ = lean_unsigned_to_nat(0u);
v___x_3989_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(v_val_3987_, v___x_3988_, v___x_3988_);
lean_dec(v_val_3987_);
return v___x_3989_;
}
else
{
lean_object* v___x_3990_; 
lean_dec(v___x_3986_);
v___x_3990_ = lean_unsigned_to_nat(0u);
return v___x_3990_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize___boxed(lean_object* v_s_3991_){
_start:
{
lean_object* v_res_3992_; 
v_res_3992_ = l_Lean_TSyntax_getHexNumSize(v_s_3991_);
lean_dec(v_s_3991_);
return v_res_3992_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId(lean_object* v_s_3993_){
_start:
{
lean_object* v___x_3994_; 
v___x_3994_ = l_Lean_Syntax_getId(v_s_3993_);
return v___x_3994_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId___boxed(lean_object* v_s_3995_){
_start:
{
lean_object* v_res_3996_; 
v_res_3996_ = l_Lean_TSyntax_getId(v_s_3995_);
lean_dec(v_s_3995_);
return v_res_3996_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific(lean_object* v_s_4004_){
_start:
{
lean_object* v___x_4005_; 
v___x_4005_ = l_Lean_Syntax_isScientificLit_x3f(v_s_4004_);
if (lean_obj_tag(v___x_4005_) == 0)
{
lean_object* v___x_4006_; 
v___x_4006_ = ((lean_object*)(l_Lean_TSyntax_getScientific___closed__1));
return v___x_4006_;
}
else
{
lean_object* v_val_4007_; 
v_val_4007_ = lean_ctor_get(v___x_4005_, 0);
lean_inc(v_val_4007_);
lean_dec_ref_known(v___x_4005_, 1);
return v_val_4007_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific___boxed(lean_object* v_s_4008_){
_start:
{
lean_object* v_res_4009_; 
v_res_4009_ = l_Lean_TSyntax_getScientific(v_s_4008_);
lean_dec(v_s_4008_);
return v_res_4009_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString(lean_object* v_s_4010_){
_start:
{
lean_object* v___x_4011_; 
v___x_4011_ = l_Lean_Syntax_isStrLit_x3f(v_s_4010_);
if (lean_obj_tag(v___x_4011_) == 0)
{
lean_object* v___x_4012_; 
v___x_4012_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_4012_;
}
else
{
lean_object* v_val_4013_; 
v_val_4013_ = lean_ctor_get(v___x_4011_, 0);
lean_inc(v_val_4013_);
lean_dec_ref_known(v___x_4011_, 1);
return v_val_4013_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString___boxed(lean_object* v_s_4014_){
_start:
{
lean_object* v_res_4015_; 
v_res_4015_ = l_Lean_TSyntax_getString(v_s_4014_);
lean_dec(v_s_4014_);
return v_res_4015_;
}
}
LEAN_EXPORT uint32_t l_Lean_TSyntax_getChar(lean_object* v_s_4016_){
_start:
{
lean_object* v___x_4017_; 
v___x_4017_ = l_Lean_Syntax_isCharLit_x3f(v_s_4016_);
if (lean_obj_tag(v___x_4017_) == 0)
{
uint32_t v___x_4018_; 
v___x_4018_ = 65;
return v___x_4018_;
}
else
{
lean_object* v_val_4019_; uint32_t v___x_4020_; 
v_val_4019_ = lean_ctor_get(v___x_4017_, 0);
lean_inc(v_val_4019_);
lean_dec_ref_known(v___x_4017_, 1);
v___x_4020_ = lean_unbox_uint32(v_val_4019_);
lean_dec(v_val_4019_);
return v___x_4020_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getChar___boxed(lean_object* v_s_4021_){
_start:
{
uint32_t v_res_4022_; lean_object* v_r_4023_; 
v_res_4022_ = l_Lean_TSyntax_getChar(v_s_4021_);
lean_dec(v_s_4021_);
v_r_4023_ = lean_box_uint32(v_res_4022_);
return v_r_4023_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getByteArray(lean_object* v_s_4024_){
_start:
{
lean_object* v___x_4025_; 
v___x_4025_ = l_Lean_Syntax_isByteStrLit_x3f(v_s_4024_);
if (lean_obj_tag(v___x_4025_) == 0)
{
lean_object* v___x_4026_; 
v___x_4026_ = l_ByteArray_empty;
return v___x_4026_;
}
else
{
lean_object* v_val_4027_; 
v_val_4027_ = lean_ctor_get(v___x_4025_, 0);
lean_inc(v_val_4027_);
lean_dec_ref_known(v___x_4025_, 1);
return v_val_4027_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getByteArray___boxed(lean_object* v_s_4028_){
_start:
{
lean_object* v_res_4029_; 
v_res_4029_ = l_Lean_TSyntax_getByteArray(v_s_4028_);
lean_dec(v_s_4028_);
return v_res_4029_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName(lean_object* v_s_4030_){
_start:
{
lean_object* v___x_4031_; 
v___x_4031_ = l_Lean_Syntax_isNameLit_x3f(v_s_4030_);
if (lean_obj_tag(v___x_4031_) == 0)
{
lean_object* v___x_4032_; 
v___x_4032_ = lean_box(0);
return v___x_4032_;
}
else
{
lean_object* v_val_4033_; 
v_val_4033_ = lean_ctor_get(v___x_4031_, 0);
lean_inc(v_val_4033_);
lean_dec_ref_known(v___x_4031_, 1);
return v_val_4033_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName___boxed(lean_object* v_s_4034_){
_start:
{
lean_object* v_res_4035_; 
v_res_4035_ = l_Lean_TSyntax_getName(v_s_4034_);
lean_dec(v_s_4034_);
return v_res_4035_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo(lean_object* v_s_4036_){
_start:
{
lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; 
v___x_4037_ = lean_unsigned_to_nat(0u);
v___x_4038_ = l_Lean_Syntax_getArg(v_s_4036_, v___x_4037_);
v___x_4039_ = l_Lean_Syntax_getId(v___x_4038_);
lean_dec(v___x_4038_);
return v___x_4039_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo___boxed(lean_object* v_s_4040_){
_start:
{
lean_object* v_res_4041_; 
v_res_4041_ = l_Lean_TSyntax_getHygieneInfo(v_s_4040_);
lean_dec(v_s_4040_);
return v_res_4041_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(lean_object* v_sep_4042_, lean_object* v_a_4043_){
_start:
{
lean_object* v___x_4044_; 
v___x_4044_ = l_Lean_Syntax_SepArray_ofElems(v_sep_4042_, v_a_4043_);
return v___x_4044_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed(lean_object* v_sep_4045_, lean_object* v_a_4046_){
_start:
{
lean_object* v_res_4047_; 
v_res_4047_ = l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(v_sep_4045_, v_a_4046_);
lean_dec_ref(v_a_4046_);
return v_res_4047_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg(lean_object* v_sep_4048_){
_start:
{
lean_object* v___f_4049_; 
v___f_4049_ = lean_alloc_closure((void*)(l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4049_, 0, v_sep_4048_);
return v___f_4049_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(lean_object* v_k_4050_, lean_object* v_sep_4051_){
_start:
{
lean_object* v___f_4052_; 
v___f_4052_ = lean_alloc_closure((void*)(l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4052_, 0, v_sep_4051_);
return v___f_4052_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___boxed(lean_object* v_k_4053_, lean_object* v_sep_4054_){
_start:
{
lean_object* v_res_4055_; 
v_res_4055_ = l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(v_k_4053_, v_sep_4054_);
lean_dec(v_k_4053_);
return v_res_4055_;
}
}
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent(lean_object* v_s_4056_, lean_object* v_val_4057_, uint8_t v_canonical_4058_){
_start:
{
lean_object* v___x_4059_; lean_object* v_src_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v_imported_4063_; lean_object* v_ctx_4064_; lean_object* v_scopes_4065_; lean_object* v___x_4067_; uint8_t v_isShared_4068_; uint8_t v_isSharedCheck_4081_; 
v___x_4059_ = lean_unsigned_to_nat(0u);
v_src_4060_ = l_Lean_Syntax_getArg(v_s_4056_, v___x_4059_);
v___x_4061_ = l_Lean_Syntax_getId(v_src_4060_);
v___x_4062_ = l_Lean_extractMacroScopes(v___x_4061_);
v_imported_4063_ = lean_ctor_get(v___x_4062_, 1);
v_ctx_4064_ = lean_ctor_get(v___x_4062_, 2);
v_scopes_4065_ = lean_ctor_get(v___x_4062_, 3);
v_isSharedCheck_4081_ = !lean_is_exclusive(v___x_4062_);
if (v_isSharedCheck_4081_ == 0)
{
lean_object* v_unused_4082_; 
v_unused_4082_ = lean_ctor_get(v___x_4062_, 0);
lean_dec(v_unused_4082_);
v___x_4067_ = v___x_4062_;
v_isShared_4068_ = v_isSharedCheck_4081_;
goto v_resetjp_4066_;
}
else
{
lean_inc(v_scopes_4065_);
lean_inc(v_ctx_4064_);
lean_inc(v_imported_4063_);
lean_dec(v___x_4062_);
v___x_4067_ = lean_box(0);
v_isShared_4068_ = v_isSharedCheck_4081_;
goto v_resetjp_4066_;
}
v_resetjp_4066_:
{
lean_object* v___x_4069_; lean_object* v___x_4071_; 
v___x_4069_ = l_Lean_Name_eraseMacroScopes(v_val_4057_);
if (v_isShared_4068_ == 0)
{
lean_ctor_set(v___x_4067_, 0, v___x_4069_);
v___x_4071_ = v___x_4067_;
goto v_reusejp_4070_;
}
else
{
lean_object* v_reuseFailAlloc_4080_; 
v_reuseFailAlloc_4080_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4080_, 0, v___x_4069_);
lean_ctor_set(v_reuseFailAlloc_4080_, 1, v_imported_4063_);
lean_ctor_set(v_reuseFailAlloc_4080_, 2, v_ctx_4064_);
lean_ctor_set(v_reuseFailAlloc_4080_, 3, v_scopes_4065_);
v___x_4071_ = v_reuseFailAlloc_4080_;
goto v_reusejp_4070_;
}
v_reusejp_4070_:
{
lean_object* v_id_4072_; lean_object* v___x_4073_; uint8_t v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; 
v_id_4072_ = l_Lean_MacroScopesView_review(v___x_4071_);
v___x_4073_ = l_Lean_SourceInfo_fromRef(v_src_4060_, v_canonical_4058_);
lean_dec(v_src_4060_);
v___x_4074_ = 1;
v___x_4075_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_4057_, v___x_4074_);
v___x_4076_ = lean_string_utf8_byte_size(v___x_4075_);
v___x_4077_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4077_, 0, v___x_4075_);
lean_ctor_set(v___x_4077_, 1, v___x_4059_);
lean_ctor_set(v___x_4077_, 2, v___x_4076_);
v___x_4078_ = lean_box(0);
v___x_4079_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4079_, 0, v___x_4073_);
lean_ctor_set(v___x_4079_, 1, v___x_4077_);
lean_ctor_set(v___x_4079_, 2, v_id_4072_);
lean_ctor_set(v___x_4079_, 3, v___x_4078_);
return v___x_4079_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent___boxed(lean_object* v_s_4083_, lean_object* v_val_4084_, lean_object* v_canonical_4085_){
_start:
{
uint8_t v_canonical_boxed_4086_; lean_object* v_res_4087_; 
v_canonical_boxed_4086_ = lean_unbox(v_canonical_4085_);
v_res_4087_ = l_Lean_HygieneInfo_mkIdent(v_s_4083_, v_val_4084_, v_canonical_boxed_4086_);
lean_dec(v_s_4083_);
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0(lean_object* v_inst_4088_, lean_object* v_inst_4089_, lean_object* v_a_4090_){
_start:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; 
v___x_4091_ = lean_apply_1(v_inst_4088_, v_a_4090_);
v___x_4092_ = lean_apply_1(v_inst_4089_, v___x_4091_);
return v___x_4092_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg(lean_object* v_inst_4093_, lean_object* v_inst_4094_){
_start:
{
lean_object* v___f_4095_; 
v___f_4095_ = lean_alloc_closure((void*)(l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4095_, 0, v_inst_4093_);
lean_closure_set(v___f_4095_, 1, v_inst_4094_);
return v___f_4095_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(lean_object* v_00_u03b1_4096_, lean_object* v_k_4097_, lean_object* v_k_x27_4098_, lean_object* v_inst_4099_, lean_object* v_inst_4100_){
_start:
{
lean_object* v___f_4101_; 
v___f_4101_ = lean_alloc_closure((void*)(l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4101_, 0, v_inst_4099_);
lean_closure_set(v___f_4101_, 1, v_inst_4100_);
return v___f_4101_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___boxed(lean_object* v_00_u03b1_4102_, lean_object* v_k_4103_, lean_object* v_k_x27_4104_, lean_object* v_inst_4105_, lean_object* v_inst_4106_){
_start:
{
lean_object* v_res_4107_; 
v_res_4107_ = l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(v_00_u03b1_4102_, v_k_4103_, v_k_x27_4104_, v_inst_4105_, v_inst_4106_);
lean_dec(v_k_x27_4104_);
lean_dec(v_k_4103_);
return v_res_4107_;
}
}
static lean_object* _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4115_; lean_object* v___x_4116_; 
v___x_4115_ = ((lean_object*)(l_Lean_instQuoteBoolMkStr1___lam__0___closed__2));
v___x_4116_ = l_Lean_mkCIdent(v___x_4115_);
return v___x_4116_;
}
}
static lean_object* _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__6(void){
_start:
{
lean_object* v___x_4121_; lean_object* v___x_4122_; 
v___x_4121_ = ((lean_object*)(l_Lean_instQuoteBoolMkStr1___lam__0___closed__5));
v___x_4122_ = l_Lean_mkCIdent(v___x_4121_);
return v___x_4122_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0(uint8_t v_x_4123_){
_start:
{
if (v_x_4123_ == 0)
{
lean_object* v___x_4124_; 
v___x_4124_ = lean_obj_once(&l_Lean_instQuoteBoolMkStr1___lam__0___closed__3, &l_Lean_instQuoteBoolMkStr1___lam__0___closed__3_once, _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__3);
return v___x_4124_;
}
else
{
lean_object* v___x_4125_; 
v___x_4125_ = lean_obj_once(&l_Lean_instQuoteBoolMkStr1___lam__0___closed__6, &l_Lean_instQuoteBoolMkStr1___lam__0___closed__6_once, _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__6);
return v___x_4125_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___boxed(lean_object* v_x_4126_){
_start:
{
uint8_t v_x_85__boxed_4127_; lean_object* v_res_4128_; 
v_x_85__boxed_4127_ = lean_unbox(v_x_4126_);
v_res_4128_ = l_Lean_instQuoteBoolMkStr1___lam__0(v_x_85__boxed_4127_);
return v_res_4128_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0(uint32_t v_val_4131_){
_start:
{
lean_object* v___x_4132_; lean_object* v___x_4133_; 
v___x_4132_ = lean_box(2);
v___x_4133_ = l_Lean_Syntax_mkCharLit(v_val_4131_, v___x_4132_);
return v___x_4133_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0___boxed(lean_object* v_val_4134_){
_start:
{
uint32_t v_val_boxed_4135_; lean_object* v_res_4136_; 
v_val_boxed_4135_ = lean_unbox_uint32(v_val_4134_);
lean_dec(v_val_4134_);
v_res_4136_ = l_Lean_instQuoteCharCharLitKind___lam__0(v_val_boxed_4135_);
return v_res_4136_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteStringStrLitKind___lam__0(lean_object* v_val_4139_){
_start:
{
lean_object* v___x_4140_; lean_object* v___x_4141_; 
v___x_4140_ = lean_box(2);
v___x_4141_ = l_Lean_Syntax_mkStrLit(v_val_4139_, v___x_4140_);
return v___x_4141_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0(lean_object* v_n_4144_){
_start:
{
lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; 
v___x_4145_ = l_Nat_reprFast(v_n_4144_);
v___x_4146_ = lean_box(2);
v___x_4147_ = l_Lean_Syntax_mkNumLit(v___x_4145_, v___x_4146_);
return v___x_4147_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0___boxed(lean_object* v_n_4148_){
_start:
{
lean_object* v_res_4149_; 
v_res_4149_ = l_Lean_instQuoteNatNumLitKind___lam__0(v_n_4148_);
lean_dec(v_n_4148_);
return v_res_4149_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteRawMkStr1___lam__0(lean_object* v_s_4157_){
_start:
{
lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; 
v___x_4158_ = ((lean_object*)(l_Lean_instQuoteRawMkStr1___lam__0___closed__2));
v___x_4159_ = lean_substring_tostring(v_s_4157_);
v___x_4160_ = lean_box(2);
v___x_4161_ = l_Lean_Syntax_mkStrLit(v___x_4159_, v___x_4160_);
v___x_4162_ = lean_unsigned_to_nat(1u);
v___x_4163_ = lean_mk_empty_array_with_capacity(v___x_4162_);
v___x_4164_ = lean_array_push(v___x_4163_, v___x_4161_);
v___x_4165_ = l_Lean_Syntax_mkCApp(v___x_4158_, v___x_4164_);
return v___x_4165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_object* v_acc_4168_, lean_object* v_x_4169_){
_start:
{
switch(lean_obj_tag(v_x_4169_))
{
case 0:
{
uint8_t v___x_4170_; 
v___x_4170_ = l_List_isEmpty___redArg(v_acc_4168_);
if (v___x_4170_ == 0)
{
lean_object* v___x_4171_; 
v___x_4171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4171_, 0, v_acc_4168_);
return v___x_4171_;
}
else
{
lean_object* v___x_4172_; 
lean_dec(v_acc_4168_);
v___x_4172_ = lean_box(0);
return v___x_4172_;
}
}
case 1:
{
lean_object* v_pre_4173_; lean_object* v_str_4174_; lean_object* v_val_4176_; lean_object* v___x_4179_; lean_object* v___x_4180_; uint8_t v___x_4181_; 
v_pre_4173_ = lean_ctor_get(v_x_4169_, 0);
lean_inc(v_pre_4173_);
v_str_4174_ = lean_ctor_get(v_x_4169_, 1);
lean_inc_ref(v_str_4174_);
lean_dec_ref_known(v_x_4169_, 2);
v___x_4179_ = lean_unsigned_to_nat(0u);
v___x_4180_ = lean_string_utf8_byte_size(v_str_4174_);
v___x_4181_ = lean_nat_dec_lt(v___x_4179_, v___x_4180_);
if (v___x_4181_ == 0)
{
lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; 
v___x_4182_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_4183_ = lean_string_append(v___x_4182_, v_str_4174_);
lean_dec_ref(v_str_4174_);
v___x_4184_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_4185_ = lean_string_append(v___x_4183_, v___x_4184_);
v_val_4176_ = v___x_4185_;
goto v___jp_4175_;
}
else
{
lean_object* v___f_4186_; lean_object* v___f_4194_; uint32_t v___y_4201_; uint32_t v___y_4206_; uint8_t v_c_4220_; uint8_t v___x_4229_; uint8_t v___x_4230_; 
v___f_4186_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__0));
v___f_4194_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__1));
v_c_4220_ = lean_string_get_byte_fast(v_str_4174_, v___x_4179_);
v___x_4229_ = 97;
v___x_4230_ = lean_uint8_dec_le(v___x_4229_, v_c_4220_);
if (v___x_4230_ == 0)
{
goto v___jp_4224_;
}
else
{
uint8_t v___x_4231_; uint8_t v___x_4232_; 
v___x_4231_ = 122;
v___x_4232_ = lean_uint8_dec_le(v_c_4220_, v___x_4231_);
if (v___x_4232_ == 0)
{
goto v___jp_4224_;
}
else
{
goto v___jp_4217_;
}
}
v___jp_4187_:
{
uint8_t v___x_4188_; 
lean_inc_ref(v_str_4174_);
v___x_4188_ = lean_string_any(v_str_4174_, v___f_4186_);
if (v___x_4188_ == 0)
{
lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; 
v___x_4189_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_4190_ = lean_string_append(v___x_4189_, v_str_4174_);
lean_dec_ref(v_str_4174_);
v___x_4191_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_4192_ = lean_string_append(v___x_4190_, v___x_4191_);
v_val_4176_ = v___x_4192_;
goto v___jp_4175_;
}
else
{
lean_object* v___x_4193_; 
lean_dec_ref(v_str_4174_);
lean_dec(v_pre_4173_);
lean_dec(v_acc_4168_);
v___x_4193_ = lean_box(0);
return v___x_4193_;
}
}
v___jp_4195_:
{
lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; uint8_t v___x_4199_; 
lean_inc_ref(v_str_4174_);
v___x_4196_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4196_, 0, v_str_4174_);
lean_ctor_set(v___x_4196_, 1, v___x_4179_);
lean_ctor_set(v___x_4196_, 2, v___x_4180_);
v___x_4197_ = lean_unsigned_to_nat(1u);
v___x_4198_ = lean_substring_drop(v___x_4196_, v___x_4197_);
v___x_4199_ = lean_substring_all(v___x_4198_, v___f_4194_);
if (v___x_4199_ == 0)
{
goto v___jp_4187_;
}
else
{
v_val_4176_ = v_str_4174_;
goto v___jp_4175_;
}
}
v___jp_4200_:
{
uint32_t v___x_4202_; uint8_t v___x_4203_; 
v___x_4202_ = 95;
v___x_4203_ = lean_uint32_dec_eq(v___y_4201_, v___x_4202_);
if (v___x_4203_ == 0)
{
uint8_t v___x_4204_; 
v___x_4204_ = l_Lean_isLetterLike(v___y_4201_);
if (v___x_4204_ == 0)
{
goto v___jp_4187_;
}
else
{
goto v___jp_4195_;
}
}
else
{
goto v___jp_4195_;
}
}
v___jp_4205_:
{
uint32_t v___x_4207_; uint8_t v___x_4208_; 
v___x_4207_ = 97;
v___x_4208_ = lean_uint32_dec_le(v___x_4207_, v___y_4206_);
if (v___x_4208_ == 0)
{
v___y_4201_ = v___y_4206_;
goto v___jp_4200_;
}
else
{
uint32_t v___x_4209_; uint8_t v___x_4210_; 
v___x_4209_ = 122;
v___x_4210_ = lean_uint32_dec_le(v___y_4206_, v___x_4209_);
if (v___x_4210_ == 0)
{
v___y_4201_ = v___y_4206_;
goto v___jp_4200_;
}
else
{
goto v___jp_4195_;
}
}
}
v___jp_4211_:
{
uint32_t v___x_4212_; uint32_t v___x_4213_; uint8_t v___x_4214_; 
v___x_4212_ = lean_string_utf8_get(v_str_4174_, v___x_4179_);
v___x_4213_ = 65;
v___x_4214_ = lean_uint32_dec_le(v___x_4213_, v___x_4212_);
if (v___x_4214_ == 0)
{
v___y_4206_ = v___x_4212_;
goto v___jp_4205_;
}
else
{
uint32_t v___x_4215_; uint8_t v___x_4216_; 
v___x_4215_ = 90;
v___x_4216_ = lean_uint32_dec_le(v___x_4212_, v___x_4215_);
if (v___x_4216_ == 0)
{
v___y_4206_ = v___x_4212_;
goto v___jp_4205_;
}
else
{
goto v___jp_4195_;
}
}
}
v___jp_4217_:
{
lean_object* v___x_4218_; uint8_t v___x_4219_; 
v___x_4218_ = lean_unsigned_to_nat(1u);
v___x_4219_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_str_4174_, v___x_4218_);
if (v___x_4219_ == 0)
{
goto v___jp_4211_;
}
else
{
v_val_4176_ = v_str_4174_;
goto v___jp_4175_;
}
}
v___jp_4221_:
{
uint8_t v___x_4222_; uint8_t v___x_4223_; 
v___x_4222_ = 95;
v___x_4223_ = lean_uint8_dec_eq(v_c_4220_, v___x_4222_);
if (v___x_4223_ == 0)
{
goto v___jp_4211_;
}
else
{
goto v___jp_4217_;
}
}
v___jp_4224_:
{
uint8_t v___x_4225_; uint8_t v___x_4226_; 
v___x_4225_ = 65;
v___x_4226_ = lean_uint8_dec_le(v___x_4225_, v_c_4220_);
if (v___x_4226_ == 0)
{
goto v___jp_4221_;
}
else
{
uint8_t v___x_4227_; uint8_t v___x_4228_; 
v___x_4227_ = 90;
v___x_4228_ = lean_uint8_dec_le(v_c_4220_, v___x_4227_);
if (v___x_4228_ == 0)
{
goto v___jp_4221_;
}
else
{
goto v___jp_4217_;
}
}
}
}
v___jp_4175_:
{
lean_object* v___x_4177_; 
v___x_4177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4177_, 0, v_val_4176_);
lean_ctor_set(v___x_4177_, 1, v_acc_4168_);
v_acc_4168_ = v___x_4177_;
v_x_4169_ = v_pre_4173_;
goto _start;
}
}
default: 
{
lean_object* v___x_4233_; 
lean_dec_ref_known(v_x_4169_, 2);
lean_dec(v_acc_4168_);
v___x_4233_ = lean_box(0);
return v___x_4233_;
}
}
}
}
static lean_object* _init_l_Lean_quoteNameMk___closed__3(void){
_start:
{
lean_object* v___x_4240_; lean_object* v___x_4241_; 
v___x_4240_ = ((lean_object*)(l_Lean_quoteNameMk___closed__2));
v___x_4241_ = l_Lean_mkCIdent(v___x_4240_);
return v___x_4241_;
}
}
LEAN_EXPORT lean_object* l_Lean_quoteNameMk(lean_object* v_x_4252_){
_start:
{
switch(lean_obj_tag(v_x_4252_))
{
case 0:
{
lean_object* v___x_4253_; 
v___x_4253_ = lean_obj_once(&l_Lean_quoteNameMk___closed__3, &l_Lean_quoteNameMk___closed__3_once, _init_l_Lean_quoteNameMk___closed__3);
return v___x_4253_;
}
case 1:
{
lean_object* v_pre_4254_; lean_object* v_str_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; 
v_pre_4254_ = lean_ctor_get(v_x_4252_, 0);
lean_inc(v_pre_4254_);
v_str_4255_ = lean_ctor_get(v_x_4252_, 1);
lean_inc_ref(v_str_4255_);
lean_dec_ref_known(v_x_4252_, 2);
v___x_4256_ = ((lean_object*)(l_Lean_quoteNameMk___closed__5));
v___x_4257_ = l_Lean_quoteNameMk(v_pre_4254_);
v___x_4258_ = lean_box(2);
v___x_4259_ = l_Lean_Syntax_mkStrLit(v_str_4255_, v___x_4258_);
v___x_4260_ = lean_unsigned_to_nat(2u);
v___x_4261_ = lean_mk_empty_array_with_capacity(v___x_4260_);
v___x_4262_ = lean_array_push(v___x_4261_, v___x_4257_);
v___x_4263_ = lean_array_push(v___x_4262_, v___x_4259_);
v___x_4264_ = l_Lean_Syntax_mkCApp(v___x_4256_, v___x_4263_);
return v___x_4264_;
}
default: 
{
lean_object* v_pre_4265_; lean_object* v_i_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; lean_object* v___x_4276_; 
v_pre_4265_ = lean_ctor_get(v_x_4252_, 0);
lean_inc(v_pre_4265_);
v_i_4266_ = lean_ctor_get(v_x_4252_, 1);
lean_inc(v_i_4266_);
lean_dec_ref_known(v_x_4252_, 2);
v___x_4267_ = ((lean_object*)(l_Lean_quoteNameMk___closed__7));
v___x_4268_ = l_Lean_quoteNameMk(v_pre_4265_);
v___x_4269_ = l_Nat_reprFast(v_i_4266_);
lean_dec(v_i_4266_);
v___x_4270_ = lean_box(2);
v___x_4271_ = l_Lean_Syntax_mkNumLit(v___x_4269_, v___x_4270_);
v___x_4272_ = lean_unsigned_to_nat(2u);
v___x_4273_ = lean_mk_empty_array_with_capacity(v___x_4272_);
v___x_4274_ = lean_array_push(v___x_4273_, v___x_4268_);
v___x_4275_ = lean_array_push(v___x_4274_, v___x_4271_);
v___x_4276_ = l_Lean_Syntax_mkCApp(v___x_4267_, v___x_4275_);
return v___x_4276_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___private__1(lean_object* v_n_4283_){
_start:
{
lean_object* v___x_4284_; lean_object* v___x_4285_; 
v___x_4284_ = lean_box(0);
lean_inc(v_n_4283_);
v___x_4285_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_4284_, v_n_4283_);
if (lean_obj_tag(v___x_4285_) == 0)
{
lean_object* v___x_4286_; 
v___x_4286_ = l_Lean_quoteNameMk(v_n_4283_);
return v___x_4286_;
}
else
{
lean_object* v_val_4287_; lean_object* v___x_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; 
lean_dec(v_n_4283_);
v_val_4287_ = lean_ctor_get(v___x_4285_, 0);
lean_inc(v_val_4287_);
lean_dec_ref_known(v___x_4285_, 1);
v___x_4288_ = ((lean_object*)(l_Lean_instQuoteNameMkStr1___private__1___closed__1));
v___x_4289_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__2));
v___x_4290_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_4291_ = lean_string_intercalate(v___x_4290_, v_val_4287_);
v___x_4292_ = lean_string_append(v___x_4289_, v___x_4291_);
lean_dec_ref(v___x_4291_);
v___x_4293_ = lean_box(2);
v___x_4294_ = l_Lean_Syntax_mkNameLit(v___x_4292_, v___x_4293_);
v___x_4295_ = lean_unsigned_to_nat(1u);
v___x_4296_ = lean_mk_empty_array_with_capacity(v___x_4295_);
v___x_4297_ = lean_array_push(v___x_4296_, v___x_4294_);
v___x_4298_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4293_);
lean_ctor_set(v___x_4298_, 1, v___x_4288_);
lean_ctor_set(v___x_4298_, 2, v___x_4297_);
return v___x_4298_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___lam__0(lean_object* v_n_4299_){
_start:
{
lean_object* v___x_4300_; lean_object* v___x_4301_; 
v___x_4300_ = lean_box(0);
lean_inc(v_n_4299_);
v___x_4301_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_4300_, v_n_4299_);
if (lean_obj_tag(v___x_4301_) == 0)
{
lean_object* v___x_4302_; 
v___x_4302_ = l_Lean_quoteNameMk(v_n_4299_);
return v___x_4302_;
}
else
{
lean_object* v_val_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; 
lean_dec(v_n_4299_);
v_val_4303_ = lean_ctor_get(v___x_4301_, 0);
lean_inc(v_val_4303_);
lean_dec_ref_known(v___x_4301_, 1);
v___x_4304_ = ((lean_object*)(l_Lean_instQuoteNameMkStr1___private__1___closed__1));
v___x_4305_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__2));
v___x_4306_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_4307_ = lean_string_intercalate(v___x_4306_, v_val_4303_);
v___x_4308_ = lean_string_append(v___x_4305_, v___x_4307_);
lean_dec_ref(v___x_4307_);
v___x_4309_ = lean_box(2);
v___x_4310_ = l_Lean_Syntax_mkNameLit(v___x_4308_, v___x_4309_);
v___x_4311_ = lean_unsigned_to_nat(1u);
v___x_4312_ = lean_mk_empty_array_with_capacity(v___x_4311_);
v___x_4313_ = lean_array_push(v___x_4312_, v___x_4310_);
v___x_4314_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4314_, 0, v___x_4309_);
lean_ctor_set(v___x_4314_, 1, v___x_4304_);
lean_ctor_set(v___x_4314_, 2, v___x_4313_);
return v___x_4314_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg___lam__0(lean_object* v_inst_4322_, lean_object* v_inst_4323_, lean_object* v_x_4324_){
_start:
{
lean_object* v_fst_4325_; lean_object* v_snd_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; 
v_fst_4325_ = lean_ctor_get(v_x_4324_, 0);
lean_inc(v_fst_4325_);
v_snd_4326_ = lean_ctor_get(v_x_4324_, 1);
lean_inc(v_snd_4326_);
lean_dec_ref(v_x_4324_);
v___x_4327_ = ((lean_object*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2));
v___x_4328_ = lean_apply_1(v_inst_4322_, v_fst_4325_);
v___x_4329_ = lean_apply_1(v_inst_4323_, v_snd_4326_);
v___x_4330_ = lean_unsigned_to_nat(2u);
v___x_4331_ = lean_mk_empty_array_with_capacity(v___x_4330_);
v___x_4332_ = lean_array_push(v___x_4331_, v___x_4328_);
v___x_4333_ = lean_array_push(v___x_4332_, v___x_4329_);
v___x_4334_ = l_Lean_Syntax_mkCApp(v___x_4327_, v___x_4333_);
return v___x_4334_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg(lean_object* v_inst_4335_, lean_object* v_inst_4336_){
_start:
{
lean_object* v___f_4337_; 
v___f_4337_ = lean_alloc_closure((void*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4337_, 0, v_inst_4335_);
lean_closure_set(v___f_4337_, 1, v_inst_4336_);
return v___f_4337_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1(lean_object* v_00_u03b1_4338_, lean_object* v_00_u03b2_4339_, lean_object* v_inst_4340_, lean_object* v_inst_4341_){
_start:
{
lean_object* v___f_4342_; 
v___f_4342_ = lean_alloc_closure((void*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4342_, 0, v_inst_4340_);
lean_closure_set(v___f_4342_, 1, v_inst_4341_);
return v___f_4342_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3(void){
_start:
{
lean_object* v___x_4348_; lean_object* v___x_4349_; 
v___x_4348_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2));
v___x_4349_ = l_Lean_mkCIdent(v___x_4348_);
return v___x_4349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(lean_object* v_inst_4354_, lean_object* v_x_4355_){
_start:
{
if (lean_obj_tag(v_x_4355_) == 0)
{
lean_object* v___x_4356_; 
lean_dec_ref(v_inst_4354_);
v___x_4356_ = lean_obj_once(&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3, &l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3_once, _init_l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3);
return v___x_4356_;
}
else
{
lean_object* v_head_4357_; lean_object* v_tail_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; 
v_head_4357_ = lean_ctor_get(v_x_4355_, 0);
lean_inc(v_head_4357_);
v_tail_4358_ = lean_ctor_get(v_x_4355_, 1);
lean_inc(v_tail_4358_);
lean_dec_ref_known(v_x_4355_, 2);
v___x_4359_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5));
lean_inc_ref(v_inst_4354_);
v___x_4360_ = lean_apply_1(v_inst_4354_, v_head_4357_);
v___x_4361_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4354_, v_tail_4358_);
v___x_4362_ = lean_unsigned_to_nat(2u);
v___x_4363_ = lean_mk_empty_array_with_capacity(v___x_4362_);
v___x_4364_ = lean_array_push(v___x_4363_, v___x_4360_);
v___x_4365_ = lean_array_push(v___x_4364_, v___x_4361_);
v___x_4366_ = l_Lean_Syntax_mkCApp(v___x_4359_, v___x_4365_);
return v___x_4366_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList(lean_object* v_00_u03b1_4367_, lean_object* v_inst_4368_, lean_object* v_x_4369_){
_start:
{
lean_object* v___x_4370_; 
v___x_4370_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4368_, v_x_4369_);
return v___x_4370_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1___redArg(lean_object* v_inst_4371_, lean_object* v_a_4372_){
_start:
{
lean_object* v___x_4373_; 
v___x_4373_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4371_, v_a_4372_);
return v___x_4373_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1(lean_object* v_00_u03b1_4374_, lean_object* v_inst_4375_, lean_object* v_a_4376_){
_start:
{
lean_object* v___x_4377_; 
v___x_4377_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4375_, v_a_4376_);
return v___x_4377_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___redArg(lean_object* v_inst_4378_){
_start:
{
lean_object* v___x_4379_; 
v___x_4379_ = lean_alloc_closure((void*)(l_Lean_instQuoteListMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4379_, 0, lean_box(0));
lean_closure_set(v___x_4379_, 1, v_inst_4378_);
return v___x_4379_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1(lean_object* v_00_u03b1_4380_, lean_object* v_inst_4381_){
_start:
{
lean_object* v___x_4382_; 
v___x_4382_ = lean_alloc_closure((void*)(l_Lean_instQuoteListMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4382_, 0, lean_box(0));
lean_closure_set(v___x_4382_, 1, v_inst_4381_);
return v___x_4382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(lean_object* v_inst_4385_, lean_object* v_xs_4386_, lean_object* v_i_4387_, lean_object* v_args_4388_){
_start:
{
lean_object* v___x_4389_; uint8_t v___x_4390_; 
v___x_4389_ = lean_array_get_size(v_xs_4386_);
v___x_4390_ = lean_nat_dec_lt(v_i_4387_, v___x_4389_);
if (v___x_4390_ == 0)
{
lean_object* v___x_4391_; lean_object* v___x_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; lean_object* v___x_4396_; 
lean_dec(v_i_4387_);
lean_dec_ref(v_inst_4385_);
v___x_4391_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__0));
v___x_4392_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__1));
v___x_4393_ = l_Nat_reprFast(v___x_4389_);
v___x_4394_ = lean_string_append(v___x_4392_, v___x_4393_);
lean_dec_ref(v___x_4393_);
v___x_4395_ = l_Lean_Name_mkStr2(v___x_4391_, v___x_4394_);
v___x_4396_ = l_Lean_Syntax_mkCApp(v___x_4395_, v_args_4388_);
return v___x_4396_;
}
else
{
lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4400_; lean_object* v___x_4401_; 
v___x_4397_ = lean_unsigned_to_nat(1u);
v___x_4398_ = lean_nat_add(v_i_4387_, v___x_4397_);
v___x_4399_ = lean_array_fget_borrowed(v_xs_4386_, v_i_4387_);
lean_dec(v_i_4387_);
lean_inc_ref(v_inst_4385_);
lean_inc(v___x_4399_);
v___x_4400_ = lean_apply_1(v_inst_4385_, v___x_4399_);
v___x_4401_ = lean_array_push(v_args_4388_, v___x_4400_);
v_i_4387_ = v___x_4398_;
v_args_4388_ = v___x_4401_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___boxed(lean_object* v_inst_4403_, lean_object* v_xs_4404_, lean_object* v_i_4405_, lean_object* v_args_4406_){
_start:
{
lean_object* v_res_4407_; 
v_res_4407_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4403_, v_xs_4404_, v_i_4405_, v_args_4406_);
lean_dec_ref(v_xs_4404_);
return v_res_4407_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go(lean_object* v_00_u03b1_4408_, lean_object* v_inst_4409_, lean_object* v_xs_4410_, lean_object* v_i_4411_, lean_object* v_args_4412_){
_start:
{
lean_object* v___x_4413_; 
v___x_4413_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4409_, v_xs_4410_, v_i_4411_, v_args_4412_);
return v___x_4413_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___boxed(lean_object* v_00_u03b1_4414_, lean_object* v_inst_4415_, lean_object* v_xs_4416_, lean_object* v_i_4417_, lean_object* v_args_4418_){
_start:
{
lean_object* v_res_4419_; 
v_res_4419_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go(v_00_u03b1_4414_, v_inst_4415_, v_xs_4416_, v_i_4417_, v_args_4418_);
lean_dec_ref(v_xs_4416_);
return v_res_4419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(lean_object* v_inst_4424_, lean_object* v_xs_4425_){
_start:
{
lean_object* v___x_4426_; lean_object* v___x_4427_; uint8_t v___x_4428_; 
v___x_4426_ = lean_array_get_size(v_xs_4425_);
v___x_4427_ = lean_unsigned_to_nat(8u);
v___x_4428_ = lean_nat_dec_le(v___x_4426_, v___x_4427_);
if (v___x_4428_ == 0)
{
lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; 
v___x_4429_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1));
v___x_4430_ = lean_array_to_list(v_xs_4425_);
v___x_4431_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4424_, v___x_4430_);
v___x_4432_ = lean_unsigned_to_nat(1u);
v___x_4433_ = lean_mk_empty_array_with_capacity(v___x_4432_);
v___x_4434_ = lean_array_push(v___x_4433_, v___x_4431_);
v___x_4435_ = l_Lean_Syntax_mkCApp(v___x_4429_, v___x_4434_);
return v___x_4435_;
}
else
{
lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; 
v___x_4436_ = lean_unsigned_to_nat(0u);
v___x_4437_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4438_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4424_, v_xs_4425_, v___x_4436_, v___x_4437_);
lean_dec_ref(v_xs_4425_);
return v___x_4438_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray(lean_object* v_00_u03b1_4439_, lean_object* v_inst_4440_, lean_object* v_xs_4441_){
_start:
{
lean_object* v___x_4442_; 
v___x_4442_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4440_, v_xs_4441_);
return v___x_4442_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1___redArg(lean_object* v_inst_4443_, lean_object* v_xs_4444_){
_start:
{
lean_object* v___x_4445_; 
v___x_4445_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4443_, v_xs_4444_);
return v___x_4445_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1(lean_object* v_00_u03b1_4446_, lean_object* v_inst_4447_, lean_object* v_xs_4448_){
_start:
{
lean_object* v___x_4449_; 
v___x_4449_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4447_, v_xs_4448_);
return v___x_4449_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___redArg(lean_object* v_inst_4450_){
_start:
{
lean_object* v___x_4451_; 
v___x_4451_ = lean_alloc_closure((void*)(l_Lean_instQuoteArrayMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4451_, 0, lean_box(0));
lean_closure_set(v___x_4451_, 1, v_inst_4450_);
return v___x_4451_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1(lean_object* v_00_u03b1_4452_, lean_object* v_inst_4453_){
_start:
{
lean_object* v___x_4454_; 
v___x_4454_ = lean_alloc_closure((void*)(l_Lean_instQuoteArrayMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4454_, 0, lean_box(0));
lean_closure_set(v___x_4454_, 1, v_inst_4453_);
return v___x_4454_;
}
}
static lean_object* _init_l_Lean_Option_hasQuote___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4460_; lean_object* v___x_4461_; 
v___x_4460_ = ((lean_object*)(l_Lean_Option_hasQuote___redArg___lam__0___closed__2));
v___x_4461_ = l_Lean_mkIdent(v___x_4460_);
return v___x_4461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg___lam__0(lean_object* v_inst_4466_, lean_object* v_x_4467_){
_start:
{
if (lean_obj_tag(v_x_4467_) == 0)
{
lean_object* v___x_4468_; 
lean_dec_ref(v_inst_4466_);
v___x_4468_ = lean_obj_once(&l_Lean_Option_hasQuote___redArg___lam__0___closed__3, &l_Lean_Option_hasQuote___redArg___lam__0___closed__3_once, _init_l_Lean_Option_hasQuote___redArg___lam__0___closed__3);
return v___x_4468_;
}
else
{
lean_object* v_val_4469_; lean_object* v___x_4470_; lean_object* v___x_4471_; lean_object* v___x_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v___x_4475_; 
v_val_4469_ = lean_ctor_get(v_x_4467_, 0);
lean_inc(v_val_4469_);
lean_dec_ref_known(v_x_4467_, 1);
v___x_4470_ = ((lean_object*)(l_Lean_Option_hasQuote___redArg___lam__0___closed__5));
v___x_4471_ = lean_apply_1(v_inst_4466_, v_val_4469_);
v___x_4472_ = lean_unsigned_to_nat(1u);
v___x_4473_ = lean_mk_empty_array_with_capacity(v___x_4472_);
v___x_4474_ = lean_array_push(v___x_4473_, v___x_4471_);
v___x_4475_ = l_Lean_Syntax_mkCApp(v___x_4470_, v___x_4474_);
return v___x_4475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg(lean_object* v_inst_4476_){
_start:
{
lean_object* v___f_4477_; 
v___f_4477_ = lean_alloc_closure((void*)(l_Lean_Option_hasQuote___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4477_, 0, v_inst_4476_);
return v___f_4477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote(lean_object* v_00_u03b1_4478_, lean_object* v_inst_4479_){
_start:
{
lean_object* v___f_4480_; 
v___f_4480_ = lean_alloc_closure((void*)(l_Lean_Option_hasQuote___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4480_, 0, v_inst_4479_);
return v___f_4480_;
}
}
LEAN_EXPORT uint8_t l_Lean_evalPrec___lam__0(lean_object* v_k_4481_){
_start:
{
lean_object* v___x_4482_; uint8_t v___x_4483_; 
v___x_4482_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__4));
v___x_4483_ = lean_name_eq(v_k_4481_, v___x_4482_);
if (v___x_4483_ == 0)
{
uint8_t v___x_4484_; 
v___x_4484_ = 1;
return v___x_4484_;
}
else
{
uint8_t v___x_4485_; 
v___x_4485_ = 0;
return v___x_4485_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec___lam__0___boxed(lean_object* v_k_4486_){
_start:
{
uint8_t v_res_4487_; lean_object* v_r_4488_; 
v_res_4487_ = l_Lean_evalPrec___lam__0(v_k_4486_);
lean_dec(v_k_4486_);
v_r_4488_ = lean_box(v_res_4487_);
return v_r_4488_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec(lean_object* v_stx_4491_, lean_object* v_a_4492_, lean_object* v_a_4493_){
_start:
{
lean_object* v_methods_4494_; lean_object* v_quotContext_4495_; lean_object* v_currMacroScope_4496_; lean_object* v_currRecDepth_4497_; lean_object* v_maxRecDepth_4498_; lean_object* v_ref_4499_; lean_object* v___f_4500_; lean_object* v_methods_4502_; lean_object* v_quotContext_4503_; lean_object* v_currMacroScope_4504_; lean_object* v_currRecDepth_4505_; lean_object* v_maxRecDepth_4506_; lean_object* v_ref_4507_; lean_object* v___y_4508_; lean_object* v___x_4536_; uint8_t v___x_4537_; 
v_methods_4494_ = lean_ctor_get(v_a_4492_, 0);
v_quotContext_4495_ = lean_ctor_get(v_a_4492_, 1);
v_currMacroScope_4496_ = lean_ctor_get(v_a_4492_, 2);
v_currRecDepth_4497_ = lean_ctor_get(v_a_4492_, 3);
v_maxRecDepth_4498_ = lean_ctor_get(v_a_4492_, 4);
v_ref_4499_ = lean_ctor_get(v_a_4492_, 5);
v___f_4500_ = ((lean_object*)(l_Lean_evalPrec___closed__0));
v___x_4536_ = lean_unsigned_to_nat(0u);
v___x_4537_ = lean_nat_dec_eq(v_maxRecDepth_4498_, v___x_4536_);
if (v___x_4537_ == 0)
{
uint8_t v___x_4538_; 
v___x_4538_ = lean_nat_dec_eq(v_currRecDepth_4497_, v_maxRecDepth_4498_);
if (v___x_4538_ == 0)
{
v_methods_4502_ = v_methods_4494_;
v_quotContext_4503_ = v_quotContext_4495_;
v_currMacroScope_4504_ = v_currMacroScope_4496_;
v_currRecDepth_4505_ = v_currRecDepth_4497_;
v_maxRecDepth_4506_ = v_maxRecDepth_4498_;
v_ref_4507_ = v_ref_4499_;
v___y_4508_ = v_a_4493_;
goto v___jp_4501_;
}
else
{
lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; 
v___x_4539_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_4540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4540_, 0, v_stx_4491_);
lean_ctor_set(v___x_4540_, 1, v___x_4539_);
v___x_4541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4541_, 0, v___x_4540_);
lean_ctor_set(v___x_4541_, 1, v_a_4493_);
return v___x_4541_;
}
}
else
{
v_methods_4502_ = v_methods_4494_;
v_quotContext_4503_ = v_quotContext_4495_;
v_currMacroScope_4504_ = v_currMacroScope_4496_;
v_currRecDepth_4505_ = v_currRecDepth_4497_;
v_maxRecDepth_4506_ = v_maxRecDepth_4498_;
v_ref_4507_ = v_ref_4499_;
v___y_4508_ = v_a_4493_;
goto v___jp_4501_;
}
v___jp_4501_:
{
lean_object* v___x_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; lean_object* v___x_4512_; 
v___x_4509_ = lean_unsigned_to_nat(1u);
v___x_4510_ = lean_nat_add(v_currRecDepth_4505_, v___x_4509_);
lean_inc(v_ref_4507_);
lean_inc(v_maxRecDepth_4506_);
lean_inc(v_currMacroScope_4504_);
lean_inc(v_quotContext_4503_);
lean_inc(v_methods_4502_);
v___x_4511_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4511_, 0, v_methods_4502_);
lean_ctor_set(v___x_4511_, 1, v_quotContext_4503_);
lean_ctor_set(v___x_4511_, 2, v_currMacroScope_4504_);
lean_ctor_set(v___x_4511_, 3, v___x_4510_);
lean_ctor_set(v___x_4511_, 4, v_maxRecDepth_4506_);
lean_ctor_set(v___x_4511_, 5, v_ref_4507_);
lean_inc_ref(v___x_4511_);
v___x_4512_ = l_Lean_expandMacros(v_stx_4491_, v___f_4500_, v___x_4511_, v___y_4508_);
if (lean_obj_tag(v___x_4512_) == 0)
{
lean_object* v_a_4513_; lean_object* v_a_4514_; lean_object* v___x_4516_; uint8_t v_isShared_4517_; uint8_t v_isSharedCheck_4526_; 
v_a_4513_ = lean_ctor_get(v___x_4512_, 0);
v_a_4514_ = lean_ctor_get(v___x_4512_, 1);
v_isSharedCheck_4526_ = !lean_is_exclusive(v___x_4512_);
if (v_isSharedCheck_4526_ == 0)
{
v___x_4516_ = v___x_4512_;
v_isShared_4517_ = v_isSharedCheck_4526_;
goto v_resetjp_4515_;
}
else
{
lean_inc(v_a_4514_);
lean_inc(v_a_4513_);
lean_dec(v___x_4512_);
v___x_4516_ = lean_box(0);
v_isShared_4517_ = v_isSharedCheck_4526_;
goto v_resetjp_4515_;
}
v_resetjp_4515_:
{
lean_object* v___x_4518_; uint8_t v___x_4519_; 
v___x_4518_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
lean_inc(v_a_4513_);
v___x_4519_ = l_Lean_Syntax_isOfKind(v_a_4513_, v___x_4518_);
if (v___x_4519_ == 0)
{
lean_object* v___x_4520_; lean_object* v___x_4521_; 
lean_del_object(v___x_4516_);
v___x_4520_ = ((lean_object*)(l_Lean_evalPrec___closed__1));
v___x_4521_ = l_Lean_Macro_throwErrorAt___redArg(v_a_4513_, v___x_4520_, v___x_4511_, v_a_4514_);
lean_dec_ref_known(v___x_4511_, 6);
lean_dec(v_a_4513_);
return v___x_4521_;
}
else
{
lean_object* v___x_4522_; lean_object* v___x_4524_; 
lean_dec_ref_known(v___x_4511_, 6);
v___x_4522_ = l_Lean_TSyntax_getNat(v_a_4513_);
lean_dec(v_a_4513_);
if (v_isShared_4517_ == 0)
{
lean_ctor_set(v___x_4516_, 0, v___x_4522_);
v___x_4524_ = v___x_4516_;
goto v_reusejp_4523_;
}
else
{
lean_object* v_reuseFailAlloc_4525_; 
v_reuseFailAlloc_4525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4525_, 0, v___x_4522_);
lean_ctor_set(v_reuseFailAlloc_4525_, 1, v_a_4514_);
v___x_4524_ = v_reuseFailAlloc_4525_;
goto v_reusejp_4523_;
}
v_reusejp_4523_:
{
return v___x_4524_;
}
}
}
}
else
{
lean_object* v_a_4527_; lean_object* v_a_4528_; lean_object* v___x_4530_; uint8_t v_isShared_4531_; uint8_t v_isSharedCheck_4535_; 
lean_dec_ref_known(v___x_4511_, 6);
v_a_4527_ = lean_ctor_get(v___x_4512_, 0);
v_a_4528_ = lean_ctor_get(v___x_4512_, 1);
v_isSharedCheck_4535_ = !lean_is_exclusive(v___x_4512_);
if (v_isSharedCheck_4535_ == 0)
{
v___x_4530_ = v___x_4512_;
v_isShared_4531_ = v_isSharedCheck_4535_;
goto v_resetjp_4529_;
}
else
{
lean_inc(v_a_4528_);
lean_inc(v_a_4527_);
lean_dec(v___x_4512_);
v___x_4530_ = lean_box(0);
v_isShared_4531_ = v_isSharedCheck_4535_;
goto v_resetjp_4529_;
}
v_resetjp_4529_:
{
lean_object* v___x_4533_; 
if (v_isShared_4531_ == 0)
{
v___x_4533_ = v___x_4530_;
goto v_reusejp_4532_;
}
else
{
lean_object* v_reuseFailAlloc_4534_; 
v_reuseFailAlloc_4534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4534_, 0, v_a_4527_);
lean_ctor_set(v_reuseFailAlloc_4534_, 1, v_a_4528_);
v___x_4533_ = v_reuseFailAlloc_4534_;
goto v_reusejp_4532_;
}
v_reusejp_4532_:
{
return v___x_4533_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec___boxed(lean_object* v_stx_4542_, lean_object* v_a_4543_, lean_object* v_a_4544_){
_start:
{
lean_object* v_res_4545_; 
v_res_4545_ = l_Lean_evalPrec(v_stx_4542_, v_a_4543_, v_a_4544_);
lean_dec_ref(v_a_4543_);
return v_res_4545_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrio(lean_object* v_stx_4547_, lean_object* v_a_4548_, lean_object* v_a_4549_){
_start:
{
lean_object* v_methods_4550_; lean_object* v_quotContext_4551_; lean_object* v_currMacroScope_4552_; lean_object* v_currRecDepth_4553_; lean_object* v_maxRecDepth_4554_; lean_object* v_ref_4555_; lean_object* v___f_4556_; lean_object* v_methods_4558_; lean_object* v_quotContext_4559_; lean_object* v_currMacroScope_4560_; lean_object* v_currRecDepth_4561_; lean_object* v_maxRecDepth_4562_; lean_object* v_ref_4563_; lean_object* v___y_4564_; lean_object* v___x_4592_; uint8_t v___x_4593_; 
v_methods_4550_ = lean_ctor_get(v_a_4548_, 0);
v_quotContext_4551_ = lean_ctor_get(v_a_4548_, 1);
v_currMacroScope_4552_ = lean_ctor_get(v_a_4548_, 2);
v_currRecDepth_4553_ = lean_ctor_get(v_a_4548_, 3);
v_maxRecDepth_4554_ = lean_ctor_get(v_a_4548_, 4);
v_ref_4555_ = lean_ctor_get(v_a_4548_, 5);
v___f_4556_ = ((lean_object*)(l_Lean_evalPrec___closed__0));
v___x_4592_ = lean_unsigned_to_nat(0u);
v___x_4593_ = lean_nat_dec_eq(v_maxRecDepth_4554_, v___x_4592_);
if (v___x_4593_ == 0)
{
uint8_t v___x_4594_; 
v___x_4594_ = lean_nat_dec_eq(v_currRecDepth_4553_, v_maxRecDepth_4554_);
if (v___x_4594_ == 0)
{
v_methods_4558_ = v_methods_4550_;
v_quotContext_4559_ = v_quotContext_4551_;
v_currMacroScope_4560_ = v_currMacroScope_4552_;
v_currRecDepth_4561_ = v_currRecDepth_4553_;
v_maxRecDepth_4562_ = v_maxRecDepth_4554_;
v_ref_4563_ = v_ref_4555_;
v___y_4564_ = v_a_4549_;
goto v___jp_4557_;
}
else
{
lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; 
v___x_4595_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_4596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4596_, 0, v_stx_4547_);
lean_ctor_set(v___x_4596_, 1, v___x_4595_);
v___x_4597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4597_, 0, v___x_4596_);
lean_ctor_set(v___x_4597_, 1, v_a_4549_);
return v___x_4597_;
}
}
else
{
v_methods_4558_ = v_methods_4550_;
v_quotContext_4559_ = v_quotContext_4551_;
v_currMacroScope_4560_ = v_currMacroScope_4552_;
v_currRecDepth_4561_ = v_currRecDepth_4553_;
v_maxRecDepth_4562_ = v_maxRecDepth_4554_;
v_ref_4563_ = v_ref_4555_;
v___y_4564_ = v_a_4549_;
goto v___jp_4557_;
}
v___jp_4557_:
{
lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; 
v___x_4565_ = lean_unsigned_to_nat(1u);
v___x_4566_ = lean_nat_add(v_currRecDepth_4561_, v___x_4565_);
lean_inc(v_ref_4563_);
lean_inc(v_maxRecDepth_4562_);
lean_inc(v_currMacroScope_4560_);
lean_inc(v_quotContext_4559_);
lean_inc(v_methods_4558_);
v___x_4567_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4567_, 0, v_methods_4558_);
lean_ctor_set(v___x_4567_, 1, v_quotContext_4559_);
lean_ctor_set(v___x_4567_, 2, v_currMacroScope_4560_);
lean_ctor_set(v___x_4567_, 3, v___x_4566_);
lean_ctor_set(v___x_4567_, 4, v_maxRecDepth_4562_);
lean_ctor_set(v___x_4567_, 5, v_ref_4563_);
lean_inc_ref(v___x_4567_);
v___x_4568_ = l_Lean_expandMacros(v_stx_4547_, v___f_4556_, v___x_4567_, v___y_4564_);
if (lean_obj_tag(v___x_4568_) == 0)
{
lean_object* v_a_4569_; lean_object* v_a_4570_; lean_object* v___x_4572_; uint8_t v_isShared_4573_; uint8_t v_isSharedCheck_4582_; 
v_a_4569_ = lean_ctor_get(v___x_4568_, 0);
v_a_4570_ = lean_ctor_get(v___x_4568_, 1);
v_isSharedCheck_4582_ = !lean_is_exclusive(v___x_4568_);
if (v_isSharedCheck_4582_ == 0)
{
v___x_4572_ = v___x_4568_;
v_isShared_4573_ = v_isSharedCheck_4582_;
goto v_resetjp_4571_;
}
else
{
lean_inc(v_a_4570_);
lean_inc(v_a_4569_);
lean_dec(v___x_4568_);
v___x_4572_ = lean_box(0);
v_isShared_4573_ = v_isSharedCheck_4582_;
goto v_resetjp_4571_;
}
v_resetjp_4571_:
{
lean_object* v___x_4574_; uint8_t v___x_4575_; 
v___x_4574_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
lean_inc(v_a_4569_);
v___x_4575_ = l_Lean_Syntax_isOfKind(v_a_4569_, v___x_4574_);
if (v___x_4575_ == 0)
{
lean_object* v___x_4576_; lean_object* v___x_4577_; 
lean_del_object(v___x_4572_);
v___x_4576_ = ((lean_object*)(l_Lean_evalPrio___closed__0));
v___x_4577_ = l_Lean_Macro_throwErrorAt___redArg(v_a_4569_, v___x_4576_, v___x_4567_, v_a_4570_);
lean_dec_ref_known(v___x_4567_, 6);
lean_dec(v_a_4569_);
return v___x_4577_;
}
else
{
lean_object* v___x_4578_; lean_object* v___x_4580_; 
lean_dec_ref_known(v___x_4567_, 6);
v___x_4578_ = l_Lean_TSyntax_getNat(v_a_4569_);
lean_dec(v_a_4569_);
if (v_isShared_4573_ == 0)
{
lean_ctor_set(v___x_4572_, 0, v___x_4578_);
v___x_4580_ = v___x_4572_;
goto v_reusejp_4579_;
}
else
{
lean_object* v_reuseFailAlloc_4581_; 
v_reuseFailAlloc_4581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4581_, 0, v___x_4578_);
lean_ctor_set(v_reuseFailAlloc_4581_, 1, v_a_4570_);
v___x_4580_ = v_reuseFailAlloc_4581_;
goto v_reusejp_4579_;
}
v_reusejp_4579_:
{
return v___x_4580_;
}
}
}
}
else
{
lean_object* v_a_4583_; lean_object* v_a_4584_; lean_object* v___x_4586_; uint8_t v_isShared_4587_; uint8_t v_isSharedCheck_4591_; 
lean_dec_ref_known(v___x_4567_, 6);
v_a_4583_ = lean_ctor_get(v___x_4568_, 0);
v_a_4584_ = lean_ctor_get(v___x_4568_, 1);
v_isSharedCheck_4591_ = !lean_is_exclusive(v___x_4568_);
if (v_isSharedCheck_4591_ == 0)
{
v___x_4586_ = v___x_4568_;
v_isShared_4587_ = v_isSharedCheck_4591_;
goto v_resetjp_4585_;
}
else
{
lean_inc(v_a_4584_);
lean_inc(v_a_4583_);
lean_dec(v___x_4568_);
v___x_4586_ = lean_box(0);
v_isShared_4587_ = v_isSharedCheck_4591_;
goto v_resetjp_4585_;
}
v_resetjp_4585_:
{
lean_object* v___x_4589_; 
if (v_isShared_4587_ == 0)
{
v___x_4589_ = v___x_4586_;
goto v_reusejp_4588_;
}
else
{
lean_object* v_reuseFailAlloc_4590_; 
v_reuseFailAlloc_4590_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4590_, 0, v_a_4583_);
lean_ctor_set(v_reuseFailAlloc_4590_, 1, v_a_4584_);
v___x_4589_ = v_reuseFailAlloc_4590_;
goto v_reusejp_4588_;
}
v_reusejp_4588_:
{
return v___x_4589_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrio___boxed(lean_object* v_stx_4598_, lean_object* v_a_4599_, lean_object* v_a_4600_){
_start:
{
lean_object* v_res_4601_; 
v_res_4601_ = l_Lean_evalPrio(v_stx_4598_, v_a_4599_, v_a_4600_);
lean_dec_ref(v_a_4599_);
return v_res_4601_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalOptPrio(lean_object* v_x_4602_, lean_object* v_a_4603_, lean_object* v_a_4604_){
_start:
{
if (lean_obj_tag(v_x_4602_) == 0)
{
lean_object* v___x_4605_; lean_object* v___x_4606_; 
v___x_4605_ = lean_unsigned_to_nat(1000u);
v___x_4606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4606_, 0, v___x_4605_);
lean_ctor_set(v___x_4606_, 1, v_a_4604_);
return v___x_4606_;
}
else
{
lean_object* v_val_4607_; lean_object* v___x_4608_; 
v_val_4607_ = lean_ctor_get(v_x_4602_, 0);
lean_inc(v_val_4607_);
lean_dec_ref_known(v_x_4602_, 1);
v___x_4608_ = l_Lean_evalPrio(v_val_4607_, v_a_4603_, v_a_4604_);
return v___x_4608_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalOptPrio___boxed(lean_object* v_x_4609_, lean_object* v_a_4610_, lean_object* v_a_4611_){
_start:
{
lean_object* v_res_4612_; 
v_res_4612_ = l_Lean_evalOptPrio(v_x_4609_, v_a_4610_, v_a_4611_);
lean_dec_ref(v_a_4610_);
return v_res_4612_;
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0(uint8_t v___x_4613_, lean_object* v_x1_4614_, lean_object* v_x2_4615_){
_start:
{
lean_object* v_fst_4616_; uint8_t v___x_4617_; 
v_fst_4616_ = lean_ctor_get(v_x1_4614_, 0);
v___x_4617_ = lean_unbox(v_fst_4616_);
if (v___x_4617_ == 0)
{
lean_object* v_snd_4618_; lean_object* v___x_4620_; uint8_t v_isShared_4621_; uint8_t v_isSharedCheck_4626_; 
lean_dec(v_x2_4615_);
v_snd_4618_ = lean_ctor_get(v_x1_4614_, 1);
v_isSharedCheck_4626_ = !lean_is_exclusive(v_x1_4614_);
if (v_isSharedCheck_4626_ == 0)
{
lean_object* v_unused_4627_; 
v_unused_4627_ = lean_ctor_get(v_x1_4614_, 0);
lean_dec(v_unused_4627_);
v___x_4620_ = v_x1_4614_;
v_isShared_4621_ = v_isSharedCheck_4626_;
goto v_resetjp_4619_;
}
else
{
lean_inc(v_snd_4618_);
lean_dec(v_x1_4614_);
v___x_4620_ = lean_box(0);
v_isShared_4621_ = v_isSharedCheck_4626_;
goto v_resetjp_4619_;
}
v_resetjp_4619_:
{
lean_object* v___x_4622_; lean_object* v___x_4624_; 
v___x_4622_ = lean_box(v___x_4613_);
if (v_isShared_4621_ == 0)
{
lean_ctor_set(v___x_4620_, 0, v___x_4622_);
v___x_4624_ = v___x_4620_;
goto v_reusejp_4623_;
}
else
{
lean_object* v_reuseFailAlloc_4625_; 
v_reuseFailAlloc_4625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4625_, 0, v___x_4622_);
lean_ctor_set(v_reuseFailAlloc_4625_, 1, v_snd_4618_);
v___x_4624_ = v_reuseFailAlloc_4625_;
goto v_reusejp_4623_;
}
v_reusejp_4623_:
{
return v___x_4624_;
}
}
}
else
{
lean_object* v_snd_4628_; lean_object* v___x_4630_; uint8_t v_isShared_4631_; uint8_t v_isSharedCheck_4638_; 
v_snd_4628_ = lean_ctor_get(v_x1_4614_, 1);
v_isSharedCheck_4638_ = !lean_is_exclusive(v_x1_4614_);
if (v_isSharedCheck_4638_ == 0)
{
lean_object* v_unused_4639_; 
v_unused_4639_ = lean_ctor_get(v_x1_4614_, 0);
lean_dec(v_unused_4639_);
v___x_4630_ = v_x1_4614_;
v_isShared_4631_ = v_isSharedCheck_4638_;
goto v_resetjp_4629_;
}
else
{
lean_inc(v_snd_4628_);
lean_dec(v_x1_4614_);
v___x_4630_ = lean_box(0);
v_isShared_4631_ = v_isSharedCheck_4638_;
goto v_resetjp_4629_;
}
v_resetjp_4629_:
{
uint8_t v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4636_; 
v___x_4632_ = 0;
v___x_4633_ = lean_array_push(v_snd_4628_, v_x2_4615_);
v___x_4634_ = lean_box(v___x_4632_);
if (v_isShared_4631_ == 0)
{
lean_ctor_set(v___x_4630_, 1, v___x_4633_);
lean_ctor_set(v___x_4630_, 0, v___x_4634_);
v___x_4636_ = v___x_4630_;
goto v_reusejp_4635_;
}
else
{
lean_object* v_reuseFailAlloc_4637_; 
v_reuseFailAlloc_4637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4637_, 0, v___x_4634_);
lean_ctor_set(v_reuseFailAlloc_4637_, 1, v___x_4633_);
v___x_4636_ = v_reuseFailAlloc_4637_;
goto v_reusejp_4635_;
}
v_reusejp_4635_:
{
return v___x_4636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0___boxed(lean_object* v___x_4640_, lean_object* v_x1_4641_, lean_object* v_x2_4642_){
_start:
{
uint8_t v___x_87__boxed_4643_; lean_object* v_res_4644_; 
v___x_87__boxed_4643_ = lean_unbox(v___x_4640_);
v_res_4644_ = l_Array_getSepElems___redArg___lam__0(v___x_87__boxed_4643_, v_x1_4641_, v_x2_4642_);
return v_res_4644_;
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg(lean_object* v_as_4666_){
_start:
{
lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; uint8_t v___x_4671_; 
v___x_4667_ = lean_unsigned_to_nat(0u);
v___x_4668_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__0));
v___x_4669_ = lean_array_get_size(v_as_4666_);
v___x_4670_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v___x_4671_ = lean_nat_dec_lt(v___x_4667_, v___x_4669_);
if (v___x_4671_ == 0)
{
lean_dec_ref(v_as_4666_);
return v___x_4668_;
}
else
{
lean_object* v___x_4672_; lean_object* v___f_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; size_t v___x_4676_; size_t v___x_4677_; lean_object* v___x_4678_; lean_object* v_snd_4679_; 
v___x_4672_ = lean_box(v___x_4671_);
v___f_4673_ = lean_alloc_closure((void*)(l_Array_getSepElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4673_, 0, v___x_4672_);
v___x_4674_ = lean_box(v___x_4671_);
v___x_4675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4675_, 0, v___x_4674_);
lean_ctor_set(v___x_4675_, 1, v___x_4668_);
v___x_4676_ = ((size_t)0ULL);
v___x_4677_ = lean_usize_of_nat(v___x_4669_);
v___x_4678_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4670_, v___f_4673_, v_as_4666_, v___x_4676_, v___x_4677_, v___x_4675_);
v_snd_4679_ = lean_ctor_get(v___x_4678_, 1);
lean_inc(v_snd_4679_);
lean_dec(v___x_4678_);
return v_snd_4679_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems(lean_object* v_00_u03b1_4680_, lean_object* v_as_4681_){
_start:
{
lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; uint8_t v___x_4686_; 
v___x_4682_ = lean_unsigned_to_nat(0u);
v___x_4683_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__0));
v___x_4684_ = lean_array_get_size(v_as_4681_);
v___x_4685_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v___x_4686_ = lean_nat_dec_lt(v___x_4682_, v___x_4684_);
if (v___x_4686_ == 0)
{
lean_dec_ref(v_as_4681_);
return v___x_4683_;
}
else
{
lean_object* v___x_4687_; lean_object* v___f_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; size_t v___x_4691_; size_t v___x_4692_; lean_object* v___x_4693_; lean_object* v_snd_4694_; 
v___x_4687_ = lean_box(v___x_4686_);
v___f_4688_ = lean_alloc_closure((void*)(l_Array_getSepElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4688_, 0, v___x_4687_);
v___x_4689_ = lean_box(v___x_4686_);
v___x_4690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4690_, 0, v___x_4689_);
lean_ctor_set(v___x_4690_, 1, v___x_4683_);
v___x_4691_ = ((size_t)0ULL);
v___x_4692_ = lean_usize_of_nat(v___x_4684_);
v___x_4693_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4685_, v___f_4688_, v_as_4681_, v___x_4691_, v___x_4692_, v___x_4690_);
v_snd_4694_ = lean_ctor_get(v___x_4693_, 1);
lean_inc(v_snd_4694_);
lean_dec(v___x_4693_);
return v_snd_4694_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(lean_object* v_i_4695_, lean_object* v_inst_4696_, lean_object* v_a_4697_, lean_object* v_p_4698_, lean_object* v_acc_4699_, lean_object* v_stx_4700_, uint8_t v_____do__lift_4701_){
_start:
{
if (v_____do__lift_4701_ == 0)
{
lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; 
lean_dec(v_stx_4700_);
v___x_4702_ = lean_unsigned_to_nat(2u);
v___x_4703_ = lean_nat_add(v_i_4695_, v___x_4702_);
v___x_4704_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4696_, v_a_4697_, v_p_4698_, v___x_4703_, v_acc_4699_);
return v___x_4704_;
}
else
{
lean_object* v___x_4705_; lean_object* v___x_4706_; uint8_t v___x_4707_; 
v___x_4705_ = lean_array_get_size(v_acc_4699_);
v___x_4706_ = lean_unsigned_to_nat(0u);
v___x_4707_ = lean_nat_dec_eq(v___x_4705_, v___x_4706_);
if (v___x_4707_ == 0)
{
uint8_t v___x_4708_; 
v___x_4708_ = lean_nat_dec_eq(v_i_4695_, v___x_4706_);
if (v___x_4708_ == 0)
{
lean_object* v___x_4709_; lean_object* v_sepStx_4710_; lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; 
v___x_4709_ = lean_nat_pred(v_i_4695_);
v_sepStx_4710_ = lean_array_fget_borrowed(v_a_4697_, v___x_4709_);
lean_dec(v___x_4709_);
v___x_4711_ = lean_unsigned_to_nat(2u);
v___x_4712_ = lean_nat_add(v_i_4695_, v___x_4711_);
lean_inc(v_sepStx_4710_);
v___x_4713_ = lean_array_push(v_acc_4699_, v_sepStx_4710_);
v___x_4714_ = lean_array_push(v___x_4713_, v_stx_4700_);
v___x_4715_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4696_, v_a_4697_, v_p_4698_, v___x_4712_, v___x_4714_);
return v___x_4715_;
}
else
{
lean_object* v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; lean_object* v___x_4719_; 
v___x_4716_ = lean_unsigned_to_nat(2u);
v___x_4717_ = lean_nat_add(v_i_4695_, v___x_4716_);
v___x_4718_ = lean_array_push(v_acc_4699_, v_stx_4700_);
v___x_4719_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4696_, v_a_4697_, v_p_4698_, v___x_4717_, v___x_4718_);
return v___x_4719_;
}
}
else
{
lean_object* v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; 
v___x_4720_ = lean_unsigned_to_nat(2u);
v___x_4721_ = lean_nat_add(v_i_4695_, v___x_4720_);
v___x_4722_ = lean_array_push(v_acc_4699_, v_stx_4700_);
v___x_4723_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4696_, v_a_4697_, v_p_4698_, v___x_4721_, v___x_4722_);
return v___x_4723_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed(lean_object* v_i_4724_, lean_object* v_inst_4725_, lean_object* v_a_4726_, lean_object* v_p_4727_, lean_object* v_acc_4728_, lean_object* v_stx_4729_, lean_object* v_____do__lift_4730_){
_start:
{
uint8_t v_____do__lift_218__boxed_4731_; lean_object* v_res_4732_; 
v_____do__lift_218__boxed_4731_ = lean_unbox(v_____do__lift_4730_);
v_res_4732_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(v_i_4724_, v_inst_4725_, v_a_4726_, v_p_4727_, v_acc_4728_, v_stx_4729_, v_____do__lift_218__boxed_4731_);
lean_dec(v_i_4724_);
return v_res_4732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(lean_object* v_inst_4733_, lean_object* v_a_4734_, lean_object* v_p_4735_, lean_object* v_i_4736_, lean_object* v_acc_4737_){
_start:
{
lean_object* v_toApplicative_4738_; lean_object* v_toBind_4739_; lean_object* v_toPure_4740_; lean_object* v___x_4741_; uint8_t v___x_4742_; 
v_toApplicative_4738_ = lean_ctor_get(v_inst_4733_, 0);
v_toBind_4739_ = lean_ctor_get(v_inst_4733_, 1);
lean_inc(v_toBind_4739_);
v_toPure_4740_ = lean_ctor_get(v_toApplicative_4738_, 1);
v___x_4741_ = lean_array_get_size(v_a_4734_);
v___x_4742_ = lean_nat_dec_lt(v_i_4736_, v___x_4741_);
if (v___x_4742_ == 0)
{
lean_object* v___x_4743_; 
lean_inc(v_toPure_4740_);
lean_dec(v_toBind_4739_);
lean_dec(v_i_4736_);
lean_dec(v_p_4735_);
lean_dec_ref(v_a_4734_);
lean_dec_ref(v_inst_4733_);
v___x_4743_ = lean_apply_2(v_toPure_4740_, lean_box(0), v_acc_4737_);
return v___x_4743_;
}
else
{
lean_object* v_stx_4744_; lean_object* v___f_4745_; lean_object* v___x_4746_; lean_object* v___x_4747_; 
v_stx_4744_ = lean_array_fget(v_a_4734_, v_i_4736_);
lean_inc(v_stx_4744_);
lean_inc(v_p_4735_);
v___f_4745_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4745_, 0, v_i_4736_);
lean_closure_set(v___f_4745_, 1, v_inst_4733_);
lean_closure_set(v___f_4745_, 2, v_a_4734_);
lean_closure_set(v___f_4745_, 3, v_p_4735_);
lean_closure_set(v___f_4745_, 4, v_acc_4737_);
lean_closure_set(v___f_4745_, 5, v_stx_4744_);
v___x_4746_ = lean_apply_1(v_p_4735_, v_stx_4744_);
v___x_4747_ = lean_apply_4(v_toBind_4739_, lean_box(0), lean_box(0), v___x_4746_, v___f_4745_);
return v___x_4747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux(lean_object* v_m_4748_, lean_object* v_inst_4749_, lean_object* v_a_4750_, lean_object* v_p_4751_, lean_object* v_i_4752_, lean_object* v_acc_4753_){
_start:
{
lean_object* v___x_4754_; 
v___x_4754_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4749_, v_a_4750_, v_p_4751_, v_i_4752_, v_acc_4753_);
return v___x_4754_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___redArg(lean_object* v_inst_4755_, lean_object* v_a_4756_, lean_object* v_p_4757_){
_start:
{
lean_object* v___x_4758_; lean_object* v___x_4759_; lean_object* v___x_4760_; 
v___x_4758_ = lean_unsigned_to_nat(0u);
v___x_4759_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4760_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4755_, v_a_4756_, v_p_4757_, v___x_4758_, v___x_4759_);
return v___x_4760_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM(lean_object* v_m_4761_, lean_object* v_inst_4762_, lean_object* v_a_4763_, lean_object* v_p_4764_){
_start:
{
lean_object* v___x_4765_; 
v___x_4765_ = l_Array_filterSepElemsM___redArg(v_inst_4762_, v_a_4763_, v_p_4764_);
return v___x_4765_;
}
}
LEAN_EXPORT uint8_t l_Array_filterSepElems___lam__0(lean_object* v_p_4766_, lean_object* v_x_4767_){
_start:
{
lean_object* v___x_4768_; uint8_t v___x_4769_; 
v___x_4768_ = lean_apply_1(v_p_4766_, v_x_4767_);
v___x_4769_ = lean_unbox(v___x_4768_);
return v___x_4769_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems___lam__0___boxed(lean_object* v_p_4770_, lean_object* v_x_4771_){
_start:
{
uint8_t v_res_4772_; lean_object* v_r_4773_; 
v_res_4772_ = l_Array_filterSepElems___lam__0(v_p_4770_, v_x_4771_);
v_r_4773_ = lean_box(v_res_4772_);
return v_r_4773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(lean_object* v_a_4774_, lean_object* v_p_4775_, lean_object* v_i_4776_, lean_object* v_acc_4777_){
_start:
{
lean_object* v___x_4778_; uint8_t v___x_4779_; 
v___x_4778_ = lean_array_get_size(v_a_4774_);
v___x_4779_ = lean_nat_dec_lt(v_i_4776_, v___x_4778_);
if (v___x_4779_ == 0)
{
lean_dec(v_i_4776_);
lean_dec_ref(v_p_4775_);
return v_acc_4777_;
}
else
{
lean_object* v_stx_4780_; lean_object* v___x_4781_; uint8_t v___x_4782_; 
v_stx_4780_ = lean_array_fget_borrowed(v_a_4774_, v_i_4776_);
lean_inc_ref(v_p_4775_);
lean_inc(v_stx_4780_);
v___x_4781_ = lean_apply_1(v_p_4775_, v_stx_4780_);
v___x_4782_ = lean_unbox(v___x_4781_);
if (v___x_4782_ == 0)
{
lean_object* v___x_4783_; lean_object* v___x_4784_; 
v___x_4783_ = lean_unsigned_to_nat(2u);
v___x_4784_ = lean_nat_add(v_i_4776_, v___x_4783_);
lean_dec(v_i_4776_);
v_i_4776_ = v___x_4784_;
goto _start;
}
else
{
lean_object* v___x_4786_; lean_object* v___x_4787_; uint8_t v___x_4788_; 
v___x_4786_ = lean_array_get_size(v_acc_4777_);
v___x_4787_ = lean_unsigned_to_nat(0u);
v___x_4788_ = lean_nat_dec_eq(v___x_4786_, v___x_4787_);
if (v___x_4788_ == 0)
{
uint8_t v___x_4789_; 
v___x_4789_ = lean_nat_dec_eq(v_i_4776_, v___x_4787_);
if (v___x_4789_ == 0)
{
lean_object* v___x_4790_; lean_object* v_sepStx_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; 
v___x_4790_ = lean_nat_pred(v_i_4776_);
v_sepStx_4791_ = lean_array_fget_borrowed(v_a_4774_, v___x_4790_);
lean_dec(v___x_4790_);
v___x_4792_ = lean_unsigned_to_nat(2u);
v___x_4793_ = lean_nat_add(v_i_4776_, v___x_4792_);
lean_dec(v_i_4776_);
lean_inc(v_sepStx_4791_);
v___x_4794_ = lean_array_push(v_acc_4777_, v_sepStx_4791_);
lean_inc(v_stx_4780_);
v___x_4795_ = lean_array_push(v___x_4794_, v_stx_4780_);
v_i_4776_ = v___x_4793_;
v_acc_4777_ = v___x_4795_;
goto _start;
}
else
{
lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; 
v___x_4797_ = lean_unsigned_to_nat(2u);
v___x_4798_ = lean_nat_add(v_i_4776_, v___x_4797_);
lean_dec(v_i_4776_);
lean_inc(v_stx_4780_);
v___x_4799_ = lean_array_push(v_acc_4777_, v_stx_4780_);
v_i_4776_ = v___x_4798_;
v_acc_4777_ = v___x_4799_;
goto _start;
}
}
else
{
lean_object* v___x_4801_; lean_object* v___x_4802_; lean_object* v___x_4803_; 
v___x_4801_ = lean_unsigned_to_nat(2u);
v___x_4802_ = lean_nat_add(v_i_4776_, v___x_4801_);
lean_dec(v_i_4776_);
lean_inc(v_stx_4780_);
v___x_4803_ = lean_array_push(v_acc_4777_, v_stx_4780_);
v_i_4776_ = v___x_4802_;
v_acc_4777_ = v___x_4803_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0___boxed(lean_object* v_a_4805_, lean_object* v_p_4806_, lean_object* v_i_4807_, lean_object* v_acc_4808_){
_start:
{
lean_object* v_res_4809_; 
v_res_4809_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(v_a_4805_, v_p_4806_, v_i_4807_, v_acc_4808_);
lean_dec_ref(v_a_4805_);
return v_res_4809_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(lean_object* v_a_4810_, lean_object* v_p_4811_){
_start:
{
lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4814_; 
v___x_4812_ = lean_unsigned_to_nat(0u);
v___x_4813_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4814_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(v_a_4810_, v_p_4811_, v___x_4812_, v___x_4813_);
return v___x_4814_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0___boxed(lean_object* v_a_4815_, lean_object* v_p_4816_){
_start:
{
lean_object* v_res_4817_; 
v_res_4817_ = l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(v_a_4815_, v_p_4816_);
lean_dec_ref(v_a_4815_);
return v_res_4817_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems(lean_object* v_a_4818_, lean_object* v_p_4819_){
_start:
{
lean_object* v___f_4820_; lean_object* v___x_4821_; 
v___f_4820_ = lean_alloc_closure((void*)(l_Array_filterSepElems___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4820_, 0, v_p_4819_);
v___x_4821_ = l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(v_a_4818_, v___f_4820_);
return v___x_4821_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems___boxed(lean_object* v_a_4822_, lean_object* v_p_4823_){
_start:
{
lean_object* v_res_4824_; 
v_res_4824_ = l_Array_filterSepElems(v_a_4822_, v_p_4823_);
lean_dec_ref(v_a_4822_);
return v_res_4824_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed(lean_object* v_i_4825_, lean_object* v_acc_4826_, lean_object* v_inst_4827_, lean_object* v_a_4828_, lean_object* v_f_4829_, lean_object* v_stx_4830_){
_start:
{
lean_object* v_res_4831_; 
v_res_4831_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(v_i_4825_, v_acc_4826_, v_inst_4827_, v_a_4828_, v_f_4829_, v_stx_4830_);
lean_dec(v_i_4825_);
return v_res_4831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(lean_object* v_inst_4832_, lean_object* v_a_4833_, lean_object* v_f_4834_, lean_object* v_i_4835_, lean_object* v_acc_4836_){
_start:
{
lean_object* v_toApplicative_4837_; lean_object* v_toBind_4838_; lean_object* v_toPure_4839_; lean_object* v___x_4840_; uint8_t v___x_4841_; 
v_toApplicative_4837_ = lean_ctor_get(v_inst_4832_, 0);
v_toBind_4838_ = lean_ctor_get(v_inst_4832_, 1);
v_toPure_4839_ = lean_ctor_get(v_toApplicative_4837_, 1);
v___x_4840_ = lean_array_get_size(v_a_4833_);
v___x_4841_ = lean_nat_dec_lt(v_i_4835_, v___x_4840_);
if (v___x_4841_ == 0)
{
lean_object* v___x_4842_; 
lean_inc(v_toPure_4839_);
lean_dec(v_i_4835_);
lean_dec(v_f_4834_);
lean_dec_ref(v_a_4833_);
lean_dec_ref(v_inst_4832_);
v___x_4842_ = lean_apply_2(v_toPure_4839_, lean_box(0), v_acc_4836_);
return v___x_4842_;
}
else
{
lean_object* v_stx_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; uint8_t v___x_4847_; 
v_stx_4843_ = lean_array_fget_borrowed(v_a_4833_, v_i_4835_);
v___x_4844_ = lean_unsigned_to_nat(2u);
v___x_4845_ = lean_nat_mod(v_i_4835_, v___x_4844_);
v___x_4846_ = lean_unsigned_to_nat(0u);
v___x_4847_ = lean_nat_dec_eq(v___x_4845_, v___x_4846_);
lean_dec(v___x_4845_);
if (v___x_4847_ == 0)
{
lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; 
v___x_4848_ = lean_unsigned_to_nat(1u);
v___x_4849_ = lean_nat_add(v_i_4835_, v___x_4848_);
lean_dec(v_i_4835_);
lean_inc(v_stx_4843_);
v___x_4850_ = lean_array_push(v_acc_4836_, v_stx_4843_);
v_i_4835_ = v___x_4849_;
v_acc_4836_ = v___x_4850_;
goto _start;
}
else
{
lean_object* v___f_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; 
lean_inc(v_stx_4843_);
lean_inc(v_toBind_4838_);
lean_inc(v_f_4834_);
v___f_4852_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_4852_, 0, v_i_4835_);
lean_closure_set(v___f_4852_, 1, v_acc_4836_);
lean_closure_set(v___f_4852_, 2, v_inst_4832_);
lean_closure_set(v___f_4852_, 3, v_a_4833_);
lean_closure_set(v___f_4852_, 4, v_f_4834_);
v___x_4853_ = lean_apply_1(v_f_4834_, v_stx_4843_);
v___x_4854_ = lean_apply_4(v_toBind_4838_, lean_box(0), lean_box(0), v___x_4853_, v___f_4852_);
return v___x_4854_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(lean_object* v_i_4855_, lean_object* v_acc_4856_, lean_object* v_inst_4857_, lean_object* v_a_4858_, lean_object* v_f_4859_, lean_object* v_stx_4860_){
_start:
{
lean_object* v___x_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; 
v___x_4861_ = lean_unsigned_to_nat(1u);
v___x_4862_ = lean_nat_add(v_i_4855_, v___x_4861_);
v___x_4863_ = lean_array_push(v_acc_4856_, v_stx_4860_);
v___x_4864_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4857_, v_a_4858_, v_f_4859_, v___x_4862_, v___x_4863_);
return v___x_4864_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux(lean_object* v_m_4865_, lean_object* v_inst_4866_, lean_object* v_a_4867_, lean_object* v_f_4868_, lean_object* v_i_4869_, lean_object* v_acc_4870_){
_start:
{
lean_object* v___x_4871_; 
v___x_4871_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4866_, v_a_4867_, v_f_4868_, v_i_4869_, v_acc_4870_);
return v___x_4871_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___redArg(lean_object* v_inst_4872_, lean_object* v_a_4873_, lean_object* v_f_4874_){
_start:
{
lean_object* v___x_4875_; lean_object* v___x_4876_; lean_object* v___x_4877_; 
v___x_4875_ = lean_unsigned_to_nat(0u);
v___x_4876_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4877_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4872_, v_a_4873_, v_f_4874_, v___x_4875_, v___x_4876_);
return v___x_4877_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM(lean_object* v_m_4878_, lean_object* v_inst_4879_, lean_object* v_a_4880_, lean_object* v_f_4881_){
_start:
{
lean_object* v___x_4882_; 
v___x_4882_ = l_Array_mapSepElemsM___redArg(v_inst_4879_, v_a_4880_, v_f_4881_);
return v___x_4882_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems___lam__0(lean_object* v_f_4883_, lean_object* v_x_4884_){
_start:
{
lean_object* v___x_4885_; 
v___x_4885_ = lean_apply_1(v_f_4883_, v_x_4884_);
return v___x_4885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(lean_object* v_a_4886_, lean_object* v_f_4887_, lean_object* v_i_4888_, lean_object* v_acc_4889_){
_start:
{
lean_object* v___x_4890_; uint8_t v___x_4891_; 
v___x_4890_ = lean_array_get_size(v_a_4886_);
v___x_4891_ = lean_nat_dec_lt(v_i_4888_, v___x_4890_);
if (v___x_4891_ == 0)
{
lean_dec(v_i_4888_);
lean_dec_ref(v_f_4887_);
return v_acc_4889_;
}
else
{
lean_object* v_stx_4892_; lean_object* v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; uint8_t v___x_4896_; 
v_stx_4892_ = lean_array_fget_borrowed(v_a_4886_, v_i_4888_);
v___x_4893_ = lean_unsigned_to_nat(2u);
v___x_4894_ = lean_nat_mod(v_i_4888_, v___x_4893_);
v___x_4895_ = lean_unsigned_to_nat(0u);
v___x_4896_ = lean_nat_dec_eq(v___x_4894_, v___x_4895_);
lean_dec(v___x_4894_);
if (v___x_4896_ == 0)
{
lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; 
v___x_4897_ = lean_unsigned_to_nat(1u);
v___x_4898_ = lean_nat_add(v_i_4888_, v___x_4897_);
lean_dec(v_i_4888_);
lean_inc(v_stx_4892_);
v___x_4899_ = lean_array_push(v_acc_4889_, v_stx_4892_);
v_i_4888_ = v___x_4898_;
v_acc_4889_ = v___x_4899_;
goto _start;
}
else
{
lean_object* v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; 
lean_inc_ref(v_f_4887_);
lean_inc(v_stx_4892_);
v___x_4901_ = lean_apply_1(v_f_4887_, v_stx_4892_);
v___x_4902_ = lean_unsigned_to_nat(1u);
v___x_4903_ = lean_nat_add(v_i_4888_, v___x_4902_);
lean_dec(v_i_4888_);
v___x_4904_ = lean_array_push(v_acc_4889_, v___x_4901_);
v_i_4888_ = v___x_4903_;
v_acc_4889_ = v___x_4904_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0___boxed(lean_object* v_a_4906_, lean_object* v_f_4907_, lean_object* v_i_4908_, lean_object* v_acc_4909_){
_start:
{
lean_object* v_res_4910_; 
v_res_4910_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(v_a_4906_, v_f_4907_, v_i_4908_, v_acc_4909_);
lean_dec_ref(v_a_4906_);
return v_res_4910_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(lean_object* v_a_4911_, lean_object* v_f_4912_){
_start:
{
lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; 
v___x_4913_ = lean_unsigned_to_nat(0u);
v___x_4914_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4915_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(v_a_4911_, v_f_4912_, v___x_4913_, v___x_4914_);
return v___x_4915_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0___boxed(lean_object* v_a_4916_, lean_object* v_f_4917_){
_start:
{
lean_object* v_res_4918_; 
v_res_4918_ = l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(v_a_4916_, v_f_4917_);
lean_dec_ref(v_a_4916_);
return v_res_4918_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems(lean_object* v_a_4919_, lean_object* v_f_4920_){
_start:
{
lean_object* v___f_4921_; lean_object* v___x_4922_; 
v___f_4921_ = lean_alloc_closure((void*)(l_Array_mapSepElems___lam__0), 2, 1);
lean_closure_set(v___f_4921_, 0, v_f_4920_);
v___x_4922_ = l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(v_a_4919_, v___f_4921_);
return v___x_4922_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems___boxed(lean_object* v_a_4923_, lean_object* v_f_4924_){
_start:
{
lean_object* v_res_4925_; 
v_res_4925_ = l_Array_mapSepElems(v_a_4923_, v_f_4924_);
lean_dec_ref(v_a_4923_);
return v_res_4925_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(lean_object* v_as_4926_, size_t v_i_4927_, size_t v_stop_4928_, lean_object* v_b_4929_){
_start:
{
lean_object* v___y_4931_; uint8_t v___x_4935_; 
v___x_4935_ = lean_usize_dec_eq(v_i_4927_, v_stop_4928_);
if (v___x_4935_ == 0)
{
lean_object* v_fst_4936_; uint8_t v___x_4937_; 
v_fst_4936_ = lean_ctor_get(v_b_4929_, 0);
v___x_4937_ = lean_unbox(v_fst_4936_);
if (v___x_4937_ == 0)
{
lean_object* v_snd_4938_; lean_object* v___x_4940_; uint8_t v_isShared_4941_; uint8_t v_isSharedCheck_4947_; 
v_snd_4938_ = lean_ctor_get(v_b_4929_, 1);
v_isSharedCheck_4947_ = !lean_is_exclusive(v_b_4929_);
if (v_isSharedCheck_4947_ == 0)
{
lean_object* v_unused_4948_; 
v_unused_4948_ = lean_ctor_get(v_b_4929_, 0);
lean_dec(v_unused_4948_);
v___x_4940_ = v_b_4929_;
v_isShared_4941_ = v_isSharedCheck_4947_;
goto v_resetjp_4939_;
}
else
{
lean_inc(v_snd_4938_);
lean_dec(v_b_4929_);
v___x_4940_ = lean_box(0);
v_isShared_4941_ = v_isSharedCheck_4947_;
goto v_resetjp_4939_;
}
v_resetjp_4939_:
{
uint8_t v___x_4942_; lean_object* v___x_4943_; lean_object* v___x_4945_; 
v___x_4942_ = 1;
v___x_4943_ = lean_box(v___x_4942_);
if (v_isShared_4941_ == 0)
{
lean_ctor_set(v___x_4940_, 0, v___x_4943_);
v___x_4945_ = v___x_4940_;
goto v_reusejp_4944_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v___x_4943_);
lean_ctor_set(v_reuseFailAlloc_4946_, 1, v_snd_4938_);
v___x_4945_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4944_;
}
v_reusejp_4944_:
{
v___y_4931_ = v___x_4945_;
goto v___jp_4930_;
}
}
}
else
{
lean_object* v_snd_4949_; lean_object* v___x_4951_; uint8_t v_isShared_4952_; uint8_t v_isSharedCheck_4959_; 
v_snd_4949_ = lean_ctor_get(v_b_4929_, 1);
v_isSharedCheck_4959_ = !lean_is_exclusive(v_b_4929_);
if (v_isSharedCheck_4959_ == 0)
{
lean_object* v_unused_4960_; 
v_unused_4960_ = lean_ctor_get(v_b_4929_, 0);
lean_dec(v_unused_4960_);
v___x_4951_ = v_b_4929_;
v_isShared_4952_ = v_isSharedCheck_4959_;
goto v_resetjp_4950_;
}
else
{
lean_inc(v_snd_4949_);
lean_dec(v_b_4929_);
v___x_4951_ = lean_box(0);
v_isShared_4952_ = v_isSharedCheck_4959_;
goto v_resetjp_4950_;
}
v_resetjp_4950_:
{
lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4957_; 
v___x_4953_ = lean_array_uget_borrowed(v_as_4926_, v_i_4927_);
lean_inc(v___x_4953_);
v___x_4954_ = lean_array_push(v_snd_4949_, v___x_4953_);
v___x_4955_ = lean_box(v___x_4935_);
if (v_isShared_4952_ == 0)
{
lean_ctor_set(v___x_4951_, 1, v___x_4954_);
lean_ctor_set(v___x_4951_, 0, v___x_4955_);
v___x_4957_ = v___x_4951_;
goto v_reusejp_4956_;
}
else
{
lean_object* v_reuseFailAlloc_4958_; 
v_reuseFailAlloc_4958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4958_, 0, v___x_4955_);
lean_ctor_set(v_reuseFailAlloc_4958_, 1, v___x_4954_);
v___x_4957_ = v_reuseFailAlloc_4958_;
goto v_reusejp_4956_;
}
v_reusejp_4956_:
{
v___y_4931_ = v___x_4957_;
goto v___jp_4930_;
}
}
}
}
else
{
return v_b_4929_;
}
v___jp_4930_:
{
size_t v___x_4932_; size_t v___x_4933_; 
v___x_4932_ = ((size_t)1ULL);
v___x_4933_ = lean_usize_add(v_i_4927_, v___x_4932_);
v_i_4927_ = v___x_4933_;
v_b_4929_ = v___y_4931_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0___boxed(lean_object* v_as_4961_, lean_object* v_i_4962_, lean_object* v_stop_4963_, lean_object* v_b_4964_){
_start:
{
size_t v_i_boxed_4965_; size_t v_stop_boxed_4966_; lean_object* v_res_4967_; 
v_i_boxed_4965_ = lean_unbox_usize(v_i_4962_);
lean_dec(v_i_4962_);
v_stop_boxed_4966_ = lean_unbox_usize(v_stop_4963_);
lean_dec(v_stop_4963_);
v_res_4967_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_as_4961_, v_i_boxed_4965_, v_stop_boxed_4966_, v_b_4964_);
lean_dec_ref(v_as_4961_);
return v_res_4967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg(lean_object* v_sa_4968_){
_start:
{
lean_object* v___x_4969_; lean_object* v___x_4970_; lean_object* v___x_4971_; uint8_t v___x_4972_; 
v___x_4969_ = lean_unsigned_to_nat(0u);
v___x_4970_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_4971_ = lean_array_get_size(v_sa_4968_);
v___x_4972_ = lean_nat_dec_lt(v___x_4969_, v___x_4971_);
if (v___x_4972_ == 0)
{
return v___x_4970_;
}
else
{
lean_object* v___x_4973_; lean_object* v___x_4974_; size_t v___x_4975_; size_t v___x_4976_; lean_object* v___x_4977_; lean_object* v_snd_4978_; 
v___x_4973_ = lean_box(v___x_4972_);
v___x_4974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4974_, 0, v___x_4973_);
lean_ctor_set(v___x_4974_, 1, v___x_4970_);
v___x_4975_ = ((size_t)0ULL);
v___x_4976_ = lean_usize_of_nat(v___x_4971_);
v___x_4977_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_sa_4968_, v___x_4975_, v___x_4976_, v___x_4974_);
v_snd_4978_ = lean_ctor_get(v___x_4977_, 1);
lean_inc(v_snd_4978_);
lean_dec_ref(v___x_4977_);
return v_snd_4978_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg___boxed(lean_object* v_sa_4979_){
_start:
{
lean_object* v_res_4980_; 
v_res_4980_ = l_Lean_Syntax_SepArray_getElems___redArg(v_sa_4979_);
lean_dec_ref(v_sa_4979_);
return v_res_4980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems(lean_object* v_sep_4981_, lean_object* v_sa_4982_){
_start:
{
lean_object* v___x_4983_; 
v___x_4983_ = l_Lean_Syntax_SepArray_getElems___redArg(v_sa_4982_);
return v___x_4983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___boxed(lean_object* v_sep_4984_, lean_object* v_sa_4985_){
_start:
{
lean_object* v_res_4986_; 
v_res_4986_ = l_Lean_Syntax_SepArray_getElems(v_sep_4984_, v_sa_4985_);
lean_dec_ref(v_sa_4985_);
lean_dec_ref(v_sep_4984_);
return v_res_4986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object* v_sa_4987_){
_start:
{
lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; uint8_t v___x_4991_; 
v___x_4988_ = lean_unsigned_to_nat(0u);
v___x_4989_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_4990_ = lean_array_get_size(v_sa_4987_);
v___x_4991_ = lean_nat_dec_lt(v___x_4988_, v___x_4990_);
if (v___x_4991_ == 0)
{
return v___x_4989_;
}
else
{
lean_object* v___x_4992_; lean_object* v___x_4993_; size_t v___x_4994_; size_t v___x_4995_; lean_object* v___x_4996_; lean_object* v_snd_4997_; 
v___x_4992_ = lean_box(v___x_4991_);
v___x_4993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4993_, 0, v___x_4992_);
lean_ctor_set(v___x_4993_, 1, v___x_4989_);
v___x_4994_ = ((size_t)0ULL);
v___x_4995_ = lean_usize_of_nat(v___x_4990_);
v___x_4996_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_sa_4987_, v___x_4994_, v___x_4995_, v___x_4993_);
v_snd_4997_ = lean_ctor_get(v___x_4996_, 1);
lean_inc(v_snd_4997_);
lean_dec_ref(v___x_4996_);
return v_snd_4997_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg___boxed(lean_object* v_sa_4998_){
_start:
{
lean_object* v_res_4999_; 
v_res_4999_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_sa_4998_);
lean_dec_ref(v_sa_4998_);
return v_res_4999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems(lean_object* v_k_5000_, lean_object* v_sep_5001_, lean_object* v_sa_5002_){
_start:
{
lean_object* v___x_5003_; 
v___x_5003_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_sa_5002_);
return v___x_5003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___boxed(lean_object* v_k_5004_, lean_object* v_sep_5005_, lean_object* v_sa_5006_){
_start:
{
lean_object* v_res_5007_; 
v_res_5007_ = l_Lean_Syntax_TSepArray_getElems(v_k_5004_, v_sep_5005_, v_sa_5006_);
lean_dec_ref(v_sa_5006_);
lean_dec_ref(v_sep_5005_);
lean_dec(v_k_5004_);
return v_res_5007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___redArg(lean_object* v_sep_5008_, lean_object* v_sa_5009_, lean_object* v_e_5010_){
_start:
{
lean_object* v___x_5011_; lean_object* v___x_5012_; uint8_t v___x_5013_; 
v___x_5011_ = lean_array_get_size(v_sa_5009_);
v___x_5012_ = lean_unsigned_to_nat(0u);
v___x_5013_ = lean_nat_dec_eq(v___x_5011_, v___x_5012_);
if (v___x_5013_ == 0)
{
lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; 
v___x_5014_ = l_Lean_mkAtom(v_sep_5008_);
v___x_5015_ = lean_array_push(v_sa_5009_, v___x_5014_);
v___x_5016_ = lean_array_push(v___x_5015_, v_e_5010_);
return v___x_5016_;
}
else
{
lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; 
lean_dec_ref(v_sa_5009_);
lean_dec_ref(v_sep_5008_);
v___x_5017_ = lean_unsigned_to_nat(1u);
v___x_5018_ = lean_mk_empty_array_with_capacity(v___x_5017_);
v___x_5019_ = lean_array_push(v___x_5018_, v_e_5010_);
return v___x_5019_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push(lean_object* v_k_5020_, lean_object* v_sep_5021_, lean_object* v_sa_5022_, lean_object* v_e_5023_){
_start:
{
lean_object* v___x_5024_; 
v___x_5024_ = l_Lean_Syntax_TSepArray_push___redArg(v_sep_5021_, v_sa_5022_, v_e_5023_);
return v___x_5024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___boxed(lean_object* v_k_5025_, lean_object* v_sep_5026_, lean_object* v_sa_5027_, lean_object* v_e_5028_){
_start:
{
lean_object* v_res_5029_; 
v_res_5029_ = l_Lean_Syntax_TSepArray_push(v_k_5025_, v_sep_5026_, v_sa_5027_, v_e_5028_);
lean_dec(v_k_5025_);
return v_res_5029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg(){
_start:
{
lean_object* v___x_5031_; 
v___x_5031_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
return v___x_5031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg___boxed(lean_object* v___dummy_5032_){
_start:
{
lean_object* v_res_5033_; 
v_res_5033_ = l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
return v_res_5033_;
}
}
static lean_object* _init_l_Lean_Syntax_instEmptyCollectionSepArray___closed__0(void){
_start:
{
lean_object* v___x_5034_; 
v___x_5034_ = l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
return v___x_5034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray(lean_object* v_sep_5035_){
_start:
{
lean_object* v___x_5036_; 
v___x_5036_ = lean_obj_once(&l_Lean_Syntax_instEmptyCollectionSepArray___closed__0, &l_Lean_Syntax_instEmptyCollectionSepArray___closed__0_once, _init_l_Lean_Syntax_instEmptyCollectionSepArray___closed__0);
return v___x_5036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___boxed(lean_object* v_sep_5037_){
_start:
{
lean_object* v_res_5038_; 
v_res_5038_ = l_Lean_Syntax_instEmptyCollectionSepArray(v_sep_5037_);
lean_dec_ref(v_sep_5037_);
return v_res_5038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg(){
_start:
{
lean_object* v___x_5040_; 
v___x_5040_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
return v___x_5040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg___boxed(lean_object* v___dummy_5041_){
_start:
{
lean_object* v_res_5042_; 
v_res_5042_ = l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
return v_res_5042_;
}
}
static lean_object* _init_l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0(void){
_start:
{
lean_object* v___x_5043_; 
v___x_5043_ = l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
return v___x_5043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray(lean_object* v_sep_5044_, lean_object* v_k_5045_){
_start:
{
lean_object* v___x_5046_; 
v___x_5046_ = lean_obj_once(&l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0, &l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0_once, _init_l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0);
return v___x_5046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___boxed(lean_object* v_sep_5047_, lean_object* v_k_5048_){
_start:
{
lean_object* v_res_5049_; 
v_res_5049_ = l_Lean_Syntax_instEmptyCollectionTSepArray(v_sep_5047_, v_k_5048_);
lean_dec_ref(v_k_5048_);
lean_dec(v_sep_5047_);
return v_res_5049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(lean_object* v_v_5050_){
_start:
{
lean_inc_ref(v_v_5050_);
return v_v_5050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0___boxed(lean_object* v_v_5051_){
_start:
{
lean_object* v_res_5052_; 
v_res_5052_ = l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(v_v_5051_);
lean_dec_ref(v_v_5051_);
return v_res_5052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg(){
_start:
{
lean_object* v___f_5055_; 
v___f_5055_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0));
return v___f_5055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___boxed(lean_object* v___dummy_5056_){
_start:
{
lean_object* v_res_5057_; 
v_res_5057_ = l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg();
return v_res_5057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray(lean_object* v_k_5058_, lean_object* v_sep_5059_){
_start:
{
lean_object* v___f_5060_; 
v___f_5060_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0));
return v___f_5060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___boxed(lean_object* v_k_5061_, lean_object* v_sep_5062_){
_start:
{
lean_object* v_res_5063_; 
v_res_5063_ = l_Lean_Syntax_instCoeOutTSepArraySepArray(v_k_5061_, v_sep_5062_);
lean_dec_ref(v_sep_5062_);
lean_dec(v_k_5061_);
return v_res_5063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArrayTSyntaxArray(lean_object* v_k_5064_, lean_object* v_sep_5065_){
_start:
{
lean_object* v___x_5066_; 
v___x_5066_ = lean_alloc_closure((void*)(l_Lean_Syntax_TSepArray_getElems___boxed), 3, 2);
lean_closure_set(v___x_5066_, 0, v_k_5064_);
lean_closure_set(v___x_5066_, 1, v_sep_5065_);
return v___x_5066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0(lean_object* v_inst_5067_, lean_object* v_x_5068_){
_start:
{
lean_object* v___x_5069_; 
v___x_5069_ = lean_apply_1(v_inst_5067_, v_x_5068_);
return v___x_5069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1(lean_object* v___f_5070_, lean_object* v_a_5071_){
_start:
{
lean_object* v___x_5072_; size_t v_sz_5073_; size_t v___x_5074_; lean_object* v___x_5075_; 
v___x_5072_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v_sz_5073_ = lean_array_size(v_a_5071_);
v___x_5074_ = ((size_t)0ULL);
v___x_5075_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5072_, v___f_5070_, v_sz_5073_, v___x_5074_, v_a_5071_);
return v___x_5075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(lean_object* v_inst_5076_){
_start:
{
lean_object* v___f_5077_; lean_object* v___f_5078_; 
v___f_5077_ = lean_alloc_closure((void*)(l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5077_, 0, v_inst_5076_);
v___f_5078_ = lean_alloc_closure((void*)(l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1), 2, 1);
lean_closure_set(v___f_5078_, 0, v___f_5077_);
return v___f_5078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(lean_object* v_k_5079_, lean_object* v_k_x27_5080_, lean_object* v_inst_5081_){
_start:
{
lean_object* v___x_5082_; 
v___x_5082_ = l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(v_inst_5081_);
return v___x_5082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___boxed(lean_object* v_k_5083_, lean_object* v_k_x27_5084_, lean_object* v_inst_5085_){
_start:
{
lean_object* v_res_5086_; 
v_res_5086_ = l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(v_k_5083_, v_k_x27_5084_, v_inst_5085_);
lean_dec(v_k_x27_5084_);
lean_dec(v_k_5083_);
return v_res_5086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(lean_object* v_a_5087_){
_start:
{
lean_inc_ref(v_a_5087_);
return v_a_5087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0___boxed(lean_object* v_a_5088_){
_start:
{
lean_object* v_res_5089_; 
v_res_5089_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(v_a_5088_);
lean_dec_ref(v_a_5088_);
return v_res_5089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg(){
_start:
{
lean_object* v___f_5092_; 
v___f_5092_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0));
return v___f_5092_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___boxed(lean_object* v___dummy_5093_){
_start:
{
lean_object* v_res_5094_; 
v_res_5094_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg();
return v_res_5094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray(lean_object* v_k_5095_){
_start:
{
lean_object* v___f_5096_; 
v___f_5096_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0));
return v___f_5096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___boxed(lean_object* v_k_5097_){
_start:
{
lean_object* v_res_5098_; 
v_res_5098_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray(v_k_5097_);
lean_dec(v_k_5097_);
return v_res_5098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0(lean_object* v_id_5105_){
_start:
{
lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; 
v___x_5106_ = ((lean_object*)(l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1));
v___x_5107_ = lean_box(2);
v___x_5108_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__2));
v___x_5109_ = lean_unsigned_to_nat(2u);
v___x_5110_ = lean_mk_empty_array_with_capacity(v___x_5109_);
v___x_5111_ = lean_array_push(v___x_5110_, v_id_5105_);
v___x_5112_ = lean_array_push(v___x_5111_, v___x_5108_);
v___x_5113_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5113_, 0, v___x_5107_);
lean_ctor_set(v___x_5113_, 1, v___x_5106_);
lean_ctor_set(v___x_5113_, 2, v___x_5112_);
return v___x_5113_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_5117_; lean_object* v___x_5118_; 
v___x_5117_ = 123;
v___x_5118_ = lean_box_uint32(v___x_5117_);
return v___x_5118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(lean_object* v_s_5119_, lean_object* v_i_5120_){
_start:
{
lean_object* v___x_5121_; 
v___x_5121_ = l_Lean_Syntax_decodeQuotedChar(v_s_5119_, v_i_5120_);
if (lean_obj_tag(v___x_5121_) == 0)
{
uint32_t v_c_5122_; uint32_t v___x_5123_; uint8_t v___x_5124_; 
v_c_5122_ = lean_string_utf8_get(v_s_5119_, v_i_5120_);
v___x_5123_ = 123;
v___x_5124_ = lean_uint32_dec_eq(v_c_5122_, v___x_5123_);
if (v___x_5124_ == 0)
{
return v___x_5121_;
}
else
{
lean_object* v_i_5125_; lean_object* v___x_5126_; lean_object* v___x_5127_; lean_object* v___x_5128_; 
v_i_5125_ = lean_string_utf8_next(v_s_5119_, v_i_5120_);
v___x_5126_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1;
v___x_5127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5127_, 0, v___x_5126_);
lean_ctor_set(v___x_5127_, 1, v_i_5125_);
v___x_5128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5128_, 0, v___x_5127_);
return v___x_5128_;
}
}
else
{
return v___x_5121_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed(lean_object* v_s_5129_, lean_object* v_i_5130_){
_start:
{
lean_object* v_res_5131_; 
v_res_5131_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(v_s_5129_, v_i_5130_);
lean_dec(v_i_5130_);
lean_dec_ref(v_s_5129_);
return v_res_5131_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(lean_object* v_s_5132_, lean_object* v_i_5133_, lean_object* v_acc_5134_){
_start:
{
uint32_t v_c_5135_; uint32_t v___x_5136_; uint8_t v___x_5137_; 
v_c_5135_ = lean_string_utf8_get(v_s_5132_, v_i_5133_);
v___x_5136_ = 34;
v___x_5137_ = lean_uint32_dec_eq(v_c_5135_, v___x_5136_);
if (v___x_5137_ == 0)
{
uint32_t v___x_5138_; uint8_t v___x_5139_; 
v___x_5138_ = 123;
v___x_5139_ = lean_uint32_dec_eq(v_c_5135_, v___x_5138_);
if (v___x_5139_ == 0)
{
lean_object* v_i_5140_; uint8_t v___x_5141_; 
v_i_5140_ = lean_string_utf8_next(v_s_5132_, v_i_5133_);
lean_dec(v_i_5133_);
v___x_5141_ = lean_string_utf8_at_end(v_s_5132_, v_i_5140_);
if (v___x_5141_ == 0)
{
uint32_t v___x_5142_; uint8_t v___x_5143_; 
v___x_5142_ = 92;
v___x_5143_ = lean_uint32_dec_eq(v_c_5135_, v___x_5142_);
if (v___x_5143_ == 0)
{
lean_object* v___x_5144_; 
v___x_5144_ = lean_string_push(v_acc_5134_, v_c_5135_);
v_i_5133_ = v_i_5140_;
v_acc_5134_ = v___x_5144_;
goto _start;
}
else
{
lean_object* v___x_5146_; 
v___x_5146_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(v_s_5132_, v_i_5140_);
if (lean_obj_tag(v___x_5146_) == 1)
{
lean_object* v_val_5147_; lean_object* v_fst_5148_; lean_object* v_snd_5149_; uint32_t v___x_5150_; lean_object* v___x_5151_; 
lean_dec(v_i_5140_);
v_val_5147_ = lean_ctor_get(v___x_5146_, 0);
lean_inc(v_val_5147_);
lean_dec_ref_known(v___x_5146_, 1);
v_fst_5148_ = lean_ctor_get(v_val_5147_, 0);
lean_inc(v_fst_5148_);
v_snd_5149_ = lean_ctor_get(v_val_5147_, 1);
lean_inc(v_snd_5149_);
lean_dec(v_val_5147_);
v___x_5150_ = lean_unbox_uint32(v_fst_5148_);
lean_dec(v_fst_5148_);
v___x_5151_ = lean_string_push(v_acc_5134_, v___x_5150_);
v_i_5133_ = v_snd_5149_;
v_acc_5134_ = v___x_5151_;
goto _start;
}
else
{
lean_object* v___x_5153_; 
lean_dec(v___x_5146_);
lean_inc_ref(v_s_5132_);
v___x_5153_ = l_Lean_Syntax_decodeStringGap(v_s_5132_, v_i_5140_);
lean_dec(v_i_5140_);
if (lean_obj_tag(v___x_5153_) == 1)
{
lean_object* v_val_5154_; 
v_val_5154_ = lean_ctor_get(v___x_5153_, 0);
lean_inc(v_val_5154_);
lean_dec_ref_known(v___x_5153_, 1);
v_i_5133_ = v_val_5154_;
goto _start;
}
else
{
lean_object* v___x_5156_; 
lean_dec(v___x_5153_);
lean_dec_ref(v_acc_5134_);
lean_dec_ref(v_s_5132_);
v___x_5156_ = lean_box(0);
return v___x_5156_;
}
}
}
}
else
{
lean_object* v___x_5157_; 
lean_dec(v_i_5140_);
lean_dec_ref(v_acc_5134_);
lean_dec_ref(v_s_5132_);
v___x_5157_ = lean_box(0);
return v___x_5157_;
}
}
else
{
lean_object* v___x_5158_; 
lean_dec(v_i_5133_);
lean_dec_ref(v_s_5132_);
v___x_5158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5158_, 0, v_acc_5134_);
return v___x_5158_;
}
}
else
{
lean_object* v___x_5159_; 
lean_dec(v_i_5133_);
lean_dec_ref(v_s_5132_);
v___x_5159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5159_, 0, v_acc_5134_);
return v___x_5159_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(lean_object* v_s_5160_){
_start:
{
lean_object* v___x_5161_; lean_object* v___x_5162_; lean_object* v___x_5163_; 
v___x_5161_ = lean_unsigned_to_nat(1u);
v___x_5162_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_5163_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(v_s_5160_, v___x_5161_, v___x_5162_);
return v___x_5163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f(lean_object* v_stx_5167_){
_start:
{
lean_object* v___x_5168_; lean_object* v___x_5169_; 
v___x_5168_ = ((lean_object*)(l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__1));
v___x_5169_ = l_Lean_Syntax_isLit_x3f(v___x_5168_, v_stx_5167_);
if (lean_obj_tag(v___x_5169_) == 0)
{
return v___x_5169_;
}
else
{
lean_object* v_val_5170_; lean_object* v___x_5171_; 
v_val_5170_ = lean_ctor_get(v___x_5169_, 0);
lean_inc(v_val_5170_);
lean_dec_ref_known(v___x_5169_, 1);
v___x_5171_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(v_val_5170_);
return v___x_5171_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f___boxed(lean_object* v_stx_5172_){
_start:
{
lean_object* v_res_5173_; 
v_res_5173_ = l_Lean_Syntax_isInterpolatedStrLit_x3f(v_stx_5172_);
lean_dec(v_stx_5172_);
return v_res_5173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs(lean_object* v_stx_5174_){
_start:
{
lean_object* v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; lean_object* v___x_5178_; uint8_t v___x_5179_; 
v___x_5175_ = l_Lean_Syntax_getArgs(v_stx_5174_);
v___x_5176_ = lean_unsigned_to_nat(0u);
v___x_5177_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_5178_ = lean_array_get_size(v___x_5175_);
v___x_5179_ = lean_nat_dec_lt(v___x_5176_, v___x_5178_);
if (v___x_5179_ == 0)
{
lean_dec_ref(v___x_5175_);
return v___x_5177_;
}
else
{
lean_object* v___x_5180_; lean_object* v___x_5181_; size_t v___x_5182_; size_t v___x_5183_; lean_object* v___x_5184_; lean_object* v_snd_5185_; 
v___x_5180_ = lean_box(v___x_5179_);
v___x_5181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5181_, 0, v___x_5180_);
lean_ctor_set(v___x_5181_, 1, v___x_5177_);
v___x_5182_ = ((size_t)0ULL);
v___x_5183_ = lean_usize_of_nat(v___x_5178_);
v___x_5184_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v___x_5175_, v___x_5182_, v___x_5183_, v___x_5181_);
lean_dec_ref(v___x_5175_);
v_snd_5185_ = lean_ctor_get(v___x_5184_, 1);
lean_inc(v_snd_5185_);
lean_dec_ref(v___x_5184_);
return v_snd_5185_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs___boxed(lean_object* v_stx_5186_){
_start:
{
lean_object* v_res_5187_; 
v_res_5187_ = l_Lean_Syntax_getSepArgs(v_stx_5186_);
lean_dec(v_stx_5186_);
return v_res_5187_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(lean_object* v_mkAppend_5188_, lean_object* v_mkElem_5189_, lean_object* v_mkLit_5190_, lean_object* v_as_5191_, size_t v_sz_5192_, size_t v_i_5193_, lean_object* v_b_5194_, lean_object* v___y_5195_, lean_object* v___y_5196_){
_start:
{
lean_object* v_a_5198_; lean_object* v_a_5199_; lean_object* v_elem_5204_; lean_object* v___y_5205_; lean_object* v___y_5206_; uint8_t v___x_5211_; 
v___x_5211_ = lean_usize_dec_lt(v_i_5193_, v_sz_5192_);
if (v___x_5211_ == 0)
{
lean_object* v___x_5212_; 
lean_dec_ref(v_mkLit_5190_);
lean_dec_ref(v_mkElem_5189_);
lean_dec_ref(v_mkAppend_5188_);
v___x_5212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5212_, 0, v_b_5194_);
lean_ctor_set(v___x_5212_, 1, v___y_5196_);
return v___x_5212_;
}
else
{
lean_object* v_a_5213_; lean_object* v___x_5214_; 
v_a_5213_ = lean_array_uget_borrowed(v_as_5191_, v_i_5193_);
v___x_5214_ = l_Lean_Syntax_isInterpolatedStrLit_x3f(v_a_5213_);
if (lean_obj_tag(v___x_5214_) == 0)
{
lean_object* v_methods_5215_; lean_object* v_quotContext_5216_; lean_object* v_currMacroScope_5217_; lean_object* v_currRecDepth_5218_; lean_object* v_maxRecDepth_5219_; lean_object* v_ref_5220_; lean_object* v_ref_5221_; lean_object* v___x_5222_; lean_object* v___x_5223_; 
v_methods_5215_ = lean_ctor_get(v___y_5195_, 0);
v_quotContext_5216_ = lean_ctor_get(v___y_5195_, 1);
v_currMacroScope_5217_ = lean_ctor_get(v___y_5195_, 2);
v_currRecDepth_5218_ = lean_ctor_get(v___y_5195_, 3);
v_maxRecDepth_5219_ = lean_ctor_get(v___y_5195_, 4);
v_ref_5220_ = lean_ctor_get(v___y_5195_, 5);
v_ref_5221_ = l_Lean_replaceRef(v_a_5213_, v_ref_5220_);
lean_inc(v_maxRecDepth_5219_);
lean_inc(v_currRecDepth_5218_);
lean_inc(v_currMacroScope_5217_);
lean_inc(v_quotContext_5216_);
lean_inc(v_methods_5215_);
v___x_5222_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5222_, 0, v_methods_5215_);
lean_ctor_set(v___x_5222_, 1, v_quotContext_5216_);
lean_ctor_set(v___x_5222_, 2, v_currMacroScope_5217_);
lean_ctor_set(v___x_5222_, 3, v_currRecDepth_5218_);
lean_ctor_set(v___x_5222_, 4, v_maxRecDepth_5219_);
lean_ctor_set(v___x_5222_, 5, v_ref_5221_);
lean_inc_ref(v_mkElem_5189_);
lean_inc(v_a_5213_);
v___x_5223_ = lean_apply_3(v_mkElem_5189_, v_a_5213_, v___x_5222_, v___y_5196_);
if (lean_obj_tag(v___x_5223_) == 0)
{
lean_object* v_a_5224_; lean_object* v_a_5225_; 
v_a_5224_ = lean_ctor_get(v___x_5223_, 0);
lean_inc(v_a_5224_);
v_a_5225_ = lean_ctor_get(v___x_5223_, 1);
lean_inc(v_a_5225_);
lean_dec_ref_known(v___x_5223_, 2);
v_elem_5204_ = v_a_5224_;
v___y_5205_ = v___y_5195_;
v___y_5206_ = v_a_5225_;
goto v___jp_5203_;
}
else
{
lean_dec(v_b_5194_);
lean_dec_ref(v_mkLit_5190_);
lean_dec_ref(v_mkElem_5189_);
lean_dec_ref(v_mkAppend_5188_);
return v___x_5223_;
}
}
else
{
lean_object* v_val_5226_; uint8_t v___x_5227_; 
v_val_5226_ = lean_ctor_get(v___x_5214_, 0);
lean_inc_n(v_val_5226_, 2);
lean_dec_ref_known(v___x_5214_, 1);
v___x_5227_ = lean_string_isempty(v_val_5226_);
if (v___x_5227_ == 0)
{
lean_object* v_methods_5228_; lean_object* v_quotContext_5229_; lean_object* v_currMacroScope_5230_; lean_object* v_currRecDepth_5231_; lean_object* v_maxRecDepth_5232_; lean_object* v_ref_5233_; lean_object* v_ref_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; 
v_methods_5228_ = lean_ctor_get(v___y_5195_, 0);
v_quotContext_5229_ = lean_ctor_get(v___y_5195_, 1);
v_currMacroScope_5230_ = lean_ctor_get(v___y_5195_, 2);
v_currRecDepth_5231_ = lean_ctor_get(v___y_5195_, 3);
v_maxRecDepth_5232_ = lean_ctor_get(v___y_5195_, 4);
v_ref_5233_ = lean_ctor_get(v___y_5195_, 5);
v_ref_5234_ = l_Lean_replaceRef(v_a_5213_, v_ref_5233_);
lean_inc(v_maxRecDepth_5232_);
lean_inc(v_currRecDepth_5231_);
lean_inc(v_currMacroScope_5230_);
lean_inc(v_quotContext_5229_);
lean_inc(v_methods_5228_);
v___x_5235_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5235_, 0, v_methods_5228_);
lean_ctor_set(v___x_5235_, 1, v_quotContext_5229_);
lean_ctor_set(v___x_5235_, 2, v_currMacroScope_5230_);
lean_ctor_set(v___x_5235_, 3, v_currRecDepth_5231_);
lean_ctor_set(v___x_5235_, 4, v_maxRecDepth_5232_);
lean_ctor_set(v___x_5235_, 5, v_ref_5234_);
lean_inc_ref(v_mkLit_5190_);
v___x_5236_ = lean_apply_3(v_mkLit_5190_, v_val_5226_, v___x_5235_, v___y_5196_);
if (lean_obj_tag(v___x_5236_) == 0)
{
lean_object* v_a_5237_; lean_object* v_a_5238_; 
v_a_5237_ = lean_ctor_get(v___x_5236_, 0);
lean_inc(v_a_5237_);
v_a_5238_ = lean_ctor_get(v___x_5236_, 1);
lean_inc(v_a_5238_);
lean_dec_ref_known(v___x_5236_, 2);
v_elem_5204_ = v_a_5237_;
v___y_5205_ = v___y_5195_;
v___y_5206_ = v_a_5238_;
goto v___jp_5203_;
}
else
{
lean_dec(v_b_5194_);
lean_dec_ref(v_mkLit_5190_);
lean_dec_ref(v_mkElem_5189_);
lean_dec_ref(v_mkAppend_5188_);
return v___x_5236_;
}
}
else
{
lean_dec(v_val_5226_);
v_a_5198_ = v_b_5194_;
v_a_5199_ = v___y_5196_;
goto v___jp_5197_;
}
}
}
v___jp_5197_:
{
size_t v___x_5200_; size_t v___x_5201_; 
v___x_5200_ = ((size_t)1ULL);
v___x_5201_ = lean_usize_add(v_i_5193_, v___x_5200_);
v_i_5193_ = v___x_5201_;
v_b_5194_ = v_a_5198_;
v___y_5196_ = v_a_5199_;
goto _start;
}
v___jp_5203_:
{
uint8_t v___x_5207_; 
v___x_5207_ = l_Lean_Syntax_isMissing(v_b_5194_);
if (v___x_5207_ == 0)
{
lean_object* v___x_5208_; 
lean_inc_ref(v_mkAppend_5188_);
lean_inc_ref(v___y_5205_);
v___x_5208_ = lean_apply_4(v_mkAppend_5188_, v_b_5194_, v_elem_5204_, v___y_5205_, v___y_5206_);
if (lean_obj_tag(v___x_5208_) == 0)
{
lean_object* v_a_5209_; lean_object* v_a_5210_; 
v_a_5209_ = lean_ctor_get(v___x_5208_, 0);
lean_inc(v_a_5209_);
v_a_5210_ = lean_ctor_get(v___x_5208_, 1);
lean_inc(v_a_5210_);
lean_dec_ref_known(v___x_5208_, 2);
v_a_5198_ = v_a_5209_;
v_a_5199_ = v_a_5210_;
goto v___jp_5197_;
}
else
{
lean_dec_ref(v_mkLit_5190_);
lean_dec_ref(v_mkElem_5189_);
lean_dec_ref(v_mkAppend_5188_);
return v___x_5208_;
}
}
else
{
lean_dec(v_b_5194_);
v_a_5198_ = v_elem_5204_;
v_a_5199_ = v___y_5206_;
goto v___jp_5197_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0___boxed(lean_object* v_mkAppend_5239_, lean_object* v_mkElem_5240_, lean_object* v_mkLit_5241_, lean_object* v_as_5242_, lean_object* v_sz_5243_, lean_object* v_i_5244_, lean_object* v_b_5245_, lean_object* v___y_5246_, lean_object* v___y_5247_){
_start:
{
size_t v_sz_boxed_5248_; size_t v_i_boxed_5249_; lean_object* v_res_5250_; 
v_sz_boxed_5248_ = lean_unbox_usize(v_sz_5243_);
lean_dec(v_sz_5243_);
v_i_boxed_5249_ = lean_unbox_usize(v_i_5244_);
lean_dec(v_i_5244_);
v_res_5250_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(v_mkAppend_5239_, v_mkElem_5240_, v_mkLit_5241_, v_as_5242_, v_sz_boxed_5248_, v_i_boxed_5249_, v_b_5245_, v___y_5246_, v___y_5247_);
lean_dec_ref(v___y_5246_);
lean_dec_ref(v_as_5242_);
return v_res_5250_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks(lean_object* v_chunks_5251_, lean_object* v_mkAppend_5252_, lean_object* v_mkElem_5253_, lean_object* v_mkLit_5254_, lean_object* v_a_5255_, lean_object* v_a_5256_){
_start:
{
lean_object* v_result_5257_; size_t v_sz_5258_; size_t v___x_5259_; lean_object* v___x_5260_; 
v_result_5257_ = lean_box(0);
v_sz_5258_ = lean_array_size(v_chunks_5251_);
v___x_5259_ = ((size_t)0ULL);
lean_inc_ref(v_mkLit_5254_);
v___x_5260_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(v_mkAppend_5252_, v_mkElem_5253_, v_mkLit_5254_, v_chunks_5251_, v_sz_5258_, v___x_5259_, v_result_5257_, v_a_5255_, v_a_5256_);
if (lean_obj_tag(v___x_5260_) == 0)
{
lean_object* v_a_5261_; lean_object* v_a_5262_; uint8_t v___x_5263_; 
v_a_5261_ = lean_ctor_get(v___x_5260_, 0);
v_a_5262_ = lean_ctor_get(v___x_5260_, 1);
v___x_5263_ = l_Lean_Syntax_isMissing(v_a_5261_);
if (v___x_5263_ == 0)
{
lean_dec_ref(v_mkLit_5254_);
return v___x_5260_;
}
else
{
lean_object* v___x_5264_; lean_object* v___x_5265_; 
lean_inc(v_a_5262_);
lean_dec_ref_known(v___x_5260_, 2);
v___x_5264_ = ((lean_object*)(l_Lean_versionString___closed__0));
lean_inc_ref(v_a_5255_);
v___x_5265_ = lean_apply_3(v_mkLit_5254_, v___x_5264_, v_a_5255_, v_a_5262_);
return v___x_5265_;
}
}
else
{
lean_dec_ref(v_mkLit_5254_);
return v___x_5260_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks___boxed(lean_object* v_chunks_5266_, lean_object* v_mkAppend_5267_, lean_object* v_mkElem_5268_, lean_object* v_mkLit_5269_, lean_object* v_a_5270_, lean_object* v_a_5271_){
_start:
{
lean_object* v_res_5272_; 
v_res_5272_ = l_Lean_TSyntax_expandInterpolatedStrChunks(v_chunks_5266_, v_mkAppend_5267_, v_mkElem_5268_, v_mkLit_5269_, v_a_5270_, v_a_5271_);
lean_dec_ref(v_a_5270_);
lean_dec_ref(v_chunks_5266_);
return v_res_5272_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0(lean_object* v_a_5277_, lean_object* v_b_5278_, lean_object* v___y_5279_, lean_object* v___y_5280_){
_start:
{
lean_object* v_ref_5281_; uint8_t v___x_5282_; lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5286_; lean_object* v___x_5287_; lean_object* v___x_5288_; 
v_ref_5281_ = lean_ctor_get(v___y_5279_, 5);
v___x_5282_ = 0;
v___x_5283_ = l_Lean_SourceInfo_fromRef(v_ref_5281_, v___x_5282_);
v___x_5284_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__1));
v___x_5285_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__2));
lean_inc(v___x_5283_);
v___x_5286_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5286_, 0, v___x_5283_);
lean_ctor_set(v___x_5286_, 1, v___x_5285_);
v___x_5287_ = l_Lean_Syntax_node3(v___x_5283_, v___x_5284_, v_a_5277_, v___x_5286_, v_b_5278_);
v___x_5288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5288_, 0, v___x_5287_);
lean_ctor_set(v___x_5288_, 1, v___y_5280_);
return v___x_5288_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0___boxed(lean_object* v_a_5289_, lean_object* v_b_5290_, lean_object* v___y_5291_, lean_object* v___y_5292_){
_start:
{
lean_object* v_res_5293_; 
v_res_5293_ = l_Lean_TSyntax_expandInterpolatedStr___lam__0(v_a_5289_, v_b_5290_, v___y_5291_, v___y_5292_);
lean_dec_ref(v___y_5291_);
return v_res_5293_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1(lean_object* v_ofInterpFn_5294_, lean_object* v_a_5295_, lean_object* v___y_5296_, lean_object* v___y_5297_){
_start:
{
lean_object* v_ref_5298_; uint8_t v___x_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; lean_object* v___x_5302_; lean_object* v___x_5303_; lean_object* v___x_5304_; lean_object* v___x_5305_; 
v_ref_5298_ = lean_ctor_get(v___y_5296_, 5);
v___x_5299_ = 0;
v___x_5300_ = l_Lean_SourceInfo_fromRef(v_ref_5298_, v___x_5299_);
v___x_5301_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_5302_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
lean_inc(v___x_5300_);
v___x_5303_ = l_Lean_Syntax_node1(v___x_5300_, v___x_5302_, v_a_5295_);
v___x_5304_ = l_Lean_Syntax_node2(v___x_5300_, v___x_5301_, v_ofInterpFn_5294_, v___x_5303_);
v___x_5305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5305_, 0, v___x_5304_);
lean_ctor_set(v___x_5305_, 1, v___y_5297_);
return v___x_5305_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed(lean_object* v_ofInterpFn_5306_, lean_object* v_a_5307_, lean_object* v___y_5308_, lean_object* v___y_5309_){
_start:
{
lean_object* v_res_5310_; 
v_res_5310_ = l_Lean_TSyntax_expandInterpolatedStr___lam__1(v_ofInterpFn_5306_, v_a_5307_, v___y_5308_, v___y_5309_);
lean_dec_ref(v___y_5308_);
return v_res_5310_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2(lean_object* v_ofLitFn_5311_, lean_object* v_s_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_){
_start:
{
lean_object* v_ref_5315_; uint8_t v___x_5316_; lean_object* v___x_5317_; lean_object* v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; lean_object* v___x_5322_; lean_object* v___x_5323_; lean_object* v___x_5324_; 
v_ref_5315_ = lean_ctor_get(v___y_5313_, 5);
v___x_5316_ = 0;
v___x_5317_ = l_Lean_SourceInfo_fromRef(v_ref_5315_, v___x_5316_);
v___x_5318_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_5319_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_5320_ = lean_box(2);
v___x_5321_ = l_Lean_Syntax_mkStrLit(v_s_5312_, v___x_5320_);
lean_inc(v___x_5317_);
v___x_5322_ = l_Lean_Syntax_node1(v___x_5317_, v___x_5319_, v___x_5321_);
v___x_5323_ = l_Lean_Syntax_node2(v___x_5317_, v___x_5318_, v_ofLitFn_5311_, v___x_5322_);
v___x_5324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5324_, 0, v___x_5323_);
lean_ctor_set(v___x_5324_, 1, v___y_5314_);
return v___x_5324_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed(lean_object* v_ofLitFn_5325_, lean_object* v_s_5326_, lean_object* v___y_5327_, lean_object* v___y_5328_){
_start:
{
lean_object* v_res_5329_; 
v_res_5329_ = l_Lean_TSyntax_expandInterpolatedStr___lam__2(v_ofLitFn_5325_, v_s_5326_, v___y_5327_, v___y_5328_);
lean_dec_ref(v___y_5327_);
return v_res_5329_;
}
}
static lean_object* _init_l_Lean_TSyntax_expandInterpolatedStr___closed__8(void){
_start:
{
lean_object* v___x_5347_; lean_object* v___x_5348_; 
v___x_5347_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_5348_ = l_String_toRawSubstring_x27(v___x_5347_);
return v___x_5348_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr(lean_object* v_interpStr_5369_, lean_object* v_type_5370_, lean_object* v_ofInterpFn_5371_, lean_object* v_ofLitFn_5372_, lean_object* v_a_5373_, lean_object* v_a_5374_){
_start:
{
lean_object* v___f_5375_; lean_object* v___f_5376_; lean_object* v___f_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; 
v___f_5375_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__0));
v___f_5376_ = lean_alloc_closure((void*)(l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed), 4, 1);
lean_closure_set(v___f_5376_, 0, v_ofInterpFn_5371_);
v___f_5377_ = lean_alloc_closure((void*)(l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed), 4, 1);
lean_closure_set(v___f_5377_, 0, v_ofLitFn_5372_);
v___x_5378_ = l_Lean_Syntax_getArgs(v_interpStr_5369_);
v___x_5379_ = l_Lean_TSyntax_expandInterpolatedStrChunks(v___x_5378_, v___f_5375_, v___f_5376_, v___f_5377_, v_a_5373_, v_a_5374_);
lean_dec_ref(v___x_5378_);
if (lean_obj_tag(v___x_5379_) == 0)
{
lean_object* v_a_5380_; lean_object* v_a_5381_; lean_object* v___x_5383_; uint8_t v_isShared_5384_; uint8_t v_isSharedCheck_5412_; 
v_a_5380_ = lean_ctor_get(v___x_5379_, 0);
v_a_5381_ = lean_ctor_get(v___x_5379_, 1);
v_isSharedCheck_5412_ = !lean_is_exclusive(v___x_5379_);
if (v_isSharedCheck_5412_ == 0)
{
v___x_5383_ = v___x_5379_;
v_isShared_5384_ = v_isSharedCheck_5412_;
goto v_resetjp_5382_;
}
else
{
lean_inc(v_a_5381_);
lean_inc(v_a_5380_);
lean_dec(v___x_5379_);
v___x_5383_ = lean_box(0);
v_isShared_5384_ = v_isSharedCheck_5412_;
goto v_resetjp_5382_;
}
v_resetjp_5382_:
{
lean_object* v_quotContext_5385_; lean_object* v_currMacroScope_5386_; lean_object* v_ref_5387_; uint8_t v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5395_; lean_object* v___x_5396_; lean_object* v___x_5397_; lean_object* v___x_5398_; lean_object* v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v___x_5402_; lean_object* v___x_5403_; lean_object* v___x_5404_; lean_object* v___x_5405_; lean_object* v___x_5406_; lean_object* v___x_5407_; lean_object* v___x_5408_; lean_object* v___x_5410_; 
v_quotContext_5385_ = lean_ctor_get(v_a_5373_, 1);
v_currMacroScope_5386_ = lean_ctor_get(v_a_5373_, 2);
v_ref_5387_ = lean_ctor_get(v_a_5373_, 5);
v___x_5388_ = 0;
v___x_5389_ = l_Lean_SourceInfo_fromRef(v_ref_5387_, v___x_5388_);
v___x_5390_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__2));
v___x_5391_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__4));
v___x_5392_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__5));
lean_inc_n(v___x_5389_, 7);
v___x_5393_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5393_, 0, v___x_5389_);
lean_ctor_set(v___x_5393_, 1, v___x_5392_);
v___x_5394_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__7));
v___x_5395_ = lean_obj_once(&l_Lean_TSyntax_expandInterpolatedStr___closed__8, &l_Lean_TSyntax_expandInterpolatedStr___closed__8_once, _init_l_Lean_TSyntax_expandInterpolatedStr___closed__8);
v___x_5396_ = lean_box(0);
lean_inc(v_currMacroScope_5386_);
lean_inc(v_quotContext_5385_);
v___x_5397_ = l_Lean_addMacroScope(v_quotContext_5385_, v___x_5396_, v_currMacroScope_5386_);
v___x_5398_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__16));
v___x_5399_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5399_, 0, v___x_5389_);
lean_ctor_set(v___x_5399_, 1, v___x_5395_);
lean_ctor_set(v___x_5399_, 2, v___x_5397_);
lean_ctor_set(v___x_5399_, 3, v___x_5398_);
v___x_5400_ = l_Lean_Syntax_node1(v___x_5389_, v___x_5394_, v___x_5399_);
v___x_5401_ = l_Lean_Syntax_node2(v___x_5389_, v___x_5391_, v___x_5393_, v___x_5400_);
v___x_5402_ = ((lean_object*)(l_Lean_toolchain___closed__0));
v___x_5403_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5403_, 0, v___x_5389_);
lean_ctor_set(v___x_5403_, 1, v___x_5402_);
v___x_5404_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_5405_ = l_Lean_Syntax_node1(v___x_5389_, v___x_5404_, v_type_5370_);
v___x_5406_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__17));
v___x_5407_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5407_, 0, v___x_5389_);
lean_ctor_set(v___x_5407_, 1, v___x_5406_);
v___x_5408_ = l_Lean_Syntax_node5(v___x_5389_, v___x_5390_, v___x_5401_, v_a_5380_, v___x_5403_, v___x_5405_, v___x_5407_);
if (v_isShared_5384_ == 0)
{
lean_ctor_set(v___x_5383_, 0, v___x_5408_);
v___x_5410_ = v___x_5383_;
goto v_reusejp_5409_;
}
else
{
lean_object* v_reuseFailAlloc_5411_; 
v_reuseFailAlloc_5411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5411_, 0, v___x_5408_);
lean_ctor_set(v_reuseFailAlloc_5411_, 1, v_a_5381_);
v___x_5410_ = v_reuseFailAlloc_5411_;
goto v_reusejp_5409_;
}
v_reusejp_5409_:
{
return v___x_5410_;
}
}
}
else
{
lean_object* v_a_5413_; lean_object* v_a_5414_; lean_object* v___x_5416_; uint8_t v_isShared_5417_; uint8_t v_isSharedCheck_5421_; 
lean_dec(v_type_5370_);
v_a_5413_ = lean_ctor_get(v___x_5379_, 0);
v_a_5414_ = lean_ctor_get(v___x_5379_, 1);
v_isSharedCheck_5421_ = !lean_is_exclusive(v___x_5379_);
if (v_isSharedCheck_5421_ == 0)
{
v___x_5416_ = v___x_5379_;
v_isShared_5417_ = v_isSharedCheck_5421_;
goto v_resetjp_5415_;
}
else
{
lean_inc(v_a_5414_);
lean_inc(v_a_5413_);
lean_dec(v___x_5379_);
v___x_5416_ = lean_box(0);
v_isShared_5417_ = v_isSharedCheck_5421_;
goto v_resetjp_5415_;
}
v_resetjp_5415_:
{
lean_object* v___x_5419_; 
if (v_isShared_5417_ == 0)
{
v___x_5419_ = v___x_5416_;
goto v_reusejp_5418_;
}
else
{
lean_object* v_reuseFailAlloc_5420_; 
v_reuseFailAlloc_5420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5420_, 0, v_a_5413_);
lean_ctor_set(v_reuseFailAlloc_5420_, 1, v_a_5414_);
v___x_5419_ = v_reuseFailAlloc_5420_;
goto v_reusejp_5418_;
}
v_reusejp_5418_:
{
return v___x_5419_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___boxed(lean_object* v_interpStr_5422_, lean_object* v_type_5423_, lean_object* v_ofInterpFn_5424_, lean_object* v_ofLitFn_5425_, lean_object* v_a_5426_, lean_object* v_a_5427_){
_start:
{
lean_object* v_res_5428_; 
v_res_5428_ = l_Lean_TSyntax_expandInterpolatedStr(v_interpStr_5422_, v_type_5423_, v_ofInterpFn_5424_, v_ofLitFn_5425_, v_a_5426_, v_a_5427_);
lean_dec_ref(v_a_5426_);
lean_dec(v_interpStr_5422_);
return v_res_5428_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString(lean_object* v_stx_5429_){
_start:
{
lean_object* v___x_5430_; lean_object* v___x_5431_; 
v___x_5430_ = lean_unsigned_to_nat(1u);
v___x_5431_ = l_Lean_Syntax_getArg(v_stx_5429_, v___x_5430_);
if (lean_obj_tag(v___x_5431_) == 1)
{
lean_object* v_kind_5432_; 
v_kind_5432_ = lean_ctor_get(v___x_5431_, 1);
lean_inc(v_kind_5432_);
if (lean_obj_tag(v_kind_5432_) == 1)
{
lean_object* v_pre_5433_; 
v_pre_5433_ = lean_ctor_get(v_kind_5432_, 0);
lean_inc(v_pre_5433_);
if (lean_obj_tag(v_pre_5433_) == 1)
{
lean_object* v_pre_5434_; 
v_pre_5434_ = lean_ctor_get(v_pre_5433_, 0);
lean_inc(v_pre_5434_);
if (lean_obj_tag(v_pre_5434_) == 1)
{
lean_object* v_pre_5435_; 
v_pre_5435_ = lean_ctor_get(v_pre_5434_, 0);
lean_inc(v_pre_5435_);
if (lean_obj_tag(v_pre_5435_) == 1)
{
lean_object* v_pre_5436_; 
v_pre_5436_ = lean_ctor_get(v_pre_5435_, 0);
if (lean_obj_tag(v_pre_5436_) == 0)
{
lean_object* v_args_5437_; lean_object* v_str_5438_; lean_object* v_str_5439_; lean_object* v_str_5440_; lean_object* v_str_5441_; lean_object* v___x_5442_; uint8_t v___x_5443_; 
v_args_5437_ = lean_ctor_get(v___x_5431_, 2);
lean_inc_ref(v_args_5437_);
lean_dec_ref_known(v___x_5431_, 3);
v_str_5438_ = lean_ctor_get(v_kind_5432_, 1);
lean_inc_ref(v_str_5438_);
lean_dec_ref_known(v_kind_5432_, 2);
v_str_5439_ = lean_ctor_get(v_pre_5433_, 1);
lean_inc_ref(v_str_5439_);
lean_dec_ref_known(v_pre_5433_, 2);
v_str_5440_ = lean_ctor_get(v_pre_5434_, 1);
lean_inc_ref(v_str_5440_);
lean_dec_ref_known(v_pre_5434_, 2);
v_str_5441_ = lean_ctor_get(v_pre_5435_, 1);
lean_inc_ref(v_str_5441_);
lean_dec_ref_known(v_pre_5435_, 2);
v___x_5442_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__0));
v___x_5443_ = lean_string_dec_eq(v_str_5441_, v___x_5442_);
lean_dec_ref(v_str_5441_);
if (v___x_5443_ == 0)
{
lean_object* v___x_5444_; 
lean_dec_ref(v_str_5440_);
lean_dec_ref(v_str_5439_);
lean_dec_ref(v_str_5438_);
lean_dec_ref(v_args_5437_);
v___x_5444_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5444_;
}
else
{
lean_object* v___x_5445_; uint8_t v___x_5446_; 
v___x_5445_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__1));
v___x_5446_ = lean_string_dec_eq(v_str_5440_, v___x_5445_);
lean_dec_ref(v_str_5440_);
if (v___x_5446_ == 0)
{
lean_object* v___x_5447_; 
lean_dec_ref(v_str_5439_);
lean_dec_ref(v_str_5438_);
lean_dec_ref(v_args_5437_);
v___x_5447_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5447_;
}
else
{
lean_object* v___x_5448_; uint8_t v___x_5449_; 
v___x_5448_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__0));
v___x_5449_ = lean_string_dec_eq(v_str_5439_, v___x_5448_);
lean_dec_ref(v_str_5439_);
if (v___x_5449_ == 0)
{
lean_object* v___x_5450_; 
lean_dec_ref(v_str_5438_);
lean_dec_ref(v_args_5437_);
v___x_5450_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5450_;
}
else
{
lean_object* v___x_5451_; uint8_t v___x_5452_; 
v___x_5451_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__1));
v___x_5452_ = lean_string_dec_eq(v_str_5438_, v___x_5451_);
lean_dec_ref(v_str_5438_);
if (v___x_5452_ == 0)
{
lean_object* v___x_5453_; 
lean_dec_ref(v_args_5437_);
v___x_5453_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5453_;
}
else
{
lean_object* v___x_5454_; lean_object* v___x_5455_; uint8_t v___x_5456_; 
v___x_5454_ = lean_array_get_size(v_args_5437_);
v___x_5455_ = lean_unsigned_to_nat(2u);
v___x_5456_ = lean_nat_dec_eq(v___x_5454_, v___x_5455_);
if (v___x_5456_ == 0)
{
lean_object* v___x_5457_; 
lean_dec_ref(v_args_5437_);
v___x_5457_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5457_;
}
else
{
lean_object* v___x_5458_; lean_object* v___x_5459_; 
v___x_5458_ = lean_unsigned_to_nat(0u);
v___x_5459_ = lean_array_fget(v_args_5437_, v___x_5458_);
lean_dec_ref(v_args_5437_);
if (lean_obj_tag(v___x_5459_) == 2)
{
lean_object* v_val_5460_; 
v_val_5460_ = lean_ctor_get(v___x_5459_, 1);
lean_inc_ref(v_val_5460_);
lean_dec_ref_known(v___x_5459_, 2);
return v_val_5460_;
}
else
{
lean_object* v___x_5461_; 
lean_dec(v___x_5459_);
v___x_5461_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5461_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_5462_; 
lean_dec_ref_known(v_pre_5435_, 2);
lean_dec_ref_known(v_pre_5434_, 2);
lean_dec_ref_known(v_pre_5433_, 2);
lean_dec_ref_known(v_kind_5432_, 2);
lean_dec_ref_known(v___x_5431_, 3);
v___x_5462_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5462_;
}
}
else
{
lean_object* v___x_5463_; 
lean_dec(v_pre_5435_);
lean_dec_ref_known(v_pre_5434_, 2);
lean_dec_ref_known(v_pre_5433_, 2);
lean_dec_ref_known(v_kind_5432_, 2);
lean_dec_ref_known(v___x_5431_, 3);
v___x_5463_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5463_;
}
}
else
{
lean_object* v___x_5464_; 
lean_dec_ref_known(v_pre_5433_, 2);
lean_dec(v_pre_5434_);
lean_dec_ref_known(v_kind_5432_, 2);
lean_dec_ref_known(v___x_5431_, 3);
v___x_5464_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5464_;
}
}
else
{
lean_object* v___x_5465_; 
lean_dec(v_pre_5433_);
lean_dec_ref_known(v_kind_5432_, 2);
lean_dec_ref_known(v___x_5431_, 3);
v___x_5465_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5465_;
}
}
else
{
lean_object* v___x_5466_; 
lean_dec(v_kind_5432_);
lean_dec_ref_known(v___x_5431_, 3);
v___x_5466_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5466_;
}
}
else
{
lean_object* v___x_5467_; 
lean_dec(v___x_5431_);
v___x_5467_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5467_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString___boxed(lean_object* v_stx_5468_){
_start:
{
lean_object* v_res_5469_; 
v_res_5469_ = l_Lean_TSyntax_getDocString(v_stx_5468_);
lean_dec(v_stx_5468_);
return v_res_5469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr(uint8_t v_x_5488_, lean_object* v_prec_5489_){
_start:
{
lean_object* v___y_5491_; lean_object* v___y_5498_; lean_object* v___y_5505_; lean_object* v___y_5512_; lean_object* v___y_5519_; lean_object* v___y_5526_; 
switch(v_x_5488_)
{
case 0:
{
lean_object* v___x_5532_; uint8_t v___x_5533_; 
v___x_5532_ = lean_unsigned_to_nat(1024u);
v___x_5533_ = lean_nat_dec_le(v___x_5532_, v_prec_5489_);
if (v___x_5533_ == 0)
{
lean_object* v___x_5534_; 
v___x_5534_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5491_ = v___x_5534_;
goto v___jp_5490_;
}
else
{
lean_object* v___x_5535_; 
v___x_5535_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5491_ = v___x_5535_;
goto v___jp_5490_;
}
}
case 1:
{
lean_object* v___x_5536_; uint8_t v___x_5537_; 
v___x_5536_ = lean_unsigned_to_nat(1024u);
v___x_5537_ = lean_nat_dec_le(v___x_5536_, v_prec_5489_);
if (v___x_5537_ == 0)
{
lean_object* v___x_5538_; 
v___x_5538_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5498_ = v___x_5538_;
goto v___jp_5497_;
}
else
{
lean_object* v___x_5539_; 
v___x_5539_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5498_ = v___x_5539_;
goto v___jp_5497_;
}
}
case 2:
{
lean_object* v___x_5540_; uint8_t v___x_5541_; 
v___x_5540_ = lean_unsigned_to_nat(1024u);
v___x_5541_ = lean_nat_dec_le(v___x_5540_, v_prec_5489_);
if (v___x_5541_ == 0)
{
lean_object* v___x_5542_; 
v___x_5542_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5505_ = v___x_5542_;
goto v___jp_5504_;
}
else
{
lean_object* v___x_5543_; 
v___x_5543_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5505_ = v___x_5543_;
goto v___jp_5504_;
}
}
case 3:
{
lean_object* v___x_5544_; uint8_t v___x_5545_; 
v___x_5544_ = lean_unsigned_to_nat(1024u);
v___x_5545_ = lean_nat_dec_le(v___x_5544_, v_prec_5489_);
if (v___x_5545_ == 0)
{
lean_object* v___x_5546_; 
v___x_5546_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5512_ = v___x_5546_;
goto v___jp_5511_;
}
else
{
lean_object* v___x_5547_; 
v___x_5547_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5512_ = v___x_5547_;
goto v___jp_5511_;
}
}
case 4:
{
lean_object* v___x_5548_; uint8_t v___x_5549_; 
v___x_5548_ = lean_unsigned_to_nat(1024u);
v___x_5549_ = lean_nat_dec_le(v___x_5548_, v_prec_5489_);
if (v___x_5549_ == 0)
{
lean_object* v___x_5550_; 
v___x_5550_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5519_ = v___x_5550_;
goto v___jp_5518_;
}
else
{
lean_object* v___x_5551_; 
v___x_5551_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5519_ = v___x_5551_;
goto v___jp_5518_;
}
}
default: 
{
lean_object* v___x_5552_; uint8_t v___x_5553_; 
v___x_5552_ = lean_unsigned_to_nat(1024u);
v___x_5553_ = lean_nat_dec_le(v___x_5552_, v_prec_5489_);
if (v___x_5553_ == 0)
{
lean_object* v___x_5554_; 
v___x_5554_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5526_ = v___x_5554_;
goto v___jp_5525_;
}
else
{
lean_object* v___x_5555_; 
v___x_5555_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5526_ = v___x_5555_;
goto v___jp_5525_;
}
}
}
v___jp_5490_:
{
lean_object* v___x_5492_; lean_object* v___x_5493_; uint8_t v___x_5494_; lean_object* v___x_5495_; lean_object* v___x_5496_; 
v___x_5492_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__1));
lean_inc(v___y_5491_);
v___x_5493_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5493_, 0, v___y_5491_);
lean_ctor_set(v___x_5493_, 1, v___x_5492_);
v___x_5494_ = 0;
v___x_5495_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5495_, 0, v___x_5493_);
lean_ctor_set_uint8(v___x_5495_, sizeof(void*)*1, v___x_5494_);
v___x_5496_ = l_Repr_addAppParen(v___x_5495_, v_prec_5489_);
return v___x_5496_;
}
v___jp_5497_:
{
lean_object* v___x_5499_; lean_object* v___x_5500_; uint8_t v___x_5501_; lean_object* v___x_5502_; lean_object* v___x_5503_; 
v___x_5499_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__3));
lean_inc(v___y_5498_);
v___x_5500_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5500_, 0, v___y_5498_);
lean_ctor_set(v___x_5500_, 1, v___x_5499_);
v___x_5501_ = 0;
v___x_5502_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5502_, 0, v___x_5500_);
lean_ctor_set_uint8(v___x_5502_, sizeof(void*)*1, v___x_5501_);
v___x_5503_ = l_Repr_addAppParen(v___x_5502_, v_prec_5489_);
return v___x_5503_;
}
v___jp_5504_:
{
lean_object* v___x_5506_; lean_object* v___x_5507_; uint8_t v___x_5508_; lean_object* v___x_5509_; lean_object* v___x_5510_; 
v___x_5506_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__5));
lean_inc(v___y_5505_);
v___x_5507_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5507_, 0, v___y_5505_);
lean_ctor_set(v___x_5507_, 1, v___x_5506_);
v___x_5508_ = 0;
v___x_5509_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5509_, 0, v___x_5507_);
lean_ctor_set_uint8(v___x_5509_, sizeof(void*)*1, v___x_5508_);
v___x_5510_ = l_Repr_addAppParen(v___x_5509_, v_prec_5489_);
return v___x_5510_;
}
v___jp_5511_:
{
lean_object* v___x_5513_; lean_object* v___x_5514_; uint8_t v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; 
v___x_5513_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__7));
lean_inc(v___y_5512_);
v___x_5514_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5514_, 0, v___y_5512_);
lean_ctor_set(v___x_5514_, 1, v___x_5513_);
v___x_5515_ = 0;
v___x_5516_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5516_, 0, v___x_5514_);
lean_ctor_set_uint8(v___x_5516_, sizeof(void*)*1, v___x_5515_);
v___x_5517_ = l_Repr_addAppParen(v___x_5516_, v_prec_5489_);
return v___x_5517_;
}
v___jp_5518_:
{
lean_object* v___x_5520_; lean_object* v___x_5521_; uint8_t v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; 
v___x_5520_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__9));
lean_inc(v___y_5519_);
v___x_5521_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5521_, 0, v___y_5519_);
lean_ctor_set(v___x_5521_, 1, v___x_5520_);
v___x_5522_ = 0;
v___x_5523_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5523_, 0, v___x_5521_);
lean_ctor_set_uint8(v___x_5523_, sizeof(void*)*1, v___x_5522_);
v___x_5524_ = l_Repr_addAppParen(v___x_5523_, v_prec_5489_);
return v___x_5524_;
}
v___jp_5525_:
{
lean_object* v___x_5527_; lean_object* v___x_5528_; uint8_t v___x_5529_; lean_object* v___x_5530_; lean_object* v___x_5531_; 
v___x_5527_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__11));
lean_inc(v___y_5526_);
v___x_5528_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5528_, 0, v___y_5526_);
lean_ctor_set(v___x_5528_, 1, v___x_5527_);
v___x_5529_ = 0;
v___x_5530_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5530_, 0, v___x_5528_);
lean_ctor_set_uint8(v___x_5530_, sizeof(void*)*1, v___x_5529_);
v___x_5531_ = l_Repr_addAppParen(v___x_5530_, v_prec_5489_);
return v___x_5531_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr___boxed(lean_object* v_x_5556_, lean_object* v_prec_5557_){
_start:
{
uint8_t v_x_329__boxed_5558_; lean_object* v_res_5559_; 
v_x_329__boxed_5558_ = lean_unbox(v_x_5556_);
v_res_5559_ = l_Lean_Meta_instReprTransparencyMode_repr(v_x_329__boxed_5558_, v_prec_5557_);
lean_dec(v_prec_5557_);
return v_res_5559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr(uint8_t v_x_5571_, lean_object* v_prec_5572_){
_start:
{
lean_object* v___y_5574_; lean_object* v___y_5581_; lean_object* v___y_5588_; 
switch(v_x_5571_)
{
case 0:
{
lean_object* v___x_5594_; uint8_t v___x_5595_; 
v___x_5594_ = lean_unsigned_to_nat(1024u);
v___x_5595_ = lean_nat_dec_le(v___x_5594_, v_prec_5572_);
if (v___x_5595_ == 0)
{
lean_object* v___x_5596_; 
v___x_5596_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5574_ = v___x_5596_;
goto v___jp_5573_;
}
else
{
lean_object* v___x_5597_; 
v___x_5597_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5574_ = v___x_5597_;
goto v___jp_5573_;
}
}
case 1:
{
lean_object* v___x_5598_; uint8_t v___x_5599_; 
v___x_5598_ = lean_unsigned_to_nat(1024u);
v___x_5599_ = lean_nat_dec_le(v___x_5598_, v_prec_5572_);
if (v___x_5599_ == 0)
{
lean_object* v___x_5600_; 
v___x_5600_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5581_ = v___x_5600_;
goto v___jp_5580_;
}
else
{
lean_object* v___x_5601_; 
v___x_5601_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5581_ = v___x_5601_;
goto v___jp_5580_;
}
}
default: 
{
lean_object* v___x_5602_; uint8_t v___x_5603_; 
v___x_5602_ = lean_unsigned_to_nat(1024u);
v___x_5603_ = lean_nat_dec_le(v___x_5602_, v_prec_5572_);
if (v___x_5603_ == 0)
{
lean_object* v___x_5604_; 
v___x_5604_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5588_ = v___x_5604_;
goto v___jp_5587_;
}
else
{
lean_object* v___x_5605_; 
v___x_5605_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5588_ = v___x_5605_;
goto v___jp_5587_;
}
}
}
v___jp_5573_:
{
lean_object* v___x_5575_; lean_object* v___x_5576_; uint8_t v___x_5577_; lean_object* v___x_5578_; lean_object* v___x_5579_; 
v___x_5575_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__1));
lean_inc(v___y_5574_);
v___x_5576_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5576_, 0, v___y_5574_);
lean_ctor_set(v___x_5576_, 1, v___x_5575_);
v___x_5577_ = 0;
v___x_5578_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5578_, 0, v___x_5576_);
lean_ctor_set_uint8(v___x_5578_, sizeof(void*)*1, v___x_5577_);
v___x_5579_ = l_Repr_addAppParen(v___x_5578_, v_prec_5572_);
return v___x_5579_;
}
v___jp_5580_:
{
lean_object* v___x_5582_; lean_object* v___x_5583_; uint8_t v___x_5584_; lean_object* v___x_5585_; lean_object* v___x_5586_; 
v___x_5582_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__3));
lean_inc(v___y_5581_);
v___x_5583_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5583_, 0, v___y_5581_);
lean_ctor_set(v___x_5583_, 1, v___x_5582_);
v___x_5584_ = 0;
v___x_5585_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5585_, 0, v___x_5583_);
lean_ctor_set_uint8(v___x_5585_, sizeof(void*)*1, v___x_5584_);
v___x_5586_ = l_Repr_addAppParen(v___x_5585_, v_prec_5572_);
return v___x_5586_;
}
v___jp_5587_:
{
lean_object* v___x_5589_; lean_object* v___x_5590_; uint8_t v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5593_; 
v___x_5589_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__5));
lean_inc(v___y_5588_);
v___x_5590_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5590_, 0, v___y_5588_);
lean_ctor_set(v___x_5590_, 1, v___x_5589_);
v___x_5591_ = 0;
v___x_5592_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5592_, 0, v___x_5590_);
lean_ctor_set_uint8(v___x_5592_, sizeof(void*)*1, v___x_5591_);
v___x_5593_ = l_Repr_addAppParen(v___x_5592_, v_prec_5572_);
return v___x_5593_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr___boxed(lean_object* v_x_5606_, lean_object* v_prec_5607_){
_start:
{
uint8_t v_x_167__boxed_5608_; lean_object* v_res_5609_; 
v_x_167__boxed_5608_ = lean_unbox(v_x_5606_);
v_res_5609_ = l_Lean_Meta_instReprEtaStructMode_repr(v_x_167__boxed_5608_, v_prec_5607_);
lean_dec(v_prec_5607_);
return v_res_5609_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_5621_; lean_object* v___x_5622_; 
v___x_5621_ = lean_unsigned_to_nat(8u);
v___x_5622_ = lean_nat_to_int(v___x_5621_);
return v___x_5622_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_5632_; lean_object* v___x_5633_; 
v___x_5632_ = lean_unsigned_to_nat(13u);
v___x_5633_ = lean_nat_to_int(v___x_5632_);
return v___x_5633_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_5643_; lean_object* v___x_5644_; 
v___x_5643_ = lean_unsigned_to_nat(10u);
v___x_5644_ = lean_nat_to_int(v___x_5643_);
return v___x_5644_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21(void){
_start:
{
lean_object* v___x_5648_; lean_object* v___x_5649_; 
v___x_5648_ = lean_unsigned_to_nat(14u);
v___x_5649_ = lean_nat_to_int(v___x_5648_);
return v___x_5649_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24(void){
_start:
{
lean_object* v___x_5653_; lean_object* v___x_5654_; 
v___x_5653_ = lean_unsigned_to_nat(19u);
v___x_5654_ = lean_nat_to_int(v___x_5653_);
return v___x_5654_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27(void){
_start:
{
lean_object* v___x_5658_; lean_object* v___x_5659_; 
v___x_5658_ = lean_unsigned_to_nat(20u);
v___x_5659_ = lean_nat_to_int(v___x_5658_);
return v___x_5659_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32(void){
_start:
{
lean_object* v___x_5666_; lean_object* v___x_5667_; 
v___x_5666_ = lean_unsigned_to_nat(9u);
v___x_5667_ = lean_nat_to_int(v___x_5666_);
return v___x_5667_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37(void){
_start:
{
lean_object* v___x_5674_; lean_object* v___x_5675_; 
v___x_5674_ = lean_unsigned_to_nat(12u);
v___x_5675_ = lean_nat_to_int(v___x_5674_);
return v___x_5675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg(lean_object* v_x_5682_){
_start:
{
uint8_t v_zeta_5683_; uint8_t v_beta_5684_; uint8_t v_eta_5685_; uint8_t v_etaStruct_5686_; uint8_t v_iota_5687_; uint8_t v_proj_5688_; uint8_t v_decide_5689_; uint8_t v_autoUnfold_5690_; uint8_t v_failIfUnchanged_5691_; uint8_t v_unfoldPartialApp_5692_; uint8_t v_zetaDelta_5693_; uint8_t v_index_5694_; uint8_t v_zetaUnused_5695_; uint8_t v_zetaHave_5696_; uint8_t v_locals_5697_; uint8_t v_instances_5698_; lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; uint8_t v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; lean_object* v___x_5718_; lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5721_; lean_object* v___x_5722_; lean_object* v___x_5723_; lean_object* v___x_5724_; lean_object* v___x_5725_; lean_object* v___x_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; lean_object* v___x_5731_; lean_object* v___x_5732_; lean_object* v___x_5733_; lean_object* v___x_5734_; lean_object* v___x_5735_; lean_object* v___x_5736_; lean_object* v___x_5737_; lean_object* v___x_5738_; lean_object* v___x_5739_; lean_object* v___x_5740_; lean_object* v___x_5741_; lean_object* v___x_5742_; lean_object* v___x_5743_; lean_object* v___x_5744_; lean_object* v___x_5745_; lean_object* v___x_5746_; lean_object* v___x_5747_; lean_object* v___x_5748_; lean_object* v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5760_; lean_object* v___x_5761_; lean_object* v___x_5762_; lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; lean_object* v___x_5768_; lean_object* v___x_5769_; lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; lean_object* v___x_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; lean_object* v___x_5807_; lean_object* v___x_5808_; lean_object* v___x_5809_; lean_object* v___x_5810_; lean_object* v___x_5811_; lean_object* v___x_5812_; lean_object* v___x_5813_; lean_object* v___x_5814_; lean_object* v___x_5815_; lean_object* v___x_5816_; lean_object* v___x_5817_; lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5822_; lean_object* v___x_5823_; lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; lean_object* v___x_5830_; lean_object* v___x_5831_; lean_object* v___x_5832_; lean_object* v___x_5833_; lean_object* v___x_5834_; lean_object* v___x_5835_; lean_object* v___x_5836_; lean_object* v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5839_; lean_object* v___x_5840_; lean_object* v___x_5841_; lean_object* v___x_5842_; lean_object* v___x_5843_; lean_object* v___x_5844_; lean_object* v___x_5845_; lean_object* v___x_5846_; lean_object* v___x_5847_; lean_object* v___x_5848_; lean_object* v___x_5849_; lean_object* v___x_5850_; lean_object* v___x_5851_; lean_object* v___x_5852_; lean_object* v___x_5853_; lean_object* v___x_5854_; lean_object* v___x_5855_; lean_object* v___x_5856_; lean_object* v___x_5857_; lean_object* v___x_5858_; lean_object* v___x_5859_; 
v_zeta_5683_ = lean_ctor_get_uint8(v_x_5682_, 0);
v_beta_5684_ = lean_ctor_get_uint8(v_x_5682_, 1);
v_eta_5685_ = lean_ctor_get_uint8(v_x_5682_, 2);
v_etaStruct_5686_ = lean_ctor_get_uint8(v_x_5682_, 3);
v_iota_5687_ = lean_ctor_get_uint8(v_x_5682_, 4);
v_proj_5688_ = lean_ctor_get_uint8(v_x_5682_, 5);
v_decide_5689_ = lean_ctor_get_uint8(v_x_5682_, 6);
v_autoUnfold_5690_ = lean_ctor_get_uint8(v_x_5682_, 7);
v_failIfUnchanged_5691_ = lean_ctor_get_uint8(v_x_5682_, 8);
v_unfoldPartialApp_5692_ = lean_ctor_get_uint8(v_x_5682_, 9);
v_zetaDelta_5693_ = lean_ctor_get_uint8(v_x_5682_, 10);
v_index_5694_ = lean_ctor_get_uint8(v_x_5682_, 11);
v_zetaUnused_5695_ = lean_ctor_get_uint8(v_x_5682_, 12);
v_zetaHave_5696_ = lean_ctor_get_uint8(v_x_5682_, 13);
v_locals_5697_ = lean_ctor_get_uint8(v_x_5682_, 14);
v_instances_5698_ = lean_ctor_get_uint8(v_x_5682_, 15);
v___x_5699_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5));
v___x_5700_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__3));
v___x_5701_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__4, &l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4);
v___x_5702_ = lean_unsigned_to_nat(0u);
v___x_5703_ = l_Bool_repr___redArg(v_zeta_5683_);
v___x_5704_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5704_, 0, v___x_5701_);
lean_ctor_set(v___x_5704_, 1, v___x_5703_);
v___x_5705_ = 0;
v___x_5706_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5706_, 0, v___x_5704_);
lean_ctor_set_uint8(v___x_5706_, sizeof(void*)*1, v___x_5705_);
v___x_5707_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5707_, 0, v___x_5700_);
lean_ctor_set(v___x_5707_, 1, v___x_5706_);
v___x_5708_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4));
v___x_5709_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5709_, 0, v___x_5707_);
lean_ctor_set(v___x_5709_, 1, v___x_5708_);
v___x_5710_ = lean_box(1);
v___x_5711_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5711_, 0, v___x_5709_);
lean_ctor_set(v___x_5711_, 1, v___x_5710_);
v___x_5712_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__6));
v___x_5713_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5713_, 0, v___x_5711_);
lean_ctor_set(v___x_5713_, 1, v___x_5712_);
v___x_5714_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5714_, 0, v___x_5713_);
lean_ctor_set(v___x_5714_, 1, v___x_5699_);
v___x_5715_ = l_Bool_repr___redArg(v_beta_5684_);
v___x_5716_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5716_, 0, v___x_5701_);
lean_ctor_set(v___x_5716_, 1, v___x_5715_);
v___x_5717_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5717_, 0, v___x_5716_);
lean_ctor_set_uint8(v___x_5717_, sizeof(void*)*1, v___x_5705_);
v___x_5718_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5718_, 0, v___x_5714_);
lean_ctor_set(v___x_5718_, 1, v___x_5717_);
v___x_5719_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5719_, 0, v___x_5718_);
lean_ctor_set(v___x_5719_, 1, v___x_5708_);
v___x_5720_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5720_, 0, v___x_5719_);
lean_ctor_set(v___x_5720_, 1, v___x_5710_);
v___x_5721_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__8));
v___x_5722_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5722_, 0, v___x_5720_);
lean_ctor_set(v___x_5722_, 1, v___x_5721_);
v___x_5723_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5723_, 0, v___x_5722_);
lean_ctor_set(v___x_5723_, 1, v___x_5699_);
v___x_5724_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_5725_ = l_Bool_repr___redArg(v_eta_5685_);
v___x_5726_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5726_, 0, v___x_5724_);
lean_ctor_set(v___x_5726_, 1, v___x_5725_);
v___x_5727_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5727_, 0, v___x_5726_);
lean_ctor_set_uint8(v___x_5727_, sizeof(void*)*1, v___x_5705_);
v___x_5728_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5728_, 0, v___x_5723_);
lean_ctor_set(v___x_5728_, 1, v___x_5727_);
v___x_5729_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5729_, 0, v___x_5728_);
lean_ctor_set(v___x_5729_, 1, v___x_5708_);
v___x_5730_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5730_, 0, v___x_5729_);
lean_ctor_set(v___x_5730_, 1, v___x_5710_);
v___x_5731_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__10));
v___x_5732_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5732_, 0, v___x_5730_);
lean_ctor_set(v___x_5732_, 1, v___x_5731_);
v___x_5733_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5733_, 0, v___x_5732_);
lean_ctor_set(v___x_5733_, 1, v___x_5699_);
v___x_5734_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11);
v___x_5735_ = l_Lean_Meta_instReprEtaStructMode_repr(v_etaStruct_5686_, v___x_5702_);
v___x_5736_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5736_, 0, v___x_5734_);
lean_ctor_set(v___x_5736_, 1, v___x_5735_);
v___x_5737_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5737_, 0, v___x_5736_);
lean_ctor_set_uint8(v___x_5737_, sizeof(void*)*1, v___x_5705_);
v___x_5738_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5738_, 0, v___x_5733_);
lean_ctor_set(v___x_5738_, 1, v___x_5737_);
v___x_5739_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5739_, 0, v___x_5738_);
lean_ctor_set(v___x_5739_, 1, v___x_5708_);
v___x_5740_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5740_, 0, v___x_5739_);
lean_ctor_set(v___x_5740_, 1, v___x_5710_);
v___x_5741_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__13));
v___x_5742_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5742_, 0, v___x_5740_);
lean_ctor_set(v___x_5742_, 1, v___x_5741_);
v___x_5743_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5743_, 0, v___x_5742_);
lean_ctor_set(v___x_5743_, 1, v___x_5699_);
v___x_5744_ = l_Bool_repr___redArg(v_iota_5687_);
v___x_5745_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5745_, 0, v___x_5701_);
lean_ctor_set(v___x_5745_, 1, v___x_5744_);
v___x_5746_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5746_, 0, v___x_5745_);
lean_ctor_set_uint8(v___x_5746_, sizeof(void*)*1, v___x_5705_);
v___x_5747_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5747_, 0, v___x_5743_);
lean_ctor_set(v___x_5747_, 1, v___x_5746_);
v___x_5748_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5748_, 0, v___x_5747_);
lean_ctor_set(v___x_5748_, 1, v___x_5708_);
v___x_5749_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5749_, 0, v___x_5748_);
lean_ctor_set(v___x_5749_, 1, v___x_5710_);
v___x_5750_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__15));
v___x_5751_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5751_, 0, v___x_5749_);
lean_ctor_set(v___x_5751_, 1, v___x_5750_);
v___x_5752_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5752_, 0, v___x_5751_);
lean_ctor_set(v___x_5752_, 1, v___x_5699_);
v___x_5753_ = l_Bool_repr___redArg(v_proj_5688_);
v___x_5754_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5754_, 0, v___x_5701_);
lean_ctor_set(v___x_5754_, 1, v___x_5753_);
v___x_5755_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5755_, 0, v___x_5754_);
lean_ctor_set_uint8(v___x_5755_, sizeof(void*)*1, v___x_5705_);
v___x_5756_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5756_, 0, v___x_5752_);
lean_ctor_set(v___x_5756_, 1, v___x_5755_);
v___x_5757_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5757_, 0, v___x_5756_);
lean_ctor_set(v___x_5757_, 1, v___x_5708_);
v___x_5758_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5758_, 0, v___x_5757_);
lean_ctor_set(v___x_5758_, 1, v___x_5710_);
v___x_5759_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__17));
v___x_5760_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5760_, 0, v___x_5758_);
lean_ctor_set(v___x_5760_, 1, v___x_5759_);
v___x_5761_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5761_, 0, v___x_5760_);
lean_ctor_set(v___x_5761_, 1, v___x_5699_);
v___x_5762_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__18, &l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18);
v___x_5763_ = l_Bool_repr___redArg(v_decide_5689_);
v___x_5764_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5764_, 0, v___x_5762_);
lean_ctor_set(v___x_5764_, 1, v___x_5763_);
v___x_5765_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5765_, 0, v___x_5764_);
lean_ctor_set_uint8(v___x_5765_, sizeof(void*)*1, v___x_5705_);
v___x_5766_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5766_, 0, v___x_5761_);
lean_ctor_set(v___x_5766_, 1, v___x_5765_);
v___x_5767_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5767_, 0, v___x_5766_);
lean_ctor_set(v___x_5767_, 1, v___x_5708_);
v___x_5768_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5768_, 0, v___x_5767_);
lean_ctor_set(v___x_5768_, 1, v___x_5710_);
v___x_5769_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__20));
v___x_5770_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5770_, 0, v___x_5768_);
lean_ctor_set(v___x_5770_, 1, v___x_5769_);
v___x_5771_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5771_, 0, v___x_5770_);
lean_ctor_set(v___x_5771_, 1, v___x_5699_);
v___x_5772_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__21, &l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21);
v___x_5773_ = l_Bool_repr___redArg(v_autoUnfold_5690_);
v___x_5774_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5774_, 0, v___x_5772_);
lean_ctor_set(v___x_5774_, 1, v___x_5773_);
v___x_5775_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5775_, 0, v___x_5774_);
lean_ctor_set_uint8(v___x_5775_, sizeof(void*)*1, v___x_5705_);
v___x_5776_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5776_, 0, v___x_5771_);
lean_ctor_set(v___x_5776_, 1, v___x_5775_);
v___x_5777_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5777_, 0, v___x_5776_);
lean_ctor_set(v___x_5777_, 1, v___x_5708_);
v___x_5778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5778_, 0, v___x_5777_);
lean_ctor_set(v___x_5778_, 1, v___x_5710_);
v___x_5779_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__23));
v___x_5780_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5780_, 0, v___x_5778_);
lean_ctor_set(v___x_5780_, 1, v___x_5779_);
v___x_5781_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5781_, 0, v___x_5780_);
lean_ctor_set(v___x_5781_, 1, v___x_5699_);
v___x_5782_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__24, &l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24);
v___x_5783_ = l_Bool_repr___redArg(v_failIfUnchanged_5691_);
v___x_5784_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5784_, 0, v___x_5782_);
lean_ctor_set(v___x_5784_, 1, v___x_5783_);
v___x_5785_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5785_, 0, v___x_5784_);
lean_ctor_set_uint8(v___x_5785_, sizeof(void*)*1, v___x_5705_);
v___x_5786_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5786_, 0, v___x_5781_);
lean_ctor_set(v___x_5786_, 1, v___x_5785_);
v___x_5787_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5787_, 0, v___x_5786_);
lean_ctor_set(v___x_5787_, 1, v___x_5708_);
v___x_5788_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5788_, 0, v___x_5787_);
lean_ctor_set(v___x_5788_, 1, v___x_5710_);
v___x_5789_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__26));
v___x_5790_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5790_, 0, v___x_5788_);
lean_ctor_set(v___x_5790_, 1, v___x_5789_);
v___x_5791_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5791_, 0, v___x_5790_);
lean_ctor_set(v___x_5791_, 1, v___x_5699_);
v___x_5792_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__27, &l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27);
v___x_5793_ = l_Bool_repr___redArg(v_unfoldPartialApp_5692_);
v___x_5794_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5794_, 0, v___x_5792_);
lean_ctor_set(v___x_5794_, 1, v___x_5793_);
v___x_5795_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5795_, 0, v___x_5794_);
lean_ctor_set_uint8(v___x_5795_, sizeof(void*)*1, v___x_5705_);
v___x_5796_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5796_, 0, v___x_5791_);
lean_ctor_set(v___x_5796_, 1, v___x_5795_);
v___x_5797_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5797_, 0, v___x_5796_);
lean_ctor_set(v___x_5797_, 1, v___x_5708_);
v___x_5798_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5798_, 0, v___x_5797_);
lean_ctor_set(v___x_5798_, 1, v___x_5710_);
v___x_5799_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__29));
v___x_5800_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5800_, 0, v___x_5798_);
lean_ctor_set(v___x_5800_, 1, v___x_5799_);
v___x_5801_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5801_, 0, v___x_5800_);
lean_ctor_set(v___x_5801_, 1, v___x_5699_);
v___x_5802_ = l_Bool_repr___redArg(v_zetaDelta_5693_);
v___x_5803_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5803_, 0, v___x_5734_);
lean_ctor_set(v___x_5803_, 1, v___x_5802_);
v___x_5804_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5804_, 0, v___x_5803_);
lean_ctor_set_uint8(v___x_5804_, sizeof(void*)*1, v___x_5705_);
v___x_5805_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5805_, 0, v___x_5801_);
lean_ctor_set(v___x_5805_, 1, v___x_5804_);
v___x_5806_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5806_, 0, v___x_5805_);
lean_ctor_set(v___x_5806_, 1, v___x_5708_);
v___x_5807_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5807_, 0, v___x_5806_);
lean_ctor_set(v___x_5807_, 1, v___x_5710_);
v___x_5808_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__31));
v___x_5809_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5809_, 0, v___x_5807_);
lean_ctor_set(v___x_5809_, 1, v___x_5808_);
v___x_5810_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5810_, 0, v___x_5809_);
lean_ctor_set(v___x_5810_, 1, v___x_5699_);
v___x_5811_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__32, &l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32);
v___x_5812_ = l_Bool_repr___redArg(v_index_5694_);
v___x_5813_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5813_, 0, v___x_5811_);
lean_ctor_set(v___x_5813_, 1, v___x_5812_);
v___x_5814_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5814_, 0, v___x_5813_);
lean_ctor_set_uint8(v___x_5814_, sizeof(void*)*1, v___x_5705_);
v___x_5815_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5815_, 0, v___x_5810_);
lean_ctor_set(v___x_5815_, 1, v___x_5814_);
v___x_5816_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5816_, 0, v___x_5815_);
lean_ctor_set(v___x_5816_, 1, v___x_5708_);
v___x_5817_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5817_, 0, v___x_5816_);
lean_ctor_set(v___x_5817_, 1, v___x_5710_);
v___x_5818_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__34));
v___x_5819_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5819_, 0, v___x_5817_);
lean_ctor_set(v___x_5819_, 1, v___x_5818_);
v___x_5820_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5820_, 0, v___x_5819_);
lean_ctor_set(v___x_5820_, 1, v___x_5699_);
v___x_5821_ = l_Bool_repr___redArg(v_zetaUnused_5695_);
v___x_5822_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5822_, 0, v___x_5772_);
lean_ctor_set(v___x_5822_, 1, v___x_5821_);
v___x_5823_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5823_, 0, v___x_5822_);
lean_ctor_set_uint8(v___x_5823_, sizeof(void*)*1, v___x_5705_);
v___x_5824_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5824_, 0, v___x_5820_);
lean_ctor_set(v___x_5824_, 1, v___x_5823_);
v___x_5825_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5825_, 0, v___x_5824_);
lean_ctor_set(v___x_5825_, 1, v___x_5708_);
v___x_5826_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5826_, 0, v___x_5825_);
lean_ctor_set(v___x_5826_, 1, v___x_5710_);
v___x_5827_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__36));
v___x_5828_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5828_, 0, v___x_5826_);
lean_ctor_set(v___x_5828_, 1, v___x_5827_);
v___x_5829_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5829_, 0, v___x_5828_);
lean_ctor_set(v___x_5829_, 1, v___x_5699_);
v___x_5830_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__37, &l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37);
v___x_5831_ = l_Bool_repr___redArg(v_zetaHave_5696_);
v___x_5832_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5832_, 0, v___x_5830_);
lean_ctor_set(v___x_5832_, 1, v___x_5831_);
v___x_5833_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5833_, 0, v___x_5832_);
lean_ctor_set_uint8(v___x_5833_, sizeof(void*)*1, v___x_5705_);
v___x_5834_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5834_, 0, v___x_5829_);
lean_ctor_set(v___x_5834_, 1, v___x_5833_);
v___x_5835_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5835_, 0, v___x_5834_);
lean_ctor_set(v___x_5835_, 1, v___x_5708_);
v___x_5836_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5836_, 0, v___x_5835_);
lean_ctor_set(v___x_5836_, 1, v___x_5710_);
v___x_5837_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__39));
v___x_5838_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5838_, 0, v___x_5836_);
lean_ctor_set(v___x_5838_, 1, v___x_5837_);
v___x_5839_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5839_, 0, v___x_5838_);
lean_ctor_set(v___x_5839_, 1, v___x_5699_);
v___x_5840_ = l_Bool_repr___redArg(v_locals_5697_);
v___x_5841_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5841_, 0, v___x_5762_);
lean_ctor_set(v___x_5841_, 1, v___x_5840_);
v___x_5842_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5842_, 0, v___x_5841_);
lean_ctor_set_uint8(v___x_5842_, sizeof(void*)*1, v___x_5705_);
v___x_5843_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5843_, 0, v___x_5839_);
lean_ctor_set(v___x_5843_, 1, v___x_5842_);
v___x_5844_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5844_, 0, v___x_5843_);
lean_ctor_set(v___x_5844_, 1, v___x_5708_);
v___x_5845_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5845_, 0, v___x_5844_);
lean_ctor_set(v___x_5845_, 1, v___x_5710_);
v___x_5846_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__41));
v___x_5847_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5847_, 0, v___x_5845_);
lean_ctor_set(v___x_5847_, 1, v___x_5846_);
v___x_5848_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5848_, 0, v___x_5847_);
lean_ctor_set(v___x_5848_, 1, v___x_5699_);
v___x_5849_ = l_Bool_repr___redArg(v_instances_5698_);
v___x_5850_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5850_, 0, v___x_5734_);
lean_ctor_set(v___x_5850_, 1, v___x_5849_);
v___x_5851_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5851_, 0, v___x_5850_);
lean_ctor_set_uint8(v___x_5851_, sizeof(void*)*1, v___x_5705_);
v___x_5852_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5852_, 0, v___x_5848_);
lean_ctor_set(v___x_5852_, 1, v___x_5851_);
v___x_5853_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_5854_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_5855_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5855_, 0, v___x_5854_);
lean_ctor_set(v___x_5855_, 1, v___x_5852_);
v___x_5856_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_5857_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5857_, 0, v___x_5855_);
lean_ctor_set(v___x_5857_, 1, v___x_5856_);
v___x_5858_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5858_, 0, v___x_5853_);
lean_ctor_set(v___x_5858_, 1, v___x_5857_);
v___x_5859_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5859_, 0, v___x_5858_);
lean_ctor_set_uint8(v___x_5859_, sizeof(void*)*1, v___x_5705_);
return v___x_5859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg___boxed(lean_object* v_x_5860_){
_start:
{
lean_object* v_res_5861_; 
v_res_5861_ = l_Lean_Meta_instReprConfig_repr___redArg(v_x_5860_);
lean_dec_ref(v_x_5860_);
return v_res_5861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr(lean_object* v_x_5862_, lean_object* v_prec_5863_){
_start:
{
lean_object* v___x_5864_; 
v___x_5864_ = l_Lean_Meta_instReprConfig_repr___redArg(v_x_5862_);
return v___x_5864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___boxed(lean_object* v_x_5865_, lean_object* v_prec_5866_){
_start:
{
lean_object* v_res_5867_; 
v_res_5867_ = l_Lean_Meta_instReprConfig_repr(v_x_5865_, v_prec_5866_);
lean_dec(v_prec_5866_);
lean_dec_ref(v_x_5865_);
return v_res_5867_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(lean_object* v_x_5875_, lean_object* v_x_5876_){
_start:
{
if (lean_obj_tag(v_x_5875_) == 0)
{
lean_object* v___x_5877_; 
v___x_5877_ = ((lean_object*)(l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__0));
return v___x_5877_;
}
else
{
lean_object* v_val_5878_; lean_object* v___x_5880_; uint8_t v_isShared_5881_; uint8_t v_isSharedCheck_5889_; 
v_val_5878_ = lean_ctor_get(v_x_5875_, 0);
v_isSharedCheck_5889_ = !lean_is_exclusive(v_x_5875_);
if (v_isSharedCheck_5889_ == 0)
{
v___x_5880_ = v_x_5875_;
v_isShared_5881_ = v_isSharedCheck_5889_;
goto v_resetjp_5879_;
}
else
{
lean_inc(v_val_5878_);
lean_dec(v_x_5875_);
v___x_5880_ = lean_box(0);
v_isShared_5881_ = v_isSharedCheck_5889_;
goto v_resetjp_5879_;
}
v_resetjp_5879_:
{
lean_object* v___x_5882_; lean_object* v___x_5883_; lean_object* v___x_5885_; 
v___x_5882_ = ((lean_object*)(l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__2));
v___x_5883_ = l_Nat_reprFast(v_val_5878_);
lean_dec(v_val_5878_);
if (v_isShared_5881_ == 0)
{
lean_ctor_set_tag(v___x_5880_, 3);
lean_ctor_set(v___x_5880_, 0, v___x_5883_);
v___x_5885_ = v___x_5880_;
goto v_reusejp_5884_;
}
else
{
lean_object* v_reuseFailAlloc_5888_; 
v_reuseFailAlloc_5888_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5888_, 0, v___x_5883_);
v___x_5885_ = v_reuseFailAlloc_5888_;
goto v_reusejp_5884_;
}
v_reusejp_5884_:
{
lean_object* v___x_5886_; lean_object* v___x_5887_; 
v___x_5886_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5886_, 0, v___x_5882_);
lean_ctor_set(v___x_5886_, 1, v___x_5885_);
v___x_5887_ = l_Repr_addAppParen(v___x_5886_, v_x_5876_);
return v___x_5887_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___boxed(lean_object* v_x_5890_, lean_object* v_x_5891_){
_start:
{
lean_object* v_res_5892_; 
v_res_5892_ = l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(v_x_5890_, v_x_5891_);
lean_dec(v_x_5891_);
return v_res_5892_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6(void){
_start:
{
lean_object* v___x_5905_; lean_object* v___x_5906_; 
v___x_5905_ = lean_unsigned_to_nat(21u);
v___x_5906_ = lean_nat_to_int(v___x_5905_);
return v___x_5906_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_5913_; lean_object* v___x_5914_; 
v___x_5913_ = lean_unsigned_to_nat(11u);
v___x_5914_ = lean_nat_to_int(v___x_5913_);
return v___x_5914_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22(void){
_start:
{
lean_object* v___x_5930_; lean_object* v___x_5931_; 
v___x_5930_ = lean_unsigned_to_nat(23u);
v___x_5931_ = lean_nat_to_int(v___x_5930_);
return v___x_5931_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25(void){
_start:
{
lean_object* v___x_5935_; lean_object* v___x_5936_; 
v___x_5935_ = lean_unsigned_to_nat(16u);
v___x_5936_ = lean_nat_to_int(v___x_5935_);
return v___x_5936_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30(void){
_start:
{
lean_object* v___x_5943_; lean_object* v___x_5944_; 
v___x_5943_ = lean_unsigned_to_nat(15u);
v___x_5944_ = lean_nat_to_int(v___x_5943_);
return v___x_5944_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35(void){
_start:
{
lean_object* v___x_5951_; lean_object* v___x_5952_; 
v___x_5951_ = lean_unsigned_to_nat(17u);
v___x_5952_ = lean_nat_to_int(v___x_5951_);
return v___x_5952_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40(void){
_start:
{
lean_object* v___x_5959_; lean_object* v___x_5960_; 
v___x_5959_ = lean_unsigned_to_nat(18u);
v___x_5960_ = lean_nat_to_int(v___x_5959_);
return v___x_5960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg(lean_object* v_x_5961_){
_start:
{
lean_object* v_maxSteps_5962_; lean_object* v_maxDischargeDepth_5963_; uint8_t v_contextual_5964_; uint8_t v_memoize_5965_; uint8_t v_singlePass_5966_; uint8_t v_zeta_5967_; uint8_t v_beta_5968_; uint8_t v_eta_5969_; uint8_t v_etaStruct_5970_; uint8_t v_iota_5971_; uint8_t v_proj_5972_; uint8_t v_decide_5973_; uint8_t v_arith_5974_; uint8_t v_autoUnfold_5975_; uint8_t v_dsimp_5976_; uint8_t v_failIfUnchanged_5977_; uint8_t v_ground_5978_; uint8_t v_unfoldPartialApp_5979_; uint8_t v_zetaDelta_5980_; uint8_t v_index_5981_; uint8_t v_implicitDefEqProofs_5982_; uint8_t v_zetaUnused_5983_; uint8_t v_catchRuntime_5984_; uint8_t v_zetaHave_5985_; uint8_t v_letToHave_5986_; uint8_t v_congrConsts_5987_; uint8_t v_bitVecOfNat_5988_; uint8_t v_warnExponents_5989_; uint8_t v_suggestions_5990_; lean_object* v_maxSuggestions_5991_; uint8_t v_locals_5992_; uint8_t v_instances_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; lean_object* v___x_5999_; uint8_t v___x_6000_; lean_object* v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; lean_object* v___x_6008_; lean_object* v___x_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; lean_object* v___x_6015_; lean_object* v___x_6016_; lean_object* v___x_6017_; lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6020_; lean_object* v___x_6021_; lean_object* v___x_6022_; lean_object* v___x_6023_; lean_object* v___x_6024_; lean_object* v___x_6025_; lean_object* v___x_6026_; lean_object* v___x_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; lean_object* v___x_6033_; lean_object* v___x_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; lean_object* v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6060_; lean_object* v___x_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v___x_6064_; lean_object* v___x_6065_; lean_object* v___x_6066_; lean_object* v___x_6067_; lean_object* v___x_6068_; lean_object* v___x_6069_; lean_object* v___x_6070_; lean_object* v___x_6071_; lean_object* v___x_6072_; lean_object* v___x_6073_; lean_object* v___x_6074_; lean_object* v___x_6075_; lean_object* v___x_6076_; lean_object* v___x_6077_; lean_object* v___x_6078_; lean_object* v___x_6079_; lean_object* v___x_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; lean_object* v___x_6083_; lean_object* v___x_6084_; lean_object* v___x_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; lean_object* v___x_6090_; lean_object* v___x_6091_; lean_object* v___x_6092_; lean_object* v___x_6093_; lean_object* v___x_6094_; lean_object* v___x_6095_; lean_object* v___x_6096_; lean_object* v___x_6097_; lean_object* v___x_6098_; lean_object* v___x_6099_; lean_object* v___x_6100_; lean_object* v___x_6101_; lean_object* v___x_6102_; lean_object* v___x_6103_; lean_object* v___x_6104_; lean_object* v___x_6105_; lean_object* v___x_6106_; lean_object* v___x_6107_; lean_object* v___x_6108_; lean_object* v___x_6109_; lean_object* v___x_6110_; lean_object* v___x_6111_; lean_object* v___x_6112_; lean_object* v___x_6113_; lean_object* v___x_6114_; lean_object* v___x_6115_; lean_object* v___x_6116_; lean_object* v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; lean_object* v___x_6120_; lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6123_; lean_object* v___x_6124_; lean_object* v___x_6125_; lean_object* v___x_6126_; lean_object* v___x_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6130_; lean_object* v___x_6131_; lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; lean_object* v___x_6135_; lean_object* v___x_6136_; lean_object* v___x_6137_; lean_object* v___x_6138_; lean_object* v___x_6139_; lean_object* v___x_6140_; lean_object* v___x_6141_; lean_object* v___x_6142_; lean_object* v___x_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; lean_object* v___x_6149_; lean_object* v___x_6150_; lean_object* v___x_6151_; lean_object* v___x_6152_; lean_object* v___x_6153_; lean_object* v___x_6154_; lean_object* v___x_6155_; lean_object* v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6158_; lean_object* v___x_6159_; lean_object* v___x_6160_; lean_object* v___x_6161_; lean_object* v___x_6162_; lean_object* v___x_6163_; lean_object* v___x_6164_; lean_object* v___x_6165_; lean_object* v___x_6166_; lean_object* v___x_6167_; lean_object* v___x_6168_; lean_object* v___x_6169_; lean_object* v___x_6170_; lean_object* v___x_6171_; lean_object* v___x_6172_; lean_object* v___x_6173_; lean_object* v___x_6174_; lean_object* v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; lean_object* v___x_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; lean_object* v___x_6181_; lean_object* v___x_6182_; lean_object* v___x_6183_; lean_object* v___x_6184_; lean_object* v___x_6185_; lean_object* v___x_6186_; lean_object* v___x_6187_; lean_object* v___x_6188_; lean_object* v___x_6189_; lean_object* v___x_6190_; lean_object* v___x_6191_; lean_object* v___x_6192_; lean_object* v___x_6193_; lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6196_; lean_object* v___x_6197_; lean_object* v___x_6198_; lean_object* v___x_6199_; lean_object* v___x_6200_; lean_object* v___x_6201_; lean_object* v___x_6202_; lean_object* v___x_6203_; lean_object* v___x_6204_; lean_object* v___x_6205_; lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; lean_object* v___x_6216_; lean_object* v___x_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; lean_object* v___x_6220_; lean_object* v___x_6221_; lean_object* v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; lean_object* v___x_6234_; lean_object* v___x_6235_; lean_object* v___x_6236_; lean_object* v___x_6237_; lean_object* v___x_6238_; lean_object* v___x_6239_; lean_object* v___x_6240_; lean_object* v___x_6241_; lean_object* v___x_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; lean_object* v___x_6245_; lean_object* v___x_6246_; lean_object* v___x_6247_; lean_object* v___x_6248_; lean_object* v___x_6249_; lean_object* v___x_6250_; lean_object* v___x_6251_; lean_object* v___x_6252_; lean_object* v___x_6253_; lean_object* v___x_6254_; lean_object* v___x_6255_; lean_object* v___x_6256_; lean_object* v___x_6257_; lean_object* v___x_6258_; lean_object* v___x_6259_; lean_object* v___x_6260_; lean_object* v___x_6261_; lean_object* v___x_6262_; lean_object* v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6265_; lean_object* v___x_6266_; lean_object* v___x_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; lean_object* v___x_6270_; lean_object* v___x_6271_; lean_object* v___x_6272_; lean_object* v___x_6273_; lean_object* v___x_6274_; lean_object* v___x_6275_; lean_object* v___x_6276_; lean_object* v___x_6277_; lean_object* v___x_6278_; lean_object* v___x_6279_; lean_object* v___x_6280_; lean_object* v___x_6281_; lean_object* v___x_6282_; lean_object* v___x_6283_; lean_object* v___x_6284_; lean_object* v___x_6285_; lean_object* v___x_6286_; lean_object* v___x_6287_; lean_object* v___x_6288_; lean_object* v___x_6289_; lean_object* v___x_6290_; lean_object* v___x_6291_; lean_object* v___x_6292_; lean_object* v___x_6293_; lean_object* v___x_6294_; lean_object* v___x_6295_; lean_object* v___x_6296_; lean_object* v___x_6297_; lean_object* v___x_6298_; lean_object* v___x_6299_; lean_object* v___x_6300_; lean_object* v___x_6301_; lean_object* v___x_6302_; lean_object* v___x_6303_; lean_object* v___x_6304_; lean_object* v___x_6305_; lean_object* v___x_6306_; lean_object* v___x_6307_; 
v_maxSteps_5962_ = lean_ctor_get(v_x_5961_, 0);
lean_inc(v_maxSteps_5962_);
v_maxDischargeDepth_5963_ = lean_ctor_get(v_x_5961_, 1);
lean_inc(v_maxDischargeDepth_5963_);
v_contextual_5964_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3);
v_memoize_5965_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 1);
v_singlePass_5966_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 2);
v_zeta_5967_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 3);
v_beta_5968_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 4);
v_eta_5969_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 5);
v_etaStruct_5970_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 6);
v_iota_5971_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 7);
v_proj_5972_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 8);
v_decide_5973_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 9);
v_arith_5974_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 10);
v_autoUnfold_5975_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 11);
v_dsimp_5976_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 12);
v_failIfUnchanged_5977_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 13);
v_ground_5978_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 14);
v_unfoldPartialApp_5979_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 15);
v_zetaDelta_5980_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 16);
v_index_5981_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 17);
v_implicitDefEqProofs_5982_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 18);
v_zetaUnused_5983_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 19);
v_catchRuntime_5984_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 20);
v_zetaHave_5985_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 21);
v_letToHave_5986_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 22);
v_congrConsts_5987_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 23);
v_bitVecOfNat_5988_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 24);
v_warnExponents_5989_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 25);
v_suggestions_5990_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 26);
v_maxSuggestions_5991_ = lean_ctor_get(v_x_5961_, 2);
lean_inc(v_maxSuggestions_5991_);
v_locals_5992_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 27);
v_instances_5993_ = lean_ctor_get_uint8(v_x_5961_, sizeof(void*)*3 + 28);
lean_dec_ref(v_x_5961_);
v___x_5994_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5));
v___x_5995_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__3));
v___x_5996_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__37, &l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37);
v___x_5997_ = l_Nat_reprFast(v_maxSteps_5962_);
lean_dec(v_maxSteps_5962_);
v___x_5998_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5998_, 0, v___x_5997_);
v___x_5999_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5999_, 0, v___x_5996_);
lean_ctor_set(v___x_5999_, 1, v___x_5998_);
v___x_6000_ = 0;
v___x_6001_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6001_, 0, v___x_5999_);
lean_ctor_set_uint8(v___x_6001_, sizeof(void*)*1, v___x_6000_);
v___x_6002_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6002_, 0, v___x_5995_);
lean_ctor_set(v___x_6002_, 1, v___x_6001_);
v___x_6003_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4));
v___x_6004_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6004_, 0, v___x_6002_);
lean_ctor_set(v___x_6004_, 1, v___x_6003_);
v___x_6005_ = lean_box(1);
v___x_6006_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6006_, 0, v___x_6004_);
lean_ctor_set(v___x_6006_, 1, v___x_6005_);
v___x_6007_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__5));
v___x_6008_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6008_, 0, v___x_6006_);
lean_ctor_set(v___x_6008_, 1, v___x_6007_);
v___x_6009_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6009_, 0, v___x_6008_);
lean_ctor_set(v___x_6009_, 1, v___x_5994_);
v___x_6010_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6);
v___x_6011_ = l_Nat_reprFast(v_maxDischargeDepth_5963_);
lean_dec(v_maxDischargeDepth_5963_);
v___x_6012_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_6012_, 0, v___x_6011_);
v___x_6013_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6013_, 0, v___x_6010_);
lean_ctor_set(v___x_6013_, 1, v___x_6012_);
v___x_6014_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6014_, 0, v___x_6013_);
lean_ctor_set_uint8(v___x_6014_, sizeof(void*)*1, v___x_6000_);
v___x_6015_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6015_, 0, v___x_6009_);
lean_ctor_set(v___x_6015_, 1, v___x_6014_);
v___x_6016_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6016_, 0, v___x_6015_);
lean_ctor_set(v___x_6016_, 1, v___x_6003_);
v___x_6017_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6017_, 0, v___x_6016_);
lean_ctor_set(v___x_6017_, 1, v___x_6005_);
v___x_6018_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__8));
v___x_6019_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6019_, 0, v___x_6017_);
lean_ctor_set(v___x_6019_, 1, v___x_6018_);
v___x_6020_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6020_, 0, v___x_6019_);
lean_ctor_set(v___x_6020_, 1, v___x_5994_);
v___x_6021_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__21, &l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21);
v___x_6022_ = lean_unsigned_to_nat(0u);
v___x_6023_ = l_Bool_repr___redArg(v_contextual_5964_);
v___x_6024_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6024_, 0, v___x_6021_);
lean_ctor_set(v___x_6024_, 1, v___x_6023_);
v___x_6025_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6025_, 0, v___x_6024_);
lean_ctor_set_uint8(v___x_6025_, sizeof(void*)*1, v___x_6000_);
v___x_6026_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6026_, 0, v___x_6020_);
lean_ctor_set(v___x_6026_, 1, v___x_6025_);
v___x_6027_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6027_, 0, v___x_6026_);
lean_ctor_set(v___x_6027_, 1, v___x_6003_);
v___x_6028_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6028_, 0, v___x_6027_);
lean_ctor_set(v___x_6028_, 1, v___x_6005_);
v___x_6029_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__10));
v___x_6030_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6030_, 0, v___x_6028_);
lean_ctor_set(v___x_6030_, 1, v___x_6029_);
v___x_6031_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6031_, 0, v___x_6030_);
lean_ctor_set(v___x_6031_, 1, v___x_5994_);
v___x_6032_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11);
v___x_6033_ = l_Bool_repr___redArg(v_memoize_5965_);
v___x_6034_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6034_, 0, v___x_6032_);
lean_ctor_set(v___x_6034_, 1, v___x_6033_);
v___x_6035_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6035_, 0, v___x_6034_);
lean_ctor_set_uint8(v___x_6035_, sizeof(void*)*1, v___x_6000_);
v___x_6036_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6036_, 0, v___x_6031_);
lean_ctor_set(v___x_6036_, 1, v___x_6035_);
v___x_6037_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6037_, 0, v___x_6036_);
lean_ctor_set(v___x_6037_, 1, v___x_6003_);
v___x_6038_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6038_, 0, v___x_6037_);
lean_ctor_set(v___x_6038_, 1, v___x_6005_);
v___x_6039_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__13));
v___x_6040_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6040_, 0, v___x_6038_);
lean_ctor_set(v___x_6040_, 1, v___x_6039_);
v___x_6041_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6041_, 0, v___x_6040_);
lean_ctor_set(v___x_6041_, 1, v___x_5994_);
v___x_6042_ = l_Bool_repr___redArg(v_singlePass_5966_);
v___x_6043_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6043_, 0, v___x_6021_);
lean_ctor_set(v___x_6043_, 1, v___x_6042_);
v___x_6044_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6044_, 0, v___x_6043_);
lean_ctor_set_uint8(v___x_6044_, sizeof(void*)*1, v___x_6000_);
v___x_6045_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6045_, 0, v___x_6041_);
lean_ctor_set(v___x_6045_, 1, v___x_6044_);
v___x_6046_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6046_, 0, v___x_6045_);
lean_ctor_set(v___x_6046_, 1, v___x_6003_);
v___x_6047_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6047_, 0, v___x_6046_);
lean_ctor_set(v___x_6047_, 1, v___x_6005_);
v___x_6048_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__1));
v___x_6049_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6049_, 0, v___x_6047_);
lean_ctor_set(v___x_6049_, 1, v___x_6048_);
v___x_6050_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6050_, 0, v___x_6049_);
lean_ctor_set(v___x_6050_, 1, v___x_5994_);
v___x_6051_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__4, &l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4);
v___x_6052_ = l_Bool_repr___redArg(v_zeta_5967_);
v___x_6053_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6053_, 0, v___x_6051_);
lean_ctor_set(v___x_6053_, 1, v___x_6052_);
v___x_6054_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6054_, 0, v___x_6053_);
lean_ctor_set_uint8(v___x_6054_, sizeof(void*)*1, v___x_6000_);
v___x_6055_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6055_, 0, v___x_6050_);
lean_ctor_set(v___x_6055_, 1, v___x_6054_);
v___x_6056_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6056_, 0, v___x_6055_);
lean_ctor_set(v___x_6056_, 1, v___x_6003_);
v___x_6057_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6057_, 0, v___x_6056_);
lean_ctor_set(v___x_6057_, 1, v___x_6005_);
v___x_6058_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__6));
v___x_6059_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6059_, 0, v___x_6057_);
lean_ctor_set(v___x_6059_, 1, v___x_6058_);
v___x_6060_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6060_, 0, v___x_6059_);
lean_ctor_set(v___x_6060_, 1, v___x_5994_);
v___x_6061_ = l_Bool_repr___redArg(v_beta_5968_);
v___x_6062_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6062_, 0, v___x_6051_);
lean_ctor_set(v___x_6062_, 1, v___x_6061_);
v___x_6063_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6063_, 0, v___x_6062_);
lean_ctor_set_uint8(v___x_6063_, sizeof(void*)*1, v___x_6000_);
v___x_6064_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6064_, 0, v___x_6060_);
lean_ctor_set(v___x_6064_, 1, v___x_6063_);
v___x_6065_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6065_, 0, v___x_6064_);
lean_ctor_set(v___x_6065_, 1, v___x_6003_);
v___x_6066_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6066_, 0, v___x_6065_);
lean_ctor_set(v___x_6066_, 1, v___x_6005_);
v___x_6067_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__8));
v___x_6068_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6068_, 0, v___x_6066_);
lean_ctor_set(v___x_6068_, 1, v___x_6067_);
v___x_6069_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6069_, 0, v___x_6068_);
lean_ctor_set(v___x_6069_, 1, v___x_5994_);
v___x_6070_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_6071_ = l_Bool_repr___redArg(v_eta_5969_);
v___x_6072_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6072_, 0, v___x_6070_);
lean_ctor_set(v___x_6072_, 1, v___x_6071_);
v___x_6073_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6073_, 0, v___x_6072_);
lean_ctor_set_uint8(v___x_6073_, sizeof(void*)*1, v___x_6000_);
v___x_6074_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6074_, 0, v___x_6069_);
lean_ctor_set(v___x_6074_, 1, v___x_6073_);
v___x_6075_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6075_, 0, v___x_6074_);
lean_ctor_set(v___x_6075_, 1, v___x_6003_);
v___x_6076_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6076_, 0, v___x_6075_);
lean_ctor_set(v___x_6076_, 1, v___x_6005_);
v___x_6077_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__10));
v___x_6078_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6078_, 0, v___x_6076_);
lean_ctor_set(v___x_6078_, 1, v___x_6077_);
v___x_6079_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6079_, 0, v___x_6078_);
lean_ctor_set(v___x_6079_, 1, v___x_5994_);
v___x_6080_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11);
v___x_6081_ = l_Lean_Meta_instReprEtaStructMode_repr(v_etaStruct_5970_, v___x_6022_);
v___x_6082_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6082_, 0, v___x_6080_);
lean_ctor_set(v___x_6082_, 1, v___x_6081_);
v___x_6083_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6083_, 0, v___x_6082_);
lean_ctor_set_uint8(v___x_6083_, sizeof(void*)*1, v___x_6000_);
v___x_6084_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6084_, 0, v___x_6079_);
lean_ctor_set(v___x_6084_, 1, v___x_6083_);
v___x_6085_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6085_, 0, v___x_6084_);
lean_ctor_set(v___x_6085_, 1, v___x_6003_);
v___x_6086_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6086_, 0, v___x_6085_);
lean_ctor_set(v___x_6086_, 1, v___x_6005_);
v___x_6087_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__13));
v___x_6088_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6088_, 0, v___x_6086_);
lean_ctor_set(v___x_6088_, 1, v___x_6087_);
v___x_6089_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6089_, 0, v___x_6088_);
lean_ctor_set(v___x_6089_, 1, v___x_5994_);
v___x_6090_ = l_Bool_repr___redArg(v_iota_5971_);
v___x_6091_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6091_, 0, v___x_6051_);
lean_ctor_set(v___x_6091_, 1, v___x_6090_);
v___x_6092_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6092_, 0, v___x_6091_);
lean_ctor_set_uint8(v___x_6092_, sizeof(void*)*1, v___x_6000_);
v___x_6093_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6093_, 0, v___x_6089_);
lean_ctor_set(v___x_6093_, 1, v___x_6092_);
v___x_6094_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6094_, 0, v___x_6093_);
lean_ctor_set(v___x_6094_, 1, v___x_6003_);
v___x_6095_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6095_, 0, v___x_6094_);
lean_ctor_set(v___x_6095_, 1, v___x_6005_);
v___x_6096_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__15));
v___x_6097_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6097_, 0, v___x_6095_);
lean_ctor_set(v___x_6097_, 1, v___x_6096_);
v___x_6098_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6098_, 0, v___x_6097_);
lean_ctor_set(v___x_6098_, 1, v___x_5994_);
v___x_6099_ = l_Bool_repr___redArg(v_proj_5972_);
v___x_6100_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6100_, 0, v___x_6051_);
lean_ctor_set(v___x_6100_, 1, v___x_6099_);
v___x_6101_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6101_, 0, v___x_6100_);
lean_ctor_set_uint8(v___x_6101_, sizeof(void*)*1, v___x_6000_);
v___x_6102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6102_, 0, v___x_6098_);
lean_ctor_set(v___x_6102_, 1, v___x_6101_);
v___x_6103_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6103_, 0, v___x_6102_);
lean_ctor_set(v___x_6103_, 1, v___x_6003_);
v___x_6104_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6104_, 0, v___x_6103_);
lean_ctor_set(v___x_6104_, 1, v___x_6005_);
v___x_6105_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__17));
v___x_6106_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6106_, 0, v___x_6104_);
lean_ctor_set(v___x_6106_, 1, v___x_6105_);
v___x_6107_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6107_, 0, v___x_6106_);
lean_ctor_set(v___x_6107_, 1, v___x_5994_);
v___x_6108_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__18, &l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18);
v___x_6109_ = l_Bool_repr___redArg(v_decide_5973_);
v___x_6110_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6110_, 0, v___x_6108_);
lean_ctor_set(v___x_6110_, 1, v___x_6109_);
v___x_6111_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6111_, 0, v___x_6110_);
lean_ctor_set_uint8(v___x_6111_, sizeof(void*)*1, v___x_6000_);
v___x_6112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6112_, 0, v___x_6107_);
lean_ctor_set(v___x_6112_, 1, v___x_6111_);
v___x_6113_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6113_, 0, v___x_6112_);
lean_ctor_set(v___x_6113_, 1, v___x_6003_);
v___x_6114_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6114_, 0, v___x_6113_);
lean_ctor_set(v___x_6114_, 1, v___x_6005_);
v___x_6115_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__15));
v___x_6116_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6116_, 0, v___x_6114_);
lean_ctor_set(v___x_6116_, 1, v___x_6115_);
v___x_6117_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6117_, 0, v___x_6116_);
lean_ctor_set(v___x_6117_, 1, v___x_5994_);
v___x_6118_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__32, &l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32);
v___x_6119_ = l_Bool_repr___redArg(v_arith_5974_);
v___x_6120_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6120_, 0, v___x_6118_);
lean_ctor_set(v___x_6120_, 1, v___x_6119_);
v___x_6121_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6121_, 0, v___x_6120_);
lean_ctor_set_uint8(v___x_6121_, sizeof(void*)*1, v___x_6000_);
v___x_6122_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6122_, 0, v___x_6117_);
lean_ctor_set(v___x_6122_, 1, v___x_6121_);
v___x_6123_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6123_, 0, v___x_6122_);
lean_ctor_set(v___x_6123_, 1, v___x_6003_);
v___x_6124_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6124_, 0, v___x_6123_);
lean_ctor_set(v___x_6124_, 1, v___x_6005_);
v___x_6125_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__20));
v___x_6126_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6126_, 0, v___x_6124_);
lean_ctor_set(v___x_6126_, 1, v___x_6125_);
v___x_6127_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6127_, 0, v___x_6126_);
lean_ctor_set(v___x_6127_, 1, v___x_5994_);
v___x_6128_ = l_Bool_repr___redArg(v_autoUnfold_5975_);
v___x_6129_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6129_, 0, v___x_6021_);
lean_ctor_set(v___x_6129_, 1, v___x_6128_);
v___x_6130_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6130_, 0, v___x_6129_);
lean_ctor_set_uint8(v___x_6130_, sizeof(void*)*1, v___x_6000_);
v___x_6131_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6131_, 0, v___x_6127_);
lean_ctor_set(v___x_6131_, 1, v___x_6130_);
v___x_6132_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6132_, 0, v___x_6131_);
lean_ctor_set(v___x_6132_, 1, v___x_6003_);
v___x_6133_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6133_, 0, v___x_6132_);
lean_ctor_set(v___x_6133_, 1, v___x_6005_);
v___x_6134_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__17));
v___x_6135_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6135_, 0, v___x_6133_);
lean_ctor_set(v___x_6135_, 1, v___x_6134_);
v___x_6136_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6136_, 0, v___x_6135_);
lean_ctor_set(v___x_6136_, 1, v___x_5994_);
v___x_6137_ = l_Bool_repr___redArg(v_dsimp_5976_);
v___x_6138_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6138_, 0, v___x_6118_);
lean_ctor_set(v___x_6138_, 1, v___x_6137_);
v___x_6139_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6139_, 0, v___x_6138_);
lean_ctor_set_uint8(v___x_6139_, sizeof(void*)*1, v___x_6000_);
v___x_6140_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6140_, 0, v___x_6136_);
lean_ctor_set(v___x_6140_, 1, v___x_6139_);
v___x_6141_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6141_, 0, v___x_6140_);
lean_ctor_set(v___x_6141_, 1, v___x_6003_);
v___x_6142_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6142_, 0, v___x_6141_);
lean_ctor_set(v___x_6142_, 1, v___x_6005_);
v___x_6143_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__23));
v___x_6144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6144_, 0, v___x_6142_);
lean_ctor_set(v___x_6144_, 1, v___x_6143_);
v___x_6145_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6145_, 0, v___x_6144_);
lean_ctor_set(v___x_6145_, 1, v___x_5994_);
v___x_6146_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__24, &l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24);
v___x_6147_ = l_Bool_repr___redArg(v_failIfUnchanged_5977_);
v___x_6148_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6148_, 0, v___x_6146_);
lean_ctor_set(v___x_6148_, 1, v___x_6147_);
v___x_6149_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6149_, 0, v___x_6148_);
lean_ctor_set_uint8(v___x_6149_, sizeof(void*)*1, v___x_6000_);
v___x_6150_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6150_, 0, v___x_6145_);
lean_ctor_set(v___x_6150_, 1, v___x_6149_);
v___x_6151_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6151_, 0, v___x_6150_);
lean_ctor_set(v___x_6151_, 1, v___x_6003_);
v___x_6152_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6152_, 0, v___x_6151_);
lean_ctor_set(v___x_6152_, 1, v___x_6005_);
v___x_6153_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__19));
v___x_6154_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6154_, 0, v___x_6152_);
lean_ctor_set(v___x_6154_, 1, v___x_6153_);
v___x_6155_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6155_, 0, v___x_6154_);
lean_ctor_set(v___x_6155_, 1, v___x_5994_);
v___x_6156_ = l_Bool_repr___redArg(v_ground_5978_);
v___x_6157_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6157_, 0, v___x_6108_);
lean_ctor_set(v___x_6157_, 1, v___x_6156_);
v___x_6158_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6158_, 0, v___x_6157_);
lean_ctor_set_uint8(v___x_6158_, sizeof(void*)*1, v___x_6000_);
v___x_6159_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6159_, 0, v___x_6155_);
lean_ctor_set(v___x_6159_, 1, v___x_6158_);
v___x_6160_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6160_, 0, v___x_6159_);
lean_ctor_set(v___x_6160_, 1, v___x_6003_);
v___x_6161_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6161_, 0, v___x_6160_);
lean_ctor_set(v___x_6161_, 1, v___x_6005_);
v___x_6162_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__26));
v___x_6163_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6163_, 0, v___x_6161_);
lean_ctor_set(v___x_6163_, 1, v___x_6162_);
v___x_6164_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6164_, 0, v___x_6163_);
lean_ctor_set(v___x_6164_, 1, v___x_5994_);
v___x_6165_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__27, &l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27);
v___x_6166_ = l_Bool_repr___redArg(v_unfoldPartialApp_5979_);
v___x_6167_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6167_, 0, v___x_6165_);
lean_ctor_set(v___x_6167_, 1, v___x_6166_);
v___x_6168_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6168_, 0, v___x_6167_);
lean_ctor_set_uint8(v___x_6168_, sizeof(void*)*1, v___x_6000_);
v___x_6169_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6169_, 0, v___x_6164_);
lean_ctor_set(v___x_6169_, 1, v___x_6168_);
v___x_6170_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6170_, 0, v___x_6169_);
lean_ctor_set(v___x_6170_, 1, v___x_6003_);
v___x_6171_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6171_, 0, v___x_6170_);
lean_ctor_set(v___x_6171_, 1, v___x_6005_);
v___x_6172_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__29));
v___x_6173_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6173_, 0, v___x_6171_);
lean_ctor_set(v___x_6173_, 1, v___x_6172_);
v___x_6174_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6174_, 0, v___x_6173_);
lean_ctor_set(v___x_6174_, 1, v___x_5994_);
v___x_6175_ = l_Bool_repr___redArg(v_zetaDelta_5980_);
v___x_6176_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6176_, 0, v___x_6080_);
lean_ctor_set(v___x_6176_, 1, v___x_6175_);
v___x_6177_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6177_, 0, v___x_6176_);
lean_ctor_set_uint8(v___x_6177_, sizeof(void*)*1, v___x_6000_);
v___x_6178_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6178_, 0, v___x_6174_);
lean_ctor_set(v___x_6178_, 1, v___x_6177_);
v___x_6179_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6179_, 0, v___x_6178_);
lean_ctor_set(v___x_6179_, 1, v___x_6003_);
v___x_6180_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6180_, 0, v___x_6179_);
lean_ctor_set(v___x_6180_, 1, v___x_6005_);
v___x_6181_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__31));
v___x_6182_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6182_, 0, v___x_6180_);
lean_ctor_set(v___x_6182_, 1, v___x_6181_);
v___x_6183_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6183_, 0, v___x_6182_);
lean_ctor_set(v___x_6183_, 1, v___x_5994_);
v___x_6184_ = l_Bool_repr___redArg(v_index_5981_);
v___x_6185_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6185_, 0, v___x_6118_);
lean_ctor_set(v___x_6185_, 1, v___x_6184_);
v___x_6186_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6186_, 0, v___x_6185_);
lean_ctor_set_uint8(v___x_6186_, sizeof(void*)*1, v___x_6000_);
v___x_6187_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6187_, 0, v___x_6183_);
lean_ctor_set(v___x_6187_, 1, v___x_6186_);
v___x_6188_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6188_, 0, v___x_6187_);
lean_ctor_set(v___x_6188_, 1, v___x_6003_);
v___x_6189_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6189_, 0, v___x_6188_);
lean_ctor_set(v___x_6189_, 1, v___x_6005_);
v___x_6190_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__21));
v___x_6191_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6191_, 0, v___x_6189_);
lean_ctor_set(v___x_6191_, 1, v___x_6190_);
v___x_6192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6192_, 0, v___x_6191_);
lean_ctor_set(v___x_6192_, 1, v___x_5994_);
v___x_6193_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22);
v___x_6194_ = l_Bool_repr___redArg(v_implicitDefEqProofs_5982_);
v___x_6195_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6195_, 0, v___x_6193_);
lean_ctor_set(v___x_6195_, 1, v___x_6194_);
v___x_6196_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6196_, 0, v___x_6195_);
lean_ctor_set_uint8(v___x_6196_, sizeof(void*)*1, v___x_6000_);
v___x_6197_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6197_, 0, v___x_6192_);
lean_ctor_set(v___x_6197_, 1, v___x_6196_);
v___x_6198_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6198_, 0, v___x_6197_);
lean_ctor_set(v___x_6198_, 1, v___x_6003_);
v___x_6199_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6199_, 0, v___x_6198_);
lean_ctor_set(v___x_6199_, 1, v___x_6005_);
v___x_6200_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__34));
v___x_6201_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6201_, 0, v___x_6199_);
lean_ctor_set(v___x_6201_, 1, v___x_6200_);
v___x_6202_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6202_, 0, v___x_6201_);
lean_ctor_set(v___x_6202_, 1, v___x_5994_);
v___x_6203_ = l_Bool_repr___redArg(v_zetaUnused_5983_);
v___x_6204_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6204_, 0, v___x_6021_);
lean_ctor_set(v___x_6204_, 1, v___x_6203_);
v___x_6205_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6205_, 0, v___x_6204_);
lean_ctor_set_uint8(v___x_6205_, sizeof(void*)*1, v___x_6000_);
v___x_6206_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6206_, 0, v___x_6202_);
lean_ctor_set(v___x_6206_, 1, v___x_6205_);
v___x_6207_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6207_, 0, v___x_6206_);
lean_ctor_set(v___x_6207_, 1, v___x_6003_);
v___x_6208_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6208_, 0, v___x_6207_);
lean_ctor_set(v___x_6208_, 1, v___x_6005_);
v___x_6209_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__24));
v___x_6210_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6210_, 0, v___x_6208_);
lean_ctor_set(v___x_6210_, 1, v___x_6209_);
v___x_6211_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6211_, 0, v___x_6210_);
lean_ctor_set(v___x_6211_, 1, v___x_5994_);
v___x_6212_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25);
v___x_6213_ = l_Bool_repr___redArg(v_catchRuntime_5984_);
v___x_6214_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6214_, 0, v___x_6212_);
lean_ctor_set(v___x_6214_, 1, v___x_6213_);
v___x_6215_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6215_, 0, v___x_6214_);
lean_ctor_set_uint8(v___x_6215_, sizeof(void*)*1, v___x_6000_);
v___x_6216_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6216_, 0, v___x_6211_);
lean_ctor_set(v___x_6216_, 1, v___x_6215_);
v___x_6217_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6217_, 0, v___x_6216_);
lean_ctor_set(v___x_6217_, 1, v___x_6003_);
v___x_6218_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6218_, 0, v___x_6217_);
lean_ctor_set(v___x_6218_, 1, v___x_6005_);
v___x_6219_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__36));
v___x_6220_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6220_, 0, v___x_6218_);
lean_ctor_set(v___x_6220_, 1, v___x_6219_);
v___x_6221_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6221_, 0, v___x_6220_);
lean_ctor_set(v___x_6221_, 1, v___x_5994_);
v___x_6222_ = l_Bool_repr___redArg(v_zetaHave_5985_);
v___x_6223_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6223_, 0, v___x_5996_);
lean_ctor_set(v___x_6223_, 1, v___x_6222_);
v___x_6224_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6224_, 0, v___x_6223_);
lean_ctor_set_uint8(v___x_6224_, sizeof(void*)*1, v___x_6000_);
v___x_6225_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6225_, 0, v___x_6221_);
lean_ctor_set(v___x_6225_, 1, v___x_6224_);
v___x_6226_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6226_, 0, v___x_6225_);
lean_ctor_set(v___x_6226_, 1, v___x_6003_);
v___x_6227_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6227_, 0, v___x_6226_);
lean_ctor_set(v___x_6227_, 1, v___x_6005_);
v___x_6228_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__27));
v___x_6229_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6229_, 0, v___x_6227_);
lean_ctor_set(v___x_6229_, 1, v___x_6228_);
v___x_6230_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6230_, 0, v___x_6229_);
lean_ctor_set(v___x_6230_, 1, v___x_5994_);
v___x_6231_ = l_Bool_repr___redArg(v_letToHave_5986_);
v___x_6232_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6232_, 0, v___x_6080_);
lean_ctor_set(v___x_6232_, 1, v___x_6231_);
v___x_6233_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6233_, 0, v___x_6232_);
lean_ctor_set_uint8(v___x_6233_, sizeof(void*)*1, v___x_6000_);
v___x_6234_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6234_, 0, v___x_6230_);
lean_ctor_set(v___x_6234_, 1, v___x_6233_);
v___x_6235_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6235_, 0, v___x_6234_);
lean_ctor_set(v___x_6235_, 1, v___x_6003_);
v___x_6236_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6236_, 0, v___x_6235_);
lean_ctor_set(v___x_6236_, 1, v___x_6005_);
v___x_6237_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__29));
v___x_6238_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6238_, 0, v___x_6236_);
lean_ctor_set(v___x_6238_, 1, v___x_6237_);
v___x_6239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6239_, 0, v___x_6238_);
lean_ctor_set(v___x_6239_, 1, v___x_5994_);
v___x_6240_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30);
v___x_6241_ = l_Bool_repr___redArg(v_congrConsts_5987_);
v___x_6242_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6242_, 0, v___x_6240_);
lean_ctor_set(v___x_6242_, 1, v___x_6241_);
v___x_6243_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6243_, 0, v___x_6242_);
lean_ctor_set_uint8(v___x_6243_, sizeof(void*)*1, v___x_6000_);
v___x_6244_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6244_, 0, v___x_6239_);
lean_ctor_set(v___x_6244_, 1, v___x_6243_);
v___x_6245_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6245_, 0, v___x_6244_);
lean_ctor_set(v___x_6245_, 1, v___x_6003_);
v___x_6246_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6246_, 0, v___x_6245_);
lean_ctor_set(v___x_6246_, 1, v___x_6005_);
v___x_6247_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__32));
v___x_6248_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6248_, 0, v___x_6246_);
lean_ctor_set(v___x_6248_, 1, v___x_6247_);
v___x_6249_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6249_, 0, v___x_6248_);
lean_ctor_set(v___x_6249_, 1, v___x_5994_);
v___x_6250_ = l_Bool_repr___redArg(v_bitVecOfNat_5988_);
v___x_6251_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6251_, 0, v___x_6240_);
lean_ctor_set(v___x_6251_, 1, v___x_6250_);
v___x_6252_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6252_, 0, v___x_6251_);
lean_ctor_set_uint8(v___x_6252_, sizeof(void*)*1, v___x_6000_);
v___x_6253_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6253_, 0, v___x_6249_);
lean_ctor_set(v___x_6253_, 1, v___x_6252_);
v___x_6254_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6254_, 0, v___x_6253_);
lean_ctor_set(v___x_6254_, 1, v___x_6003_);
v___x_6255_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6255_, 0, v___x_6254_);
lean_ctor_set(v___x_6255_, 1, v___x_6005_);
v___x_6256_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__34));
v___x_6257_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6257_, 0, v___x_6255_);
lean_ctor_set(v___x_6257_, 1, v___x_6256_);
v___x_6258_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6258_, 0, v___x_6257_);
lean_ctor_set(v___x_6258_, 1, v___x_5994_);
v___x_6259_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35);
v___x_6260_ = l_Bool_repr___redArg(v_warnExponents_5989_);
v___x_6261_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6261_, 0, v___x_6259_);
lean_ctor_set(v___x_6261_, 1, v___x_6260_);
v___x_6262_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6262_, 0, v___x_6261_);
lean_ctor_set_uint8(v___x_6262_, sizeof(void*)*1, v___x_6000_);
v___x_6263_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6263_, 0, v___x_6258_);
lean_ctor_set(v___x_6263_, 1, v___x_6262_);
v___x_6264_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6264_, 0, v___x_6263_);
lean_ctor_set(v___x_6264_, 1, v___x_6003_);
v___x_6265_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6265_, 0, v___x_6264_);
lean_ctor_set(v___x_6265_, 1, v___x_6005_);
v___x_6266_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__37));
v___x_6267_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6267_, 0, v___x_6265_);
lean_ctor_set(v___x_6267_, 1, v___x_6266_);
v___x_6268_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6268_, 0, v___x_6267_);
lean_ctor_set(v___x_6268_, 1, v___x_5994_);
v___x_6269_ = l_Bool_repr___redArg(v_suggestions_5990_);
v___x_6270_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6270_, 0, v___x_6240_);
lean_ctor_set(v___x_6270_, 1, v___x_6269_);
v___x_6271_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6271_, 0, v___x_6270_);
lean_ctor_set_uint8(v___x_6271_, sizeof(void*)*1, v___x_6000_);
v___x_6272_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6272_, 0, v___x_6268_);
lean_ctor_set(v___x_6272_, 1, v___x_6271_);
v___x_6273_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6273_, 0, v___x_6272_);
lean_ctor_set(v___x_6273_, 1, v___x_6003_);
v___x_6274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6274_, 0, v___x_6273_);
lean_ctor_set(v___x_6274_, 1, v___x_6005_);
v___x_6275_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__39));
v___x_6276_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6276_, 0, v___x_6274_);
lean_ctor_set(v___x_6276_, 1, v___x_6275_);
v___x_6277_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6277_, 0, v___x_6276_);
lean_ctor_set(v___x_6277_, 1, v___x_5994_);
v___x_6278_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40);
v___x_6279_ = l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(v_maxSuggestions_5991_, v___x_6022_);
v___x_6280_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6280_, 0, v___x_6278_);
lean_ctor_set(v___x_6280_, 1, v___x_6279_);
v___x_6281_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6281_, 0, v___x_6280_);
lean_ctor_set_uint8(v___x_6281_, sizeof(void*)*1, v___x_6000_);
v___x_6282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6282_, 0, v___x_6277_);
lean_ctor_set(v___x_6282_, 1, v___x_6281_);
v___x_6283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6283_, 0, v___x_6282_);
lean_ctor_set(v___x_6283_, 1, v___x_6003_);
v___x_6284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6284_, 0, v___x_6283_);
lean_ctor_set(v___x_6284_, 1, v___x_6005_);
v___x_6285_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__39));
v___x_6286_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6286_, 0, v___x_6284_);
lean_ctor_set(v___x_6286_, 1, v___x_6285_);
v___x_6287_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6287_, 0, v___x_6286_);
lean_ctor_set(v___x_6287_, 1, v___x_5994_);
v___x_6288_ = l_Bool_repr___redArg(v_locals_5992_);
v___x_6289_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6289_, 0, v___x_6108_);
lean_ctor_set(v___x_6289_, 1, v___x_6288_);
v___x_6290_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6290_, 0, v___x_6289_);
lean_ctor_set_uint8(v___x_6290_, sizeof(void*)*1, v___x_6000_);
v___x_6291_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6291_, 0, v___x_6287_);
lean_ctor_set(v___x_6291_, 1, v___x_6290_);
v___x_6292_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6292_, 0, v___x_6291_);
lean_ctor_set(v___x_6292_, 1, v___x_6003_);
v___x_6293_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6293_, 0, v___x_6292_);
lean_ctor_set(v___x_6293_, 1, v___x_6005_);
v___x_6294_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__41));
v___x_6295_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6295_, 0, v___x_6293_);
lean_ctor_set(v___x_6295_, 1, v___x_6294_);
v___x_6296_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6296_, 0, v___x_6295_);
lean_ctor_set(v___x_6296_, 1, v___x_5994_);
v___x_6297_ = l_Bool_repr___redArg(v_instances_5993_);
v___x_6298_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6298_, 0, v___x_6080_);
lean_ctor_set(v___x_6298_, 1, v___x_6297_);
v___x_6299_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6299_, 0, v___x_6298_);
lean_ctor_set_uint8(v___x_6299_, sizeof(void*)*1, v___x_6000_);
v___x_6300_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6300_, 0, v___x_6296_);
lean_ctor_set(v___x_6300_, 1, v___x_6299_);
v___x_6301_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_6302_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_6303_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6303_, 0, v___x_6302_);
lean_ctor_set(v___x_6303_, 1, v___x_6300_);
v___x_6304_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_6305_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6305_, 0, v___x_6303_);
lean_ctor_set(v___x_6305_, 1, v___x_6304_);
v___x_6306_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6306_, 0, v___x_6301_);
lean_ctor_set(v___x_6306_, 1, v___x_6305_);
v___x_6307_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6307_, 0, v___x_6306_);
lean_ctor_set_uint8(v___x_6307_, sizeof(void*)*1, v___x_6000_);
return v___x_6307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr(lean_object* v_x_6308_, lean_object* v_prec_6309_){
_start:
{
lean_object* v___x_6310_; 
v___x_6310_ = l_Lean_Meta_instReprConfig__1_repr___redArg(v_x_6308_);
return v___x_6310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___boxed(lean_object* v_x_6311_, lean_object* v_prec_6312_){
_start:
{
lean_object* v_res_6313_; 
v_res_6313_ = l_Lean_Meta_instReprConfig__1_repr(v_x_6311_, v_prec_6312_);
lean_dec(v_prec_6312_);
return v_res_6313_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(lean_object* v_a_6316_, lean_object* v_x_6317_){
_start:
{
if (lean_obj_tag(v_x_6317_) == 0)
{
uint8_t v___x_6318_; 
v___x_6318_ = 0;
return v___x_6318_;
}
else
{
lean_object* v_head_6319_; lean_object* v_tail_6320_; uint8_t v___x_6321_; 
v_head_6319_ = lean_ctor_get(v_x_6317_, 0);
v_tail_6320_ = lean_ctor_get(v_x_6317_, 1);
v___x_6321_ = lean_nat_dec_eq(v_a_6316_, v_head_6319_);
if (v___x_6321_ == 0)
{
v_x_6317_ = v_tail_6320_;
goto _start;
}
else
{
return v___x_6321_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0___boxed(lean_object* v_a_6323_, lean_object* v_x_6324_){
_start:
{
uint8_t v_res_6325_; lean_object* v_r_6326_; 
v_res_6325_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_a_6323_, v_x_6324_);
lean_dec(v_x_6324_);
lean_dec(v_a_6323_);
v_r_6326_ = lean_box(v_res_6325_);
return v_r_6326_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_contains(lean_object* v_x_6327_, lean_object* v_x_6328_){
_start:
{
switch(lean_obj_tag(v_x_6327_))
{
case 0:
{
uint8_t v___x_6329_; 
v___x_6329_ = 1;
return v___x_6329_;
}
case 1:
{
lean_object* v_idxs_6330_; uint8_t v___x_6331_; 
v_idxs_6330_ = lean_ctor_get(v_x_6327_, 0);
v___x_6331_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_x_6328_, v_idxs_6330_);
return v___x_6331_;
}
default: 
{
lean_object* v_idxs_6332_; uint8_t v___x_6333_; 
v_idxs_6332_ = lean_ctor_get(v_x_6327_, 0);
v___x_6333_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_x_6328_, v_idxs_6332_);
if (v___x_6333_ == 0)
{
uint8_t v___x_6334_; 
v___x_6334_ = 1;
return v___x_6334_;
}
else
{
uint8_t v___x_6335_; 
v___x_6335_ = 0;
return v___x_6335_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_contains___boxed(lean_object* v_x_6336_, lean_object* v_x_6337_){
_start:
{
uint8_t v_res_6338_; lean_object* v_r_6339_; 
v_res_6338_ = l_Lean_Meta_Occurrences_contains(v_x_6336_, v_x_6337_);
lean_dec(v_x_6337_);
lean_dec(v_x_6336_);
v_r_6339_ = lean_box(v_res_6338_);
return v_r_6339_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_isAll(lean_object* v_x_6340_){
_start:
{
if (lean_obj_tag(v_x_6340_) == 0)
{
uint8_t v___x_6341_; 
v___x_6341_ = 1;
return v___x_6341_;
}
else
{
uint8_t v___x_6342_; 
v___x_6342_ = 0;
return v___x_6342_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_isAll___boxed(lean_object* v_x_6343_){
_start:
{
uint8_t v_res_6344_; lean_object* v_r_6345_; 
v_res_6344_ = l_Lean_Meta_Occurrences_isAll(v_x_6343_);
lean_dec(v_x_6343_);
v_r_6345_ = lean_box(v_res_6344_);
return v_r_6345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(uint8_t v_x_6346_){
_start:
{
lean_object* v___x_6347_; lean_object* v___x_6348_; 
v___x_6347_ = lean_box(v_x_6346_);
v___x_6348_ = lean_obj_tag_nat(v___x_6347_);
lean_dec(v___x_6347_);
return v___x_6348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl___boxed(lean_object* v_x_6349_){
_start:
{
uint8_t v_x_4__boxed_6350_; lean_object* v_res_6351_; 
v_x_4__boxed_6350_ = lean_unbox(v_x_6349_);
v_res_6351_ = l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(v_x_4__boxed_6350_);
return v_res_6351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(lean_object* v_k_6352_){
_start:
{
lean_inc(v_k_6352_);
return v_k_6352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg___boxed(lean_object* v_k_6353_){
_start:
{
lean_object* v_res_6354_; 
v_res_6354_ = l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(v_k_6353_);
lean_dec(v_k_6353_);
return v_res_6354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim(lean_object* v_motive_6355_, lean_object* v_ctorIdx_6356_, uint8_t v_t_6357_, lean_object* v_h_6358_, lean_object* v_k_6359_){
_start:
{
lean_inc(v_k_6359_);
return v_k_6359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___boxed(lean_object* v_motive_6360_, lean_object* v_ctorIdx_6361_, lean_object* v_t_6362_, lean_object* v_h_6363_, lean_object* v_k_6364_){
_start:
{
uint8_t v_t_boxed_6365_; lean_object* v_res_6366_; 
v_t_boxed_6365_ = lean_unbox(v_t_6362_);
v_res_6366_ = l_Lean_Meta_ApplyNewGoals_ctorElim(v_motive_6360_, v_ctorIdx_6361_, v_t_boxed_6365_, v_h_6363_, v_k_6364_);
lean_dec(v_k_6364_);
lean_dec(v_ctorIdx_6361_);
return v_res_6366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(lean_object* v_nonDependentFirst_6367_){
_start:
{
lean_inc(v_nonDependentFirst_6367_);
return v_nonDependentFirst_6367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg___boxed(lean_object* v_nonDependentFirst_6368_){
_start:
{
lean_object* v_res_6369_; 
v_res_6369_ = l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(v_nonDependentFirst_6368_);
lean_dec(v_nonDependentFirst_6368_);
return v_res_6369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(lean_object* v_motive_6370_, uint8_t v_t_6371_, lean_object* v_h_6372_, lean_object* v_nonDependentFirst_6373_){
_start:
{
lean_inc(v_nonDependentFirst_6373_);
return v_nonDependentFirst_6373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___boxed(lean_object* v_motive_6374_, lean_object* v_t_6375_, lean_object* v_h_6376_, lean_object* v_nonDependentFirst_6377_){
_start:
{
uint8_t v_t_boxed_6378_; lean_object* v_res_6379_; 
v_t_boxed_6378_ = lean_unbox(v_t_6375_);
v_res_6379_ = l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(v_motive_6374_, v_t_boxed_6378_, v_h_6376_, v_nonDependentFirst_6377_);
lean_dec(v_nonDependentFirst_6377_);
return v_res_6379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(lean_object* v_nonDependentOnly_6380_){
_start:
{
lean_inc(v_nonDependentOnly_6380_);
return v_nonDependentOnly_6380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg___boxed(lean_object* v_nonDependentOnly_6381_){
_start:
{
lean_object* v_res_6382_; 
v_res_6382_ = l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(v_nonDependentOnly_6381_);
lean_dec(v_nonDependentOnly_6381_);
return v_res_6382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(lean_object* v_motive_6383_, uint8_t v_t_6384_, lean_object* v_h_6385_, lean_object* v_nonDependentOnly_6386_){
_start:
{
lean_inc(v_nonDependentOnly_6386_);
return v_nonDependentOnly_6386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___boxed(lean_object* v_motive_6387_, lean_object* v_t_6388_, lean_object* v_h_6389_, lean_object* v_nonDependentOnly_6390_){
_start:
{
uint8_t v_t_boxed_6391_; lean_object* v_res_6392_; 
v_t_boxed_6391_ = lean_unbox(v_t_6388_);
v_res_6392_ = l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(v_motive_6387_, v_t_boxed_6391_, v_h_6389_, v_nonDependentOnly_6390_);
lean_dec(v_nonDependentOnly_6390_);
return v_res_6392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg(lean_object* v_all_6393_){
_start:
{
lean_inc(v_all_6393_);
return v_all_6393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg___boxed(lean_object* v_all_6394_){
_start:
{
lean_object* v_res_6395_; 
v_res_6395_ = l_Lean_Meta_ApplyNewGoals_all_elim___redArg(v_all_6394_);
lean_dec(v_all_6394_);
return v_res_6395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim(lean_object* v_motive_6396_, uint8_t v_t_6397_, lean_object* v_h_6398_, lean_object* v_all_6399_){
_start:
{
lean_inc(v_all_6399_);
return v_all_6399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___boxed(lean_object* v_motive_6400_, lean_object* v_t_6401_, lean_object* v_h_6402_, lean_object* v_all_6403_){
_start:
{
uint8_t v_t_boxed_6404_; lean_object* v_res_6405_; 
v_t_boxed_6404_ = lean_unbox(v_t_6401_);
v_res_6405_ = l_Lean_Meta_ApplyNewGoals_all_elim(v_motive_6400_, v_t_boxed_6404_, v_h_6402_, v_all_6403_);
lean_dec(v_all_6403_);
return v_res_6405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_getConfigItems(lean_object* v_c_6419_){
_start:
{
lean_object* v___x_6420_; uint8_t v___x_6421_; 
v___x_6420_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
lean_inc(v_c_6419_);
v___x_6421_ = l_Lean_Syntax_isOfKind(v_c_6419_, v___x_6420_);
if (v___x_6421_ == 0)
{
lean_object* v___x_6422_; uint8_t v___x_6423_; 
v___x_6422_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__2));
lean_inc(v_c_6419_);
v___x_6423_ = l_Lean_Syntax_isOfKind(v_c_6419_, v___x_6422_);
if (v___x_6423_ == 0)
{
lean_object* v___x_6424_; uint8_t v___x_6425_; 
v___x_6424_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__4));
lean_inc(v_c_6419_);
v___x_6425_ = l_Lean_Syntax_isOfKind(v_c_6419_, v___x_6424_);
if (v___x_6425_ == 0)
{
lean_object* v___x_6426_; 
lean_dec(v_c_6419_);
v___x_6426_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
return v___x_6426_;
}
else
{
lean_object* v___x_6427_; lean_object* v___x_6428_; lean_object* v___x_6429_; 
v___x_6427_ = lean_unsigned_to_nat(1u);
v___x_6428_ = lean_mk_empty_array_with_capacity(v___x_6427_);
v___x_6429_ = lean_array_push(v___x_6428_, v_c_6419_);
return v___x_6429_;
}
}
else
{
lean_object* v___x_6430_; lean_object* v___x_6431_; lean_object* v___x_6432_; 
v___x_6430_ = lean_unsigned_to_nat(0u);
v___x_6431_ = l_Lean_Syntax_getArg(v_c_6419_, v___x_6430_);
lean_dec(v_c_6419_);
v___x_6432_ = l_Lean_Syntax_getArgs(v___x_6431_);
lean_dec(v___x_6431_);
return v___x_6432_;
}
}
else
{
lean_object* v___x_6433_; lean_object* v___x_6434_; lean_object* v___x_6435_; lean_object* v___x_6436_; uint8_t v___x_6437_; 
v___x_6433_ = l_Lean_Syntax_getArgs(v_c_6419_);
lean_dec(v_c_6419_);
v___x_6434_ = lean_unsigned_to_nat(0u);
v___x_6435_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_6436_ = lean_array_get_size(v___x_6433_);
v___x_6437_ = lean_nat_dec_lt(v___x_6434_, v___x_6436_);
if (v___x_6437_ == 0)
{
lean_dec_ref(v___x_6433_);
return v___x_6435_;
}
else
{
size_t v___x_6438_; size_t v___x_6439_; lean_object* v___x_6440_; 
v___x_6438_ = ((size_t)0ULL);
v___x_6439_ = lean_usize_of_nat(v___x_6436_);
v___x_6440_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(v___x_6433_, v___x_6438_, v___x_6439_, v___x_6435_);
lean_dec_ref(v___x_6433_);
return v___x_6440_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(lean_object* v_as_6441_, size_t v_i_6442_, size_t v_stop_6443_, lean_object* v_b_6444_){
_start:
{
uint8_t v___x_6445_; 
v___x_6445_ = lean_usize_dec_eq(v_i_6442_, v_stop_6443_);
if (v___x_6445_ == 0)
{
lean_object* v___x_6446_; lean_object* v___x_6447_; lean_object* v___x_6448_; size_t v___x_6449_; size_t v___x_6450_; 
v___x_6446_ = lean_array_uget_borrowed(v_as_6441_, v_i_6442_);
lean_inc(v___x_6446_);
v___x_6447_ = l_Lean_Parser_Tactic_getConfigItems(v___x_6446_);
v___x_6448_ = l_Array_append___redArg(v_b_6444_, v___x_6447_);
lean_dec_ref(v___x_6447_);
v___x_6449_ = ((size_t)1ULL);
v___x_6450_ = lean_usize_add(v_i_6442_, v___x_6449_);
v_i_6442_ = v___x_6450_;
v_b_6444_ = v___x_6448_;
goto _start;
}
else
{
return v_b_6444_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0___boxed(lean_object* v_as_6452_, lean_object* v_i_6453_, lean_object* v_stop_6454_, lean_object* v_b_6455_){
_start:
{
size_t v_i_boxed_6456_; size_t v_stop_boxed_6457_; lean_object* v_res_6458_; 
v_i_boxed_6456_ = lean_unbox_usize(v_i_6453_);
lean_dec(v_i_6453_);
v_stop_boxed_6457_ = lean_unbox_usize(v_stop_6454_);
lean_dec(v_stop_6454_);
v_res_6458_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(v_as_6452_, v_i_boxed_6456_, v_stop_boxed_6457_, v_b_6455_);
lean_dec_ref(v_as_6452_);
return v_res_6458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_mkOptConfig(lean_object* v_items_6459_){
_start:
{
lean_object* v___x_6460_; lean_object* v___x_6461_; lean_object* v___x_6462_; lean_object* v___x_6463_; lean_object* v___x_6464_; 
v___x_6460_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__2));
v___x_6461_ = lean_box(2);
v___x_6462_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_6463_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6463_, 0, v___x_6461_);
lean_ctor_set(v___x_6463_, 1, v___x_6462_);
lean_ctor_set(v___x_6463_, 2, v_items_6459_);
v___x_6464_ = l_Lean_Syntax_node1(v___x_6461_, v___x_6460_, v___x_6463_);
return v___x_6464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_appendConfig(lean_object* v_cfg_6465_, lean_object* v_cfg_x27_6466_){
_start:
{
lean_object* v___x_6467_; lean_object* v___x_6468_; lean_object* v___x_6469_; lean_object* v___x_6470_; 
v___x_6467_ = l_Lean_Parser_Tactic_getConfigItems(v_cfg_6465_);
v___x_6468_ = l_Lean_Parser_Tactic_getConfigItems(v_cfg_x27_6466_);
v___x_6469_ = l_Array_append___redArg(v___x_6467_, v___x_6468_);
lean_dec_ref(v___x_6468_);
v___x_6470_ = l_Lean_Parser_Tactic_mkOptConfig(v___x_6469_);
return v___x_6470_;
}
}
lean_object* runtime_initialize_Init_Prelude(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_MetaTypes(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_GetLit(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Meta_Defs(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Prelude(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_MetaTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_version_major = _init_l_Lean_version_major();
lean_mark_persistent(l_Lean_version_major);
l_Lean_version_minor = _init_l_Lean_version_minor();
lean_mark_persistent(l_Lean_version_minor);
l_Lean_version_patch = _init_l_Lean_version_patch();
lean_mark_persistent(l_Lean_version_patch);
l_Lean_githash = _init_l_Lean_githash();
lean_mark_persistent(l_Lean_githash);
l_Lean_version_isRelease = _init_l_Lean_version_isRelease();
l_Lean_version_specialDesc = _init_l_Lean_version_specialDesc();
lean_mark_persistent(l_Lean_version_specialDesc);
l_Lean_versionStringCore = _init_l_Lean_versionStringCore();
lean_mark_persistent(l_Lean_versionStringCore);
l_Lean_versionString = _init_l_Lean_versionString();
lean_mark_persistent(l_Lean_versionString);
l_Lean_toolchain = _init_l_Lean_toolchain();
lean_mark_persistent(l_Lean_toolchain);
l_Lean_idBeginEscape = _init_l_Lean_idBeginEscape();
l_Lean_idEndEscape = _init_l_Lean_idEndEscape();
l_Lean_Syntax_decodeQuotedChar___boxed__const__1 = _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__1();
lean_mark_persistent(l_Lean_Syntax_decodeQuotedChar___boxed__const__1);
l_Lean_Syntax_decodeQuotedChar___boxed__const__2 = _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__2();
lean_mark_persistent(l_Lean_Syntax_decodeQuotedChar___boxed__const__2);
l_Lean_Syntax_decodeQuotedChar___boxed__const__3 = _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__3();
lean_mark_persistent(l_Lean_Syntax_decodeQuotedChar___boxed__const__3);
l_Lean_Syntax_decodeQuotedChar___boxed__const__4 = _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__4();
lean_mark_persistent(l_Lean_Syntax_decodeQuotedChar___boxed__const__4);
l_Lean_Syntax_decodeQuotedChar___boxed__const__5 = _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__5();
lean_mark_persistent(l_Lean_Syntax_decodeQuotedChar___boxed__const__5);
l_Lean_Syntax_decodeQuotedChar___boxed__const__6 = _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__6();
lean_mark_persistent(l_Lean_Syntax_decodeQuotedChar___boxed__const__6);
l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1 = _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1);
l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2 = _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2();
lean_mark_persistent(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2);
l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1 = _init_l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1();
lean_mark_persistent(l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_MetaTypes(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Meta_Defs(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_MetaTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Prelude(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_MetaTypes(uint8_t builtin);
lean_object* initialize_Init_Data_Array_GetLit(uint8_t builtin);
lean_object* initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* initialize_Init_MetaTypes(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Meta_Defs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Prelude(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_MetaTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_MetaTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Meta_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Meta_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Meta_Defs(builtin);
}
#ifdef __cplusplus
}
#endif
