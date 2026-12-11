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
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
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
case 0:
{
uint8_t v___x_361_; 
v___x_361_ = 0;
return v___x_361_;
}
case 1:
{
lean_object* v_str_362_; uint32_t v___x_363_; uint8_t v___x_364_; 
v_str_362_ = lean_ctor_get(v_x_360_, 1);
lean_inc_ref_n(v_str_362_, 2);
lean_dec_ref_known(v_x_360_, 2);
v___x_363_ = 10013;
v___x_364_ = lean_string_contains(v_str_362_, v___x_363_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_365_ = ((lean_object*)(l_Lean_Name_isInaccessibleUserName___closed__0));
v___x_366_ = lean_string_dec_eq(v_str_362_, v___x_365_);
lean_dec_ref(v_str_362_);
return v___x_366_;
}
else
{
lean_dec_ref(v_str_362_);
return v___x_364_;
}
}
default: 
{
lean_object* v_pre_367_; 
v_pre_367_ = lean_ctor_get(v_x_360_, 0);
lean_inc(v_pre_367_);
lean_dec_ref_known(v_x_360_, 2);
v_x_360_ = v_pre_367_;
goto _start;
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
lean_object* v_pre_740_; lean_object* v_str_741_; 
v_pre_740_ = lean_ctor_get(v_n_737_, 0);
lean_inc(v_pre_740_);
v_str_741_ = lean_ctor_get(v_n_737_, 1);
lean_inc_ref(v_str_741_);
lean_dec_ref_known(v_n_737_, 2);
if (lean_obj_tag(v_pre_740_) == 0)
{
lean_object* v___x_752_; uint8_t v___x_753_; lean_object* v___x_754_; 
lean_inc_ref(v_str_741_);
v___x_752_ = lean_apply_1(v_isToken_738_, v_str_741_);
v___x_753_ = lean_unbox(v___x_752_);
v___x_754_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_736_, v_str_741_, v___x_753_);
return v___x_754_;
}
else
{
goto v___jp_742_;
}
v___jp_742_:
{
lean_object* v_r_743_; lean_object* v___x_744_; uint8_t v___x_745_; lean_object* v___x_746_; lean_object* v_r_x27_747_; 
lean_inc_ref(v_isToken_738_);
v_r_743_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v_sep_735_, v_escape_736_, v_pre_740_, v_isToken_738_);
v___x_744_ = lean_string_append(v_r_743_, v_sep_735_);
v___x_745_ = 0;
lean_inc_ref(v_str_741_);
v___x_746_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_736_, v_str_741_, v___x_745_);
lean_inc_ref(v___x_744_);
v_r_x27_747_ = lean_string_append(v___x_744_, v___x_746_);
lean_dec_ref(v___x_746_);
if (v_escape_736_ == 0)
{
lean_dec_ref(v___x_744_);
lean_dec_ref(v_str_741_);
lean_dec_ref(v_isToken_738_);
return v_r_x27_747_;
}
else
{
lean_object* v___x_748_; uint8_t v___x_749_; 
lean_inc_ref(v_r_x27_747_);
v___x_748_ = lean_apply_1(v_isToken_738_, v_r_x27_747_);
v___x_749_ = lean_unbox(v___x_748_);
if (v___x_749_ == 0)
{
lean_dec_ref(v___x_744_);
lean_dec_ref(v_str_741_);
return v_r_x27_747_;
}
else
{
lean_object* v___x_750_; lean_object* v___x_751_; 
lean_dec_ref(v_r_x27_747_);
v___x_750_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_736_, v_str_741_, v_escape_736_);
v___x_751_ = lean_string_append(v___x_744_, v___x_750_);
lean_dec_ref(v___x_750_);
return v___x_751_;
}
}
}
}
default: 
{
lean_object* v_pre_755_; lean_object* v_i_756_; lean_object* v___f_757_; 
lean_dec_ref(v_isToken_738_);
v_pre_755_ = lean_ctor_get(v_n_737_, 0);
lean_inc(v_pre_755_);
v_i_756_ = lean_ctor_get(v_n_737_, 1);
lean_inc(v_i_756_);
lean_dec_ref_known(v_n_737_, 2);
v___f_757_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___closed__1));
if (lean_obj_tag(v_pre_755_) == 0)
{
lean_object* v___x_763_; 
v___x_763_ = l_Nat_reprFast(v_i_756_);
lean_dec(v_i_756_);
return v___x_763_;
}
else
{
goto v___jp_758_;
}
v___jp_758_:
{
lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; 
v___x_759_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep(v_sep_735_, v_escape_736_, v_pre_755_, v___f_757_);
v___x_760_ = lean_string_append(v___x_759_, v_sep_735_);
v___x_761_ = l_Nat_reprFast(v_i_756_);
lean_dec(v_i_756_);
v___x_762_ = lean_string_append(v___x_760_, v___x_761_);
lean_dec_ref(v___x_761_);
return v___x_762_;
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
lean_object* v_pre_810_; lean_object* v_str_811_; 
v_pre_810_ = lean_ctor_get(v_n_808_, 0);
lean_inc(v_pre_810_);
v_str_811_ = lean_ctor_get(v_n_808_, 1);
lean_inc_ref(v_str_811_);
lean_dec_ref_known(v_n_808_, 2);
if (lean_obj_tag(v_pre_810_) == 0)
{
uint8_t v___x_818_; lean_object* v___x_819_; 
v___x_818_ = 0;
v___x_819_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_807_, v_str_811_, v___x_818_);
return v___x_819_;
}
else
{
goto v___jp_812_;
}
v___jp_812_:
{
lean_object* v_r_813_; lean_object* v___x_814_; uint8_t v___x_815_; lean_object* v___x_816_; lean_object* v_r_x27_817_; 
v_r_813_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v_sep_806_, v_escape_807_, v_pre_810_);
v___x_814_ = lean_string_append(v_r_813_, v_sep_806_);
v___x_815_ = 0;
v___x_816_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape(v_escape_807_, v_str_811_, v___x_815_);
v_r_x27_817_ = lean_string_append(v___x_814_, v___x_816_);
lean_dec_ref(v___x_816_);
return v_r_x27_817_;
}
}
default: 
{
lean_object* v_pre_820_; lean_object* v_i_821_; 
v_pre_820_ = lean_ctor_get(v_n_808_, 0);
lean_inc(v_pre_820_);
v_i_821_ = lean_ctor_get(v_n_808_, 1);
lean_inc(v_i_821_);
lean_dec_ref_known(v_n_808_, 2);
if (lean_obj_tag(v_pre_820_) == 0)
{
lean_object* v___x_827_; 
v___x_827_ = l_Nat_reprFast(v_i_821_);
lean_dec(v_i_821_);
return v___x_827_;
}
else
{
goto v___jp_822_;
}
v___jp_822_:
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_823_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0_spec__0(v_sep_806_, v_escape_807_, v_pre_820_);
v___x_824_ = lean_string_append(v___x_823_, v_sep_806_);
v___x_825_ = l_Nat_reprFast(v_i_821_);
lean_dec(v_i_821_);
v___x_826_ = lean_string_append(v___x_824_, v___x_825_);
lean_dec_ref(v___x_825_);
return v___x_826_;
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
LEAN_EXPORT uint8_t l_Lean_Name_instDecidableEq(lean_object* v_a_1067_, lean_object* v_b_1068_){
_start:
{
uint8_t v___x_1069_; 
v___x_1069_ = lean_name_eq(v_a_1067_, v_b_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_instDecidableEq___boxed(lean_object* v_a_1070_, lean_object* v_b_1071_){
_start:
{
uint8_t v_res_1072_; lean_object* v_r_1073_; 
v_res_1072_ = l_Lean_Name_instDecidableEq(v_a_1070_, v_b_1071_);
lean_dec(v_b_1071_);
lean_dec(v_a_1070_);
v_r_1073_ = lean_box(v_res_1072_);
return v_r_1073_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameGenerator_curr(lean_object* v_g_1074_){
_start:
{
lean_object* v_namePrefix_1075_; lean_object* v_idx_1076_; lean_object* v___x_1077_; 
v_namePrefix_1075_ = lean_ctor_get(v_g_1074_, 0);
lean_inc(v_namePrefix_1075_);
v_idx_1076_ = lean_ctor_get(v_g_1074_, 1);
lean_inc(v_idx_1076_);
lean_dec_ref(v_g_1074_);
v___x_1077_ = l_Lean_Name_num___override(v_namePrefix_1075_, v_idx_1076_);
return v___x_1077_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameGenerator_next(lean_object* v_g_1078_){
_start:
{
lean_object* v_namePrefix_1079_; lean_object* v_idx_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1089_; 
v_namePrefix_1079_ = lean_ctor_get(v_g_1078_, 0);
v_idx_1080_ = lean_ctor_get(v_g_1078_, 1);
v_isSharedCheck_1089_ = !lean_is_exclusive(v_g_1078_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_1082_ = v_g_1078_;
v_isShared_1083_ = v_isSharedCheck_1089_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_idx_1080_);
lean_inc(v_namePrefix_1079_);
lean_dec(v_g_1078_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1089_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1084_ = lean_unsigned_to_nat(1u);
v___x_1085_ = lean_nat_add(v_idx_1080_, v___x_1084_);
lean_dec(v_idx_1080_);
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 1, v___x_1085_);
v___x_1087_ = v___x_1082_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_namePrefix_1079_);
lean_ctor_set(v_reuseFailAlloc_1088_, 1, v___x_1085_);
v___x_1087_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
return v___x_1087_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameGenerator_mkChild(lean_object* v_g_1090_){
_start:
{
lean_object* v_namePrefix_1091_; lean_object* v_idx_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1104_; 
v_namePrefix_1091_ = lean_ctor_get(v_g_1090_, 0);
v_idx_1092_ = lean_ctor_get(v_g_1090_, 1);
v_isSharedCheck_1104_ = !lean_is_exclusive(v_g_1090_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1094_ = v_g_1090_;
v_isShared_1095_ = v_isSharedCheck_1104_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_idx_1092_);
lean_inc(v_namePrefix_1091_);
lean_dec(v_g_1090_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1104_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1099_; 
lean_inc(v_idx_1092_);
lean_inc(v_namePrefix_1091_);
v___x_1096_ = l_Lean_Name_num___override(v_namePrefix_1091_, v_idx_1092_);
v___x_1097_ = lean_unsigned_to_nat(1u);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 1, v___x_1097_);
lean_ctor_set(v___x_1094_, 0, v___x_1096_);
v___x_1099_ = v___x_1094_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v___x_1096_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v___x_1097_);
v___x_1099_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1100_ = lean_nat_add(v_idx_1092_, v___x_1097_);
lean_dec(v_idx_1092_);
v___x_1101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1101_, 0, v_namePrefix_1091_);
lean_ctor_set(v___x_1101_, 1, v___x_1100_);
v___x_1102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1099_);
lean_ctor_set(v___x_1102_, 1, v___x_1101_);
return v___x_1102_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg___lam__0(lean_object* v_toPure_1105_, lean_object* v_r_1106_, lean_object* v_____r_1107_){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = lean_apply_2(v_toPure_1105_, lean_box(0), v_r_1106_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg___lam__1(lean_object* v_toPure_1109_, lean_object* v_setNGen_1110_, lean_object* v_toBind_1111_, lean_object* v_ngen_1112_){
_start:
{
lean_object* v_namePrefix_1113_; lean_object* v_idx_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1127_; 
v_namePrefix_1113_ = lean_ctor_get(v_ngen_1112_, 0);
v_idx_1114_ = lean_ctor_get(v_ngen_1112_, 1);
v_isSharedCheck_1127_ = !lean_is_exclusive(v_ngen_1112_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1116_ = v_ngen_1112_;
v_isShared_1117_ = v_isSharedCheck_1127_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_idx_1114_);
lean_inc(v_namePrefix_1113_);
lean_dec(v_ngen_1112_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1127_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v_r_1118_; lean_object* v___f_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1123_; 
lean_inc(v_idx_1114_);
lean_inc(v_namePrefix_1113_);
v_r_1118_ = l_Lean_Name_num___override(v_namePrefix_1113_, v_idx_1114_);
v___f_1119_ = lean_alloc_closure((void*)(l_Lean_mkFreshId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1119_, 0, v_toPure_1109_);
lean_closure_set(v___f_1119_, 1, v_r_1118_);
v___x_1120_ = lean_unsigned_to_nat(1u);
v___x_1121_ = lean_nat_add(v_idx_1114_, v___x_1120_);
lean_dec(v_idx_1114_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 1, v___x_1121_);
v___x_1123_ = v___x_1116_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v_namePrefix_1113_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v___x_1121_);
v___x_1123_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = lean_apply_1(v_setNGen_1110_, v___x_1123_);
v___x_1125_ = lean_apply_4(v_toBind_1111_, lean_box(0), lean_box(0), v___x_1124_, v___f_1119_);
return v___x_1125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___redArg(lean_object* v_inst_1128_, lean_object* v_inst_1129_){
_start:
{
lean_object* v_toApplicative_1130_; lean_object* v_toBind_1131_; lean_object* v_getNGen_1132_; lean_object* v_setNGen_1133_; lean_object* v_toPure_1134_; lean_object* v___f_1135_; lean_object* v___x_1136_; 
v_toApplicative_1130_ = lean_ctor_get(v_inst_1128_, 0);
lean_inc_ref(v_toApplicative_1130_);
v_toBind_1131_ = lean_ctor_get(v_inst_1128_, 1);
lean_inc_n(v_toBind_1131_, 2);
lean_dec_ref(v_inst_1128_);
v_getNGen_1132_ = lean_ctor_get(v_inst_1129_, 0);
lean_inc(v_getNGen_1132_);
v_setNGen_1133_ = lean_ctor_get(v_inst_1129_, 1);
lean_inc(v_setNGen_1133_);
lean_dec_ref(v_inst_1129_);
v_toPure_1134_ = lean_ctor_get(v_toApplicative_1130_, 1);
lean_inc(v_toPure_1134_);
lean_dec_ref(v_toApplicative_1130_);
v___f_1135_ = lean_alloc_closure((void*)(l_Lean_mkFreshId___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1135_, 0, v_toPure_1134_);
lean_closure_set(v___f_1135_, 1, v_setNGen_1133_);
lean_closure_set(v___f_1135_, 2, v_toBind_1131_);
v___x_1136_ = lean_apply_4(v_toBind_1131_, lean_box(0), lean_box(0), v_getNGen_1132_, v___f_1135_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId(lean_object* v_m_1137_, lean_object* v_inst_1138_, lean_object* v_inst_1139_){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l_Lean_mkFreshId___redArg(v_inst_1138_, v_inst_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift___redArg___lam__0(lean_object* v_setNGen_1141_, lean_object* v_inst_1142_, lean_object* v_ngen_1143_){
_start:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1144_ = lean_apply_1(v_setNGen_1141_, v_ngen_1143_);
v___x_1145_ = lean_apply_2(v_inst_1142_, lean_box(0), v___x_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift___redArg(lean_object* v_inst_1146_, lean_object* v_inst_1147_){
_start:
{
lean_object* v_getNGen_1148_; lean_object* v_setNGen_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1158_; 
v_getNGen_1148_ = lean_ctor_get(v_inst_1147_, 0);
v_setNGen_1149_ = lean_ctor_get(v_inst_1147_, 1);
v_isSharedCheck_1158_ = !lean_is_exclusive(v_inst_1147_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1151_ = v_inst_1147_;
v_isShared_1152_ = v_isSharedCheck_1158_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_setNGen_1149_);
lean_inc(v_getNGen_1148_);
lean_dec(v_inst_1147_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1158_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v___f_1153_; lean_object* v___x_1154_; lean_object* v___x_1156_; 
lean_inc(v_inst_1146_);
v___f_1153_ = lean_alloc_closure((void*)(l_Lean_monadNameGeneratorLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1153_, 0, v_setNGen_1149_);
lean_closure_set(v___f_1153_, 1, v_inst_1146_);
v___x_1154_ = lean_apply_2(v_inst_1146_, lean_box(0), v_getNGen_1148_);
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 1, v___f_1153_);
lean_ctor_set(v___x_1151_, 0, v___x_1154_);
v___x_1156_ = v___x_1151_;
goto v_reusejp_1155_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v___x_1154_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v___f_1153_);
v___x_1156_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1155_;
}
v_reusejp_1155_:
{
return v___x_1156_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_monadNameGeneratorLift(lean_object* v_m_1159_, lean_object* v_n_1160_, lean_object* v_inst_1161_, lean_object* v_inst_1162_){
_start:
{
lean_object* v___x_1163_; 
v___x_1163_ = l_Lean_monadNameGeneratorLift___redArg(v_inst_1161_, v_inst_1162_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1168_, lean_object* v_x_1169_, lean_object* v_x_1170_){
_start:
{
if (lean_obj_tag(v_x_1170_) == 0)
{
lean_dec(v_x_1168_);
return v_x_1169_;
}
else
{
lean_object* v_head_1171_; lean_object* v_tail_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1183_; 
v_head_1171_ = lean_ctor_get(v_x_1170_, 0);
v_tail_1172_ = lean_ctor_get(v_x_1170_, 1);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_x_1170_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1174_ = v_x_1170_;
v_isShared_1175_ = v_isSharedCheck_1183_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_tail_1172_);
lean_inc(v_head_1171_);
lean_dec(v_x_1170_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1183_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1177_; 
lean_inc(v_x_1168_);
if (v_isShared_1175_ == 0)
{
lean_ctor_set_tag(v___x_1174_, 5);
lean_ctor_set(v___x_1174_, 1, v_x_1168_);
lean_ctor_set(v___x_1174_, 0, v_x_1169_);
v___x_1177_ = v___x_1174_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v_x_1169_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v_x_1168_);
v___x_1177_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1178_ = l_String_quote(v_head_1171_);
v___x_1179_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
v___x_1180_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1177_);
lean_ctor_set(v___x_1180_, 1, v___x_1179_);
v_x_1169_ = v___x_1180_;
v_x_1170_ = v_tail_1172_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1(lean_object* v_x_1184_, lean_object* v_x_1185_, lean_object* v_x_1186_){
_start:
{
if (lean_obj_tag(v_x_1186_) == 0)
{
lean_dec(v_x_1184_);
return v_x_1185_;
}
else
{
lean_object* v_head_1187_; lean_object* v_tail_1188_; lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1199_; 
v_head_1187_ = lean_ctor_get(v_x_1186_, 0);
v_tail_1188_ = lean_ctor_get(v_x_1186_, 1);
v_isSharedCheck_1199_ = !lean_is_exclusive(v_x_1186_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1190_ = v_x_1186_;
v_isShared_1191_ = v_isSharedCheck_1199_;
goto v_resetjp_1189_;
}
else
{
lean_inc(v_tail_1188_);
lean_inc(v_head_1187_);
lean_dec(v_x_1186_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1199_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
lean_object* v___x_1193_; 
lean_inc(v_x_1184_);
if (v_isShared_1191_ == 0)
{
lean_ctor_set_tag(v___x_1190_, 5);
lean_ctor_set(v___x_1190_, 1, v_x_1184_);
lean_ctor_set(v___x_1190_, 0, v_x_1185_);
v___x_1193_ = v___x_1190_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v_x_1185_);
lean_ctor_set(v_reuseFailAlloc_1198_, 1, v_x_1184_);
v___x_1193_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1194_ = l_String_quote(v_head_1187_);
v___x_1195_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
v___x_1196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1193_);
lean_ctor_set(v___x_1196_, 1, v___x_1195_);
v___x_1197_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1_spec__3(v_x_1184_, v___x_1196_, v_tail_1188_);
return v___x_1197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(lean_object* v___y_1200_){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1201_ = l_String_quote(v___y_1200_);
v___x_1202_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0(lean_object* v_x_1203_, lean_object* v_x_1204_){
_start:
{
if (lean_obj_tag(v_x_1203_) == 0)
{
lean_object* v___x_1205_; 
lean_dec(v_x_1204_);
v___x_1205_ = lean_box(0);
return v___x_1205_;
}
else
{
lean_object* v_tail_1206_; 
v_tail_1206_ = lean_ctor_get(v_x_1203_, 1);
if (lean_obj_tag(v_tail_1206_) == 0)
{
lean_object* v_head_1207_; lean_object* v___x_1208_; 
lean_dec(v_x_1204_);
v_head_1207_ = lean_ctor_get(v_x_1203_, 0);
lean_inc(v_head_1207_);
lean_dec_ref_known(v_x_1203_, 2);
v___x_1208_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(v_head_1207_);
return v___x_1208_;
}
else
{
lean_object* v_head_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
lean_inc_ref(v_tail_1206_);
v_head_1209_ = lean_ctor_get(v_x_1203_, 0);
lean_inc(v_head_1209_);
lean_dec_ref_known(v_x_1203_, 2);
v___x_1210_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(v_head_1209_);
v___x_1211_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1(v_x_1204_, v___x_1210_, v_tail_1206_);
return v___x_1211_;
}
}
}
}
static lean_object* _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1223_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__2));
v___x_1224_ = lean_string_length(v___x_1223_);
return v___x_1224_;
}
}
static lean_object* _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; 
v___x_1225_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7);
v___x_1226_ = lean_nat_to_int(v___x_1225_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(lean_object* v_a_1231_){
_start:
{
if (lean_obj_tag(v_a_1231_) == 0)
{
lean_object* v___x_1232_; 
v___x_1232_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1));
return v___x_1232_;
}
else
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1233_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1234_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0(v_a_1231_, v___x_1233_);
v___x_1235_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8);
v___x_1236_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9));
v___x_1237_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1237_, 0, v___x_1236_);
lean_ctor_set(v___x_1237_, 1, v___x_1234_);
v___x_1238_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1237_);
lean_ctor_set(v___x_1239_, 1, v___x_1238_);
v___x_1240_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1235_);
lean_ctor_set(v___x_1240_, 1, v___x_1239_);
v___x_1241_ = l_Std_Format_fill(v___x_1240_);
return v___x_1241_;
}
}
}
static lean_object* _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3(void){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1248_ = lean_unsigned_to_nat(2u);
v___x_1249_ = lean_nat_to_int(v___x_1248_);
return v___x_1249_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4(void){
_start:
{
lean_object* v___x_1250_; lean_object* v___x_1251_; 
v___x_1250_ = lean_unsigned_to_nat(1u);
v___x_1251_ = lean_nat_to_int(v___x_1250_);
return v___x_1251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprPreresolved_repr(lean_object* v_x_1258_, lean_object* v_prec_1259_){
_start:
{
if (lean_obj_tag(v_x_1258_) == 0)
{
lean_object* v_ns_1260_; lean_object* v___y_1262_; lean_object* v___x_1271_; uint8_t v___x_1272_; 
v_ns_1260_ = lean_ctor_get(v_x_1258_, 0);
lean_inc(v_ns_1260_);
lean_dec_ref_known(v_x_1258_, 1);
v___x_1271_ = lean_unsigned_to_nat(1024u);
v___x_1272_ = lean_nat_dec_le(v___x_1271_, v_prec_1259_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; 
v___x_1273_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1262_ = v___x_1273_;
goto v___jp_1261_;
}
else
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1262_ = v___x_1274_;
goto v___jp_1261_;
}
v___jp_1261_:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
v___x_1263_ = ((lean_object*)(l_Lean_Syntax_instReprPreresolved_repr___closed__2));
v___x_1264_ = lean_unsigned_to_nat(1024u);
v___x_1265_ = l_Lean_Name_reprPrec(v_ns_1260_, v___x_1264_);
v___x_1266_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1263_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
lean_inc(v___y_1262_);
v___x_1267_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1267_, 0, v___y_1262_);
lean_ctor_set(v___x_1267_, 1, v___x_1266_);
v___x_1268_ = 0;
v___x_1269_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1269_, 0, v___x_1267_);
lean_ctor_set_uint8(v___x_1269_, sizeof(void*)*1, v___x_1268_);
v___x_1270_ = l_Repr_addAppParen(v___x_1269_, v_prec_1259_);
return v___x_1270_;
}
}
else
{
lean_object* v_n_1275_; lean_object* v_fields_1276_; lean_object* v___x_1278_; uint8_t v_isShared_1279_; uint8_t v_isSharedCheck_1300_; 
v_n_1275_ = lean_ctor_get(v_x_1258_, 0);
v_fields_1276_ = lean_ctor_get(v_x_1258_, 1);
v_isSharedCheck_1300_ = !lean_is_exclusive(v_x_1258_);
if (v_isSharedCheck_1300_ == 0)
{
v___x_1278_ = v_x_1258_;
v_isShared_1279_ = v_isSharedCheck_1300_;
goto v_resetjp_1277_;
}
else
{
lean_inc(v_fields_1276_);
lean_inc(v_n_1275_);
lean_dec(v_x_1258_);
v___x_1278_ = lean_box(0);
v_isShared_1279_ = v_isSharedCheck_1300_;
goto v_resetjp_1277_;
}
v_resetjp_1277_:
{
lean_object* v___y_1281_; lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = lean_unsigned_to_nat(1024u);
v___x_1297_ = lean_nat_dec_le(v___x_1296_, v_prec_1259_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; 
v___x_1298_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1281_ = v___x_1298_;
goto v___jp_1280_;
}
else
{
lean_object* v___x_1299_; 
v___x_1299_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1281_ = v___x_1299_;
goto v___jp_1280_;
}
v___jp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1287_; 
v___x_1282_ = lean_box(1);
v___x_1283_ = ((lean_object*)(l_Lean_Syntax_instReprPreresolved_repr___closed__7));
v___x_1284_ = lean_unsigned_to_nat(1024u);
v___x_1285_ = l_Lean_Name_reprPrec(v_n_1275_, v___x_1284_);
if (v_isShared_1279_ == 0)
{
lean_ctor_set_tag(v___x_1278_, 5);
lean_ctor_set(v___x_1278_, 1, v___x_1285_);
lean_ctor_set(v___x_1278_, 0, v___x_1283_);
v___x_1287_ = v___x_1278_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1283_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v___x_1285_);
v___x_1287_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; uint8_t v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1288_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1287_);
lean_ctor_set(v___x_1288_, 1, v___x_1282_);
v___x_1289_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(v_fields_1276_);
v___x_1290_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1288_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
lean_inc(v___y_1281_);
v___x_1291_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1291_, 0, v___y_1281_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
v___x_1292_ = 0;
v___x_1293_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1293_, 0, v___x_1291_);
lean_ctor_set_uint8(v___x_1293_, sizeof(void*)*1, v___x_1292_);
v___x_1294_ = l_Repr_addAppParen(v___x_1293_, v_prec_1259_);
return v___x_1294_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprPreresolved_repr___boxed(lean_object* v_x_1301_, lean_object* v_prec_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l_Lean_Syntax_instReprPreresolved_repr(v_x_1301_, v_prec_1302_);
lean_dec(v_prec_1302_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__1(lean_object* v_a_1304_){
_start:
{
lean_object* v___x_1305_; 
v___x_1305_ = lean_nat_to_int(v_a_1304_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0(lean_object* v_a_1306_, lean_object* v_n_1307_){
_start:
{
lean_object* v___x_1308_; 
v___x_1308_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(v_a_1306_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___boxed(lean_object* v_a_1309_, lean_object* v_n_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0(v_a_1309_, v_n_1310_);
lean_dec(v_n_1310_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(lean_object* v___y_1314_){
_start:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = lean_unsigned_to_nat(0u);
v___x_1316_ = l_Lean_Syntax_instReprPreresolved_repr(v___y_1314_, v___x_1315_);
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4_spec__6(lean_object* v_x_1317_, lean_object* v_x_1318_, lean_object* v_x_1319_){
_start:
{
if (lean_obj_tag(v_x_1319_) == 0)
{
lean_dec(v_x_1317_);
return v_x_1318_;
}
else
{
lean_object* v_head_1320_; lean_object* v_tail_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1332_; 
v_head_1320_ = lean_ctor_get(v_x_1319_, 0);
v_tail_1321_ = lean_ctor_get(v_x_1319_, 1);
v_isSharedCheck_1332_ = !lean_is_exclusive(v_x_1319_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1323_ = v_x_1319_;
v_isShared_1324_ = v_isSharedCheck_1332_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_tail_1321_);
lean_inc(v_head_1320_);
lean_dec(v_x_1319_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1332_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
lean_object* v___x_1326_; 
lean_inc(v_x_1317_);
if (v_isShared_1324_ == 0)
{
lean_ctor_set_tag(v___x_1323_, 5);
lean_ctor_set(v___x_1323_, 1, v_x_1317_);
lean_ctor_set(v___x_1323_, 0, v_x_1318_);
v___x_1326_ = v___x_1323_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_x_1318_);
lean_ctor_set(v_reuseFailAlloc_1331_, 1, v_x_1317_);
v___x_1326_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1327_ = lean_unsigned_to_nat(0u);
v___x_1328_ = l_Lean_Syntax_instReprPreresolved_repr(v_head_1320_, v___x_1327_);
v___x_1329_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1326_);
lean_ctor_set(v___x_1329_, 1, v___x_1328_);
v_x_1318_ = v___x_1329_;
v_x_1319_ = v_tail_1321_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4(lean_object* v_x_1333_, lean_object* v_x_1334_, lean_object* v_x_1335_){
_start:
{
if (lean_obj_tag(v_x_1335_) == 0)
{
lean_dec(v_x_1333_);
return v_x_1334_;
}
else
{
lean_object* v_head_1336_; lean_object* v_tail_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1348_; 
v_head_1336_ = lean_ctor_get(v_x_1335_, 0);
v_tail_1337_ = lean_ctor_get(v_x_1335_, 1);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_x_1335_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1339_ = v_x_1335_;
v_isShared_1340_ = v_isSharedCheck_1348_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_tail_1337_);
lean_inc(v_head_1336_);
lean_dec(v_x_1335_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1348_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v___x_1342_; 
lean_inc(v_x_1333_);
if (v_isShared_1340_ == 0)
{
lean_ctor_set_tag(v___x_1339_, 5);
lean_ctor_set(v___x_1339_, 1, v_x_1333_);
lean_ctor_set(v___x_1339_, 0, v_x_1334_);
v___x_1342_ = v___x_1339_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v_x_1334_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v_x_1333_);
v___x_1342_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1343_ = lean_unsigned_to_nat(0u);
v___x_1344_ = l_Lean_Syntax_instReprPreresolved_repr(v_head_1336_, v___x_1343_);
v___x_1345_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1342_);
lean_ctor_set(v___x_1345_, 1, v___x_1344_);
v___x_1346_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4_spec__6(v_x_1333_, v___x_1345_, v_tail_1337_);
return v___x_1346_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2(lean_object* v_x_1349_, lean_object* v_x_1350_){
_start:
{
if (lean_obj_tag(v_x_1349_) == 0)
{
lean_object* v___x_1351_; 
lean_dec(v_x_1350_);
v___x_1351_ = lean_box(0);
return v___x_1351_;
}
else
{
lean_object* v_tail_1352_; 
v_tail_1352_ = lean_ctor_get(v_x_1349_, 1);
if (lean_obj_tag(v_tail_1352_) == 0)
{
lean_object* v_head_1353_; lean_object* v___x_1354_; 
lean_dec(v_x_1350_);
v_head_1353_ = lean_ctor_get(v_x_1349_, 0);
lean_inc(v_head_1353_);
lean_dec_ref_known(v_x_1349_, 2);
v___x_1354_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(v_head_1353_);
return v___x_1354_;
}
else
{
lean_object* v_head_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
lean_inc_ref(v_tail_1352_);
v_head_1355_ = lean_ctor_get(v_x_1349_, 0);
lean_inc(v_head_1355_);
lean_dec_ref_known(v_x_1349_, 2);
v___x_1356_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(v_head_1355_);
v___x_1357_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4(v_x_1350_, v___x_1356_, v_tail_1352_);
return v___x_1357_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(lean_object* v_a_1358_){
_start:
{
if (lean_obj_tag(v_a_1358_) == 0)
{
lean_object* v___x_1359_; 
v___x_1359_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1));
return v___x_1359_;
}
else
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; lean_object* v___x_1369_; 
v___x_1360_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1361_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2(v_a_1358_, v___x_1360_);
v___x_1362_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8);
v___x_1363_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9));
v___x_1364_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
lean_ctor_set(v___x_1364_, 1, v___x_1361_);
v___x_1365_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1366_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1366_, 0, v___x_1364_);
lean_ctor_set(v___x_1366_, 1, v___x_1365_);
v___x_1367_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1367_, 0, v___x_1362_);
lean_ctor_set(v___x_1367_, 1, v___x_1366_);
v___x_1368_ = 0;
v___x_1369_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1369_, 0, v___x_1367_);
lean_ctor_set_uint8(v___x_1369_, sizeof(void*)*1, v___x_1368_);
return v___x_1369_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1379_, lean_object* v_x_1380_, lean_object* v_x_1381_){
_start:
{
if (lean_obj_tag(v_x_1381_) == 0)
{
lean_dec(v_x_1379_);
return v_x_1380_;
}
else
{
lean_object* v_head_1382_; lean_object* v_tail_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1394_; 
v_head_1382_ = lean_ctor_get(v_x_1381_, 0);
v_tail_1383_ = lean_ctor_get(v_x_1381_, 1);
v_isSharedCheck_1394_ = !lean_is_exclusive(v_x_1381_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1385_ = v_x_1381_;
v_isShared_1386_ = v_isSharedCheck_1394_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_tail_1383_);
lean_inc(v_head_1382_);
lean_dec(v_x_1381_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1394_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
lean_object* v___x_1388_; 
lean_inc(v_x_1379_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set_tag(v___x_1385_, 5);
lean_ctor_set(v___x_1385_, 1, v_x_1379_);
lean_ctor_set(v___x_1385_, 0, v_x_1380_);
v___x_1388_ = v___x_1385_;
goto v_reusejp_1387_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_x_1380_);
lean_ctor_set(v_reuseFailAlloc_1393_, 1, v_x_1379_);
v___x_1388_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1387_;
}
v_reusejp_1387_:
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1389_ = lean_unsigned_to_nat(0u);
v___x_1390_ = l_Lean_Syntax_instRepr_repr(v_head_1382_, v___x_1389_);
v___x_1391_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1388_);
lean_ctor_set(v___x_1391_, 1, v___x_1390_);
v_x_1380_ = v___x_1391_;
v_x_1381_ = v_tail_1383_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1(lean_object* v_x_1395_, lean_object* v_x_1396_, lean_object* v_x_1397_){
_start:
{
if (lean_obj_tag(v_x_1397_) == 0)
{
lean_dec(v_x_1395_);
return v_x_1396_;
}
else
{
lean_object* v_head_1398_; lean_object* v_tail_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1410_; 
v_head_1398_ = lean_ctor_get(v_x_1397_, 0);
v_tail_1399_ = lean_ctor_get(v_x_1397_, 1);
v_isSharedCheck_1410_ = !lean_is_exclusive(v_x_1397_);
if (v_isSharedCheck_1410_ == 0)
{
v___x_1401_ = v_x_1397_;
v_isShared_1402_ = v_isSharedCheck_1410_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_tail_1399_);
lean_inc(v_head_1398_);
lean_dec(v_x_1397_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1410_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1404_; 
lean_inc(v_x_1395_);
if (v_isShared_1402_ == 0)
{
lean_ctor_set_tag(v___x_1401_, 5);
lean_ctor_set(v___x_1401_, 1, v_x_1395_);
lean_ctor_set(v___x_1401_, 0, v_x_1396_);
v___x_1404_ = v___x_1401_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v_x_1396_);
lean_ctor_set(v_reuseFailAlloc_1409_, 1, v_x_1395_);
v___x_1404_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1405_ = lean_unsigned_to_nat(0u);
v___x_1406_ = l_Lean_Syntax_instRepr_repr(v_head_1398_, v___x_1405_);
v___x_1407_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1404_);
lean_ctor_set(v___x_1407_, 1, v___x_1406_);
v___x_1408_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1_spec__3(v_x_1395_, v___x_1407_, v_tail_1399_);
return v___x_1408_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0(lean_object* v_x_1411_, lean_object* v_x_1412_){
_start:
{
if (lean_obj_tag(v_x_1411_) == 0)
{
lean_object* v___x_1413_; 
lean_dec(v_x_1412_);
v___x_1413_ = lean_box(0);
return v___x_1413_;
}
else
{
lean_object* v_tail_1414_; 
v_tail_1414_ = lean_ctor_get(v_x_1411_, 1);
if (lean_obj_tag(v_tail_1414_) == 0)
{
lean_object* v_head_1415_; lean_object* v___x_1416_; 
lean_dec(v_x_1412_);
v_head_1415_ = lean_ctor_get(v_x_1411_, 0);
lean_inc(v_head_1415_);
lean_dec_ref_known(v_x_1411_, 2);
v___x_1416_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(v_head_1415_);
return v___x_1416_;
}
else
{
lean_object* v_head_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
lean_inc_ref(v_tail_1414_);
v_head_1417_ = lean_ctor_get(v_x_1411_, 0);
lean_inc(v_head_1417_);
lean_dec_ref_known(v_x_1411_, 2);
v___x_1418_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(v_head_1417_);
v___x_1419_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1(v_x_1412_, v___x_1418_, v_tail_1414_);
return v___x_1419_;
}
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__0));
v___x_1422_ = lean_string_length(v___x_1421_);
return v___x_1422_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1423_ = lean_obj_once(&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1, &l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1_once, _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1);
v___x_1424_ = lean_nat_to_int(v___x_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0(lean_object* v_xs_1430_){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v___x_1431_ = lean_array_get_size(v_xs_1430_);
v___x_1432_ = lean_unsigned_to_nat(0u);
v___x_1433_ = lean_nat_dec_eq(v___x_1431_, v___x_1432_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1434_ = lean_array_to_list(v_xs_1430_);
v___x_1435_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1436_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0(v___x_1434_, v___x_1435_);
v___x_1437_ = lean_obj_once(&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2, &l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2_once, _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2);
v___x_1438_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__3));
v___x_1439_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1438_);
lean_ctor_set(v___x_1439_, 1, v___x_1436_);
v___x_1440_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1441_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1441_, 0, v___x_1439_);
lean_ctor_set(v___x_1441_, 1, v___x_1440_);
v___x_1442_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1437_);
lean_ctor_set(v___x_1442_, 1, v___x_1441_);
v___x_1443_ = l_Std_Format_fill(v___x_1442_);
return v___x_1443_;
}
else
{
lean_object* v___x_1444_; 
lean_dec_ref(v_xs_1430_);
v___x_1444_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__5));
return v___x_1444_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instRepr_repr(lean_object* v_x_1458_, lean_object* v_prec_1459_){
_start:
{
lean_object* v___y_1461_; 
switch(lean_obj_tag(v_x_1458_))
{
case 0:
{
lean_object* v___x_1467_; uint8_t v___x_1468_; 
v___x_1467_ = lean_unsigned_to_nat(1024u);
v___x_1468_ = lean_nat_dec_le(v___x_1467_, v_prec_1459_);
if (v___x_1468_ == 0)
{
lean_object* v___x_1469_; 
v___x_1469_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1461_ = v___x_1469_;
goto v___jp_1460_;
}
else
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1461_ = v___x_1470_;
goto v___jp_1460_;
}
}
case 1:
{
lean_object* v_info_1471_; lean_object* v_kind_1472_; lean_object* v_args_1473_; lean_object* v___y_1475_; lean_object* v___x_1491_; uint8_t v___x_1492_; 
v_info_1471_ = lean_ctor_get(v_x_1458_, 0);
lean_inc(v_info_1471_);
v_kind_1472_ = lean_ctor_get(v_x_1458_, 1);
lean_inc(v_kind_1472_);
v_args_1473_ = lean_ctor_get(v_x_1458_, 2);
lean_inc_ref(v_args_1473_);
lean_dec_ref_known(v_x_1458_, 3);
v___x_1491_ = lean_unsigned_to_nat(1024u);
v___x_1492_ = lean_nat_dec_le(v___x_1491_, v_prec_1459_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1493_; 
v___x_1493_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1475_ = v___x_1493_;
goto v___jp_1474_;
}
else
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1475_ = v___x_1494_;
goto v___jp_1474_;
}
v___jp_1474_:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; uint8_t v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1476_ = lean_box(1);
v___x_1477_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__4));
v___x_1478_ = lean_unsigned_to_nat(1024u);
v___x_1479_ = l_instReprSourceInfo_repr(v_info_1471_, v___x_1478_);
v___x_1480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1477_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
v___x_1481_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1480_);
lean_ctor_set(v___x_1481_, 1, v___x_1476_);
v___x_1482_ = l_Lean_Name_reprPrec(v_kind_1472_, v___x_1478_);
v___x_1483_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1481_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v___x_1484_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
lean_ctor_set(v___x_1484_, 1, v___x_1476_);
v___x_1485_ = l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0(v_args_1473_);
v___x_1486_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1486_, 0, v___x_1484_);
lean_ctor_set(v___x_1486_, 1, v___x_1485_);
lean_inc(v___y_1475_);
v___x_1487_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___y_1475_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
v___x_1488_ = 0;
v___x_1489_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1489_, 0, v___x_1487_);
lean_ctor_set_uint8(v___x_1489_, sizeof(void*)*1, v___x_1488_);
v___x_1490_ = l_Repr_addAppParen(v___x_1489_, v_prec_1459_);
return v___x_1490_;
}
}
case 2:
{
lean_object* v_info_1495_; lean_object* v_val_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1521_; 
v_info_1495_ = lean_ctor_get(v_x_1458_, 0);
v_val_1496_ = lean_ctor_get(v_x_1458_, 1);
v_isSharedCheck_1521_ = !lean_is_exclusive(v_x_1458_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1498_ = v_x_1458_;
v_isShared_1499_ = v_isSharedCheck_1521_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_val_1496_);
lean_inc(v_info_1495_);
lean_dec(v_x_1458_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1521_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___y_1501_; lean_object* v___x_1517_; uint8_t v___x_1518_; 
v___x_1517_ = lean_unsigned_to_nat(1024u);
v___x_1518_ = lean_nat_dec_le(v___x_1517_, v_prec_1459_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; 
v___x_1519_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1501_ = v___x_1519_;
goto v___jp_1500_;
}
else
{
lean_object* v___x_1520_; 
v___x_1520_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1501_ = v___x_1520_;
goto v___jp_1500_;
}
v___jp_1500_:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1507_; 
v___x_1502_ = lean_box(1);
v___x_1503_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__7));
v___x_1504_ = lean_unsigned_to_nat(1024u);
v___x_1505_ = l_instReprSourceInfo_repr(v_info_1495_, v___x_1504_);
if (v_isShared_1499_ == 0)
{
lean_ctor_set_tag(v___x_1498_, 5);
lean_ctor_set(v___x_1498_, 1, v___x_1505_);
lean_ctor_set(v___x_1498_, 0, v___x_1503_);
v___x_1507_ = v___x_1498_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v___x_1505_);
v___x_1507_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; uint8_t v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1508_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1507_);
lean_ctor_set(v___x_1508_, 1, v___x_1502_);
v___x_1509_ = l_String_quote(v_val_1496_);
v___x_1510_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1509_);
v___x_1511_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1508_);
lean_ctor_set(v___x_1511_, 1, v___x_1510_);
lean_inc(v___y_1501_);
v___x_1512_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1512_, 0, v___y_1501_);
lean_ctor_set(v___x_1512_, 1, v___x_1511_);
v___x_1513_ = 0;
v___x_1514_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1514_, 0, v___x_1512_);
lean_ctor_set_uint8(v___x_1514_, sizeof(void*)*1, v___x_1513_);
v___x_1515_ = l_Repr_addAppParen(v___x_1514_, v_prec_1459_);
return v___x_1515_;
}
}
}
}
default: 
{
lean_object* v_info_1522_; lean_object* v_rawVal_1523_; lean_object* v_val_1524_; lean_object* v_preresolved_1525_; lean_object* v___y_1527_; lean_object* v___x_1550_; uint8_t v___x_1551_; 
v_info_1522_ = lean_ctor_get(v_x_1458_, 0);
lean_inc(v_info_1522_);
v_rawVal_1523_ = lean_ctor_get(v_x_1458_, 1);
lean_inc_ref(v_rawVal_1523_);
v_val_1524_ = lean_ctor_get(v_x_1458_, 2);
lean_inc(v_val_1524_);
v_preresolved_1525_ = lean_ctor_get(v_x_1458_, 3);
lean_inc(v_preresolved_1525_);
lean_dec_ref_known(v_x_1458_, 4);
v___x_1550_ = lean_unsigned_to_nat(1024u);
v___x_1551_ = lean_nat_dec_le(v___x_1550_, v_prec_1459_);
if (v___x_1551_ == 0)
{
lean_object* v___x_1552_; 
v___x_1552_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1527_ = v___x_1552_;
goto v___jp_1526_;
}
else
{
lean_object* v___x_1553_; 
v___x_1553_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1527_ = v___x_1553_;
goto v___jp_1526_;
}
v___jp_1526_:
{
lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; uint8_t v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1528_ = lean_box(1);
v___x_1529_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__10));
v___x_1530_ = lean_unsigned_to_nat(1024u);
v___x_1531_ = l_instReprSourceInfo_repr(v_info_1522_, v___x_1530_);
v___x_1532_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1529_);
lean_ctor_set(v___x_1532_, 1, v___x_1531_);
v___x_1533_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v___x_1528_);
v___x_1534_ = lean_substring_tostring(v_rawVal_1523_);
v___x_1535_ = l_String_quote(v___x_1534_);
v___x_1536_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__11));
v___x_1537_ = lean_string_append(v___x_1535_, v___x_1536_);
v___x_1538_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
v___x_1539_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1533_);
lean_ctor_set(v___x_1539_, 1, v___x_1538_);
v___x_1540_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1539_);
lean_ctor_set(v___x_1540_, 1, v___x_1528_);
v___x_1541_ = l_Lean_Name_reprPrec(v_val_1524_, v___x_1530_);
v___x_1542_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1542_, 0, v___x_1540_);
lean_ctor_set(v___x_1542_, 1, v___x_1541_);
v___x_1543_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1542_);
lean_ctor_set(v___x_1543_, 1, v___x_1528_);
v___x_1544_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(v_preresolved_1525_);
v___x_1545_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1543_);
lean_ctor_set(v___x_1545_, 1, v___x_1544_);
lean_inc(v___y_1527_);
v___x_1546_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1546_, 0, v___y_1527_);
lean_ctor_set(v___x_1546_, 1, v___x_1545_);
v___x_1547_ = 0;
v___x_1548_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1548_, 0, v___x_1546_);
lean_ctor_set_uint8(v___x_1548_, sizeof(void*)*1, v___x_1547_);
v___x_1549_ = l_Repr_addAppParen(v___x_1548_, v_prec_1459_);
return v___x_1549_;
}
}
}
v___jp_1460_:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1462_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__1));
lean_inc(v___y_1461_);
v___x_1463_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___y_1461_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
v___x_1464_ = 0;
v___x_1465_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1465_, 0, v___x_1463_);
lean_ctor_set_uint8(v___x_1465_, sizeof(void*)*1, v___x_1464_);
v___x_1466_ = l_Repr_addAppParen(v___x_1465_, v_prec_1459_);
return v___x_1466_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(lean_object* v___y_1554_){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = lean_unsigned_to_nat(0u);
v___x_1556_ = l_Lean_Syntax_instRepr_repr(v___y_1554_, v___x_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instRepr_repr___boxed(lean_object* v_x_1557_, lean_object* v_prec_1558_){
_start:
{
lean_object* v_res_1559_; 
v_res_1559_ = l_Lean_Syntax_instRepr_repr(v_x_1557_, v_prec_1558_);
lean_dec(v_prec_1558_);
return v_res_1559_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1(lean_object* v_a_1560_, lean_object* v_n_1561_){
_start:
{
lean_object* v___x_1562_; 
v___x_1562_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(v_a_1560_);
return v___x_1562_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___boxed(lean_object* v_a_1563_, lean_object* v_n_1564_){
_start:
{
lean_object* v_res_1565_; 
v_res_1565_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1(v_a_1563_, v_n_1564_);
lean_dec(v_n_1564_);
return v_res_1565_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
v___x_1581_ = lean_unsigned_to_nat(7u);
v___x_1582_ = lean_nat_to_int(v___x_1581_);
return v___x_1582_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1584_; lean_object* v___x_1585_; 
v___x_1584_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__0));
v___x_1585_ = lean_string_length(v___x_1584_);
return v___x_1585_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1586_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9);
v___x_1587_ = lean_nat_to_int(v___x_1586_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg(lean_object* v_x_1592_){
_start:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; uint8_t v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1593_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__6));
v___x_1594_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_1595_ = lean_unsigned_to_nat(0u);
v___x_1596_ = l_Lean_Syntax_instRepr_repr(v_x_1592_, v___x_1595_);
v___x_1597_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1594_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = 0;
v___x_1599_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1599_, 0, v___x_1597_);
lean_ctor_set_uint8(v___x_1599_, sizeof(void*)*1, v___x_1598_);
v___x_1600_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1600_, 0, v___x_1593_);
lean_ctor_set(v___x_1600_, 1, v___x_1599_);
v___x_1601_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_1602_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_1603_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1602_);
lean_ctor_set(v___x_1603_, 1, v___x_1600_);
v___x_1604_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_1605_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1603_);
lean_ctor_set(v___x_1605_, 1, v___x_1604_);
v___x_1606_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1601_);
lean_ctor_set(v___x_1606_, 1, v___x_1605_);
v___x_1607_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1607_, 0, v___x_1606_);
lean_ctor_set_uint8(v___x_1607_, sizeof(void*)*1, v___x_1598_);
return v___x_1607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr(lean_object* v_ks_1608_, lean_object* v_x_1609_, lean_object* v_prec_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_x_1609_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr___boxed(lean_object* v_ks_1612_, lean_object* v_x_1613_, lean_object* v_prec_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l_Lean_Syntax_instReprTSyntax_repr(v_ks_1612_, v_x_1613_, v_prec_1614_);
lean_dec(v_prec_1614_);
lean_dec(v_ks_1612_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax(lean_object* v_ks_1616_){
_start:
{
lean_object* v___x_1617_; 
v___x_1617_ = lean_alloc_closure((void*)(l_Lean_Syntax_instReprTSyntax_repr___boxed), 3, 1);
lean_closure_set(v___x_1617_, 0, v_ks_1616_);
return v___x_1617_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0(lean_object* v_stx_1618_){
_start:
{
lean_inc(v_stx_1618_);
return v_stx_1618_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0___boxed(lean_object* v_stx_1619_){
_start:
{
lean_object* v_res_1620_; 
v_res_1620_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0(v_stx_1619_);
lean_dec(v_stx_1619_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg(){
_start:
{
lean_object* v___f_1623_; 
v___f_1623_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1623_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___boxed(lean_object* v___dummy_1624_){
_start:
{
lean_object* v_res_1625_; 
v_res_1625_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg();
return v_res_1625_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil(lean_object* v_k_1626_, lean_object* v_ks_1627_){
_start:
{
lean_object* v___f_1628_; 
v___f_1628_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1628_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___boxed(lean_object* v_k_1629_, lean_object* v_ks_1630_){
_start:
{
lean_object* v_res_1631_; 
v_res_1631_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil(v_k_1629_, v_ks_1630_);
lean_dec(v_ks_1630_);
lean_dec(v_k_1629_);
return v_res_1631_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg(){
_start:
{
lean_object* v___f_1633_; 
v___f_1633_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg___boxed(lean_object* v___dummy_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg();
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind(lean_object* v_ks_1636_, lean_object* v_k_x27_1637_){
_start:
{
lean_object* v___f_1638_; 
v___f_1638_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___boxed(lean_object* v_ks_1639_, lean_object* v_k_x27_1640_){
_start:
{
lean_object* v_res_1641_; 
v_res_1641_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKind(v_ks_1639_, v_k_x27_1640_);
lean_dec(v_k_x27_1640_);
lean_dec(v_ks_1639_);
return v_res_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeIdentTerm___lam__0(lean_object* v_s_1642_){
_start:
{
lean_inc(v_s_1642_);
return v_s_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeIdentTerm___lam__0___boxed(lean_object* v_s_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l_Lean_TSyntax_instCoeIdentTerm___lam__0(v_s_1643_);
lean_dec(v_s_1643_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeDepTermMkIdentIdent(lean_object* v_info_1647_, lean_object* v_ss_1648_, lean_object* v_n_1649_, lean_object* v_res_1650_){
_start:
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1651_, 0, v_info_1647_);
lean_ctor_set(v___x_1651_, 1, v_ss_1648_);
lean_ctor_set(v___x_1651_, 2, v_n_1649_);
lean_ctor_set(v___x_1651_, 3, v_res_1650_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg(){
_start:
{
lean_object* v___f_1662_; 
v___f_1662_ = ((lean_object*)(l_Lean_TSyntax_instCoeIdentTerm___closed__0));
return v___f_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg___boxed(lean_object* v___dummy_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg();
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax(lean_object* v_k_1665_){
_start:
{
lean_object* v___f_1666_; 
v___f_1666_ = ((lean_object*)(l_Lean_TSyntax_instCoeIdentTerm___closed__0));
return v___f_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___boxed(lean_object* v_k_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l_Lean_TSyntax_Compat_instCoeTailSyntax(v_k_1667_);
lean_dec(v_k_1667_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSyntaxArray(lean_object* v_k_1669_){
_start:
{
lean_object* v___x_1670_; 
v___x_1670_ = lean_alloc_closure((void*)(l_Lean_TSyntaxArray_mkImpl___boxed), 2, 1);
lean_closure_set(v___x_1670_, 0, v_k_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(lean_object* v_x_1671_, lean_object* v_x_1672_){
_start:
{
if (lean_obj_tag(v_x_1671_) == 0)
{
if (lean_obj_tag(v_x_1672_) == 0)
{
uint8_t v___x_1673_; 
v___x_1673_ = 1;
return v___x_1673_;
}
else
{
uint8_t v___x_1674_; 
v___x_1674_ = 0;
return v___x_1674_;
}
}
else
{
if (lean_obj_tag(v_x_1672_) == 0)
{
uint8_t v___x_1675_; 
v___x_1675_ = 0;
return v___x_1675_;
}
else
{
lean_object* v_head_1676_; lean_object* v_tail_1677_; lean_object* v_head_1678_; lean_object* v_tail_1679_; uint8_t v___x_1680_; 
v_head_1676_ = lean_ctor_get(v_x_1671_, 0);
v_tail_1677_ = lean_ctor_get(v_x_1671_, 1);
v_head_1678_ = lean_ctor_get(v_x_1672_, 0);
v_tail_1679_ = lean_ctor_get(v_x_1672_, 1);
v___x_1680_ = lean_string_dec_eq(v_head_1676_, v_head_1678_);
if (v___x_1680_ == 0)
{
return v___x_1680_;
}
else
{
v_x_1671_ = v_tail_1677_;
v_x_1672_ = v_tail_1679_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0___boxed(lean_object* v_x_1682_, lean_object* v_x_1683_){
_start:
{
uint8_t v_res_1684_; lean_object* v_r_1685_; 
v_res_1684_ = l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(v_x_1682_, v_x_1683_);
lean_dec(v_x_1683_);
lean_dec(v_x_1682_);
v_r_1685_ = lean_box(v_res_1684_);
return v_r_1685_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_instBEqPreresolved_beq(lean_object* v_x_1686_, lean_object* v_x_1687_){
_start:
{
if (lean_obj_tag(v_x_1686_) == 0)
{
if (lean_obj_tag(v_x_1687_) == 0)
{
lean_object* v_ns_1688_; lean_object* v_ns_1689_; uint8_t v___x_1690_; 
v_ns_1688_ = lean_ctor_get(v_x_1686_, 0);
v_ns_1689_ = lean_ctor_get(v_x_1687_, 0);
v___x_1690_ = lean_name_eq(v_ns_1688_, v_ns_1689_);
return v___x_1690_;
}
else
{
uint8_t v___x_1691_; 
v___x_1691_ = 0;
return v___x_1691_;
}
}
else
{
if (lean_obj_tag(v_x_1687_) == 0)
{
uint8_t v___x_1692_; 
v___x_1692_ = 0;
return v___x_1692_;
}
else
{
lean_object* v_n_1693_; lean_object* v_fields_1694_; lean_object* v_n_1695_; lean_object* v_fields_1696_; uint8_t v___x_1697_; 
v_n_1693_ = lean_ctor_get(v_x_1686_, 0);
v_fields_1694_ = lean_ctor_get(v_x_1686_, 1);
v_n_1695_ = lean_ctor_get(v_x_1687_, 0);
v_fields_1696_ = lean_ctor_get(v_x_1687_, 1);
v___x_1697_ = lean_name_eq(v_n_1693_, v_n_1695_);
if (v___x_1697_ == 0)
{
return v___x_1697_;
}
else
{
uint8_t v___x_1698_; 
v___x_1698_ = l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(v_fields_1694_, v_fields_1696_);
return v___x_1698_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqPreresolved_beq___boxed(lean_object* v_x_1699_, lean_object* v_x_1700_){
_start:
{
uint8_t v_res_1701_; lean_object* v_r_1702_; 
v_res_1701_ = l_Lean_Syntax_instBEqPreresolved_beq(v_x_1699_, v_x_1700_);
lean_dec_ref(v_x_1700_);
lean_dec_ref(v_x_1699_);
v_r_1702_ = lean_box(v_res_1701_);
return v_r_1702_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_structEq_spec__1(lean_object* v_x_1705_, lean_object* v_x_1706_){
_start:
{
if (lean_obj_tag(v_x_1705_) == 0)
{
if (lean_obj_tag(v_x_1706_) == 0)
{
uint8_t v___x_1707_; 
v___x_1707_ = 1;
return v___x_1707_;
}
else
{
uint8_t v___x_1708_; 
v___x_1708_ = 0;
return v___x_1708_;
}
}
else
{
if (lean_obj_tag(v_x_1706_) == 0)
{
uint8_t v___x_1709_; 
v___x_1709_ = 0;
return v___x_1709_;
}
else
{
lean_object* v_head_1710_; lean_object* v_tail_1711_; lean_object* v_head_1712_; lean_object* v_tail_1713_; uint8_t v___x_1714_; 
v_head_1710_ = lean_ctor_get(v_x_1705_, 0);
v_tail_1711_ = lean_ctor_get(v_x_1705_, 1);
v_head_1712_ = lean_ctor_get(v_x_1706_, 0);
v_tail_1713_ = lean_ctor_get(v_x_1706_, 1);
v___x_1714_ = l_Lean_Syntax_instBEqPreresolved_beq(v_head_1710_, v_head_1712_);
if (v___x_1714_ == 0)
{
return v___x_1714_;
}
else
{
v_x_1705_ = v_tail_1711_;
v_x_1706_ = v_tail_1713_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_structEq_spec__1___boxed(lean_object* v_x_1716_, lean_object* v_x_1717_){
_start:
{
uint8_t v_res_1718_; lean_object* v_r_1719_; 
v_res_1718_ = l_List_beq___at___00Lean_Syntax_structEq_spec__1(v_x_1716_, v_x_1717_);
lean_dec(v_x_1717_);
lean_dec(v_x_1716_);
v_r_1719_ = lean_box(v_res_1718_);
return v_r_1719_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structEq(lean_object* v_x_1720_, lean_object* v_x_1721_){
_start:
{
switch(lean_obj_tag(v_x_1720_))
{
case 0:
{
if (lean_obj_tag(v_x_1721_) == 0)
{
uint8_t v___x_1722_; 
v___x_1722_ = 1;
return v___x_1722_;
}
else
{
uint8_t v___x_1723_; 
v___x_1723_ = 0;
return v___x_1723_;
}
}
case 1:
{
if (lean_obj_tag(v_x_1721_) == 1)
{
lean_object* v_kind_1724_; lean_object* v_args_1725_; lean_object* v_kind_1726_; lean_object* v_args_1727_; uint8_t v___x_1728_; 
v_kind_1724_ = lean_ctor_get(v_x_1720_, 1);
v_args_1725_ = lean_ctor_get(v_x_1720_, 2);
v_kind_1726_ = lean_ctor_get(v_x_1721_, 1);
v_args_1727_ = lean_ctor_get(v_x_1721_, 2);
v___x_1728_ = lean_name_eq(v_kind_1724_, v_kind_1726_);
if (v___x_1728_ == 0)
{
return v___x_1728_;
}
else
{
lean_object* v___x_1729_; lean_object* v___x_1730_; uint8_t v___x_1731_; 
v___x_1729_ = lean_array_get_size(v_args_1725_);
v___x_1730_ = lean_array_get_size(v_args_1727_);
v___x_1731_ = lean_nat_dec_eq(v___x_1729_, v___x_1730_);
if (v___x_1731_ == 0)
{
return v___x_1731_;
}
else
{
uint8_t v___x_1732_; 
v___x_1732_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_args_1725_, v_args_1727_, v___x_1729_);
return v___x_1732_;
}
}
}
else
{
uint8_t v___x_1733_; 
v___x_1733_ = 0;
return v___x_1733_;
}
}
case 2:
{
if (lean_obj_tag(v_x_1721_) == 2)
{
lean_object* v_val_1734_; lean_object* v_val_1735_; uint8_t v___x_1736_; 
v_val_1734_ = lean_ctor_get(v_x_1720_, 1);
v_val_1735_ = lean_ctor_get(v_x_1721_, 1);
v___x_1736_ = lean_string_dec_eq(v_val_1734_, v_val_1735_);
return v___x_1736_;
}
else
{
uint8_t v___x_1737_; 
v___x_1737_ = 0;
return v___x_1737_;
}
}
default: 
{
if (lean_obj_tag(v_x_1721_) == 3)
{
lean_object* v_rawVal_1738_; lean_object* v_val_1739_; lean_object* v_preresolved_1740_; lean_object* v_rawVal_1741_; lean_object* v_val_1742_; lean_object* v_preresolved_1743_; uint8_t v___x_1744_; 
v_rawVal_1738_ = lean_ctor_get(v_x_1720_, 1);
v_val_1739_ = lean_ctor_get(v_x_1720_, 2);
v_preresolved_1740_ = lean_ctor_get(v_x_1720_, 3);
v_rawVal_1741_ = lean_ctor_get(v_x_1721_, 1);
v_val_1742_ = lean_ctor_get(v_x_1721_, 2);
v_preresolved_1743_ = lean_ctor_get(v_x_1721_, 3);
lean_inc_ref(v_rawVal_1741_);
lean_inc_ref(v_rawVal_1738_);
v___x_1744_ = lean_substring_beq(v_rawVal_1738_, v_rawVal_1741_);
if (v___x_1744_ == 0)
{
return v___x_1744_;
}
else
{
uint8_t v___x_1745_; 
v___x_1745_ = lean_name_eq(v_val_1739_, v_val_1742_);
if (v___x_1745_ == 0)
{
return v___x_1745_;
}
else
{
uint8_t v___x_1746_; 
v___x_1746_ = l_List_beq___at___00Lean_Syntax_structEq_spec__1(v_preresolved_1740_, v_preresolved_1743_);
return v___x_1746_;
}
}
}
else
{
uint8_t v___x_1747_; 
v___x_1747_ = 0;
return v___x_1747_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(lean_object* v_xs_1748_, lean_object* v_ys_1749_, lean_object* v_x_1750_){
_start:
{
lean_object* v_zero_1751_; uint8_t v_isZero_1752_; 
v_zero_1751_ = lean_unsigned_to_nat(0u);
v_isZero_1752_ = lean_nat_dec_eq(v_x_1750_, v_zero_1751_);
if (v_isZero_1752_ == 1)
{
lean_dec(v_x_1750_);
return v_isZero_1752_;
}
else
{
lean_object* v_one_1753_; lean_object* v_n_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; uint8_t v___x_1757_; 
v_one_1753_ = lean_unsigned_to_nat(1u);
v_n_1754_ = lean_nat_sub(v_x_1750_, v_one_1753_);
lean_dec(v_x_1750_);
v___x_1755_ = lean_array_fget_borrowed(v_xs_1748_, v_n_1754_);
v___x_1756_ = lean_array_fget_borrowed(v_ys_1749_, v_n_1754_);
v___x_1757_ = l_Lean_Syntax_structEq(v___x_1755_, v___x_1756_);
if (v___x_1757_ == 0)
{
lean_dec(v_n_1754_);
return v___x_1757_;
}
else
{
v_x_1750_ = v_n_1754_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg___boxed(lean_object* v_xs_1759_, lean_object* v_ys_1760_, lean_object* v_x_1761_){
_start:
{
uint8_t v_res_1762_; lean_object* v_r_1763_; 
v_res_1762_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_xs_1759_, v_ys_1760_, v_x_1761_);
lean_dec_ref(v_ys_1760_);
lean_dec_ref(v_xs_1759_);
v_r_1763_ = lean_box(v_res_1762_);
return v_r_1763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structEq___boxed(lean_object* v_x_1764_, lean_object* v_x_1765_){
_start:
{
uint8_t v_res_1766_; lean_object* v_r_1767_; 
v_res_1766_ = l_Lean_Syntax_structEq(v_x_1764_, v_x_1765_);
lean_dec(v_x_1765_);
lean_dec(v_x_1764_);
v_r_1767_ = lean_box(v_res_1766_);
return v_r_1767_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0(lean_object* v_xs_1768_, lean_object* v_ys_1769_, lean_object* v_hsz_1770_, lean_object* v_x_1771_, lean_object* v_x_1772_){
_start:
{
uint8_t v___x_1773_; 
v___x_1773_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_xs_1768_, v_ys_1769_, v_x_1771_);
return v___x_1773_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___boxed(lean_object* v_xs_1774_, lean_object* v_ys_1775_, lean_object* v_hsz_1776_, lean_object* v_x_1777_, lean_object* v_x_1778_){
_start:
{
uint8_t v_res_1779_; lean_object* v_r_1780_; 
v_res_1779_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0(v_xs_1774_, v_ys_1775_, v_hsz_1776_, v_x_1777_, v_x_1778_);
lean_dec_ref(v_ys_1775_);
lean_dec_ref(v_xs_1774_);
v_r_1780_ = lean_box(v_res_1779_);
return v_r_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___redArg(){
_start:
{
lean_object* v___f_1785_; 
v___f_1785_ = ((lean_object*)(l_Lean_Syntax_instBEqTSyntax___redArg___closed__0));
return v___f_1785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___redArg___boxed(lean_object* v___dummy_1786_){
_start:
{
lean_object* v_res_1787_; 
v_res_1787_ = l_Lean_Syntax_instBEqTSyntax___redArg();
return v_res_1787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax(lean_object* v_k_1788_){
_start:
{
lean_object* v___f_1789_; 
v___f_1789_ = ((lean_object*)(l_Lean_Syntax_instBEqTSyntax___redArg___closed__0));
return v___f_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___boxed(lean_object* v_k_1790_){
_start:
{
lean_object* v_res_1791_; 
v_res_1791_ = l_Lean_Syntax_instBEqTSyntax(v_k_1790_);
lean_dec(v_k_1790_);
return v_res_1791_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(lean_object* v_as_1792_, lean_object* v_i_1793_){
_start:
{
lean_object* v_zero_1794_; uint8_t v_isZero_1795_; 
v_zero_1794_ = lean_unsigned_to_nat(0u);
v_isZero_1795_ = lean_nat_dec_eq(v_i_1793_, v_zero_1794_);
if (v_isZero_1795_ == 1)
{
lean_object* v___x_1796_; 
lean_dec(v_i_1793_);
v___x_1796_ = lean_box(0);
return v___x_1796_;
}
else
{
lean_object* v_one_1797_; lean_object* v_n_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
v_one_1797_ = lean_unsigned_to_nat(1u);
v_n_1798_ = lean_nat_sub(v_i_1793_, v_one_1797_);
lean_dec(v_i_1793_);
v___x_1799_ = lean_array_fget_borrowed(v_as_1792_, v_n_1798_);
v___x_1800_ = l_Lean_Syntax_getTailInfo_x3f(v___x_1799_);
if (lean_obj_tag(v___x_1800_) == 0)
{
v_i_1793_ = v_n_1798_;
goto _start;
}
else
{
lean_dec(v_n_1798_);
return v___x_1800_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f(lean_object* v_x_1802_){
_start:
{
switch(lean_obj_tag(v_x_1802_))
{
case 0:
{
lean_object* v___x_1803_; 
v___x_1803_ = lean_box(0);
return v___x_1803_;
}
case 1:
{
lean_object* v_info_1804_; 
v_info_1804_ = lean_ctor_get(v_x_1802_, 0);
if (lean_obj_tag(v_info_1804_) == 2)
{
lean_object* v_args_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; 
v_args_1805_ = lean_ctor_get(v_x_1802_, 2);
v___x_1806_ = lean_array_get_size(v_args_1805_);
v___x_1807_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_args_1805_, v___x_1806_);
return v___x_1807_;
}
else
{
lean_object* v___x_1808_; 
lean_inc(v_info_1804_);
v___x_1808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1808_, 0, v_info_1804_);
return v___x_1808_;
}
}
default: 
{
lean_object* v_info_1809_; lean_object* v___x_1810_; 
v_info_1809_ = lean_ctor_get(v_x_1802_, 0);
lean_inc(v_info_1809_);
v___x_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1810_, 0, v_info_1809_);
return v___x_1810_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f___boxed(lean_object* v_x_1811_){
_start:
{
lean_object* v_res_1812_; 
v_res_1812_ = l_Lean_Syntax_getTailInfo_x3f(v_x_1811_);
lean_dec(v_x_1811_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg___boxed(lean_object* v_as_1813_, lean_object* v_i_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_as_1813_, v_i_1814_);
lean_dec_ref(v_as_1813_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(lean_object* v_as_1816_, lean_object* v_i_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v___x_1819_; 
v___x_1819_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_as_1816_, v_i_1817_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___boxed(lean_object* v_as_1820_, lean_object* v_i_1821_, lean_object* v_a_1822_){
_start:
{
lean_object* v_res_1823_; 
v_res_1823_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(v_as_1820_, v_i_1821_, v_a_1822_);
lean_dec_ref(v_as_1820_);
return v_res_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo(lean_object* v_stx_1824_){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_1824_);
if (lean_obj_tag(v___x_1825_) == 0)
{
lean_object* v___x_1826_; 
v___x_1826_ = lean_box(2);
return v___x_1826_;
}
else
{
lean_object* v_val_1827_; 
v_val_1827_ = lean_ctor_get(v___x_1825_, 0);
lean_inc(v_val_1827_);
lean_dec_ref_known(v___x_1825_, 1);
return v_val_1827_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo___boxed(lean_object* v_stx_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l_Lean_Syntax_getTailInfo(v_stx_1828_);
lean_dec(v_stx_1828_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize(lean_object* v_stx_1830_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_1830_);
if (lean_obj_tag(v___x_1831_) == 0)
{
lean_object* v___x_1832_; 
v___x_1832_ = lean_unsigned_to_nat(0u);
return v___x_1832_;
}
else
{
lean_object* v_val_1833_; 
v_val_1833_ = lean_ctor_get(v___x_1831_, 0);
lean_inc(v_val_1833_);
lean_dec_ref_known(v___x_1831_, 1);
if (lean_obj_tag(v_val_1833_) == 0)
{
lean_object* v_trailing_1834_; lean_object* v_startPos_1835_; lean_object* v_stopPos_1836_; lean_object* v___x_1837_; 
v_trailing_1834_ = lean_ctor_get(v_val_1833_, 2);
lean_inc_ref(v_trailing_1834_);
lean_dec_ref_known(v_val_1833_, 4);
v_startPos_1835_ = lean_ctor_get(v_trailing_1834_, 1);
lean_inc(v_startPos_1835_);
v_stopPos_1836_ = lean_ctor_get(v_trailing_1834_, 2);
lean_inc(v_stopPos_1836_);
lean_dec_ref(v_trailing_1834_);
v___x_1837_ = lean_nat_sub(v_stopPos_1836_, v_startPos_1835_);
lean_dec(v_startPos_1835_);
lean_dec(v_stopPos_1836_);
return v___x_1837_;
}
else
{
lean_object* v___x_1838_; 
lean_dec(v_val_1833_);
v___x_1838_ = lean_unsigned_to_nat(0u);
return v___x_1838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize___boxed(lean_object* v_stx_1839_){
_start:
{
lean_object* v_res_1840_; 
v_res_1840_ = l_Lean_Syntax_getTrailingSize(v_stx_1839_);
lean_dec(v_stx_1839_);
return v_res_1840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f(lean_object* v_stx_1841_){
_start:
{
lean_object* v___x_1842_; lean_object* v___x_1843_; 
v___x_1842_ = l_Lean_Syntax_getHeadInfo(v_stx_1841_);
v___x_1843_ = l_Lean_SourceInfo_getLeading_x3f(v___x_1842_);
lean_dec(v___x_1842_);
return v___x_1843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f___boxed(lean_object* v_stx_1844_){
_start:
{
lean_object* v_res_1845_; 
v_res_1845_ = l_Lean_Syntax_getLeading_x3f(v_stx_1844_);
lean_dec(v_stx_1844_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f(lean_object* v_stx_1846_){
_start:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1847_ = l_Lean_Syntax_getTailInfo(v_stx_1846_);
v___x_1848_ = l_Lean_SourceInfo_getTrailing_x3f(v___x_1847_);
lean_dec(v___x_1847_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f___boxed(lean_object* v_stx_1849_){
_start:
{
lean_object* v_res_1850_; 
v_res_1850_ = l_Lean_Syntax_getTrailing_x3f(v_stx_1849_);
lean_dec(v_stx_1849_);
return v_res_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f(lean_object* v_stx_1851_, uint8_t v_canonicalOnly_1852_){
_start:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1853_ = l_Lean_Syntax_getTailInfo(v_stx_1851_);
v___x_1854_ = l_Lean_SourceInfo_getTrailingTailPos_x3f(v___x_1853_, v_canonicalOnly_1852_);
lean_dec(v___x_1853_);
return v___x_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f___boxed(lean_object* v_stx_1855_, lean_object* v_canonicalOnly_1856_){
_start:
{
uint8_t v_canonicalOnly_boxed_1857_; lean_object* v_res_1858_; 
v_canonicalOnly_boxed_1857_ = lean_unbox(v_canonicalOnly_1856_);
v_res_1858_ = l_Lean_Syntax_getTrailingTailPos_x3f(v_stx_1855_, v_canonicalOnly_boxed_1857_);
lean_dec(v_stx_1855_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object* v_stx_1859_, uint8_t v_withLeading_1860_, uint8_t v_withTrailing_1861_){
_start:
{
lean_object* v___x_1862_; 
v___x_1862_ = l_Lean_Syntax_getHeadInfo(v_stx_1859_);
if (lean_obj_tag(v___x_1862_) == 0)
{
lean_object* v_leading_1863_; lean_object* v_pos_1864_; lean_object* v___x_1865_; 
v_leading_1863_ = lean_ctor_get(v___x_1862_, 0);
lean_inc_ref(v_leading_1863_);
v_pos_1864_ = lean_ctor_get(v___x_1862_, 1);
lean_inc(v_pos_1864_);
lean_dec_ref_known(v___x_1862_, 4);
v___x_1865_ = l_Lean_Syntax_getTailInfo(v_stx_1859_);
if (lean_obj_tag(v___x_1865_) == 0)
{
lean_object* v_trailing_1866_; lean_object* v_endPos_1867_; lean_object* v_str_1868_; lean_object* v_startPos_1869_; lean_object* v___x_1871_; uint8_t v_isShared_1872_; uint8_t v_isSharedCheck_1883_; 
v_trailing_1866_ = lean_ctor_get(v___x_1865_, 2);
lean_inc_ref(v_trailing_1866_);
v_endPos_1867_ = lean_ctor_get(v___x_1865_, 3);
lean_inc(v_endPos_1867_);
lean_dec_ref_known(v___x_1865_, 4);
v_str_1868_ = lean_ctor_get(v_leading_1863_, 0);
v_startPos_1869_ = lean_ctor_get(v_leading_1863_, 1);
v_isSharedCheck_1883_ = !lean_is_exclusive(v_leading_1863_);
if (v_isSharedCheck_1883_ == 0)
{
lean_object* v_unused_1884_; 
v_unused_1884_ = lean_ctor_get(v_leading_1863_, 2);
lean_dec(v_unused_1884_);
v___x_1871_ = v_leading_1863_;
v_isShared_1872_ = v_isSharedCheck_1883_;
goto v_resetjp_1870_;
}
else
{
lean_inc(v_startPos_1869_);
lean_inc(v_str_1868_);
lean_dec(v_leading_1863_);
v___x_1871_ = lean_box(0);
v_isShared_1872_ = v_isSharedCheck_1883_;
goto v_resetjp_1870_;
}
v_resetjp_1870_:
{
lean_object* v___y_1874_; lean_object* v___y_1875_; lean_object* v___y_1881_; 
if (v_withLeading_1860_ == 0)
{
lean_dec(v_startPos_1869_);
v___y_1881_ = v_pos_1864_;
goto v___jp_1880_;
}
else
{
lean_dec(v_pos_1864_);
v___y_1881_ = v_startPos_1869_;
goto v___jp_1880_;
}
v___jp_1873_:
{
lean_object* v___x_1877_; 
if (v_isShared_1872_ == 0)
{
lean_ctor_set(v___x_1871_, 2, v___y_1875_);
lean_ctor_set(v___x_1871_, 1, v___y_1874_);
v___x_1877_ = v___x_1871_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v_str_1868_);
lean_ctor_set(v_reuseFailAlloc_1879_, 1, v___y_1874_);
lean_ctor_set(v_reuseFailAlloc_1879_, 2, v___y_1875_);
v___x_1877_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
lean_object* v___x_1878_; 
v___x_1878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
return v___x_1878_;
}
}
v___jp_1880_:
{
if (v_withTrailing_1861_ == 0)
{
lean_dec_ref(v_trailing_1866_);
v___y_1874_ = v___y_1881_;
v___y_1875_ = v_endPos_1867_;
goto v___jp_1873_;
}
else
{
lean_object* v_stopPos_1882_; 
lean_dec(v_endPos_1867_);
v_stopPos_1882_ = lean_ctor_get(v_trailing_1866_, 2);
lean_inc(v_stopPos_1882_);
lean_dec_ref(v_trailing_1866_);
v___y_1874_ = v___y_1881_;
v___y_1875_ = v_stopPos_1882_;
goto v___jp_1873_;
}
}
}
}
else
{
lean_object* v___x_1885_; 
lean_dec(v___x_1865_);
lean_dec(v_pos_1864_);
lean_dec_ref(v_leading_1863_);
v___x_1885_ = lean_box(0);
return v___x_1885_;
}
}
else
{
lean_object* v___x_1886_; 
lean_dec(v___x_1862_);
v___x_1886_ = lean_box(0);
return v___x_1886_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f___boxed(lean_object* v_stx_1887_, lean_object* v_withLeading_1888_, lean_object* v_withTrailing_1889_){
_start:
{
uint8_t v_withLeading_boxed_1890_; uint8_t v_withTrailing_boxed_1891_; lean_object* v_res_1892_; 
v_withLeading_boxed_1890_ = lean_unbox(v_withLeading_1888_);
v_withTrailing_boxed_1891_ = lean_unbox(v_withTrailing_1889_);
v_res_1892_ = l_Lean_Syntax_getSubstring_x3f(v_stx_1887_, v_withLeading_boxed_1890_, v_withTrailing_boxed_1891_);
lean_dec(v_stx_1887_);
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(lean_object* v_a_1893_, lean_object* v_f_1894_, lean_object* v_i_1895_){
_start:
{
lean_object* v_zero_1896_; uint8_t v_isZero_1897_; 
v_zero_1896_ = lean_unsigned_to_nat(0u);
v_isZero_1897_ = lean_nat_dec_eq(v_i_1895_, v_zero_1896_);
if (v_isZero_1897_ == 1)
{
lean_object* v___x_1898_; 
lean_dec(v_i_1895_);
lean_dec_ref(v_f_1894_);
lean_dec_ref(v_a_1893_);
v___x_1898_ = lean_box(0);
return v___x_1898_;
}
else
{
lean_object* v_one_1899_; lean_object* v_n_1900_; lean_object* v_v_1901_; lean_object* v___x_1902_; 
v_one_1899_ = lean_unsigned_to_nat(1u);
v_n_1900_ = lean_nat_sub(v_i_1895_, v_one_1899_);
lean_dec(v_i_1895_);
v_v_1901_ = lean_array_fget_borrowed(v_a_1893_, v_n_1900_);
lean_inc_ref(v_f_1894_);
lean_inc(v_v_1901_);
v___x_1902_ = lean_apply_1(v_f_1894_, v_v_1901_);
if (lean_obj_tag(v___x_1902_) == 0)
{
v_i_1895_ = v_n_1900_;
goto _start;
}
else
{
lean_object* v_val_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1912_; 
lean_dec_ref(v_f_1894_);
v_val_1904_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_1912_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1912_ == 0)
{
v___x_1906_ = v___x_1902_;
v_isShared_1907_ = v_isSharedCheck_1912_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_val_1904_);
lean_dec(v___x_1902_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1912_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v___x_1908_; lean_object* v___x_1910_; 
v___x_1908_ = lean_array_fset(v_a_1893_, v_n_1900_, v_val_1904_);
lean_dec(v_n_1900_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 0, v___x_1908_);
v___x_1910_ = v___x_1906_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1908_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast(lean_object* v_00_u03b1_1913_, lean_object* v_a_1914_, lean_object* v_f_1915_, lean_object* v_i_1916_){
_start:
{
lean_object* v___x_1917_; 
v___x_1917_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(v_a_1914_, v_f_1915_, v_i_1916_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfoAux(lean_object* v_info_1918_, lean_object* v_x_1919_){
_start:
{
switch(lean_obj_tag(v_x_1919_))
{
case 0:
{
lean_object* v___x_1920_; 
lean_dec(v_info_1918_);
v___x_1920_ = lean_box(0);
return v___x_1920_;
}
case 1:
{
lean_object* v_info_1921_; lean_object* v_kind_1922_; lean_object* v_args_1923_; lean_object* v___x_1925_; uint8_t v_isShared_1926_; uint8_t v_isSharedCheck_1941_; 
v_info_1921_ = lean_ctor_get(v_x_1919_, 0);
v_kind_1922_ = lean_ctor_get(v_x_1919_, 1);
v_args_1923_ = lean_ctor_get(v_x_1919_, 2);
v_isSharedCheck_1941_ = !lean_is_exclusive(v_x_1919_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1925_ = v_x_1919_;
v_isShared_1926_ = v_isSharedCheck_1941_;
goto v_resetjp_1924_;
}
else
{
lean_inc(v_args_1923_);
lean_inc(v_kind_1922_);
lean_inc(v_info_1921_);
lean_dec(v_x_1919_);
v___x_1925_ = lean_box(0);
v_isShared_1926_ = v_isSharedCheck_1941_;
goto v_resetjp_1924_;
}
v_resetjp_1924_:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___x_1927_ = lean_array_get_size(v_args_1923_);
v___x_1928_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(v_info_1918_, v_args_1923_, v___x_1927_);
if (lean_obj_tag(v___x_1928_) == 0)
{
lean_object* v___x_1929_; 
lean_del_object(v___x_1925_);
lean_dec(v_kind_1922_);
lean_dec(v_info_1921_);
v___x_1929_ = lean_box(0);
return v___x_1929_;
}
else
{
lean_object* v_val_1930_; lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1940_; 
v_val_1930_ = lean_ctor_get(v___x_1928_, 0);
v_isSharedCheck_1940_ = !lean_is_exclusive(v___x_1928_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1932_ = v___x_1928_;
v_isShared_1933_ = v_isSharedCheck_1940_;
goto v_resetjp_1931_;
}
else
{
lean_inc(v_val_1930_);
lean_dec(v___x_1928_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1940_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v___x_1935_; 
if (v_isShared_1926_ == 0)
{
lean_ctor_set(v___x_1925_, 2, v_val_1930_);
v___x_1935_ = v___x_1925_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v_info_1921_);
lean_ctor_set(v_reuseFailAlloc_1939_, 1, v_kind_1922_);
lean_ctor_set(v_reuseFailAlloc_1939_, 2, v_val_1930_);
v___x_1935_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
lean_object* v___x_1937_; 
if (v_isShared_1933_ == 0)
{
lean_ctor_set(v___x_1932_, 0, v___x_1935_);
v___x_1937_ = v___x_1932_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v___x_1935_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
return v___x_1937_;
}
}
}
}
}
}
case 2:
{
lean_object* v_val_1942_; lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1950_; 
v_val_1942_ = lean_ctor_get(v_x_1919_, 1);
v_isSharedCheck_1950_ = !lean_is_exclusive(v_x_1919_);
if (v_isSharedCheck_1950_ == 0)
{
lean_object* v_unused_1951_; 
v_unused_1951_ = lean_ctor_get(v_x_1919_, 0);
lean_dec(v_unused_1951_);
v___x_1944_ = v_x_1919_;
v_isShared_1945_ = v_isSharedCheck_1950_;
goto v_resetjp_1943_;
}
else
{
lean_inc(v_val_1942_);
lean_dec(v_x_1919_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1950_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
lean_object* v___x_1947_; 
if (v_isShared_1945_ == 0)
{
lean_ctor_set(v___x_1944_, 0, v_info_1918_);
v___x_1947_ = v___x_1944_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v_info_1918_);
lean_ctor_set(v_reuseFailAlloc_1949_, 1, v_val_1942_);
v___x_1947_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
lean_object* v___x_1948_; 
v___x_1948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1947_);
return v___x_1948_;
}
}
}
default: 
{
lean_object* v_rawVal_1952_; lean_object* v_val_1953_; lean_object* v_preresolved_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1962_; 
v_rawVal_1952_ = lean_ctor_get(v_x_1919_, 1);
v_val_1953_ = lean_ctor_get(v_x_1919_, 2);
v_preresolved_1954_ = lean_ctor_get(v_x_1919_, 3);
v_isSharedCheck_1962_ = !lean_is_exclusive(v_x_1919_);
if (v_isSharedCheck_1962_ == 0)
{
lean_object* v_unused_1963_; 
v_unused_1963_ = lean_ctor_get(v_x_1919_, 0);
lean_dec(v_unused_1963_);
v___x_1956_ = v_x_1919_;
v_isShared_1957_ = v_isSharedCheck_1962_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_preresolved_1954_);
lean_inc(v_val_1953_);
lean_inc(v_rawVal_1952_);
lean_dec(v_x_1919_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1962_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1959_; 
if (v_isShared_1957_ == 0)
{
lean_ctor_set(v___x_1956_, 0, v_info_1918_);
v___x_1959_ = v___x_1956_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1961_; 
v_reuseFailAlloc_1961_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1961_, 0, v_info_1918_);
lean_ctor_set(v_reuseFailAlloc_1961_, 1, v_rawVal_1952_);
lean_ctor_set(v_reuseFailAlloc_1961_, 2, v_val_1953_);
lean_ctor_set(v_reuseFailAlloc_1961_, 3, v_preresolved_1954_);
v___x_1959_ = v_reuseFailAlloc_1961_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
lean_object* v___x_1960_; 
v___x_1960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
return v___x_1960_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(lean_object* v_info_1964_, lean_object* v_a_1965_, lean_object* v_i_1966_){
_start:
{
lean_object* v_zero_1967_; uint8_t v_isZero_1968_; 
v_zero_1967_ = lean_unsigned_to_nat(0u);
v_isZero_1968_ = lean_nat_dec_eq(v_i_1966_, v_zero_1967_);
if (v_isZero_1968_ == 1)
{
lean_object* v___x_1969_; 
lean_dec(v_i_1966_);
lean_dec_ref(v_a_1965_);
lean_dec(v_info_1964_);
v___x_1969_ = lean_box(0);
return v___x_1969_;
}
else
{
lean_object* v_one_1970_; lean_object* v_n_1971_; lean_object* v_v_1972_; lean_object* v___x_1973_; 
v_one_1970_ = lean_unsigned_to_nat(1u);
v_n_1971_ = lean_nat_sub(v_i_1966_, v_one_1970_);
lean_dec(v_i_1966_);
v_v_1972_ = lean_array_fget_borrowed(v_a_1965_, v_n_1971_);
lean_inc(v_v_1972_);
lean_inc(v_info_1964_);
v___x_1973_ = l_Lean_Syntax_setTailInfoAux(v_info_1964_, v_v_1972_);
if (lean_obj_tag(v___x_1973_) == 0)
{
v_i_1966_ = v_n_1971_;
goto _start;
}
else
{
lean_object* v_val_1975_; lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_1983_; 
lean_dec(v_info_1964_);
v_val_1975_ = lean_ctor_get(v___x_1973_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v___x_1973_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1977_ = v___x_1973_;
v_isShared_1978_ = v_isSharedCheck_1983_;
goto v_resetjp_1976_;
}
else
{
lean_inc(v_val_1975_);
lean_dec(v___x_1973_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_1983_;
goto v_resetjp_1976_;
}
v_resetjp_1976_:
{
lean_object* v___x_1979_; lean_object* v___x_1981_; 
v___x_1979_ = lean_array_fset(v_a_1965_, v_n_1971_, v_val_1975_);
lean_dec(v_n_1971_);
if (v_isShared_1978_ == 0)
{
lean_ctor_set(v___x_1977_, 0, v___x_1979_);
v___x_1981_ = v___x_1977_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v___x_1979_);
v___x_1981_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
return v___x_1981_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfo(lean_object* v_stx_1984_, lean_object* v_info_1985_){
_start:
{
lean_object* v___x_1986_; 
lean_inc(v_stx_1984_);
v___x_1986_ = l_Lean_Syntax_setTailInfoAux(v_info_1985_, v_stx_1984_);
if (lean_obj_tag(v___x_1986_) == 0)
{
return v_stx_1984_;
}
else
{
lean_object* v_val_1987_; 
lean_dec(v_stx_1984_);
v_val_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_val_1987_);
lean_dec_ref_known(v___x_1986_, 1);
return v_val_1987_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_unsetTrailing(lean_object* v_stx_1988_){
_start:
{
lean_object* v___x_1989_; 
v___x_1989_ = l_Lean_Syntax_getTailInfo(v_stx_1988_);
if (lean_obj_tag(v___x_1989_) == 0)
{
lean_object* v_trailing_1990_; lean_object* v_leading_1991_; lean_object* v_pos_1992_; lean_object* v_endPos_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2011_; 
v_trailing_1990_ = lean_ctor_get(v___x_1989_, 2);
v_leading_1991_ = lean_ctor_get(v___x_1989_, 0);
v_pos_1992_ = lean_ctor_get(v___x_1989_, 1);
v_endPos_1993_ = lean_ctor_get(v___x_1989_, 3);
v_isSharedCheck_2011_ = !lean_is_exclusive(v___x_1989_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_1995_ = v___x_1989_;
v_isShared_1996_ = v_isSharedCheck_2011_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_endPos_1993_);
lean_inc(v_trailing_1990_);
lean_inc(v_pos_1992_);
lean_inc(v_leading_1991_);
lean_dec(v___x_1989_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2011_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v_str_1997_; lean_object* v_startPos_1998_; lean_object* v___x_2000_; uint8_t v_isShared_2001_; uint8_t v_isSharedCheck_2009_; 
v_str_1997_ = lean_ctor_get(v_trailing_1990_, 0);
v_startPos_1998_ = lean_ctor_get(v_trailing_1990_, 1);
v_isSharedCheck_2009_ = !lean_is_exclusive(v_trailing_1990_);
if (v_isSharedCheck_2009_ == 0)
{
lean_object* v_unused_2010_; 
v_unused_2010_ = lean_ctor_get(v_trailing_1990_, 2);
lean_dec(v_unused_2010_);
v___x_2000_ = v_trailing_1990_;
v_isShared_2001_ = v_isSharedCheck_2009_;
goto v_resetjp_1999_;
}
else
{
lean_inc(v_startPos_1998_);
lean_inc(v_str_1997_);
lean_dec(v_trailing_1990_);
v___x_2000_ = lean_box(0);
v_isShared_2001_ = v_isSharedCheck_2009_;
goto v_resetjp_1999_;
}
v_resetjp_1999_:
{
lean_object* v___x_2003_; 
lean_inc(v_startPos_1998_);
if (v_isShared_2001_ == 0)
{
lean_ctor_set(v___x_2000_, 2, v_startPos_1998_);
v___x_2003_ = v___x_2000_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v_str_1997_);
lean_ctor_set(v_reuseFailAlloc_2008_, 1, v_startPos_1998_);
lean_ctor_set(v_reuseFailAlloc_2008_, 2, v_startPos_1998_);
v___x_2003_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
lean_object* v___x_2005_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 2, v___x_2003_);
v___x_2005_ = v___x_1995_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2007_; 
v_reuseFailAlloc_2007_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2007_, 0, v_leading_1991_);
lean_ctor_set(v_reuseFailAlloc_2007_, 1, v_pos_1992_);
lean_ctor_set(v_reuseFailAlloc_2007_, 2, v___x_2003_);
lean_ctor_set(v_reuseFailAlloc_2007_, 3, v_endPos_1993_);
v___x_2005_ = v_reuseFailAlloc_2007_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
lean_object* v___x_2006_; 
v___x_2006_ = l_Lean_Syntax_setTailInfo(v_stx_1988_, v___x_2005_);
return v___x_2006_;
}
}
}
}
}
else
{
lean_dec(v___x_1989_);
return v_stx_1988_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(lean_object* v_a_2012_, lean_object* v_f_2013_, lean_object* v_i_2014_){
_start:
{
lean_object* v___x_2015_; uint8_t v___x_2016_; 
v___x_2015_ = lean_array_get_size(v_a_2012_);
v___x_2016_ = lean_nat_dec_lt(v_i_2014_, v___x_2015_);
if (v___x_2016_ == 0)
{
lean_object* v___x_2017_; 
lean_dec(v_i_2014_);
lean_dec_ref(v_f_2013_);
lean_dec_ref(v_a_2012_);
v___x_2017_ = lean_box(0);
return v___x_2017_;
}
else
{
lean_object* v_v_2018_; lean_object* v___x_2019_; 
v_v_2018_ = lean_array_fget_borrowed(v_a_2012_, v_i_2014_);
lean_inc_ref(v_f_2013_);
lean_inc(v_v_2018_);
v___x_2019_ = lean_apply_1(v_f_2013_, v_v_2018_);
if (lean_obj_tag(v___x_2019_) == 0)
{
lean_object* v___x_2020_; lean_object* v___x_2021_; 
v___x_2020_ = lean_unsigned_to_nat(1u);
v___x_2021_ = lean_nat_add(v_i_2014_, v___x_2020_);
lean_dec(v_i_2014_);
v_i_2014_ = v___x_2021_;
goto _start;
}
else
{
lean_object* v_val_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2031_; 
lean_dec_ref(v_f_2013_);
v_val_2023_ = lean_ctor_get(v___x_2019_, 0);
v_isSharedCheck_2031_ = !lean_is_exclusive(v___x_2019_);
if (v_isSharedCheck_2031_ == 0)
{
v___x_2025_ = v___x_2019_;
v_isShared_2026_ = v_isSharedCheck_2031_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_val_2023_);
lean_dec(v___x_2019_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2031_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___x_2027_; lean_object* v___x_2029_; 
v___x_2027_ = lean_array_fset(v_a_2012_, v_i_2014_, v_val_2023_);
lean_dec(v_i_2014_);
if (v_isShared_2026_ == 0)
{
lean_ctor_set(v___x_2025_, 0, v___x_2027_);
v___x_2029_ = v___x_2025_;
goto v_reusejp_2028_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v___x_2027_);
v___x_2029_ = v_reuseFailAlloc_2030_;
goto v_reusejp_2028_;
}
v_reusejp_2028_:
{
return v___x_2029_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(lean_object* v_00_u03b1_2032_, lean_object* v_inst_2033_, lean_object* v_a_2034_, lean_object* v_f_2035_, lean_object* v_i_2036_){
_start:
{
lean_object* v___x_2037_; 
v___x_2037_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(v_a_2034_, v_f_2035_, v_i_2036_);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___boxed(lean_object* v_00_u03b1_2038_, lean_object* v_inst_2039_, lean_object* v_a_2040_, lean_object* v_f_2041_, lean_object* v_i_2042_){
_start:
{
lean_object* v_res_2043_; 
v_res_2043_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(v_00_u03b1_2038_, v_inst_2039_, v_a_2040_, v_f_2041_, v_i_2042_);
lean_dec(v_inst_2039_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfoAux(lean_object* v_info_2044_, lean_object* v_x_2045_){
_start:
{
switch(lean_obj_tag(v_x_2045_))
{
case 0:
{
lean_object* v___x_2046_; 
lean_dec(v_info_2044_);
v___x_2046_ = lean_box(0);
return v___x_2046_;
}
case 1:
{
lean_object* v_info_2047_; lean_object* v_kind_2048_; lean_object* v_args_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2067_; 
v_info_2047_ = lean_ctor_get(v_x_2045_, 0);
v_kind_2048_ = lean_ctor_get(v_x_2045_, 1);
v_args_2049_ = lean_ctor_get(v_x_2045_, 2);
v_isSharedCheck_2067_ = !lean_is_exclusive(v_x_2045_);
if (v_isSharedCheck_2067_ == 0)
{
v___x_2051_ = v_x_2045_;
v_isShared_2052_ = v_isSharedCheck_2067_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_args_2049_);
lean_inc(v_kind_2048_);
lean_inc(v_info_2047_);
lean_dec(v_x_2045_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2067_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___x_2053_ = lean_unsigned_to_nat(0u);
v___x_2054_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(v_info_2044_, v_args_2049_, v___x_2053_);
if (lean_obj_tag(v___x_2054_) == 0)
{
lean_object* v___x_2055_; 
lean_del_object(v___x_2051_);
lean_dec(v_kind_2048_);
lean_dec(v_info_2047_);
v___x_2055_ = lean_box(0);
return v___x_2055_;
}
else
{
lean_object* v_val_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2066_; 
v_val_2056_ = lean_ctor_get(v___x_2054_, 0);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___x_2054_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2058_ = v___x_2054_;
v_isShared_2059_ = v_isSharedCheck_2066_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_val_2056_);
lean_dec(v___x_2054_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2066_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v___x_2061_; 
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 2, v_val_2056_);
v___x_2061_ = v___x_2051_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_info_2047_);
lean_ctor_set(v_reuseFailAlloc_2065_, 1, v_kind_2048_);
lean_ctor_set(v_reuseFailAlloc_2065_, 2, v_val_2056_);
v___x_2061_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
lean_object* v___x_2063_; 
if (v_isShared_2059_ == 0)
{
lean_ctor_set(v___x_2058_, 0, v___x_2061_);
v___x_2063_ = v___x_2058_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2064_; 
v_reuseFailAlloc_2064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2064_, 0, v___x_2061_);
v___x_2063_ = v_reuseFailAlloc_2064_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
return v___x_2063_;
}
}
}
}
}
}
case 2:
{
lean_object* v_val_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2076_; 
v_val_2068_ = lean_ctor_get(v_x_2045_, 1);
v_isSharedCheck_2076_ = !lean_is_exclusive(v_x_2045_);
if (v_isSharedCheck_2076_ == 0)
{
lean_object* v_unused_2077_; 
v_unused_2077_ = lean_ctor_get(v_x_2045_, 0);
lean_dec(v_unused_2077_);
v___x_2070_ = v_x_2045_;
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_val_2068_);
lean_dec(v_x_2045_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2073_; 
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 0, v_info_2044_);
v___x_2073_ = v___x_2070_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v_info_2044_);
lean_ctor_set(v_reuseFailAlloc_2075_, 1, v_val_2068_);
v___x_2073_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
lean_object* v___x_2074_; 
v___x_2074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
return v___x_2074_;
}
}
}
default: 
{
lean_object* v_rawVal_2078_; lean_object* v_val_2079_; lean_object* v_preresolved_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2088_; 
v_rawVal_2078_ = lean_ctor_get(v_x_2045_, 1);
v_val_2079_ = lean_ctor_get(v_x_2045_, 2);
v_preresolved_2080_ = lean_ctor_get(v_x_2045_, 3);
v_isSharedCheck_2088_ = !lean_is_exclusive(v_x_2045_);
if (v_isSharedCheck_2088_ == 0)
{
lean_object* v_unused_2089_; 
v_unused_2089_ = lean_ctor_get(v_x_2045_, 0);
lean_dec(v_unused_2089_);
v___x_2082_ = v_x_2045_;
v_isShared_2083_ = v_isSharedCheck_2088_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_preresolved_2080_);
lean_inc(v_val_2079_);
lean_inc(v_rawVal_2078_);
lean_dec(v_x_2045_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2088_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2085_; 
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 0, v_info_2044_);
v___x_2085_ = v___x_2082_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v_info_2044_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v_rawVal_2078_);
lean_ctor_set(v_reuseFailAlloc_2087_, 2, v_val_2079_);
lean_ctor_set(v_reuseFailAlloc_2087_, 3, v_preresolved_2080_);
v___x_2085_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
lean_object* v___x_2086_; 
v___x_2086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2086_, 0, v___x_2085_);
return v___x_2086_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(lean_object* v_info_2090_, lean_object* v_a_2091_, lean_object* v_i_2092_){
_start:
{
lean_object* v___x_2093_; uint8_t v___x_2094_; 
v___x_2093_ = lean_array_get_size(v_a_2091_);
v___x_2094_ = lean_nat_dec_lt(v_i_2092_, v___x_2093_);
if (v___x_2094_ == 0)
{
lean_object* v___x_2095_; 
lean_dec(v_i_2092_);
lean_dec_ref(v_a_2091_);
lean_dec(v_info_2090_);
v___x_2095_ = lean_box(0);
return v___x_2095_;
}
else
{
lean_object* v_v_2096_; lean_object* v___x_2097_; 
v_v_2096_ = lean_array_fget_borrowed(v_a_2091_, v_i_2092_);
lean_inc(v_v_2096_);
lean_inc(v_info_2090_);
v___x_2097_ = l_Lean_Syntax_setHeadInfoAux(v_info_2090_, v_v_2096_);
if (lean_obj_tag(v___x_2097_) == 0)
{
lean_object* v___x_2098_; lean_object* v___x_2099_; 
v___x_2098_ = lean_unsigned_to_nat(1u);
v___x_2099_ = lean_nat_add(v_i_2092_, v___x_2098_);
lean_dec(v_i_2092_);
v_i_2092_ = v___x_2099_;
goto _start;
}
else
{
lean_object* v_val_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2109_; 
lean_dec(v_info_2090_);
v_val_2101_ = lean_ctor_get(v___x_2097_, 0);
v_isSharedCheck_2109_ = !lean_is_exclusive(v___x_2097_);
if (v_isSharedCheck_2109_ == 0)
{
v___x_2103_ = v___x_2097_;
v_isShared_2104_ = v_isSharedCheck_2109_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_val_2101_);
lean_dec(v___x_2097_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2109_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v___x_2105_; lean_object* v___x_2107_; 
v___x_2105_ = lean_array_fset(v_a_2091_, v_i_2092_, v_val_2101_);
lean_dec(v_i_2092_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 0, v___x_2105_);
v___x_2107_ = v___x_2103_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v___x_2105_);
v___x_2107_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
return v___x_2107_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfo(lean_object* v_stx_2110_, lean_object* v_info_2111_){
_start:
{
lean_object* v___x_2112_; 
lean_inc(v_stx_2110_);
v___x_2112_ = l_Lean_Syntax_setHeadInfoAux(v_info_2111_, v_stx_2110_);
if (lean_obj_tag(v___x_2112_) == 0)
{
return v_stx_2110_;
}
else
{
lean_object* v_val_2113_; 
lean_dec(v_stx_2110_);
v_val_2113_ = lean_ctor_get(v___x_2112_, 0);
lean_inc(v_val_2113_);
lean_dec_ref_known(v___x_2112_, 1);
return v_val_2113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setInfo(lean_object* v_info_2114_, lean_object* v_x_2115_){
_start:
{
switch(lean_obj_tag(v_x_2115_))
{
case 0:
{
lean_dec(v_info_2114_);
return v_x_2115_;
}
case 1:
{
lean_object* v_kind_2116_; lean_object* v_args_2117_; lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2124_; 
v_kind_2116_ = lean_ctor_get(v_x_2115_, 1);
v_args_2117_ = lean_ctor_get(v_x_2115_, 2);
v_isSharedCheck_2124_ = !lean_is_exclusive(v_x_2115_);
if (v_isSharedCheck_2124_ == 0)
{
lean_object* v_unused_2125_; 
v_unused_2125_ = lean_ctor_get(v_x_2115_, 0);
lean_dec(v_unused_2125_);
v___x_2119_ = v_x_2115_;
v_isShared_2120_ = v_isSharedCheck_2124_;
goto v_resetjp_2118_;
}
else
{
lean_inc(v_args_2117_);
lean_inc(v_kind_2116_);
lean_dec(v_x_2115_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2124_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
lean_object* v___x_2122_; 
if (v_isShared_2120_ == 0)
{
lean_ctor_set(v___x_2119_, 0, v_info_2114_);
v___x_2122_ = v___x_2119_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v_info_2114_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v_kind_2116_);
lean_ctor_set(v_reuseFailAlloc_2123_, 2, v_args_2117_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
return v___x_2122_;
}
}
}
case 2:
{
lean_object* v_val_2126_; lean_object* v___x_2128_; uint8_t v_isShared_2129_; uint8_t v_isSharedCheck_2133_; 
v_val_2126_ = lean_ctor_get(v_x_2115_, 1);
v_isSharedCheck_2133_ = !lean_is_exclusive(v_x_2115_);
if (v_isSharedCheck_2133_ == 0)
{
lean_object* v_unused_2134_; 
v_unused_2134_ = lean_ctor_get(v_x_2115_, 0);
lean_dec(v_unused_2134_);
v___x_2128_ = v_x_2115_;
v_isShared_2129_ = v_isSharedCheck_2133_;
goto v_resetjp_2127_;
}
else
{
lean_inc(v_val_2126_);
lean_dec(v_x_2115_);
v___x_2128_ = lean_box(0);
v_isShared_2129_ = v_isSharedCheck_2133_;
goto v_resetjp_2127_;
}
v_resetjp_2127_:
{
lean_object* v___x_2131_; 
if (v_isShared_2129_ == 0)
{
lean_ctor_set(v___x_2128_, 0, v_info_2114_);
v___x_2131_ = v___x_2128_;
goto v_reusejp_2130_;
}
else
{
lean_object* v_reuseFailAlloc_2132_; 
v_reuseFailAlloc_2132_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2132_, 0, v_info_2114_);
lean_ctor_set(v_reuseFailAlloc_2132_, 1, v_val_2126_);
v___x_2131_ = v_reuseFailAlloc_2132_;
goto v_reusejp_2130_;
}
v_reusejp_2130_:
{
return v___x_2131_;
}
}
}
default: 
{
lean_object* v_rawVal_2135_; lean_object* v_val_2136_; lean_object* v_preresolved_2137_; lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2144_; 
v_rawVal_2135_ = lean_ctor_get(v_x_2115_, 1);
v_val_2136_ = lean_ctor_get(v_x_2115_, 2);
v_preresolved_2137_ = lean_ctor_get(v_x_2115_, 3);
v_isSharedCheck_2144_ = !lean_is_exclusive(v_x_2115_);
if (v_isSharedCheck_2144_ == 0)
{
lean_object* v_unused_2145_; 
v_unused_2145_ = lean_ctor_get(v_x_2115_, 0);
lean_dec(v_unused_2145_);
v___x_2139_ = v_x_2115_;
v_isShared_2140_ = v_isSharedCheck_2144_;
goto v_resetjp_2138_;
}
else
{
lean_inc(v_preresolved_2137_);
lean_inc(v_val_2136_);
lean_inc(v_rawVal_2135_);
lean_dec(v_x_2115_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2144_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
lean_object* v___x_2142_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 0, v_info_2114_);
v___x_2142_ = v___x_2139_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v_info_2114_);
lean_ctor_set(v_reuseFailAlloc_2143_, 1, v_rawVal_2135_);
lean_ctor_set(v_reuseFailAlloc_2143_, 2, v_val_2136_);
lean_ctor_set(v_reuseFailAlloc_2143_, 3, v_preresolved_2137_);
v___x_2142_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
return v___x_2142_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getHead_x3f(lean_object* v_x_2149_){
_start:
{
switch(lean_obj_tag(v_x_2149_))
{
case 0:
{
lean_object* v___x_2150_; 
v___x_2150_ = lean_box(0);
return v___x_2150_;
}
case 1:
{
lean_object* v_info_2151_; 
v_info_2151_ = lean_ctor_get(v_x_2149_, 0);
if (lean_obj_tag(v_info_2151_) == 2)
{
lean_object* v_args_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; size_t v_sz_2155_; size_t v___x_2156_; lean_object* v___x_2157_; lean_object* v_fst_2158_; 
v_args_2152_ = lean_ctor_get(v_x_2149_, 2);
lean_inc_ref(v_args_2152_);
lean_dec_ref_known(v_x_2149_, 3);
v___x_2153_ = lean_box(0);
v___x_2154_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v_sz_2155_ = lean_array_size(v_args_2152_);
v___x_2156_ = ((size_t)0ULL);
v___x_2157_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(v_args_2152_, v_sz_2155_, v___x_2156_, v___x_2154_);
lean_dec_ref(v_args_2152_);
v_fst_2158_ = lean_ctor_get(v___x_2157_, 0);
lean_inc(v_fst_2158_);
lean_dec_ref(v___x_2157_);
if (lean_obj_tag(v_fst_2158_) == 0)
{
return v___x_2153_;
}
else
{
lean_object* v_val_2159_; 
v_val_2159_ = lean_ctor_get(v_fst_2158_, 0);
lean_inc(v_val_2159_);
lean_dec_ref_known(v_fst_2158_, 1);
return v_val_2159_;
}
}
else
{
lean_object* v___x_2160_; 
v___x_2160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2160_, 0, v_x_2149_);
return v___x_2160_;
}
}
default: 
{
lean_object* v_info_2161_; uint8_t v___x_2162_; lean_object* v___x_2163_; 
v_info_2161_ = lean_ctor_get(v_x_2149_, 0);
v___x_2162_ = 0;
v___x_2163_ = l_Lean_SourceInfo_getPos_x3f(v_info_2161_, v___x_2162_);
if (lean_obj_tag(v___x_2163_) == 0)
{
lean_object* v___x_2164_; 
lean_dec(v_x_2149_);
v___x_2164_ = lean_box(0);
return v___x_2164_;
}
else
{
lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2171_; 
v_isSharedCheck_2171_ = !lean_is_exclusive(v___x_2163_);
if (v_isSharedCheck_2171_ == 0)
{
lean_object* v_unused_2172_; 
v_unused_2172_ = lean_ctor_get(v___x_2163_, 0);
lean_dec(v_unused_2172_);
v___x_2166_ = v___x_2163_;
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
else
{
lean_dec(v___x_2163_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v___x_2169_; 
if (v_isShared_2167_ == 0)
{
lean_ctor_set(v___x_2166_, 0, v_x_2149_);
v___x_2169_ = v___x_2166_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v_x_2149_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
return v___x_2169_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(lean_object* v_as_2173_, size_t v_sz_2174_, size_t v_i_2175_, lean_object* v_b_2176_){
_start:
{
uint8_t v___x_2177_; 
v___x_2177_ = lean_usize_dec_lt(v_i_2175_, v_sz_2174_);
if (v___x_2177_ == 0)
{
lean_inc_ref(v_b_2176_);
return v_b_2176_;
}
else
{
lean_object* v___x_2178_; lean_object* v_a_2179_; lean_object* v___x_2180_; 
v___x_2178_ = lean_box(0);
v_a_2179_ = lean_array_uget_borrowed(v_as_2173_, v_i_2175_);
lean_inc(v_a_2179_);
v___x_2180_ = l_Lean_Syntax_getHead_x3f(v_a_2179_);
if (lean_obj_tag(v___x_2180_) == 0)
{
lean_object* v___x_2181_; size_t v___x_2182_; size_t v___x_2183_; 
v___x_2181_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v___x_2182_ = ((size_t)1ULL);
v___x_2183_ = lean_usize_add(v_i_2175_, v___x_2182_);
v_i_2175_ = v___x_2183_;
v_b_2176_ = v___x_2181_;
goto _start;
}
else
{
lean_object* v___x_2185_; lean_object* v___x_2186_; 
v___x_2185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2180_);
v___x_2186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2185_);
lean_ctor_set(v___x_2186_, 1, v___x_2178_);
return v___x_2186_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___boxed(lean_object* v_as_2187_, lean_object* v_sz_2188_, lean_object* v_i_2189_, lean_object* v_b_2190_){
_start:
{
size_t v_sz_boxed_2191_; size_t v_i_boxed_2192_; lean_object* v_res_2193_; 
v_sz_boxed_2191_ = lean_unbox_usize(v_sz_2188_);
lean_dec(v_sz_2188_);
v_i_boxed_2192_ = lean_unbox_usize(v_i_2189_);
lean_dec(v_i_2189_);
v_res_2193_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(v_as_2187_, v_sz_boxed_2191_, v_i_boxed_2192_, v_b_2190_);
lean_dec_ref(v_b_2190_);
lean_dec_ref(v_as_2187_);
return v_res_2193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom(lean_object* v_target_2194_, lean_object* v_source_2195_){
_start:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; 
v___x_2196_ = l_Lean_Syntax_getHeadInfo(v_source_2195_);
v___x_2197_ = l_Lean_Syntax_setHeadInfo(v_target_2194_, v___x_2196_);
v___x_2198_ = l_Lean_Syntax_getTailInfo(v_source_2195_);
v___x_2199_ = l_Lean_Syntax_setTailInfo(v___x_2197_, v___x_2198_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom___boxed(lean_object* v_target_2200_, lean_object* v_source_2201_){
_start:
{
lean_object* v_res_2202_; 
v_res_2202_ = l_Lean_Syntax_copyHeadTailInfoFrom(v_target_2200_, v_source_2201_);
lean_dec(v_source_2201_);
return v_res_2202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSynthetic(lean_object* v_stx_2203_){
_start:
{
uint8_t v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; 
v___x_2204_ = 0;
v___x_2205_ = l_Lean_SourceInfo_fromRef(v_stx_2203_, v___x_2204_);
v___x_2206_ = l_Lean_Syntax_setHeadInfo(v_stx_2203_, v___x_2205_);
return v___x_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0(lean_object* v_val_2207_, lean_object* v_withRef_2208_, lean_object* v_x_2209_, lean_object* v_oldRef_2210_){
_start:
{
lean_object* v_ref_2211_; lean_object* v___x_2212_; 
v_ref_2211_ = l_Lean_replaceRef(v_val_2207_, v_oldRef_2210_);
v___x_2212_ = lean_apply_3(v_withRef_2208_, lean_box(0), v_ref_2211_, v_x_2209_);
return v___x_2212_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0___boxed(lean_object* v_val_2213_, lean_object* v_withRef_2214_, lean_object* v_x_2215_, lean_object* v_oldRef_2216_){
_start:
{
lean_object* v_res_2217_; 
v_res_2217_ = l_Lean_withHeadRefOnly___redArg___lam__0(v_val_2213_, v_withRef_2214_, v_x_2215_, v_oldRef_2216_);
lean_dec(v_oldRef_2216_);
lean_dec(v_val_2213_);
return v_res_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__1(lean_object* v_x_2218_, lean_object* v_withRef_2219_, lean_object* v_toBind_2220_, lean_object* v_getRef_2221_, lean_object* v_____do__lift_2222_){
_start:
{
lean_object* v___x_2223_; 
v___x_2223_ = l_Lean_Syntax_getHead_x3f(v_____do__lift_2222_);
if (lean_obj_tag(v___x_2223_) == 0)
{
lean_dec(v_getRef_2221_);
lean_dec(v_toBind_2220_);
lean_dec(v_withRef_2219_);
return v_x_2218_;
}
else
{
lean_object* v_val_2224_; lean_object* v___f_2225_; lean_object* v___x_2226_; 
v_val_2224_ = lean_ctor_get(v___x_2223_, 0);
lean_inc(v_val_2224_);
lean_dec_ref_known(v___x_2223_, 1);
v___f_2225_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2225_, 0, v_val_2224_);
lean_closure_set(v___f_2225_, 1, v_withRef_2219_);
lean_closure_set(v___f_2225_, 2, v_x_2218_);
v___x_2226_ = lean_apply_4(v_toBind_2220_, lean_box(0), lean_box(0), v_getRef_2221_, v___f_2225_);
return v___x_2226_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg(lean_object* v_inst_2227_, lean_object* v_inst_2228_, lean_object* v_x_2229_){
_start:
{
lean_object* v_toBind_2230_; lean_object* v_getRef_2231_; lean_object* v_withRef_2232_; lean_object* v___f_2233_; lean_object* v___x_2234_; 
v_toBind_2230_ = lean_ctor_get(v_inst_2227_, 1);
lean_inc_n(v_toBind_2230_, 2);
lean_dec_ref(v_inst_2227_);
v_getRef_2231_ = lean_ctor_get(v_inst_2228_, 0);
lean_inc_n(v_getRef_2231_, 2);
v_withRef_2232_ = lean_ctor_get(v_inst_2228_, 1);
lean_inc(v_withRef_2232_);
lean_dec_ref(v_inst_2228_);
v___f_2233_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__1), 5, 4);
lean_closure_set(v___f_2233_, 0, v_x_2229_);
lean_closure_set(v___f_2233_, 1, v_withRef_2232_);
lean_closure_set(v___f_2233_, 2, v_toBind_2230_);
lean_closure_set(v___f_2233_, 3, v_getRef_2231_);
v___x_2234_ = lean_apply_4(v_toBind_2230_, lean_box(0), lean_box(0), v_getRef_2231_, v___f_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly(lean_object* v_m_2235_, lean_object* v_inst_2236_, lean_object* v_inst_2237_, lean_object* v_00_u03b1_2238_, lean_object* v_x_2239_){
_start:
{
lean_object* v_toBind_2240_; lean_object* v_getRef_2241_; lean_object* v_withRef_2242_; lean_object* v___f_2243_; lean_object* v___x_2244_; 
v_toBind_2240_ = lean_ctor_get(v_inst_2236_, 1);
lean_inc_n(v_toBind_2240_, 2);
lean_dec_ref(v_inst_2236_);
v_getRef_2241_ = lean_ctor_get(v_inst_2237_, 0);
lean_inc_n(v_getRef_2241_, 2);
v_withRef_2242_ = lean_ctor_get(v_inst_2237_, 1);
lean_inc(v_withRef_2242_);
lean_dec_ref(v_inst_2237_);
v___f_2243_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__1), 5, 4);
lean_closure_set(v___f_2243_, 0, v_x_2239_);
lean_closure_set(v___f_2243_, 1, v_withRef_2242_);
lean_closure_set(v___f_2243_, 2, v_toBind_2240_);
lean_closure_set(v___f_2243_, 3, v_getRef_2241_);
v___x_2244_ = lean_apply_4(v_toBind_2240_, lean_box(0), lean_box(0), v_getRef_2241_, v___f_2243_);
return v___x_2244_;
}
}
LEAN_EXPORT uint8_t l_Lean_expandMacros___lam__0(uint8_t v___x_2254_, lean_object* v_k_2255_){
_start:
{
lean_object* v___x_2256_; uint8_t v___x_2257_; 
v___x_2256_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__4));
v___x_2257_ = lean_name_eq(v_k_2255_, v___x_2256_);
if (v___x_2257_ == 0)
{
return v___x_2254_;
}
else
{
uint8_t v___x_2258_; 
v___x_2258_ = 0;
return v___x_2258_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_expandMacros___lam__0___boxed(lean_object* v___x_2259_, lean_object* v_k_2260_){
_start:
{
uint8_t v___x_1897__boxed_2261_; uint8_t v_res_2262_; lean_object* v_r_2263_; 
v___x_1897__boxed_2261_ = lean_unbox(v___x_2259_);
v_res_2262_ = l_Lean_expandMacros___lam__0(v___x_1897__boxed_2261_, v_k_2260_);
lean_dec(v_k_2260_);
v_r_2263_ = lean_box(v_res_2262_);
return v_r_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_expandMacros(lean_object* v_stx_2265_, lean_object* v_p_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_){
_start:
{
if (lean_obj_tag(v_stx_2265_) == 1)
{
lean_object* v_info_2269_; lean_object* v_kind_2270_; lean_object* v_args_2271_; lean_object* v___x_2272_; lean_object* v_methods_2274_; lean_object* v_quotContext_2275_; lean_object* v_currMacroScope_2276_; lean_object* v_currRecDepth_2277_; lean_object* v_maxRecDepth_2278_; lean_object* v_ref_2279_; lean_object* v___y_2280_; uint8_t v___x_2307_; 
v_info_2269_ = lean_ctor_get(v_stx_2265_, 0);
v_kind_2270_ = lean_ctor_get(v_stx_2265_, 1);
v_args_2271_ = lean_ctor_get(v_stx_2265_, 2);
lean_inc(v_kind_2270_);
v___x_2272_ = lean_apply_1(v_p_2266_, v_kind_2270_);
v___x_2307_ = lean_unbox(v___x_2272_);
if (v___x_2307_ == 0)
{
lean_object* v___x_2308_; 
lean_dec_ref(v_a_2267_);
v___x_2308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2308_, 0, v_stx_2265_);
lean_ctor_set(v___x_2308_, 1, v_a_2268_);
return v___x_2308_;
}
else
{
lean_object* v_methods_2309_; lean_object* v_quotContext_2310_; lean_object* v_currMacroScope_2311_; lean_object* v_currRecDepth_2312_; lean_object* v_maxRecDepth_2313_; lean_object* v_ref_2314_; lean_object* v_ref_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v_methods_2309_ = lean_ctor_get(v_a_2267_, 0);
lean_inc_n(v_methods_2309_, 2);
v_quotContext_2310_ = lean_ctor_get(v_a_2267_, 1);
lean_inc_n(v_quotContext_2310_, 2);
v_currMacroScope_2311_ = lean_ctor_get(v_a_2267_, 2);
lean_inc_n(v_currMacroScope_2311_, 2);
v_currRecDepth_2312_ = lean_ctor_get(v_a_2267_, 3);
lean_inc_n(v_currRecDepth_2312_, 2);
v_maxRecDepth_2313_ = lean_ctor_get(v_a_2267_, 4);
lean_inc_n(v_maxRecDepth_2313_, 2);
v_ref_2314_ = lean_ctor_get(v_a_2267_, 5);
lean_inc(v_ref_2314_);
lean_dec_ref(v_a_2267_);
v_ref_2315_ = l_Lean_replaceRef(v_stx_2265_, v_ref_2314_);
lean_dec(v_ref_2314_);
lean_inc(v_ref_2315_);
v___x_2316_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2316_, 0, v_methods_2309_);
lean_ctor_set(v___x_2316_, 1, v_quotContext_2310_);
lean_ctor_set(v___x_2316_, 2, v_currMacroScope_2311_);
lean_ctor_set(v___x_2316_, 3, v_currRecDepth_2312_);
lean_ctor_set(v___x_2316_, 4, v_maxRecDepth_2313_);
lean_ctor_set(v___x_2316_, 5, v_ref_2315_);
lean_inc_ref(v_stx_2265_);
v___x_2317_ = l_Lean_Macro_expandMacro_x3f(v_stx_2265_, v___x_2316_, v_a_2268_);
if (lean_obj_tag(v___x_2317_) == 0)
{
lean_object* v_a_2318_; 
v_a_2318_ = lean_ctor_get(v___x_2317_, 0);
if (lean_obj_tag(v_a_2318_) == 0)
{
lean_object* v_a_2319_; lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2331_; 
lean_dec_ref_known(v___x_2316_, 6);
v_a_2319_ = lean_ctor_get(v___x_2317_, 1);
v_isSharedCheck_2331_ = !lean_is_exclusive(v___x_2317_);
if (v_isSharedCheck_2331_ == 0)
{
lean_object* v_unused_2332_; 
v_unused_2332_ = lean_ctor_get(v___x_2317_, 0);
lean_dec(v_unused_2332_);
v___x_2321_ = v___x_2317_;
v_isShared_2322_ = v_isSharedCheck_2331_;
goto v_resetjp_2320_;
}
else
{
lean_inc(v_a_2319_);
lean_dec(v___x_2317_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2331_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v___x_2323_; uint8_t v___x_2324_; 
v___x_2323_ = lean_unsigned_to_nat(0u);
v___x_2324_ = lean_nat_dec_eq(v_maxRecDepth_2313_, v___x_2323_);
if (v___x_2324_ == 0)
{
uint8_t v___x_2325_; 
v___x_2325_ = lean_nat_dec_eq(v_currRecDepth_2312_, v_maxRecDepth_2313_);
if (v___x_2325_ == 0)
{
lean_inc_ref(v_args_2271_);
lean_inc(v_kind_2270_);
lean_inc(v_info_2269_);
lean_del_object(v___x_2321_);
lean_dec_ref_known(v_stx_2265_, 3);
v_methods_2274_ = v_methods_2309_;
v_quotContext_2275_ = v_quotContext_2310_;
v_currMacroScope_2276_ = v_currMacroScope_2311_;
v_currRecDepth_2277_ = v_currRecDepth_2312_;
v_maxRecDepth_2278_ = v_maxRecDepth_2313_;
v_ref_2279_ = v_ref_2315_;
v___y_2280_ = v_a_2319_;
goto v___jp_2273_;
}
else
{
lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2329_; 
lean_dec(v_ref_2315_);
lean_dec(v_maxRecDepth_2313_);
lean_dec(v_currRecDepth_2312_);
lean_dec(v_currMacroScope_2311_);
lean_dec(v_quotContext_2310_);
lean_dec(v_methods_2309_);
v___x_2326_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_2327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2327_, 0, v_stx_2265_);
lean_ctor_set(v___x_2327_, 1, v___x_2326_);
if (v_isShared_2322_ == 0)
{
lean_ctor_set_tag(v___x_2321_, 1);
lean_ctor_set(v___x_2321_, 0, v___x_2327_);
v___x_2329_ = v___x_2321_;
goto v_reusejp_2328_;
}
else
{
lean_object* v_reuseFailAlloc_2330_; 
v_reuseFailAlloc_2330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2330_, 0, v___x_2327_);
lean_ctor_set(v_reuseFailAlloc_2330_, 1, v_a_2319_);
v___x_2329_ = v_reuseFailAlloc_2330_;
goto v_reusejp_2328_;
}
v_reusejp_2328_:
{
return v___x_2329_;
}
}
}
else
{
lean_inc_ref(v_args_2271_);
lean_inc(v_kind_2270_);
lean_inc(v_info_2269_);
lean_del_object(v___x_2321_);
lean_dec_ref_known(v_stx_2265_, 3);
v_methods_2274_ = v_methods_2309_;
v_quotContext_2275_ = v_quotContext_2310_;
v_currMacroScope_2276_ = v_currMacroScope_2311_;
v_currRecDepth_2277_ = v_currRecDepth_2312_;
v_maxRecDepth_2278_ = v_maxRecDepth_2313_;
v_ref_2279_ = v_ref_2315_;
v___y_2280_ = v_a_2319_;
goto v___jp_2273_;
}
}
}
else
{
lean_object* v_a_2333_; lean_object* v_val_2334_; lean_object* v___f_2335_; 
lean_inc_ref(v_a_2318_);
lean_dec(v_ref_2315_);
lean_dec(v_maxRecDepth_2313_);
lean_dec(v_currRecDepth_2312_);
lean_dec(v_currMacroScope_2311_);
lean_dec(v_quotContext_2310_);
lean_dec(v_methods_2309_);
lean_dec_ref_known(v_stx_2265_, 3);
v_a_2333_ = lean_ctor_get(v___x_2317_, 1);
lean_inc(v_a_2333_);
lean_dec_ref_known(v___x_2317_, 2);
v_val_2334_ = lean_ctor_get(v_a_2318_, 0);
lean_inc(v_val_2334_);
lean_dec_ref_known(v_a_2318_, 1);
v___f_2335_ = lean_alloc_closure((void*)(l_Lean_expandMacros___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2335_, 0, v___x_2272_);
v_stx_2265_ = v_val_2334_;
v_p_2266_ = v___f_2335_;
v_a_2267_ = v___x_2316_;
v_a_2268_ = v_a_2333_;
goto _start;
}
}
else
{
lean_object* v_a_2337_; lean_object* v_a_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2345_; 
lean_dec_ref_known(v___x_2316_, 6);
lean_dec(v_ref_2315_);
lean_dec(v_maxRecDepth_2313_);
lean_dec(v_currRecDepth_2312_);
lean_dec(v_currMacroScope_2311_);
lean_dec(v_quotContext_2310_);
lean_dec(v_methods_2309_);
lean_dec_ref_known(v_stx_2265_, 3);
v_a_2337_ = lean_ctor_get(v___x_2317_, 0);
v_a_2338_ = lean_ctor_get(v___x_2317_, 1);
v_isSharedCheck_2345_ = !lean_is_exclusive(v___x_2317_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2340_ = v___x_2317_;
v_isShared_2341_ = v_isSharedCheck_2345_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_a_2338_);
lean_inc(v_a_2337_);
lean_dec(v___x_2317_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2345_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
lean_object* v___x_2343_; 
if (v_isShared_2341_ == 0)
{
v___x_2343_ = v___x_2340_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_a_2337_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v_a_2338_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
}
v___jp_2273_:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; size_t v_sz_2284_; size_t v___x_2285_; uint8_t v___x_2286_; lean_object* v___x_2287_; 
v___x_2281_ = lean_unsigned_to_nat(1u);
v___x_2282_ = lean_nat_add(v_currRecDepth_2277_, v___x_2281_);
lean_dec(v_currRecDepth_2277_);
v___x_2283_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2283_, 0, v_methods_2274_);
lean_ctor_set(v___x_2283_, 1, v_quotContext_2275_);
lean_ctor_set(v___x_2283_, 2, v_currMacroScope_2276_);
lean_ctor_set(v___x_2283_, 3, v___x_2282_);
lean_ctor_set(v___x_2283_, 4, v_maxRecDepth_2278_);
lean_ctor_set(v___x_2283_, 5, v_ref_2279_);
v_sz_2284_ = lean_array_size(v_args_2271_);
v___x_2285_ = ((size_t)0ULL);
v___x_2286_ = lean_unbox(v___x_2272_);
v___x_2287_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(v___x_2286_, v_sz_2284_, v___x_2285_, v_args_2271_, v___x_2283_, v___y_2280_);
lean_dec_ref_known(v___x_2283_, 6);
if (lean_obj_tag(v___x_2287_) == 0)
{
lean_object* v_a_2288_; lean_object* v_a_2289_; lean_object* v___x_2291_; uint8_t v_isShared_2292_; uint8_t v_isSharedCheck_2297_; 
v_a_2288_ = lean_ctor_get(v___x_2287_, 0);
v_a_2289_ = lean_ctor_get(v___x_2287_, 1);
v_isSharedCheck_2297_ = !lean_is_exclusive(v___x_2287_);
if (v_isSharedCheck_2297_ == 0)
{
v___x_2291_ = v___x_2287_;
v_isShared_2292_ = v_isSharedCheck_2297_;
goto v_resetjp_2290_;
}
else
{
lean_inc(v_a_2289_);
lean_inc(v_a_2288_);
lean_dec(v___x_2287_);
v___x_2291_ = lean_box(0);
v_isShared_2292_ = v_isSharedCheck_2297_;
goto v_resetjp_2290_;
}
v_resetjp_2290_:
{
lean_object* v___x_2293_; lean_object* v___x_2295_; 
v___x_2293_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2293_, 0, v_info_2269_);
lean_ctor_set(v___x_2293_, 1, v_kind_2270_);
lean_ctor_set(v___x_2293_, 2, v_a_2288_);
if (v_isShared_2292_ == 0)
{
lean_ctor_set(v___x_2291_, 0, v___x_2293_);
v___x_2295_ = v___x_2291_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v___x_2293_);
lean_ctor_set(v_reuseFailAlloc_2296_, 1, v_a_2289_);
v___x_2295_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
return v___x_2295_;
}
}
}
else
{
lean_object* v_a_2298_; lean_object* v_a_2299_; lean_object* v___x_2301_; uint8_t v_isShared_2302_; uint8_t v_isSharedCheck_2306_; 
lean_dec(v_kind_2270_);
lean_dec(v_info_2269_);
v_a_2298_ = lean_ctor_get(v___x_2287_, 0);
v_a_2299_ = lean_ctor_get(v___x_2287_, 1);
v_isSharedCheck_2306_ = !lean_is_exclusive(v___x_2287_);
if (v_isSharedCheck_2306_ == 0)
{
v___x_2301_ = v___x_2287_;
v_isShared_2302_ = v_isSharedCheck_2306_;
goto v_resetjp_2300_;
}
else
{
lean_inc(v_a_2299_);
lean_inc(v_a_2298_);
lean_dec(v___x_2287_);
v___x_2301_ = lean_box(0);
v_isShared_2302_ = v_isSharedCheck_2306_;
goto v_resetjp_2300_;
}
v_resetjp_2300_:
{
lean_object* v___x_2304_; 
if (v_isShared_2302_ == 0)
{
v___x_2304_ = v___x_2301_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2305_; 
v_reuseFailAlloc_2305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2305_, 0, v_a_2298_);
lean_ctor_set(v_reuseFailAlloc_2305_, 1, v_a_2299_);
v___x_2304_ = v_reuseFailAlloc_2305_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
return v___x_2304_;
}
}
}
}
}
else
{
lean_object* v___x_2346_; 
lean_dec_ref(v_a_2267_);
lean_dec_ref(v_p_2266_);
v___x_2346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2346_, 0, v_stx_2265_);
lean_ctor_set(v___x_2346_, 1, v_a_2268_);
return v___x_2346_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(uint8_t v___x_2347_, size_t v_sz_2348_, size_t v_i_2349_, lean_object* v_bs_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_){
_start:
{
uint8_t v___x_2353_; 
v___x_2353_ = lean_usize_dec_lt(v_i_2349_, v_sz_2348_);
if (v___x_2353_ == 0)
{
lean_object* v___x_2354_; 
v___x_2354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2354_, 0, v_bs_2350_);
lean_ctor_set(v___x_2354_, 1, v___y_2352_);
return v___x_2354_;
}
else
{
lean_object* v___x_2355_; lean_object* v___f_2356_; lean_object* v_v_2357_; lean_object* v___x_2358_; 
v___x_2355_ = lean_box(v___x_2347_);
v___f_2356_ = lean_alloc_closure((void*)(l_Lean_expandMacros___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2356_, 0, v___x_2355_);
v_v_2357_ = lean_array_uget_borrowed(v_bs_2350_, v_i_2349_);
lean_inc_ref(v___y_2351_);
lean_inc(v_v_2357_);
v___x_2358_ = l_Lean_expandMacros(v_v_2357_, v___f_2356_, v___y_2351_, v___y_2352_);
if (lean_obj_tag(v___x_2358_) == 0)
{
lean_object* v_a_2359_; lean_object* v_a_2360_; lean_object* v___x_2361_; lean_object* v_bs_x27_2362_; size_t v___x_2363_; size_t v___x_2364_; lean_object* v___x_2365_; 
v_a_2359_ = lean_ctor_get(v___x_2358_, 0);
lean_inc(v_a_2359_);
v_a_2360_ = lean_ctor_get(v___x_2358_, 1);
lean_inc(v_a_2360_);
lean_dec_ref_known(v___x_2358_, 2);
v___x_2361_ = lean_unsigned_to_nat(0u);
v_bs_x27_2362_ = lean_array_uset(v_bs_2350_, v_i_2349_, v___x_2361_);
v___x_2363_ = ((size_t)1ULL);
v___x_2364_ = lean_usize_add(v_i_2349_, v___x_2363_);
v___x_2365_ = lean_array_uset(v_bs_x27_2362_, v_i_2349_, v_a_2359_);
v_i_2349_ = v___x_2364_;
v_bs_2350_ = v___x_2365_;
v___y_2352_ = v_a_2360_;
goto _start;
}
else
{
lean_object* v_a_2367_; lean_object* v_a_2368_; lean_object* v___x_2370_; uint8_t v_isShared_2371_; uint8_t v_isSharedCheck_2375_; 
lean_dec_ref(v_bs_2350_);
v_a_2367_ = lean_ctor_get(v___x_2358_, 0);
v_a_2368_ = lean_ctor_get(v___x_2358_, 1);
v_isSharedCheck_2375_ = !lean_is_exclusive(v___x_2358_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2370_ = v___x_2358_;
v_isShared_2371_ = v_isSharedCheck_2375_;
goto v_resetjp_2369_;
}
else
{
lean_inc(v_a_2368_);
lean_inc(v_a_2367_);
lean_dec(v___x_2358_);
v___x_2370_ = lean_box(0);
v_isShared_2371_ = v_isSharedCheck_2375_;
goto v_resetjp_2369_;
}
v_resetjp_2369_:
{
lean_object* v___x_2373_; 
if (v_isShared_2371_ == 0)
{
v___x_2373_ = v___x_2370_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v_a_2367_);
lean_ctor_set(v_reuseFailAlloc_2374_, 1, v_a_2368_);
v___x_2373_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
return v___x_2373_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0___boxed(lean_object* v___x_2376_, lean_object* v_sz_2377_, lean_object* v_i_2378_, lean_object* v_bs_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_){
_start:
{
uint8_t v___x_1916__boxed_2382_; size_t v_sz_boxed_2383_; size_t v_i_boxed_2384_; lean_object* v_res_2385_; 
v___x_1916__boxed_2382_ = lean_unbox(v___x_2376_);
v_sz_boxed_2383_ = lean_unbox_usize(v_sz_2377_);
lean_dec(v_sz_2377_);
v_i_boxed_2384_ = lean_unbox_usize(v_i_2378_);
lean_dec(v_i_2378_);
v_res_2385_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(v___x_1916__boxed_2382_, v_sz_boxed_2383_, v_i_boxed_2384_, v_bs_2379_, v___y_2380_, v___y_2381_);
lean_dec_ref(v___y_2380_);
return v_res_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom(lean_object* v_src_2386_, lean_object* v_val_2387_, uint8_t v_canonical_2388_){
_start:
{
lean_object* v___x_2389_; uint8_t v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; 
v___x_2389_ = l_Lean_SourceInfo_fromRef(v_src_2386_, v_canonical_2388_);
v___x_2390_ = 1;
lean_inc(v_val_2387_);
v___x_2391_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_2387_, v___x_2390_);
v___x_2392_ = lean_unsigned_to_nat(0u);
v___x_2393_ = lean_string_utf8_byte_size(v___x_2391_);
v___x_2394_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2394_, 0, v___x_2391_);
lean_ctor_set(v___x_2394_, 1, v___x_2392_);
lean_ctor_set(v___x_2394_, 2, v___x_2393_);
v___x_2395_ = lean_box(0);
v___x_2396_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2389_);
lean_ctor_set(v___x_2396_, 1, v___x_2394_);
lean_ctor_set(v___x_2396_, 2, v_val_2387_);
lean_ctor_set(v___x_2396_, 3, v___x_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom___boxed(lean_object* v_src_2397_, lean_object* v_val_2398_, lean_object* v_canonical_2399_){
_start:
{
uint8_t v_canonical_boxed_2400_; lean_object* v_res_2401_; 
v_canonical_boxed_2400_ = lean_unbox(v_canonical_2399_);
v_res_2401_ = l_Lean_mkIdentFrom(v_src_2397_, v_val_2398_, v_canonical_boxed_2400_);
lean_dec(v_src_2397_);
return v_res_2401_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom(lean_object* v_src_2417_, lean_object* v_text_2418_, uint8_t v_canonical_2419_){
_start:
{
lean_object* v_info_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v_body_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; 
v_info_2420_ = l_Lean_SourceInfo_fromRef(v_src_2417_, v_canonical_2419_);
v___x_2421_ = lean_box(2);
v___x_2422_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__2));
lean_inc_n(v_info_2420_, 2);
v___x_2423_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2423_, 0, v_info_2420_);
lean_ctor_set(v___x_2423_, 1, v_text_2418_);
v___x_2424_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__3));
v___x_2425_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2425_, 0, v_info_2420_);
lean_ctor_set(v___x_2425_, 1, v___x_2424_);
v___x_2426_ = lean_unsigned_to_nat(2u);
v___x_2427_ = lean_mk_empty_array_with_capacity(v___x_2426_);
lean_inc_ref(v___x_2427_);
v___x_2428_ = lean_array_push(v___x_2427_, v___x_2423_);
v___x_2429_ = lean_array_push(v___x_2428_, v___x_2425_);
v_body_2430_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_body_2430_, 0, v___x_2421_);
lean_ctor_set(v_body_2430_, 1, v___x_2422_);
lean_ctor_set(v_body_2430_, 2, v___x_2429_);
v___x_2431_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__5));
v___x_2432_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__6));
v___x_2433_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2433_, 0, v_info_2420_);
lean_ctor_set(v___x_2433_, 1, v___x_2432_);
v___x_2434_ = lean_array_push(v___x_2427_, v___x_2433_);
v___x_2435_ = lean_array_push(v___x_2434_, v_body_2430_);
v___x_2436_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2436_, 0, v___x_2421_);
lean_ctor_set(v___x_2436_, 1, v___x_2431_);
lean_ctor_set(v___x_2436_, 2, v___x_2435_);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom___boxed(lean_object* v_src_2437_, lean_object* v_text_2438_, lean_object* v_canonical_2439_){
_start:
{
uint8_t v_canonical_boxed_2440_; lean_object* v_res_2441_; 
v_canonical_boxed_2440_ = lean_unbox(v_canonical_2439_);
v_res_2441_ = l_Lean_mkMarkdownDocCommentFrom(v_src_2437_, v_text_2438_, v_canonical_boxed_2440_);
lean_dec(v_src_2437_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocComment(lean_object* v_text_2442_){
_start:
{
lean_object* v___x_2443_; uint8_t v___x_2444_; lean_object* v___x_2445_; 
v___x_2443_ = lean_box(0);
v___x_2444_ = 0;
v___x_2445_ = l_Lean_mkMarkdownDocCommentFrom(v___x_2443_, v_text_2442_, v___x_2444_);
return v___x_2445_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0(lean_object* v_val_2446_, uint8_t v_canonical_2447_, lean_object* v_toPure_2448_, lean_object* v_____do__lift_2449_){
_start:
{
lean_object* v___x_2450_; lean_object* v___x_2451_; 
v___x_2450_ = l_Lean_mkIdentFrom(v_____do__lift_2449_, v_val_2446_, v_canonical_2447_);
v___x_2451_ = lean_apply_2(v_toPure_2448_, lean_box(0), v___x_2450_);
return v___x_2451_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0___boxed(lean_object* v_val_2452_, lean_object* v_canonical_2453_, lean_object* v_toPure_2454_, lean_object* v_____do__lift_2455_){
_start:
{
uint8_t v_canonical_boxed_2456_; lean_object* v_res_2457_; 
v_canonical_boxed_2456_ = lean_unbox(v_canonical_2453_);
v_res_2457_ = l_Lean_mkIdentFromRef___redArg___lam__0(v_val_2452_, v_canonical_boxed_2456_, v_toPure_2454_, v_____do__lift_2455_);
lean_dec(v_____do__lift_2455_);
return v_res_2457_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg(lean_object* v_inst_2458_, lean_object* v_inst_2459_, lean_object* v_val_2460_, uint8_t v_canonical_2461_){
_start:
{
lean_object* v_toApplicative_2462_; lean_object* v_toBind_2463_; lean_object* v_getRef_2464_; lean_object* v_toPure_2465_; lean_object* v___x_2466_; lean_object* v___f_2467_; lean_object* v___x_2468_; 
v_toApplicative_2462_ = lean_ctor_get(v_inst_2458_, 0);
lean_inc_ref(v_toApplicative_2462_);
v_toBind_2463_ = lean_ctor_get(v_inst_2458_, 1);
lean_inc(v_toBind_2463_);
lean_dec_ref(v_inst_2458_);
v_getRef_2464_ = lean_ctor_get(v_inst_2459_, 0);
lean_inc(v_getRef_2464_);
lean_dec_ref(v_inst_2459_);
v_toPure_2465_ = lean_ctor_get(v_toApplicative_2462_, 1);
lean_inc(v_toPure_2465_);
lean_dec_ref(v_toApplicative_2462_);
v___x_2466_ = lean_box(v_canonical_2461_);
v___f_2467_ = lean_alloc_closure((void*)(l_Lean_mkIdentFromRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2467_, 0, v_val_2460_);
lean_closure_set(v___f_2467_, 1, v___x_2466_);
lean_closure_set(v___f_2467_, 2, v_toPure_2465_);
v___x_2468_ = lean_apply_4(v_toBind_2463_, lean_box(0), lean_box(0), v_getRef_2464_, v___f_2467_);
return v___x_2468_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___boxed(lean_object* v_inst_2469_, lean_object* v_inst_2470_, lean_object* v_val_2471_, lean_object* v_canonical_2472_){
_start:
{
uint8_t v_canonical_boxed_2473_; lean_object* v_res_2474_; 
v_canonical_boxed_2473_ = lean_unbox(v_canonical_2472_);
v_res_2474_ = l_Lean_mkIdentFromRef___redArg(v_inst_2469_, v_inst_2470_, v_val_2471_, v_canonical_boxed_2473_);
return v_res_2474_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef(lean_object* v_m_2475_, lean_object* v_inst_2476_, lean_object* v_inst_2477_, lean_object* v_val_2478_, uint8_t v_canonical_2479_){
_start:
{
lean_object* v___x_2480_; 
v___x_2480_ = l_Lean_mkIdentFromRef___redArg(v_inst_2476_, v_inst_2477_, v_val_2478_, v_canonical_2479_);
return v___x_2480_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___boxed(lean_object* v_m_2481_, lean_object* v_inst_2482_, lean_object* v_inst_2483_, lean_object* v_val_2484_, lean_object* v_canonical_2485_){
_start:
{
uint8_t v_canonical_boxed_2486_; lean_object* v_res_2487_; 
v_canonical_boxed_2486_ = lean_unbox(v_canonical_2485_);
v_res_2487_ = l_Lean_mkIdentFromRef(v_m_2481_, v_inst_2482_, v_inst_2483_, v_val_2484_, v_canonical_boxed_2486_);
return v_res_2487_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom(lean_object* v_src_2491_, lean_object* v_c_2492_, uint8_t v_canonical_2493_){
_start:
{
lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v_id_2496_; lean_object* v___x_2497_; uint8_t v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; 
v___x_2494_ = ((lean_object*)(l_Lean_mkCIdentFrom___closed__1));
v___x_2495_ = lean_unsigned_to_nat(0u);
lean_inc(v_c_2492_);
v_id_2496_ = l_Lean_addMacroScope(v___x_2494_, v_c_2492_, v___x_2495_);
v___x_2497_ = l_Lean_SourceInfo_fromRef(v_src_2491_, v_canonical_2493_);
v___x_2498_ = 1;
lean_inc(v_id_2496_);
v___x_2499_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_id_2496_, v___x_2498_);
v___x_2500_ = lean_string_utf8_byte_size(v___x_2499_);
v___x_2501_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2499_);
lean_ctor_set(v___x_2501_, 1, v___x_2495_);
lean_ctor_set(v___x_2501_, 2, v___x_2500_);
v___x_2502_ = lean_box(0);
v___x_2503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2503_, 0, v_c_2492_);
lean_ctor_set(v___x_2503_, 1, v___x_2502_);
v___x_2504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2503_);
lean_ctor_set(v___x_2504_, 1, v___x_2502_);
v___x_2505_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2497_);
lean_ctor_set(v___x_2505_, 1, v___x_2501_);
lean_ctor_set(v___x_2505_, 2, v_id_2496_);
lean_ctor_set(v___x_2505_, 3, v___x_2504_);
return v___x_2505_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom___boxed(lean_object* v_src_2506_, lean_object* v_c_2507_, lean_object* v_canonical_2508_){
_start:
{
uint8_t v_canonical_boxed_2509_; lean_object* v_res_2510_; 
v_canonical_boxed_2509_ = lean_unbox(v_canonical_2508_);
v_res_2510_ = l_Lean_mkCIdentFrom(v_src_2506_, v_c_2507_, v_canonical_boxed_2509_);
lean_dec(v_src_2506_);
return v_res_2510_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0(lean_object* v_c_2511_, uint8_t v_canonical_2512_, lean_object* v_toPure_2513_, lean_object* v_____do__lift_2514_){
_start:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2515_ = l_Lean_mkCIdentFrom(v_____do__lift_2514_, v_c_2511_, v_canonical_2512_);
v___x_2516_ = lean_apply_2(v_toPure_2513_, lean_box(0), v___x_2515_);
return v___x_2516_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0___boxed(lean_object* v_c_2517_, lean_object* v_canonical_2518_, lean_object* v_toPure_2519_, lean_object* v_____do__lift_2520_){
_start:
{
uint8_t v_canonical_boxed_2521_; lean_object* v_res_2522_; 
v_canonical_boxed_2521_ = lean_unbox(v_canonical_2518_);
v_res_2522_ = l_Lean_mkCIdentFromRef___redArg___lam__0(v_c_2517_, v_canonical_boxed_2521_, v_toPure_2519_, v_____do__lift_2520_);
lean_dec(v_____do__lift_2520_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg(lean_object* v_inst_2523_, lean_object* v_inst_2524_, lean_object* v_c_2525_, uint8_t v_canonical_2526_){
_start:
{
lean_object* v_toApplicative_2527_; lean_object* v_toBind_2528_; lean_object* v_getRef_2529_; lean_object* v_toPure_2530_; lean_object* v___x_2531_; lean_object* v___f_2532_; lean_object* v___x_2533_; 
v_toApplicative_2527_ = lean_ctor_get(v_inst_2523_, 0);
lean_inc_ref(v_toApplicative_2527_);
v_toBind_2528_ = lean_ctor_get(v_inst_2523_, 1);
lean_inc(v_toBind_2528_);
lean_dec_ref(v_inst_2523_);
v_getRef_2529_ = lean_ctor_get(v_inst_2524_, 0);
lean_inc(v_getRef_2529_);
lean_dec_ref(v_inst_2524_);
v_toPure_2530_ = lean_ctor_get(v_toApplicative_2527_, 1);
lean_inc(v_toPure_2530_);
lean_dec_ref(v_toApplicative_2527_);
v___x_2531_ = lean_box(v_canonical_2526_);
v___f_2532_ = lean_alloc_closure((void*)(l_Lean_mkCIdentFromRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2532_, 0, v_c_2525_);
lean_closure_set(v___f_2532_, 1, v___x_2531_);
lean_closure_set(v___f_2532_, 2, v_toPure_2530_);
v___x_2533_ = lean_apply_4(v_toBind_2528_, lean_box(0), lean_box(0), v_getRef_2529_, v___f_2532_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___boxed(lean_object* v_inst_2534_, lean_object* v_inst_2535_, lean_object* v_c_2536_, lean_object* v_canonical_2537_){
_start:
{
uint8_t v_canonical_boxed_2538_; lean_object* v_res_2539_; 
v_canonical_boxed_2538_ = lean_unbox(v_canonical_2537_);
v_res_2539_ = l_Lean_mkCIdentFromRef___redArg(v_inst_2534_, v_inst_2535_, v_c_2536_, v_canonical_boxed_2538_);
return v_res_2539_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef(lean_object* v_m_2540_, lean_object* v_inst_2541_, lean_object* v_inst_2542_, lean_object* v_c_2543_, uint8_t v_canonical_2544_){
_start:
{
lean_object* v___x_2545_; 
v___x_2545_ = l_Lean_mkCIdentFromRef___redArg(v_inst_2541_, v_inst_2542_, v_c_2543_, v_canonical_2544_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___boxed(lean_object* v_m_2546_, lean_object* v_inst_2547_, lean_object* v_inst_2548_, lean_object* v_c_2549_, lean_object* v_canonical_2550_){
_start:
{
uint8_t v_canonical_boxed_2551_; lean_object* v_res_2552_; 
v_canonical_boxed_2551_ = lean_unbox(v_canonical_2550_);
v_res_2552_ = l_Lean_mkCIdentFromRef(v_m_2546_, v_inst_2547_, v_inst_2548_, v_c_2549_, v_canonical_boxed_2551_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdent(lean_object* v_c_2553_){
_start:
{
lean_object* v___x_2554_; uint8_t v___x_2555_; lean_object* v___x_2556_; 
v___x_2554_ = lean_box(0);
v___x_2555_ = 0;
v___x_2556_ = l_Lean_mkCIdentFrom(v___x_2554_, v_c_2553_, v___x_2555_);
return v___x_2556_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdent(lean_object* v_val_2557_){
_start:
{
lean_object* v___x_2558_; uint8_t v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2558_ = lean_box(2);
v___x_2559_ = 1;
lean_inc(v_val_2557_);
v___x_2560_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_2557_, v___x_2559_);
v___x_2561_ = lean_unsigned_to_nat(0u);
v___x_2562_ = lean_string_utf8_byte_size(v___x_2560_);
v___x_2563_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2563_, 0, v___x_2560_);
lean_ctor_set(v___x_2563_, 1, v___x_2561_);
lean_ctor_set(v___x_2563_, 2, v___x_2562_);
v___x_2564_ = lean_box(0);
v___x_2565_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2558_);
lean_ctor_set(v___x_2565_, 1, v___x_2563_);
lean_ctor_set(v___x_2565_, 2, v_val_2557_);
lean_ctor_set(v___x_2565_, 3, v___x_2564_);
return v___x_2565_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkGroupNode(lean_object* v_args_2569_){
_start:
{
lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; 
v___x_2570_ = ((lean_object*)(l_Lean_mkGroupNode___closed__1));
v___x_2571_ = lean_box(2);
v___x_2572_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2572_, 0, v___x_2571_);
lean_ctor_set(v___x_2572_, 1, v___x_2570_);
lean_ctor_set(v___x_2572_, 2, v_args_2569_);
return v___x_2572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(lean_object* v_sep_2573_, lean_object* v_as_2574_, size_t v_sz_2575_, size_t v_i_2576_, lean_object* v_b_2577_){
_start:
{
uint8_t v___x_2578_; 
v___x_2578_ = lean_usize_dec_lt(v_i_2576_, v_sz_2575_);
if (v___x_2578_ == 0)
{
lean_dec(v_sep_2573_);
return v_b_2577_;
}
else
{
lean_object* v_fst_2579_; lean_object* v_snd_2580_; lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2600_; 
v_fst_2579_ = lean_ctor_get(v_b_2577_, 0);
v_snd_2580_ = lean_ctor_get(v_b_2577_, 1);
v_isSharedCheck_2600_ = !lean_is_exclusive(v_b_2577_);
if (v_isSharedCheck_2600_ == 0)
{
v___x_2582_ = v_b_2577_;
v_isShared_2583_ = v_isSharedCheck_2600_;
goto v_resetjp_2581_;
}
else
{
lean_inc(v_snd_2580_);
lean_inc(v_fst_2579_);
lean_dec(v_b_2577_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2600_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
lean_object* v_r_2585_; lean_object* v_i_2594_; lean_object* v_a_2595_; uint8_t v___x_2596_; 
v_i_2594_ = lean_unsigned_to_nat(0u);
v_a_2595_ = lean_array_uget_borrowed(v_as_2574_, v_i_2576_);
v___x_2596_ = lean_nat_dec_lt(v_i_2594_, v_fst_2579_);
if (v___x_2596_ == 0)
{
lean_object* v___x_2597_; 
lean_inc(v_a_2595_);
v___x_2597_ = lean_array_push(v_snd_2580_, v_a_2595_);
v_r_2585_ = v___x_2597_;
goto v___jp_2584_;
}
else
{
lean_object* v___x_2598_; lean_object* v___x_2599_; 
lean_inc(v_sep_2573_);
v___x_2598_ = lean_array_push(v_snd_2580_, v_sep_2573_);
lean_inc(v_a_2595_);
v___x_2599_ = lean_array_push(v___x_2598_, v_a_2595_);
v_r_2585_ = v___x_2599_;
goto v___jp_2584_;
}
v___jp_2584_:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2589_; 
v___x_2586_ = lean_unsigned_to_nat(1u);
v___x_2587_ = lean_nat_add(v_fst_2579_, v___x_2586_);
lean_dec(v_fst_2579_);
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 1, v_r_2585_);
lean_ctor_set(v___x_2582_, 0, v___x_2587_);
v___x_2589_ = v___x_2582_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2593_, 1, v_r_2585_);
v___x_2589_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
size_t v___x_2590_; size_t v___x_2591_; 
v___x_2590_ = ((size_t)1ULL);
v___x_2591_ = lean_usize_add(v_i_2576_, v___x_2590_);
v_i_2576_ = v___x_2591_;
v_b_2577_ = v___x_2589_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0___boxed(lean_object* v_sep_2601_, lean_object* v_as_2602_, lean_object* v_sz_2603_, lean_object* v_i_2604_, lean_object* v_b_2605_){
_start:
{
size_t v_sz_boxed_2606_; size_t v_i_boxed_2607_; lean_object* v_res_2608_; 
v_sz_boxed_2606_ = lean_unbox_usize(v_sz_2603_);
lean_dec(v_sz_2603_);
v_i_boxed_2607_ = lean_unbox_usize(v_i_2604_);
lean_dec(v_i_2604_);
v_res_2608_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(v_sep_2601_, v_as_2602_, v_sz_boxed_2606_, v_i_boxed_2607_, v_b_2605_);
lean_dec_ref(v_as_2602_);
return v_res_2608_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSepArray(lean_object* v_as_2614_, lean_object* v_sep_2615_){
_start:
{
lean_object* v___x_2616_; size_t v_sz_2617_; size_t v___x_2618_; lean_object* v___x_2619_; lean_object* v_snd_2620_; 
v___x_2616_ = ((lean_object*)(l_Lean_mkSepArray___closed__1));
v_sz_2617_ = lean_array_size(v_as_2614_);
v___x_2618_ = ((size_t)0ULL);
v___x_2619_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(v_sep_2615_, v_as_2614_, v_sz_2617_, v___x_2618_, v___x_2616_);
v_snd_2620_ = lean_ctor_get(v___x_2619_, 1);
lean_inc(v_snd_2620_);
lean_dec_ref(v___x_2619_);
return v_snd_2620_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSepArray___boxed(lean_object* v_as_2621_, lean_object* v_sep_2622_){
_start:
{
lean_object* v_res_2623_; 
v_res_2623_ = l_Lean_mkSepArray(v_as_2621_, v_sep_2622_);
lean_dec_ref(v_as_2621_);
return v_res_2623_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkOptionalNode(lean_object* v_arg_2631_){
_start:
{
if (lean_obj_tag(v_arg_2631_) == 0)
{
lean_object* v___x_2632_; 
v___x_2632_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__2));
return v___x_2632_;
}
else
{
lean_object* v_val_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; 
v_val_2633_ = lean_ctor_get(v_arg_2631_, 0);
lean_inc(v_val_2633_);
lean_dec_ref_known(v_arg_2631_, 1);
v___x_2634_ = lean_unsigned_to_nat(1u);
v___x_2635_ = lean_mk_empty_array_with_capacity(v___x_2634_);
v___x_2636_ = lean_array_push(v___x_2635_, v_val_2633_);
v___x_2637_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2638_ = lean_box(2);
v___x_2639_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2638_);
lean_ctor_set(v___x_2639_, 1, v___x_2637_);
lean_ctor_set(v___x_2639_, 2, v___x_2636_);
return v___x_2639_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkHole(lean_object* v_ref_2646_, uint8_t v_canonical_2647_){
_start:
{
lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; 
v___x_2648_ = ((lean_object*)(l_Lean_mkHole___closed__1));
v___x_2649_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0));
v___x_2650_ = l_Lean_mkAtomFrom(v_ref_2646_, v___x_2649_, v_canonical_2647_);
v___x_2651_ = lean_unsigned_to_nat(1u);
v___x_2652_ = lean_mk_empty_array_with_capacity(v___x_2651_);
v___x_2653_ = lean_array_push(v___x_2652_, v___x_2650_);
v___x_2654_ = lean_box(2);
v___x_2655_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2655_, 0, v___x_2654_);
lean_ctor_set(v___x_2655_, 1, v___x_2648_);
lean_ctor_set(v___x_2655_, 2, v___x_2653_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHole___boxed(lean_object* v_ref_2656_, lean_object* v_canonical_2657_){
_start:
{
uint8_t v_canonical_boxed_2658_; lean_object* v_res_2659_; 
v_canonical_boxed_2658_ = lean_unbox(v_canonical_2657_);
v_res_2659_ = l_Lean_mkHole(v_ref_2656_, v_canonical_boxed_2658_);
lean_dec(v_ref_2656_);
return v_res_2659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep(lean_object* v_a_2660_, lean_object* v_sep_2661_){
_start:
{
lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; 
v___x_2662_ = l_Lean_mkSepArray(v_a_2660_, v_sep_2661_);
v___x_2663_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2664_ = lean_box(2);
v___x_2665_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2665_, 0, v___x_2664_);
lean_ctor_set(v___x_2665_, 1, v___x_2663_);
lean_ctor_set(v___x_2665_, 2, v___x_2662_);
return v___x_2665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep___boxed(lean_object* v_a_2666_, lean_object* v_sep_2667_){
_start:
{
lean_object* v_res_2668_; 
v_res_2668_ = l_Lean_Syntax_mkSep(v_a_2666_, v_sep_2667_);
lean_dec_ref(v_a_2666_);
return v_res_2668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object* v_sep_2675_, lean_object* v_elems_2676_){
_start:
{
uint8_t v___x_2677_; 
lean_inc_ref(v_sep_2675_);
v___x_2677_ = lean_string_isempty(v_sep_2675_);
if (v___x_2677_ == 0)
{
lean_object* v___x_2678_; lean_object* v___x_2679_; 
v___x_2678_ = l_Lean_mkAtom(v_sep_2675_);
v___x_2679_ = l_Lean_mkSepArray(v_elems_2676_, v___x_2678_);
return v___x_2679_;
}
else
{
lean_object* v___x_2680_; lean_object* v___x_2681_; 
lean_dec_ref(v_sep_2675_);
v___x_2680_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__1));
v___x_2681_ = l_Lean_mkSepArray(v_elems_2676_, v___x_2680_);
return v___x_2681_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems___boxed(lean_object* v_sep_2682_, lean_object* v_elems_2683_){
_start:
{
lean_object* v_res_2684_; 
v_res_2684_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2682_, v_elems_2683_);
lean_dec_ref(v_elems_2683_);
return v_res_2684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(lean_object* v_elems_2685_, lean_object* v_toPure_2686_, lean_object* v_sep_2687_, lean_object* v_ref_2688_){
_start:
{
lean_object* v___y_2690_; uint8_t v___x_2693_; 
lean_inc_ref(v_sep_2687_);
v___x_2693_ = lean_string_isempty(v_sep_2687_);
if (v___x_2693_ == 0)
{
lean_object* v___x_2694_; 
v___x_2694_ = l_Lean_mkAtomFrom(v_ref_2688_, v_sep_2687_, v___x_2693_);
v___y_2690_ = v___x_2694_;
goto v___jp_2689_;
}
else
{
lean_object* v___x_2695_; 
lean_dec_ref(v_sep_2687_);
v___x_2695_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__1));
v___y_2690_ = v___x_2695_;
goto v___jp_2689_;
}
v___jp_2689_:
{
lean_object* v___x_2691_; lean_object* v___x_2692_; 
v___x_2691_ = l_Lean_mkSepArray(v_elems_2685_, v___y_2690_);
v___x_2692_ = lean_apply_2(v_toPure_2686_, lean_box(0), v___x_2691_);
return v___x_2692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed(lean_object* v_elems_2696_, lean_object* v_toPure_2697_, lean_object* v_sep_2698_, lean_object* v_ref_2699_){
_start:
{
lean_object* v_res_2700_; 
v_res_2700_ = l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(v_elems_2696_, v_toPure_2697_, v_sep_2698_, v_ref_2699_);
lean_dec(v_ref_2699_);
lean_dec_ref(v_elems_2696_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(lean_object* v_inst_2701_, lean_object* v_inst_2702_, lean_object* v_sep_2703_, lean_object* v_elems_2704_){
_start:
{
lean_object* v_toApplicative_2705_; lean_object* v_toBind_2706_; lean_object* v_getRef_2707_; lean_object* v_toPure_2708_; lean_object* v___f_2709_; lean_object* v___x_2710_; 
v_toApplicative_2705_ = lean_ctor_get(v_inst_2701_, 0);
lean_inc_ref(v_toApplicative_2705_);
v_toBind_2706_ = lean_ctor_get(v_inst_2701_, 1);
lean_inc(v_toBind_2706_);
lean_dec_ref(v_inst_2701_);
v_getRef_2707_ = lean_ctor_get(v_inst_2702_, 0);
lean_inc(v_getRef_2707_);
lean_dec_ref(v_inst_2702_);
v_toPure_2708_ = lean_ctor_get(v_toApplicative_2705_, 1);
lean_inc(v_toPure_2708_);
lean_dec_ref(v_toApplicative_2705_);
v___f_2709_ = lean_alloc_closure((void*)(l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2709_, 0, v_elems_2704_);
lean_closure_set(v___f_2709_, 1, v_toPure_2708_);
lean_closure_set(v___f_2709_, 2, v_sep_2703_);
v___x_2710_ = lean_apply_4(v_toBind_2706_, lean_box(0), lean_box(0), v_getRef_2707_, v___f_2709_);
return v___x_2710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef(lean_object* v_m_2711_, lean_object* v_inst_2712_, lean_object* v_inst_2713_, lean_object* v_sep_2714_, lean_object* v_elems_2715_){
_start:
{
lean_object* v___x_2716_; 
v___x_2716_ = l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(v_inst_2712_, v_inst_2713_, v_sep_2714_, v_elems_2715_);
return v___x_2716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg(lean_object* v_sep_2717_, lean_object* v_elems_2718_){
_start:
{
lean_object* v___x_2719_; 
v___x_2719_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2717_, v_elems_2718_);
return v___x_2719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg___boxed(lean_object* v_sep_2720_, lean_object* v_elems_2721_){
_start:
{
lean_object* v_res_2722_; 
v_res_2722_ = l_Lean_Syntax_TSepArray_ofElems___redArg(v_sep_2720_, v_elems_2721_);
lean_dec_ref(v_elems_2721_);
return v_res_2722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems(lean_object* v_k_2723_, lean_object* v_sep_2724_, lean_object* v_elems_2725_){
_start:
{
lean_object* v___x_2726_; 
v___x_2726_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2724_, v_elems_2725_);
return v___x_2726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___boxed(lean_object* v_k_2727_, lean_object* v_sep_2728_, lean_object* v_elems_2729_){
_start:
{
lean_object* v_res_2730_; 
v_res_2730_ = l_Lean_Syntax_TSepArray_ofElems(v_k_2727_, v_sep_2728_, v_elems_2729_);
lean_dec_ref(v_elems_2729_);
lean_dec(v_k_2727_);
return v_res_2730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayTSepArray(lean_object* v_k_2731_, lean_object* v_sep_2732_){
_start:
{
lean_object* v___x_2733_; 
v___x_2733_ = lean_alloc_closure((void*)(l_Lean_Syntax_TSepArray_ofElems___boxed), 3, 2);
lean_closure_set(v___x_2733_, 0, v_k_2731_);
lean_closure_set(v___x_2733_, 1, v_sep_2732_);
return v___x_2733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkApp(lean_object* v_fn_2740_, lean_object* v_x_2741_){
_start:
{
lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v___x_2744_; 
v___x_2742_ = lean_array_get_size(v_x_2741_);
v___x_2743_ = lean_unsigned_to_nat(0u);
v___x_2744_ = lean_nat_dec_eq(v___x_2742_, v___x_2743_);
if (v___x_2744_ == 0)
{
lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; 
v___x_2745_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_2746_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2747_ = lean_box(2);
v___x_2748_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2748_, 0, v___x_2747_);
lean_ctor_set(v___x_2748_, 1, v___x_2746_);
lean_ctor_set(v___x_2748_, 2, v_x_2741_);
v___x_2749_ = lean_unsigned_to_nat(2u);
v___x_2750_ = lean_mk_empty_array_with_capacity(v___x_2749_);
v___x_2751_ = lean_array_push(v___x_2750_, v_fn_2740_);
v___x_2752_ = lean_array_push(v___x_2751_, v___x_2748_);
v___x_2753_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2753_, 0, v___x_2747_);
lean_ctor_set(v___x_2753_, 1, v___x_2745_);
lean_ctor_set(v___x_2753_, 2, v___x_2752_);
return v___x_2753_;
}
else
{
lean_dec_ref(v_x_2741_);
return v_fn_2740_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCApp(lean_object* v_fn_2754_, lean_object* v_args_2755_){
_start:
{
lean_object* v___x_2756_; lean_object* v___x_2757_; 
v___x_2756_ = l_Lean_mkCIdent(v_fn_2754_);
v___x_2757_ = l_Lean_Syntax_mkApp(v___x_2756_, v_args_2755_);
return v___x_2757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkLit(lean_object* v_kind_2758_, lean_object* v_val_2759_, lean_object* v_info_2760_){
_start:
{
lean_object* v_atom_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; 
v_atom_2761_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_2761_, 0, v_info_2760_);
lean_ctor_set(v_atom_2761_, 1, v_val_2759_);
v___x_2762_ = lean_unsigned_to_nat(1u);
v___x_2763_ = lean_mk_empty_array_with_capacity(v___x_2762_);
v___x_2764_ = lean_array_push(v___x_2763_, v_atom_2761_);
v___x_2765_ = lean_box(2);
v___x_2766_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2765_);
lean_ctor_set(v___x_2766_, 1, v_kind_2758_);
lean_ctor_set(v___x_2766_, 2, v___x_2764_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit(uint32_t v_val_2770_, lean_object* v_info_2771_){
_start:
{
lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
v___x_2772_ = ((lean_object*)(l_Lean_Syntax_mkCharLit___closed__1));
v___x_2773_ = l_Char_quote(v_val_2770_);
v___x_2774_ = l_Lean_Syntax_mkLit(v___x_2772_, v___x_2773_, v_info_2771_);
return v___x_2774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit___boxed(lean_object* v_val_2775_, lean_object* v_info_2776_){
_start:
{
uint32_t v_val_boxed_2777_; lean_object* v_res_2778_; 
v_val_boxed_2777_ = lean_unbox_uint32(v_val_2775_);
lean_dec(v_val_2775_);
v_res_2778_ = l_Lean_Syntax_mkCharLit(v_val_boxed_2777_, v_info_2776_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkStrLit(lean_object* v_val_2782_, lean_object* v_info_2783_){
_start:
{
lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; 
v___x_2784_ = ((lean_object*)(l_Lean_Syntax_mkStrLit___closed__1));
v___x_2785_ = l_String_quote(v_val_2782_);
v___x_2786_ = l_Lean_Syntax_mkLit(v___x_2784_, v___x_2785_, v_info_2783_);
return v___x_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNumLit(lean_object* v_val_2790_, lean_object* v_info_2791_){
_start:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; 
v___x_2792_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_2793_ = l_Lean_Syntax_mkLit(v___x_2792_, v_val_2790_, v_info_2791_);
return v___x_2793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit(lean_object* v_val_2794_, lean_object* v_info_2795_){
_start:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; 
v___x_2796_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_2797_ = l_Nat_reprFast(v_val_2794_);
v___x_2798_ = l_Lean_Syntax_mkLit(v___x_2796_, v___x_2797_, v_info_2795_);
return v___x_2798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit___boxed(lean_object* v_val_2799_, lean_object* v_info_2800_){
_start:
{
lean_object* v_res_2801_; 
v_res_2801_ = l_Lean_Syntax_mkNatLit(v_val_2799_, v_info_2800_);
lean_dec(v_val_2799_);
return v_res_2801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkScientificLit(lean_object* v_val_2805_, lean_object* v_info_2806_){
_start:
{
lean_object* v___x_2807_; lean_object* v___x_2808_; 
v___x_2807_ = ((lean_object*)(l_Lean_Syntax_mkScientificLit___closed__1));
v___x_2808_ = l_Lean_Syntax_mkLit(v___x_2807_, v_val_2805_, v_info_2806_);
return v___x_2808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNameLit(lean_object* v_val_2812_, lean_object* v_info_2813_){
_start:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; 
v___x_2814_ = ((lean_object*)(l_Lean_Syntax_mkNameLit___closed__1));
v___x_2815_ = l_Lean_Syntax_mkLit(v___x_2814_, v_val_2812_, v_info_2813_);
return v___x_2815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(lean_object* v_s_2816_, lean_object* v_i_2817_, lean_object* v_val_2818_){
_start:
{
uint8_t v___x_2819_; 
v___x_2819_ = lean_string_utf8_at_end(v_s_2816_, v_i_2817_);
if (v___x_2819_ == 0)
{
uint32_t v_c_2820_; uint32_t v___x_2821_; uint8_t v___x_2822_; 
v_c_2820_ = lean_string_utf8_get(v_s_2816_, v_i_2817_);
v___x_2821_ = 48;
v___x_2822_ = lean_uint32_dec_eq(v_c_2820_, v___x_2821_);
if (v___x_2822_ == 0)
{
uint32_t v___x_2823_; uint8_t v___x_2824_; 
v___x_2823_ = 49;
v___x_2824_ = lean_uint32_dec_eq(v_c_2820_, v___x_2823_);
if (v___x_2824_ == 0)
{
uint32_t v___x_2825_; uint8_t v___x_2826_; 
v___x_2825_ = 95;
v___x_2826_ = lean_uint32_dec_eq(v_c_2820_, v___x_2825_);
if (v___x_2826_ == 0)
{
lean_object* v___x_2827_; 
lean_dec(v_val_2818_);
lean_dec(v_i_2817_);
v___x_2827_ = lean_box(0);
return v___x_2827_;
}
else
{
lean_object* v___x_2828_; 
v___x_2828_ = lean_string_utf8_next(v_s_2816_, v_i_2817_);
lean_dec(v_i_2817_);
v_i_2817_ = v___x_2828_;
goto _start;
}
}
else
{
lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
v___x_2830_ = lean_string_utf8_next(v_s_2816_, v_i_2817_);
lean_dec(v_i_2817_);
v___x_2831_ = lean_unsigned_to_nat(2u);
v___x_2832_ = lean_nat_mul(v___x_2831_, v_val_2818_);
lean_dec(v_val_2818_);
v___x_2833_ = lean_unsigned_to_nat(1u);
v___x_2834_ = lean_nat_add(v___x_2832_, v___x_2833_);
lean_dec(v___x_2832_);
v_i_2817_ = v___x_2830_;
v_val_2818_ = v___x_2834_;
goto _start;
}
}
else
{
lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; 
v___x_2836_ = lean_string_utf8_next(v_s_2816_, v_i_2817_);
lean_dec(v_i_2817_);
v___x_2837_ = lean_unsigned_to_nat(2u);
v___x_2838_ = lean_nat_mul(v___x_2837_, v_val_2818_);
lean_dec(v_val_2818_);
v_i_2817_ = v___x_2836_;
v_val_2818_ = v___x_2838_;
goto _start;
}
}
else
{
lean_object* v___x_2840_; 
lean_dec(v_i_2817_);
v___x_2840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2840_, 0, v_val_2818_);
return v___x_2840_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux___boxed(lean_object* v_s_2841_, lean_object* v_i_2842_, lean_object* v_val_2843_){
_start:
{
lean_object* v_res_2844_; 
v_res_2844_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(v_s_2841_, v_i_2842_, v_val_2843_);
lean_dec_ref(v_s_2841_);
return v_res_2844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(lean_object* v_s_2845_, lean_object* v_i_2846_, lean_object* v_val_2847_){
_start:
{
uint8_t v___x_2848_; 
v___x_2848_ = lean_string_utf8_at_end(v_s_2845_, v_i_2846_);
if (v___x_2848_ == 0)
{
uint32_t v_c_2849_; uint32_t v___x_2856_; uint8_t v___x_2857_; 
v_c_2849_ = lean_string_utf8_get(v_s_2845_, v_i_2846_);
v___x_2856_ = 48;
v___x_2857_ = lean_uint32_dec_le(v___x_2856_, v_c_2849_);
if (v___x_2857_ == 0)
{
goto v___jp_2850_;
}
else
{
uint32_t v___x_2858_; uint8_t v___x_2859_; 
v___x_2858_ = 55;
v___x_2859_ = lean_uint32_dec_le(v_c_2849_, v___x_2858_);
if (v___x_2859_ == 0)
{
goto v___jp_2850_;
}
else
{
lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; 
v___x_2860_ = lean_string_utf8_next(v_s_2845_, v_i_2846_);
lean_dec(v_i_2846_);
v___x_2861_ = lean_unsigned_to_nat(8u);
v___x_2862_ = lean_nat_mul(v___x_2861_, v_val_2847_);
lean_dec(v_val_2847_);
v___x_2863_ = lean_uint32_to_nat(v_c_2849_);
v___x_2864_ = lean_nat_add(v___x_2862_, v___x_2863_);
lean_dec(v___x_2863_);
lean_dec(v___x_2862_);
v___x_2865_ = lean_unsigned_to_nat(48u);
v___x_2866_ = lean_nat_sub(v___x_2864_, v___x_2865_);
lean_dec(v___x_2864_);
v_i_2846_ = v___x_2860_;
v_val_2847_ = v___x_2866_;
goto _start;
}
}
v___jp_2850_:
{
uint32_t v___x_2851_; uint8_t v___x_2852_; 
v___x_2851_ = 95;
v___x_2852_ = lean_uint32_dec_eq(v_c_2849_, v___x_2851_);
if (v___x_2852_ == 0)
{
lean_object* v___x_2853_; 
lean_dec(v_val_2847_);
lean_dec(v_i_2846_);
v___x_2853_ = lean_box(0);
return v___x_2853_;
}
else
{
lean_object* v___x_2854_; 
v___x_2854_ = lean_string_utf8_next(v_s_2845_, v_i_2846_);
lean_dec(v_i_2846_);
v_i_2846_ = v___x_2854_;
goto _start;
}
}
}
else
{
lean_object* v___x_2868_; 
lean_dec(v_i_2846_);
v___x_2868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2868_, 0, v_val_2847_);
return v___x_2868_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux___boxed(lean_object* v_s_2869_, lean_object* v_i_2870_, lean_object* v_val_2871_){
_start:
{
lean_object* v_res_2872_; 
v_res_2872_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(v_s_2869_, v_i_2870_, v_val_2871_);
lean_dec_ref(v_s_2869_);
return v_res_2872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(lean_object* v_s_2873_, lean_object* v_i_2874_){
_start:
{
uint32_t v_c_2875_; lean_object* v_i_2876_; uint32_t v___x_2903_; uint8_t v___x_2904_; 
v_c_2875_ = lean_string_utf8_get(v_s_2873_, v_i_2874_);
v_i_2876_ = lean_string_utf8_next(v_s_2873_, v_i_2874_);
v___x_2903_ = 48;
v___x_2904_ = lean_uint32_dec_le(v___x_2903_, v_c_2875_);
if (v___x_2904_ == 0)
{
goto v___jp_2891_;
}
else
{
uint32_t v___x_2905_; uint8_t v___x_2906_; 
v___x_2905_ = 57;
v___x_2906_ = lean_uint32_dec_le(v_c_2875_, v___x_2905_);
if (v___x_2906_ == 0)
{
goto v___jp_2891_;
}
else
{
lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; 
v___x_2907_ = lean_uint32_to_nat(v_c_2875_);
v___x_2908_ = lean_unsigned_to_nat(48u);
v___x_2909_ = lean_nat_sub(v___x_2907_, v___x_2908_);
lean_dec(v___x_2907_);
v___x_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2909_);
lean_ctor_set(v___x_2910_, 1, v_i_2876_);
v___x_2911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2911_, 0, v___x_2910_);
return v___x_2911_;
}
}
v___jp_2877_:
{
uint32_t v___x_2878_; uint8_t v___x_2879_; 
v___x_2878_ = 65;
v___x_2879_ = lean_uint32_dec_le(v___x_2878_, v_c_2875_);
if (v___x_2879_ == 0)
{
lean_object* v___x_2880_; 
lean_dec(v_i_2876_);
v___x_2880_ = lean_box(0);
return v___x_2880_;
}
else
{
uint32_t v___x_2881_; uint8_t v___x_2882_; 
v___x_2881_ = 70;
v___x_2882_ = lean_uint32_dec_le(v_c_2875_, v___x_2881_);
if (v___x_2882_ == 0)
{
lean_object* v___x_2883_; 
lean_dec(v_i_2876_);
v___x_2883_ = lean_box(0);
return v___x_2883_;
}
else
{
lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; 
v___x_2884_ = lean_unsigned_to_nat(10u);
v___x_2885_ = lean_uint32_to_nat(v_c_2875_);
v___x_2886_ = lean_nat_add(v___x_2884_, v___x_2885_);
lean_dec(v___x_2885_);
v___x_2887_ = lean_unsigned_to_nat(65u);
v___x_2888_ = lean_nat_sub(v___x_2886_, v___x_2887_);
lean_dec(v___x_2886_);
v___x_2889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2889_, 0, v___x_2888_);
lean_ctor_set(v___x_2889_, 1, v_i_2876_);
v___x_2890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2889_);
return v___x_2890_;
}
}
}
v___jp_2891_:
{
uint32_t v___x_2892_; uint8_t v___x_2893_; 
v___x_2892_ = 97;
v___x_2893_ = lean_uint32_dec_le(v___x_2892_, v_c_2875_);
if (v___x_2893_ == 0)
{
goto v___jp_2877_;
}
else
{
uint32_t v___x_2894_; uint8_t v___x_2895_; 
v___x_2894_ = 102;
v___x_2895_ = lean_uint32_dec_le(v_c_2875_, v___x_2894_);
if (v___x_2895_ == 0)
{
goto v___jp_2877_;
}
else
{
lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2896_ = lean_unsigned_to_nat(10u);
v___x_2897_ = lean_uint32_to_nat(v_c_2875_);
v___x_2898_ = lean_nat_add(v___x_2896_, v___x_2897_);
lean_dec(v___x_2897_);
v___x_2899_ = lean_unsigned_to_nat(97u);
v___x_2900_ = lean_nat_sub(v___x_2898_, v___x_2899_);
lean_dec(v___x_2898_);
v___x_2901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2901_, 0, v___x_2900_);
lean_ctor_set(v___x_2901_, 1, v_i_2876_);
v___x_2902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2902_, 0, v___x_2901_);
return v___x_2902_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit___boxed(lean_object* v_s_2912_, lean_object* v_i_2913_){
_start:
{
lean_object* v_res_2914_; 
v_res_2914_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_2912_, v_i_2913_);
lean_dec(v_i_2913_);
lean_dec_ref(v_s_2912_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(lean_object* v_s_2915_, lean_object* v_i_2916_, lean_object* v_val_2917_){
_start:
{
uint8_t v___x_2918_; 
v___x_2918_ = lean_string_utf8_at_end(v_s_2915_, v_i_2916_);
if (v___x_2918_ == 0)
{
lean_object* v___x_2919_; 
v___x_2919_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_2915_, v_i_2916_);
if (lean_obj_tag(v___x_2919_) == 0)
{
uint32_t v___x_2920_; uint32_t v___x_2921_; uint8_t v___x_2922_; 
v___x_2920_ = lean_string_utf8_get(v_s_2915_, v_i_2916_);
v___x_2921_ = 95;
v___x_2922_ = lean_uint32_dec_eq(v___x_2920_, v___x_2921_);
if (v___x_2922_ == 0)
{
lean_object* v___x_2923_; 
lean_dec(v_val_2917_);
lean_dec(v_i_2916_);
v___x_2923_ = lean_box(0);
return v___x_2923_;
}
else
{
lean_object* v___x_2924_; 
v___x_2924_ = lean_string_utf8_next(v_s_2915_, v_i_2916_);
lean_dec(v_i_2916_);
v_i_2916_ = v___x_2924_;
goto _start;
}
}
else
{
lean_object* v_val_2926_; lean_object* v_fst_2927_; lean_object* v_snd_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
lean_dec(v_i_2916_);
v_val_2926_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_val_2926_);
lean_dec_ref_known(v___x_2919_, 1);
v_fst_2927_ = lean_ctor_get(v_val_2926_, 0);
lean_inc(v_fst_2927_);
v_snd_2928_ = lean_ctor_get(v_val_2926_, 1);
lean_inc(v_snd_2928_);
lean_dec(v_val_2926_);
v___x_2929_ = lean_unsigned_to_nat(16u);
v___x_2930_ = lean_nat_mul(v___x_2929_, v_val_2917_);
lean_dec(v_val_2917_);
v___x_2931_ = lean_nat_add(v___x_2930_, v_fst_2927_);
lean_dec(v_fst_2927_);
lean_dec(v___x_2930_);
v_i_2916_ = v_snd_2928_;
v_val_2917_ = v___x_2931_;
goto _start;
}
}
else
{
lean_object* v___x_2933_; 
lean_dec(v_i_2916_);
v___x_2933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2933_, 0, v_val_2917_);
return v___x_2933_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux___boxed(lean_object* v_s_2934_, lean_object* v_i_2935_, lean_object* v_val_2936_){
_start:
{
lean_object* v_res_2937_; 
v_res_2937_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_s_2934_, v_i_2935_, v_val_2936_);
lean_dec_ref(v_s_2934_);
return v_res_2937_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLit___boxed(lean_object* v_s_2939_){
_start:
{
lean_object* v_res_2940_; 
v_res_2940_ = lean_decode_decimal_lit(v_s_2939_);
return v_res_2940_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(lean_object* v_s_2941_, lean_object* v_i_2942_, lean_object* v_val_2943_){
_start:
{
uint32_t v___y_2945_; lean_object* v___x_2967_; uint8_t v___x_2968_; 
v___x_2967_ = lean_unsigned_to_nat(0u);
v___x_2968_ = lean_nat_dec_eq(v_i_2942_, v___x_2967_);
if (v___x_2968_ == 0)
{
goto v___jp_2951_;
}
else
{
uint8_t v___x_2969_; 
v___x_2969_ = lean_nat_dec_eq(v_val_2943_, v___x_2967_);
if (v___x_2969_ == 0)
{
goto v___jp_2951_;
}
else
{
lean_object* v___x_2970_; 
lean_dec(v_val_2943_);
lean_dec(v_i_2942_);
v___x_2970_ = lean_decode_decimal_lit(v_s_2941_);
return v___x_2970_;
}
}
v___jp_2944_:
{
uint32_t v___x_2946_; uint8_t v___x_2947_; 
v___x_2946_ = 95;
v___x_2947_ = lean_uint32_dec_eq(v___y_2945_, v___x_2946_);
if (v___x_2947_ == 0)
{
lean_object* v___x_2948_; 
lean_dec(v_val_2943_);
lean_dec(v_i_2942_);
lean_dec_ref(v_s_2941_);
v___x_2948_ = lean_box(0);
return v___x_2948_;
}
else
{
lean_object* v___x_2949_; 
v___x_2949_ = lean_string_utf8_next(v_s_2941_, v_i_2942_);
lean_dec(v_i_2942_);
v_i_2942_ = v___x_2949_;
goto _start;
}
}
v___jp_2951_:
{
uint8_t v___x_2952_; 
v___x_2952_ = lean_string_utf8_at_end(v_s_2941_, v_i_2942_);
if (v___x_2952_ == 0)
{
uint32_t v_c_2953_; uint32_t v___x_2954_; uint8_t v___x_2955_; 
v_c_2953_ = lean_string_utf8_get(v_s_2941_, v_i_2942_);
v___x_2954_ = 48;
v___x_2955_ = lean_uint32_dec_le(v___x_2954_, v_c_2953_);
if (v___x_2955_ == 0)
{
v___y_2945_ = v_c_2953_;
goto v___jp_2944_;
}
else
{
uint32_t v___x_2956_; uint8_t v___x_2957_; 
v___x_2956_ = 57;
v___x_2957_ = lean_uint32_dec_le(v_c_2953_, v___x_2956_);
if (v___x_2957_ == 0)
{
v___y_2945_ = v_c_2953_;
goto v___jp_2944_;
}
else
{
lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
v___x_2958_ = lean_string_utf8_next(v_s_2941_, v_i_2942_);
lean_dec(v_i_2942_);
v___x_2959_ = lean_unsigned_to_nat(10u);
v___x_2960_ = lean_nat_mul(v___x_2959_, v_val_2943_);
lean_dec(v_val_2943_);
v___x_2961_ = lean_uint32_to_nat(v_c_2953_);
v___x_2962_ = lean_nat_add(v___x_2960_, v___x_2961_);
lean_dec(v___x_2961_);
lean_dec(v___x_2960_);
v___x_2963_ = lean_unsigned_to_nat(48u);
v___x_2964_ = lean_nat_sub(v___x_2962_, v___x_2963_);
lean_dec(v___x_2962_);
v_i_2942_ = v___x_2958_;
v_val_2943_ = v___x_2964_;
goto _start;
}
}
}
else
{
lean_object* v___x_2966_; 
lean_dec(v_i_2942_);
lean_dec_ref(v_s_2941_);
v___x_2966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2966_, 0, v_val_2943_);
return v___x_2966_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNatLitVal_x3f(lean_object* v_s_2973_){
_start:
{
lean_object* v_len_2974_; lean_object* v___x_2975_; uint8_t v___x_2985_; 
v_len_2974_ = lean_string_length(v_s_2973_);
v___x_2975_ = lean_unsigned_to_nat(0u);
v___x_2985_ = lean_nat_dec_eq(v_len_2974_, v___x_2975_);
if (v___x_2985_ == 0)
{
uint32_t v_c_2986_; uint32_t v___x_2987_; uint8_t v___x_2988_; 
v_c_2986_ = lean_string_utf8_get(v_s_2973_, v___x_2975_);
v___x_2987_ = 48;
v___x_2988_ = lean_uint32_dec_eq(v_c_2986_, v___x_2987_);
if (v___x_2988_ == 0)
{
uint8_t v___x_2989_; 
lean_dec(v_len_2974_);
v___x_2989_ = lean_uint32_dec_le(v___x_2987_, v_c_2986_);
if (v___x_2989_ == 0)
{
lean_object* v___x_2990_; 
lean_dec_ref(v_s_2973_);
v___x_2990_ = lean_box(0);
return v___x_2990_;
}
else
{
uint32_t v___x_2991_; uint8_t v___x_2992_; 
v___x_2991_ = 57;
v___x_2992_ = lean_uint32_dec_le(v_c_2986_, v___x_2991_);
if (v___x_2992_ == 0)
{
lean_object* v___x_2993_; 
lean_dec_ref(v_s_2973_);
v___x_2993_ = lean_box(0);
return v___x_2993_;
}
else
{
lean_object* v___x_2994_; 
v___x_2994_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_2973_, v___x_2975_, v___x_2975_);
return v___x_2994_;
}
}
}
else
{
lean_object* v___x_2995_; uint8_t v___x_2996_; 
v___x_2995_ = lean_unsigned_to_nat(1u);
v___x_2996_ = lean_nat_dec_eq(v_len_2974_, v___x_2995_);
lean_dec(v_len_2974_);
if (v___x_2996_ == 0)
{
uint32_t v_c_2997_; uint32_t v___x_2998_; uint8_t v___x_2999_; 
v_c_2997_ = lean_string_utf8_get(v_s_2973_, v___x_2995_);
v___x_2998_ = 120;
v___x_2999_ = lean_uint32_dec_eq(v_c_2997_, v___x_2998_);
if (v___x_2999_ == 0)
{
uint32_t v___x_3000_; uint8_t v___x_3001_; 
v___x_3000_ = 88;
v___x_3001_ = lean_uint32_dec_eq(v_c_2997_, v___x_3000_);
if (v___x_3001_ == 0)
{
uint32_t v___x_3002_; uint8_t v___x_3003_; 
v___x_3002_ = 98;
v___x_3003_ = lean_uint32_dec_eq(v_c_2997_, v___x_3002_);
if (v___x_3003_ == 0)
{
uint32_t v___x_3004_; uint8_t v___x_3005_; 
v___x_3004_ = 66;
v___x_3005_ = lean_uint32_dec_eq(v_c_2997_, v___x_3004_);
if (v___x_3005_ == 0)
{
uint32_t v___x_3006_; uint8_t v___x_3007_; 
v___x_3006_ = 111;
v___x_3007_ = lean_uint32_dec_eq(v_c_2997_, v___x_3006_);
if (v___x_3007_ == 0)
{
uint32_t v___x_3008_; uint8_t v___x_3009_; 
v___x_3008_ = 79;
v___x_3009_ = lean_uint32_dec_eq(v_c_2997_, v___x_3008_);
if (v___x_3009_ == 0)
{
uint8_t v___x_3010_; 
v___x_3010_ = lean_uint32_dec_le(v___x_2987_, v_c_2997_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; 
lean_dec_ref(v_s_2973_);
v___x_3011_ = lean_box(0);
return v___x_3011_;
}
else
{
uint32_t v___x_3012_; uint8_t v___x_3013_; 
v___x_3012_ = 57;
v___x_3013_ = lean_uint32_dec_le(v_c_2997_, v___x_3012_);
if (v___x_3013_ == 0)
{
lean_object* v___x_3014_; 
lean_dec_ref(v_s_2973_);
v___x_3014_ = lean_box(0);
return v___x_3014_;
}
else
{
lean_object* v___x_3015_; 
v___x_3015_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_2973_, v___x_2975_, v___x_2975_);
return v___x_3015_;
}
}
}
else
{
goto v___jp_2976_;
}
}
else
{
goto v___jp_2976_;
}
}
else
{
goto v___jp_2979_;
}
}
else
{
goto v___jp_2979_;
}
}
else
{
goto v___jp_2982_;
}
}
else
{
goto v___jp_2982_;
}
}
else
{
lean_object* v___x_3016_; 
lean_dec_ref(v_s_2973_);
v___x_3016_ = ((lean_object*)(l_Lean_Syntax_decodeNatLitVal_x3f___closed__0));
return v___x_3016_;
}
}
}
else
{
lean_object* v___x_3017_; 
lean_dec(v_len_2974_);
lean_dec_ref(v_s_2973_);
v___x_3017_ = lean_box(0);
return v___x_3017_;
}
v___jp_2976_:
{
lean_object* v___x_2977_; lean_object* v___x_2978_; 
v___x_2977_ = lean_unsigned_to_nat(2u);
v___x_2978_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(v_s_2973_, v___x_2977_, v___x_2975_);
lean_dec_ref(v_s_2973_);
return v___x_2978_;
}
v___jp_2979_:
{
lean_object* v___x_2980_; lean_object* v___x_2981_; 
v___x_2980_ = lean_unsigned_to_nat(2u);
v___x_2981_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(v_s_2973_, v___x_2980_, v___x_2975_);
lean_dec_ref(v_s_2973_);
return v___x_2981_;
}
v___jp_2982_:
{
lean_object* v___x_2983_; lean_object* v___x_2984_; 
v___x_2983_ = lean_unsigned_to_nat(2u);
v___x_2984_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_s_2973_, v___x_2983_, v___x_2975_);
lean_dec_ref(v_s_2973_);
return v___x_2984_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f(lean_object* v_litKind_3018_, lean_object* v_stx_3019_){
_start:
{
if (lean_obj_tag(v_stx_3019_) == 1)
{
lean_object* v_kind_3020_; lean_object* v_args_3021_; uint8_t v___x_3022_; 
v_kind_3020_ = lean_ctor_get(v_stx_3019_, 1);
v_args_3021_ = lean_ctor_get(v_stx_3019_, 2);
v___x_3022_ = lean_name_eq(v_kind_3020_, v_litKind_3018_);
if (v___x_3022_ == 0)
{
lean_object* v___x_3023_; 
v___x_3023_ = lean_box(0);
return v___x_3023_;
}
else
{
lean_object* v___x_3024_; lean_object* v___x_3025_; uint8_t v___x_3026_; 
v___x_3024_ = lean_array_get_size(v_args_3021_);
v___x_3025_ = lean_unsigned_to_nat(1u);
v___x_3026_ = lean_nat_dec_eq(v___x_3024_, v___x_3025_);
if (v___x_3026_ == 0)
{
lean_object* v___x_3027_; 
v___x_3027_ = lean_box(0);
return v___x_3027_;
}
else
{
lean_object* v___x_3028_; lean_object* v___x_3029_; 
v___x_3028_ = lean_unsigned_to_nat(0u);
v___x_3029_ = lean_array_fget_borrowed(v_args_3021_, v___x_3028_);
if (lean_obj_tag(v___x_3029_) == 2)
{
lean_object* v_val_3030_; lean_object* v___x_3031_; 
v_val_3030_ = lean_ctor_get(v___x_3029_, 1);
lean_inc_ref(v_val_3030_);
v___x_3031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3031_, 0, v_val_3030_);
return v___x_3031_;
}
else
{
lean_object* v___x_3032_; 
v___x_3032_ = lean_box(0);
return v___x_3032_;
}
}
}
}
else
{
lean_object* v___x_3033_; 
v___x_3033_ = lean_box(0);
return v___x_3033_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f___boxed(lean_object* v_litKind_3034_, lean_object* v_stx_3035_){
_start:
{
lean_object* v_res_3036_; 
v_res_3036_ = l_Lean_Syntax_isLit_x3f(v_litKind_3034_, v_stx_3035_);
lean_dec(v_stx_3035_);
lean_dec(v_litKind_3034_);
return v_res_3036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(lean_object* v_litKind_3037_, lean_object* v_stx_3038_){
_start:
{
lean_object* v___x_3039_; 
v___x_3039_ = l_Lean_Syntax_isLit_x3f(v_litKind_3037_, v_stx_3038_);
if (lean_obj_tag(v___x_3039_) == 0)
{
lean_object* v___x_3040_; 
v___x_3040_ = lean_box(0);
return v___x_3040_;
}
else
{
lean_object* v_val_3041_; lean_object* v___x_3042_; 
v_val_3041_ = lean_ctor_get(v___x_3039_, 0);
lean_inc(v_val_3041_);
lean_dec_ref_known(v___x_3039_, 1);
v___x_3042_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_val_3041_);
return v___x_3042_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux___boxed(lean_object* v_litKind_3043_, lean_object* v_stx_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v_litKind_3043_, v_stx_3044_);
lean_dec(v_stx_3044_);
lean_dec(v_litKind_3043_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object* v_s_3046_){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
v___x_3047_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_3048_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v___x_3047_, v_s_3046_);
return v___x_3048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f___boxed(lean_object* v_s_3049_){
_start:
{
lean_object* v_res_3050_; 
v_res_3050_ = l_Lean_Syntax_isNatLit_x3f(v_s_3049_);
lean_dec(v_s_3049_);
return v_res_3050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f(lean_object* v_s_3054_){
_start:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; 
v___x_3055_ = ((lean_object*)(l_Lean_Syntax_isFieldIdx_x3f___closed__1));
v___x_3056_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v___x_3055_, v_s_3054_);
return v___x_3056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f___boxed(lean_object* v_s_3057_){
_start:
{
lean_object* v_res_3058_; 
v_res_3058_ = l_Lean_Syntax_isFieldIdx_x3f(v_s_3057_);
lean_dec(v_s_3057_);
return v_res_3058_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(lean_object* v_s_3059_, lean_object* v_i_3060_, lean_object* v_val_3061_, lean_object* v_e_3062_, uint8_t v_sign_3063_, lean_object* v_exp_3064_){
_start:
{
uint8_t v___x_3065_; 
v___x_3065_ = lean_string_utf8_at_end(v_s_3059_, v_i_3060_);
if (v___x_3065_ == 0)
{
uint32_t v_c_3066_; uint32_t v___x_3073_; uint8_t v___x_3074_; 
v_c_3066_ = lean_string_utf8_get(v_s_3059_, v_i_3060_);
v___x_3073_ = 48;
v___x_3074_ = lean_uint32_dec_le(v___x_3073_, v_c_3066_);
if (v___x_3074_ == 0)
{
goto v___jp_3067_;
}
else
{
uint32_t v___x_3075_; uint8_t v___x_3076_; 
v___x_3075_ = 57;
v___x_3076_ = lean_uint32_dec_le(v_c_3066_, v___x_3075_);
if (v___x_3076_ == 0)
{
goto v___jp_3067_;
}
else
{
lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; 
v___x_3077_ = lean_string_utf8_next(v_s_3059_, v_i_3060_);
lean_dec(v_i_3060_);
v___x_3078_ = lean_unsigned_to_nat(10u);
v___x_3079_ = lean_nat_mul(v___x_3078_, v_exp_3064_);
lean_dec(v_exp_3064_);
v___x_3080_ = lean_uint32_to_nat(v_c_3066_);
v___x_3081_ = lean_nat_add(v___x_3079_, v___x_3080_);
lean_dec(v___x_3080_);
lean_dec(v___x_3079_);
v___x_3082_ = lean_unsigned_to_nat(48u);
v___x_3083_ = lean_nat_sub(v___x_3081_, v___x_3082_);
lean_dec(v___x_3081_);
v_i_3060_ = v___x_3077_;
v_exp_3064_ = v___x_3083_;
goto _start;
}
}
v___jp_3067_:
{
uint32_t v___x_3068_; uint8_t v___x_3069_; 
v___x_3068_ = 95;
v___x_3069_ = lean_uint32_dec_eq(v_c_3066_, v___x_3068_);
if (v___x_3069_ == 0)
{
lean_object* v___x_3070_; 
lean_dec(v_exp_3064_);
lean_dec(v_val_3061_);
lean_dec(v_i_3060_);
v___x_3070_ = lean_box(0);
return v___x_3070_;
}
else
{
lean_object* v___x_3071_; 
v___x_3071_ = lean_string_utf8_next(v_s_3059_, v_i_3060_);
lean_dec(v_i_3060_);
v_i_3060_ = v___x_3071_;
goto _start;
}
}
}
else
{
lean_dec(v_i_3060_);
if (v_sign_3063_ == 0)
{
uint8_t v___x_3085_; 
v___x_3085_ = lean_nat_dec_le(v_e_3062_, v_exp_3064_);
if (v___x_3085_ == 0)
{
lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; 
v___x_3086_ = lean_nat_sub(v_e_3062_, v_exp_3064_);
lean_dec(v_exp_3064_);
v___x_3087_ = lean_box(v___x_3065_);
v___x_3088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3088_, 0, v___x_3087_);
lean_ctor_set(v___x_3088_, 1, v___x_3086_);
v___x_3089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3089_, 0, v_val_3061_);
lean_ctor_set(v___x_3089_, 1, v___x_3088_);
v___x_3090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3090_, 0, v___x_3089_);
return v___x_3090_;
}
else
{
lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; 
v___x_3091_ = lean_nat_sub(v_exp_3064_, v_e_3062_);
lean_dec(v_exp_3064_);
v___x_3092_ = lean_box(v_sign_3063_);
v___x_3093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3093_, 0, v___x_3092_);
lean_ctor_set(v___x_3093_, 1, v___x_3091_);
v___x_3094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3094_, 0, v_val_3061_);
lean_ctor_set(v___x_3094_, 1, v___x_3093_);
v___x_3095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3095_, 0, v___x_3094_);
return v___x_3095_;
}
}
else
{
lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3096_ = lean_nat_add(v_exp_3064_, v_e_3062_);
lean_dec(v_exp_3064_);
v___x_3097_ = lean_box(v_sign_3063_);
v___x_3098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3098_, 0, v___x_3097_);
lean_ctor_set(v___x_3098_, 1, v___x_3096_);
v___x_3099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3099_, 0, v_val_3061_);
lean_ctor_set(v___x_3099_, 1, v___x_3098_);
v___x_3100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3100_, 0, v___x_3099_);
return v___x_3100_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp___boxed(lean_object* v_s_3101_, lean_object* v_i_3102_, lean_object* v_val_3103_, lean_object* v_e_3104_, lean_object* v_sign_3105_, lean_object* v_exp_3106_){
_start:
{
uint8_t v_sign_boxed_3107_; lean_object* v_res_3108_; 
v_sign_boxed_3107_ = lean_unbox(v_sign_3105_);
v_res_3108_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3101_, v_i_3102_, v_val_3103_, v_e_3104_, v_sign_boxed_3107_, v_exp_3106_);
lean_dec(v_e_3104_);
lean_dec_ref(v_s_3101_);
return v_res_3108_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(lean_object* v_s_3109_, lean_object* v_i_3110_, lean_object* v_val_3111_, lean_object* v_e_3112_){
_start:
{
uint8_t v___x_3113_; 
v___x_3113_ = lean_string_utf8_at_end(v_s_3109_, v_i_3110_);
if (v___x_3113_ == 0)
{
uint32_t v_c_3114_; uint32_t v___x_3115_; uint8_t v___x_3116_; 
v_c_3114_ = lean_string_utf8_get(v_s_3109_, v_i_3110_);
v___x_3115_ = 45;
v___x_3116_ = lean_uint32_dec_eq(v_c_3114_, v___x_3115_);
if (v___x_3116_ == 0)
{
uint32_t v___x_3117_; uint8_t v___x_3118_; 
v___x_3117_ = 43;
v___x_3118_ = lean_uint32_dec_eq(v_c_3114_, v___x_3117_);
if (v___x_3118_ == 0)
{
lean_object* v___x_3119_; lean_object* v___x_3120_; 
v___x_3119_ = lean_unsigned_to_nat(0u);
v___x_3120_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3109_, v_i_3110_, v_val_3111_, v_e_3112_, v___x_3118_, v___x_3119_);
return v___x_3120_;
}
else
{
lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v___x_3121_ = lean_string_utf8_next(v_s_3109_, v_i_3110_);
lean_dec(v_i_3110_);
v___x_3122_ = lean_unsigned_to_nat(0u);
v___x_3123_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3109_, v___x_3121_, v_val_3111_, v_e_3112_, v___x_3116_, v___x_3122_);
return v___x_3123_;
}
}
else
{
lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
v___x_3124_ = lean_string_utf8_next(v_s_3109_, v_i_3110_);
lean_dec(v_i_3110_);
v___x_3125_ = lean_unsigned_to_nat(0u);
v___x_3126_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3109_, v___x_3124_, v_val_3111_, v_e_3112_, v___x_3116_, v___x_3125_);
return v___x_3126_;
}
}
else
{
lean_object* v___x_3127_; 
lean_dec(v_val_3111_);
lean_dec(v_i_3110_);
v___x_3127_ = lean_box(0);
return v___x_3127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp___boxed(lean_object* v_s_3128_, lean_object* v_i_3129_, lean_object* v_val_3130_, lean_object* v_e_3131_){
_start:
{
lean_object* v_res_3132_; 
v_res_3132_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3128_, v_i_3129_, v_val_3130_, v_e_3131_);
lean_dec(v_e_3131_);
lean_dec_ref(v_s_3128_);
return v_res_3132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(lean_object* v_s_3133_, lean_object* v_i_3134_, lean_object* v_val_3135_, lean_object* v_e_3136_){
_start:
{
uint8_t v___x_3140_; 
v___x_3140_ = lean_string_utf8_at_end(v_s_3133_, v_i_3134_);
if (v___x_3140_ == 0)
{
uint32_t v_c_3141_; uint32_t v___x_3152_; uint8_t v___x_3153_; 
v_c_3141_ = lean_string_utf8_get(v_s_3133_, v_i_3134_);
v___x_3152_ = 48;
v___x_3153_ = lean_uint32_dec_le(v___x_3152_, v_c_3141_);
if (v___x_3153_ == 0)
{
goto v___jp_3142_;
}
else
{
uint32_t v___x_3154_; uint8_t v___x_3155_; 
v___x_3154_ = 57;
v___x_3155_ = lean_uint32_dec_le(v_c_3141_, v___x_3154_);
if (v___x_3155_ == 0)
{
goto v___jp_3142_;
}
else
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; 
v___x_3156_ = lean_string_utf8_next(v_s_3133_, v_i_3134_);
lean_dec(v_i_3134_);
v___x_3157_ = lean_unsigned_to_nat(10u);
v___x_3158_ = lean_nat_mul(v___x_3157_, v_val_3135_);
lean_dec(v_val_3135_);
v___x_3159_ = lean_uint32_to_nat(v_c_3141_);
v___x_3160_ = lean_nat_add(v___x_3158_, v___x_3159_);
lean_dec(v___x_3159_);
lean_dec(v___x_3158_);
v___x_3161_ = lean_unsigned_to_nat(48u);
v___x_3162_ = lean_nat_sub(v___x_3160_, v___x_3161_);
lean_dec(v___x_3160_);
v___x_3163_ = lean_unsigned_to_nat(1u);
v___x_3164_ = lean_nat_add(v_e_3136_, v___x_3163_);
lean_dec(v_e_3136_);
v_i_3134_ = v___x_3156_;
v_val_3135_ = v___x_3162_;
v_e_3136_ = v___x_3164_;
goto _start;
}
}
v___jp_3142_:
{
uint32_t v___x_3143_; uint8_t v___x_3144_; 
v___x_3143_ = 95;
v___x_3144_ = lean_uint32_dec_eq(v_c_3141_, v___x_3143_);
if (v___x_3144_ == 0)
{
uint32_t v___x_3145_; uint8_t v___x_3146_; 
v___x_3145_ = 101;
v___x_3146_ = lean_uint32_dec_eq(v_c_3141_, v___x_3145_);
if (v___x_3146_ == 0)
{
uint32_t v___x_3147_; uint8_t v___x_3148_; 
v___x_3147_ = 69;
v___x_3148_ = lean_uint32_dec_eq(v_c_3141_, v___x_3147_);
if (v___x_3148_ == 0)
{
lean_object* v___x_3149_; 
lean_dec(v_e_3136_);
lean_dec(v_val_3135_);
lean_dec(v_i_3134_);
v___x_3149_ = lean_box(0);
return v___x_3149_;
}
else
{
goto v___jp_3137_;
}
}
else
{
goto v___jp_3137_;
}
}
else
{
lean_object* v___x_3150_; 
v___x_3150_ = lean_string_utf8_next(v_s_3133_, v_i_3134_);
lean_dec(v_i_3134_);
v_i_3134_ = v___x_3150_;
goto _start;
}
}
}
else
{
lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; 
lean_dec(v_i_3134_);
v___x_3166_ = lean_box(v___x_3140_);
v___x_3167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3167_, 0, v___x_3166_);
lean_ctor_set(v___x_3167_, 1, v_e_3136_);
v___x_3168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3168_, 0, v_val_3135_);
lean_ctor_set(v___x_3168_, 1, v___x_3167_);
v___x_3169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3168_);
return v___x_3169_;
}
v___jp_3137_:
{
lean_object* v___x_3138_; lean_object* v___x_3139_; 
v___x_3138_ = lean_string_utf8_next(v_s_3133_, v_i_3134_);
lean_dec(v_i_3134_);
v___x_3139_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3133_, v___x_3138_, v_val_3135_, v_e_3136_);
lean_dec(v_e_3136_);
return v___x_3139_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot___boxed(lean_object* v_s_3170_, lean_object* v_i_3171_, lean_object* v_val_3172_, lean_object* v_e_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(v_s_3170_, v_i_3171_, v_val_3172_, v_e_3173_);
lean_dec_ref(v_s_3170_);
return v_res_3174_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(lean_object* v_s_3175_, lean_object* v_i_3176_, lean_object* v_val_3177_){
_start:
{
uint8_t v___x_3182_; 
v___x_3182_ = lean_string_utf8_at_end(v_s_3175_, v_i_3176_);
if (v___x_3182_ == 0)
{
uint32_t v_c_3183_; uint32_t v___x_3199_; uint8_t v___x_3200_; 
v_c_3183_ = lean_string_utf8_get(v_s_3175_, v_i_3176_);
v___x_3199_ = 48;
v___x_3200_ = lean_uint32_dec_le(v___x_3199_, v_c_3183_);
if (v___x_3200_ == 0)
{
goto v___jp_3184_;
}
else
{
uint32_t v___x_3201_; uint8_t v___x_3202_; 
v___x_3201_ = 57;
v___x_3202_ = lean_uint32_dec_le(v_c_3183_, v___x_3201_);
if (v___x_3202_ == 0)
{
goto v___jp_3184_;
}
else
{
lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; 
v___x_3203_ = lean_string_utf8_next(v_s_3175_, v_i_3176_);
lean_dec(v_i_3176_);
v___x_3204_ = lean_unsigned_to_nat(10u);
v___x_3205_ = lean_nat_mul(v___x_3204_, v_val_3177_);
lean_dec(v_val_3177_);
v___x_3206_ = lean_uint32_to_nat(v_c_3183_);
v___x_3207_ = lean_nat_add(v___x_3205_, v___x_3206_);
lean_dec(v___x_3206_);
lean_dec(v___x_3205_);
v___x_3208_ = lean_unsigned_to_nat(48u);
v___x_3209_ = lean_nat_sub(v___x_3207_, v___x_3208_);
lean_dec(v___x_3207_);
v_i_3176_ = v___x_3203_;
v_val_3177_ = v___x_3209_;
goto _start;
}
}
v___jp_3184_:
{
uint32_t v___x_3185_; uint8_t v___x_3186_; 
v___x_3185_ = 95;
v___x_3186_ = lean_uint32_dec_eq(v_c_3183_, v___x_3185_);
if (v___x_3186_ == 0)
{
uint32_t v___x_3187_; uint8_t v___x_3188_; 
v___x_3187_ = 46;
v___x_3188_ = lean_uint32_dec_eq(v_c_3183_, v___x_3187_);
if (v___x_3188_ == 0)
{
uint32_t v___x_3189_; uint8_t v___x_3190_; 
v___x_3189_ = 101;
v___x_3190_ = lean_uint32_dec_eq(v_c_3183_, v___x_3189_);
if (v___x_3190_ == 0)
{
uint32_t v___x_3191_; uint8_t v___x_3192_; 
v___x_3191_ = 69;
v___x_3192_ = lean_uint32_dec_eq(v_c_3183_, v___x_3191_);
if (v___x_3192_ == 0)
{
lean_object* v___x_3193_; 
lean_dec(v_val_3177_);
lean_dec(v_i_3176_);
v___x_3193_ = lean_box(0);
return v___x_3193_;
}
else
{
goto v___jp_3178_;
}
}
else
{
goto v___jp_3178_;
}
}
else
{
lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; 
v___x_3194_ = lean_string_utf8_next(v_s_3175_, v_i_3176_);
lean_dec(v_i_3176_);
v___x_3195_ = lean_unsigned_to_nat(0u);
v___x_3196_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(v_s_3175_, v___x_3194_, v_val_3177_, v___x_3195_);
return v___x_3196_;
}
}
else
{
lean_object* v___x_3197_; 
v___x_3197_ = lean_string_utf8_next(v_s_3175_, v_i_3176_);
lean_dec(v_i_3176_);
v_i_3176_ = v___x_3197_;
goto _start;
}
}
}
else
{
lean_object* v___x_3211_; 
lean_dec(v_val_3177_);
lean_dec(v_i_3176_);
v___x_3211_ = lean_box(0);
return v___x_3211_;
}
v___jp_3178_:
{
lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3179_ = lean_string_utf8_next(v_s_3175_, v_i_3176_);
lean_dec(v_i_3176_);
v___x_3180_ = lean_unsigned_to_nat(0u);
v___x_3181_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3175_, v___x_3179_, v_val_3177_, v___x_3180_);
return v___x_3181_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode___boxed(lean_object* v_s_3212_, lean_object* v_i_3213_, lean_object* v_val_3214_){
_start:
{
lean_object* v_res_3215_; 
v_res_3215_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(v_s_3212_, v_i_3213_, v_val_3214_);
lean_dec_ref(v_s_3212_);
return v_res_3215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f(lean_object* v_s_3216_){
_start:
{
lean_object* v_len_3217_; lean_object* v___x_3218_; uint8_t v___x_3219_; 
v_len_3217_ = lean_string_length(v_s_3216_);
v___x_3218_ = lean_unsigned_to_nat(0u);
v___x_3219_ = lean_nat_dec_eq(v_len_3217_, v___x_3218_);
lean_dec(v_len_3217_);
if (v___x_3219_ == 0)
{
uint32_t v_c_3220_; uint32_t v___x_3221_; uint8_t v___x_3222_; 
v_c_3220_ = lean_string_utf8_get(v_s_3216_, v___x_3218_);
v___x_3221_ = 48;
v___x_3222_ = lean_uint32_dec_le(v___x_3221_, v_c_3220_);
if (v___x_3222_ == 0)
{
lean_object* v___x_3223_; 
v___x_3223_ = lean_box(0);
return v___x_3223_;
}
else
{
uint32_t v___x_3224_; uint8_t v___x_3225_; 
v___x_3224_ = 57;
v___x_3225_ = lean_uint32_dec_le(v_c_3220_, v___x_3224_);
if (v___x_3225_ == 0)
{
lean_object* v___x_3226_; 
v___x_3226_ = lean_box(0);
return v___x_3226_;
}
else
{
lean_object* v___x_3227_; 
v___x_3227_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(v_s_3216_, v___x_3218_, v___x_3218_);
return v___x_3227_;
}
}
}
else
{
lean_object* v___x_3228_; 
v___x_3228_ = lean_box(0);
return v___x_3228_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f___boxed(lean_object* v_s_3229_){
_start:
{
lean_object* v_res_3230_; 
v_res_3230_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v_s_3229_);
lean_dec_ref(v_s_3229_);
return v_res_3230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f(lean_object* v_stx_3231_){
_start:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3232_ = ((lean_object*)(l_Lean_Syntax_mkScientificLit___closed__1));
v___x_3233_ = l_Lean_Syntax_isLit_x3f(v___x_3232_, v_stx_3231_);
if (lean_obj_tag(v___x_3233_) == 0)
{
lean_object* v___x_3234_; 
v___x_3234_ = lean_box(0);
return v___x_3234_;
}
else
{
lean_object* v_val_3235_; lean_object* v___x_3236_; 
v_val_3235_ = lean_ctor_get(v___x_3233_, 0);
lean_inc(v_val_3235_);
lean_dec_ref_known(v___x_3233_, 1);
v___x_3236_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v_val_3235_);
lean_dec(v_val_3235_);
return v___x_3236_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f___boxed(lean_object* v_stx_3237_){
_start:
{
lean_object* v_res_3238_; 
v_res_3238_ = l_Lean_Syntax_isScientificLit_x3f(v_stx_3237_);
lean_dec(v_stx_3237_);
return v_res_3238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isIdOrAtom_x3f(lean_object* v_x_3239_){
_start:
{
switch(lean_obj_tag(v_x_3239_))
{
case 2:
{
lean_object* v_val_3240_; lean_object* v___x_3241_; 
v_val_3240_ = lean_ctor_get(v_x_3239_, 1);
lean_inc_ref(v_val_3240_);
lean_dec_ref_known(v_x_3239_, 2);
v___x_3241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3241_, 0, v_val_3240_);
return v___x_3241_;
}
case 3:
{
lean_object* v_rawVal_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; 
v_rawVal_3242_ = lean_ctor_get(v_x_3239_, 1);
lean_inc_ref(v_rawVal_3242_);
lean_dec_ref_known(v_x_3239_, 4);
v___x_3243_ = lean_substring_tostring(v_rawVal_3242_);
v___x_3244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3244_, 0, v___x_3243_);
return v___x_3244_;
}
default: 
{
lean_object* v___x_3245_; 
lean_dec(v_x_3239_);
v___x_3245_ = lean_box(0);
return v___x_3245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat(lean_object* v_stx_3246_){
_start:
{
lean_object* v___x_3247_; 
v___x_3247_ = l_Lean_Syntax_isNatLit_x3f(v_stx_3246_);
if (lean_obj_tag(v___x_3247_) == 0)
{
lean_object* v___x_3248_; 
v___x_3248_ = lean_unsigned_to_nat(0u);
return v___x_3248_;
}
else
{
lean_object* v_val_3249_; 
v_val_3249_ = lean_ctor_get(v___x_3247_, 0);
lean_inc(v_val_3249_);
lean_dec_ref_known(v___x_3247_, 1);
return v_val_3249_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat___boxed(lean_object* v_stx_3250_){
_start:
{
lean_object* v_res_3251_; 
v_res_3251_ = l_Lean_Syntax_toNat(v_stx_3250_);
lean_dec(v_stx_3250_);
return v_res_3251_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_3252_; lean_object* v___x_3253_; 
v___x_3252_ = 9;
v___x_3253_ = lean_box_uint32(v___x_3252_);
return v___x_3253_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__2(void){
_start:
{
uint32_t v___x_3254_; lean_object* v___x_3255_; 
v___x_3254_ = 10;
v___x_3255_ = lean_box_uint32(v___x_3254_);
return v___x_3255_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__3(void){
_start:
{
uint32_t v___x_3256_; lean_object* v___x_3257_; 
v___x_3256_ = 13;
v___x_3257_ = lean_box_uint32(v___x_3256_);
return v___x_3257_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__4(void){
_start:
{
uint32_t v___x_3258_; lean_object* v___x_3259_; 
v___x_3258_ = 39;
v___x_3259_ = lean_box_uint32(v___x_3258_);
return v___x_3259_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__5(void){
_start:
{
uint32_t v___x_3260_; lean_object* v___x_3261_; 
v___x_3260_ = 34;
v___x_3261_ = lean_box_uint32(v___x_3260_);
return v___x_3261_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__6(void){
_start:
{
uint32_t v___x_3262_; lean_object* v___x_3263_; 
v___x_3262_ = 92;
v___x_3263_ = lean_box_uint32(v___x_3262_);
return v___x_3263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar(lean_object* v_s_3264_, lean_object* v_i_3265_){
_start:
{
uint32_t v_c_3266_; lean_object* v_i_3267_; uint32_t v___x_3268_; uint8_t v___x_3269_; 
v_c_3266_ = lean_string_utf8_get(v_s_3264_, v_i_3265_);
v_i_3267_ = lean_string_utf8_next(v_s_3264_, v_i_3265_);
v___x_3268_ = 92;
v___x_3269_ = lean_uint32_dec_eq(v_c_3266_, v___x_3268_);
if (v___x_3269_ == 0)
{
uint32_t v___x_3270_; uint8_t v___x_3271_; 
v___x_3270_ = 34;
v___x_3271_ = lean_uint32_dec_eq(v_c_3266_, v___x_3270_);
if (v___x_3271_ == 0)
{
uint32_t v___x_3272_; uint8_t v___x_3273_; 
v___x_3272_ = 39;
v___x_3273_ = lean_uint32_dec_eq(v_c_3266_, v___x_3272_);
if (v___x_3273_ == 0)
{
uint32_t v___x_3274_; uint8_t v___x_3275_; 
v___x_3274_ = 114;
v___x_3275_ = lean_uint32_dec_eq(v_c_3266_, v___x_3274_);
if (v___x_3275_ == 0)
{
uint32_t v___x_3276_; uint8_t v___x_3277_; 
v___x_3276_ = 110;
v___x_3277_ = lean_uint32_dec_eq(v_c_3266_, v___x_3276_);
if (v___x_3277_ == 0)
{
uint32_t v___x_3278_; uint8_t v___x_3279_; 
v___x_3278_ = 116;
v___x_3279_ = lean_uint32_dec_eq(v_c_3266_, v___x_3278_);
if (v___x_3279_ == 0)
{
uint32_t v___x_3280_; uint8_t v___x_3281_; 
v___x_3280_ = 120;
v___x_3281_ = lean_uint32_dec_eq(v_c_3266_, v___x_3280_);
if (v___x_3281_ == 0)
{
uint32_t v___x_3282_; uint8_t v___x_3283_; 
v___x_3282_ = 117;
v___x_3283_ = lean_uint32_dec_eq(v_c_3266_, v___x_3282_);
if (v___x_3283_ == 0)
{
lean_object* v___x_3284_; 
lean_dec(v_i_3267_);
v___x_3284_ = lean_box(0);
return v___x_3284_;
}
else
{
lean_object* v___x_3285_; 
v___x_3285_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3264_, v_i_3267_);
lean_dec(v_i_3267_);
if (lean_obj_tag(v___x_3285_) == 0)
{
lean_object* v___x_3286_; 
v___x_3286_ = lean_box(0);
return v___x_3286_;
}
else
{
lean_object* v_val_3287_; lean_object* v_fst_3288_; lean_object* v_snd_3289_; lean_object* v___x_3290_; 
v_val_3287_ = lean_ctor_get(v___x_3285_, 0);
lean_inc(v_val_3287_);
lean_dec_ref_known(v___x_3285_, 1);
v_fst_3288_ = lean_ctor_get(v_val_3287_, 0);
lean_inc(v_fst_3288_);
v_snd_3289_ = lean_ctor_get(v_val_3287_, 1);
lean_inc(v_snd_3289_);
lean_dec(v_val_3287_);
v___x_3290_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3264_, v_snd_3289_);
lean_dec(v_snd_3289_);
if (lean_obj_tag(v___x_3290_) == 0)
{
lean_object* v___x_3291_; 
lean_dec(v_fst_3288_);
v___x_3291_ = lean_box(0);
return v___x_3291_;
}
else
{
lean_object* v_val_3292_; lean_object* v_fst_3293_; lean_object* v_snd_3294_; lean_object* v___x_3295_; 
v_val_3292_ = lean_ctor_get(v___x_3290_, 0);
lean_inc(v_val_3292_);
lean_dec_ref_known(v___x_3290_, 1);
v_fst_3293_ = lean_ctor_get(v_val_3292_, 0);
lean_inc(v_fst_3293_);
v_snd_3294_ = lean_ctor_get(v_val_3292_, 1);
lean_inc(v_snd_3294_);
lean_dec(v_val_3292_);
v___x_3295_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3264_, v_snd_3294_);
lean_dec(v_snd_3294_);
if (lean_obj_tag(v___x_3295_) == 0)
{
lean_object* v___x_3296_; 
lean_dec(v_fst_3293_);
lean_dec(v_fst_3288_);
v___x_3296_ = lean_box(0);
return v___x_3296_;
}
else
{
lean_object* v_val_3297_; lean_object* v_fst_3298_; lean_object* v_snd_3299_; lean_object* v___x_3300_; 
v_val_3297_ = lean_ctor_get(v___x_3295_, 0);
lean_inc(v_val_3297_);
lean_dec_ref_known(v___x_3295_, 1);
v_fst_3298_ = lean_ctor_get(v_val_3297_, 0);
lean_inc(v_fst_3298_);
v_snd_3299_ = lean_ctor_get(v_val_3297_, 1);
lean_inc(v_snd_3299_);
lean_dec(v_val_3297_);
v___x_3300_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3264_, v_snd_3299_);
lean_dec(v_snd_3299_);
if (lean_obj_tag(v___x_3300_) == 0)
{
lean_object* v___x_3301_; 
lean_dec(v_fst_3298_);
lean_dec(v_fst_3293_);
lean_dec(v_fst_3288_);
v___x_3301_ = lean_box(0);
return v___x_3301_;
}
else
{
lean_object* v_val_3302_; lean_object* v___x_3304_; uint8_t v_isShared_3305_; uint8_t v_isSharedCheck_3327_; 
v_val_3302_ = lean_ctor_get(v___x_3300_, 0);
v_isSharedCheck_3327_ = !lean_is_exclusive(v___x_3300_);
if (v_isSharedCheck_3327_ == 0)
{
v___x_3304_ = v___x_3300_;
v_isShared_3305_ = v_isSharedCheck_3327_;
goto v_resetjp_3303_;
}
else
{
lean_inc(v_val_3302_);
lean_dec(v___x_3300_);
v___x_3304_ = lean_box(0);
v_isShared_3305_ = v_isSharedCheck_3327_;
goto v_resetjp_3303_;
}
v_resetjp_3303_:
{
lean_object* v_fst_3306_; lean_object* v_snd_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3326_; 
v_fst_3306_ = lean_ctor_get(v_val_3302_, 0);
v_snd_3307_ = lean_ctor_get(v_val_3302_, 1);
v_isSharedCheck_3326_ = !lean_is_exclusive(v_val_3302_);
if (v_isSharedCheck_3326_ == 0)
{
v___x_3309_ = v_val_3302_;
v_isShared_3310_ = v_isSharedCheck_3326_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_snd_3307_);
lean_inc(v_fst_3306_);
lean_dec(v_val_3302_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3326_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; uint32_t v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3321_; 
v___x_3311_ = lean_unsigned_to_nat(16u);
v___x_3312_ = lean_nat_mul(v___x_3311_, v_fst_3288_);
lean_dec(v_fst_3288_);
v___x_3313_ = lean_nat_add(v___x_3312_, v_fst_3293_);
lean_dec(v_fst_3293_);
lean_dec(v___x_3312_);
v___x_3314_ = lean_nat_mul(v___x_3311_, v___x_3313_);
lean_dec(v___x_3313_);
v___x_3315_ = lean_nat_add(v___x_3314_, v_fst_3298_);
lean_dec(v_fst_3298_);
lean_dec(v___x_3314_);
v___x_3316_ = lean_nat_mul(v___x_3311_, v___x_3315_);
lean_dec(v___x_3315_);
v___x_3317_ = lean_nat_add(v___x_3316_, v_fst_3306_);
lean_dec(v_fst_3306_);
lean_dec(v___x_3316_);
v___x_3318_ = l_Char_ofNat(v___x_3317_);
lean_dec(v___x_3317_);
v___x_3319_ = lean_box_uint32(v___x_3318_);
if (v_isShared_3310_ == 0)
{
lean_ctor_set(v___x_3309_, 0, v___x_3319_);
v___x_3321_ = v___x_3309_;
goto v_reusejp_3320_;
}
else
{
lean_object* v_reuseFailAlloc_3325_; 
v_reuseFailAlloc_3325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3325_, 0, v___x_3319_);
lean_ctor_set(v_reuseFailAlloc_3325_, 1, v_snd_3307_);
v___x_3321_ = v_reuseFailAlloc_3325_;
goto v_reusejp_3320_;
}
v_reusejp_3320_:
{
lean_object* v___x_3323_; 
if (v_isShared_3305_ == 0)
{
lean_ctor_set(v___x_3304_, 0, v___x_3321_);
v___x_3323_ = v___x_3304_;
goto v_reusejp_3322_;
}
else
{
lean_object* v_reuseFailAlloc_3324_; 
v_reuseFailAlloc_3324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3324_, 0, v___x_3321_);
v___x_3323_ = v_reuseFailAlloc_3324_;
goto v_reusejp_3322_;
}
v_reusejp_3322_:
{
return v___x_3323_;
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
lean_object* v___x_3328_; 
v___x_3328_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3264_, v_i_3267_);
lean_dec(v_i_3267_);
if (lean_obj_tag(v___x_3328_) == 0)
{
lean_object* v___x_3329_; 
v___x_3329_ = lean_box(0);
return v___x_3329_;
}
else
{
lean_object* v_val_3330_; lean_object* v_fst_3331_; lean_object* v_snd_3332_; lean_object* v___x_3333_; 
v_val_3330_ = lean_ctor_get(v___x_3328_, 0);
lean_inc(v_val_3330_);
lean_dec_ref_known(v___x_3328_, 1);
v_fst_3331_ = lean_ctor_get(v_val_3330_, 0);
lean_inc(v_fst_3331_);
v_snd_3332_ = lean_ctor_get(v_val_3330_, 1);
lean_inc(v_snd_3332_);
lean_dec(v_val_3330_);
v___x_3333_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3264_, v_snd_3332_);
lean_dec(v_snd_3332_);
if (lean_obj_tag(v___x_3333_) == 0)
{
lean_object* v___x_3334_; 
lean_dec(v_fst_3331_);
v___x_3334_ = lean_box(0);
return v___x_3334_;
}
else
{
lean_object* v_val_3335_; lean_object* v___x_3337_; uint8_t v_isShared_3338_; uint8_t v_isSharedCheck_3356_; 
v_val_3335_ = lean_ctor_get(v___x_3333_, 0);
v_isSharedCheck_3356_ = !lean_is_exclusive(v___x_3333_);
if (v_isSharedCheck_3356_ == 0)
{
v___x_3337_ = v___x_3333_;
v_isShared_3338_ = v_isSharedCheck_3356_;
goto v_resetjp_3336_;
}
else
{
lean_inc(v_val_3335_);
lean_dec(v___x_3333_);
v___x_3337_ = lean_box(0);
v_isShared_3338_ = v_isSharedCheck_3356_;
goto v_resetjp_3336_;
}
v_resetjp_3336_:
{
lean_object* v_fst_3339_; lean_object* v_snd_3340_; lean_object* v___x_3342_; uint8_t v_isShared_3343_; uint8_t v_isSharedCheck_3355_; 
v_fst_3339_ = lean_ctor_get(v_val_3335_, 0);
v_snd_3340_ = lean_ctor_get(v_val_3335_, 1);
v_isSharedCheck_3355_ = !lean_is_exclusive(v_val_3335_);
if (v_isSharedCheck_3355_ == 0)
{
v___x_3342_ = v_val_3335_;
v_isShared_3343_ = v_isSharedCheck_3355_;
goto v_resetjp_3341_;
}
else
{
lean_inc(v_snd_3340_);
lean_inc(v_fst_3339_);
lean_dec(v_val_3335_);
v___x_3342_ = lean_box(0);
v_isShared_3343_ = v_isSharedCheck_3355_;
goto v_resetjp_3341_;
}
v_resetjp_3341_:
{
lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; uint32_t v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3350_; 
v___x_3344_ = lean_unsigned_to_nat(16u);
v___x_3345_ = lean_nat_mul(v___x_3344_, v_fst_3331_);
lean_dec(v_fst_3331_);
v___x_3346_ = lean_nat_add(v___x_3345_, v_fst_3339_);
lean_dec(v_fst_3339_);
lean_dec(v___x_3345_);
v___x_3347_ = l_Char_ofNat(v___x_3346_);
lean_dec(v___x_3346_);
v___x_3348_ = lean_box_uint32(v___x_3347_);
if (v_isShared_3343_ == 0)
{
lean_ctor_set(v___x_3342_, 0, v___x_3348_);
v___x_3350_ = v___x_3342_;
goto v_reusejp_3349_;
}
else
{
lean_object* v_reuseFailAlloc_3354_; 
v_reuseFailAlloc_3354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3354_, 0, v___x_3348_);
lean_ctor_set(v_reuseFailAlloc_3354_, 1, v_snd_3340_);
v___x_3350_ = v_reuseFailAlloc_3354_;
goto v_reusejp_3349_;
}
v_reusejp_3349_:
{
lean_object* v___x_3352_; 
if (v_isShared_3338_ == 0)
{
lean_ctor_set(v___x_3337_, 0, v___x_3350_);
v___x_3352_ = v___x_3337_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v___x_3350_);
v___x_3352_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
return v___x_3352_;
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
lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; 
v___x_3357_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__1;
v___x_3358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3358_, 0, v___x_3357_);
lean_ctor_set(v___x_3358_, 1, v_i_3267_);
v___x_3359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3359_, 0, v___x_3358_);
return v___x_3359_;
}
}
else
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; 
v___x_3360_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__2;
v___x_3361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3361_, 0, v___x_3360_);
lean_ctor_set(v___x_3361_, 1, v_i_3267_);
v___x_3362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3362_, 0, v___x_3361_);
return v___x_3362_;
}
}
else
{
lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v___x_3363_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__3;
v___x_3364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3364_, 0, v___x_3363_);
lean_ctor_set(v___x_3364_, 1, v_i_3267_);
v___x_3365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3365_, 0, v___x_3364_);
return v___x_3365_;
}
}
else
{
lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; 
v___x_3366_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__4;
v___x_3367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3367_, 0, v___x_3366_);
lean_ctor_set(v___x_3367_, 1, v_i_3267_);
v___x_3368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3368_, 0, v___x_3367_);
return v___x_3368_;
}
}
else
{
lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; 
v___x_3369_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__5;
v___x_3370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3370_, 0, v___x_3369_);
lean_ctor_set(v___x_3370_, 1, v_i_3267_);
v___x_3371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3371_, 0, v___x_3370_);
return v___x_3371_;
}
}
else
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; 
v___x_3372_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__6;
v___x_3373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3373_, 0, v___x_3372_);
lean_ctor_set(v___x_3373_, 1, v_i_3267_);
v___x_3374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3374_, 0, v___x_3373_);
return v___x_3374_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed(lean_object* v_s_3375_, lean_object* v_i_3376_){
_start:
{
lean_object* v_res_3377_; 
v_res_3377_ = l_Lean_Syntax_decodeQuotedChar(v_s_3375_, v_i_3376_);
lean_dec(v_i_3376_);
lean_dec_ref(v_s_3375_);
return v_res_3377_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_decodeStringGap___lam__0(uint32_t v___y_3378_){
_start:
{
uint32_t v___x_3379_; uint8_t v___x_3380_; 
v___x_3379_ = 32;
v___x_3380_ = lean_uint32_dec_eq(v___y_3378_, v___x_3379_);
if (v___x_3380_ == 0)
{
uint32_t v___x_3381_; uint8_t v___x_3382_; 
v___x_3381_ = 9;
v___x_3382_ = lean_uint32_dec_eq(v___y_3378_, v___x_3381_);
if (v___x_3382_ == 0)
{
uint32_t v___x_3383_; uint8_t v___x_3384_; 
v___x_3383_ = 13;
v___x_3384_ = lean_uint32_dec_eq(v___y_3378_, v___x_3383_);
if (v___x_3384_ == 0)
{
uint32_t v___x_3385_; uint8_t v___x_3386_; 
v___x_3385_ = 10;
v___x_3386_ = lean_uint32_dec_eq(v___y_3378_, v___x_3385_);
return v___x_3386_;
}
else
{
return v___x_3384_;
}
}
else
{
return v___x_3382_;
}
}
else
{
return v___x_3380_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___lam__0___boxed(lean_object* v___y_3387_){
_start:
{
uint32_t v___y_270__boxed_3388_; uint8_t v_res_3389_; lean_object* v_r_3390_; 
v___y_270__boxed_3388_ = lean_unbox_uint32(v___y_3387_);
lean_dec(v___y_3387_);
v_res_3389_ = l_Lean_Syntax_decodeStringGap___lam__0(v___y_270__boxed_3388_);
v_r_3390_ = lean_box(v_res_3389_);
return v_r_3390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap(lean_object* v_s_3392_, lean_object* v_i_3393_){
_start:
{
lean_object* v___f_3394_; uint32_t v___x_3399_; uint32_t v___x_3400_; uint8_t v___x_3401_; 
v___f_3394_ = ((lean_object*)(l_Lean_Syntax_decodeStringGap___closed__0));
v___x_3399_ = lean_string_utf8_get(v_s_3392_, v_i_3393_);
v___x_3400_ = 32;
v___x_3401_ = lean_uint32_dec_eq(v___x_3399_, v___x_3400_);
if (v___x_3401_ == 0)
{
uint32_t v___x_3402_; uint8_t v___x_3403_; 
v___x_3402_ = 9;
v___x_3403_ = lean_uint32_dec_eq(v___x_3399_, v___x_3402_);
if (v___x_3403_ == 0)
{
uint32_t v___x_3404_; uint8_t v___x_3405_; 
v___x_3404_ = 13;
v___x_3405_ = lean_uint32_dec_eq(v___x_3399_, v___x_3404_);
if (v___x_3405_ == 0)
{
uint32_t v___x_3406_; uint8_t v___x_3407_; 
v___x_3406_ = 10;
v___x_3407_ = lean_uint32_dec_eq(v___x_3399_, v___x_3406_);
if (v___x_3407_ == 0)
{
lean_object* v___x_3408_; 
lean_dec_ref(v_s_3392_);
v___x_3408_ = lean_box(0);
return v___x_3408_;
}
else
{
goto v___jp_3395_;
}
}
else
{
goto v___jp_3395_;
}
}
else
{
goto v___jp_3395_;
}
}
else
{
goto v___jp_3395_;
}
v___jp_3395_:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; 
v___x_3396_ = lean_string_utf8_next(v_s_3392_, v_i_3393_);
v___x_3397_ = lean_string_nextwhile(v_s_3392_, v___f_3394_, v___x_3396_);
v___x_3398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3398_, 0, v___x_3397_);
return v___x_3398_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___boxed(lean_object* v_s_3409_, lean_object* v_i_3410_){
_start:
{
lean_object* v_res_3411_; 
v_res_3411_ = l_Lean_Syntax_decodeStringGap(v_s_3409_, v_i_3410_);
lean_dec(v_i_3410_);
return v_res_3411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLitAux(lean_object* v_s_3412_, lean_object* v_i_3413_, lean_object* v_acc_3414_){
_start:
{
uint32_t v_c_3415_; uint32_t v___x_3416_; uint8_t v___x_3417_; 
v_c_3415_ = lean_string_utf8_get(v_s_3412_, v_i_3413_);
v___x_3416_ = 34;
v___x_3417_ = lean_uint32_dec_eq(v_c_3415_, v___x_3416_);
if (v___x_3417_ == 0)
{
lean_object* v_i_3418_; uint8_t v___x_3419_; 
v_i_3418_ = lean_string_utf8_next(v_s_3412_, v_i_3413_);
lean_dec(v_i_3413_);
v___x_3419_ = lean_string_utf8_at_end(v_s_3412_, v_i_3418_);
if (v___x_3419_ == 0)
{
uint32_t v___x_3420_; uint8_t v___x_3421_; 
v___x_3420_ = 92;
v___x_3421_ = lean_uint32_dec_eq(v_c_3415_, v___x_3420_);
if (v___x_3421_ == 0)
{
lean_object* v___x_3422_; 
v___x_3422_ = lean_string_push(v_acc_3414_, v_c_3415_);
v_i_3413_ = v_i_3418_;
v_acc_3414_ = v___x_3422_;
goto _start;
}
else
{
lean_object* v___x_3424_; 
v___x_3424_ = l_Lean_Syntax_decodeQuotedChar(v_s_3412_, v_i_3418_);
if (lean_obj_tag(v___x_3424_) == 0)
{
lean_object* v___x_3425_; 
lean_inc_ref(v_s_3412_);
v___x_3425_ = l_Lean_Syntax_decodeStringGap(v_s_3412_, v_i_3418_);
lean_dec(v_i_3418_);
if (lean_obj_tag(v___x_3425_) == 0)
{
lean_object* v___x_3426_; 
lean_dec_ref(v_acc_3414_);
lean_dec_ref(v_s_3412_);
v___x_3426_ = lean_box(0);
return v___x_3426_;
}
else
{
lean_object* v_val_3427_; 
v_val_3427_ = lean_ctor_get(v___x_3425_, 0);
lean_inc(v_val_3427_);
lean_dec_ref_known(v___x_3425_, 1);
v_i_3413_ = v_val_3427_;
goto _start;
}
}
else
{
lean_object* v_val_3429_; lean_object* v_fst_3430_; lean_object* v_snd_3431_; uint32_t v___x_3432_; lean_object* v___x_3433_; 
lean_dec(v_i_3418_);
v_val_3429_ = lean_ctor_get(v___x_3424_, 0);
lean_inc(v_val_3429_);
lean_dec_ref_known(v___x_3424_, 1);
v_fst_3430_ = lean_ctor_get(v_val_3429_, 0);
lean_inc(v_fst_3430_);
v_snd_3431_ = lean_ctor_get(v_val_3429_, 1);
lean_inc(v_snd_3431_);
lean_dec(v_val_3429_);
v___x_3432_ = lean_unbox_uint32(v_fst_3430_);
lean_dec(v_fst_3430_);
v___x_3433_ = lean_string_push(v_acc_3414_, v___x_3432_);
v_i_3413_ = v_snd_3431_;
v_acc_3414_ = v___x_3433_;
goto _start;
}
}
}
else
{
lean_object* v___x_3435_; 
lean_dec(v_i_3418_);
lean_dec_ref(v_acc_3414_);
lean_dec_ref(v_s_3412_);
v___x_3435_ = lean_box(0);
return v___x_3435_;
}
}
else
{
lean_object* v___x_3436_; 
lean_dec(v_i_3413_);
lean_dec_ref(v_s_3412_);
v___x_3436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3436_, 0, v_acc_3414_);
return v___x_3436_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux(lean_object* v_s_3437_, lean_object* v_i_3438_, lean_object* v_num_3439_){
_start:
{
uint32_t v_c_3440_; lean_object* v_i_3441_; uint32_t v___x_3442_; uint8_t v___x_3443_; 
v_c_3440_ = lean_string_utf8_get(v_s_3437_, v_i_3438_);
v_i_3441_ = lean_string_utf8_next(v_s_3437_, v_i_3438_);
lean_dec(v_i_3438_);
v___x_3442_ = 35;
v___x_3443_ = lean_uint32_dec_eq(v_c_3440_, v___x_3442_);
if (v___x_3443_ == 0)
{
lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3444_ = lean_string_utf8_byte_size(v_s_3437_);
v___x_3445_ = lean_unsigned_to_nat(1u);
v___x_3446_ = lean_nat_add(v_num_3439_, v___x_3445_);
lean_dec(v_num_3439_);
v___x_3447_ = lean_nat_sub(v___x_3444_, v___x_3446_);
lean_dec(v___x_3446_);
v___x_3448_ = lean_string_utf8_extract(v_s_3437_, v_i_3441_, v___x_3447_);
lean_dec(v___x_3447_);
lean_dec(v_i_3441_);
return v___x_3448_;
}
else
{
lean_object* v___x_3449_; lean_object* v___x_3450_; 
v___x_3449_ = lean_unsigned_to_nat(1u);
v___x_3450_ = lean_nat_add(v_num_3439_, v___x_3449_);
lean_dec(v_num_3439_);
v_i_3438_ = v_i_3441_;
v_num_3439_ = v___x_3450_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux___boxed(lean_object* v_s_3452_, lean_object* v_i_3453_, lean_object* v_num_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l_Lean_Syntax_decodeRawStrLitAux(v_s_3452_, v_i_3453_, v_num_3454_);
lean_dec_ref(v_s_3452_);
return v_res_3455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLit(lean_object* v_s_3456_){
_start:
{
lean_object* v___x_3457_; uint32_t v___x_3458_; uint32_t v___x_3459_; uint8_t v___x_3460_; 
v___x_3457_ = lean_unsigned_to_nat(0u);
v___x_3458_ = lean_string_utf8_get(v_s_3456_, v___x_3457_);
v___x_3459_ = 114;
v___x_3460_ = lean_uint32_dec_eq(v___x_3458_, v___x_3459_);
if (v___x_3460_ == 0)
{
lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; 
v___x_3461_ = lean_unsigned_to_nat(1u);
v___x_3462_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_3463_ = l_Lean_Syntax_decodeStrLitAux(v_s_3456_, v___x_3461_, v___x_3462_);
return v___x_3463_;
}
else
{
lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; 
v___x_3464_ = lean_unsigned_to_nat(1u);
v___x_3465_ = l_Lean_Syntax_decodeRawStrLitAux(v_s_3456_, v___x_3464_, v___x_3457_);
lean_dec_ref(v_s_3456_);
v___x_3466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3466_, 0, v___x_3465_);
return v___x_3466_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f(lean_object* v_stx_3467_){
_start:
{
lean_object* v___x_3468_; lean_object* v___x_3469_; 
v___x_3468_ = ((lean_object*)(l_Lean_Syntax_mkStrLit___closed__1));
v___x_3469_ = l_Lean_Syntax_isLit_x3f(v___x_3468_, v_stx_3467_);
if (lean_obj_tag(v___x_3469_) == 0)
{
return v___x_3469_;
}
else
{
lean_object* v_val_3470_; lean_object* v___x_3471_; 
v_val_3470_ = lean_ctor_get(v___x_3469_, 0);
lean_inc(v_val_3470_);
lean_dec_ref_known(v___x_3469_, 1);
v___x_3471_ = l_Lean_Syntax_decodeStrLit(v_val_3470_);
return v___x_3471_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f___boxed(lean_object* v_stx_3472_){
_start:
{
lean_object* v_res_3473_; 
v_res_3473_ = l_Lean_Syntax_isStrLit_x3f(v_stx_3472_);
lean_dec(v_stx_3472_);
return v_res_3473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit(lean_object* v_s_3474_){
_start:
{
lean_object* v___x_3475_; uint32_t v_c_3476_; uint32_t v___x_3477_; uint8_t v___x_3478_; 
v___x_3475_ = lean_unsigned_to_nat(1u);
v_c_3476_ = lean_string_utf8_get(v_s_3474_, v___x_3475_);
v___x_3477_ = 92;
v___x_3478_ = lean_uint32_dec_eq(v_c_3476_, v___x_3477_);
if (v___x_3478_ == 0)
{
lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3479_ = lean_box_uint32(v_c_3476_);
v___x_3480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3480_, 0, v___x_3479_);
return v___x_3480_;
}
else
{
lean_object* v___x_3481_; lean_object* v___x_3482_; 
v___x_3481_ = lean_unsigned_to_nat(2u);
v___x_3482_ = l_Lean_Syntax_decodeQuotedChar(v_s_3474_, v___x_3481_);
if (lean_obj_tag(v___x_3482_) == 0)
{
lean_object* v___x_3483_; 
v___x_3483_ = lean_box(0);
return v___x_3483_;
}
else
{
lean_object* v_val_3484_; lean_object* v___x_3486_; uint8_t v_isShared_3487_; uint8_t v_isSharedCheck_3492_; 
v_val_3484_ = lean_ctor_get(v___x_3482_, 0);
v_isSharedCheck_3492_ = !lean_is_exclusive(v___x_3482_);
if (v_isSharedCheck_3492_ == 0)
{
v___x_3486_ = v___x_3482_;
v_isShared_3487_ = v_isSharedCheck_3492_;
goto v_resetjp_3485_;
}
else
{
lean_inc(v_val_3484_);
lean_dec(v___x_3482_);
v___x_3486_ = lean_box(0);
v_isShared_3487_ = v_isSharedCheck_3492_;
goto v_resetjp_3485_;
}
v_resetjp_3485_:
{
lean_object* v_fst_3488_; lean_object* v___x_3490_; 
v_fst_3488_ = lean_ctor_get(v_val_3484_, 0);
lean_inc(v_fst_3488_);
lean_dec(v_val_3484_);
if (v_isShared_3487_ == 0)
{
lean_ctor_set(v___x_3486_, 0, v_fst_3488_);
v___x_3490_ = v___x_3486_;
goto v_reusejp_3489_;
}
else
{
lean_object* v_reuseFailAlloc_3491_; 
v_reuseFailAlloc_3491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3491_, 0, v_fst_3488_);
v___x_3490_ = v_reuseFailAlloc_3491_;
goto v_reusejp_3489_;
}
v_reusejp_3489_:
{
return v___x_3490_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit___boxed(lean_object* v_s_3493_){
_start:
{
lean_object* v_res_3494_; 
v_res_3494_ = l_Lean_Syntax_decodeCharLit(v_s_3493_);
lean_dec_ref(v_s_3493_);
return v_res_3494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f(lean_object* v_stx_3495_){
_start:
{
lean_object* v___x_3496_; lean_object* v___x_3497_; 
v___x_3496_ = ((lean_object*)(l_Lean_Syntax_mkCharLit___closed__1));
v___x_3497_ = l_Lean_Syntax_isLit_x3f(v___x_3496_, v_stx_3495_);
if (lean_obj_tag(v___x_3497_) == 0)
{
lean_object* v___x_3498_; 
v___x_3498_ = lean_box(0);
return v___x_3498_;
}
else
{
lean_object* v_val_3499_; lean_object* v___x_3500_; 
v_val_3499_ = lean_ctor_get(v___x_3497_, 0);
lean_inc(v_val_3499_);
lean_dec_ref_known(v___x_3497_, 1);
v___x_3500_ = l_Lean_Syntax_decodeCharLit(v_val_3499_);
lean_dec(v_val_3499_);
return v___x_3500_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f___boxed(lean_object* v_stx_3501_){
_start:
{
lean_object* v_res_3502_; 
v_res_3502_ = l_Lean_Syntax_isCharLit_x3f(v_stx_3501_);
lean_dec(v_stx_3501_);
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeByteStrLitAux(lean_object* v_s_3503_, lean_object* v_i_3504_, lean_object* v_acc_3505_){
_start:
{
uint32_t v_c_3506_; uint32_t v___x_3507_; uint8_t v___x_3508_; 
v_c_3506_ = lean_string_utf8_get(v_s_3503_, v_i_3504_);
v___x_3507_ = 34;
v___x_3508_ = lean_uint32_dec_eq(v_c_3506_, v___x_3507_);
if (v___x_3508_ == 0)
{
lean_object* v_i_3509_; uint8_t v___x_3510_; 
v_i_3509_ = lean_string_utf8_next(v_s_3503_, v_i_3504_);
lean_dec(v_i_3504_);
v___x_3510_ = lean_string_utf8_at_end(v_s_3503_, v_i_3509_);
if (v___x_3510_ == 0)
{
uint32_t v___x_3511_; uint8_t v___x_3512_; 
v___x_3511_ = 92;
v___x_3512_ = lean_uint32_dec_eq(v_c_3506_, v___x_3511_);
if (v___x_3512_ == 0)
{
lean_object* v___x_3513_; lean_object* v___x_3514_; uint8_t v___x_3515_; 
v___x_3513_ = lean_uint32_to_nat(v_c_3506_);
v___x_3514_ = lean_unsigned_to_nat(128u);
v___x_3515_ = lean_nat_dec_lt(v___x_3513_, v___x_3514_);
if (v___x_3515_ == 0)
{
lean_object* v___x_3516_; 
lean_dec(v___x_3513_);
lean_dec(v_i_3509_);
lean_dec_ref(v_acc_3505_);
lean_dec_ref(v_s_3503_);
v___x_3516_ = lean_box(0);
return v___x_3516_;
}
else
{
uint8_t v___x_3517_; lean_object* v___x_3518_; 
v___x_3517_ = lean_uint8_of_nat(v___x_3513_);
lean_dec(v___x_3513_);
v___x_3518_ = lean_byte_array_push(v_acc_3505_, v___x_3517_);
v_i_3504_ = v_i_3509_;
v_acc_3505_ = v___x_3518_;
goto _start;
}
}
else
{
uint32_t v___x_3520_; uint32_t v___x_3521_; uint8_t v___x_3522_; 
v___x_3520_ = lean_string_utf8_get(v_s_3503_, v_i_3509_);
v___x_3521_ = 117;
v___x_3522_ = lean_uint32_dec_eq(v___x_3520_, v___x_3521_);
if (v___x_3522_ == 0)
{
lean_object* v___x_3523_; 
v___x_3523_ = l_Lean_Syntax_decodeQuotedChar(v_s_3503_, v_i_3509_);
if (lean_obj_tag(v___x_3523_) == 0)
{
lean_object* v___x_3524_; 
lean_inc_ref(v_s_3503_);
v___x_3524_ = l_Lean_Syntax_decodeStringGap(v_s_3503_, v_i_3509_);
lean_dec(v_i_3509_);
if (lean_obj_tag(v___x_3524_) == 0)
{
lean_object* v___x_3525_; 
lean_dec_ref(v_acc_3505_);
lean_dec_ref(v_s_3503_);
v___x_3525_ = lean_box(0);
return v___x_3525_;
}
else
{
lean_object* v_val_3526_; 
v_val_3526_ = lean_ctor_get(v___x_3524_, 0);
lean_inc(v_val_3526_);
lean_dec_ref_known(v___x_3524_, 1);
v_i_3504_ = v_val_3526_;
goto _start;
}
}
else
{
lean_object* v_val_3528_; lean_object* v_fst_3529_; lean_object* v_snd_3530_; uint32_t v___x_3531_; lean_object* v___x_3532_; uint8_t v___x_3533_; lean_object* v___x_3534_; 
lean_dec(v_i_3509_);
v_val_3528_ = lean_ctor_get(v___x_3523_, 0);
lean_inc(v_val_3528_);
lean_dec_ref_known(v___x_3523_, 1);
v_fst_3529_ = lean_ctor_get(v_val_3528_, 0);
lean_inc(v_fst_3529_);
v_snd_3530_ = lean_ctor_get(v_val_3528_, 1);
lean_inc(v_snd_3530_);
lean_dec(v_val_3528_);
v___x_3531_ = lean_unbox_uint32(v_fst_3529_);
lean_dec(v_fst_3529_);
v___x_3532_ = lean_uint32_to_nat(v___x_3531_);
v___x_3533_ = lean_uint8_of_nat(v___x_3532_);
lean_dec(v___x_3532_);
v___x_3534_ = lean_byte_array_push(v_acc_3505_, v___x_3533_);
v_i_3504_ = v_snd_3530_;
v_acc_3505_ = v___x_3534_;
goto _start;
}
}
else
{
lean_object* v___x_3536_; 
lean_dec(v_i_3509_);
lean_dec_ref(v_acc_3505_);
lean_dec_ref(v_s_3503_);
v___x_3536_ = lean_box(0);
return v___x_3536_;
}
}
}
else
{
lean_object* v___x_3537_; 
lean_dec(v_i_3509_);
lean_dec_ref(v_acc_3505_);
lean_dec_ref(v_s_3503_);
v___x_3537_ = lean_box(0);
return v___x_3537_;
}
}
else
{
lean_object* v___x_3538_; 
lean_dec(v_i_3504_);
lean_dec_ref(v_s_3503_);
v___x_3538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3538_, 0, v_acc_3505_);
return v___x_3538_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeByteStrLit(lean_object* v_s_3539_){
_start:
{
lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; 
v___x_3540_ = lean_unsigned_to_nat(2u);
v___x_3541_ = l_ByteArray_empty;
v___x_3542_ = l_Lean_Syntax_decodeByteStrLitAux(v_s_3539_, v___x_3540_, v___x_3541_);
return v___x_3542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isByteStrLit_x3f(lean_object* v_stx_3543_){
_start:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; 
v___x_3544_ = ((lean_object*)(l_Lean_byteStrLitKind___closed__1));
v___x_3545_ = l_Lean_Syntax_isLit_x3f(v___x_3544_, v_stx_3543_);
if (lean_obj_tag(v___x_3545_) == 0)
{
lean_object* v___x_3546_; 
v___x_3546_ = lean_box(0);
return v___x_3546_;
}
else
{
lean_object* v_val_3547_; lean_object* v___x_3548_; 
v_val_3547_ = lean_ctor_get(v___x_3545_, 0);
lean_inc(v_val_3547_);
lean_dec_ref_known(v___x_3545_, 1);
v___x_3548_ = l_Lean_Syntax_decodeByteStrLit(v_val_3547_);
return v___x_3548_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isByteStrLit_x3f___boxed(lean_object* v_stx_3549_){
_start:
{
lean_object* v_res_3550_; 
v_res_3550_ = l_Lean_Syntax_isByteStrLit_x3f(v_stx_3549_);
lean_dec(v_stx_3549_);
return v_res_3550_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(uint32_t v___y_3551_){
_start:
{
uint32_t v___x_3573_; uint8_t v___x_3574_; 
v___x_3573_ = 65;
v___x_3574_ = lean_uint32_dec_le(v___x_3573_, v___y_3551_);
if (v___x_3574_ == 0)
{
goto v___jp_3568_;
}
else
{
uint32_t v___x_3575_; uint8_t v___x_3576_; 
v___x_3575_ = 90;
v___x_3576_ = lean_uint32_dec_le(v___y_3551_, v___x_3575_);
if (v___x_3576_ == 0)
{
goto v___jp_3568_;
}
else
{
return v___x_3576_;
}
}
v___jp_3552_:
{
uint32_t v___x_3553_; uint8_t v___x_3554_; 
v___x_3553_ = 95;
v___x_3554_ = lean_uint32_dec_eq(v___y_3551_, v___x_3553_);
if (v___x_3554_ == 0)
{
uint32_t v___x_3555_; uint8_t v___x_3556_; 
v___x_3555_ = 39;
v___x_3556_ = lean_uint32_dec_eq(v___y_3551_, v___x_3555_);
if (v___x_3556_ == 0)
{
uint32_t v___x_3557_; uint8_t v___x_3558_; 
v___x_3557_ = 33;
v___x_3558_ = lean_uint32_dec_eq(v___y_3551_, v___x_3557_);
if (v___x_3558_ == 0)
{
uint32_t v___x_3559_; uint8_t v___x_3560_; 
v___x_3559_ = 63;
v___x_3560_ = lean_uint32_dec_eq(v___y_3551_, v___x_3559_);
if (v___x_3560_ == 0)
{
uint8_t v___x_3561_; 
v___x_3561_ = l_Lean_isLetterLike(v___y_3551_);
if (v___x_3561_ == 0)
{
uint8_t v___x_3562_; 
v___x_3562_ = l_Lean_isSubScriptAlnum(v___y_3551_);
return v___x_3562_;
}
else
{
return v___x_3561_;
}
}
else
{
return v___x_3560_;
}
}
else
{
return v___x_3558_;
}
}
else
{
return v___x_3556_;
}
}
else
{
return v___x_3554_;
}
}
v___jp_3563_:
{
uint32_t v___x_3564_; uint8_t v___x_3565_; 
v___x_3564_ = 48;
v___x_3565_ = lean_uint32_dec_le(v___x_3564_, v___y_3551_);
if (v___x_3565_ == 0)
{
goto v___jp_3552_;
}
else
{
uint32_t v___x_3566_; uint8_t v___x_3567_; 
v___x_3566_ = 57;
v___x_3567_ = lean_uint32_dec_le(v___y_3551_, v___x_3566_);
if (v___x_3567_ == 0)
{
goto v___jp_3552_;
}
else
{
return v___x_3567_;
}
}
}
v___jp_3568_:
{
uint32_t v___x_3569_; uint8_t v___x_3570_; 
v___x_3569_ = 97;
v___x_3570_ = lean_uint32_dec_le(v___x_3569_, v___y_3551_);
if (v___x_3570_ == 0)
{
goto v___jp_3563_;
}
else
{
uint32_t v___x_3571_; uint8_t v___x_3572_; 
v___x_3571_ = 122;
v___x_3572_ = lean_uint32_dec_le(v___y_3551_, v___x_3571_);
if (v___x_3572_ == 0)
{
goto v___jp_3563_;
}
else
{
return v___x_3572_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0___boxed(lean_object* v___y_3577_){
_start:
{
uint32_t v___y_513__boxed_3578_; uint8_t v_res_3579_; lean_object* v_r_3580_; 
v___y_513__boxed_3578_ = lean_unbox_uint32(v___y_3577_);
lean_dec(v___y_3577_);
v_res_3579_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(v___y_513__boxed_3578_);
v_r_3580_ = lean_box(v_res_3579_);
return v_r_3580_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(uint32_t v___x_3581_, uint32_t v___x_3582_, uint32_t v___y_3583_){
_start:
{
uint8_t v___x_3584_; 
v___x_3584_ = lean_uint32_dec_le(v___x_3581_, v___y_3583_);
if (v___x_3584_ == 0)
{
return v___x_3584_;
}
else
{
uint8_t v___x_3585_; 
v___x_3585_ = lean_uint32_dec_le(v___y_3583_, v___x_3582_);
return v___x_3585_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed(lean_object* v___x_3586_, lean_object* v___x_3587_, lean_object* v___y_3588_){
_start:
{
uint32_t v___x_566__boxed_3589_; uint32_t v___x_567__boxed_3590_; uint32_t v___y_568__boxed_3591_; uint8_t v_res_3592_; lean_object* v_r_3593_; 
v___x_566__boxed_3589_ = lean_unbox_uint32(v___x_3586_);
lean_dec(v___x_3586_);
v___x_567__boxed_3590_ = lean_unbox_uint32(v___x_3587_);
lean_dec(v___x_3587_);
v___y_568__boxed_3591_ = lean_unbox_uint32(v___y_3588_);
lean_dec(v___y_3588_);
v_res_3592_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(v___x_566__boxed_3589_, v___x_567__boxed_3590_, v___y_568__boxed_3591_);
v_r_3593_ = lean_box(v_res_3592_);
return v_r_3593_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(uint8_t v___x_3594_, uint8_t v___x_3595_, uint32_t v_x_3596_){
_start:
{
uint32_t v___x_3597_; uint8_t v___x_3598_; 
v___x_3597_ = 187;
v___x_3598_ = lean_uint32_dec_eq(v_x_3596_, v___x_3597_);
if (v___x_3598_ == 0)
{
return v___x_3594_;
}
else
{
return v___x_3595_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed(lean_object* v___x_3599_, lean_object* v___x_3600_, lean_object* v_x_3601_){
_start:
{
uint8_t v___x_579__boxed_3602_; uint8_t v___x_580__boxed_3603_; uint32_t v_x_581__boxed_3604_; uint8_t v_res_3605_; lean_object* v_r_3606_; 
v___x_579__boxed_3602_ = lean_unbox(v___x_3599_);
v___x_580__boxed_3603_ = lean_unbox(v___x_3600_);
v_x_581__boxed_3604_ = lean_unbox_uint32(v_x_3601_);
lean_dec(v_x_3601_);
v_res_3605_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(v___x_579__boxed_3602_, v___x_580__boxed_3603_, v_x_581__boxed_3604_);
v_r_3606_ = lean_box(v_res_3605_);
return v_r_3606_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_3608_; lean_object* v___x_3609_; 
v___x_3608_ = 48;
v___x_3609_ = lean_box_uint32(v___x_3608_);
return v___x_3609_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2(void){
_start:
{
uint32_t v___x_3610_; lean_object* v___x_3611_; 
v___x_3610_ = 57;
v___x_3611_ = lean_box_uint32(v___x_3610_);
return v___x_3611_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1(void){
_start:
{
lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___f_3614_; 
v___x_3612_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1;
v___x_3613_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2;
v___f_3614_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3614_, 0, v___x_3612_);
lean_closure_set(v___f_3614_, 1, v___x_3613_);
return v___f_3614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(lean_object* v_ss_3615_, lean_object* v_acc_3616_){
_start:
{
lean_object* v_ss_3618_; lean_object* v_acc_3619_; uint8_t v___x_3628_; 
lean_inc_ref(v_ss_3615_);
v___x_3628_ = lean_substring_isempty(v_ss_3615_);
if (v___x_3628_ == 0)
{
uint32_t v_curr_3629_; uint32_t v___x_3630_; uint8_t v___x_3631_; 
lean_inc_ref(v_ss_3615_);
v_curr_3629_ = lean_substring_front(v_ss_3615_);
v___x_3630_ = 171;
v___x_3631_ = lean_uint32_dec_eq(v_curr_3629_, v___x_3630_);
if (v___x_3631_ == 0)
{
lean_object* v___f_3632_; uint32_t v___x_3668_; uint8_t v___x_3669_; 
v___f_3632_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__0));
v___x_3668_ = 65;
v___x_3669_ = lean_uint32_dec_le(v___x_3668_, v_curr_3629_);
if (v___x_3669_ == 0)
{
goto v___jp_3663_;
}
else
{
uint32_t v___x_3670_; uint8_t v___x_3671_; 
v___x_3670_ = 90;
v___x_3671_ = lean_uint32_dec_le(v_curr_3629_, v___x_3670_);
if (v___x_3671_ == 0)
{
goto v___jp_3663_;
}
else
{
goto v___jp_3633_;
}
}
v___jp_3633_:
{
lean_object* v_idPart_3634_; lean_object* v_startPos_3635_; lean_object* v_stopPos_3636_; lean_object* v_startPos_3637_; lean_object* v_stopPos_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; 
lean_inc_ref(v_ss_3615_);
v_idPart_3634_ = lean_substring_takewhile(v_ss_3615_, v___f_3632_);
v_startPos_3635_ = lean_ctor_get(v_idPart_3634_, 1);
v_stopPos_3636_ = lean_ctor_get(v_idPart_3634_, 2);
v_startPos_3637_ = lean_ctor_get(v_ss_3615_, 1);
v_stopPos_3638_ = lean_ctor_get(v_ss_3615_, 2);
v___x_3639_ = lean_nat_sub(v_stopPos_3636_, v_startPos_3635_);
v___x_3640_ = lean_nat_sub(v_stopPos_3638_, v_startPos_3637_);
v___x_3641_ = lean_substring_extract(v_ss_3615_, v___x_3639_, v___x_3640_);
v___x_3642_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3642_, 0, v_idPart_3634_);
lean_ctor_set(v___x_3642_, 1, v_acc_3616_);
v_ss_3618_ = v___x_3641_;
v_acc_3619_ = v___x_3642_;
goto v___jp_3617_;
}
v___jp_3643_:
{
uint32_t v___x_3644_; uint8_t v___x_3645_; 
v___x_3644_ = 95;
v___x_3645_ = lean_uint32_dec_eq(v_curr_3629_, v___x_3644_);
if (v___x_3645_ == 0)
{
uint8_t v___x_3646_; 
v___x_3646_ = l_Lean_isLetterLike(v_curr_3629_);
if (v___x_3646_ == 0)
{
uint32_t v___x_3647_; uint8_t v___x_3648_; 
v___x_3647_ = 48;
v___x_3648_ = lean_uint32_dec_le(v___x_3647_, v_curr_3629_);
if (v___x_3648_ == 0)
{
lean_object* v___x_3649_; 
lean_dec(v_acc_3616_);
lean_dec_ref(v_ss_3615_);
v___x_3649_ = lean_box(0);
return v___x_3649_;
}
else
{
uint32_t v___x_3650_; uint8_t v___x_3651_; 
v___x_3650_ = 57;
v___x_3651_ = lean_uint32_dec_le(v_curr_3629_, v___x_3650_);
if (v___x_3651_ == 0)
{
lean_object* v___x_3652_; 
lean_dec(v_acc_3616_);
lean_dec_ref(v_ss_3615_);
v___x_3652_ = lean_box(0);
return v___x_3652_;
}
else
{
lean_object* v___f_3653_; lean_object* v_idPart_3654_; lean_object* v_startPos_3655_; lean_object* v_stopPos_3656_; lean_object* v_startPos_3657_; lean_object* v_stopPos_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; 
v___f_3653_ = lean_obj_once(&l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1, &l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1_once, _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1);
lean_inc_ref(v_ss_3615_);
v_idPart_3654_ = lean_substring_takewhile(v_ss_3615_, v___f_3653_);
v_startPos_3655_ = lean_ctor_get(v_idPart_3654_, 1);
v_stopPos_3656_ = lean_ctor_get(v_idPart_3654_, 2);
v_startPos_3657_ = lean_ctor_get(v_ss_3615_, 1);
v_stopPos_3658_ = lean_ctor_get(v_ss_3615_, 2);
v___x_3659_ = lean_nat_sub(v_stopPos_3656_, v_startPos_3655_);
v___x_3660_ = lean_nat_sub(v_stopPos_3658_, v_startPos_3657_);
v___x_3661_ = lean_substring_extract(v_ss_3615_, v___x_3659_, v___x_3660_);
v___x_3662_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3662_, 0, v_idPart_3654_);
lean_ctor_set(v___x_3662_, 1, v_acc_3616_);
v_ss_3618_ = v___x_3661_;
v_acc_3619_ = v___x_3662_;
goto v___jp_3617_;
}
}
}
else
{
goto v___jp_3633_;
}
}
else
{
goto v___jp_3633_;
}
}
v___jp_3663_:
{
uint32_t v___x_3664_; uint8_t v___x_3665_; 
v___x_3664_ = 97;
v___x_3665_ = lean_uint32_dec_le(v___x_3664_, v_curr_3629_);
if (v___x_3665_ == 0)
{
goto v___jp_3643_;
}
else
{
uint32_t v___x_3666_; uint8_t v___x_3667_; 
v___x_3666_ = 122;
v___x_3667_ = lean_uint32_dec_le(v_curr_3629_, v___x_3666_);
if (v___x_3667_ == 0)
{
goto v___jp_3643_;
}
else
{
goto v___jp_3633_;
}
}
}
}
else
{
lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___f_3674_; lean_object* v_escapedPart_3675_; lean_object* v_str_3676_; lean_object* v_startPos_3677_; lean_object* v_stopPos_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3698_; 
v___x_3672_ = lean_box(v___x_3631_);
v___x_3673_ = lean_box(v___x_3628_);
v___f_3674_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed), 3, 2);
lean_closure_set(v___f_3674_, 0, v___x_3672_);
lean_closure_set(v___f_3674_, 1, v___x_3673_);
lean_inc_ref(v_ss_3615_);
v_escapedPart_3675_ = lean_substring_takewhile(v_ss_3615_, v___f_3674_);
v_str_3676_ = lean_ctor_get(v_escapedPart_3675_, 0);
v_startPos_3677_ = lean_ctor_get(v_escapedPart_3675_, 1);
v_stopPos_3678_ = lean_ctor_get(v_escapedPart_3675_, 2);
v_isSharedCheck_3698_ = !lean_is_exclusive(v_escapedPart_3675_);
if (v_isSharedCheck_3698_ == 0)
{
v___x_3680_ = v_escapedPart_3675_;
v_isShared_3681_ = v_isSharedCheck_3698_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_stopPos_3678_);
lean_inc(v_startPos_3677_);
lean_inc(v_str_3676_);
lean_dec(v_escapedPart_3675_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3698_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v_startPos_3682_; lean_object* v_stopPos_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v_escapedPart_3687_; 
v_startPos_3682_ = lean_ctor_get(v_ss_3615_, 1);
v_stopPos_3683_ = lean_ctor_get(v_ss_3615_, 2);
v___x_3684_ = lean_string_utf8_next(v_str_3676_, v_stopPos_3678_);
lean_dec(v_stopPos_3678_);
lean_inc(v_stopPos_3683_);
v___x_3685_ = lean_string_pos_min(v_stopPos_3683_, v___x_3684_);
lean_inc(v___x_3685_);
lean_inc(v_startPos_3677_);
if (v_isShared_3681_ == 0)
{
lean_ctor_set(v___x_3680_, 2, v___x_3685_);
v_escapedPart_3687_ = v___x_3680_;
goto v_reusejp_3686_;
}
else
{
lean_object* v_reuseFailAlloc_3697_; 
v_reuseFailAlloc_3697_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3697_, 0, v_str_3676_);
lean_ctor_set(v_reuseFailAlloc_3697_, 1, v_startPos_3677_);
lean_ctor_set(v_reuseFailAlloc_3697_, 2, v___x_3685_);
v_escapedPart_3687_ = v_reuseFailAlloc_3697_;
goto v_reusejp_3686_;
}
v_reusejp_3686_:
{
lean_object* v___x_3688_; lean_object* v___x_3689_; uint32_t v___x_3690_; uint32_t v___x_3691_; uint8_t v___x_3692_; 
v___x_3688_ = lean_nat_sub(v___x_3685_, v_startPos_3677_);
lean_dec(v_startPos_3677_);
lean_dec(v___x_3685_);
lean_inc(v___x_3688_);
lean_inc_ref_n(v_escapedPart_3687_, 2);
v___x_3689_ = lean_substring_prev(v_escapedPart_3687_, v___x_3688_);
v___x_3690_ = lean_substring_get(v_escapedPart_3687_, v___x_3689_);
v___x_3691_ = 187;
v___x_3692_ = lean_uint32_dec_eq(v___x_3690_, v___x_3691_);
if (v___x_3692_ == 0)
{
lean_object* v___x_3693_; 
lean_dec(v___x_3688_);
lean_dec_ref(v_escapedPart_3687_);
lean_dec(v_acc_3616_);
lean_dec_ref(v_ss_3615_);
v___x_3693_ = lean_box(0);
return v___x_3693_;
}
else
{
lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; 
v___x_3694_ = lean_nat_sub(v_stopPos_3683_, v_startPos_3682_);
v___x_3695_ = lean_substring_extract(v_ss_3615_, v___x_3688_, v___x_3694_);
v___x_3696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3696_, 0, v_escapedPart_3687_);
lean_ctor_set(v___x_3696_, 1, v_acc_3616_);
v_ss_3618_ = v___x_3695_;
v_acc_3619_ = v___x_3696_;
goto v___jp_3617_;
}
}
}
}
}
else
{
lean_object* v___x_3699_; 
lean_dec(v_acc_3616_);
lean_dec_ref(v_ss_3615_);
v___x_3699_ = lean_box(0);
return v___x_3699_;
}
v___jp_3617_:
{
uint32_t v___x_3620_; uint32_t v___x_3621_; uint8_t v___x_3622_; 
lean_inc_ref(v_ss_3618_);
v___x_3620_ = lean_substring_front(v_ss_3618_);
v___x_3621_ = 46;
v___x_3622_ = lean_uint32_dec_eq(v___x_3620_, v___x_3621_);
if (v___x_3622_ == 0)
{
uint8_t v___x_3623_; 
v___x_3623_ = lean_substring_isempty(v_ss_3618_);
if (v___x_3623_ == 0)
{
lean_object* v___x_3624_; 
lean_dec(v_acc_3619_);
v___x_3624_ = lean_box(0);
return v___x_3624_;
}
else
{
return v_acc_3619_;
}
}
else
{
lean_object* v___x_3625_; lean_object* v___x_3626_; 
v___x_3625_ = lean_unsigned_to_nat(1u);
v___x_3626_ = lean_substring_drop(v_ss_3618_, v___x_3625_);
v_ss_3615_ = v___x_3626_;
v_acc_3616_ = v_acc_3619_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_splitNameLit(lean_object* v_ss_3700_){
_start:
{
lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; 
v___x_3701_ = lean_box(0);
v___x_3702_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(v_ss_3700_, v___x_3701_);
v___x_3703_ = l_List_reverse___redArg(v___x_3702_);
return v___x_3703_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3(void){
_start:
{
lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; 
v___x_3707_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__2));
v___x_3708_ = lean_unsigned_to_nat(10u);
v___x_3709_ = lean_unsigned_to_nat(1322u);
v___x_3710_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__1));
v___x_3711_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__0));
v___x_3712_ = l_mkPanicMessageWithDecl(v___x_3711_, v___x_3710_, v___x_3709_, v___x_3708_, v___x_3707_);
return v___x_3712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(lean_object* v_as_3713_, size_t v_i_3714_, size_t v_stop_3715_, lean_object* v_b_3716_){
_start:
{
uint8_t v___x_3717_; 
v___x_3717_ = lean_usize_dec_eq(v_i_3714_, v_stop_3715_);
if (v___x_3717_ == 0)
{
size_t v___x_3718_; size_t v___x_3719_; lean_object* v___x_3720_; lean_object* v_comp_3721_; uint32_t v___x_3722_; uint32_t v___x_3723_; uint8_t v___x_3724_; 
v___x_3718_ = ((size_t)1ULL);
v___x_3719_ = lean_usize_sub(v_i_3714_, v___x_3718_);
v___x_3720_ = lean_array_uget_borrowed(v_as_3713_, v___x_3719_);
lean_inc(v___x_3720_);
v_comp_3721_ = lean_substring_tostring(v___x_3720_);
lean_inc_ref(v_comp_3721_);
v___x_3722_ = lean_string_front(v_comp_3721_);
v___x_3723_ = 171;
v___x_3724_ = lean_uint32_dec_eq(v___x_3722_, v___x_3723_);
if (v___x_3724_ == 0)
{
uint32_t v___x_3725_; uint8_t v___x_3726_; 
v___x_3725_ = 48;
v___x_3726_ = lean_uint32_dec_le(v___x_3725_, v___x_3722_);
if (v___x_3726_ == 0)
{
lean_object* v___x_3727_; 
v___x_3727_ = l_Lean_Name_str___override(v_b_3716_, v_comp_3721_);
v_i_3714_ = v___x_3719_;
v_b_3716_ = v___x_3727_;
goto _start;
}
else
{
uint32_t v___x_3729_; uint8_t v___x_3730_; 
v___x_3729_ = 57;
v___x_3730_ = lean_uint32_dec_le(v___x_3722_, v___x_3729_);
if (v___x_3730_ == 0)
{
lean_object* v___x_3731_; 
v___x_3731_ = l_Lean_Name_str___override(v_b_3716_, v_comp_3721_);
v_i_3714_ = v___x_3719_;
v_b_3716_ = v___x_3731_;
goto _start;
}
else
{
lean_object* v___x_3733_; 
v___x_3733_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_comp_3721_);
if (lean_obj_tag(v___x_3733_) == 0)
{
lean_object* v___x_3734_; lean_object* v___x_3735_; 
lean_dec(v_b_3716_);
v___x_3734_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3);
v___x_3735_ = l_panic___at___00__private_Init_Prelude_0__Lean_assembleParts_spec__0(v___x_3734_);
v_i_3714_ = v___x_3719_;
v_b_3716_ = v___x_3735_;
goto _start;
}
else
{
lean_object* v_val_3737_; lean_object* v___x_3738_; 
v_val_3737_ = lean_ctor_get(v___x_3733_, 0);
lean_inc(v_val_3737_);
lean_dec_ref_known(v___x_3733_, 1);
v___x_3738_ = l_Lean_Name_num___override(v_b_3716_, v_val_3737_);
v_i_3714_ = v___x_3719_;
v_b_3716_ = v___x_3738_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; 
v___x_3740_ = lean_unsigned_to_nat(1u);
v___x_3741_ = lean_string_drop(v_comp_3721_, v___x_3740_);
v___x_3742_ = lean_string_dropright(v___x_3741_, v___x_3740_);
v___x_3743_ = l_Lean_Name_str___override(v_b_3716_, v___x_3742_);
v_i_3714_ = v___x_3719_;
v_b_3716_ = v___x_3743_;
goto _start;
}
}
else
{
return v_b_3716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___boxed(lean_object* v_as_3745_, lean_object* v_i_3746_, lean_object* v_stop_3747_, lean_object* v_b_3748_){
_start:
{
size_t v_i_boxed_3749_; size_t v_stop_boxed_3750_; lean_object* v_res_3751_; 
v_i_boxed_3749_ = lean_unbox_usize(v_i_3746_);
lean_dec(v_i_3746_);
v_stop_boxed_3750_ = lean_unbox_usize(v_stop_3747_);
lean_dec(v_stop_3747_);
v_res_3751_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(v_as_3745_, v_i_boxed_3749_, v_stop_boxed_3750_, v_b_3748_);
lean_dec_ref(v_as_3745_);
return v_res_3751_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toName(lean_object* v_s_3752_){
_start:
{
lean_object* v___x_3753_; lean_object* v___x_3754_; 
v___x_3753_ = lean_box(0);
v___x_3754_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(v_s_3752_, v___x_3753_);
if (lean_obj_tag(v___x_3754_) == 0)
{
lean_object* v___x_3755_; 
v___x_3755_ = lean_box(0);
return v___x_3755_;
}
else
{
lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; uint8_t v___x_3760_; 
v___x_3756_ = lean_box(0);
v___x_3757_ = lean_array_mk(v___x_3754_);
v___x_3758_ = lean_array_get_size(v___x_3757_);
v___x_3759_ = lean_unsigned_to_nat(0u);
v___x_3760_ = lean_nat_dec_lt(v___x_3759_, v___x_3758_);
if (v___x_3760_ == 0)
{
lean_dec_ref(v___x_3757_);
return v___x_3756_;
}
else
{
size_t v___x_3761_; size_t v___x_3762_; lean_object* v___x_3763_; 
v___x_3761_ = lean_usize_of_nat(v___x_3758_);
v___x_3762_ = ((size_t)0ULL);
v___x_3763_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(v___x_3757_, v___x_3761_, v___x_3762_, v___x_3756_);
lean_dec_ref(v___x_3757_);
return v___x_3763_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_toName(lean_object* v_s_3764_){
_start:
{
lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; 
v___x_3765_ = lean_unsigned_to_nat(0u);
v___x_3766_ = lean_string_utf8_byte_size(v_s_3764_);
v___x_3767_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3767_, 0, v_s_3764_);
lean_ctor_set(v___x_3767_, 1, v___x_3765_);
lean_ctor_set(v___x_3767_, 2, v___x_3766_);
v___x_3768_ = l_Substring_Raw_toName(v___x_3767_);
return v___x_3768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNameLit(lean_object* v_s_3769_){
_start:
{
lean_object* v___x_3770_; uint32_t v___x_3771_; uint32_t v___x_3772_; uint8_t v___x_3773_; 
v___x_3770_ = lean_unsigned_to_nat(0u);
v___x_3771_ = lean_string_utf8_get(v_s_3769_, v___x_3770_);
v___x_3772_ = 96;
v___x_3773_ = lean_uint32_dec_eq(v___x_3771_, v___x_3772_);
if (v___x_3773_ == 0)
{
lean_object* v___x_3774_; 
lean_dec_ref(v_s_3769_);
v___x_3774_ = lean_box(0);
return v___x_3774_;
}
else
{
lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; 
v___x_3775_ = lean_string_utf8_byte_size(v_s_3769_);
v___x_3776_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3776_, 0, v_s_3769_);
lean_ctor_set(v___x_3776_, 1, v___x_3770_);
lean_ctor_set(v___x_3776_, 2, v___x_3775_);
v___x_3777_ = lean_unsigned_to_nat(1u);
v___x_3778_ = lean_substring_drop(v___x_3776_, v___x_3777_);
v___x_3779_ = l_Substring_Raw_toName(v___x_3778_);
if (lean_obj_tag(v___x_3779_) == 0)
{
lean_object* v___x_3780_; 
v___x_3780_ = lean_box(0);
return v___x_3780_;
}
else
{
lean_object* v___x_3781_; 
v___x_3781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3781_, 0, v___x_3779_);
return v___x_3781_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f(lean_object* v_stx_3782_){
_start:
{
lean_object* v___x_3783_; lean_object* v___x_3784_; 
v___x_3783_ = ((lean_object*)(l_Lean_Syntax_mkNameLit___closed__1));
v___x_3784_ = l_Lean_Syntax_isLit_x3f(v___x_3783_, v_stx_3782_);
if (lean_obj_tag(v___x_3784_) == 0)
{
lean_object* v___x_3785_; 
v___x_3785_ = lean_box(0);
return v___x_3785_;
}
else
{
lean_object* v_val_3786_; lean_object* v___x_3787_; 
v_val_3786_ = lean_ctor_get(v___x_3784_, 0);
lean_inc(v_val_3786_);
lean_dec_ref_known(v___x_3784_, 1);
v___x_3787_ = l_Lean_Syntax_decodeNameLit(v_val_3786_);
return v___x_3787_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f___boxed(lean_object* v_stx_3788_){
_start:
{
lean_object* v_res_3789_; 
v_res_3789_ = l_Lean_Syntax_isNameLit_x3f(v_stx_3788_);
lean_dec(v_stx_3788_);
return v_res_3789_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasArgs(lean_object* v_x_3790_){
_start:
{
if (lean_obj_tag(v_x_3790_) == 1)
{
lean_object* v_args_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; uint8_t v___x_3794_; 
v_args_3791_ = lean_ctor_get(v_x_3790_, 2);
v___x_3792_ = lean_unsigned_to_nat(0u);
v___x_3793_ = lean_array_get_size(v_args_3791_);
v___x_3794_ = lean_nat_dec_lt(v___x_3792_, v___x_3793_);
return v___x_3794_;
}
else
{
uint8_t v___x_3795_; 
v___x_3795_ = 0;
return v___x_3795_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasArgs___boxed(lean_object* v_x_3796_){
_start:
{
uint8_t v_res_3797_; lean_object* v_r_3798_; 
v_res_3797_ = l_Lean_Syntax_hasArgs(v_x_3796_);
lean_dec(v_x_3796_);
v_r_3798_ = lean_box(v_res_3797_);
return v_r_3798_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAtom(lean_object* v_x_3799_){
_start:
{
if (lean_obj_tag(v_x_3799_) == 2)
{
uint8_t v___x_3800_; 
v___x_3800_ = 1;
return v___x_3800_;
}
else
{
uint8_t v___x_3801_; 
v___x_3801_ = 0;
return v___x_3801_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAtom___boxed(lean_object* v_x_3802_){
_start:
{
uint8_t v_res_3803_; lean_object* v_r_3804_; 
v_res_3803_ = l_Lean_Syntax_isAtom(v_x_3802_);
lean_dec(v_x_3802_);
v_r_3804_ = lean_box(v_res_3803_);
return v_r_3804_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isToken(lean_object* v_token_3805_, lean_object* v_x_3806_){
_start:
{
if (lean_obj_tag(v_x_3806_) == 2)
{
lean_object* v_val_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; uint8_t v___x_3810_; 
v_val_3807_ = lean_ctor_get(v_x_3806_, 1);
lean_inc_ref(v_val_3807_);
lean_dec_ref_known(v_x_3806_, 2);
v___x_3808_ = lean_string_trim(v_val_3807_);
v___x_3809_ = lean_string_trim(v_token_3805_);
v___x_3810_ = lean_string_dec_eq(v___x_3808_, v___x_3809_);
lean_dec_ref(v___x_3809_);
lean_dec_ref(v___x_3808_);
return v___x_3810_;
}
else
{
uint8_t v___x_3811_; 
lean_dec(v_x_3806_);
lean_dec_ref(v_token_3805_);
v___x_3811_ = 0;
return v___x_3811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isToken___boxed(lean_object* v_token_3812_, lean_object* v_x_3813_){
_start:
{
uint8_t v_res_3814_; lean_object* v_r_3815_; 
v_res_3814_ = l_Lean_Syntax_isToken(v_token_3812_, v_x_3813_);
v_r_3815_ = lean_box(v_res_3814_);
return v_r_3815_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isNone(lean_object* v_stx_3816_){
_start:
{
switch(lean_obj_tag(v_stx_3816_))
{
case 0:
{
uint8_t v___x_3817_; 
v___x_3817_ = 1;
return v___x_3817_;
}
case 1:
{
lean_object* v_kind_3818_; lean_object* v_args_3819_; lean_object* v___x_3820_; uint8_t v___x_3821_; 
v_kind_3818_ = lean_ctor_get(v_stx_3816_, 1);
v_args_3819_ = lean_ctor_get(v_stx_3816_, 2);
v___x_3820_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_3821_ = lean_name_eq(v_kind_3818_, v___x_3820_);
if (v___x_3821_ == 0)
{
return v___x_3821_;
}
else
{
lean_object* v___x_3822_; lean_object* v___x_3823_; uint8_t v___x_3824_; 
v___x_3822_ = lean_array_get_size(v_args_3819_);
v___x_3823_ = lean_unsigned_to_nat(0u);
v___x_3824_ = lean_nat_dec_eq(v___x_3822_, v___x_3823_);
return v___x_3824_;
}
}
default: 
{
uint8_t v___x_3825_; 
v___x_3825_ = 0;
return v___x_3825_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNone___boxed(lean_object* v_stx_3826_){
_start:
{
uint8_t v_res_3827_; lean_object* v_r_3828_; 
v_res_3827_ = l_Lean_Syntax_isNone(v_stx_3826_);
lean_dec(v_stx_3826_);
v_r_3828_ = lean_box(v_res_3827_);
return v_r_3828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f(lean_object* v_stx_3829_){
_start:
{
lean_object* v___x_3830_; 
v___x_3830_ = l_Lean_Syntax_getOptional_x3f(v_stx_3829_);
if (lean_obj_tag(v___x_3830_) == 0)
{
lean_object* v___x_3831_; 
v___x_3831_ = lean_box(0);
return v___x_3831_;
}
else
{
lean_object* v_val_3832_; lean_object* v___x_3834_; uint8_t v_isShared_3835_; uint8_t v_isSharedCheck_3840_; 
v_val_3832_ = lean_ctor_get(v___x_3830_, 0);
v_isSharedCheck_3840_ = !lean_is_exclusive(v___x_3830_);
if (v_isSharedCheck_3840_ == 0)
{
v___x_3834_ = v___x_3830_;
v_isShared_3835_ = v_isSharedCheck_3840_;
goto v_resetjp_3833_;
}
else
{
lean_inc(v_val_3832_);
lean_dec(v___x_3830_);
v___x_3834_ = lean_box(0);
v_isShared_3835_ = v_isSharedCheck_3840_;
goto v_resetjp_3833_;
}
v_resetjp_3833_:
{
lean_object* v___x_3836_; lean_object* v___x_3838_; 
v___x_3836_ = l_Lean_Syntax_getId(v_val_3832_);
lean_dec(v_val_3832_);
if (v_isShared_3835_ == 0)
{
lean_ctor_set(v___x_3834_, 0, v___x_3836_);
v___x_3838_ = v___x_3834_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3839_, 0, v___x_3836_);
v___x_3838_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
return v___x_3838_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f___boxed(lean_object* v_stx_3841_){
_start:
{
lean_object* v_res_3842_; 
v_res_3842_ = l_Lean_Syntax_getOptionalIdent_x3f(v_stx_3841_);
lean_dec(v_stx_3841_);
return v_res_3842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_findAux(lean_object* v_p_3843_, lean_object* v_x_3844_){
_start:
{
if (lean_obj_tag(v_x_3844_) == 1)
{
lean_object* v_args_3845_; lean_object* v___x_3846_; uint8_t v___x_3847_; 
v_args_3845_ = lean_ctor_get(v_x_3844_, 2);
lean_inc_ref(v_p_3843_);
lean_inc_ref(v_x_3844_);
v___x_3846_ = lean_apply_1(v_p_3843_, v_x_3844_);
v___x_3847_ = lean_unbox(v___x_3846_);
if (v___x_3847_ == 0)
{
lean_object* v___x_3848_; lean_object* v___x_3849_; size_t v_sz_3850_; size_t v___x_3851_; lean_object* v___x_3852_; lean_object* v_fst_3853_; 
lean_inc_ref(v_args_3845_);
lean_dec_ref_known(v_x_3844_, 3);
v___x_3848_ = lean_box(0);
v___x_3849_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v_sz_3850_ = lean_array_size(v_args_3845_);
v___x_3851_ = ((size_t)0ULL);
v___x_3852_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(v_p_3843_, v_args_3845_, v_sz_3850_, v___x_3851_, v___x_3849_);
lean_dec_ref(v_args_3845_);
v_fst_3853_ = lean_ctor_get(v___x_3852_, 0);
lean_inc(v_fst_3853_);
lean_dec_ref(v___x_3852_);
if (lean_obj_tag(v_fst_3853_) == 0)
{
return v___x_3848_;
}
else
{
lean_object* v_val_3854_; 
v_val_3854_ = lean_ctor_get(v_fst_3853_, 0);
lean_inc(v_val_3854_);
lean_dec_ref_known(v_fst_3853_, 1);
return v_val_3854_;
}
}
else
{
lean_object* v___x_3855_; 
lean_dec_ref(v_p_3843_);
v___x_3855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3855_, 0, v_x_3844_);
return v___x_3855_;
}
}
else
{
lean_object* v___x_3856_; uint8_t v___x_3857_; 
lean_inc(v_x_3844_);
v___x_3856_ = lean_apply_1(v_p_3843_, v_x_3844_);
v___x_3857_ = lean_unbox(v___x_3856_);
if (v___x_3857_ == 0)
{
lean_object* v___x_3858_; 
lean_dec(v_x_3844_);
v___x_3858_ = lean_box(0);
return v___x_3858_;
}
else
{
lean_object* v___x_3859_; 
v___x_3859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3859_, 0, v_x_3844_);
return v___x_3859_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(lean_object* v_p_3860_, lean_object* v_as_3861_, size_t v_sz_3862_, size_t v_i_3863_, lean_object* v_b_3864_){
_start:
{
uint8_t v___x_3865_; 
v___x_3865_ = lean_usize_dec_lt(v_i_3863_, v_sz_3862_);
if (v___x_3865_ == 0)
{
lean_dec_ref(v_p_3860_);
lean_inc_ref(v_b_3864_);
return v_b_3864_;
}
else
{
lean_object* v___x_3866_; lean_object* v_a_3867_; lean_object* v___x_3868_; 
v___x_3866_ = lean_box(0);
v_a_3867_ = lean_array_uget_borrowed(v_as_3861_, v_i_3863_);
lean_inc(v_a_3867_);
lean_inc_ref(v_p_3860_);
v___x_3868_ = l_Lean_Syntax_findAux(v_p_3860_, v_a_3867_);
if (lean_obj_tag(v___x_3868_) == 0)
{
lean_object* v___x_3869_; size_t v___x_3870_; size_t v___x_3871_; 
v___x_3869_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v___x_3870_ = ((size_t)1ULL);
v___x_3871_ = lean_usize_add(v_i_3863_, v___x_3870_);
v_i_3863_ = v___x_3871_;
v_b_3864_ = v___x_3869_;
goto _start;
}
else
{
lean_object* v___x_3873_; lean_object* v___x_3874_; 
lean_dec_ref(v_p_3860_);
v___x_3873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3873_, 0, v___x_3868_);
v___x_3874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3874_, 0, v___x_3873_);
lean_ctor_set(v___x_3874_, 1, v___x_3866_);
return v___x_3874_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0___boxed(lean_object* v_p_3875_, lean_object* v_as_3876_, lean_object* v_sz_3877_, lean_object* v_i_3878_, lean_object* v_b_3879_){
_start:
{
size_t v_sz_boxed_3880_; size_t v_i_boxed_3881_; lean_object* v_res_3882_; 
v_sz_boxed_3880_ = lean_unbox_usize(v_sz_3877_);
lean_dec(v_sz_3877_);
v_i_boxed_3881_ = lean_unbox_usize(v_i_3878_);
lean_dec(v_i_3878_);
v_res_3882_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(v_p_3875_, v_as_3876_, v_sz_boxed_3880_, v_i_boxed_3881_, v_b_3879_);
lean_dec_ref(v_b_3879_);
lean_dec_ref(v_as_3876_);
return v_res_3882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_find_x3f(lean_object* v_stx_3883_, lean_object* v_p_3884_){
_start:
{
lean_object* v___x_3885_; 
v___x_3885_ = l_Lean_Syntax_findAux(v_p_3884_, v_stx_3883_);
return v___x_3885_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat(lean_object* v_s_3886_){
_start:
{
lean_object* v___x_3887_; 
v___x_3887_ = l_Lean_Syntax_isNatLit_x3f(v_s_3886_);
if (lean_obj_tag(v___x_3887_) == 0)
{
lean_object* v___x_3888_; 
v___x_3888_ = lean_unsigned_to_nat(0u);
return v___x_3888_;
}
else
{
lean_object* v_val_3889_; 
v_val_3889_ = lean_ctor_get(v___x_3887_, 0);
lean_inc(v_val_3889_);
lean_dec_ref_known(v___x_3887_, 1);
return v_val_3889_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat___boxed(lean_object* v_s_3890_){
_start:
{
lean_object* v_res_3891_; 
v_res_3891_ = l_Lean_TSyntax_getNat(v_s_3890_);
lean_dec(v_s_3890_);
return v_res_3891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(lean_object* v_stx_3895_){
_start:
{
lean_object* v___x_3896_; lean_object* v___x_3897_; 
v___x_3896_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1));
v___x_3897_ = l_Lean_Syntax_isLit_x3f(v___x_3896_, v_stx_3895_);
if (lean_obj_tag(v___x_3897_) == 0)
{
lean_object* v___x_3898_; 
v___x_3898_ = lean_box(0);
return v___x_3898_;
}
else
{
lean_object* v_val_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; 
v_val_3899_ = lean_ctor_get(v___x_3897_, 0);
lean_inc(v_val_3899_);
lean_dec_ref_known(v___x_3897_, 1);
v___x_3900_ = lean_unsigned_to_nat(0u);
v___x_3901_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_val_3899_, v___x_3900_, v___x_3900_);
lean_dec(v_val_3899_);
return v___x_3901_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___boxed(lean_object* v_stx_3902_){
_start:
{
lean_object* v_res_3903_; 
v_res_3903_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(v_stx_3902_);
lean_dec(v_stx_3902_);
return v_res_3903_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal(lean_object* v_s_3904_){
_start:
{
lean_object* v___x_3905_; 
v___x_3905_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(v_s_3904_);
if (lean_obj_tag(v___x_3905_) == 0)
{
lean_object* v___x_3906_; 
v___x_3906_ = lean_unsigned_to_nat(0u);
return v___x_3906_;
}
else
{
lean_object* v_val_3907_; 
v_val_3907_ = lean_ctor_get(v___x_3905_, 0);
lean_inc(v_val_3907_);
lean_dec_ref_known(v___x_3905_, 1);
return v_val_3907_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal___boxed(lean_object* v_s_3908_){
_start:
{
lean_object* v_res_3909_; 
v_res_3909_ = l_Lean_TSyntax_getHexNumVal(v_s_3908_);
lean_dec(v_s_3908_);
return v_res_3909_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(lean_object* v_s_3910_, lean_object* v_p_3911_, lean_object* v_n_3912_){
_start:
{
uint8_t v___x_3913_; 
v___x_3913_ = lean_string_utf8_at_end(v_s_3910_, v_p_3911_);
if (v___x_3913_ == 0)
{
lean_object* v___x_3914_; uint32_t v___x_3915_; uint32_t v___x_3916_; uint8_t v___x_3917_; 
v___x_3914_ = lean_string_utf8_next(v_s_3910_, v_p_3911_);
v___x_3915_ = lean_string_utf8_get(v_s_3910_, v_p_3911_);
lean_dec(v_p_3911_);
v___x_3916_ = 95;
v___x_3917_ = lean_uint32_dec_eq(v___x_3915_, v___x_3916_);
if (v___x_3917_ == 0)
{
lean_object* v___x_3918_; lean_object* v___x_3919_; 
v___x_3918_ = lean_unsigned_to_nat(1u);
v___x_3919_ = lean_nat_add(v_n_3912_, v___x_3918_);
lean_dec(v_n_3912_);
v_p_3911_ = v___x_3914_;
v_n_3912_ = v___x_3919_;
goto _start;
}
else
{
v_p_3911_ = v___x_3914_;
goto _start;
}
}
else
{
lean_dec(v_p_3911_);
return v_n_3912_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go___boxed(lean_object* v_s_3922_, lean_object* v_p_3923_, lean_object* v_n_3924_){
_start:
{
lean_object* v_res_3925_; 
v_res_3925_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(v_s_3922_, v_p_3923_, v_n_3924_);
lean_dec_ref(v_s_3922_);
return v_res_3925_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize(lean_object* v_s_3926_){
_start:
{
lean_object* v___x_3927_; lean_object* v___x_3928_; 
v___x_3927_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1));
v___x_3928_ = l_Lean_Syntax_isLit_x3f(v___x_3927_, v_s_3926_);
if (lean_obj_tag(v___x_3928_) == 0)
{
lean_object* v___x_3929_; 
v___x_3929_ = lean_unsigned_to_nat(0u);
return v___x_3929_;
}
else
{
lean_object* v_val_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; 
v_val_3930_ = lean_ctor_get(v___x_3928_, 0);
lean_inc(v_val_3930_);
lean_dec_ref_known(v___x_3928_, 1);
v___x_3931_ = lean_unsigned_to_nat(0u);
v___x_3932_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(v_val_3930_, v___x_3931_, v___x_3931_);
lean_dec(v_val_3930_);
return v___x_3932_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize___boxed(lean_object* v_s_3933_){
_start:
{
lean_object* v_res_3934_; 
v_res_3934_ = l_Lean_TSyntax_getHexNumSize(v_s_3933_);
lean_dec(v_s_3933_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId(lean_object* v_s_3935_){
_start:
{
lean_object* v___x_3936_; 
v___x_3936_ = l_Lean_Syntax_getId(v_s_3935_);
return v___x_3936_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId___boxed(lean_object* v_s_3937_){
_start:
{
lean_object* v_res_3938_; 
v_res_3938_ = l_Lean_TSyntax_getId(v_s_3937_);
lean_dec(v_s_3937_);
return v_res_3938_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific(lean_object* v_s_3946_){
_start:
{
lean_object* v___x_3947_; 
v___x_3947_ = l_Lean_Syntax_isScientificLit_x3f(v_s_3946_);
if (lean_obj_tag(v___x_3947_) == 0)
{
lean_object* v___x_3948_; 
v___x_3948_ = ((lean_object*)(l_Lean_TSyntax_getScientific___closed__1));
return v___x_3948_;
}
else
{
lean_object* v_val_3949_; 
v_val_3949_ = lean_ctor_get(v___x_3947_, 0);
lean_inc(v_val_3949_);
lean_dec_ref_known(v___x_3947_, 1);
return v_val_3949_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific___boxed(lean_object* v_s_3950_){
_start:
{
lean_object* v_res_3951_; 
v_res_3951_ = l_Lean_TSyntax_getScientific(v_s_3950_);
lean_dec(v_s_3950_);
return v_res_3951_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString(lean_object* v_s_3952_){
_start:
{
lean_object* v___x_3953_; 
v___x_3953_ = l_Lean_Syntax_isStrLit_x3f(v_s_3952_);
if (lean_obj_tag(v___x_3953_) == 0)
{
lean_object* v___x_3954_; 
v___x_3954_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_3954_;
}
else
{
lean_object* v_val_3955_; 
v_val_3955_ = lean_ctor_get(v___x_3953_, 0);
lean_inc(v_val_3955_);
lean_dec_ref_known(v___x_3953_, 1);
return v_val_3955_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString___boxed(lean_object* v_s_3956_){
_start:
{
lean_object* v_res_3957_; 
v_res_3957_ = l_Lean_TSyntax_getString(v_s_3956_);
lean_dec(v_s_3956_);
return v_res_3957_;
}
}
LEAN_EXPORT uint32_t l_Lean_TSyntax_getChar(lean_object* v_s_3958_){
_start:
{
lean_object* v___x_3959_; 
v___x_3959_ = l_Lean_Syntax_isCharLit_x3f(v_s_3958_);
if (lean_obj_tag(v___x_3959_) == 0)
{
uint32_t v___x_3960_; 
v___x_3960_ = 65;
return v___x_3960_;
}
else
{
lean_object* v_val_3961_; uint32_t v___x_3962_; 
v_val_3961_ = lean_ctor_get(v___x_3959_, 0);
lean_inc(v_val_3961_);
lean_dec_ref_known(v___x_3959_, 1);
v___x_3962_ = lean_unbox_uint32(v_val_3961_);
lean_dec(v_val_3961_);
return v___x_3962_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getChar___boxed(lean_object* v_s_3963_){
_start:
{
uint32_t v_res_3964_; lean_object* v_r_3965_; 
v_res_3964_ = l_Lean_TSyntax_getChar(v_s_3963_);
lean_dec(v_s_3963_);
v_r_3965_ = lean_box_uint32(v_res_3964_);
return v_r_3965_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getByteArray(lean_object* v_s_3966_){
_start:
{
lean_object* v___x_3967_; 
v___x_3967_ = l_Lean_Syntax_isByteStrLit_x3f(v_s_3966_);
if (lean_obj_tag(v___x_3967_) == 0)
{
lean_object* v___x_3968_; 
v___x_3968_ = l_ByteArray_empty;
return v___x_3968_;
}
else
{
lean_object* v_val_3969_; 
v_val_3969_ = lean_ctor_get(v___x_3967_, 0);
lean_inc(v_val_3969_);
lean_dec_ref_known(v___x_3967_, 1);
return v_val_3969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getByteArray___boxed(lean_object* v_s_3970_){
_start:
{
lean_object* v_res_3971_; 
v_res_3971_ = l_Lean_TSyntax_getByteArray(v_s_3970_);
lean_dec(v_s_3970_);
return v_res_3971_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName(lean_object* v_s_3972_){
_start:
{
lean_object* v___x_3973_; 
v___x_3973_ = l_Lean_Syntax_isNameLit_x3f(v_s_3972_);
if (lean_obj_tag(v___x_3973_) == 0)
{
lean_object* v___x_3974_; 
v___x_3974_ = lean_box(0);
return v___x_3974_;
}
else
{
lean_object* v_val_3975_; 
v_val_3975_ = lean_ctor_get(v___x_3973_, 0);
lean_inc(v_val_3975_);
lean_dec_ref_known(v___x_3973_, 1);
return v_val_3975_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName___boxed(lean_object* v_s_3976_){
_start:
{
lean_object* v_res_3977_; 
v_res_3977_ = l_Lean_TSyntax_getName(v_s_3976_);
lean_dec(v_s_3976_);
return v_res_3977_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo(lean_object* v_s_3978_){
_start:
{
lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; 
v___x_3979_ = lean_unsigned_to_nat(0u);
v___x_3980_ = l_Lean_Syntax_getArg(v_s_3978_, v___x_3979_);
v___x_3981_ = l_Lean_Syntax_getId(v___x_3980_);
lean_dec(v___x_3980_);
return v___x_3981_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo___boxed(lean_object* v_s_3982_){
_start:
{
lean_object* v_res_3983_; 
v_res_3983_ = l_Lean_TSyntax_getHygieneInfo(v_s_3982_);
lean_dec(v_s_3982_);
return v_res_3983_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(lean_object* v_sep_3984_, lean_object* v_a_3985_){
_start:
{
lean_object* v___x_3986_; 
v___x_3986_ = l_Lean_Syntax_SepArray_ofElems(v_sep_3984_, v_a_3985_);
return v___x_3986_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed(lean_object* v_sep_3987_, lean_object* v_a_3988_){
_start:
{
lean_object* v_res_3989_; 
v_res_3989_ = l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(v_sep_3987_, v_a_3988_);
lean_dec_ref(v_a_3988_);
return v_res_3989_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg(lean_object* v_sep_3990_){
_start:
{
lean_object* v___f_3991_; 
v___f_3991_ = lean_alloc_closure((void*)(l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3991_, 0, v_sep_3990_);
return v___f_3991_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(lean_object* v_k_3992_, lean_object* v_sep_3993_){
_start:
{
lean_object* v___f_3994_; 
v___f_3994_ = lean_alloc_closure((void*)(l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3994_, 0, v_sep_3993_);
return v___f_3994_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___boxed(lean_object* v_k_3995_, lean_object* v_sep_3996_){
_start:
{
lean_object* v_res_3997_; 
v_res_3997_ = l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(v_k_3995_, v_sep_3996_);
lean_dec(v_k_3995_);
return v_res_3997_;
}
}
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent(lean_object* v_s_3998_, lean_object* v_val_3999_, uint8_t v_canonical_4000_){
_start:
{
lean_object* v___x_4001_; lean_object* v_src_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v_imported_4005_; lean_object* v_ctx_4006_; lean_object* v_scopes_4007_; lean_object* v___x_4009_; uint8_t v_isShared_4010_; uint8_t v_isSharedCheck_4023_; 
v___x_4001_ = lean_unsigned_to_nat(0u);
v_src_4002_ = l_Lean_Syntax_getArg(v_s_3998_, v___x_4001_);
v___x_4003_ = l_Lean_Syntax_getId(v_src_4002_);
v___x_4004_ = l_Lean_extractMacroScopes(v___x_4003_);
v_imported_4005_ = lean_ctor_get(v___x_4004_, 1);
v_ctx_4006_ = lean_ctor_get(v___x_4004_, 2);
v_scopes_4007_ = lean_ctor_get(v___x_4004_, 3);
v_isSharedCheck_4023_ = !lean_is_exclusive(v___x_4004_);
if (v_isSharedCheck_4023_ == 0)
{
lean_object* v_unused_4024_; 
v_unused_4024_ = lean_ctor_get(v___x_4004_, 0);
lean_dec(v_unused_4024_);
v___x_4009_ = v___x_4004_;
v_isShared_4010_ = v_isSharedCheck_4023_;
goto v_resetjp_4008_;
}
else
{
lean_inc(v_scopes_4007_);
lean_inc(v_ctx_4006_);
lean_inc(v_imported_4005_);
lean_dec(v___x_4004_);
v___x_4009_ = lean_box(0);
v_isShared_4010_ = v_isSharedCheck_4023_;
goto v_resetjp_4008_;
}
v_resetjp_4008_:
{
lean_object* v___x_4011_; lean_object* v___x_4013_; 
v___x_4011_ = l_Lean_Name_eraseMacroScopes(v_val_3999_);
if (v_isShared_4010_ == 0)
{
lean_ctor_set(v___x_4009_, 0, v___x_4011_);
v___x_4013_ = v___x_4009_;
goto v_reusejp_4012_;
}
else
{
lean_object* v_reuseFailAlloc_4022_; 
v_reuseFailAlloc_4022_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4022_, 0, v___x_4011_);
lean_ctor_set(v_reuseFailAlloc_4022_, 1, v_imported_4005_);
lean_ctor_set(v_reuseFailAlloc_4022_, 2, v_ctx_4006_);
lean_ctor_set(v_reuseFailAlloc_4022_, 3, v_scopes_4007_);
v___x_4013_ = v_reuseFailAlloc_4022_;
goto v_reusejp_4012_;
}
v_reusejp_4012_:
{
lean_object* v_id_4014_; lean_object* v___x_4015_; uint8_t v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; 
v_id_4014_ = l_Lean_MacroScopesView_review(v___x_4013_);
v___x_4015_ = l_Lean_SourceInfo_fromRef(v_src_4002_, v_canonical_4000_);
lean_dec(v_src_4002_);
v___x_4016_ = 1;
v___x_4017_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_3999_, v___x_4016_);
v___x_4018_ = lean_string_utf8_byte_size(v___x_4017_);
v___x_4019_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4019_, 0, v___x_4017_);
lean_ctor_set(v___x_4019_, 1, v___x_4001_);
lean_ctor_set(v___x_4019_, 2, v___x_4018_);
v___x_4020_ = lean_box(0);
v___x_4021_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4021_, 0, v___x_4015_);
lean_ctor_set(v___x_4021_, 1, v___x_4019_);
lean_ctor_set(v___x_4021_, 2, v_id_4014_);
lean_ctor_set(v___x_4021_, 3, v___x_4020_);
return v___x_4021_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent___boxed(lean_object* v_s_4025_, lean_object* v_val_4026_, lean_object* v_canonical_4027_){
_start:
{
uint8_t v_canonical_boxed_4028_; lean_object* v_res_4029_; 
v_canonical_boxed_4028_ = lean_unbox(v_canonical_4027_);
v_res_4029_ = l_Lean_HygieneInfo_mkIdent(v_s_4025_, v_val_4026_, v_canonical_boxed_4028_);
lean_dec(v_s_4025_);
return v_res_4029_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0(lean_object* v_inst_4030_, lean_object* v_inst_4031_, lean_object* v_a_4032_){
_start:
{
lean_object* v___x_4033_; lean_object* v___x_4034_; 
v___x_4033_ = lean_apply_1(v_inst_4030_, v_a_4032_);
v___x_4034_ = lean_apply_1(v_inst_4031_, v___x_4033_);
return v___x_4034_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg(lean_object* v_inst_4035_, lean_object* v_inst_4036_){
_start:
{
lean_object* v___f_4037_; 
v___f_4037_ = lean_alloc_closure((void*)(l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4037_, 0, v_inst_4035_);
lean_closure_set(v___f_4037_, 1, v_inst_4036_);
return v___f_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(lean_object* v_00_u03b1_4038_, lean_object* v_k_4039_, lean_object* v_k_x27_4040_, lean_object* v_inst_4041_, lean_object* v_inst_4042_){
_start:
{
lean_object* v___f_4043_; 
v___f_4043_ = lean_alloc_closure((void*)(l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4043_, 0, v_inst_4041_);
lean_closure_set(v___f_4043_, 1, v_inst_4042_);
return v___f_4043_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___boxed(lean_object* v_00_u03b1_4044_, lean_object* v_k_4045_, lean_object* v_k_x27_4046_, lean_object* v_inst_4047_, lean_object* v_inst_4048_){
_start:
{
lean_object* v_res_4049_; 
v_res_4049_ = l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(v_00_u03b1_4044_, v_k_4045_, v_k_x27_4046_, v_inst_4047_, v_inst_4048_);
lean_dec(v_k_x27_4046_);
lean_dec(v_k_4045_);
return v_res_4049_;
}
}
static lean_object* _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4057_; lean_object* v___x_4058_; 
v___x_4057_ = ((lean_object*)(l_Lean_instQuoteBoolMkStr1___lam__0___closed__2));
v___x_4058_ = l_Lean_mkCIdent(v___x_4057_);
return v___x_4058_;
}
}
static lean_object* _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__6(void){
_start:
{
lean_object* v___x_4063_; lean_object* v___x_4064_; 
v___x_4063_ = ((lean_object*)(l_Lean_instQuoteBoolMkStr1___lam__0___closed__5));
v___x_4064_ = l_Lean_mkCIdent(v___x_4063_);
return v___x_4064_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0(uint8_t v_x_4065_){
_start:
{
if (v_x_4065_ == 0)
{
lean_object* v___x_4066_; 
v___x_4066_ = lean_obj_once(&l_Lean_instQuoteBoolMkStr1___lam__0___closed__3, &l_Lean_instQuoteBoolMkStr1___lam__0___closed__3_once, _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__3);
return v___x_4066_;
}
else
{
lean_object* v___x_4067_; 
v___x_4067_ = lean_obj_once(&l_Lean_instQuoteBoolMkStr1___lam__0___closed__6, &l_Lean_instQuoteBoolMkStr1___lam__0___closed__6_once, _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__6);
return v___x_4067_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___boxed(lean_object* v_x_4068_){
_start:
{
uint8_t v_x_85__boxed_4069_; lean_object* v_res_4070_; 
v_x_85__boxed_4069_ = lean_unbox(v_x_4068_);
v_res_4070_ = l_Lean_instQuoteBoolMkStr1___lam__0(v_x_85__boxed_4069_);
return v_res_4070_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0(uint32_t v_val_4073_){
_start:
{
lean_object* v___x_4074_; lean_object* v___x_4075_; 
v___x_4074_ = lean_box(2);
v___x_4075_ = l_Lean_Syntax_mkCharLit(v_val_4073_, v___x_4074_);
return v___x_4075_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0___boxed(lean_object* v_val_4076_){
_start:
{
uint32_t v_val_boxed_4077_; lean_object* v_res_4078_; 
v_val_boxed_4077_ = lean_unbox_uint32(v_val_4076_);
lean_dec(v_val_4076_);
v_res_4078_ = l_Lean_instQuoteCharCharLitKind___lam__0(v_val_boxed_4077_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteStringStrLitKind___lam__0(lean_object* v_val_4081_){
_start:
{
lean_object* v___x_4082_; lean_object* v___x_4083_; 
v___x_4082_ = lean_box(2);
v___x_4083_ = l_Lean_Syntax_mkStrLit(v_val_4081_, v___x_4082_);
return v___x_4083_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0(lean_object* v_n_4086_){
_start:
{
lean_object* v___x_4087_; lean_object* v___x_4088_; lean_object* v___x_4089_; 
v___x_4087_ = l_Nat_reprFast(v_n_4086_);
v___x_4088_ = lean_box(2);
v___x_4089_ = l_Lean_Syntax_mkNumLit(v___x_4087_, v___x_4088_);
return v___x_4089_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0___boxed(lean_object* v_n_4090_){
_start:
{
lean_object* v_res_4091_; 
v_res_4091_ = l_Lean_instQuoteNatNumLitKind___lam__0(v_n_4090_);
lean_dec(v_n_4090_);
return v_res_4091_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteRawMkStr1___lam__0(lean_object* v_s_4099_){
_start:
{
lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; 
v___x_4100_ = ((lean_object*)(l_Lean_instQuoteRawMkStr1___lam__0___closed__2));
v___x_4101_ = lean_substring_tostring(v_s_4099_);
v___x_4102_ = lean_box(2);
v___x_4103_ = l_Lean_Syntax_mkStrLit(v___x_4101_, v___x_4102_);
v___x_4104_ = lean_unsigned_to_nat(1u);
v___x_4105_ = lean_mk_empty_array_with_capacity(v___x_4104_);
v___x_4106_ = lean_array_push(v___x_4105_, v___x_4103_);
v___x_4107_ = l_Lean_Syntax_mkCApp(v___x_4100_, v___x_4106_);
return v___x_4107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_object* v_acc_4110_, lean_object* v_x_4111_){
_start:
{
switch(lean_obj_tag(v_x_4111_))
{
case 0:
{
uint8_t v___x_4112_; 
v___x_4112_ = l_List_isEmpty___redArg(v_acc_4110_);
if (v___x_4112_ == 0)
{
lean_object* v___x_4113_; 
v___x_4113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4113_, 0, v_acc_4110_);
return v___x_4113_;
}
else
{
lean_object* v___x_4114_; 
lean_dec(v_acc_4110_);
v___x_4114_ = lean_box(0);
return v___x_4114_;
}
}
case 1:
{
lean_object* v_pre_4115_; lean_object* v_str_4116_; lean_object* v_val_4118_; lean_object* v___x_4121_; lean_object* v___x_4122_; uint8_t v___x_4123_; 
v_pre_4115_ = lean_ctor_get(v_x_4111_, 0);
lean_inc(v_pre_4115_);
v_str_4116_ = lean_ctor_get(v_x_4111_, 1);
lean_inc_ref(v_str_4116_);
lean_dec_ref_known(v_x_4111_, 2);
v___x_4121_ = lean_unsigned_to_nat(0u);
v___x_4122_ = lean_string_utf8_byte_size(v_str_4116_);
v___x_4123_ = lean_nat_dec_lt(v___x_4121_, v___x_4122_);
if (v___x_4123_ == 0)
{
lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; 
v___x_4124_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_4125_ = lean_string_append(v___x_4124_, v_str_4116_);
lean_dec_ref(v_str_4116_);
v___x_4126_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_4127_ = lean_string_append(v___x_4125_, v___x_4126_);
v_val_4118_ = v___x_4127_;
goto v___jp_4117_;
}
else
{
lean_object* v___f_4128_; lean_object* v___f_4136_; uint32_t v___y_4143_; uint32_t v___y_4148_; uint8_t v_c_4162_; uint8_t v___x_4171_; uint8_t v___x_4172_; 
v___f_4128_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__0));
v___f_4136_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__1));
v_c_4162_ = lean_string_get_byte_fast(v_str_4116_, v___x_4121_);
v___x_4171_ = 97;
v___x_4172_ = lean_uint8_dec_le(v___x_4171_, v_c_4162_);
if (v___x_4172_ == 0)
{
goto v___jp_4166_;
}
else
{
uint8_t v___x_4173_; uint8_t v___x_4174_; 
v___x_4173_ = 122;
v___x_4174_ = lean_uint8_dec_le(v_c_4162_, v___x_4173_);
if (v___x_4174_ == 0)
{
goto v___jp_4166_;
}
else
{
goto v___jp_4159_;
}
}
v___jp_4129_:
{
uint8_t v___x_4130_; 
lean_inc_ref(v_str_4116_);
v___x_4130_ = lean_string_any(v_str_4116_, v___f_4128_);
if (v___x_4130_ == 0)
{
lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; 
v___x_4131_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_4132_ = lean_string_append(v___x_4131_, v_str_4116_);
lean_dec_ref(v_str_4116_);
v___x_4133_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_4134_ = lean_string_append(v___x_4132_, v___x_4133_);
v_val_4118_ = v___x_4134_;
goto v___jp_4117_;
}
else
{
lean_object* v___x_4135_; 
lean_dec_ref(v_str_4116_);
lean_dec(v_pre_4115_);
lean_dec(v_acc_4110_);
v___x_4135_ = lean_box(0);
return v___x_4135_;
}
}
v___jp_4137_:
{
lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; uint8_t v___x_4141_; 
lean_inc_ref(v_str_4116_);
v___x_4138_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4138_, 0, v_str_4116_);
lean_ctor_set(v___x_4138_, 1, v___x_4121_);
lean_ctor_set(v___x_4138_, 2, v___x_4122_);
v___x_4139_ = lean_unsigned_to_nat(1u);
v___x_4140_ = lean_substring_drop(v___x_4138_, v___x_4139_);
v___x_4141_ = lean_substring_all(v___x_4140_, v___f_4136_);
if (v___x_4141_ == 0)
{
goto v___jp_4129_;
}
else
{
v_val_4118_ = v_str_4116_;
goto v___jp_4117_;
}
}
v___jp_4142_:
{
uint32_t v___x_4144_; uint8_t v___x_4145_; 
v___x_4144_ = 95;
v___x_4145_ = lean_uint32_dec_eq(v___y_4143_, v___x_4144_);
if (v___x_4145_ == 0)
{
uint8_t v___x_4146_; 
v___x_4146_ = l_Lean_isLetterLike(v___y_4143_);
if (v___x_4146_ == 0)
{
goto v___jp_4129_;
}
else
{
goto v___jp_4137_;
}
}
else
{
goto v___jp_4137_;
}
}
v___jp_4147_:
{
uint32_t v___x_4149_; uint8_t v___x_4150_; 
v___x_4149_ = 97;
v___x_4150_ = lean_uint32_dec_le(v___x_4149_, v___y_4148_);
if (v___x_4150_ == 0)
{
v___y_4143_ = v___y_4148_;
goto v___jp_4142_;
}
else
{
uint32_t v___x_4151_; uint8_t v___x_4152_; 
v___x_4151_ = 122;
v___x_4152_ = lean_uint32_dec_le(v___y_4148_, v___x_4151_);
if (v___x_4152_ == 0)
{
v___y_4143_ = v___y_4148_;
goto v___jp_4142_;
}
else
{
goto v___jp_4137_;
}
}
}
v___jp_4153_:
{
uint32_t v___x_4154_; uint32_t v___x_4155_; uint8_t v___x_4156_; 
v___x_4154_ = lean_string_utf8_get(v_str_4116_, v___x_4121_);
v___x_4155_ = 65;
v___x_4156_ = lean_uint32_dec_le(v___x_4155_, v___x_4154_);
if (v___x_4156_ == 0)
{
v___y_4148_ = v___x_4154_;
goto v___jp_4147_;
}
else
{
uint32_t v___x_4157_; uint8_t v___x_4158_; 
v___x_4157_ = 90;
v___x_4158_ = lean_uint32_dec_le(v___x_4154_, v___x_4157_);
if (v___x_4158_ == 0)
{
v___y_4148_ = v___x_4154_;
goto v___jp_4147_;
}
else
{
goto v___jp_4137_;
}
}
}
v___jp_4159_:
{
lean_object* v___x_4160_; uint8_t v___x_4161_; 
v___x_4160_ = lean_unsigned_to_nat(1u);
v___x_4161_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_str_4116_, v___x_4160_);
if (v___x_4161_ == 0)
{
goto v___jp_4153_;
}
else
{
v_val_4118_ = v_str_4116_;
goto v___jp_4117_;
}
}
v___jp_4163_:
{
uint8_t v___x_4164_; uint8_t v___x_4165_; 
v___x_4164_ = 95;
v___x_4165_ = lean_uint8_dec_eq(v_c_4162_, v___x_4164_);
if (v___x_4165_ == 0)
{
goto v___jp_4153_;
}
else
{
goto v___jp_4159_;
}
}
v___jp_4166_:
{
uint8_t v___x_4167_; uint8_t v___x_4168_; 
v___x_4167_ = 65;
v___x_4168_ = lean_uint8_dec_le(v___x_4167_, v_c_4162_);
if (v___x_4168_ == 0)
{
goto v___jp_4163_;
}
else
{
uint8_t v___x_4169_; uint8_t v___x_4170_; 
v___x_4169_ = 90;
v___x_4170_ = lean_uint8_dec_le(v_c_4162_, v___x_4169_);
if (v___x_4170_ == 0)
{
goto v___jp_4163_;
}
else
{
goto v___jp_4159_;
}
}
}
}
v___jp_4117_:
{
lean_object* v___x_4119_; 
v___x_4119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4119_, 0, v_val_4118_);
lean_ctor_set(v___x_4119_, 1, v_acc_4110_);
v_acc_4110_ = v___x_4119_;
v_x_4111_ = v_pre_4115_;
goto _start;
}
}
default: 
{
lean_object* v___x_4175_; 
lean_dec_ref_known(v_x_4111_, 2);
lean_dec(v_acc_4110_);
v___x_4175_ = lean_box(0);
return v___x_4175_;
}
}
}
}
static lean_object* _init_l_Lean_quoteNameMk___closed__3(void){
_start:
{
lean_object* v___x_4182_; lean_object* v___x_4183_; 
v___x_4182_ = ((lean_object*)(l_Lean_quoteNameMk___closed__2));
v___x_4183_ = l_Lean_mkCIdent(v___x_4182_);
return v___x_4183_;
}
}
LEAN_EXPORT lean_object* l_Lean_quoteNameMk(lean_object* v_x_4194_){
_start:
{
switch(lean_obj_tag(v_x_4194_))
{
case 0:
{
lean_object* v___x_4195_; 
v___x_4195_ = lean_obj_once(&l_Lean_quoteNameMk___closed__3, &l_Lean_quoteNameMk___closed__3_once, _init_l_Lean_quoteNameMk___closed__3);
return v___x_4195_;
}
case 1:
{
lean_object* v_pre_4196_; lean_object* v_str_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; 
v_pre_4196_ = lean_ctor_get(v_x_4194_, 0);
lean_inc(v_pre_4196_);
v_str_4197_ = lean_ctor_get(v_x_4194_, 1);
lean_inc_ref(v_str_4197_);
lean_dec_ref_known(v_x_4194_, 2);
v___x_4198_ = ((lean_object*)(l_Lean_quoteNameMk___closed__5));
v___x_4199_ = l_Lean_quoteNameMk(v_pre_4196_);
v___x_4200_ = lean_box(2);
v___x_4201_ = l_Lean_Syntax_mkStrLit(v_str_4197_, v___x_4200_);
v___x_4202_ = lean_unsigned_to_nat(2u);
v___x_4203_ = lean_mk_empty_array_with_capacity(v___x_4202_);
v___x_4204_ = lean_array_push(v___x_4203_, v___x_4199_);
v___x_4205_ = lean_array_push(v___x_4204_, v___x_4201_);
v___x_4206_ = l_Lean_Syntax_mkCApp(v___x_4198_, v___x_4205_);
return v___x_4206_;
}
default: 
{
lean_object* v_pre_4207_; lean_object* v_i_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; 
v_pre_4207_ = lean_ctor_get(v_x_4194_, 0);
lean_inc(v_pre_4207_);
v_i_4208_ = lean_ctor_get(v_x_4194_, 1);
lean_inc(v_i_4208_);
lean_dec_ref_known(v_x_4194_, 2);
v___x_4209_ = ((lean_object*)(l_Lean_quoteNameMk___closed__7));
v___x_4210_ = l_Lean_quoteNameMk(v_pre_4207_);
v___x_4211_ = l_Nat_reprFast(v_i_4208_);
lean_dec(v_i_4208_);
v___x_4212_ = lean_box(2);
v___x_4213_ = l_Lean_Syntax_mkNumLit(v___x_4211_, v___x_4212_);
v___x_4214_ = lean_unsigned_to_nat(2u);
v___x_4215_ = lean_mk_empty_array_with_capacity(v___x_4214_);
v___x_4216_ = lean_array_push(v___x_4215_, v___x_4210_);
v___x_4217_ = lean_array_push(v___x_4216_, v___x_4213_);
v___x_4218_ = l_Lean_Syntax_mkCApp(v___x_4209_, v___x_4217_);
return v___x_4218_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___private__1(lean_object* v_n_4225_){
_start:
{
lean_object* v___x_4226_; lean_object* v___x_4227_; 
v___x_4226_ = lean_box(0);
lean_inc(v_n_4225_);
v___x_4227_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_4226_, v_n_4225_);
if (lean_obj_tag(v___x_4227_) == 0)
{
lean_object* v___x_4228_; 
v___x_4228_ = l_Lean_quoteNameMk(v_n_4225_);
return v___x_4228_;
}
else
{
lean_object* v_val_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; 
lean_dec(v_n_4225_);
v_val_4229_ = lean_ctor_get(v___x_4227_, 0);
lean_inc(v_val_4229_);
lean_dec_ref_known(v___x_4227_, 1);
v___x_4230_ = ((lean_object*)(l_Lean_instQuoteNameMkStr1___private__1___closed__1));
v___x_4231_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__2));
v___x_4232_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_4233_ = lean_string_intercalate(v___x_4232_, v_val_4229_);
v___x_4234_ = lean_string_append(v___x_4231_, v___x_4233_);
lean_dec_ref(v___x_4233_);
v___x_4235_ = lean_box(2);
v___x_4236_ = l_Lean_Syntax_mkNameLit(v___x_4234_, v___x_4235_);
v___x_4237_ = lean_unsigned_to_nat(1u);
v___x_4238_ = lean_mk_empty_array_with_capacity(v___x_4237_);
v___x_4239_ = lean_array_push(v___x_4238_, v___x_4236_);
v___x_4240_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4240_, 0, v___x_4235_);
lean_ctor_set(v___x_4240_, 1, v___x_4230_);
lean_ctor_set(v___x_4240_, 2, v___x_4239_);
return v___x_4240_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___lam__0(lean_object* v_n_4241_){
_start:
{
lean_object* v___x_4242_; lean_object* v___x_4243_; 
v___x_4242_ = lean_box(0);
lean_inc(v_n_4241_);
v___x_4243_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_4242_, v_n_4241_);
if (lean_obj_tag(v___x_4243_) == 0)
{
lean_object* v___x_4244_; 
v___x_4244_ = l_Lean_quoteNameMk(v_n_4241_);
return v___x_4244_;
}
else
{
lean_object* v_val_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; 
lean_dec(v_n_4241_);
v_val_4245_ = lean_ctor_get(v___x_4243_, 0);
lean_inc(v_val_4245_);
lean_dec_ref_known(v___x_4243_, 1);
v___x_4246_ = ((lean_object*)(l_Lean_instQuoteNameMkStr1___private__1___closed__1));
v___x_4247_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__2));
v___x_4248_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_4249_ = lean_string_intercalate(v___x_4248_, v_val_4245_);
v___x_4250_ = lean_string_append(v___x_4247_, v___x_4249_);
lean_dec_ref(v___x_4249_);
v___x_4251_ = lean_box(2);
v___x_4252_ = l_Lean_Syntax_mkNameLit(v___x_4250_, v___x_4251_);
v___x_4253_ = lean_unsigned_to_nat(1u);
v___x_4254_ = lean_mk_empty_array_with_capacity(v___x_4253_);
v___x_4255_ = lean_array_push(v___x_4254_, v___x_4252_);
v___x_4256_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4256_, 0, v___x_4251_);
lean_ctor_set(v___x_4256_, 1, v___x_4246_);
lean_ctor_set(v___x_4256_, 2, v___x_4255_);
return v___x_4256_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg___lam__0(lean_object* v_inst_4264_, lean_object* v_inst_4265_, lean_object* v_x_4266_){
_start:
{
lean_object* v_fst_4267_; lean_object* v_snd_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; lean_object* v___x_4276_; 
v_fst_4267_ = lean_ctor_get(v_x_4266_, 0);
lean_inc(v_fst_4267_);
v_snd_4268_ = lean_ctor_get(v_x_4266_, 1);
lean_inc(v_snd_4268_);
lean_dec_ref(v_x_4266_);
v___x_4269_ = ((lean_object*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2));
v___x_4270_ = lean_apply_1(v_inst_4264_, v_fst_4267_);
v___x_4271_ = lean_apply_1(v_inst_4265_, v_snd_4268_);
v___x_4272_ = lean_unsigned_to_nat(2u);
v___x_4273_ = lean_mk_empty_array_with_capacity(v___x_4272_);
v___x_4274_ = lean_array_push(v___x_4273_, v___x_4270_);
v___x_4275_ = lean_array_push(v___x_4274_, v___x_4271_);
v___x_4276_ = l_Lean_Syntax_mkCApp(v___x_4269_, v___x_4275_);
return v___x_4276_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg(lean_object* v_inst_4277_, lean_object* v_inst_4278_){
_start:
{
lean_object* v___f_4279_; 
v___f_4279_ = lean_alloc_closure((void*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4279_, 0, v_inst_4277_);
lean_closure_set(v___f_4279_, 1, v_inst_4278_);
return v___f_4279_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1(lean_object* v_00_u03b1_4280_, lean_object* v_00_u03b2_4281_, lean_object* v_inst_4282_, lean_object* v_inst_4283_){
_start:
{
lean_object* v___f_4284_; 
v___f_4284_ = lean_alloc_closure((void*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4284_, 0, v_inst_4282_);
lean_closure_set(v___f_4284_, 1, v_inst_4283_);
return v___f_4284_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3(void){
_start:
{
lean_object* v___x_4290_; lean_object* v___x_4291_; 
v___x_4290_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2));
v___x_4291_ = l_Lean_mkCIdent(v___x_4290_);
return v___x_4291_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(lean_object* v_inst_4296_, lean_object* v_x_4297_){
_start:
{
if (lean_obj_tag(v_x_4297_) == 0)
{
lean_object* v___x_4298_; 
lean_dec_ref(v_inst_4296_);
v___x_4298_ = lean_obj_once(&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3, &l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3_once, _init_l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3);
return v___x_4298_;
}
else
{
lean_object* v_head_4299_; lean_object* v_tail_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; 
v_head_4299_ = lean_ctor_get(v_x_4297_, 0);
lean_inc(v_head_4299_);
v_tail_4300_ = lean_ctor_get(v_x_4297_, 1);
lean_inc(v_tail_4300_);
lean_dec_ref_known(v_x_4297_, 2);
v___x_4301_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5));
lean_inc_ref(v_inst_4296_);
v___x_4302_ = lean_apply_1(v_inst_4296_, v_head_4299_);
v___x_4303_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4296_, v_tail_4300_);
v___x_4304_ = lean_unsigned_to_nat(2u);
v___x_4305_ = lean_mk_empty_array_with_capacity(v___x_4304_);
v___x_4306_ = lean_array_push(v___x_4305_, v___x_4302_);
v___x_4307_ = lean_array_push(v___x_4306_, v___x_4303_);
v___x_4308_ = l_Lean_Syntax_mkCApp(v___x_4301_, v___x_4307_);
return v___x_4308_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList(lean_object* v_00_u03b1_4309_, lean_object* v_inst_4310_, lean_object* v_x_4311_){
_start:
{
lean_object* v___x_4312_; 
v___x_4312_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4310_, v_x_4311_);
return v___x_4312_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1___redArg(lean_object* v_inst_4313_, lean_object* v_a_4314_){
_start:
{
lean_object* v___x_4315_; 
v___x_4315_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4313_, v_a_4314_);
return v___x_4315_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1(lean_object* v_00_u03b1_4316_, lean_object* v_inst_4317_, lean_object* v_a_4318_){
_start:
{
lean_object* v___x_4319_; 
v___x_4319_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4317_, v_a_4318_);
return v___x_4319_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___redArg(lean_object* v_inst_4320_){
_start:
{
lean_object* v___x_4321_; 
v___x_4321_ = lean_alloc_closure((void*)(l_Lean_instQuoteListMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4321_, 0, lean_box(0));
lean_closure_set(v___x_4321_, 1, v_inst_4320_);
return v___x_4321_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1(lean_object* v_00_u03b1_4322_, lean_object* v_inst_4323_){
_start:
{
lean_object* v___x_4324_; 
v___x_4324_ = lean_alloc_closure((void*)(l_Lean_instQuoteListMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4324_, 0, lean_box(0));
lean_closure_set(v___x_4324_, 1, v_inst_4323_);
return v___x_4324_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(lean_object* v_inst_4327_, lean_object* v_xs_4328_, lean_object* v_i_4329_, lean_object* v_args_4330_){
_start:
{
lean_object* v___x_4331_; uint8_t v___x_4332_; 
v___x_4331_ = lean_array_get_size(v_xs_4328_);
v___x_4332_ = lean_nat_dec_lt(v_i_4329_, v___x_4331_);
if (v___x_4332_ == 0)
{
lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; 
lean_dec(v_i_4329_);
lean_dec_ref(v_inst_4327_);
v___x_4333_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__0));
v___x_4334_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__1));
v___x_4335_ = l_Nat_reprFast(v___x_4331_);
v___x_4336_ = lean_string_append(v___x_4334_, v___x_4335_);
lean_dec_ref(v___x_4335_);
v___x_4337_ = l_Lean_Name_mkStr2(v___x_4333_, v___x_4336_);
v___x_4338_ = l_Lean_Syntax_mkCApp(v___x_4337_, v_args_4330_);
return v___x_4338_;
}
else
{
lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; 
v___x_4339_ = lean_unsigned_to_nat(1u);
v___x_4340_ = lean_nat_add(v_i_4329_, v___x_4339_);
v___x_4341_ = lean_array_fget_borrowed(v_xs_4328_, v_i_4329_);
lean_dec(v_i_4329_);
lean_inc_ref(v_inst_4327_);
lean_inc(v___x_4341_);
v___x_4342_ = lean_apply_1(v_inst_4327_, v___x_4341_);
v___x_4343_ = lean_array_push(v_args_4330_, v___x_4342_);
v_i_4329_ = v___x_4340_;
v_args_4330_ = v___x_4343_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___boxed(lean_object* v_inst_4345_, lean_object* v_xs_4346_, lean_object* v_i_4347_, lean_object* v_args_4348_){
_start:
{
lean_object* v_res_4349_; 
v_res_4349_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4345_, v_xs_4346_, v_i_4347_, v_args_4348_);
lean_dec_ref(v_xs_4346_);
return v_res_4349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go(lean_object* v_00_u03b1_4350_, lean_object* v_inst_4351_, lean_object* v_xs_4352_, lean_object* v_i_4353_, lean_object* v_args_4354_){
_start:
{
lean_object* v___x_4355_; 
v___x_4355_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4351_, v_xs_4352_, v_i_4353_, v_args_4354_);
return v___x_4355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___boxed(lean_object* v_00_u03b1_4356_, lean_object* v_inst_4357_, lean_object* v_xs_4358_, lean_object* v_i_4359_, lean_object* v_args_4360_){
_start:
{
lean_object* v_res_4361_; 
v_res_4361_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go(v_00_u03b1_4356_, v_inst_4357_, v_xs_4358_, v_i_4359_, v_args_4360_);
lean_dec_ref(v_xs_4358_);
return v_res_4361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(lean_object* v_inst_4366_, lean_object* v_xs_4367_){
_start:
{
lean_object* v___x_4368_; lean_object* v___x_4369_; uint8_t v___x_4370_; 
v___x_4368_ = lean_array_get_size(v_xs_4367_);
v___x_4369_ = lean_unsigned_to_nat(8u);
v___x_4370_ = lean_nat_dec_le(v___x_4368_, v___x_4369_);
if (v___x_4370_ == 0)
{
lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v___x_4377_; 
v___x_4371_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1));
v___x_4372_ = lean_array_to_list(v_xs_4367_);
v___x_4373_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4366_, v___x_4372_);
v___x_4374_ = lean_unsigned_to_nat(1u);
v___x_4375_ = lean_mk_empty_array_with_capacity(v___x_4374_);
v___x_4376_ = lean_array_push(v___x_4375_, v___x_4373_);
v___x_4377_ = l_Lean_Syntax_mkCApp(v___x_4371_, v___x_4376_);
return v___x_4377_;
}
else
{
lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; 
v___x_4378_ = lean_unsigned_to_nat(0u);
v___x_4379_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4380_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4366_, v_xs_4367_, v___x_4378_, v___x_4379_);
lean_dec_ref(v_xs_4367_);
return v___x_4380_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray(lean_object* v_00_u03b1_4381_, lean_object* v_inst_4382_, lean_object* v_xs_4383_){
_start:
{
lean_object* v___x_4384_; 
v___x_4384_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4382_, v_xs_4383_);
return v___x_4384_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1___redArg(lean_object* v_inst_4385_, lean_object* v_xs_4386_){
_start:
{
lean_object* v___x_4387_; 
v___x_4387_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4385_, v_xs_4386_);
return v___x_4387_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1(lean_object* v_00_u03b1_4388_, lean_object* v_inst_4389_, lean_object* v_xs_4390_){
_start:
{
lean_object* v___x_4391_; 
v___x_4391_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4389_, v_xs_4390_);
return v___x_4391_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___redArg(lean_object* v_inst_4392_){
_start:
{
lean_object* v___x_4393_; 
v___x_4393_ = lean_alloc_closure((void*)(l_Lean_instQuoteArrayMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4393_, 0, lean_box(0));
lean_closure_set(v___x_4393_, 1, v_inst_4392_);
return v___x_4393_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1(lean_object* v_00_u03b1_4394_, lean_object* v_inst_4395_){
_start:
{
lean_object* v___x_4396_; 
v___x_4396_ = lean_alloc_closure((void*)(l_Lean_instQuoteArrayMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4396_, 0, lean_box(0));
lean_closure_set(v___x_4396_, 1, v_inst_4395_);
return v___x_4396_;
}
}
static lean_object* _init_l_Lean_Option_hasQuote___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4402_; lean_object* v___x_4403_; 
v___x_4402_ = ((lean_object*)(l_Lean_Option_hasQuote___redArg___lam__0___closed__2));
v___x_4403_ = l_Lean_mkIdent(v___x_4402_);
return v___x_4403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg___lam__0(lean_object* v_inst_4408_, lean_object* v_x_4409_){
_start:
{
if (lean_obj_tag(v_x_4409_) == 0)
{
lean_object* v___x_4410_; 
lean_dec_ref(v_inst_4408_);
v___x_4410_ = lean_obj_once(&l_Lean_Option_hasQuote___redArg___lam__0___closed__3, &l_Lean_Option_hasQuote___redArg___lam__0___closed__3_once, _init_l_Lean_Option_hasQuote___redArg___lam__0___closed__3);
return v___x_4410_;
}
else
{
lean_object* v_val_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; 
v_val_4411_ = lean_ctor_get(v_x_4409_, 0);
lean_inc(v_val_4411_);
lean_dec_ref_known(v_x_4409_, 1);
v___x_4412_ = ((lean_object*)(l_Lean_Option_hasQuote___redArg___lam__0___closed__5));
v___x_4413_ = lean_apply_1(v_inst_4408_, v_val_4411_);
v___x_4414_ = lean_unsigned_to_nat(1u);
v___x_4415_ = lean_mk_empty_array_with_capacity(v___x_4414_);
v___x_4416_ = lean_array_push(v___x_4415_, v___x_4413_);
v___x_4417_ = l_Lean_Syntax_mkCApp(v___x_4412_, v___x_4416_);
return v___x_4417_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg(lean_object* v_inst_4418_){
_start:
{
lean_object* v___f_4419_; 
v___f_4419_ = lean_alloc_closure((void*)(l_Lean_Option_hasQuote___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4419_, 0, v_inst_4418_);
return v___f_4419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote(lean_object* v_00_u03b1_4420_, lean_object* v_inst_4421_){
_start:
{
lean_object* v___f_4422_; 
v___f_4422_ = lean_alloc_closure((void*)(l_Lean_Option_hasQuote___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4422_, 0, v_inst_4421_);
return v___f_4422_;
}
}
LEAN_EXPORT uint8_t l_Lean_evalPrec___lam__0(lean_object* v_k_4423_){
_start:
{
lean_object* v___x_4424_; uint8_t v___x_4425_; 
v___x_4424_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__4));
v___x_4425_ = lean_name_eq(v_k_4423_, v___x_4424_);
if (v___x_4425_ == 0)
{
uint8_t v___x_4426_; 
v___x_4426_ = 1;
return v___x_4426_;
}
else
{
uint8_t v___x_4427_; 
v___x_4427_ = 0;
return v___x_4427_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec___lam__0___boxed(lean_object* v_k_4428_){
_start:
{
uint8_t v_res_4429_; lean_object* v_r_4430_; 
v_res_4429_ = l_Lean_evalPrec___lam__0(v_k_4428_);
lean_dec(v_k_4428_);
v_r_4430_ = lean_box(v_res_4429_);
return v_r_4430_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec(lean_object* v_stx_4433_, lean_object* v_a_4434_, lean_object* v_a_4435_){
_start:
{
lean_object* v_methods_4436_; lean_object* v_quotContext_4437_; lean_object* v_currMacroScope_4438_; lean_object* v_currRecDepth_4439_; lean_object* v_maxRecDepth_4440_; lean_object* v_ref_4441_; lean_object* v___f_4442_; lean_object* v_methods_4444_; lean_object* v_quotContext_4445_; lean_object* v_currMacroScope_4446_; lean_object* v_currRecDepth_4447_; lean_object* v_maxRecDepth_4448_; lean_object* v_ref_4449_; lean_object* v___y_4450_; lean_object* v___x_4478_; uint8_t v___x_4479_; 
v_methods_4436_ = lean_ctor_get(v_a_4434_, 0);
v_quotContext_4437_ = lean_ctor_get(v_a_4434_, 1);
v_currMacroScope_4438_ = lean_ctor_get(v_a_4434_, 2);
v_currRecDepth_4439_ = lean_ctor_get(v_a_4434_, 3);
v_maxRecDepth_4440_ = lean_ctor_get(v_a_4434_, 4);
v_ref_4441_ = lean_ctor_get(v_a_4434_, 5);
v___f_4442_ = ((lean_object*)(l_Lean_evalPrec___closed__0));
v___x_4478_ = lean_unsigned_to_nat(0u);
v___x_4479_ = lean_nat_dec_eq(v_maxRecDepth_4440_, v___x_4478_);
if (v___x_4479_ == 0)
{
uint8_t v___x_4480_; 
v___x_4480_ = lean_nat_dec_eq(v_currRecDepth_4439_, v_maxRecDepth_4440_);
if (v___x_4480_ == 0)
{
v_methods_4444_ = v_methods_4436_;
v_quotContext_4445_ = v_quotContext_4437_;
v_currMacroScope_4446_ = v_currMacroScope_4438_;
v_currRecDepth_4447_ = v_currRecDepth_4439_;
v_maxRecDepth_4448_ = v_maxRecDepth_4440_;
v_ref_4449_ = v_ref_4441_;
v___y_4450_ = v_a_4435_;
goto v___jp_4443_;
}
else
{
lean_object* v___x_4481_; lean_object* v___x_4482_; lean_object* v___x_4483_; 
v___x_4481_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_4482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4482_, 0, v_stx_4433_);
lean_ctor_set(v___x_4482_, 1, v___x_4481_);
v___x_4483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4483_, 0, v___x_4482_);
lean_ctor_set(v___x_4483_, 1, v_a_4435_);
return v___x_4483_;
}
}
else
{
v_methods_4444_ = v_methods_4436_;
v_quotContext_4445_ = v_quotContext_4437_;
v_currMacroScope_4446_ = v_currMacroScope_4438_;
v_currRecDepth_4447_ = v_currRecDepth_4439_;
v_maxRecDepth_4448_ = v_maxRecDepth_4440_;
v_ref_4449_ = v_ref_4441_;
v___y_4450_ = v_a_4435_;
goto v___jp_4443_;
}
v___jp_4443_:
{
lean_object* v___x_4451_; lean_object* v___x_4452_; lean_object* v___x_4453_; lean_object* v___x_4454_; 
v___x_4451_ = lean_unsigned_to_nat(1u);
v___x_4452_ = lean_nat_add(v_currRecDepth_4447_, v___x_4451_);
lean_inc(v_ref_4449_);
lean_inc(v_maxRecDepth_4448_);
lean_inc(v_currMacroScope_4446_);
lean_inc(v_quotContext_4445_);
lean_inc(v_methods_4444_);
v___x_4453_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4453_, 0, v_methods_4444_);
lean_ctor_set(v___x_4453_, 1, v_quotContext_4445_);
lean_ctor_set(v___x_4453_, 2, v_currMacroScope_4446_);
lean_ctor_set(v___x_4453_, 3, v___x_4452_);
lean_ctor_set(v___x_4453_, 4, v_maxRecDepth_4448_);
lean_ctor_set(v___x_4453_, 5, v_ref_4449_);
lean_inc_ref(v___x_4453_);
v___x_4454_ = l_Lean_expandMacros(v_stx_4433_, v___f_4442_, v___x_4453_, v___y_4450_);
if (lean_obj_tag(v___x_4454_) == 0)
{
lean_object* v_a_4455_; lean_object* v_a_4456_; lean_object* v___x_4458_; uint8_t v_isShared_4459_; uint8_t v_isSharedCheck_4468_; 
v_a_4455_ = lean_ctor_get(v___x_4454_, 0);
v_a_4456_ = lean_ctor_get(v___x_4454_, 1);
v_isSharedCheck_4468_ = !lean_is_exclusive(v___x_4454_);
if (v_isSharedCheck_4468_ == 0)
{
v___x_4458_ = v___x_4454_;
v_isShared_4459_ = v_isSharedCheck_4468_;
goto v_resetjp_4457_;
}
else
{
lean_inc(v_a_4456_);
lean_inc(v_a_4455_);
lean_dec(v___x_4454_);
v___x_4458_ = lean_box(0);
v_isShared_4459_ = v_isSharedCheck_4468_;
goto v_resetjp_4457_;
}
v_resetjp_4457_:
{
lean_object* v___x_4460_; uint8_t v___x_4461_; 
v___x_4460_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
lean_inc(v_a_4455_);
v___x_4461_ = l_Lean_Syntax_isOfKind(v_a_4455_, v___x_4460_);
if (v___x_4461_ == 0)
{
lean_object* v___x_4462_; lean_object* v___x_4463_; 
lean_del_object(v___x_4458_);
v___x_4462_ = ((lean_object*)(l_Lean_evalPrec___closed__1));
v___x_4463_ = l_Lean_Macro_throwErrorAt___redArg(v_a_4455_, v___x_4462_, v___x_4453_, v_a_4456_);
lean_dec_ref_known(v___x_4453_, 6);
lean_dec(v_a_4455_);
return v___x_4463_;
}
else
{
lean_object* v___x_4464_; lean_object* v___x_4466_; 
lean_dec_ref_known(v___x_4453_, 6);
v___x_4464_ = l_Lean_TSyntax_getNat(v_a_4455_);
lean_dec(v_a_4455_);
if (v_isShared_4459_ == 0)
{
lean_ctor_set(v___x_4458_, 0, v___x_4464_);
v___x_4466_ = v___x_4458_;
goto v_reusejp_4465_;
}
else
{
lean_object* v_reuseFailAlloc_4467_; 
v_reuseFailAlloc_4467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4467_, 0, v___x_4464_);
lean_ctor_set(v_reuseFailAlloc_4467_, 1, v_a_4456_);
v___x_4466_ = v_reuseFailAlloc_4467_;
goto v_reusejp_4465_;
}
v_reusejp_4465_:
{
return v___x_4466_;
}
}
}
}
else
{
lean_object* v_a_4469_; lean_object* v_a_4470_; lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4477_; 
lean_dec_ref_known(v___x_4453_, 6);
v_a_4469_ = lean_ctor_get(v___x_4454_, 0);
v_a_4470_ = lean_ctor_get(v___x_4454_, 1);
v_isSharedCheck_4477_ = !lean_is_exclusive(v___x_4454_);
if (v_isSharedCheck_4477_ == 0)
{
v___x_4472_ = v___x_4454_;
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
else
{
lean_inc(v_a_4470_);
lean_inc(v_a_4469_);
lean_dec(v___x_4454_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___x_4475_; 
if (v_isShared_4473_ == 0)
{
v___x_4475_ = v___x_4472_;
goto v_reusejp_4474_;
}
else
{
lean_object* v_reuseFailAlloc_4476_; 
v_reuseFailAlloc_4476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4476_, 0, v_a_4469_);
lean_ctor_set(v_reuseFailAlloc_4476_, 1, v_a_4470_);
v___x_4475_ = v_reuseFailAlloc_4476_;
goto v_reusejp_4474_;
}
v_reusejp_4474_:
{
return v___x_4475_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec___boxed(lean_object* v_stx_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_){
_start:
{
lean_object* v_res_4487_; 
v_res_4487_ = l_Lean_evalPrec(v_stx_4484_, v_a_4485_, v_a_4486_);
lean_dec_ref(v_a_4485_);
return v_res_4487_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrio(lean_object* v_stx_4489_, lean_object* v_a_4490_, lean_object* v_a_4491_){
_start:
{
lean_object* v_methods_4492_; lean_object* v_quotContext_4493_; lean_object* v_currMacroScope_4494_; lean_object* v_currRecDepth_4495_; lean_object* v_maxRecDepth_4496_; lean_object* v_ref_4497_; lean_object* v___f_4498_; lean_object* v_methods_4500_; lean_object* v_quotContext_4501_; lean_object* v_currMacroScope_4502_; lean_object* v_currRecDepth_4503_; lean_object* v_maxRecDepth_4504_; lean_object* v_ref_4505_; lean_object* v___y_4506_; lean_object* v___x_4534_; uint8_t v___x_4535_; 
v_methods_4492_ = lean_ctor_get(v_a_4490_, 0);
v_quotContext_4493_ = lean_ctor_get(v_a_4490_, 1);
v_currMacroScope_4494_ = lean_ctor_get(v_a_4490_, 2);
v_currRecDepth_4495_ = lean_ctor_get(v_a_4490_, 3);
v_maxRecDepth_4496_ = lean_ctor_get(v_a_4490_, 4);
v_ref_4497_ = lean_ctor_get(v_a_4490_, 5);
v___f_4498_ = ((lean_object*)(l_Lean_evalPrec___closed__0));
v___x_4534_ = lean_unsigned_to_nat(0u);
v___x_4535_ = lean_nat_dec_eq(v_maxRecDepth_4496_, v___x_4534_);
if (v___x_4535_ == 0)
{
uint8_t v___x_4536_; 
v___x_4536_ = lean_nat_dec_eq(v_currRecDepth_4495_, v_maxRecDepth_4496_);
if (v___x_4536_ == 0)
{
v_methods_4500_ = v_methods_4492_;
v_quotContext_4501_ = v_quotContext_4493_;
v_currMacroScope_4502_ = v_currMacroScope_4494_;
v_currRecDepth_4503_ = v_currRecDepth_4495_;
v_maxRecDepth_4504_ = v_maxRecDepth_4496_;
v_ref_4505_ = v_ref_4497_;
v___y_4506_ = v_a_4491_;
goto v___jp_4499_;
}
else
{
lean_object* v___x_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; 
v___x_4537_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_4538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4538_, 0, v_stx_4489_);
lean_ctor_set(v___x_4538_, 1, v___x_4537_);
v___x_4539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4539_, 0, v___x_4538_);
lean_ctor_set(v___x_4539_, 1, v_a_4491_);
return v___x_4539_;
}
}
else
{
v_methods_4500_ = v_methods_4492_;
v_quotContext_4501_ = v_quotContext_4493_;
v_currMacroScope_4502_ = v_currMacroScope_4494_;
v_currRecDepth_4503_ = v_currRecDepth_4495_;
v_maxRecDepth_4504_ = v_maxRecDepth_4496_;
v_ref_4505_ = v_ref_4497_;
v___y_4506_ = v_a_4491_;
goto v___jp_4499_;
}
v___jp_4499_:
{
lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; 
v___x_4507_ = lean_unsigned_to_nat(1u);
v___x_4508_ = lean_nat_add(v_currRecDepth_4503_, v___x_4507_);
lean_inc(v_ref_4505_);
lean_inc(v_maxRecDepth_4504_);
lean_inc(v_currMacroScope_4502_);
lean_inc(v_quotContext_4501_);
lean_inc(v_methods_4500_);
v___x_4509_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4509_, 0, v_methods_4500_);
lean_ctor_set(v___x_4509_, 1, v_quotContext_4501_);
lean_ctor_set(v___x_4509_, 2, v_currMacroScope_4502_);
lean_ctor_set(v___x_4509_, 3, v___x_4508_);
lean_ctor_set(v___x_4509_, 4, v_maxRecDepth_4504_);
lean_ctor_set(v___x_4509_, 5, v_ref_4505_);
lean_inc_ref(v___x_4509_);
v___x_4510_ = l_Lean_expandMacros(v_stx_4489_, v___f_4498_, v___x_4509_, v___y_4506_);
if (lean_obj_tag(v___x_4510_) == 0)
{
lean_object* v_a_4511_; lean_object* v_a_4512_; lean_object* v___x_4514_; uint8_t v_isShared_4515_; uint8_t v_isSharedCheck_4524_; 
v_a_4511_ = lean_ctor_get(v___x_4510_, 0);
v_a_4512_ = lean_ctor_get(v___x_4510_, 1);
v_isSharedCheck_4524_ = !lean_is_exclusive(v___x_4510_);
if (v_isSharedCheck_4524_ == 0)
{
v___x_4514_ = v___x_4510_;
v_isShared_4515_ = v_isSharedCheck_4524_;
goto v_resetjp_4513_;
}
else
{
lean_inc(v_a_4512_);
lean_inc(v_a_4511_);
lean_dec(v___x_4510_);
v___x_4514_ = lean_box(0);
v_isShared_4515_ = v_isSharedCheck_4524_;
goto v_resetjp_4513_;
}
v_resetjp_4513_:
{
lean_object* v___x_4516_; uint8_t v___x_4517_; 
v___x_4516_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
lean_inc(v_a_4511_);
v___x_4517_ = l_Lean_Syntax_isOfKind(v_a_4511_, v___x_4516_);
if (v___x_4517_ == 0)
{
lean_object* v___x_4518_; lean_object* v___x_4519_; 
lean_del_object(v___x_4514_);
v___x_4518_ = ((lean_object*)(l_Lean_evalPrio___closed__0));
v___x_4519_ = l_Lean_Macro_throwErrorAt___redArg(v_a_4511_, v___x_4518_, v___x_4509_, v_a_4512_);
lean_dec_ref_known(v___x_4509_, 6);
lean_dec(v_a_4511_);
return v___x_4519_;
}
else
{
lean_object* v___x_4520_; lean_object* v___x_4522_; 
lean_dec_ref_known(v___x_4509_, 6);
v___x_4520_ = l_Lean_TSyntax_getNat(v_a_4511_);
lean_dec(v_a_4511_);
if (v_isShared_4515_ == 0)
{
lean_ctor_set(v___x_4514_, 0, v___x_4520_);
v___x_4522_ = v___x_4514_;
goto v_reusejp_4521_;
}
else
{
lean_object* v_reuseFailAlloc_4523_; 
v_reuseFailAlloc_4523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4523_, 0, v___x_4520_);
lean_ctor_set(v_reuseFailAlloc_4523_, 1, v_a_4512_);
v___x_4522_ = v_reuseFailAlloc_4523_;
goto v_reusejp_4521_;
}
v_reusejp_4521_:
{
return v___x_4522_;
}
}
}
}
else
{
lean_object* v_a_4525_; lean_object* v_a_4526_; lean_object* v___x_4528_; uint8_t v_isShared_4529_; uint8_t v_isSharedCheck_4533_; 
lean_dec_ref_known(v___x_4509_, 6);
v_a_4525_ = lean_ctor_get(v___x_4510_, 0);
v_a_4526_ = lean_ctor_get(v___x_4510_, 1);
v_isSharedCheck_4533_ = !lean_is_exclusive(v___x_4510_);
if (v_isSharedCheck_4533_ == 0)
{
v___x_4528_ = v___x_4510_;
v_isShared_4529_ = v_isSharedCheck_4533_;
goto v_resetjp_4527_;
}
else
{
lean_inc(v_a_4526_);
lean_inc(v_a_4525_);
lean_dec(v___x_4510_);
v___x_4528_ = lean_box(0);
v_isShared_4529_ = v_isSharedCheck_4533_;
goto v_resetjp_4527_;
}
v_resetjp_4527_:
{
lean_object* v___x_4531_; 
if (v_isShared_4529_ == 0)
{
v___x_4531_ = v___x_4528_;
goto v_reusejp_4530_;
}
else
{
lean_object* v_reuseFailAlloc_4532_; 
v_reuseFailAlloc_4532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4532_, 0, v_a_4525_);
lean_ctor_set(v_reuseFailAlloc_4532_, 1, v_a_4526_);
v___x_4531_ = v_reuseFailAlloc_4532_;
goto v_reusejp_4530_;
}
v_reusejp_4530_:
{
return v___x_4531_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrio___boxed(lean_object* v_stx_4540_, lean_object* v_a_4541_, lean_object* v_a_4542_){
_start:
{
lean_object* v_res_4543_; 
v_res_4543_ = l_Lean_evalPrio(v_stx_4540_, v_a_4541_, v_a_4542_);
lean_dec_ref(v_a_4541_);
return v_res_4543_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalOptPrio(lean_object* v_x_4544_, lean_object* v_a_4545_, lean_object* v_a_4546_){
_start:
{
if (lean_obj_tag(v_x_4544_) == 0)
{
lean_object* v___x_4547_; lean_object* v___x_4548_; 
v___x_4547_ = lean_unsigned_to_nat(1000u);
v___x_4548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4548_, 0, v___x_4547_);
lean_ctor_set(v___x_4548_, 1, v_a_4546_);
return v___x_4548_;
}
else
{
lean_object* v_val_4549_; lean_object* v___x_4550_; 
v_val_4549_ = lean_ctor_get(v_x_4544_, 0);
lean_inc(v_val_4549_);
lean_dec_ref_known(v_x_4544_, 1);
v___x_4550_ = l_Lean_evalPrio(v_val_4549_, v_a_4545_, v_a_4546_);
return v___x_4550_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalOptPrio___boxed(lean_object* v_x_4551_, lean_object* v_a_4552_, lean_object* v_a_4553_){
_start:
{
lean_object* v_res_4554_; 
v_res_4554_ = l_Lean_evalOptPrio(v_x_4551_, v_a_4552_, v_a_4553_);
lean_dec_ref(v_a_4552_);
return v_res_4554_;
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0(uint8_t v___x_4555_, lean_object* v_x1_4556_, lean_object* v_x2_4557_){
_start:
{
lean_object* v_fst_4558_; uint8_t v___x_4559_; 
v_fst_4558_ = lean_ctor_get(v_x1_4556_, 0);
v___x_4559_ = lean_unbox(v_fst_4558_);
if (v___x_4559_ == 0)
{
lean_object* v_snd_4560_; lean_object* v___x_4562_; uint8_t v_isShared_4563_; uint8_t v_isSharedCheck_4568_; 
lean_dec(v_x2_4557_);
v_snd_4560_ = lean_ctor_get(v_x1_4556_, 1);
v_isSharedCheck_4568_ = !lean_is_exclusive(v_x1_4556_);
if (v_isSharedCheck_4568_ == 0)
{
lean_object* v_unused_4569_; 
v_unused_4569_ = lean_ctor_get(v_x1_4556_, 0);
lean_dec(v_unused_4569_);
v___x_4562_ = v_x1_4556_;
v_isShared_4563_ = v_isSharedCheck_4568_;
goto v_resetjp_4561_;
}
else
{
lean_inc(v_snd_4560_);
lean_dec(v_x1_4556_);
v___x_4562_ = lean_box(0);
v_isShared_4563_ = v_isSharedCheck_4568_;
goto v_resetjp_4561_;
}
v_resetjp_4561_:
{
lean_object* v___x_4564_; lean_object* v___x_4566_; 
v___x_4564_ = lean_box(v___x_4555_);
if (v_isShared_4563_ == 0)
{
lean_ctor_set(v___x_4562_, 0, v___x_4564_);
v___x_4566_ = v___x_4562_;
goto v_reusejp_4565_;
}
else
{
lean_object* v_reuseFailAlloc_4567_; 
v_reuseFailAlloc_4567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4567_, 0, v___x_4564_);
lean_ctor_set(v_reuseFailAlloc_4567_, 1, v_snd_4560_);
v___x_4566_ = v_reuseFailAlloc_4567_;
goto v_reusejp_4565_;
}
v_reusejp_4565_:
{
return v___x_4566_;
}
}
}
else
{
lean_object* v_snd_4570_; lean_object* v___x_4572_; uint8_t v_isShared_4573_; uint8_t v_isSharedCheck_4580_; 
v_snd_4570_ = lean_ctor_get(v_x1_4556_, 1);
v_isSharedCheck_4580_ = !lean_is_exclusive(v_x1_4556_);
if (v_isSharedCheck_4580_ == 0)
{
lean_object* v_unused_4581_; 
v_unused_4581_ = lean_ctor_get(v_x1_4556_, 0);
lean_dec(v_unused_4581_);
v___x_4572_ = v_x1_4556_;
v_isShared_4573_ = v_isSharedCheck_4580_;
goto v_resetjp_4571_;
}
else
{
lean_inc(v_snd_4570_);
lean_dec(v_x1_4556_);
v___x_4572_ = lean_box(0);
v_isShared_4573_ = v_isSharedCheck_4580_;
goto v_resetjp_4571_;
}
v_resetjp_4571_:
{
uint8_t v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4578_; 
v___x_4574_ = 0;
v___x_4575_ = lean_array_push(v_snd_4570_, v_x2_4557_);
v___x_4576_ = lean_box(v___x_4574_);
if (v_isShared_4573_ == 0)
{
lean_ctor_set(v___x_4572_, 1, v___x_4575_);
lean_ctor_set(v___x_4572_, 0, v___x_4576_);
v___x_4578_ = v___x_4572_;
goto v_reusejp_4577_;
}
else
{
lean_object* v_reuseFailAlloc_4579_; 
v_reuseFailAlloc_4579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4579_, 0, v___x_4576_);
lean_ctor_set(v_reuseFailAlloc_4579_, 1, v___x_4575_);
v___x_4578_ = v_reuseFailAlloc_4579_;
goto v_reusejp_4577_;
}
v_reusejp_4577_:
{
return v___x_4578_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0___boxed(lean_object* v___x_4582_, lean_object* v_x1_4583_, lean_object* v_x2_4584_){
_start:
{
uint8_t v___x_87__boxed_4585_; lean_object* v_res_4586_; 
v___x_87__boxed_4585_ = lean_unbox(v___x_4582_);
v_res_4586_ = l_Array_getSepElems___redArg___lam__0(v___x_87__boxed_4585_, v_x1_4583_, v_x2_4584_);
return v_res_4586_;
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg(lean_object* v_as_4608_){
_start:
{
lean_object* v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; uint8_t v___x_4613_; 
v___x_4609_ = lean_unsigned_to_nat(0u);
v___x_4610_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__0));
v___x_4611_ = lean_array_get_size(v_as_4608_);
v___x_4612_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v___x_4613_ = lean_nat_dec_lt(v___x_4609_, v___x_4611_);
if (v___x_4613_ == 0)
{
lean_dec_ref(v_as_4608_);
return v___x_4610_;
}
else
{
lean_object* v___x_4614_; lean_object* v___f_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; size_t v___x_4618_; size_t v___x_4619_; lean_object* v___x_4620_; lean_object* v_snd_4621_; 
v___x_4614_ = lean_box(v___x_4613_);
v___f_4615_ = lean_alloc_closure((void*)(l_Array_getSepElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4615_, 0, v___x_4614_);
v___x_4616_ = lean_box(v___x_4613_);
v___x_4617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4617_, 0, v___x_4616_);
lean_ctor_set(v___x_4617_, 1, v___x_4610_);
v___x_4618_ = ((size_t)0ULL);
v___x_4619_ = lean_usize_of_nat(v___x_4611_);
v___x_4620_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4612_, v___f_4615_, v_as_4608_, v___x_4618_, v___x_4619_, v___x_4617_);
v_snd_4621_ = lean_ctor_get(v___x_4620_, 1);
lean_inc(v_snd_4621_);
lean_dec(v___x_4620_);
return v_snd_4621_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems(lean_object* v_00_u03b1_4622_, lean_object* v_as_4623_){
_start:
{
lean_object* v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; uint8_t v___x_4628_; 
v___x_4624_ = lean_unsigned_to_nat(0u);
v___x_4625_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__0));
v___x_4626_ = lean_array_get_size(v_as_4623_);
v___x_4627_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v___x_4628_ = lean_nat_dec_lt(v___x_4624_, v___x_4626_);
if (v___x_4628_ == 0)
{
lean_dec_ref(v_as_4623_);
return v___x_4625_;
}
else
{
lean_object* v___x_4629_; lean_object* v___f_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; size_t v___x_4633_; size_t v___x_4634_; lean_object* v___x_4635_; lean_object* v_snd_4636_; 
v___x_4629_ = lean_box(v___x_4628_);
v___f_4630_ = lean_alloc_closure((void*)(l_Array_getSepElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4630_, 0, v___x_4629_);
v___x_4631_ = lean_box(v___x_4628_);
v___x_4632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4632_, 0, v___x_4631_);
lean_ctor_set(v___x_4632_, 1, v___x_4625_);
v___x_4633_ = ((size_t)0ULL);
v___x_4634_ = lean_usize_of_nat(v___x_4626_);
v___x_4635_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4627_, v___f_4630_, v_as_4623_, v___x_4633_, v___x_4634_, v___x_4632_);
v_snd_4636_ = lean_ctor_get(v___x_4635_, 1);
lean_inc(v_snd_4636_);
lean_dec(v___x_4635_);
return v_snd_4636_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(lean_object* v_i_4637_, lean_object* v_inst_4638_, lean_object* v_a_4639_, lean_object* v_p_4640_, lean_object* v_acc_4641_, lean_object* v_stx_4642_, uint8_t v_____do__lift_4643_){
_start:
{
if (v_____do__lift_4643_ == 0)
{
lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; 
lean_dec(v_stx_4642_);
v___x_4644_ = lean_unsigned_to_nat(2u);
v___x_4645_ = lean_nat_add(v_i_4637_, v___x_4644_);
v___x_4646_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4638_, v_a_4639_, v_p_4640_, v___x_4645_, v_acc_4641_);
return v___x_4646_;
}
else
{
lean_object* v___x_4647_; lean_object* v___x_4648_; uint8_t v___x_4649_; 
v___x_4647_ = lean_array_get_size(v_acc_4641_);
v___x_4648_ = lean_unsigned_to_nat(0u);
v___x_4649_ = lean_nat_dec_eq(v___x_4647_, v___x_4648_);
if (v___x_4649_ == 0)
{
uint8_t v___x_4650_; 
v___x_4650_ = lean_nat_dec_eq(v_i_4637_, v___x_4648_);
if (v___x_4650_ == 0)
{
lean_object* v___x_4651_; lean_object* v_sepStx_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; 
v___x_4651_ = lean_nat_pred(v_i_4637_);
v_sepStx_4652_ = lean_array_fget_borrowed(v_a_4639_, v___x_4651_);
lean_dec(v___x_4651_);
v___x_4653_ = lean_unsigned_to_nat(2u);
v___x_4654_ = lean_nat_add(v_i_4637_, v___x_4653_);
lean_inc(v_sepStx_4652_);
v___x_4655_ = lean_array_push(v_acc_4641_, v_sepStx_4652_);
v___x_4656_ = lean_array_push(v___x_4655_, v_stx_4642_);
v___x_4657_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4638_, v_a_4639_, v_p_4640_, v___x_4654_, v___x_4656_);
return v___x_4657_;
}
else
{
lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; 
v___x_4658_ = lean_unsigned_to_nat(2u);
v___x_4659_ = lean_nat_add(v_i_4637_, v___x_4658_);
v___x_4660_ = lean_array_push(v_acc_4641_, v_stx_4642_);
v___x_4661_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4638_, v_a_4639_, v_p_4640_, v___x_4659_, v___x_4660_);
return v___x_4661_;
}
}
else
{
lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; 
v___x_4662_ = lean_unsigned_to_nat(2u);
v___x_4663_ = lean_nat_add(v_i_4637_, v___x_4662_);
v___x_4664_ = lean_array_push(v_acc_4641_, v_stx_4642_);
v___x_4665_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4638_, v_a_4639_, v_p_4640_, v___x_4663_, v___x_4664_);
return v___x_4665_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed(lean_object* v_i_4666_, lean_object* v_inst_4667_, lean_object* v_a_4668_, lean_object* v_p_4669_, lean_object* v_acc_4670_, lean_object* v_stx_4671_, lean_object* v_____do__lift_4672_){
_start:
{
uint8_t v_____do__lift_218__boxed_4673_; lean_object* v_res_4674_; 
v_____do__lift_218__boxed_4673_ = lean_unbox(v_____do__lift_4672_);
v_res_4674_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(v_i_4666_, v_inst_4667_, v_a_4668_, v_p_4669_, v_acc_4670_, v_stx_4671_, v_____do__lift_218__boxed_4673_);
lean_dec(v_i_4666_);
return v_res_4674_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(lean_object* v_inst_4675_, lean_object* v_a_4676_, lean_object* v_p_4677_, lean_object* v_i_4678_, lean_object* v_acc_4679_){
_start:
{
lean_object* v_toApplicative_4680_; lean_object* v_toBind_4681_; lean_object* v_toPure_4682_; lean_object* v___x_4683_; uint8_t v___x_4684_; 
v_toApplicative_4680_ = lean_ctor_get(v_inst_4675_, 0);
v_toBind_4681_ = lean_ctor_get(v_inst_4675_, 1);
lean_inc(v_toBind_4681_);
v_toPure_4682_ = lean_ctor_get(v_toApplicative_4680_, 1);
v___x_4683_ = lean_array_get_size(v_a_4676_);
v___x_4684_ = lean_nat_dec_lt(v_i_4678_, v___x_4683_);
if (v___x_4684_ == 0)
{
lean_object* v___x_4685_; 
lean_inc(v_toPure_4682_);
lean_dec(v_toBind_4681_);
lean_dec(v_i_4678_);
lean_dec(v_p_4677_);
lean_dec_ref(v_a_4676_);
lean_dec_ref(v_inst_4675_);
v___x_4685_ = lean_apply_2(v_toPure_4682_, lean_box(0), v_acc_4679_);
return v___x_4685_;
}
else
{
lean_object* v_stx_4686_; lean_object* v___f_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; 
v_stx_4686_ = lean_array_fget(v_a_4676_, v_i_4678_);
lean_inc(v_stx_4686_);
lean_inc(v_p_4677_);
v___f_4687_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4687_, 0, v_i_4678_);
lean_closure_set(v___f_4687_, 1, v_inst_4675_);
lean_closure_set(v___f_4687_, 2, v_a_4676_);
lean_closure_set(v___f_4687_, 3, v_p_4677_);
lean_closure_set(v___f_4687_, 4, v_acc_4679_);
lean_closure_set(v___f_4687_, 5, v_stx_4686_);
v___x_4688_ = lean_apply_1(v_p_4677_, v_stx_4686_);
v___x_4689_ = lean_apply_4(v_toBind_4681_, lean_box(0), lean_box(0), v___x_4688_, v___f_4687_);
return v___x_4689_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux(lean_object* v_m_4690_, lean_object* v_inst_4691_, lean_object* v_a_4692_, lean_object* v_p_4693_, lean_object* v_i_4694_, lean_object* v_acc_4695_){
_start:
{
lean_object* v___x_4696_; 
v___x_4696_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4691_, v_a_4692_, v_p_4693_, v_i_4694_, v_acc_4695_);
return v___x_4696_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___redArg(lean_object* v_inst_4697_, lean_object* v_a_4698_, lean_object* v_p_4699_){
_start:
{
lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; 
v___x_4700_ = lean_unsigned_to_nat(0u);
v___x_4701_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4702_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4697_, v_a_4698_, v_p_4699_, v___x_4700_, v___x_4701_);
return v___x_4702_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM(lean_object* v_m_4703_, lean_object* v_inst_4704_, lean_object* v_a_4705_, lean_object* v_p_4706_){
_start:
{
lean_object* v___x_4707_; 
v___x_4707_ = l_Array_filterSepElemsM___redArg(v_inst_4704_, v_a_4705_, v_p_4706_);
return v___x_4707_;
}
}
LEAN_EXPORT uint8_t l_Array_filterSepElems___lam__0(lean_object* v_p_4708_, lean_object* v_x_4709_){
_start:
{
lean_object* v___x_4710_; uint8_t v___x_4711_; 
v___x_4710_ = lean_apply_1(v_p_4708_, v_x_4709_);
v___x_4711_ = lean_unbox(v___x_4710_);
return v___x_4711_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems___lam__0___boxed(lean_object* v_p_4712_, lean_object* v_x_4713_){
_start:
{
uint8_t v_res_4714_; lean_object* v_r_4715_; 
v_res_4714_ = l_Array_filterSepElems___lam__0(v_p_4712_, v_x_4713_);
v_r_4715_ = lean_box(v_res_4714_);
return v_r_4715_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(lean_object* v_a_4716_, lean_object* v_p_4717_, lean_object* v_i_4718_, lean_object* v_acc_4719_){
_start:
{
lean_object* v___x_4720_; uint8_t v___x_4721_; 
v___x_4720_ = lean_array_get_size(v_a_4716_);
v___x_4721_ = lean_nat_dec_lt(v_i_4718_, v___x_4720_);
if (v___x_4721_ == 0)
{
lean_dec(v_i_4718_);
lean_dec_ref(v_p_4717_);
return v_acc_4719_;
}
else
{
lean_object* v_stx_4722_; lean_object* v___x_4723_; uint8_t v___x_4724_; 
v_stx_4722_ = lean_array_fget_borrowed(v_a_4716_, v_i_4718_);
lean_inc_ref(v_p_4717_);
lean_inc(v_stx_4722_);
v___x_4723_ = lean_apply_1(v_p_4717_, v_stx_4722_);
v___x_4724_ = lean_unbox(v___x_4723_);
if (v___x_4724_ == 0)
{
lean_object* v___x_4725_; lean_object* v___x_4726_; 
v___x_4725_ = lean_unsigned_to_nat(2u);
v___x_4726_ = lean_nat_add(v_i_4718_, v___x_4725_);
lean_dec(v_i_4718_);
v_i_4718_ = v___x_4726_;
goto _start;
}
else
{
lean_object* v___x_4728_; lean_object* v___x_4729_; uint8_t v___x_4730_; 
v___x_4728_ = lean_array_get_size(v_acc_4719_);
v___x_4729_ = lean_unsigned_to_nat(0u);
v___x_4730_ = lean_nat_dec_eq(v___x_4728_, v___x_4729_);
if (v___x_4730_ == 0)
{
uint8_t v___x_4731_; 
v___x_4731_ = lean_nat_dec_eq(v_i_4718_, v___x_4729_);
if (v___x_4731_ == 0)
{
lean_object* v___x_4732_; lean_object* v_sepStx_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v___x_4736_; lean_object* v___x_4737_; 
v___x_4732_ = lean_nat_pred(v_i_4718_);
v_sepStx_4733_ = lean_array_fget_borrowed(v_a_4716_, v___x_4732_);
lean_dec(v___x_4732_);
v___x_4734_ = lean_unsigned_to_nat(2u);
v___x_4735_ = lean_nat_add(v_i_4718_, v___x_4734_);
lean_dec(v_i_4718_);
lean_inc(v_sepStx_4733_);
v___x_4736_ = lean_array_push(v_acc_4719_, v_sepStx_4733_);
lean_inc(v_stx_4722_);
v___x_4737_ = lean_array_push(v___x_4736_, v_stx_4722_);
v_i_4718_ = v___x_4735_;
v_acc_4719_ = v___x_4737_;
goto _start;
}
else
{
lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; 
v___x_4739_ = lean_unsigned_to_nat(2u);
v___x_4740_ = lean_nat_add(v_i_4718_, v___x_4739_);
lean_dec(v_i_4718_);
lean_inc(v_stx_4722_);
v___x_4741_ = lean_array_push(v_acc_4719_, v_stx_4722_);
v_i_4718_ = v___x_4740_;
v_acc_4719_ = v___x_4741_;
goto _start;
}
}
else
{
lean_object* v___x_4743_; lean_object* v___x_4744_; lean_object* v___x_4745_; 
v___x_4743_ = lean_unsigned_to_nat(2u);
v___x_4744_ = lean_nat_add(v_i_4718_, v___x_4743_);
lean_dec(v_i_4718_);
lean_inc(v_stx_4722_);
v___x_4745_ = lean_array_push(v_acc_4719_, v_stx_4722_);
v_i_4718_ = v___x_4744_;
v_acc_4719_ = v___x_4745_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0___boxed(lean_object* v_a_4747_, lean_object* v_p_4748_, lean_object* v_i_4749_, lean_object* v_acc_4750_){
_start:
{
lean_object* v_res_4751_; 
v_res_4751_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(v_a_4747_, v_p_4748_, v_i_4749_, v_acc_4750_);
lean_dec_ref(v_a_4747_);
return v_res_4751_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(lean_object* v_a_4752_, lean_object* v_p_4753_){
_start:
{
lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; 
v___x_4754_ = lean_unsigned_to_nat(0u);
v___x_4755_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4756_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(v_a_4752_, v_p_4753_, v___x_4754_, v___x_4755_);
return v___x_4756_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0___boxed(lean_object* v_a_4757_, lean_object* v_p_4758_){
_start:
{
lean_object* v_res_4759_; 
v_res_4759_ = l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(v_a_4757_, v_p_4758_);
lean_dec_ref(v_a_4757_);
return v_res_4759_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems(lean_object* v_a_4760_, lean_object* v_p_4761_){
_start:
{
lean_object* v___f_4762_; lean_object* v___x_4763_; 
v___f_4762_ = lean_alloc_closure((void*)(l_Array_filterSepElems___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4762_, 0, v_p_4761_);
v___x_4763_ = l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(v_a_4760_, v___f_4762_);
return v___x_4763_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems___boxed(lean_object* v_a_4764_, lean_object* v_p_4765_){
_start:
{
lean_object* v_res_4766_; 
v_res_4766_ = l_Array_filterSepElems(v_a_4764_, v_p_4765_);
lean_dec_ref(v_a_4764_);
return v_res_4766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed(lean_object* v_i_4767_, lean_object* v_acc_4768_, lean_object* v_inst_4769_, lean_object* v_a_4770_, lean_object* v_f_4771_, lean_object* v_stx_4772_){
_start:
{
lean_object* v_res_4773_; 
v_res_4773_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(v_i_4767_, v_acc_4768_, v_inst_4769_, v_a_4770_, v_f_4771_, v_stx_4772_);
lean_dec(v_i_4767_);
return v_res_4773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(lean_object* v_inst_4774_, lean_object* v_a_4775_, lean_object* v_f_4776_, lean_object* v_i_4777_, lean_object* v_acc_4778_){
_start:
{
lean_object* v_toApplicative_4779_; lean_object* v_toBind_4780_; lean_object* v_toPure_4781_; lean_object* v___x_4782_; uint8_t v___x_4783_; 
v_toApplicative_4779_ = lean_ctor_get(v_inst_4774_, 0);
v_toBind_4780_ = lean_ctor_get(v_inst_4774_, 1);
v_toPure_4781_ = lean_ctor_get(v_toApplicative_4779_, 1);
v___x_4782_ = lean_array_get_size(v_a_4775_);
v___x_4783_ = lean_nat_dec_lt(v_i_4777_, v___x_4782_);
if (v___x_4783_ == 0)
{
lean_object* v___x_4784_; 
lean_inc(v_toPure_4781_);
lean_dec(v_i_4777_);
lean_dec(v_f_4776_);
lean_dec_ref(v_a_4775_);
lean_dec_ref(v_inst_4774_);
v___x_4784_ = lean_apply_2(v_toPure_4781_, lean_box(0), v_acc_4778_);
return v___x_4784_;
}
else
{
lean_object* v_stx_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; uint8_t v___x_4789_; 
v_stx_4785_ = lean_array_fget_borrowed(v_a_4775_, v_i_4777_);
v___x_4786_ = lean_unsigned_to_nat(2u);
v___x_4787_ = lean_nat_mod(v_i_4777_, v___x_4786_);
v___x_4788_ = lean_unsigned_to_nat(0u);
v___x_4789_ = lean_nat_dec_eq(v___x_4787_, v___x_4788_);
lean_dec(v___x_4787_);
if (v___x_4789_ == 0)
{
lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; 
v___x_4790_ = lean_unsigned_to_nat(1u);
v___x_4791_ = lean_nat_add(v_i_4777_, v___x_4790_);
lean_dec(v_i_4777_);
lean_inc(v_stx_4785_);
v___x_4792_ = lean_array_push(v_acc_4778_, v_stx_4785_);
v_i_4777_ = v___x_4791_;
v_acc_4778_ = v___x_4792_;
goto _start;
}
else
{
lean_object* v___f_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; 
lean_inc(v_stx_4785_);
lean_inc(v_toBind_4780_);
lean_inc(v_f_4776_);
v___f_4794_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_4794_, 0, v_i_4777_);
lean_closure_set(v___f_4794_, 1, v_acc_4778_);
lean_closure_set(v___f_4794_, 2, v_inst_4774_);
lean_closure_set(v___f_4794_, 3, v_a_4775_);
lean_closure_set(v___f_4794_, 4, v_f_4776_);
v___x_4795_ = lean_apply_1(v_f_4776_, v_stx_4785_);
v___x_4796_ = lean_apply_4(v_toBind_4780_, lean_box(0), lean_box(0), v___x_4795_, v___f_4794_);
return v___x_4796_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(lean_object* v_i_4797_, lean_object* v_acc_4798_, lean_object* v_inst_4799_, lean_object* v_a_4800_, lean_object* v_f_4801_, lean_object* v_stx_4802_){
_start:
{
lean_object* v___x_4803_; lean_object* v___x_4804_; lean_object* v___x_4805_; lean_object* v___x_4806_; 
v___x_4803_ = lean_unsigned_to_nat(1u);
v___x_4804_ = lean_nat_add(v_i_4797_, v___x_4803_);
v___x_4805_ = lean_array_push(v_acc_4798_, v_stx_4802_);
v___x_4806_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4799_, v_a_4800_, v_f_4801_, v___x_4804_, v___x_4805_);
return v___x_4806_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux(lean_object* v_m_4807_, lean_object* v_inst_4808_, lean_object* v_a_4809_, lean_object* v_f_4810_, lean_object* v_i_4811_, lean_object* v_acc_4812_){
_start:
{
lean_object* v___x_4813_; 
v___x_4813_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4808_, v_a_4809_, v_f_4810_, v_i_4811_, v_acc_4812_);
return v___x_4813_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___redArg(lean_object* v_inst_4814_, lean_object* v_a_4815_, lean_object* v_f_4816_){
_start:
{
lean_object* v___x_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; 
v___x_4817_ = lean_unsigned_to_nat(0u);
v___x_4818_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4819_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4814_, v_a_4815_, v_f_4816_, v___x_4817_, v___x_4818_);
return v___x_4819_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM(lean_object* v_m_4820_, lean_object* v_inst_4821_, lean_object* v_a_4822_, lean_object* v_f_4823_){
_start:
{
lean_object* v___x_4824_; 
v___x_4824_ = l_Array_mapSepElemsM___redArg(v_inst_4821_, v_a_4822_, v_f_4823_);
return v___x_4824_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems___lam__0(lean_object* v_f_4825_, lean_object* v_x_4826_){
_start:
{
lean_object* v___x_4827_; 
v___x_4827_ = lean_apply_1(v_f_4825_, v_x_4826_);
return v___x_4827_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(lean_object* v_a_4828_, lean_object* v_f_4829_, lean_object* v_i_4830_, lean_object* v_acc_4831_){
_start:
{
lean_object* v___x_4832_; uint8_t v___x_4833_; 
v___x_4832_ = lean_array_get_size(v_a_4828_);
v___x_4833_ = lean_nat_dec_lt(v_i_4830_, v___x_4832_);
if (v___x_4833_ == 0)
{
lean_dec(v_i_4830_);
lean_dec_ref(v_f_4829_);
return v_acc_4831_;
}
else
{
lean_object* v_stx_4834_; lean_object* v___x_4835_; lean_object* v___x_4836_; lean_object* v___x_4837_; uint8_t v___x_4838_; 
v_stx_4834_ = lean_array_fget_borrowed(v_a_4828_, v_i_4830_);
v___x_4835_ = lean_unsigned_to_nat(2u);
v___x_4836_ = lean_nat_mod(v_i_4830_, v___x_4835_);
v___x_4837_ = lean_unsigned_to_nat(0u);
v___x_4838_ = lean_nat_dec_eq(v___x_4836_, v___x_4837_);
lean_dec(v___x_4836_);
if (v___x_4838_ == 0)
{
lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; 
v___x_4839_ = lean_unsigned_to_nat(1u);
v___x_4840_ = lean_nat_add(v_i_4830_, v___x_4839_);
lean_dec(v_i_4830_);
lean_inc(v_stx_4834_);
v___x_4841_ = lean_array_push(v_acc_4831_, v_stx_4834_);
v_i_4830_ = v___x_4840_;
v_acc_4831_ = v___x_4841_;
goto _start;
}
else
{
lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; 
lean_inc_ref(v_f_4829_);
lean_inc(v_stx_4834_);
v___x_4843_ = lean_apply_1(v_f_4829_, v_stx_4834_);
v___x_4844_ = lean_unsigned_to_nat(1u);
v___x_4845_ = lean_nat_add(v_i_4830_, v___x_4844_);
lean_dec(v_i_4830_);
v___x_4846_ = lean_array_push(v_acc_4831_, v___x_4843_);
v_i_4830_ = v___x_4845_;
v_acc_4831_ = v___x_4846_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0___boxed(lean_object* v_a_4848_, lean_object* v_f_4849_, lean_object* v_i_4850_, lean_object* v_acc_4851_){
_start:
{
lean_object* v_res_4852_; 
v_res_4852_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(v_a_4848_, v_f_4849_, v_i_4850_, v_acc_4851_);
lean_dec_ref(v_a_4848_);
return v_res_4852_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(lean_object* v_a_4853_, lean_object* v_f_4854_){
_start:
{
lean_object* v___x_4855_; lean_object* v___x_4856_; lean_object* v___x_4857_; 
v___x_4855_ = lean_unsigned_to_nat(0u);
v___x_4856_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4857_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(v_a_4853_, v_f_4854_, v___x_4855_, v___x_4856_);
return v___x_4857_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0___boxed(lean_object* v_a_4858_, lean_object* v_f_4859_){
_start:
{
lean_object* v_res_4860_; 
v_res_4860_ = l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(v_a_4858_, v_f_4859_);
lean_dec_ref(v_a_4858_);
return v_res_4860_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems(lean_object* v_a_4861_, lean_object* v_f_4862_){
_start:
{
lean_object* v___f_4863_; lean_object* v___x_4864_; 
v___f_4863_ = lean_alloc_closure((void*)(l_Array_mapSepElems___lam__0), 2, 1);
lean_closure_set(v___f_4863_, 0, v_f_4862_);
v___x_4864_ = l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(v_a_4861_, v___f_4863_);
return v___x_4864_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems___boxed(lean_object* v_a_4865_, lean_object* v_f_4866_){
_start:
{
lean_object* v_res_4867_; 
v_res_4867_ = l_Array_mapSepElems(v_a_4865_, v_f_4866_);
lean_dec_ref(v_a_4865_);
return v_res_4867_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(lean_object* v_as_4868_, size_t v_i_4869_, size_t v_stop_4870_, lean_object* v_b_4871_){
_start:
{
lean_object* v___y_4873_; uint8_t v___x_4877_; 
v___x_4877_ = lean_usize_dec_eq(v_i_4869_, v_stop_4870_);
if (v___x_4877_ == 0)
{
lean_object* v_fst_4878_; uint8_t v___x_4879_; 
v_fst_4878_ = lean_ctor_get(v_b_4871_, 0);
v___x_4879_ = lean_unbox(v_fst_4878_);
if (v___x_4879_ == 0)
{
lean_object* v_snd_4880_; lean_object* v___x_4882_; uint8_t v_isShared_4883_; uint8_t v_isSharedCheck_4889_; 
v_snd_4880_ = lean_ctor_get(v_b_4871_, 1);
v_isSharedCheck_4889_ = !lean_is_exclusive(v_b_4871_);
if (v_isSharedCheck_4889_ == 0)
{
lean_object* v_unused_4890_; 
v_unused_4890_ = lean_ctor_get(v_b_4871_, 0);
lean_dec(v_unused_4890_);
v___x_4882_ = v_b_4871_;
v_isShared_4883_ = v_isSharedCheck_4889_;
goto v_resetjp_4881_;
}
else
{
lean_inc(v_snd_4880_);
lean_dec(v_b_4871_);
v___x_4882_ = lean_box(0);
v_isShared_4883_ = v_isSharedCheck_4889_;
goto v_resetjp_4881_;
}
v_resetjp_4881_:
{
uint8_t v___x_4884_; lean_object* v___x_4885_; lean_object* v___x_4887_; 
v___x_4884_ = 1;
v___x_4885_ = lean_box(v___x_4884_);
if (v_isShared_4883_ == 0)
{
lean_ctor_set(v___x_4882_, 0, v___x_4885_);
v___x_4887_ = v___x_4882_;
goto v_reusejp_4886_;
}
else
{
lean_object* v_reuseFailAlloc_4888_; 
v_reuseFailAlloc_4888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4888_, 0, v___x_4885_);
lean_ctor_set(v_reuseFailAlloc_4888_, 1, v_snd_4880_);
v___x_4887_ = v_reuseFailAlloc_4888_;
goto v_reusejp_4886_;
}
v_reusejp_4886_:
{
v___y_4873_ = v___x_4887_;
goto v___jp_4872_;
}
}
}
else
{
lean_object* v_snd_4891_; lean_object* v___x_4893_; uint8_t v_isShared_4894_; uint8_t v_isSharedCheck_4901_; 
v_snd_4891_ = lean_ctor_get(v_b_4871_, 1);
v_isSharedCheck_4901_ = !lean_is_exclusive(v_b_4871_);
if (v_isSharedCheck_4901_ == 0)
{
lean_object* v_unused_4902_; 
v_unused_4902_ = lean_ctor_get(v_b_4871_, 0);
lean_dec(v_unused_4902_);
v___x_4893_ = v_b_4871_;
v_isShared_4894_ = v_isSharedCheck_4901_;
goto v_resetjp_4892_;
}
else
{
lean_inc(v_snd_4891_);
lean_dec(v_b_4871_);
v___x_4893_ = lean_box(0);
v_isShared_4894_ = v_isSharedCheck_4901_;
goto v_resetjp_4892_;
}
v_resetjp_4892_:
{
lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4899_; 
v___x_4895_ = lean_array_uget_borrowed(v_as_4868_, v_i_4869_);
lean_inc(v___x_4895_);
v___x_4896_ = lean_array_push(v_snd_4891_, v___x_4895_);
v___x_4897_ = lean_box(v___x_4877_);
if (v_isShared_4894_ == 0)
{
lean_ctor_set(v___x_4893_, 1, v___x_4896_);
lean_ctor_set(v___x_4893_, 0, v___x_4897_);
v___x_4899_ = v___x_4893_;
goto v_reusejp_4898_;
}
else
{
lean_object* v_reuseFailAlloc_4900_; 
v_reuseFailAlloc_4900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4900_, 0, v___x_4897_);
lean_ctor_set(v_reuseFailAlloc_4900_, 1, v___x_4896_);
v___x_4899_ = v_reuseFailAlloc_4900_;
goto v_reusejp_4898_;
}
v_reusejp_4898_:
{
v___y_4873_ = v___x_4899_;
goto v___jp_4872_;
}
}
}
}
else
{
return v_b_4871_;
}
v___jp_4872_:
{
size_t v___x_4874_; size_t v___x_4875_; 
v___x_4874_ = ((size_t)1ULL);
v___x_4875_ = lean_usize_add(v_i_4869_, v___x_4874_);
v_i_4869_ = v___x_4875_;
v_b_4871_ = v___y_4873_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0___boxed(lean_object* v_as_4903_, lean_object* v_i_4904_, lean_object* v_stop_4905_, lean_object* v_b_4906_){
_start:
{
size_t v_i_boxed_4907_; size_t v_stop_boxed_4908_; lean_object* v_res_4909_; 
v_i_boxed_4907_ = lean_unbox_usize(v_i_4904_);
lean_dec(v_i_4904_);
v_stop_boxed_4908_ = lean_unbox_usize(v_stop_4905_);
lean_dec(v_stop_4905_);
v_res_4909_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_as_4903_, v_i_boxed_4907_, v_stop_boxed_4908_, v_b_4906_);
lean_dec_ref(v_as_4903_);
return v_res_4909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg(lean_object* v_sa_4910_){
_start:
{
lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; uint8_t v___x_4914_; 
v___x_4911_ = lean_unsigned_to_nat(0u);
v___x_4912_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_4913_ = lean_array_get_size(v_sa_4910_);
v___x_4914_ = lean_nat_dec_lt(v___x_4911_, v___x_4913_);
if (v___x_4914_ == 0)
{
return v___x_4912_;
}
else
{
lean_object* v___x_4915_; lean_object* v___x_4916_; size_t v___x_4917_; size_t v___x_4918_; lean_object* v___x_4919_; lean_object* v_snd_4920_; 
v___x_4915_ = lean_box(v___x_4914_);
v___x_4916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4916_, 0, v___x_4915_);
lean_ctor_set(v___x_4916_, 1, v___x_4912_);
v___x_4917_ = ((size_t)0ULL);
v___x_4918_ = lean_usize_of_nat(v___x_4913_);
v___x_4919_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_sa_4910_, v___x_4917_, v___x_4918_, v___x_4916_);
v_snd_4920_ = lean_ctor_get(v___x_4919_, 1);
lean_inc(v_snd_4920_);
lean_dec_ref(v___x_4919_);
return v_snd_4920_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg___boxed(lean_object* v_sa_4921_){
_start:
{
lean_object* v_res_4922_; 
v_res_4922_ = l_Lean_Syntax_SepArray_getElems___redArg(v_sa_4921_);
lean_dec_ref(v_sa_4921_);
return v_res_4922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems(lean_object* v_sep_4923_, lean_object* v_sa_4924_){
_start:
{
lean_object* v___x_4925_; 
v___x_4925_ = l_Lean_Syntax_SepArray_getElems___redArg(v_sa_4924_);
return v___x_4925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___boxed(lean_object* v_sep_4926_, lean_object* v_sa_4927_){
_start:
{
lean_object* v_res_4928_; 
v_res_4928_ = l_Lean_Syntax_SepArray_getElems(v_sep_4926_, v_sa_4927_);
lean_dec_ref(v_sa_4927_);
lean_dec_ref(v_sep_4926_);
return v_res_4928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object* v_sa_4929_){
_start:
{
lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; uint8_t v___x_4933_; 
v___x_4930_ = lean_unsigned_to_nat(0u);
v___x_4931_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_4932_ = lean_array_get_size(v_sa_4929_);
v___x_4933_ = lean_nat_dec_lt(v___x_4930_, v___x_4932_);
if (v___x_4933_ == 0)
{
return v___x_4931_;
}
else
{
lean_object* v___x_4934_; lean_object* v___x_4935_; size_t v___x_4936_; size_t v___x_4937_; lean_object* v___x_4938_; lean_object* v_snd_4939_; 
v___x_4934_ = lean_box(v___x_4933_);
v___x_4935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4935_, 0, v___x_4934_);
lean_ctor_set(v___x_4935_, 1, v___x_4931_);
v___x_4936_ = ((size_t)0ULL);
v___x_4937_ = lean_usize_of_nat(v___x_4932_);
v___x_4938_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_sa_4929_, v___x_4936_, v___x_4937_, v___x_4935_);
v_snd_4939_ = lean_ctor_get(v___x_4938_, 1);
lean_inc(v_snd_4939_);
lean_dec_ref(v___x_4938_);
return v_snd_4939_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg___boxed(lean_object* v_sa_4940_){
_start:
{
lean_object* v_res_4941_; 
v_res_4941_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_sa_4940_);
lean_dec_ref(v_sa_4940_);
return v_res_4941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems(lean_object* v_k_4942_, lean_object* v_sep_4943_, lean_object* v_sa_4944_){
_start:
{
lean_object* v___x_4945_; 
v___x_4945_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_sa_4944_);
return v___x_4945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___boxed(lean_object* v_k_4946_, lean_object* v_sep_4947_, lean_object* v_sa_4948_){
_start:
{
lean_object* v_res_4949_; 
v_res_4949_ = l_Lean_Syntax_TSepArray_getElems(v_k_4946_, v_sep_4947_, v_sa_4948_);
lean_dec_ref(v_sa_4948_);
lean_dec_ref(v_sep_4947_);
lean_dec(v_k_4946_);
return v_res_4949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___redArg(lean_object* v_sep_4950_, lean_object* v_sa_4951_, lean_object* v_e_4952_){
_start:
{
lean_object* v___x_4953_; lean_object* v___x_4954_; uint8_t v___x_4955_; 
v___x_4953_ = lean_array_get_size(v_sa_4951_);
v___x_4954_ = lean_unsigned_to_nat(0u);
v___x_4955_ = lean_nat_dec_eq(v___x_4953_, v___x_4954_);
if (v___x_4955_ == 0)
{
lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; 
v___x_4956_ = l_Lean_mkAtom(v_sep_4950_);
v___x_4957_ = lean_array_push(v_sa_4951_, v___x_4956_);
v___x_4958_ = lean_array_push(v___x_4957_, v_e_4952_);
return v___x_4958_;
}
else
{
lean_object* v___x_4959_; lean_object* v___x_4960_; lean_object* v___x_4961_; 
lean_dec_ref(v_sa_4951_);
lean_dec_ref(v_sep_4950_);
v___x_4959_ = lean_unsigned_to_nat(1u);
v___x_4960_ = lean_mk_empty_array_with_capacity(v___x_4959_);
v___x_4961_ = lean_array_push(v___x_4960_, v_e_4952_);
return v___x_4961_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push(lean_object* v_k_4962_, lean_object* v_sep_4963_, lean_object* v_sa_4964_, lean_object* v_e_4965_){
_start:
{
lean_object* v___x_4966_; 
v___x_4966_ = l_Lean_Syntax_TSepArray_push___redArg(v_sep_4963_, v_sa_4964_, v_e_4965_);
return v___x_4966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___boxed(lean_object* v_k_4967_, lean_object* v_sep_4968_, lean_object* v_sa_4969_, lean_object* v_e_4970_){
_start:
{
lean_object* v_res_4971_; 
v_res_4971_ = l_Lean_Syntax_TSepArray_push(v_k_4967_, v_sep_4968_, v_sa_4969_, v_e_4970_);
lean_dec(v_k_4967_);
return v_res_4971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg(){
_start:
{
lean_object* v___x_4973_; 
v___x_4973_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
return v___x_4973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg___boxed(lean_object* v___dummy_4974_){
_start:
{
lean_object* v_res_4975_; 
v_res_4975_ = l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
return v_res_4975_;
}
}
static lean_object* _init_l_Lean_Syntax_instEmptyCollectionSepArray___closed__0(void){
_start:
{
lean_object* v___x_4976_; 
v___x_4976_ = l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
return v___x_4976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray(lean_object* v_sep_4977_){
_start:
{
lean_object* v___x_4978_; 
v___x_4978_ = lean_obj_once(&l_Lean_Syntax_instEmptyCollectionSepArray___closed__0, &l_Lean_Syntax_instEmptyCollectionSepArray___closed__0_once, _init_l_Lean_Syntax_instEmptyCollectionSepArray___closed__0);
return v___x_4978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___boxed(lean_object* v_sep_4979_){
_start:
{
lean_object* v_res_4980_; 
v_res_4980_ = l_Lean_Syntax_instEmptyCollectionSepArray(v_sep_4979_);
lean_dec_ref(v_sep_4979_);
return v_res_4980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg(){
_start:
{
lean_object* v___x_4982_; 
v___x_4982_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
return v___x_4982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg___boxed(lean_object* v___dummy_4983_){
_start:
{
lean_object* v_res_4984_; 
v_res_4984_ = l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
return v_res_4984_;
}
}
static lean_object* _init_l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0(void){
_start:
{
lean_object* v___x_4985_; 
v___x_4985_ = l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
return v___x_4985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray(lean_object* v_sep_4986_, lean_object* v_k_4987_){
_start:
{
lean_object* v___x_4988_; 
v___x_4988_ = lean_obj_once(&l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0, &l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0_once, _init_l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0);
return v___x_4988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___boxed(lean_object* v_sep_4989_, lean_object* v_k_4990_){
_start:
{
lean_object* v_res_4991_; 
v_res_4991_ = l_Lean_Syntax_instEmptyCollectionTSepArray(v_sep_4989_, v_k_4990_);
lean_dec_ref(v_k_4990_);
lean_dec(v_sep_4989_);
return v_res_4991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(lean_object* v_v_4992_){
_start:
{
lean_inc_ref(v_v_4992_);
return v_v_4992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0___boxed(lean_object* v_v_4993_){
_start:
{
lean_object* v_res_4994_; 
v_res_4994_ = l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(v_v_4993_);
lean_dec_ref(v_v_4993_);
return v_res_4994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg(){
_start:
{
lean_object* v___f_4997_; 
v___f_4997_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0));
return v___f_4997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___boxed(lean_object* v___dummy_4998_){
_start:
{
lean_object* v_res_4999_; 
v_res_4999_ = l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg();
return v_res_4999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray(lean_object* v_k_5000_, lean_object* v_sep_5001_){
_start:
{
lean_object* v___f_5002_; 
v___f_5002_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0));
return v___f_5002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___boxed(lean_object* v_k_5003_, lean_object* v_sep_5004_){
_start:
{
lean_object* v_res_5005_; 
v_res_5005_ = l_Lean_Syntax_instCoeOutTSepArraySepArray(v_k_5003_, v_sep_5004_);
lean_dec_ref(v_sep_5004_);
lean_dec(v_k_5003_);
return v_res_5005_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArrayTSyntaxArray(lean_object* v_k_5006_, lean_object* v_sep_5007_){
_start:
{
lean_object* v___x_5008_; 
v___x_5008_ = lean_alloc_closure((void*)(l_Lean_Syntax_TSepArray_getElems___boxed), 3, 2);
lean_closure_set(v___x_5008_, 0, v_k_5006_);
lean_closure_set(v___x_5008_, 1, v_sep_5007_);
return v___x_5008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0(lean_object* v_inst_5009_, lean_object* v_x_5010_){
_start:
{
lean_object* v___x_5011_; 
v___x_5011_ = lean_apply_1(v_inst_5009_, v_x_5010_);
return v___x_5011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1(lean_object* v___f_5012_, lean_object* v_a_5013_){
_start:
{
lean_object* v___x_5014_; size_t v_sz_5015_; size_t v___x_5016_; lean_object* v___x_5017_; 
v___x_5014_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v_sz_5015_ = lean_array_size(v_a_5013_);
v___x_5016_ = ((size_t)0ULL);
v___x_5017_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5014_, v___f_5012_, v_sz_5015_, v___x_5016_, v_a_5013_);
return v___x_5017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(lean_object* v_inst_5018_){
_start:
{
lean_object* v___f_5019_; lean_object* v___f_5020_; 
v___f_5019_ = lean_alloc_closure((void*)(l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5019_, 0, v_inst_5018_);
v___f_5020_ = lean_alloc_closure((void*)(l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1), 2, 1);
lean_closure_set(v___f_5020_, 0, v___f_5019_);
return v___f_5020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(lean_object* v_k_5021_, lean_object* v_k_x27_5022_, lean_object* v_inst_5023_){
_start:
{
lean_object* v___x_5024_; 
v___x_5024_ = l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(v_inst_5023_);
return v___x_5024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___boxed(lean_object* v_k_5025_, lean_object* v_k_x27_5026_, lean_object* v_inst_5027_){
_start:
{
lean_object* v_res_5028_; 
v_res_5028_ = l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(v_k_5025_, v_k_x27_5026_, v_inst_5027_);
lean_dec(v_k_x27_5026_);
lean_dec(v_k_5025_);
return v_res_5028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(lean_object* v_a_5029_){
_start:
{
lean_inc_ref(v_a_5029_);
return v_a_5029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0___boxed(lean_object* v_a_5030_){
_start:
{
lean_object* v_res_5031_; 
v_res_5031_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(v_a_5030_);
lean_dec_ref(v_a_5030_);
return v_res_5031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg(){
_start:
{
lean_object* v___f_5034_; 
v___f_5034_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0));
return v___f_5034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___boxed(lean_object* v___dummy_5035_){
_start:
{
lean_object* v_res_5036_; 
v_res_5036_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg();
return v_res_5036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray(lean_object* v_k_5037_){
_start:
{
lean_object* v___f_5038_; 
v___f_5038_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0));
return v___f_5038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___boxed(lean_object* v_k_5039_){
_start:
{
lean_object* v_res_5040_; 
v_res_5040_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray(v_k_5039_);
lean_dec(v_k_5039_);
return v_res_5040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0(lean_object* v_id_5047_){
_start:
{
lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v___x_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; lean_object* v___x_5055_; 
v___x_5048_ = ((lean_object*)(l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1));
v___x_5049_ = lean_box(2);
v___x_5050_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__2));
v___x_5051_ = lean_unsigned_to_nat(2u);
v___x_5052_ = lean_mk_empty_array_with_capacity(v___x_5051_);
v___x_5053_ = lean_array_push(v___x_5052_, v_id_5047_);
v___x_5054_ = lean_array_push(v___x_5053_, v___x_5050_);
v___x_5055_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5055_, 0, v___x_5049_);
lean_ctor_set(v___x_5055_, 1, v___x_5048_);
lean_ctor_set(v___x_5055_, 2, v___x_5054_);
return v___x_5055_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_5059_; lean_object* v___x_5060_; 
v___x_5059_ = 123;
v___x_5060_ = lean_box_uint32(v___x_5059_);
return v___x_5060_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(lean_object* v_s_5061_, lean_object* v_i_5062_){
_start:
{
lean_object* v___x_5063_; 
v___x_5063_ = l_Lean_Syntax_decodeQuotedChar(v_s_5061_, v_i_5062_);
if (lean_obj_tag(v___x_5063_) == 0)
{
uint32_t v_c_5064_; uint32_t v___x_5065_; uint8_t v___x_5066_; 
v_c_5064_ = lean_string_utf8_get(v_s_5061_, v_i_5062_);
v___x_5065_ = 123;
v___x_5066_ = lean_uint32_dec_eq(v_c_5064_, v___x_5065_);
if (v___x_5066_ == 0)
{
return v___x_5063_;
}
else
{
lean_object* v_i_5067_; lean_object* v___x_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; 
v_i_5067_ = lean_string_utf8_next(v_s_5061_, v_i_5062_);
v___x_5068_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1;
v___x_5069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5069_, 0, v___x_5068_);
lean_ctor_set(v___x_5069_, 1, v_i_5067_);
v___x_5070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5070_, 0, v___x_5069_);
return v___x_5070_;
}
}
else
{
return v___x_5063_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed(lean_object* v_s_5071_, lean_object* v_i_5072_){
_start:
{
lean_object* v_res_5073_; 
v_res_5073_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(v_s_5071_, v_i_5072_);
lean_dec(v_i_5072_);
lean_dec_ref(v_s_5071_);
return v_res_5073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(lean_object* v_s_5074_, lean_object* v_i_5075_, lean_object* v_acc_5076_){
_start:
{
uint32_t v_c_5077_; uint32_t v___x_5078_; uint8_t v___x_5079_; 
v_c_5077_ = lean_string_utf8_get(v_s_5074_, v_i_5075_);
v___x_5078_ = 34;
v___x_5079_ = lean_uint32_dec_eq(v_c_5077_, v___x_5078_);
if (v___x_5079_ == 0)
{
uint32_t v___x_5080_; uint8_t v___x_5081_; 
v___x_5080_ = 123;
v___x_5081_ = lean_uint32_dec_eq(v_c_5077_, v___x_5080_);
if (v___x_5081_ == 0)
{
lean_object* v_i_5082_; uint8_t v___x_5083_; 
v_i_5082_ = lean_string_utf8_next(v_s_5074_, v_i_5075_);
lean_dec(v_i_5075_);
v___x_5083_ = lean_string_utf8_at_end(v_s_5074_, v_i_5082_);
if (v___x_5083_ == 0)
{
uint32_t v___x_5084_; uint8_t v___x_5085_; 
v___x_5084_ = 92;
v___x_5085_ = lean_uint32_dec_eq(v_c_5077_, v___x_5084_);
if (v___x_5085_ == 0)
{
lean_object* v___x_5086_; 
v___x_5086_ = lean_string_push(v_acc_5076_, v_c_5077_);
v_i_5075_ = v_i_5082_;
v_acc_5076_ = v___x_5086_;
goto _start;
}
else
{
lean_object* v___x_5088_; 
v___x_5088_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(v_s_5074_, v_i_5082_);
if (lean_obj_tag(v___x_5088_) == 0)
{
lean_object* v___x_5089_; 
lean_inc_ref(v_s_5074_);
v___x_5089_ = l_Lean_Syntax_decodeStringGap(v_s_5074_, v_i_5082_);
lean_dec(v_i_5082_);
if (lean_obj_tag(v___x_5089_) == 0)
{
lean_object* v___x_5090_; 
lean_dec_ref(v_acc_5076_);
lean_dec_ref(v_s_5074_);
v___x_5090_ = lean_box(0);
return v___x_5090_;
}
else
{
lean_object* v_val_5091_; 
v_val_5091_ = lean_ctor_get(v___x_5089_, 0);
lean_inc(v_val_5091_);
lean_dec_ref_known(v___x_5089_, 1);
v_i_5075_ = v_val_5091_;
goto _start;
}
}
else
{
lean_object* v_val_5093_; lean_object* v_fst_5094_; lean_object* v_snd_5095_; uint32_t v___x_5096_; lean_object* v___x_5097_; 
lean_dec(v_i_5082_);
v_val_5093_ = lean_ctor_get(v___x_5088_, 0);
lean_inc(v_val_5093_);
lean_dec_ref_known(v___x_5088_, 1);
v_fst_5094_ = lean_ctor_get(v_val_5093_, 0);
lean_inc(v_fst_5094_);
v_snd_5095_ = lean_ctor_get(v_val_5093_, 1);
lean_inc(v_snd_5095_);
lean_dec(v_val_5093_);
v___x_5096_ = lean_unbox_uint32(v_fst_5094_);
lean_dec(v_fst_5094_);
v___x_5097_ = lean_string_push(v_acc_5076_, v___x_5096_);
v_i_5075_ = v_snd_5095_;
v_acc_5076_ = v___x_5097_;
goto _start;
}
}
}
else
{
lean_object* v___x_5099_; 
lean_dec(v_i_5082_);
lean_dec_ref(v_acc_5076_);
lean_dec_ref(v_s_5074_);
v___x_5099_ = lean_box(0);
return v___x_5099_;
}
}
else
{
lean_object* v___x_5100_; 
lean_dec(v_i_5075_);
lean_dec_ref(v_s_5074_);
v___x_5100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5100_, 0, v_acc_5076_);
return v___x_5100_;
}
}
else
{
lean_object* v___x_5101_; 
lean_dec(v_i_5075_);
lean_dec_ref(v_s_5074_);
v___x_5101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5101_, 0, v_acc_5076_);
return v___x_5101_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(lean_object* v_s_5102_){
_start:
{
lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; 
v___x_5103_ = lean_unsigned_to_nat(1u);
v___x_5104_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_5105_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(v_s_5102_, v___x_5103_, v___x_5104_);
return v___x_5105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f(lean_object* v_stx_5109_){
_start:
{
lean_object* v___x_5110_; lean_object* v___x_5111_; 
v___x_5110_ = ((lean_object*)(l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__1));
v___x_5111_ = l_Lean_Syntax_isLit_x3f(v___x_5110_, v_stx_5109_);
if (lean_obj_tag(v___x_5111_) == 0)
{
return v___x_5111_;
}
else
{
lean_object* v_val_5112_; lean_object* v___x_5113_; 
v_val_5112_ = lean_ctor_get(v___x_5111_, 0);
lean_inc(v_val_5112_);
lean_dec_ref_known(v___x_5111_, 1);
v___x_5113_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(v_val_5112_);
return v___x_5113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f___boxed(lean_object* v_stx_5114_){
_start:
{
lean_object* v_res_5115_; 
v_res_5115_ = l_Lean_Syntax_isInterpolatedStrLit_x3f(v_stx_5114_);
lean_dec(v_stx_5114_);
return v_res_5115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs(lean_object* v_stx_5116_){
_start:
{
lean_object* v___x_5117_; lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5120_; uint8_t v___x_5121_; 
v___x_5117_ = l_Lean_Syntax_getArgs(v_stx_5116_);
v___x_5118_ = lean_unsigned_to_nat(0u);
v___x_5119_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_5120_ = lean_array_get_size(v___x_5117_);
v___x_5121_ = lean_nat_dec_lt(v___x_5118_, v___x_5120_);
if (v___x_5121_ == 0)
{
lean_dec_ref(v___x_5117_);
return v___x_5119_;
}
else
{
lean_object* v___x_5122_; lean_object* v___x_5123_; size_t v___x_5124_; size_t v___x_5125_; lean_object* v___x_5126_; lean_object* v_snd_5127_; 
v___x_5122_ = lean_box(v___x_5121_);
v___x_5123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5123_, 0, v___x_5122_);
lean_ctor_set(v___x_5123_, 1, v___x_5119_);
v___x_5124_ = ((size_t)0ULL);
v___x_5125_ = lean_usize_of_nat(v___x_5120_);
v___x_5126_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v___x_5117_, v___x_5124_, v___x_5125_, v___x_5123_);
lean_dec_ref(v___x_5117_);
v_snd_5127_ = lean_ctor_get(v___x_5126_, 1);
lean_inc(v_snd_5127_);
lean_dec_ref(v___x_5126_);
return v_snd_5127_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs___boxed(lean_object* v_stx_5128_){
_start:
{
lean_object* v_res_5129_; 
v_res_5129_ = l_Lean_Syntax_getSepArgs(v_stx_5128_);
lean_dec(v_stx_5128_);
return v_res_5129_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(lean_object* v_mkAppend_5130_, lean_object* v_mkElem_5131_, lean_object* v_mkLit_5132_, lean_object* v_as_5133_, size_t v_sz_5134_, size_t v_i_5135_, lean_object* v_b_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_){
_start:
{
lean_object* v_a_5140_; lean_object* v_a_5141_; lean_object* v_elem_5146_; lean_object* v___y_5147_; lean_object* v___y_5148_; uint8_t v___x_5153_; 
v___x_5153_ = lean_usize_dec_lt(v_i_5135_, v_sz_5134_);
if (v___x_5153_ == 0)
{
lean_object* v___x_5154_; 
lean_dec_ref(v_mkLit_5132_);
lean_dec_ref(v_mkElem_5131_);
lean_dec_ref(v_mkAppend_5130_);
v___x_5154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5154_, 0, v_b_5136_);
lean_ctor_set(v___x_5154_, 1, v___y_5138_);
return v___x_5154_;
}
else
{
lean_object* v_a_5155_; lean_object* v___x_5156_; 
v_a_5155_ = lean_array_uget_borrowed(v_as_5133_, v_i_5135_);
v___x_5156_ = l_Lean_Syntax_isInterpolatedStrLit_x3f(v_a_5155_);
if (lean_obj_tag(v___x_5156_) == 0)
{
lean_object* v_methods_5157_; lean_object* v_quotContext_5158_; lean_object* v_currMacroScope_5159_; lean_object* v_currRecDepth_5160_; lean_object* v_maxRecDepth_5161_; lean_object* v_ref_5162_; lean_object* v_ref_5163_; lean_object* v___x_5164_; lean_object* v___x_5165_; 
v_methods_5157_ = lean_ctor_get(v___y_5137_, 0);
v_quotContext_5158_ = lean_ctor_get(v___y_5137_, 1);
v_currMacroScope_5159_ = lean_ctor_get(v___y_5137_, 2);
v_currRecDepth_5160_ = lean_ctor_get(v___y_5137_, 3);
v_maxRecDepth_5161_ = lean_ctor_get(v___y_5137_, 4);
v_ref_5162_ = lean_ctor_get(v___y_5137_, 5);
v_ref_5163_ = l_Lean_replaceRef(v_a_5155_, v_ref_5162_);
lean_inc(v_maxRecDepth_5161_);
lean_inc(v_currRecDepth_5160_);
lean_inc(v_currMacroScope_5159_);
lean_inc(v_quotContext_5158_);
lean_inc(v_methods_5157_);
v___x_5164_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5164_, 0, v_methods_5157_);
lean_ctor_set(v___x_5164_, 1, v_quotContext_5158_);
lean_ctor_set(v___x_5164_, 2, v_currMacroScope_5159_);
lean_ctor_set(v___x_5164_, 3, v_currRecDepth_5160_);
lean_ctor_set(v___x_5164_, 4, v_maxRecDepth_5161_);
lean_ctor_set(v___x_5164_, 5, v_ref_5163_);
lean_inc_ref(v_mkElem_5131_);
lean_inc(v_a_5155_);
v___x_5165_ = lean_apply_3(v_mkElem_5131_, v_a_5155_, v___x_5164_, v___y_5138_);
if (lean_obj_tag(v___x_5165_) == 0)
{
lean_object* v_a_5166_; lean_object* v_a_5167_; 
v_a_5166_ = lean_ctor_get(v___x_5165_, 0);
lean_inc(v_a_5166_);
v_a_5167_ = lean_ctor_get(v___x_5165_, 1);
lean_inc(v_a_5167_);
lean_dec_ref_known(v___x_5165_, 2);
v_elem_5146_ = v_a_5166_;
v___y_5147_ = v___y_5137_;
v___y_5148_ = v_a_5167_;
goto v___jp_5145_;
}
else
{
lean_dec(v_b_5136_);
lean_dec_ref(v_mkLit_5132_);
lean_dec_ref(v_mkElem_5131_);
lean_dec_ref(v_mkAppend_5130_);
return v___x_5165_;
}
}
else
{
lean_object* v_val_5168_; uint8_t v___x_5169_; 
v_val_5168_ = lean_ctor_get(v___x_5156_, 0);
lean_inc_n(v_val_5168_, 2);
lean_dec_ref_known(v___x_5156_, 1);
v___x_5169_ = lean_string_isempty(v_val_5168_);
if (v___x_5169_ == 0)
{
lean_object* v_methods_5170_; lean_object* v_quotContext_5171_; lean_object* v_currMacroScope_5172_; lean_object* v_currRecDepth_5173_; lean_object* v_maxRecDepth_5174_; lean_object* v_ref_5175_; lean_object* v_ref_5176_; lean_object* v___x_5177_; lean_object* v___x_5178_; 
v_methods_5170_ = lean_ctor_get(v___y_5137_, 0);
v_quotContext_5171_ = lean_ctor_get(v___y_5137_, 1);
v_currMacroScope_5172_ = lean_ctor_get(v___y_5137_, 2);
v_currRecDepth_5173_ = lean_ctor_get(v___y_5137_, 3);
v_maxRecDepth_5174_ = lean_ctor_get(v___y_5137_, 4);
v_ref_5175_ = lean_ctor_get(v___y_5137_, 5);
v_ref_5176_ = l_Lean_replaceRef(v_a_5155_, v_ref_5175_);
lean_inc(v_maxRecDepth_5174_);
lean_inc(v_currRecDepth_5173_);
lean_inc(v_currMacroScope_5172_);
lean_inc(v_quotContext_5171_);
lean_inc(v_methods_5170_);
v___x_5177_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5177_, 0, v_methods_5170_);
lean_ctor_set(v___x_5177_, 1, v_quotContext_5171_);
lean_ctor_set(v___x_5177_, 2, v_currMacroScope_5172_);
lean_ctor_set(v___x_5177_, 3, v_currRecDepth_5173_);
lean_ctor_set(v___x_5177_, 4, v_maxRecDepth_5174_);
lean_ctor_set(v___x_5177_, 5, v_ref_5176_);
lean_inc_ref(v_mkLit_5132_);
v___x_5178_ = lean_apply_3(v_mkLit_5132_, v_val_5168_, v___x_5177_, v___y_5138_);
if (lean_obj_tag(v___x_5178_) == 0)
{
lean_object* v_a_5179_; lean_object* v_a_5180_; 
v_a_5179_ = lean_ctor_get(v___x_5178_, 0);
lean_inc(v_a_5179_);
v_a_5180_ = lean_ctor_get(v___x_5178_, 1);
lean_inc(v_a_5180_);
lean_dec_ref_known(v___x_5178_, 2);
v_elem_5146_ = v_a_5179_;
v___y_5147_ = v___y_5137_;
v___y_5148_ = v_a_5180_;
goto v___jp_5145_;
}
else
{
lean_dec(v_b_5136_);
lean_dec_ref(v_mkLit_5132_);
lean_dec_ref(v_mkElem_5131_);
lean_dec_ref(v_mkAppend_5130_);
return v___x_5178_;
}
}
else
{
lean_dec(v_val_5168_);
v_a_5140_ = v_b_5136_;
v_a_5141_ = v___y_5138_;
goto v___jp_5139_;
}
}
}
v___jp_5139_:
{
size_t v___x_5142_; size_t v___x_5143_; 
v___x_5142_ = ((size_t)1ULL);
v___x_5143_ = lean_usize_add(v_i_5135_, v___x_5142_);
v_i_5135_ = v___x_5143_;
v_b_5136_ = v_a_5140_;
v___y_5138_ = v_a_5141_;
goto _start;
}
v___jp_5145_:
{
uint8_t v___x_5149_; 
v___x_5149_ = l_Lean_Syntax_isMissing(v_b_5136_);
if (v___x_5149_ == 0)
{
lean_object* v___x_5150_; 
lean_inc_ref(v_mkAppend_5130_);
lean_inc_ref(v___y_5147_);
v___x_5150_ = lean_apply_4(v_mkAppend_5130_, v_b_5136_, v_elem_5146_, v___y_5147_, v___y_5148_);
if (lean_obj_tag(v___x_5150_) == 0)
{
lean_object* v_a_5151_; lean_object* v_a_5152_; 
v_a_5151_ = lean_ctor_get(v___x_5150_, 0);
lean_inc(v_a_5151_);
v_a_5152_ = lean_ctor_get(v___x_5150_, 1);
lean_inc(v_a_5152_);
lean_dec_ref_known(v___x_5150_, 2);
v_a_5140_ = v_a_5151_;
v_a_5141_ = v_a_5152_;
goto v___jp_5139_;
}
else
{
lean_dec_ref(v_mkLit_5132_);
lean_dec_ref(v_mkElem_5131_);
lean_dec_ref(v_mkAppend_5130_);
return v___x_5150_;
}
}
else
{
lean_dec(v_b_5136_);
v_a_5140_ = v_elem_5146_;
v_a_5141_ = v___y_5148_;
goto v___jp_5139_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0___boxed(lean_object* v_mkAppend_5181_, lean_object* v_mkElem_5182_, lean_object* v_mkLit_5183_, lean_object* v_as_5184_, lean_object* v_sz_5185_, lean_object* v_i_5186_, lean_object* v_b_5187_, lean_object* v___y_5188_, lean_object* v___y_5189_){
_start:
{
size_t v_sz_boxed_5190_; size_t v_i_boxed_5191_; lean_object* v_res_5192_; 
v_sz_boxed_5190_ = lean_unbox_usize(v_sz_5185_);
lean_dec(v_sz_5185_);
v_i_boxed_5191_ = lean_unbox_usize(v_i_5186_);
lean_dec(v_i_5186_);
v_res_5192_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(v_mkAppend_5181_, v_mkElem_5182_, v_mkLit_5183_, v_as_5184_, v_sz_boxed_5190_, v_i_boxed_5191_, v_b_5187_, v___y_5188_, v___y_5189_);
lean_dec_ref(v___y_5188_);
lean_dec_ref(v_as_5184_);
return v_res_5192_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks(lean_object* v_chunks_5193_, lean_object* v_mkAppend_5194_, lean_object* v_mkElem_5195_, lean_object* v_mkLit_5196_, lean_object* v_a_5197_, lean_object* v_a_5198_){
_start:
{
lean_object* v_result_5199_; size_t v_sz_5200_; size_t v___x_5201_; lean_object* v___x_5202_; 
v_result_5199_ = lean_box(0);
v_sz_5200_ = lean_array_size(v_chunks_5193_);
v___x_5201_ = ((size_t)0ULL);
lean_inc_ref(v_mkLit_5196_);
v___x_5202_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(v_mkAppend_5194_, v_mkElem_5195_, v_mkLit_5196_, v_chunks_5193_, v_sz_5200_, v___x_5201_, v_result_5199_, v_a_5197_, v_a_5198_);
if (lean_obj_tag(v___x_5202_) == 0)
{
lean_object* v_a_5203_; lean_object* v_a_5204_; uint8_t v___x_5205_; 
v_a_5203_ = lean_ctor_get(v___x_5202_, 0);
v_a_5204_ = lean_ctor_get(v___x_5202_, 1);
v___x_5205_ = l_Lean_Syntax_isMissing(v_a_5203_);
if (v___x_5205_ == 0)
{
lean_dec_ref(v_mkLit_5196_);
return v___x_5202_;
}
else
{
lean_object* v___x_5206_; lean_object* v___x_5207_; 
lean_inc(v_a_5204_);
lean_dec_ref_known(v___x_5202_, 2);
v___x_5206_ = ((lean_object*)(l_Lean_versionString___closed__0));
lean_inc_ref(v_a_5197_);
v___x_5207_ = lean_apply_3(v_mkLit_5196_, v___x_5206_, v_a_5197_, v_a_5204_);
return v___x_5207_;
}
}
else
{
lean_dec_ref(v_mkLit_5196_);
return v___x_5202_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks___boxed(lean_object* v_chunks_5208_, lean_object* v_mkAppend_5209_, lean_object* v_mkElem_5210_, lean_object* v_mkLit_5211_, lean_object* v_a_5212_, lean_object* v_a_5213_){
_start:
{
lean_object* v_res_5214_; 
v_res_5214_ = l_Lean_TSyntax_expandInterpolatedStrChunks(v_chunks_5208_, v_mkAppend_5209_, v_mkElem_5210_, v_mkLit_5211_, v_a_5212_, v_a_5213_);
lean_dec_ref(v_a_5212_);
lean_dec_ref(v_chunks_5208_);
return v_res_5214_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0(lean_object* v_a_5219_, lean_object* v_b_5220_, lean_object* v___y_5221_, lean_object* v___y_5222_){
_start:
{
lean_object* v_ref_5223_; uint8_t v___x_5224_; lean_object* v___x_5225_; lean_object* v___x_5226_; lean_object* v___x_5227_; lean_object* v___x_5228_; lean_object* v___x_5229_; lean_object* v___x_5230_; 
v_ref_5223_ = lean_ctor_get(v___y_5221_, 5);
v___x_5224_ = 0;
v___x_5225_ = l_Lean_SourceInfo_fromRef(v_ref_5223_, v___x_5224_);
v___x_5226_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__1));
v___x_5227_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__2));
lean_inc(v___x_5225_);
v___x_5228_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5228_, 0, v___x_5225_);
lean_ctor_set(v___x_5228_, 1, v___x_5227_);
v___x_5229_ = l_Lean_Syntax_node3(v___x_5225_, v___x_5226_, v_a_5219_, v___x_5228_, v_b_5220_);
v___x_5230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5230_, 0, v___x_5229_);
lean_ctor_set(v___x_5230_, 1, v___y_5222_);
return v___x_5230_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0___boxed(lean_object* v_a_5231_, lean_object* v_b_5232_, lean_object* v___y_5233_, lean_object* v___y_5234_){
_start:
{
lean_object* v_res_5235_; 
v_res_5235_ = l_Lean_TSyntax_expandInterpolatedStr___lam__0(v_a_5231_, v_b_5232_, v___y_5233_, v___y_5234_);
lean_dec_ref(v___y_5233_);
return v_res_5235_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1(lean_object* v_ofInterpFn_5236_, lean_object* v_a_5237_, lean_object* v___y_5238_, lean_object* v___y_5239_){
_start:
{
lean_object* v_ref_5240_; uint8_t v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; 
v_ref_5240_ = lean_ctor_get(v___y_5238_, 5);
v___x_5241_ = 0;
v___x_5242_ = l_Lean_SourceInfo_fromRef(v_ref_5240_, v___x_5241_);
v___x_5243_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_5244_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
lean_inc(v___x_5242_);
v___x_5245_ = l_Lean_Syntax_node1(v___x_5242_, v___x_5244_, v_a_5237_);
v___x_5246_ = l_Lean_Syntax_node2(v___x_5242_, v___x_5243_, v_ofInterpFn_5236_, v___x_5245_);
v___x_5247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5247_, 0, v___x_5246_);
lean_ctor_set(v___x_5247_, 1, v___y_5239_);
return v___x_5247_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed(lean_object* v_ofInterpFn_5248_, lean_object* v_a_5249_, lean_object* v___y_5250_, lean_object* v___y_5251_){
_start:
{
lean_object* v_res_5252_; 
v_res_5252_ = l_Lean_TSyntax_expandInterpolatedStr___lam__1(v_ofInterpFn_5248_, v_a_5249_, v___y_5250_, v___y_5251_);
lean_dec_ref(v___y_5250_);
return v_res_5252_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2(lean_object* v_ofLitFn_5253_, lean_object* v_s_5254_, lean_object* v___y_5255_, lean_object* v___y_5256_){
_start:
{
lean_object* v_ref_5257_; uint8_t v___x_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; lean_object* v___x_5262_; lean_object* v___x_5263_; lean_object* v___x_5264_; lean_object* v___x_5265_; lean_object* v___x_5266_; 
v_ref_5257_ = lean_ctor_get(v___y_5255_, 5);
v___x_5258_ = 0;
v___x_5259_ = l_Lean_SourceInfo_fromRef(v_ref_5257_, v___x_5258_);
v___x_5260_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_5261_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_5262_ = lean_box(2);
v___x_5263_ = l_Lean_Syntax_mkStrLit(v_s_5254_, v___x_5262_);
lean_inc(v___x_5259_);
v___x_5264_ = l_Lean_Syntax_node1(v___x_5259_, v___x_5261_, v___x_5263_);
v___x_5265_ = l_Lean_Syntax_node2(v___x_5259_, v___x_5260_, v_ofLitFn_5253_, v___x_5264_);
v___x_5266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5266_, 0, v___x_5265_);
lean_ctor_set(v___x_5266_, 1, v___y_5256_);
return v___x_5266_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed(lean_object* v_ofLitFn_5267_, lean_object* v_s_5268_, lean_object* v___y_5269_, lean_object* v___y_5270_){
_start:
{
lean_object* v_res_5271_; 
v_res_5271_ = l_Lean_TSyntax_expandInterpolatedStr___lam__2(v_ofLitFn_5267_, v_s_5268_, v___y_5269_, v___y_5270_);
lean_dec_ref(v___y_5269_);
return v_res_5271_;
}
}
static lean_object* _init_l_Lean_TSyntax_expandInterpolatedStr___closed__8(void){
_start:
{
lean_object* v___x_5289_; lean_object* v___x_5290_; 
v___x_5289_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_5290_ = l_String_toRawSubstring_x27(v___x_5289_);
return v___x_5290_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr(lean_object* v_interpStr_5311_, lean_object* v_type_5312_, lean_object* v_ofInterpFn_5313_, lean_object* v_ofLitFn_5314_, lean_object* v_a_5315_, lean_object* v_a_5316_){
_start:
{
lean_object* v___f_5317_; lean_object* v___f_5318_; lean_object* v___f_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; 
v___f_5317_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__0));
v___f_5318_ = lean_alloc_closure((void*)(l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed), 4, 1);
lean_closure_set(v___f_5318_, 0, v_ofInterpFn_5313_);
v___f_5319_ = lean_alloc_closure((void*)(l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed), 4, 1);
lean_closure_set(v___f_5319_, 0, v_ofLitFn_5314_);
v___x_5320_ = l_Lean_Syntax_getArgs(v_interpStr_5311_);
v___x_5321_ = l_Lean_TSyntax_expandInterpolatedStrChunks(v___x_5320_, v___f_5317_, v___f_5318_, v___f_5319_, v_a_5315_, v_a_5316_);
lean_dec_ref(v___x_5320_);
if (lean_obj_tag(v___x_5321_) == 0)
{
lean_object* v_a_5322_; lean_object* v_a_5323_; lean_object* v___x_5325_; uint8_t v_isShared_5326_; uint8_t v_isSharedCheck_5354_; 
v_a_5322_ = lean_ctor_get(v___x_5321_, 0);
v_a_5323_ = lean_ctor_get(v___x_5321_, 1);
v_isSharedCheck_5354_ = !lean_is_exclusive(v___x_5321_);
if (v_isSharedCheck_5354_ == 0)
{
v___x_5325_ = v___x_5321_;
v_isShared_5326_ = v_isSharedCheck_5354_;
goto v_resetjp_5324_;
}
else
{
lean_inc(v_a_5323_);
lean_inc(v_a_5322_);
lean_dec(v___x_5321_);
v___x_5325_ = lean_box(0);
v_isShared_5326_ = v_isSharedCheck_5354_;
goto v_resetjp_5324_;
}
v_resetjp_5324_:
{
lean_object* v_quotContext_5327_; lean_object* v_currMacroScope_5328_; lean_object* v_ref_5329_; uint8_t v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; lean_object* v___x_5339_; lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v___x_5352_; 
v_quotContext_5327_ = lean_ctor_get(v_a_5315_, 1);
v_currMacroScope_5328_ = lean_ctor_get(v_a_5315_, 2);
v_ref_5329_ = lean_ctor_get(v_a_5315_, 5);
v___x_5330_ = 0;
v___x_5331_ = l_Lean_SourceInfo_fromRef(v_ref_5329_, v___x_5330_);
v___x_5332_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__2));
v___x_5333_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__4));
v___x_5334_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__5));
lean_inc_n(v___x_5331_, 7);
v___x_5335_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5335_, 0, v___x_5331_);
lean_ctor_set(v___x_5335_, 1, v___x_5334_);
v___x_5336_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__7));
v___x_5337_ = lean_obj_once(&l_Lean_TSyntax_expandInterpolatedStr___closed__8, &l_Lean_TSyntax_expandInterpolatedStr___closed__8_once, _init_l_Lean_TSyntax_expandInterpolatedStr___closed__8);
v___x_5338_ = lean_box(0);
lean_inc(v_currMacroScope_5328_);
lean_inc(v_quotContext_5327_);
v___x_5339_ = l_Lean_addMacroScope(v_quotContext_5327_, v___x_5338_, v_currMacroScope_5328_);
v___x_5340_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__16));
v___x_5341_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5341_, 0, v___x_5331_);
lean_ctor_set(v___x_5341_, 1, v___x_5337_);
lean_ctor_set(v___x_5341_, 2, v___x_5339_);
lean_ctor_set(v___x_5341_, 3, v___x_5340_);
v___x_5342_ = l_Lean_Syntax_node1(v___x_5331_, v___x_5336_, v___x_5341_);
v___x_5343_ = l_Lean_Syntax_node2(v___x_5331_, v___x_5333_, v___x_5335_, v___x_5342_);
v___x_5344_ = ((lean_object*)(l_Lean_toolchain___closed__0));
v___x_5345_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5345_, 0, v___x_5331_);
lean_ctor_set(v___x_5345_, 1, v___x_5344_);
v___x_5346_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_5347_ = l_Lean_Syntax_node1(v___x_5331_, v___x_5346_, v_type_5312_);
v___x_5348_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__17));
v___x_5349_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5349_, 0, v___x_5331_);
lean_ctor_set(v___x_5349_, 1, v___x_5348_);
v___x_5350_ = l_Lean_Syntax_node5(v___x_5331_, v___x_5332_, v___x_5343_, v_a_5322_, v___x_5345_, v___x_5347_, v___x_5349_);
if (v_isShared_5326_ == 0)
{
lean_ctor_set(v___x_5325_, 0, v___x_5350_);
v___x_5352_ = v___x_5325_;
goto v_reusejp_5351_;
}
else
{
lean_object* v_reuseFailAlloc_5353_; 
v_reuseFailAlloc_5353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5353_, 0, v___x_5350_);
lean_ctor_set(v_reuseFailAlloc_5353_, 1, v_a_5323_);
v___x_5352_ = v_reuseFailAlloc_5353_;
goto v_reusejp_5351_;
}
v_reusejp_5351_:
{
return v___x_5352_;
}
}
}
else
{
lean_object* v_a_5355_; lean_object* v_a_5356_; lean_object* v___x_5358_; uint8_t v_isShared_5359_; uint8_t v_isSharedCheck_5363_; 
lean_dec(v_type_5312_);
v_a_5355_ = lean_ctor_get(v___x_5321_, 0);
v_a_5356_ = lean_ctor_get(v___x_5321_, 1);
v_isSharedCheck_5363_ = !lean_is_exclusive(v___x_5321_);
if (v_isSharedCheck_5363_ == 0)
{
v___x_5358_ = v___x_5321_;
v_isShared_5359_ = v_isSharedCheck_5363_;
goto v_resetjp_5357_;
}
else
{
lean_inc(v_a_5356_);
lean_inc(v_a_5355_);
lean_dec(v___x_5321_);
v___x_5358_ = lean_box(0);
v_isShared_5359_ = v_isSharedCheck_5363_;
goto v_resetjp_5357_;
}
v_resetjp_5357_:
{
lean_object* v___x_5361_; 
if (v_isShared_5359_ == 0)
{
v___x_5361_ = v___x_5358_;
goto v_reusejp_5360_;
}
else
{
lean_object* v_reuseFailAlloc_5362_; 
v_reuseFailAlloc_5362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5362_, 0, v_a_5355_);
lean_ctor_set(v_reuseFailAlloc_5362_, 1, v_a_5356_);
v___x_5361_ = v_reuseFailAlloc_5362_;
goto v_reusejp_5360_;
}
v_reusejp_5360_:
{
return v___x_5361_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___boxed(lean_object* v_interpStr_5364_, lean_object* v_type_5365_, lean_object* v_ofInterpFn_5366_, lean_object* v_ofLitFn_5367_, lean_object* v_a_5368_, lean_object* v_a_5369_){
_start:
{
lean_object* v_res_5370_; 
v_res_5370_ = l_Lean_TSyntax_expandInterpolatedStr(v_interpStr_5364_, v_type_5365_, v_ofInterpFn_5366_, v_ofLitFn_5367_, v_a_5368_, v_a_5369_);
lean_dec_ref(v_a_5368_);
lean_dec(v_interpStr_5364_);
return v_res_5370_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString(lean_object* v_stx_5371_){
_start:
{
lean_object* v___x_5372_; lean_object* v___x_5373_; 
v___x_5372_ = lean_unsigned_to_nat(1u);
v___x_5373_ = l_Lean_Syntax_getArg(v_stx_5371_, v___x_5372_);
if (lean_obj_tag(v___x_5373_) == 1)
{
lean_object* v_kind_5374_; 
v_kind_5374_ = lean_ctor_get(v___x_5373_, 1);
lean_inc(v_kind_5374_);
if (lean_obj_tag(v_kind_5374_) == 1)
{
lean_object* v_pre_5375_; 
v_pre_5375_ = lean_ctor_get(v_kind_5374_, 0);
lean_inc(v_pre_5375_);
if (lean_obj_tag(v_pre_5375_) == 1)
{
lean_object* v_pre_5376_; 
v_pre_5376_ = lean_ctor_get(v_pre_5375_, 0);
lean_inc(v_pre_5376_);
if (lean_obj_tag(v_pre_5376_) == 1)
{
lean_object* v_pre_5377_; 
v_pre_5377_ = lean_ctor_get(v_pre_5376_, 0);
lean_inc(v_pre_5377_);
if (lean_obj_tag(v_pre_5377_) == 1)
{
lean_object* v_pre_5378_; 
v_pre_5378_ = lean_ctor_get(v_pre_5377_, 0);
if (lean_obj_tag(v_pre_5378_) == 0)
{
lean_object* v_args_5379_; lean_object* v_str_5380_; lean_object* v_str_5381_; lean_object* v_str_5382_; lean_object* v_str_5383_; lean_object* v___x_5384_; uint8_t v___x_5385_; 
v_args_5379_ = lean_ctor_get(v___x_5373_, 2);
lean_inc_ref(v_args_5379_);
lean_dec_ref_known(v___x_5373_, 3);
v_str_5380_ = lean_ctor_get(v_kind_5374_, 1);
lean_inc_ref(v_str_5380_);
lean_dec_ref_known(v_kind_5374_, 2);
v_str_5381_ = lean_ctor_get(v_pre_5375_, 1);
lean_inc_ref(v_str_5381_);
lean_dec_ref_known(v_pre_5375_, 2);
v_str_5382_ = lean_ctor_get(v_pre_5376_, 1);
lean_inc_ref(v_str_5382_);
lean_dec_ref_known(v_pre_5376_, 2);
v_str_5383_ = lean_ctor_get(v_pre_5377_, 1);
lean_inc_ref(v_str_5383_);
lean_dec_ref_known(v_pre_5377_, 2);
v___x_5384_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__0));
v___x_5385_ = lean_string_dec_eq(v_str_5383_, v___x_5384_);
lean_dec_ref(v_str_5383_);
if (v___x_5385_ == 0)
{
lean_object* v___x_5386_; 
lean_dec_ref(v_str_5382_);
lean_dec_ref(v_str_5381_);
lean_dec_ref(v_str_5380_);
lean_dec_ref(v_args_5379_);
v___x_5386_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5386_;
}
else
{
lean_object* v___x_5387_; uint8_t v___x_5388_; 
v___x_5387_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__1));
v___x_5388_ = lean_string_dec_eq(v_str_5382_, v___x_5387_);
lean_dec_ref(v_str_5382_);
if (v___x_5388_ == 0)
{
lean_object* v___x_5389_; 
lean_dec_ref(v_str_5381_);
lean_dec_ref(v_str_5380_);
lean_dec_ref(v_args_5379_);
v___x_5389_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5389_;
}
else
{
lean_object* v___x_5390_; uint8_t v___x_5391_; 
v___x_5390_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__0));
v___x_5391_ = lean_string_dec_eq(v_str_5381_, v___x_5390_);
lean_dec_ref(v_str_5381_);
if (v___x_5391_ == 0)
{
lean_object* v___x_5392_; 
lean_dec_ref(v_str_5380_);
lean_dec_ref(v_args_5379_);
v___x_5392_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5392_;
}
else
{
lean_object* v___x_5393_; uint8_t v___x_5394_; 
v___x_5393_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__1));
v___x_5394_ = lean_string_dec_eq(v_str_5380_, v___x_5393_);
lean_dec_ref(v_str_5380_);
if (v___x_5394_ == 0)
{
lean_object* v___x_5395_; 
lean_dec_ref(v_args_5379_);
v___x_5395_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5395_;
}
else
{
lean_object* v___x_5396_; lean_object* v___x_5397_; uint8_t v___x_5398_; 
v___x_5396_ = lean_array_get_size(v_args_5379_);
v___x_5397_ = lean_unsigned_to_nat(2u);
v___x_5398_ = lean_nat_dec_eq(v___x_5396_, v___x_5397_);
if (v___x_5398_ == 0)
{
lean_object* v___x_5399_; 
lean_dec_ref(v_args_5379_);
v___x_5399_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5399_;
}
else
{
lean_object* v___x_5400_; lean_object* v___x_5401_; 
v___x_5400_ = lean_unsigned_to_nat(0u);
v___x_5401_ = lean_array_fget(v_args_5379_, v___x_5400_);
lean_dec_ref(v_args_5379_);
if (lean_obj_tag(v___x_5401_) == 2)
{
lean_object* v_val_5402_; 
v_val_5402_ = lean_ctor_get(v___x_5401_, 1);
lean_inc_ref(v_val_5402_);
lean_dec_ref_known(v___x_5401_, 2);
return v_val_5402_;
}
else
{
lean_object* v___x_5403_; 
lean_dec(v___x_5401_);
v___x_5403_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5403_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_5404_; 
lean_dec_ref_known(v_pre_5377_, 2);
lean_dec_ref_known(v_pre_5376_, 2);
lean_dec_ref_known(v_pre_5375_, 2);
lean_dec_ref_known(v_kind_5374_, 2);
lean_dec_ref_known(v___x_5373_, 3);
v___x_5404_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5404_;
}
}
else
{
lean_object* v___x_5405_; 
lean_dec_ref_known(v_pre_5376_, 2);
lean_dec(v_pre_5377_);
lean_dec_ref_known(v_pre_5375_, 2);
lean_dec_ref_known(v_kind_5374_, 2);
lean_dec_ref_known(v___x_5373_, 3);
v___x_5405_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5405_;
}
}
else
{
lean_object* v___x_5406_; 
lean_dec(v_pre_5376_);
lean_dec_ref_known(v_pre_5375_, 2);
lean_dec_ref_known(v_kind_5374_, 2);
lean_dec_ref_known(v___x_5373_, 3);
v___x_5406_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5406_;
}
}
else
{
lean_object* v___x_5407_; 
lean_dec(v_pre_5375_);
lean_dec_ref_known(v_kind_5374_, 2);
lean_dec_ref_known(v___x_5373_, 3);
v___x_5407_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5407_;
}
}
else
{
lean_object* v___x_5408_; 
lean_dec_ref_known(v___x_5373_, 3);
lean_dec(v_kind_5374_);
v___x_5408_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5408_;
}
}
else
{
lean_object* v___x_5409_; 
lean_dec(v___x_5373_);
v___x_5409_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5409_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString___boxed(lean_object* v_stx_5410_){
_start:
{
lean_object* v_res_5411_; 
v_res_5411_ = l_Lean_TSyntax_getDocString(v_stx_5410_);
lean_dec(v_stx_5410_);
return v_res_5411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr(uint8_t v_x_5430_, lean_object* v_prec_5431_){
_start:
{
lean_object* v___y_5433_; lean_object* v___y_5440_; lean_object* v___y_5447_; lean_object* v___y_5454_; lean_object* v___y_5461_; lean_object* v___y_5468_; 
switch(v_x_5430_)
{
case 0:
{
lean_object* v___x_5474_; uint8_t v___x_5475_; 
v___x_5474_ = lean_unsigned_to_nat(1024u);
v___x_5475_ = lean_nat_dec_le(v___x_5474_, v_prec_5431_);
if (v___x_5475_ == 0)
{
lean_object* v___x_5476_; 
v___x_5476_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5433_ = v___x_5476_;
goto v___jp_5432_;
}
else
{
lean_object* v___x_5477_; 
v___x_5477_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5433_ = v___x_5477_;
goto v___jp_5432_;
}
}
case 1:
{
lean_object* v___x_5478_; uint8_t v___x_5479_; 
v___x_5478_ = lean_unsigned_to_nat(1024u);
v___x_5479_ = lean_nat_dec_le(v___x_5478_, v_prec_5431_);
if (v___x_5479_ == 0)
{
lean_object* v___x_5480_; 
v___x_5480_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5440_ = v___x_5480_;
goto v___jp_5439_;
}
else
{
lean_object* v___x_5481_; 
v___x_5481_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5440_ = v___x_5481_;
goto v___jp_5439_;
}
}
case 2:
{
lean_object* v___x_5482_; uint8_t v___x_5483_; 
v___x_5482_ = lean_unsigned_to_nat(1024u);
v___x_5483_ = lean_nat_dec_le(v___x_5482_, v_prec_5431_);
if (v___x_5483_ == 0)
{
lean_object* v___x_5484_; 
v___x_5484_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5447_ = v___x_5484_;
goto v___jp_5446_;
}
else
{
lean_object* v___x_5485_; 
v___x_5485_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5447_ = v___x_5485_;
goto v___jp_5446_;
}
}
case 3:
{
lean_object* v___x_5486_; uint8_t v___x_5487_; 
v___x_5486_ = lean_unsigned_to_nat(1024u);
v___x_5487_ = lean_nat_dec_le(v___x_5486_, v_prec_5431_);
if (v___x_5487_ == 0)
{
lean_object* v___x_5488_; 
v___x_5488_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5454_ = v___x_5488_;
goto v___jp_5453_;
}
else
{
lean_object* v___x_5489_; 
v___x_5489_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5454_ = v___x_5489_;
goto v___jp_5453_;
}
}
case 4:
{
lean_object* v___x_5490_; uint8_t v___x_5491_; 
v___x_5490_ = lean_unsigned_to_nat(1024u);
v___x_5491_ = lean_nat_dec_le(v___x_5490_, v_prec_5431_);
if (v___x_5491_ == 0)
{
lean_object* v___x_5492_; 
v___x_5492_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5461_ = v___x_5492_;
goto v___jp_5460_;
}
else
{
lean_object* v___x_5493_; 
v___x_5493_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5461_ = v___x_5493_;
goto v___jp_5460_;
}
}
default: 
{
lean_object* v___x_5494_; uint8_t v___x_5495_; 
v___x_5494_ = lean_unsigned_to_nat(1024u);
v___x_5495_ = lean_nat_dec_le(v___x_5494_, v_prec_5431_);
if (v___x_5495_ == 0)
{
lean_object* v___x_5496_; 
v___x_5496_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5468_ = v___x_5496_;
goto v___jp_5467_;
}
else
{
lean_object* v___x_5497_; 
v___x_5497_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5468_ = v___x_5497_;
goto v___jp_5467_;
}
}
}
v___jp_5432_:
{
lean_object* v___x_5434_; lean_object* v___x_5435_; uint8_t v___x_5436_; lean_object* v___x_5437_; lean_object* v___x_5438_; 
v___x_5434_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__1));
lean_inc(v___y_5433_);
v___x_5435_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5435_, 0, v___y_5433_);
lean_ctor_set(v___x_5435_, 1, v___x_5434_);
v___x_5436_ = 0;
v___x_5437_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5437_, 0, v___x_5435_);
lean_ctor_set_uint8(v___x_5437_, sizeof(void*)*1, v___x_5436_);
v___x_5438_ = l_Repr_addAppParen(v___x_5437_, v_prec_5431_);
return v___x_5438_;
}
v___jp_5439_:
{
lean_object* v___x_5441_; lean_object* v___x_5442_; uint8_t v___x_5443_; lean_object* v___x_5444_; lean_object* v___x_5445_; 
v___x_5441_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__3));
lean_inc(v___y_5440_);
v___x_5442_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5442_, 0, v___y_5440_);
lean_ctor_set(v___x_5442_, 1, v___x_5441_);
v___x_5443_ = 0;
v___x_5444_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5444_, 0, v___x_5442_);
lean_ctor_set_uint8(v___x_5444_, sizeof(void*)*1, v___x_5443_);
v___x_5445_ = l_Repr_addAppParen(v___x_5444_, v_prec_5431_);
return v___x_5445_;
}
v___jp_5446_:
{
lean_object* v___x_5448_; lean_object* v___x_5449_; uint8_t v___x_5450_; lean_object* v___x_5451_; lean_object* v___x_5452_; 
v___x_5448_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__5));
lean_inc(v___y_5447_);
v___x_5449_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5449_, 0, v___y_5447_);
lean_ctor_set(v___x_5449_, 1, v___x_5448_);
v___x_5450_ = 0;
v___x_5451_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5451_, 0, v___x_5449_);
lean_ctor_set_uint8(v___x_5451_, sizeof(void*)*1, v___x_5450_);
v___x_5452_ = l_Repr_addAppParen(v___x_5451_, v_prec_5431_);
return v___x_5452_;
}
v___jp_5453_:
{
lean_object* v___x_5455_; lean_object* v___x_5456_; uint8_t v___x_5457_; lean_object* v___x_5458_; lean_object* v___x_5459_; 
v___x_5455_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__7));
lean_inc(v___y_5454_);
v___x_5456_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5456_, 0, v___y_5454_);
lean_ctor_set(v___x_5456_, 1, v___x_5455_);
v___x_5457_ = 0;
v___x_5458_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5458_, 0, v___x_5456_);
lean_ctor_set_uint8(v___x_5458_, sizeof(void*)*1, v___x_5457_);
v___x_5459_ = l_Repr_addAppParen(v___x_5458_, v_prec_5431_);
return v___x_5459_;
}
v___jp_5460_:
{
lean_object* v___x_5462_; lean_object* v___x_5463_; uint8_t v___x_5464_; lean_object* v___x_5465_; lean_object* v___x_5466_; 
v___x_5462_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__9));
lean_inc(v___y_5461_);
v___x_5463_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5463_, 0, v___y_5461_);
lean_ctor_set(v___x_5463_, 1, v___x_5462_);
v___x_5464_ = 0;
v___x_5465_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5465_, 0, v___x_5463_);
lean_ctor_set_uint8(v___x_5465_, sizeof(void*)*1, v___x_5464_);
v___x_5466_ = l_Repr_addAppParen(v___x_5465_, v_prec_5431_);
return v___x_5466_;
}
v___jp_5467_:
{
lean_object* v___x_5469_; lean_object* v___x_5470_; uint8_t v___x_5471_; lean_object* v___x_5472_; lean_object* v___x_5473_; 
v___x_5469_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__11));
lean_inc(v___y_5468_);
v___x_5470_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5470_, 0, v___y_5468_);
lean_ctor_set(v___x_5470_, 1, v___x_5469_);
v___x_5471_ = 0;
v___x_5472_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5472_, 0, v___x_5470_);
lean_ctor_set_uint8(v___x_5472_, sizeof(void*)*1, v___x_5471_);
v___x_5473_ = l_Repr_addAppParen(v___x_5472_, v_prec_5431_);
return v___x_5473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr___boxed(lean_object* v_x_5498_, lean_object* v_prec_5499_){
_start:
{
uint8_t v_x_329__boxed_5500_; lean_object* v_res_5501_; 
v_x_329__boxed_5500_ = lean_unbox(v_x_5498_);
v_res_5501_ = l_Lean_Meta_instReprTransparencyMode_repr(v_x_329__boxed_5500_, v_prec_5499_);
lean_dec(v_prec_5499_);
return v_res_5501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr(uint8_t v_x_5513_, lean_object* v_prec_5514_){
_start:
{
lean_object* v___y_5516_; lean_object* v___y_5523_; lean_object* v___y_5530_; 
switch(v_x_5513_)
{
case 0:
{
lean_object* v___x_5536_; uint8_t v___x_5537_; 
v___x_5536_ = lean_unsigned_to_nat(1024u);
v___x_5537_ = lean_nat_dec_le(v___x_5536_, v_prec_5514_);
if (v___x_5537_ == 0)
{
lean_object* v___x_5538_; 
v___x_5538_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5516_ = v___x_5538_;
goto v___jp_5515_;
}
else
{
lean_object* v___x_5539_; 
v___x_5539_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5516_ = v___x_5539_;
goto v___jp_5515_;
}
}
case 1:
{
lean_object* v___x_5540_; uint8_t v___x_5541_; 
v___x_5540_ = lean_unsigned_to_nat(1024u);
v___x_5541_ = lean_nat_dec_le(v___x_5540_, v_prec_5514_);
if (v___x_5541_ == 0)
{
lean_object* v___x_5542_; 
v___x_5542_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5523_ = v___x_5542_;
goto v___jp_5522_;
}
else
{
lean_object* v___x_5543_; 
v___x_5543_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5523_ = v___x_5543_;
goto v___jp_5522_;
}
}
default: 
{
lean_object* v___x_5544_; uint8_t v___x_5545_; 
v___x_5544_ = lean_unsigned_to_nat(1024u);
v___x_5545_ = lean_nat_dec_le(v___x_5544_, v_prec_5514_);
if (v___x_5545_ == 0)
{
lean_object* v___x_5546_; 
v___x_5546_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5530_ = v___x_5546_;
goto v___jp_5529_;
}
else
{
lean_object* v___x_5547_; 
v___x_5547_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5530_ = v___x_5547_;
goto v___jp_5529_;
}
}
}
v___jp_5515_:
{
lean_object* v___x_5517_; lean_object* v___x_5518_; uint8_t v___x_5519_; lean_object* v___x_5520_; lean_object* v___x_5521_; 
v___x_5517_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__1));
lean_inc(v___y_5516_);
v___x_5518_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5518_, 0, v___y_5516_);
lean_ctor_set(v___x_5518_, 1, v___x_5517_);
v___x_5519_ = 0;
v___x_5520_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5520_, 0, v___x_5518_);
lean_ctor_set_uint8(v___x_5520_, sizeof(void*)*1, v___x_5519_);
v___x_5521_ = l_Repr_addAppParen(v___x_5520_, v_prec_5514_);
return v___x_5521_;
}
v___jp_5522_:
{
lean_object* v___x_5524_; lean_object* v___x_5525_; uint8_t v___x_5526_; lean_object* v___x_5527_; lean_object* v___x_5528_; 
v___x_5524_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__3));
lean_inc(v___y_5523_);
v___x_5525_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5525_, 0, v___y_5523_);
lean_ctor_set(v___x_5525_, 1, v___x_5524_);
v___x_5526_ = 0;
v___x_5527_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5527_, 0, v___x_5525_);
lean_ctor_set_uint8(v___x_5527_, sizeof(void*)*1, v___x_5526_);
v___x_5528_ = l_Repr_addAppParen(v___x_5527_, v_prec_5514_);
return v___x_5528_;
}
v___jp_5529_:
{
lean_object* v___x_5531_; lean_object* v___x_5532_; uint8_t v___x_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; 
v___x_5531_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__5));
lean_inc(v___y_5530_);
v___x_5532_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5532_, 0, v___y_5530_);
lean_ctor_set(v___x_5532_, 1, v___x_5531_);
v___x_5533_ = 0;
v___x_5534_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5534_, 0, v___x_5532_);
lean_ctor_set_uint8(v___x_5534_, sizeof(void*)*1, v___x_5533_);
v___x_5535_ = l_Repr_addAppParen(v___x_5534_, v_prec_5514_);
return v___x_5535_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr___boxed(lean_object* v_x_5548_, lean_object* v_prec_5549_){
_start:
{
uint8_t v_x_167__boxed_5550_; lean_object* v_res_5551_; 
v_x_167__boxed_5550_ = lean_unbox(v_x_5548_);
v_res_5551_ = l_Lean_Meta_instReprEtaStructMode_repr(v_x_167__boxed_5550_, v_prec_5549_);
lean_dec(v_prec_5549_);
return v_res_5551_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_5563_; lean_object* v___x_5564_; 
v___x_5563_ = lean_unsigned_to_nat(8u);
v___x_5564_ = lean_nat_to_int(v___x_5563_);
return v___x_5564_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_5574_; lean_object* v___x_5575_; 
v___x_5574_ = lean_unsigned_to_nat(13u);
v___x_5575_ = lean_nat_to_int(v___x_5574_);
return v___x_5575_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_5585_; lean_object* v___x_5586_; 
v___x_5585_ = lean_unsigned_to_nat(10u);
v___x_5586_ = lean_nat_to_int(v___x_5585_);
return v___x_5586_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21(void){
_start:
{
lean_object* v___x_5590_; lean_object* v___x_5591_; 
v___x_5590_ = lean_unsigned_to_nat(14u);
v___x_5591_ = lean_nat_to_int(v___x_5590_);
return v___x_5591_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24(void){
_start:
{
lean_object* v___x_5595_; lean_object* v___x_5596_; 
v___x_5595_ = lean_unsigned_to_nat(19u);
v___x_5596_ = lean_nat_to_int(v___x_5595_);
return v___x_5596_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27(void){
_start:
{
lean_object* v___x_5600_; lean_object* v___x_5601_; 
v___x_5600_ = lean_unsigned_to_nat(20u);
v___x_5601_ = lean_nat_to_int(v___x_5600_);
return v___x_5601_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32(void){
_start:
{
lean_object* v___x_5608_; lean_object* v___x_5609_; 
v___x_5608_ = lean_unsigned_to_nat(9u);
v___x_5609_ = lean_nat_to_int(v___x_5608_);
return v___x_5609_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37(void){
_start:
{
lean_object* v___x_5616_; lean_object* v___x_5617_; 
v___x_5616_ = lean_unsigned_to_nat(12u);
v___x_5617_ = lean_nat_to_int(v___x_5616_);
return v___x_5617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg(lean_object* v_x_5624_){
_start:
{
uint8_t v_zeta_5625_; uint8_t v_beta_5626_; uint8_t v_eta_5627_; uint8_t v_etaStruct_5628_; uint8_t v_iota_5629_; uint8_t v_proj_5630_; uint8_t v_decide_5631_; uint8_t v_autoUnfold_5632_; uint8_t v_failIfUnchanged_5633_; uint8_t v_unfoldPartialApp_5634_; uint8_t v_zetaDelta_5635_; uint8_t v_index_5636_; uint8_t v_zetaUnused_5637_; uint8_t v_zetaHave_5638_; uint8_t v_locals_5639_; uint8_t v_instances_5640_; lean_object* v___x_5641_; lean_object* v___x_5642_; lean_object* v___x_5643_; lean_object* v___x_5644_; lean_object* v___x_5645_; lean_object* v___x_5646_; uint8_t v___x_5647_; lean_object* v___x_5648_; lean_object* v___x_5649_; lean_object* v___x_5650_; lean_object* v___x_5651_; lean_object* v___x_5652_; lean_object* v___x_5653_; lean_object* v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5657_; lean_object* v___x_5658_; lean_object* v___x_5659_; lean_object* v___x_5660_; lean_object* v___x_5661_; lean_object* v___x_5662_; lean_object* v___x_5663_; lean_object* v___x_5664_; lean_object* v___x_5665_; lean_object* v___x_5666_; lean_object* v___x_5667_; lean_object* v___x_5668_; lean_object* v___x_5669_; lean_object* v___x_5670_; lean_object* v___x_5671_; lean_object* v___x_5672_; lean_object* v___x_5673_; lean_object* v___x_5674_; lean_object* v___x_5675_; lean_object* v___x_5676_; lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; lean_object* v___x_5682_; lean_object* v___x_5683_; lean_object* v___x_5684_; lean_object* v___x_5685_; lean_object* v___x_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; lean_object* v___x_5690_; lean_object* v___x_5691_; lean_object* v___x_5692_; lean_object* v___x_5693_; lean_object* v___x_5694_; lean_object* v___x_5695_; lean_object* v___x_5696_; lean_object* v___x_5697_; lean_object* v___x_5698_; lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; lean_object* v___x_5718_; lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5721_; lean_object* v___x_5722_; lean_object* v___x_5723_; lean_object* v___x_5724_; lean_object* v___x_5725_; lean_object* v___x_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; lean_object* v___x_5731_; lean_object* v___x_5732_; lean_object* v___x_5733_; lean_object* v___x_5734_; lean_object* v___x_5735_; lean_object* v___x_5736_; lean_object* v___x_5737_; lean_object* v___x_5738_; lean_object* v___x_5739_; lean_object* v___x_5740_; lean_object* v___x_5741_; lean_object* v___x_5742_; lean_object* v___x_5743_; lean_object* v___x_5744_; lean_object* v___x_5745_; lean_object* v___x_5746_; lean_object* v___x_5747_; lean_object* v___x_5748_; lean_object* v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5760_; lean_object* v___x_5761_; lean_object* v___x_5762_; lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; lean_object* v___x_5768_; lean_object* v___x_5769_; lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; lean_object* v___x_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; 
v_zeta_5625_ = lean_ctor_get_uint8(v_x_5624_, 0);
v_beta_5626_ = lean_ctor_get_uint8(v_x_5624_, 1);
v_eta_5627_ = lean_ctor_get_uint8(v_x_5624_, 2);
v_etaStruct_5628_ = lean_ctor_get_uint8(v_x_5624_, 3);
v_iota_5629_ = lean_ctor_get_uint8(v_x_5624_, 4);
v_proj_5630_ = lean_ctor_get_uint8(v_x_5624_, 5);
v_decide_5631_ = lean_ctor_get_uint8(v_x_5624_, 6);
v_autoUnfold_5632_ = lean_ctor_get_uint8(v_x_5624_, 7);
v_failIfUnchanged_5633_ = lean_ctor_get_uint8(v_x_5624_, 8);
v_unfoldPartialApp_5634_ = lean_ctor_get_uint8(v_x_5624_, 9);
v_zetaDelta_5635_ = lean_ctor_get_uint8(v_x_5624_, 10);
v_index_5636_ = lean_ctor_get_uint8(v_x_5624_, 11);
v_zetaUnused_5637_ = lean_ctor_get_uint8(v_x_5624_, 12);
v_zetaHave_5638_ = lean_ctor_get_uint8(v_x_5624_, 13);
v_locals_5639_ = lean_ctor_get_uint8(v_x_5624_, 14);
v_instances_5640_ = lean_ctor_get_uint8(v_x_5624_, 15);
v___x_5641_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5));
v___x_5642_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__3));
v___x_5643_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__4, &l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4);
v___x_5644_ = lean_unsigned_to_nat(0u);
v___x_5645_ = l_Bool_repr___redArg(v_zeta_5625_);
v___x_5646_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5646_, 0, v___x_5643_);
lean_ctor_set(v___x_5646_, 1, v___x_5645_);
v___x_5647_ = 0;
v___x_5648_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5648_, 0, v___x_5646_);
lean_ctor_set_uint8(v___x_5648_, sizeof(void*)*1, v___x_5647_);
v___x_5649_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5649_, 0, v___x_5642_);
lean_ctor_set(v___x_5649_, 1, v___x_5648_);
v___x_5650_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4));
v___x_5651_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5651_, 0, v___x_5649_);
lean_ctor_set(v___x_5651_, 1, v___x_5650_);
v___x_5652_ = lean_box(1);
v___x_5653_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5653_, 0, v___x_5651_);
lean_ctor_set(v___x_5653_, 1, v___x_5652_);
v___x_5654_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__6));
v___x_5655_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5655_, 0, v___x_5653_);
lean_ctor_set(v___x_5655_, 1, v___x_5654_);
v___x_5656_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5656_, 0, v___x_5655_);
lean_ctor_set(v___x_5656_, 1, v___x_5641_);
v___x_5657_ = l_Bool_repr___redArg(v_beta_5626_);
v___x_5658_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5658_, 0, v___x_5643_);
lean_ctor_set(v___x_5658_, 1, v___x_5657_);
v___x_5659_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5659_, 0, v___x_5658_);
lean_ctor_set_uint8(v___x_5659_, sizeof(void*)*1, v___x_5647_);
v___x_5660_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5660_, 0, v___x_5656_);
lean_ctor_set(v___x_5660_, 1, v___x_5659_);
v___x_5661_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5661_, 0, v___x_5660_);
lean_ctor_set(v___x_5661_, 1, v___x_5650_);
v___x_5662_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5662_, 0, v___x_5661_);
lean_ctor_set(v___x_5662_, 1, v___x_5652_);
v___x_5663_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__8));
v___x_5664_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5664_, 0, v___x_5662_);
lean_ctor_set(v___x_5664_, 1, v___x_5663_);
v___x_5665_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5665_, 0, v___x_5664_);
lean_ctor_set(v___x_5665_, 1, v___x_5641_);
v___x_5666_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_5667_ = l_Bool_repr___redArg(v_eta_5627_);
v___x_5668_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5668_, 0, v___x_5666_);
lean_ctor_set(v___x_5668_, 1, v___x_5667_);
v___x_5669_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5669_, 0, v___x_5668_);
lean_ctor_set_uint8(v___x_5669_, sizeof(void*)*1, v___x_5647_);
v___x_5670_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5670_, 0, v___x_5665_);
lean_ctor_set(v___x_5670_, 1, v___x_5669_);
v___x_5671_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5671_, 0, v___x_5670_);
lean_ctor_set(v___x_5671_, 1, v___x_5650_);
v___x_5672_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5672_, 0, v___x_5671_);
lean_ctor_set(v___x_5672_, 1, v___x_5652_);
v___x_5673_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__10));
v___x_5674_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5674_, 0, v___x_5672_);
lean_ctor_set(v___x_5674_, 1, v___x_5673_);
v___x_5675_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5675_, 0, v___x_5674_);
lean_ctor_set(v___x_5675_, 1, v___x_5641_);
v___x_5676_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11);
v___x_5677_ = l_Lean_Meta_instReprEtaStructMode_repr(v_etaStruct_5628_, v___x_5644_);
v___x_5678_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5678_, 0, v___x_5676_);
lean_ctor_set(v___x_5678_, 1, v___x_5677_);
v___x_5679_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5679_, 0, v___x_5678_);
lean_ctor_set_uint8(v___x_5679_, sizeof(void*)*1, v___x_5647_);
v___x_5680_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5680_, 0, v___x_5675_);
lean_ctor_set(v___x_5680_, 1, v___x_5679_);
v___x_5681_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5681_, 0, v___x_5680_);
lean_ctor_set(v___x_5681_, 1, v___x_5650_);
v___x_5682_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5682_, 0, v___x_5681_);
lean_ctor_set(v___x_5682_, 1, v___x_5652_);
v___x_5683_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__13));
v___x_5684_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5684_, 0, v___x_5682_);
lean_ctor_set(v___x_5684_, 1, v___x_5683_);
v___x_5685_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5685_, 0, v___x_5684_);
lean_ctor_set(v___x_5685_, 1, v___x_5641_);
v___x_5686_ = l_Bool_repr___redArg(v_iota_5629_);
v___x_5687_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5687_, 0, v___x_5643_);
lean_ctor_set(v___x_5687_, 1, v___x_5686_);
v___x_5688_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5688_, 0, v___x_5687_);
lean_ctor_set_uint8(v___x_5688_, sizeof(void*)*1, v___x_5647_);
v___x_5689_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5689_, 0, v___x_5685_);
lean_ctor_set(v___x_5689_, 1, v___x_5688_);
v___x_5690_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5690_, 0, v___x_5689_);
lean_ctor_set(v___x_5690_, 1, v___x_5650_);
v___x_5691_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5691_, 0, v___x_5690_);
lean_ctor_set(v___x_5691_, 1, v___x_5652_);
v___x_5692_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__15));
v___x_5693_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5693_, 0, v___x_5691_);
lean_ctor_set(v___x_5693_, 1, v___x_5692_);
v___x_5694_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5694_, 0, v___x_5693_);
lean_ctor_set(v___x_5694_, 1, v___x_5641_);
v___x_5695_ = l_Bool_repr___redArg(v_proj_5630_);
v___x_5696_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5696_, 0, v___x_5643_);
lean_ctor_set(v___x_5696_, 1, v___x_5695_);
v___x_5697_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5697_, 0, v___x_5696_);
lean_ctor_set_uint8(v___x_5697_, sizeof(void*)*1, v___x_5647_);
v___x_5698_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5698_, 0, v___x_5694_);
lean_ctor_set(v___x_5698_, 1, v___x_5697_);
v___x_5699_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5699_, 0, v___x_5698_);
lean_ctor_set(v___x_5699_, 1, v___x_5650_);
v___x_5700_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5700_, 0, v___x_5699_);
lean_ctor_set(v___x_5700_, 1, v___x_5652_);
v___x_5701_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__17));
v___x_5702_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5702_, 0, v___x_5700_);
lean_ctor_set(v___x_5702_, 1, v___x_5701_);
v___x_5703_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5703_, 0, v___x_5702_);
lean_ctor_set(v___x_5703_, 1, v___x_5641_);
v___x_5704_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__18, &l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18);
v___x_5705_ = l_Bool_repr___redArg(v_decide_5631_);
v___x_5706_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5706_, 0, v___x_5704_);
lean_ctor_set(v___x_5706_, 1, v___x_5705_);
v___x_5707_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5707_, 0, v___x_5706_);
lean_ctor_set_uint8(v___x_5707_, sizeof(void*)*1, v___x_5647_);
v___x_5708_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5708_, 0, v___x_5703_);
lean_ctor_set(v___x_5708_, 1, v___x_5707_);
v___x_5709_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5709_, 0, v___x_5708_);
lean_ctor_set(v___x_5709_, 1, v___x_5650_);
v___x_5710_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5710_, 0, v___x_5709_);
lean_ctor_set(v___x_5710_, 1, v___x_5652_);
v___x_5711_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__20));
v___x_5712_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5712_, 0, v___x_5710_);
lean_ctor_set(v___x_5712_, 1, v___x_5711_);
v___x_5713_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5713_, 0, v___x_5712_);
lean_ctor_set(v___x_5713_, 1, v___x_5641_);
v___x_5714_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__21, &l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21);
v___x_5715_ = l_Bool_repr___redArg(v_autoUnfold_5632_);
v___x_5716_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5716_, 0, v___x_5714_);
lean_ctor_set(v___x_5716_, 1, v___x_5715_);
v___x_5717_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5717_, 0, v___x_5716_);
lean_ctor_set_uint8(v___x_5717_, sizeof(void*)*1, v___x_5647_);
v___x_5718_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5718_, 0, v___x_5713_);
lean_ctor_set(v___x_5718_, 1, v___x_5717_);
v___x_5719_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5719_, 0, v___x_5718_);
lean_ctor_set(v___x_5719_, 1, v___x_5650_);
v___x_5720_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5720_, 0, v___x_5719_);
lean_ctor_set(v___x_5720_, 1, v___x_5652_);
v___x_5721_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__23));
v___x_5722_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5722_, 0, v___x_5720_);
lean_ctor_set(v___x_5722_, 1, v___x_5721_);
v___x_5723_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5723_, 0, v___x_5722_);
lean_ctor_set(v___x_5723_, 1, v___x_5641_);
v___x_5724_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__24, &l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24);
v___x_5725_ = l_Bool_repr___redArg(v_failIfUnchanged_5633_);
v___x_5726_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5726_, 0, v___x_5724_);
lean_ctor_set(v___x_5726_, 1, v___x_5725_);
v___x_5727_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5727_, 0, v___x_5726_);
lean_ctor_set_uint8(v___x_5727_, sizeof(void*)*1, v___x_5647_);
v___x_5728_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5728_, 0, v___x_5723_);
lean_ctor_set(v___x_5728_, 1, v___x_5727_);
v___x_5729_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5729_, 0, v___x_5728_);
lean_ctor_set(v___x_5729_, 1, v___x_5650_);
v___x_5730_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5730_, 0, v___x_5729_);
lean_ctor_set(v___x_5730_, 1, v___x_5652_);
v___x_5731_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__26));
v___x_5732_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5732_, 0, v___x_5730_);
lean_ctor_set(v___x_5732_, 1, v___x_5731_);
v___x_5733_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5733_, 0, v___x_5732_);
lean_ctor_set(v___x_5733_, 1, v___x_5641_);
v___x_5734_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__27, &l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27);
v___x_5735_ = l_Bool_repr___redArg(v_unfoldPartialApp_5634_);
v___x_5736_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5736_, 0, v___x_5734_);
lean_ctor_set(v___x_5736_, 1, v___x_5735_);
v___x_5737_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5737_, 0, v___x_5736_);
lean_ctor_set_uint8(v___x_5737_, sizeof(void*)*1, v___x_5647_);
v___x_5738_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5738_, 0, v___x_5733_);
lean_ctor_set(v___x_5738_, 1, v___x_5737_);
v___x_5739_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5739_, 0, v___x_5738_);
lean_ctor_set(v___x_5739_, 1, v___x_5650_);
v___x_5740_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5740_, 0, v___x_5739_);
lean_ctor_set(v___x_5740_, 1, v___x_5652_);
v___x_5741_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__29));
v___x_5742_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5742_, 0, v___x_5740_);
lean_ctor_set(v___x_5742_, 1, v___x_5741_);
v___x_5743_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5743_, 0, v___x_5742_);
lean_ctor_set(v___x_5743_, 1, v___x_5641_);
v___x_5744_ = l_Bool_repr___redArg(v_zetaDelta_5635_);
v___x_5745_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5745_, 0, v___x_5676_);
lean_ctor_set(v___x_5745_, 1, v___x_5744_);
v___x_5746_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5746_, 0, v___x_5745_);
lean_ctor_set_uint8(v___x_5746_, sizeof(void*)*1, v___x_5647_);
v___x_5747_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5747_, 0, v___x_5743_);
lean_ctor_set(v___x_5747_, 1, v___x_5746_);
v___x_5748_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5748_, 0, v___x_5747_);
lean_ctor_set(v___x_5748_, 1, v___x_5650_);
v___x_5749_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5749_, 0, v___x_5748_);
lean_ctor_set(v___x_5749_, 1, v___x_5652_);
v___x_5750_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__31));
v___x_5751_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5751_, 0, v___x_5749_);
lean_ctor_set(v___x_5751_, 1, v___x_5750_);
v___x_5752_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5752_, 0, v___x_5751_);
lean_ctor_set(v___x_5752_, 1, v___x_5641_);
v___x_5753_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__32, &l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32);
v___x_5754_ = l_Bool_repr___redArg(v_index_5636_);
v___x_5755_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5755_, 0, v___x_5753_);
lean_ctor_set(v___x_5755_, 1, v___x_5754_);
v___x_5756_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5756_, 0, v___x_5755_);
lean_ctor_set_uint8(v___x_5756_, sizeof(void*)*1, v___x_5647_);
v___x_5757_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5757_, 0, v___x_5752_);
lean_ctor_set(v___x_5757_, 1, v___x_5756_);
v___x_5758_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5758_, 0, v___x_5757_);
lean_ctor_set(v___x_5758_, 1, v___x_5650_);
v___x_5759_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5759_, 0, v___x_5758_);
lean_ctor_set(v___x_5759_, 1, v___x_5652_);
v___x_5760_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__34));
v___x_5761_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5761_, 0, v___x_5759_);
lean_ctor_set(v___x_5761_, 1, v___x_5760_);
v___x_5762_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5762_, 0, v___x_5761_);
lean_ctor_set(v___x_5762_, 1, v___x_5641_);
v___x_5763_ = l_Bool_repr___redArg(v_zetaUnused_5637_);
v___x_5764_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5764_, 0, v___x_5714_);
lean_ctor_set(v___x_5764_, 1, v___x_5763_);
v___x_5765_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5765_, 0, v___x_5764_);
lean_ctor_set_uint8(v___x_5765_, sizeof(void*)*1, v___x_5647_);
v___x_5766_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5766_, 0, v___x_5762_);
lean_ctor_set(v___x_5766_, 1, v___x_5765_);
v___x_5767_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5767_, 0, v___x_5766_);
lean_ctor_set(v___x_5767_, 1, v___x_5650_);
v___x_5768_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5768_, 0, v___x_5767_);
lean_ctor_set(v___x_5768_, 1, v___x_5652_);
v___x_5769_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__36));
v___x_5770_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5770_, 0, v___x_5768_);
lean_ctor_set(v___x_5770_, 1, v___x_5769_);
v___x_5771_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5771_, 0, v___x_5770_);
lean_ctor_set(v___x_5771_, 1, v___x_5641_);
v___x_5772_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__37, &l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37);
v___x_5773_ = l_Bool_repr___redArg(v_zetaHave_5638_);
v___x_5774_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5774_, 0, v___x_5772_);
lean_ctor_set(v___x_5774_, 1, v___x_5773_);
v___x_5775_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5775_, 0, v___x_5774_);
lean_ctor_set_uint8(v___x_5775_, sizeof(void*)*1, v___x_5647_);
v___x_5776_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5776_, 0, v___x_5771_);
lean_ctor_set(v___x_5776_, 1, v___x_5775_);
v___x_5777_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5777_, 0, v___x_5776_);
lean_ctor_set(v___x_5777_, 1, v___x_5650_);
v___x_5778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5778_, 0, v___x_5777_);
lean_ctor_set(v___x_5778_, 1, v___x_5652_);
v___x_5779_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__39));
v___x_5780_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5780_, 0, v___x_5778_);
lean_ctor_set(v___x_5780_, 1, v___x_5779_);
v___x_5781_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5781_, 0, v___x_5780_);
lean_ctor_set(v___x_5781_, 1, v___x_5641_);
v___x_5782_ = l_Bool_repr___redArg(v_locals_5639_);
v___x_5783_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5783_, 0, v___x_5704_);
lean_ctor_set(v___x_5783_, 1, v___x_5782_);
v___x_5784_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5784_, 0, v___x_5783_);
lean_ctor_set_uint8(v___x_5784_, sizeof(void*)*1, v___x_5647_);
v___x_5785_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5785_, 0, v___x_5781_);
lean_ctor_set(v___x_5785_, 1, v___x_5784_);
v___x_5786_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5786_, 0, v___x_5785_);
lean_ctor_set(v___x_5786_, 1, v___x_5650_);
v___x_5787_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5787_, 0, v___x_5786_);
lean_ctor_set(v___x_5787_, 1, v___x_5652_);
v___x_5788_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__41));
v___x_5789_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5789_, 0, v___x_5787_);
lean_ctor_set(v___x_5789_, 1, v___x_5788_);
v___x_5790_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5790_, 0, v___x_5789_);
lean_ctor_set(v___x_5790_, 1, v___x_5641_);
v___x_5791_ = l_Bool_repr___redArg(v_instances_5640_);
v___x_5792_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5792_, 0, v___x_5676_);
lean_ctor_set(v___x_5792_, 1, v___x_5791_);
v___x_5793_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5793_, 0, v___x_5792_);
lean_ctor_set_uint8(v___x_5793_, sizeof(void*)*1, v___x_5647_);
v___x_5794_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5794_, 0, v___x_5790_);
lean_ctor_set(v___x_5794_, 1, v___x_5793_);
v___x_5795_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_5796_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_5797_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5797_, 0, v___x_5796_);
lean_ctor_set(v___x_5797_, 1, v___x_5794_);
v___x_5798_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_5799_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5799_, 0, v___x_5797_);
lean_ctor_set(v___x_5799_, 1, v___x_5798_);
v___x_5800_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5800_, 0, v___x_5795_);
lean_ctor_set(v___x_5800_, 1, v___x_5799_);
v___x_5801_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5801_, 0, v___x_5800_);
lean_ctor_set_uint8(v___x_5801_, sizeof(void*)*1, v___x_5647_);
return v___x_5801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg___boxed(lean_object* v_x_5802_){
_start:
{
lean_object* v_res_5803_; 
v_res_5803_ = l_Lean_Meta_instReprConfig_repr___redArg(v_x_5802_);
lean_dec_ref(v_x_5802_);
return v_res_5803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr(lean_object* v_x_5804_, lean_object* v_prec_5805_){
_start:
{
lean_object* v___x_5806_; 
v___x_5806_ = l_Lean_Meta_instReprConfig_repr___redArg(v_x_5804_);
return v___x_5806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___boxed(lean_object* v_x_5807_, lean_object* v_prec_5808_){
_start:
{
lean_object* v_res_5809_; 
v_res_5809_ = l_Lean_Meta_instReprConfig_repr(v_x_5807_, v_prec_5808_);
lean_dec(v_prec_5808_);
lean_dec_ref(v_x_5807_);
return v_res_5809_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(lean_object* v_x_5817_, lean_object* v_x_5818_){
_start:
{
if (lean_obj_tag(v_x_5817_) == 0)
{
lean_object* v___x_5819_; 
v___x_5819_ = ((lean_object*)(l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__0));
return v___x_5819_;
}
else
{
lean_object* v_val_5820_; lean_object* v___x_5822_; uint8_t v_isShared_5823_; uint8_t v_isSharedCheck_5831_; 
v_val_5820_ = lean_ctor_get(v_x_5817_, 0);
v_isSharedCheck_5831_ = !lean_is_exclusive(v_x_5817_);
if (v_isSharedCheck_5831_ == 0)
{
v___x_5822_ = v_x_5817_;
v_isShared_5823_ = v_isSharedCheck_5831_;
goto v_resetjp_5821_;
}
else
{
lean_inc(v_val_5820_);
lean_dec(v_x_5817_);
v___x_5822_ = lean_box(0);
v_isShared_5823_ = v_isSharedCheck_5831_;
goto v_resetjp_5821_;
}
v_resetjp_5821_:
{
lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5827_; 
v___x_5824_ = ((lean_object*)(l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__2));
v___x_5825_ = l_Nat_reprFast(v_val_5820_);
lean_dec(v_val_5820_);
if (v_isShared_5823_ == 0)
{
lean_ctor_set_tag(v___x_5822_, 3);
lean_ctor_set(v___x_5822_, 0, v___x_5825_);
v___x_5827_ = v___x_5822_;
goto v_reusejp_5826_;
}
else
{
lean_object* v_reuseFailAlloc_5830_; 
v_reuseFailAlloc_5830_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5830_, 0, v___x_5825_);
v___x_5827_ = v_reuseFailAlloc_5830_;
goto v_reusejp_5826_;
}
v_reusejp_5826_:
{
lean_object* v___x_5828_; lean_object* v___x_5829_; 
v___x_5828_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5828_, 0, v___x_5824_);
lean_ctor_set(v___x_5828_, 1, v___x_5827_);
v___x_5829_ = l_Repr_addAppParen(v___x_5828_, v_x_5818_);
return v___x_5829_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___boxed(lean_object* v_x_5832_, lean_object* v_x_5833_){
_start:
{
lean_object* v_res_5834_; 
v_res_5834_ = l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(v_x_5832_, v_x_5833_);
lean_dec(v_x_5833_);
return v_res_5834_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6(void){
_start:
{
lean_object* v___x_5847_; lean_object* v___x_5848_; 
v___x_5847_ = lean_unsigned_to_nat(21u);
v___x_5848_ = lean_nat_to_int(v___x_5847_);
return v___x_5848_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_5855_; lean_object* v___x_5856_; 
v___x_5855_ = lean_unsigned_to_nat(11u);
v___x_5856_ = lean_nat_to_int(v___x_5855_);
return v___x_5856_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22(void){
_start:
{
lean_object* v___x_5872_; lean_object* v___x_5873_; 
v___x_5872_ = lean_unsigned_to_nat(23u);
v___x_5873_ = lean_nat_to_int(v___x_5872_);
return v___x_5873_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25(void){
_start:
{
lean_object* v___x_5877_; lean_object* v___x_5878_; 
v___x_5877_ = lean_unsigned_to_nat(16u);
v___x_5878_ = lean_nat_to_int(v___x_5877_);
return v___x_5878_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30(void){
_start:
{
lean_object* v___x_5885_; lean_object* v___x_5886_; 
v___x_5885_ = lean_unsigned_to_nat(15u);
v___x_5886_ = lean_nat_to_int(v___x_5885_);
return v___x_5886_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35(void){
_start:
{
lean_object* v___x_5893_; lean_object* v___x_5894_; 
v___x_5893_ = lean_unsigned_to_nat(17u);
v___x_5894_ = lean_nat_to_int(v___x_5893_);
return v___x_5894_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40(void){
_start:
{
lean_object* v___x_5901_; lean_object* v___x_5902_; 
v___x_5901_ = lean_unsigned_to_nat(18u);
v___x_5902_ = lean_nat_to_int(v___x_5901_);
return v___x_5902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg(lean_object* v_x_5903_){
_start:
{
lean_object* v_maxSteps_5904_; lean_object* v_maxDischargeDepth_5905_; uint8_t v_contextual_5906_; uint8_t v_memoize_5907_; uint8_t v_singlePass_5908_; uint8_t v_zeta_5909_; uint8_t v_beta_5910_; uint8_t v_eta_5911_; uint8_t v_etaStruct_5912_; uint8_t v_iota_5913_; uint8_t v_proj_5914_; uint8_t v_decide_5915_; uint8_t v_arith_5916_; uint8_t v_autoUnfold_5917_; uint8_t v_dsimp_5918_; uint8_t v_failIfUnchanged_5919_; uint8_t v_ground_5920_; uint8_t v_unfoldPartialApp_5921_; uint8_t v_zetaDelta_5922_; uint8_t v_index_5923_; uint8_t v_implicitDefEqProofs_5924_; uint8_t v_zetaUnused_5925_; uint8_t v_catchRuntime_5926_; uint8_t v_zetaHave_5927_; uint8_t v_letToHave_5928_; uint8_t v_congrConsts_5929_; uint8_t v_bitVecOfNat_5930_; uint8_t v_warnExponents_5931_; uint8_t v_suggestions_5932_; lean_object* v_maxSuggestions_5933_; uint8_t v_locals_5934_; uint8_t v_instances_5935_; lean_object* v___x_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; uint8_t v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; lean_object* v___x_5954_; lean_object* v___x_5955_; lean_object* v___x_5956_; lean_object* v___x_5957_; lean_object* v___x_5958_; lean_object* v___x_5959_; lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; lean_object* v___x_5970_; lean_object* v___x_5971_; lean_object* v___x_5972_; lean_object* v___x_5973_; lean_object* v___x_5974_; lean_object* v___x_5975_; lean_object* v___x_5976_; lean_object* v___x_5977_; lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___x_5980_; lean_object* v___x_5981_; lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v___x_5989_; lean_object* v___x_5990_; lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; lean_object* v___x_5999_; lean_object* v___x_6000_; lean_object* v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; lean_object* v___x_6008_; lean_object* v___x_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; lean_object* v___x_6015_; lean_object* v___x_6016_; lean_object* v___x_6017_; lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6020_; lean_object* v___x_6021_; lean_object* v___x_6022_; lean_object* v___x_6023_; lean_object* v___x_6024_; lean_object* v___x_6025_; lean_object* v___x_6026_; lean_object* v___x_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; lean_object* v___x_6033_; lean_object* v___x_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; lean_object* v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6060_; lean_object* v___x_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v___x_6064_; lean_object* v___x_6065_; lean_object* v___x_6066_; lean_object* v___x_6067_; lean_object* v___x_6068_; lean_object* v___x_6069_; lean_object* v___x_6070_; lean_object* v___x_6071_; lean_object* v___x_6072_; lean_object* v___x_6073_; lean_object* v___x_6074_; lean_object* v___x_6075_; lean_object* v___x_6076_; lean_object* v___x_6077_; lean_object* v___x_6078_; lean_object* v___x_6079_; lean_object* v___x_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; lean_object* v___x_6083_; lean_object* v___x_6084_; lean_object* v___x_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; lean_object* v___x_6090_; lean_object* v___x_6091_; lean_object* v___x_6092_; lean_object* v___x_6093_; lean_object* v___x_6094_; lean_object* v___x_6095_; lean_object* v___x_6096_; lean_object* v___x_6097_; lean_object* v___x_6098_; lean_object* v___x_6099_; lean_object* v___x_6100_; lean_object* v___x_6101_; lean_object* v___x_6102_; lean_object* v___x_6103_; lean_object* v___x_6104_; lean_object* v___x_6105_; lean_object* v___x_6106_; lean_object* v___x_6107_; lean_object* v___x_6108_; lean_object* v___x_6109_; lean_object* v___x_6110_; lean_object* v___x_6111_; lean_object* v___x_6112_; lean_object* v___x_6113_; lean_object* v___x_6114_; lean_object* v___x_6115_; lean_object* v___x_6116_; lean_object* v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; lean_object* v___x_6120_; lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6123_; lean_object* v___x_6124_; lean_object* v___x_6125_; lean_object* v___x_6126_; lean_object* v___x_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6130_; lean_object* v___x_6131_; lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; lean_object* v___x_6135_; lean_object* v___x_6136_; lean_object* v___x_6137_; lean_object* v___x_6138_; lean_object* v___x_6139_; lean_object* v___x_6140_; lean_object* v___x_6141_; lean_object* v___x_6142_; lean_object* v___x_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; lean_object* v___x_6149_; lean_object* v___x_6150_; lean_object* v___x_6151_; lean_object* v___x_6152_; lean_object* v___x_6153_; lean_object* v___x_6154_; lean_object* v___x_6155_; lean_object* v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6158_; lean_object* v___x_6159_; lean_object* v___x_6160_; lean_object* v___x_6161_; lean_object* v___x_6162_; lean_object* v___x_6163_; lean_object* v___x_6164_; lean_object* v___x_6165_; lean_object* v___x_6166_; lean_object* v___x_6167_; lean_object* v___x_6168_; lean_object* v___x_6169_; lean_object* v___x_6170_; lean_object* v___x_6171_; lean_object* v___x_6172_; lean_object* v___x_6173_; lean_object* v___x_6174_; lean_object* v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; lean_object* v___x_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; lean_object* v___x_6181_; lean_object* v___x_6182_; lean_object* v___x_6183_; lean_object* v___x_6184_; lean_object* v___x_6185_; lean_object* v___x_6186_; lean_object* v___x_6187_; lean_object* v___x_6188_; lean_object* v___x_6189_; lean_object* v___x_6190_; lean_object* v___x_6191_; lean_object* v___x_6192_; lean_object* v___x_6193_; lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6196_; lean_object* v___x_6197_; lean_object* v___x_6198_; lean_object* v___x_6199_; lean_object* v___x_6200_; lean_object* v___x_6201_; lean_object* v___x_6202_; lean_object* v___x_6203_; lean_object* v___x_6204_; lean_object* v___x_6205_; lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; lean_object* v___x_6216_; lean_object* v___x_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; lean_object* v___x_6220_; lean_object* v___x_6221_; lean_object* v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; lean_object* v___x_6234_; lean_object* v___x_6235_; lean_object* v___x_6236_; lean_object* v___x_6237_; lean_object* v___x_6238_; lean_object* v___x_6239_; lean_object* v___x_6240_; lean_object* v___x_6241_; lean_object* v___x_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; lean_object* v___x_6245_; lean_object* v___x_6246_; lean_object* v___x_6247_; lean_object* v___x_6248_; lean_object* v___x_6249_; 
v_maxSteps_5904_ = lean_ctor_get(v_x_5903_, 0);
lean_inc(v_maxSteps_5904_);
v_maxDischargeDepth_5905_ = lean_ctor_get(v_x_5903_, 1);
lean_inc(v_maxDischargeDepth_5905_);
v_contextual_5906_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3);
v_memoize_5907_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 1);
v_singlePass_5908_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 2);
v_zeta_5909_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 3);
v_beta_5910_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 4);
v_eta_5911_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 5);
v_etaStruct_5912_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 6);
v_iota_5913_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 7);
v_proj_5914_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 8);
v_decide_5915_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 9);
v_arith_5916_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 10);
v_autoUnfold_5917_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 11);
v_dsimp_5918_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 12);
v_failIfUnchanged_5919_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 13);
v_ground_5920_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 14);
v_unfoldPartialApp_5921_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 15);
v_zetaDelta_5922_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 16);
v_index_5923_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 17);
v_implicitDefEqProofs_5924_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 18);
v_zetaUnused_5925_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 19);
v_catchRuntime_5926_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 20);
v_zetaHave_5927_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 21);
v_letToHave_5928_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 22);
v_congrConsts_5929_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 23);
v_bitVecOfNat_5930_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 24);
v_warnExponents_5931_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 25);
v_suggestions_5932_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 26);
v_maxSuggestions_5933_ = lean_ctor_get(v_x_5903_, 2);
lean_inc(v_maxSuggestions_5933_);
v_locals_5934_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 27);
v_instances_5935_ = lean_ctor_get_uint8(v_x_5903_, sizeof(void*)*3 + 28);
lean_dec_ref(v_x_5903_);
v___x_5936_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5));
v___x_5937_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__3));
v___x_5938_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__37, &l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37);
v___x_5939_ = l_Nat_reprFast(v_maxSteps_5904_);
lean_dec(v_maxSteps_5904_);
v___x_5940_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5940_, 0, v___x_5939_);
v___x_5941_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5941_, 0, v___x_5938_);
lean_ctor_set(v___x_5941_, 1, v___x_5940_);
v___x_5942_ = 0;
v___x_5943_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5943_, 0, v___x_5941_);
lean_ctor_set_uint8(v___x_5943_, sizeof(void*)*1, v___x_5942_);
v___x_5944_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5944_, 0, v___x_5937_);
lean_ctor_set(v___x_5944_, 1, v___x_5943_);
v___x_5945_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4));
v___x_5946_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5946_, 0, v___x_5944_);
lean_ctor_set(v___x_5946_, 1, v___x_5945_);
v___x_5947_ = lean_box(1);
v___x_5948_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5948_, 0, v___x_5946_);
lean_ctor_set(v___x_5948_, 1, v___x_5947_);
v___x_5949_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__5));
v___x_5950_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5950_, 0, v___x_5948_);
lean_ctor_set(v___x_5950_, 1, v___x_5949_);
v___x_5951_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5951_, 0, v___x_5950_);
lean_ctor_set(v___x_5951_, 1, v___x_5936_);
v___x_5952_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6);
v___x_5953_ = l_Nat_reprFast(v_maxDischargeDepth_5905_);
lean_dec(v_maxDischargeDepth_5905_);
v___x_5954_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5954_, 0, v___x_5953_);
v___x_5955_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5955_, 0, v___x_5952_);
lean_ctor_set(v___x_5955_, 1, v___x_5954_);
v___x_5956_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5956_, 0, v___x_5955_);
lean_ctor_set_uint8(v___x_5956_, sizeof(void*)*1, v___x_5942_);
v___x_5957_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5957_, 0, v___x_5951_);
lean_ctor_set(v___x_5957_, 1, v___x_5956_);
v___x_5958_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5958_, 0, v___x_5957_);
lean_ctor_set(v___x_5958_, 1, v___x_5945_);
v___x_5959_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5959_, 0, v___x_5958_);
lean_ctor_set(v___x_5959_, 1, v___x_5947_);
v___x_5960_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__8));
v___x_5961_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5961_, 0, v___x_5959_);
lean_ctor_set(v___x_5961_, 1, v___x_5960_);
v___x_5962_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5962_, 0, v___x_5961_);
lean_ctor_set(v___x_5962_, 1, v___x_5936_);
v___x_5963_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__21, &l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21);
v___x_5964_ = lean_unsigned_to_nat(0u);
v___x_5965_ = l_Bool_repr___redArg(v_contextual_5906_);
v___x_5966_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5966_, 0, v___x_5963_);
lean_ctor_set(v___x_5966_, 1, v___x_5965_);
v___x_5967_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5967_, 0, v___x_5966_);
lean_ctor_set_uint8(v___x_5967_, sizeof(void*)*1, v___x_5942_);
v___x_5968_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5968_, 0, v___x_5962_);
lean_ctor_set(v___x_5968_, 1, v___x_5967_);
v___x_5969_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5969_, 0, v___x_5968_);
lean_ctor_set(v___x_5969_, 1, v___x_5945_);
v___x_5970_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5970_, 0, v___x_5969_);
lean_ctor_set(v___x_5970_, 1, v___x_5947_);
v___x_5971_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__10));
v___x_5972_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5972_, 0, v___x_5970_);
lean_ctor_set(v___x_5972_, 1, v___x_5971_);
v___x_5973_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5973_, 0, v___x_5972_);
lean_ctor_set(v___x_5973_, 1, v___x_5936_);
v___x_5974_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11);
v___x_5975_ = l_Bool_repr___redArg(v_memoize_5907_);
v___x_5976_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5976_, 0, v___x_5974_);
lean_ctor_set(v___x_5976_, 1, v___x_5975_);
v___x_5977_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5977_, 0, v___x_5976_);
lean_ctor_set_uint8(v___x_5977_, sizeof(void*)*1, v___x_5942_);
v___x_5978_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5978_, 0, v___x_5973_);
lean_ctor_set(v___x_5978_, 1, v___x_5977_);
v___x_5979_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5979_, 0, v___x_5978_);
lean_ctor_set(v___x_5979_, 1, v___x_5945_);
v___x_5980_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5980_, 0, v___x_5979_);
lean_ctor_set(v___x_5980_, 1, v___x_5947_);
v___x_5981_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__13));
v___x_5982_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5982_, 0, v___x_5980_);
lean_ctor_set(v___x_5982_, 1, v___x_5981_);
v___x_5983_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5983_, 0, v___x_5982_);
lean_ctor_set(v___x_5983_, 1, v___x_5936_);
v___x_5984_ = l_Bool_repr___redArg(v_singlePass_5908_);
v___x_5985_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5985_, 0, v___x_5963_);
lean_ctor_set(v___x_5985_, 1, v___x_5984_);
v___x_5986_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5986_, 0, v___x_5985_);
lean_ctor_set_uint8(v___x_5986_, sizeof(void*)*1, v___x_5942_);
v___x_5987_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5987_, 0, v___x_5983_);
lean_ctor_set(v___x_5987_, 1, v___x_5986_);
v___x_5988_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5988_, 0, v___x_5987_);
lean_ctor_set(v___x_5988_, 1, v___x_5945_);
v___x_5989_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5989_, 0, v___x_5988_);
lean_ctor_set(v___x_5989_, 1, v___x_5947_);
v___x_5990_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__1));
v___x_5991_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5991_, 0, v___x_5989_);
lean_ctor_set(v___x_5991_, 1, v___x_5990_);
v___x_5992_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5992_, 0, v___x_5991_);
lean_ctor_set(v___x_5992_, 1, v___x_5936_);
v___x_5993_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__4, &l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4);
v___x_5994_ = l_Bool_repr___redArg(v_zeta_5909_);
v___x_5995_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5995_, 0, v___x_5993_);
lean_ctor_set(v___x_5995_, 1, v___x_5994_);
v___x_5996_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5996_, 0, v___x_5995_);
lean_ctor_set_uint8(v___x_5996_, sizeof(void*)*1, v___x_5942_);
v___x_5997_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5997_, 0, v___x_5992_);
lean_ctor_set(v___x_5997_, 1, v___x_5996_);
v___x_5998_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5998_, 0, v___x_5997_);
lean_ctor_set(v___x_5998_, 1, v___x_5945_);
v___x_5999_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5999_, 0, v___x_5998_);
lean_ctor_set(v___x_5999_, 1, v___x_5947_);
v___x_6000_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__6));
v___x_6001_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6001_, 0, v___x_5999_);
lean_ctor_set(v___x_6001_, 1, v___x_6000_);
v___x_6002_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6002_, 0, v___x_6001_);
lean_ctor_set(v___x_6002_, 1, v___x_5936_);
v___x_6003_ = l_Bool_repr___redArg(v_beta_5910_);
v___x_6004_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6004_, 0, v___x_5993_);
lean_ctor_set(v___x_6004_, 1, v___x_6003_);
v___x_6005_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6005_, 0, v___x_6004_);
lean_ctor_set_uint8(v___x_6005_, sizeof(void*)*1, v___x_5942_);
v___x_6006_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6006_, 0, v___x_6002_);
lean_ctor_set(v___x_6006_, 1, v___x_6005_);
v___x_6007_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6007_, 0, v___x_6006_);
lean_ctor_set(v___x_6007_, 1, v___x_5945_);
v___x_6008_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6008_, 0, v___x_6007_);
lean_ctor_set(v___x_6008_, 1, v___x_5947_);
v___x_6009_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__8));
v___x_6010_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6010_, 0, v___x_6008_);
lean_ctor_set(v___x_6010_, 1, v___x_6009_);
v___x_6011_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6011_, 0, v___x_6010_);
lean_ctor_set(v___x_6011_, 1, v___x_5936_);
v___x_6012_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_6013_ = l_Bool_repr___redArg(v_eta_5911_);
v___x_6014_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6014_, 0, v___x_6012_);
lean_ctor_set(v___x_6014_, 1, v___x_6013_);
v___x_6015_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6015_, 0, v___x_6014_);
lean_ctor_set_uint8(v___x_6015_, sizeof(void*)*1, v___x_5942_);
v___x_6016_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6016_, 0, v___x_6011_);
lean_ctor_set(v___x_6016_, 1, v___x_6015_);
v___x_6017_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6017_, 0, v___x_6016_);
lean_ctor_set(v___x_6017_, 1, v___x_5945_);
v___x_6018_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6018_, 0, v___x_6017_);
lean_ctor_set(v___x_6018_, 1, v___x_5947_);
v___x_6019_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__10));
v___x_6020_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6020_, 0, v___x_6018_);
lean_ctor_set(v___x_6020_, 1, v___x_6019_);
v___x_6021_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6021_, 0, v___x_6020_);
lean_ctor_set(v___x_6021_, 1, v___x_5936_);
v___x_6022_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11);
v___x_6023_ = l_Lean_Meta_instReprEtaStructMode_repr(v_etaStruct_5912_, v___x_5964_);
v___x_6024_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6024_, 0, v___x_6022_);
lean_ctor_set(v___x_6024_, 1, v___x_6023_);
v___x_6025_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6025_, 0, v___x_6024_);
lean_ctor_set_uint8(v___x_6025_, sizeof(void*)*1, v___x_5942_);
v___x_6026_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6026_, 0, v___x_6021_);
lean_ctor_set(v___x_6026_, 1, v___x_6025_);
v___x_6027_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6027_, 0, v___x_6026_);
lean_ctor_set(v___x_6027_, 1, v___x_5945_);
v___x_6028_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6028_, 0, v___x_6027_);
lean_ctor_set(v___x_6028_, 1, v___x_5947_);
v___x_6029_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__13));
v___x_6030_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6030_, 0, v___x_6028_);
lean_ctor_set(v___x_6030_, 1, v___x_6029_);
v___x_6031_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6031_, 0, v___x_6030_);
lean_ctor_set(v___x_6031_, 1, v___x_5936_);
v___x_6032_ = l_Bool_repr___redArg(v_iota_5913_);
v___x_6033_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6033_, 0, v___x_5993_);
lean_ctor_set(v___x_6033_, 1, v___x_6032_);
v___x_6034_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6034_, 0, v___x_6033_);
lean_ctor_set_uint8(v___x_6034_, sizeof(void*)*1, v___x_5942_);
v___x_6035_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6035_, 0, v___x_6031_);
lean_ctor_set(v___x_6035_, 1, v___x_6034_);
v___x_6036_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6036_, 0, v___x_6035_);
lean_ctor_set(v___x_6036_, 1, v___x_5945_);
v___x_6037_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6037_, 0, v___x_6036_);
lean_ctor_set(v___x_6037_, 1, v___x_5947_);
v___x_6038_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__15));
v___x_6039_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6039_, 0, v___x_6037_);
lean_ctor_set(v___x_6039_, 1, v___x_6038_);
v___x_6040_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6040_, 0, v___x_6039_);
lean_ctor_set(v___x_6040_, 1, v___x_5936_);
v___x_6041_ = l_Bool_repr___redArg(v_proj_5914_);
v___x_6042_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6042_, 0, v___x_5993_);
lean_ctor_set(v___x_6042_, 1, v___x_6041_);
v___x_6043_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6043_, 0, v___x_6042_);
lean_ctor_set_uint8(v___x_6043_, sizeof(void*)*1, v___x_5942_);
v___x_6044_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6044_, 0, v___x_6040_);
lean_ctor_set(v___x_6044_, 1, v___x_6043_);
v___x_6045_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6045_, 0, v___x_6044_);
lean_ctor_set(v___x_6045_, 1, v___x_5945_);
v___x_6046_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6046_, 0, v___x_6045_);
lean_ctor_set(v___x_6046_, 1, v___x_5947_);
v___x_6047_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__17));
v___x_6048_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6048_, 0, v___x_6046_);
lean_ctor_set(v___x_6048_, 1, v___x_6047_);
v___x_6049_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6049_, 0, v___x_6048_);
lean_ctor_set(v___x_6049_, 1, v___x_5936_);
v___x_6050_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__18, &l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18);
v___x_6051_ = l_Bool_repr___redArg(v_decide_5915_);
v___x_6052_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6052_, 0, v___x_6050_);
lean_ctor_set(v___x_6052_, 1, v___x_6051_);
v___x_6053_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6053_, 0, v___x_6052_);
lean_ctor_set_uint8(v___x_6053_, sizeof(void*)*1, v___x_5942_);
v___x_6054_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6054_, 0, v___x_6049_);
lean_ctor_set(v___x_6054_, 1, v___x_6053_);
v___x_6055_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6055_, 0, v___x_6054_);
lean_ctor_set(v___x_6055_, 1, v___x_5945_);
v___x_6056_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6056_, 0, v___x_6055_);
lean_ctor_set(v___x_6056_, 1, v___x_5947_);
v___x_6057_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__15));
v___x_6058_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6058_, 0, v___x_6056_);
lean_ctor_set(v___x_6058_, 1, v___x_6057_);
v___x_6059_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6059_, 0, v___x_6058_);
lean_ctor_set(v___x_6059_, 1, v___x_5936_);
v___x_6060_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__32, &l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32);
v___x_6061_ = l_Bool_repr___redArg(v_arith_5916_);
v___x_6062_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6062_, 0, v___x_6060_);
lean_ctor_set(v___x_6062_, 1, v___x_6061_);
v___x_6063_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6063_, 0, v___x_6062_);
lean_ctor_set_uint8(v___x_6063_, sizeof(void*)*1, v___x_5942_);
v___x_6064_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6064_, 0, v___x_6059_);
lean_ctor_set(v___x_6064_, 1, v___x_6063_);
v___x_6065_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6065_, 0, v___x_6064_);
lean_ctor_set(v___x_6065_, 1, v___x_5945_);
v___x_6066_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6066_, 0, v___x_6065_);
lean_ctor_set(v___x_6066_, 1, v___x_5947_);
v___x_6067_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__20));
v___x_6068_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6068_, 0, v___x_6066_);
lean_ctor_set(v___x_6068_, 1, v___x_6067_);
v___x_6069_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6069_, 0, v___x_6068_);
lean_ctor_set(v___x_6069_, 1, v___x_5936_);
v___x_6070_ = l_Bool_repr___redArg(v_autoUnfold_5917_);
v___x_6071_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6071_, 0, v___x_5963_);
lean_ctor_set(v___x_6071_, 1, v___x_6070_);
v___x_6072_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6072_, 0, v___x_6071_);
lean_ctor_set_uint8(v___x_6072_, sizeof(void*)*1, v___x_5942_);
v___x_6073_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6073_, 0, v___x_6069_);
lean_ctor_set(v___x_6073_, 1, v___x_6072_);
v___x_6074_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6074_, 0, v___x_6073_);
lean_ctor_set(v___x_6074_, 1, v___x_5945_);
v___x_6075_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6075_, 0, v___x_6074_);
lean_ctor_set(v___x_6075_, 1, v___x_5947_);
v___x_6076_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__17));
v___x_6077_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6077_, 0, v___x_6075_);
lean_ctor_set(v___x_6077_, 1, v___x_6076_);
v___x_6078_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6078_, 0, v___x_6077_);
lean_ctor_set(v___x_6078_, 1, v___x_5936_);
v___x_6079_ = l_Bool_repr___redArg(v_dsimp_5918_);
v___x_6080_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6080_, 0, v___x_6060_);
lean_ctor_set(v___x_6080_, 1, v___x_6079_);
v___x_6081_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6081_, 0, v___x_6080_);
lean_ctor_set_uint8(v___x_6081_, sizeof(void*)*1, v___x_5942_);
v___x_6082_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6082_, 0, v___x_6078_);
lean_ctor_set(v___x_6082_, 1, v___x_6081_);
v___x_6083_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6083_, 0, v___x_6082_);
lean_ctor_set(v___x_6083_, 1, v___x_5945_);
v___x_6084_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6084_, 0, v___x_6083_);
lean_ctor_set(v___x_6084_, 1, v___x_5947_);
v___x_6085_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__23));
v___x_6086_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6086_, 0, v___x_6084_);
lean_ctor_set(v___x_6086_, 1, v___x_6085_);
v___x_6087_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6087_, 0, v___x_6086_);
lean_ctor_set(v___x_6087_, 1, v___x_5936_);
v___x_6088_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__24, &l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24);
v___x_6089_ = l_Bool_repr___redArg(v_failIfUnchanged_5919_);
v___x_6090_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6090_, 0, v___x_6088_);
lean_ctor_set(v___x_6090_, 1, v___x_6089_);
v___x_6091_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6091_, 0, v___x_6090_);
lean_ctor_set_uint8(v___x_6091_, sizeof(void*)*1, v___x_5942_);
v___x_6092_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6092_, 0, v___x_6087_);
lean_ctor_set(v___x_6092_, 1, v___x_6091_);
v___x_6093_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6093_, 0, v___x_6092_);
lean_ctor_set(v___x_6093_, 1, v___x_5945_);
v___x_6094_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6094_, 0, v___x_6093_);
lean_ctor_set(v___x_6094_, 1, v___x_5947_);
v___x_6095_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__19));
v___x_6096_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6096_, 0, v___x_6094_);
lean_ctor_set(v___x_6096_, 1, v___x_6095_);
v___x_6097_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6097_, 0, v___x_6096_);
lean_ctor_set(v___x_6097_, 1, v___x_5936_);
v___x_6098_ = l_Bool_repr___redArg(v_ground_5920_);
v___x_6099_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6099_, 0, v___x_6050_);
lean_ctor_set(v___x_6099_, 1, v___x_6098_);
v___x_6100_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6100_, 0, v___x_6099_);
lean_ctor_set_uint8(v___x_6100_, sizeof(void*)*1, v___x_5942_);
v___x_6101_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6101_, 0, v___x_6097_);
lean_ctor_set(v___x_6101_, 1, v___x_6100_);
v___x_6102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6102_, 0, v___x_6101_);
lean_ctor_set(v___x_6102_, 1, v___x_5945_);
v___x_6103_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6103_, 0, v___x_6102_);
lean_ctor_set(v___x_6103_, 1, v___x_5947_);
v___x_6104_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__26));
v___x_6105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6105_, 0, v___x_6103_);
lean_ctor_set(v___x_6105_, 1, v___x_6104_);
v___x_6106_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6106_, 0, v___x_6105_);
lean_ctor_set(v___x_6106_, 1, v___x_5936_);
v___x_6107_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__27, &l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27);
v___x_6108_ = l_Bool_repr___redArg(v_unfoldPartialApp_5921_);
v___x_6109_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6109_, 0, v___x_6107_);
lean_ctor_set(v___x_6109_, 1, v___x_6108_);
v___x_6110_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6110_, 0, v___x_6109_);
lean_ctor_set_uint8(v___x_6110_, sizeof(void*)*1, v___x_5942_);
v___x_6111_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6111_, 0, v___x_6106_);
lean_ctor_set(v___x_6111_, 1, v___x_6110_);
v___x_6112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6112_, 0, v___x_6111_);
lean_ctor_set(v___x_6112_, 1, v___x_5945_);
v___x_6113_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6113_, 0, v___x_6112_);
lean_ctor_set(v___x_6113_, 1, v___x_5947_);
v___x_6114_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__29));
v___x_6115_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6115_, 0, v___x_6113_);
lean_ctor_set(v___x_6115_, 1, v___x_6114_);
v___x_6116_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6116_, 0, v___x_6115_);
lean_ctor_set(v___x_6116_, 1, v___x_5936_);
v___x_6117_ = l_Bool_repr___redArg(v_zetaDelta_5922_);
v___x_6118_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6118_, 0, v___x_6022_);
lean_ctor_set(v___x_6118_, 1, v___x_6117_);
v___x_6119_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6119_, 0, v___x_6118_);
lean_ctor_set_uint8(v___x_6119_, sizeof(void*)*1, v___x_5942_);
v___x_6120_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6120_, 0, v___x_6116_);
lean_ctor_set(v___x_6120_, 1, v___x_6119_);
v___x_6121_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6121_, 0, v___x_6120_);
lean_ctor_set(v___x_6121_, 1, v___x_5945_);
v___x_6122_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6122_, 0, v___x_6121_);
lean_ctor_set(v___x_6122_, 1, v___x_5947_);
v___x_6123_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__31));
v___x_6124_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6124_, 0, v___x_6122_);
lean_ctor_set(v___x_6124_, 1, v___x_6123_);
v___x_6125_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6125_, 0, v___x_6124_);
lean_ctor_set(v___x_6125_, 1, v___x_5936_);
v___x_6126_ = l_Bool_repr___redArg(v_index_5923_);
v___x_6127_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6127_, 0, v___x_6060_);
lean_ctor_set(v___x_6127_, 1, v___x_6126_);
v___x_6128_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6128_, 0, v___x_6127_);
lean_ctor_set_uint8(v___x_6128_, sizeof(void*)*1, v___x_5942_);
v___x_6129_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6129_, 0, v___x_6125_);
lean_ctor_set(v___x_6129_, 1, v___x_6128_);
v___x_6130_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6130_, 0, v___x_6129_);
lean_ctor_set(v___x_6130_, 1, v___x_5945_);
v___x_6131_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6131_, 0, v___x_6130_);
lean_ctor_set(v___x_6131_, 1, v___x_5947_);
v___x_6132_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__21));
v___x_6133_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6133_, 0, v___x_6131_);
lean_ctor_set(v___x_6133_, 1, v___x_6132_);
v___x_6134_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6134_, 0, v___x_6133_);
lean_ctor_set(v___x_6134_, 1, v___x_5936_);
v___x_6135_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22);
v___x_6136_ = l_Bool_repr___redArg(v_implicitDefEqProofs_5924_);
v___x_6137_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6137_, 0, v___x_6135_);
lean_ctor_set(v___x_6137_, 1, v___x_6136_);
v___x_6138_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6138_, 0, v___x_6137_);
lean_ctor_set_uint8(v___x_6138_, sizeof(void*)*1, v___x_5942_);
v___x_6139_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6139_, 0, v___x_6134_);
lean_ctor_set(v___x_6139_, 1, v___x_6138_);
v___x_6140_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6140_, 0, v___x_6139_);
lean_ctor_set(v___x_6140_, 1, v___x_5945_);
v___x_6141_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6141_, 0, v___x_6140_);
lean_ctor_set(v___x_6141_, 1, v___x_5947_);
v___x_6142_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__34));
v___x_6143_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6143_, 0, v___x_6141_);
lean_ctor_set(v___x_6143_, 1, v___x_6142_);
v___x_6144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6144_, 0, v___x_6143_);
lean_ctor_set(v___x_6144_, 1, v___x_5936_);
v___x_6145_ = l_Bool_repr___redArg(v_zetaUnused_5925_);
v___x_6146_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6146_, 0, v___x_5963_);
lean_ctor_set(v___x_6146_, 1, v___x_6145_);
v___x_6147_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6147_, 0, v___x_6146_);
lean_ctor_set_uint8(v___x_6147_, sizeof(void*)*1, v___x_5942_);
v___x_6148_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6148_, 0, v___x_6144_);
lean_ctor_set(v___x_6148_, 1, v___x_6147_);
v___x_6149_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6149_, 0, v___x_6148_);
lean_ctor_set(v___x_6149_, 1, v___x_5945_);
v___x_6150_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6150_, 0, v___x_6149_);
lean_ctor_set(v___x_6150_, 1, v___x_5947_);
v___x_6151_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__24));
v___x_6152_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6152_, 0, v___x_6150_);
lean_ctor_set(v___x_6152_, 1, v___x_6151_);
v___x_6153_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6153_, 0, v___x_6152_);
lean_ctor_set(v___x_6153_, 1, v___x_5936_);
v___x_6154_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25);
v___x_6155_ = l_Bool_repr___redArg(v_catchRuntime_5926_);
v___x_6156_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6156_, 0, v___x_6154_);
lean_ctor_set(v___x_6156_, 1, v___x_6155_);
v___x_6157_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6157_, 0, v___x_6156_);
lean_ctor_set_uint8(v___x_6157_, sizeof(void*)*1, v___x_5942_);
v___x_6158_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6158_, 0, v___x_6153_);
lean_ctor_set(v___x_6158_, 1, v___x_6157_);
v___x_6159_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6159_, 0, v___x_6158_);
lean_ctor_set(v___x_6159_, 1, v___x_5945_);
v___x_6160_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6160_, 0, v___x_6159_);
lean_ctor_set(v___x_6160_, 1, v___x_5947_);
v___x_6161_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__36));
v___x_6162_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6162_, 0, v___x_6160_);
lean_ctor_set(v___x_6162_, 1, v___x_6161_);
v___x_6163_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6163_, 0, v___x_6162_);
lean_ctor_set(v___x_6163_, 1, v___x_5936_);
v___x_6164_ = l_Bool_repr___redArg(v_zetaHave_5927_);
v___x_6165_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6165_, 0, v___x_5938_);
lean_ctor_set(v___x_6165_, 1, v___x_6164_);
v___x_6166_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6166_, 0, v___x_6165_);
lean_ctor_set_uint8(v___x_6166_, sizeof(void*)*1, v___x_5942_);
v___x_6167_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6167_, 0, v___x_6163_);
lean_ctor_set(v___x_6167_, 1, v___x_6166_);
v___x_6168_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6168_, 0, v___x_6167_);
lean_ctor_set(v___x_6168_, 1, v___x_5945_);
v___x_6169_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6169_, 0, v___x_6168_);
lean_ctor_set(v___x_6169_, 1, v___x_5947_);
v___x_6170_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__27));
v___x_6171_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6171_, 0, v___x_6169_);
lean_ctor_set(v___x_6171_, 1, v___x_6170_);
v___x_6172_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6172_, 0, v___x_6171_);
lean_ctor_set(v___x_6172_, 1, v___x_5936_);
v___x_6173_ = l_Bool_repr___redArg(v_letToHave_5928_);
v___x_6174_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6174_, 0, v___x_6022_);
lean_ctor_set(v___x_6174_, 1, v___x_6173_);
v___x_6175_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6175_, 0, v___x_6174_);
lean_ctor_set_uint8(v___x_6175_, sizeof(void*)*1, v___x_5942_);
v___x_6176_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6176_, 0, v___x_6172_);
lean_ctor_set(v___x_6176_, 1, v___x_6175_);
v___x_6177_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6177_, 0, v___x_6176_);
lean_ctor_set(v___x_6177_, 1, v___x_5945_);
v___x_6178_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6178_, 0, v___x_6177_);
lean_ctor_set(v___x_6178_, 1, v___x_5947_);
v___x_6179_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__29));
v___x_6180_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6180_, 0, v___x_6178_);
lean_ctor_set(v___x_6180_, 1, v___x_6179_);
v___x_6181_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6181_, 0, v___x_6180_);
lean_ctor_set(v___x_6181_, 1, v___x_5936_);
v___x_6182_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30);
v___x_6183_ = l_Bool_repr___redArg(v_congrConsts_5929_);
v___x_6184_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6184_, 0, v___x_6182_);
lean_ctor_set(v___x_6184_, 1, v___x_6183_);
v___x_6185_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6185_, 0, v___x_6184_);
lean_ctor_set_uint8(v___x_6185_, sizeof(void*)*1, v___x_5942_);
v___x_6186_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6186_, 0, v___x_6181_);
lean_ctor_set(v___x_6186_, 1, v___x_6185_);
v___x_6187_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6187_, 0, v___x_6186_);
lean_ctor_set(v___x_6187_, 1, v___x_5945_);
v___x_6188_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6188_, 0, v___x_6187_);
lean_ctor_set(v___x_6188_, 1, v___x_5947_);
v___x_6189_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__32));
v___x_6190_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6190_, 0, v___x_6188_);
lean_ctor_set(v___x_6190_, 1, v___x_6189_);
v___x_6191_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6191_, 0, v___x_6190_);
lean_ctor_set(v___x_6191_, 1, v___x_5936_);
v___x_6192_ = l_Bool_repr___redArg(v_bitVecOfNat_5930_);
v___x_6193_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6193_, 0, v___x_6182_);
lean_ctor_set(v___x_6193_, 1, v___x_6192_);
v___x_6194_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6194_, 0, v___x_6193_);
lean_ctor_set_uint8(v___x_6194_, sizeof(void*)*1, v___x_5942_);
v___x_6195_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6195_, 0, v___x_6191_);
lean_ctor_set(v___x_6195_, 1, v___x_6194_);
v___x_6196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6196_, 0, v___x_6195_);
lean_ctor_set(v___x_6196_, 1, v___x_5945_);
v___x_6197_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6197_, 0, v___x_6196_);
lean_ctor_set(v___x_6197_, 1, v___x_5947_);
v___x_6198_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__34));
v___x_6199_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6199_, 0, v___x_6197_);
lean_ctor_set(v___x_6199_, 1, v___x_6198_);
v___x_6200_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6200_, 0, v___x_6199_);
lean_ctor_set(v___x_6200_, 1, v___x_5936_);
v___x_6201_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35);
v___x_6202_ = l_Bool_repr___redArg(v_warnExponents_5931_);
v___x_6203_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6203_, 0, v___x_6201_);
lean_ctor_set(v___x_6203_, 1, v___x_6202_);
v___x_6204_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6204_, 0, v___x_6203_);
lean_ctor_set_uint8(v___x_6204_, sizeof(void*)*1, v___x_5942_);
v___x_6205_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6205_, 0, v___x_6200_);
lean_ctor_set(v___x_6205_, 1, v___x_6204_);
v___x_6206_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6206_, 0, v___x_6205_);
lean_ctor_set(v___x_6206_, 1, v___x_5945_);
v___x_6207_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6207_, 0, v___x_6206_);
lean_ctor_set(v___x_6207_, 1, v___x_5947_);
v___x_6208_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__37));
v___x_6209_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6209_, 0, v___x_6207_);
lean_ctor_set(v___x_6209_, 1, v___x_6208_);
v___x_6210_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6210_, 0, v___x_6209_);
lean_ctor_set(v___x_6210_, 1, v___x_5936_);
v___x_6211_ = l_Bool_repr___redArg(v_suggestions_5932_);
v___x_6212_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6212_, 0, v___x_6182_);
lean_ctor_set(v___x_6212_, 1, v___x_6211_);
v___x_6213_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6213_, 0, v___x_6212_);
lean_ctor_set_uint8(v___x_6213_, sizeof(void*)*1, v___x_5942_);
v___x_6214_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6214_, 0, v___x_6210_);
lean_ctor_set(v___x_6214_, 1, v___x_6213_);
v___x_6215_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6215_, 0, v___x_6214_);
lean_ctor_set(v___x_6215_, 1, v___x_5945_);
v___x_6216_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6216_, 0, v___x_6215_);
lean_ctor_set(v___x_6216_, 1, v___x_5947_);
v___x_6217_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__39));
v___x_6218_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6218_, 0, v___x_6216_);
lean_ctor_set(v___x_6218_, 1, v___x_6217_);
v___x_6219_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6219_, 0, v___x_6218_);
lean_ctor_set(v___x_6219_, 1, v___x_5936_);
v___x_6220_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40);
v___x_6221_ = l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(v_maxSuggestions_5933_, v___x_5964_);
v___x_6222_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6222_, 0, v___x_6220_);
lean_ctor_set(v___x_6222_, 1, v___x_6221_);
v___x_6223_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6223_, 0, v___x_6222_);
lean_ctor_set_uint8(v___x_6223_, sizeof(void*)*1, v___x_5942_);
v___x_6224_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6224_, 0, v___x_6219_);
lean_ctor_set(v___x_6224_, 1, v___x_6223_);
v___x_6225_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6225_, 0, v___x_6224_);
lean_ctor_set(v___x_6225_, 1, v___x_5945_);
v___x_6226_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6226_, 0, v___x_6225_);
lean_ctor_set(v___x_6226_, 1, v___x_5947_);
v___x_6227_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__39));
v___x_6228_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6228_, 0, v___x_6226_);
lean_ctor_set(v___x_6228_, 1, v___x_6227_);
v___x_6229_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6229_, 0, v___x_6228_);
lean_ctor_set(v___x_6229_, 1, v___x_5936_);
v___x_6230_ = l_Bool_repr___redArg(v_locals_5934_);
v___x_6231_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6231_, 0, v___x_6050_);
lean_ctor_set(v___x_6231_, 1, v___x_6230_);
v___x_6232_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6232_, 0, v___x_6231_);
lean_ctor_set_uint8(v___x_6232_, sizeof(void*)*1, v___x_5942_);
v___x_6233_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6233_, 0, v___x_6229_);
lean_ctor_set(v___x_6233_, 1, v___x_6232_);
v___x_6234_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6234_, 0, v___x_6233_);
lean_ctor_set(v___x_6234_, 1, v___x_5945_);
v___x_6235_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6235_, 0, v___x_6234_);
lean_ctor_set(v___x_6235_, 1, v___x_5947_);
v___x_6236_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__41));
v___x_6237_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6237_, 0, v___x_6235_);
lean_ctor_set(v___x_6237_, 1, v___x_6236_);
v___x_6238_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6238_, 0, v___x_6237_);
lean_ctor_set(v___x_6238_, 1, v___x_5936_);
v___x_6239_ = l_Bool_repr___redArg(v_instances_5935_);
v___x_6240_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6240_, 0, v___x_6022_);
lean_ctor_set(v___x_6240_, 1, v___x_6239_);
v___x_6241_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6241_, 0, v___x_6240_);
lean_ctor_set_uint8(v___x_6241_, sizeof(void*)*1, v___x_5942_);
v___x_6242_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6242_, 0, v___x_6238_);
lean_ctor_set(v___x_6242_, 1, v___x_6241_);
v___x_6243_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_6244_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_6245_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6245_, 0, v___x_6244_);
lean_ctor_set(v___x_6245_, 1, v___x_6242_);
v___x_6246_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_6247_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6247_, 0, v___x_6245_);
lean_ctor_set(v___x_6247_, 1, v___x_6246_);
v___x_6248_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6248_, 0, v___x_6243_);
lean_ctor_set(v___x_6248_, 1, v___x_6247_);
v___x_6249_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6249_, 0, v___x_6248_);
lean_ctor_set_uint8(v___x_6249_, sizeof(void*)*1, v___x_5942_);
return v___x_6249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr(lean_object* v_x_6250_, lean_object* v_prec_6251_){
_start:
{
lean_object* v___x_6252_; 
v___x_6252_ = l_Lean_Meta_instReprConfig__1_repr___redArg(v_x_6250_);
return v___x_6252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___boxed(lean_object* v_x_6253_, lean_object* v_prec_6254_){
_start:
{
lean_object* v_res_6255_; 
v_res_6255_ = l_Lean_Meta_instReprConfig__1_repr(v_x_6253_, v_prec_6254_);
lean_dec(v_prec_6254_);
return v_res_6255_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(lean_object* v_a_6258_, lean_object* v_x_6259_){
_start:
{
if (lean_obj_tag(v_x_6259_) == 0)
{
uint8_t v___x_6260_; 
v___x_6260_ = 0;
return v___x_6260_;
}
else
{
lean_object* v_head_6261_; lean_object* v_tail_6262_; uint8_t v___x_6263_; 
v_head_6261_ = lean_ctor_get(v_x_6259_, 0);
v_tail_6262_ = lean_ctor_get(v_x_6259_, 1);
v___x_6263_ = lean_nat_dec_eq(v_a_6258_, v_head_6261_);
if (v___x_6263_ == 0)
{
v_x_6259_ = v_tail_6262_;
goto _start;
}
else
{
return v___x_6263_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0___boxed(lean_object* v_a_6265_, lean_object* v_x_6266_){
_start:
{
uint8_t v_res_6267_; lean_object* v_r_6268_; 
v_res_6267_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_a_6265_, v_x_6266_);
lean_dec(v_x_6266_);
lean_dec(v_a_6265_);
v_r_6268_ = lean_box(v_res_6267_);
return v_r_6268_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_contains(lean_object* v_x_6269_, lean_object* v_x_6270_){
_start:
{
switch(lean_obj_tag(v_x_6269_))
{
case 0:
{
uint8_t v___x_6271_; 
v___x_6271_ = 1;
return v___x_6271_;
}
case 1:
{
lean_object* v_idxs_6272_; uint8_t v___x_6273_; 
v_idxs_6272_ = lean_ctor_get(v_x_6269_, 0);
v___x_6273_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_x_6270_, v_idxs_6272_);
return v___x_6273_;
}
default: 
{
lean_object* v_idxs_6274_; uint8_t v___x_6275_; 
v_idxs_6274_ = lean_ctor_get(v_x_6269_, 0);
v___x_6275_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_x_6270_, v_idxs_6274_);
if (v___x_6275_ == 0)
{
uint8_t v___x_6276_; 
v___x_6276_ = 1;
return v___x_6276_;
}
else
{
uint8_t v___x_6277_; 
v___x_6277_ = 0;
return v___x_6277_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_contains___boxed(lean_object* v_x_6278_, lean_object* v_x_6279_){
_start:
{
uint8_t v_res_6280_; lean_object* v_r_6281_; 
v_res_6280_ = l_Lean_Meta_Occurrences_contains(v_x_6278_, v_x_6279_);
lean_dec(v_x_6279_);
lean_dec(v_x_6278_);
v_r_6281_ = lean_box(v_res_6280_);
return v_r_6281_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_isAll(lean_object* v_x_6282_){
_start:
{
if (lean_obj_tag(v_x_6282_) == 0)
{
uint8_t v___x_6283_; 
v___x_6283_ = 1;
return v___x_6283_;
}
else
{
uint8_t v___x_6284_; 
v___x_6284_ = 0;
return v___x_6284_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_isAll___boxed(lean_object* v_x_6285_){
_start:
{
uint8_t v_res_6286_; lean_object* v_r_6287_; 
v_res_6286_ = l_Lean_Meta_Occurrences_isAll(v_x_6285_);
lean_dec(v_x_6285_);
v_r_6287_ = lean_box(v_res_6286_);
return v_r_6287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(uint8_t v_x_6288_){
_start:
{
lean_object* v___x_6289_; lean_object* v___x_6290_; 
v___x_6289_ = lean_box(v_x_6288_);
v___x_6290_ = lean_obj_tag_nat(v___x_6289_);
lean_dec(v___x_6289_);
return v___x_6290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl___boxed(lean_object* v_x_6291_){
_start:
{
uint8_t v_x_4__boxed_6292_; lean_object* v_res_6293_; 
v_x_4__boxed_6292_ = lean_unbox(v_x_6291_);
v_res_6293_ = l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(v_x_4__boxed_6292_);
return v_res_6293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(lean_object* v_k_6294_){
_start:
{
lean_inc(v_k_6294_);
return v_k_6294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg___boxed(lean_object* v_k_6295_){
_start:
{
lean_object* v_res_6296_; 
v_res_6296_ = l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(v_k_6295_);
lean_dec(v_k_6295_);
return v_res_6296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim(lean_object* v_motive_6297_, lean_object* v_ctorIdx_6298_, uint8_t v_t_6299_, lean_object* v_h_6300_, lean_object* v_k_6301_){
_start:
{
lean_inc(v_k_6301_);
return v_k_6301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___boxed(lean_object* v_motive_6302_, lean_object* v_ctorIdx_6303_, lean_object* v_t_6304_, lean_object* v_h_6305_, lean_object* v_k_6306_){
_start:
{
uint8_t v_t_boxed_6307_; lean_object* v_res_6308_; 
v_t_boxed_6307_ = lean_unbox(v_t_6304_);
v_res_6308_ = l_Lean_Meta_ApplyNewGoals_ctorElim(v_motive_6302_, v_ctorIdx_6303_, v_t_boxed_6307_, v_h_6305_, v_k_6306_);
lean_dec(v_k_6306_);
lean_dec(v_ctorIdx_6303_);
return v_res_6308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(lean_object* v_nonDependentFirst_6309_){
_start:
{
lean_inc(v_nonDependentFirst_6309_);
return v_nonDependentFirst_6309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg___boxed(lean_object* v_nonDependentFirst_6310_){
_start:
{
lean_object* v_res_6311_; 
v_res_6311_ = l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(v_nonDependentFirst_6310_);
lean_dec(v_nonDependentFirst_6310_);
return v_res_6311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(lean_object* v_motive_6312_, uint8_t v_t_6313_, lean_object* v_h_6314_, lean_object* v_nonDependentFirst_6315_){
_start:
{
lean_inc(v_nonDependentFirst_6315_);
return v_nonDependentFirst_6315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___boxed(lean_object* v_motive_6316_, lean_object* v_t_6317_, lean_object* v_h_6318_, lean_object* v_nonDependentFirst_6319_){
_start:
{
uint8_t v_t_boxed_6320_; lean_object* v_res_6321_; 
v_t_boxed_6320_ = lean_unbox(v_t_6317_);
v_res_6321_ = l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(v_motive_6316_, v_t_boxed_6320_, v_h_6318_, v_nonDependentFirst_6319_);
lean_dec(v_nonDependentFirst_6319_);
return v_res_6321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(lean_object* v_nonDependentOnly_6322_){
_start:
{
lean_inc(v_nonDependentOnly_6322_);
return v_nonDependentOnly_6322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg___boxed(lean_object* v_nonDependentOnly_6323_){
_start:
{
lean_object* v_res_6324_; 
v_res_6324_ = l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(v_nonDependentOnly_6323_);
lean_dec(v_nonDependentOnly_6323_);
return v_res_6324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(lean_object* v_motive_6325_, uint8_t v_t_6326_, lean_object* v_h_6327_, lean_object* v_nonDependentOnly_6328_){
_start:
{
lean_inc(v_nonDependentOnly_6328_);
return v_nonDependentOnly_6328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___boxed(lean_object* v_motive_6329_, lean_object* v_t_6330_, lean_object* v_h_6331_, lean_object* v_nonDependentOnly_6332_){
_start:
{
uint8_t v_t_boxed_6333_; lean_object* v_res_6334_; 
v_t_boxed_6333_ = lean_unbox(v_t_6330_);
v_res_6334_ = l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(v_motive_6329_, v_t_boxed_6333_, v_h_6331_, v_nonDependentOnly_6332_);
lean_dec(v_nonDependentOnly_6332_);
return v_res_6334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg(lean_object* v_all_6335_){
_start:
{
lean_inc(v_all_6335_);
return v_all_6335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg___boxed(lean_object* v_all_6336_){
_start:
{
lean_object* v_res_6337_; 
v_res_6337_ = l_Lean_Meta_ApplyNewGoals_all_elim___redArg(v_all_6336_);
lean_dec(v_all_6336_);
return v_res_6337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim(lean_object* v_motive_6338_, uint8_t v_t_6339_, lean_object* v_h_6340_, lean_object* v_all_6341_){
_start:
{
lean_inc(v_all_6341_);
return v_all_6341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___boxed(lean_object* v_motive_6342_, lean_object* v_t_6343_, lean_object* v_h_6344_, lean_object* v_all_6345_){
_start:
{
uint8_t v_t_boxed_6346_; lean_object* v_res_6347_; 
v_t_boxed_6346_ = lean_unbox(v_t_6343_);
v_res_6347_ = l_Lean_Meta_ApplyNewGoals_all_elim(v_motive_6342_, v_t_boxed_6346_, v_h_6344_, v_all_6345_);
lean_dec(v_all_6345_);
return v_res_6347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_getConfigItems(lean_object* v_c_6361_){
_start:
{
lean_object* v___x_6362_; uint8_t v___x_6363_; 
v___x_6362_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
lean_inc(v_c_6361_);
v___x_6363_ = l_Lean_Syntax_isOfKind(v_c_6361_, v___x_6362_);
if (v___x_6363_ == 0)
{
lean_object* v___x_6364_; uint8_t v___x_6365_; 
v___x_6364_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__2));
lean_inc(v_c_6361_);
v___x_6365_ = l_Lean_Syntax_isOfKind(v_c_6361_, v___x_6364_);
if (v___x_6365_ == 0)
{
lean_object* v___x_6366_; uint8_t v___x_6367_; 
v___x_6366_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__4));
lean_inc(v_c_6361_);
v___x_6367_ = l_Lean_Syntax_isOfKind(v_c_6361_, v___x_6366_);
if (v___x_6367_ == 0)
{
lean_object* v___x_6368_; 
lean_dec(v_c_6361_);
v___x_6368_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
return v___x_6368_;
}
else
{
lean_object* v___x_6369_; lean_object* v___x_6370_; lean_object* v___x_6371_; 
v___x_6369_ = lean_unsigned_to_nat(1u);
v___x_6370_ = lean_mk_empty_array_with_capacity(v___x_6369_);
v___x_6371_ = lean_array_push(v___x_6370_, v_c_6361_);
return v___x_6371_;
}
}
else
{
lean_object* v___x_6372_; lean_object* v___x_6373_; lean_object* v___x_6374_; 
v___x_6372_ = lean_unsigned_to_nat(0u);
v___x_6373_ = l_Lean_Syntax_getArg(v_c_6361_, v___x_6372_);
lean_dec(v_c_6361_);
v___x_6374_ = l_Lean_Syntax_getArgs(v___x_6373_);
lean_dec(v___x_6373_);
return v___x_6374_;
}
}
else
{
lean_object* v___x_6375_; lean_object* v___x_6376_; lean_object* v___x_6377_; lean_object* v___x_6378_; uint8_t v___x_6379_; 
v___x_6375_ = l_Lean_Syntax_getArgs(v_c_6361_);
lean_dec(v_c_6361_);
v___x_6376_ = lean_unsigned_to_nat(0u);
v___x_6377_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_6378_ = lean_array_get_size(v___x_6375_);
v___x_6379_ = lean_nat_dec_lt(v___x_6376_, v___x_6378_);
if (v___x_6379_ == 0)
{
lean_dec_ref(v___x_6375_);
return v___x_6377_;
}
else
{
size_t v___x_6380_; size_t v___x_6381_; lean_object* v___x_6382_; 
v___x_6380_ = ((size_t)0ULL);
v___x_6381_ = lean_usize_of_nat(v___x_6378_);
v___x_6382_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(v___x_6375_, v___x_6380_, v___x_6381_, v___x_6377_);
lean_dec_ref(v___x_6375_);
return v___x_6382_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(lean_object* v_as_6383_, size_t v_i_6384_, size_t v_stop_6385_, lean_object* v_b_6386_){
_start:
{
uint8_t v___x_6387_; 
v___x_6387_ = lean_usize_dec_eq(v_i_6384_, v_stop_6385_);
if (v___x_6387_ == 0)
{
lean_object* v___x_6388_; lean_object* v___x_6389_; lean_object* v___x_6390_; size_t v___x_6391_; size_t v___x_6392_; 
v___x_6388_ = lean_array_uget_borrowed(v_as_6383_, v_i_6384_);
lean_inc(v___x_6388_);
v___x_6389_ = l_Lean_Parser_Tactic_getConfigItems(v___x_6388_);
v___x_6390_ = l_Array_append___redArg(v_b_6386_, v___x_6389_);
lean_dec_ref(v___x_6389_);
v___x_6391_ = ((size_t)1ULL);
v___x_6392_ = lean_usize_add(v_i_6384_, v___x_6391_);
v_i_6384_ = v___x_6392_;
v_b_6386_ = v___x_6390_;
goto _start;
}
else
{
return v_b_6386_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0___boxed(lean_object* v_as_6394_, lean_object* v_i_6395_, lean_object* v_stop_6396_, lean_object* v_b_6397_){
_start:
{
size_t v_i_boxed_6398_; size_t v_stop_boxed_6399_; lean_object* v_res_6400_; 
v_i_boxed_6398_ = lean_unbox_usize(v_i_6395_);
lean_dec(v_i_6395_);
v_stop_boxed_6399_ = lean_unbox_usize(v_stop_6396_);
lean_dec(v_stop_6396_);
v_res_6400_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(v_as_6394_, v_i_boxed_6398_, v_stop_boxed_6399_, v_b_6397_);
lean_dec_ref(v_as_6394_);
return v_res_6400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_mkOptConfig(lean_object* v_items_6401_){
_start:
{
lean_object* v___x_6402_; lean_object* v___x_6403_; lean_object* v___x_6404_; lean_object* v___x_6405_; lean_object* v___x_6406_; 
v___x_6402_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__2));
v___x_6403_ = lean_box(2);
v___x_6404_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_6405_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6405_, 0, v___x_6403_);
lean_ctor_set(v___x_6405_, 1, v___x_6404_);
lean_ctor_set(v___x_6405_, 2, v_items_6401_);
v___x_6406_ = l_Lean_Syntax_node1(v___x_6403_, v___x_6402_, v___x_6405_);
return v___x_6406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_appendConfig(lean_object* v_cfg_6407_, lean_object* v_cfg_x27_6408_){
_start:
{
lean_object* v___x_6409_; lean_object* v___x_6410_; lean_object* v___x_6411_; lean_object* v___x_6412_; 
v___x_6409_ = l_Lean_Parser_Tactic_getConfigItems(v_cfg_6407_);
v___x_6410_ = l_Lean_Parser_Tactic_getConfigItems(v_cfg_x27_6408_);
v___x_6411_ = l_Array_append___redArg(v___x_6409_, v___x_6410_);
lean_dec_ref(v___x_6410_);
v___x_6412_ = l_Lean_Parser_Tactic_mkOptConfig(v___x_6411_);
return v___x_6412_;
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
