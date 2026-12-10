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
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Syntax_decodeNatLitVal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_decodeNatLitVal_x3f___closed__0 = (const lean_object*)&l_Lean_Syntax_decodeNatLitVal_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNatLitVal_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNatLitVal_x3f___boxed(lean_object*);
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
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1207_, lean_object* v_x_1208_, lean_object* v_x_1209_){
_start:
{
if (lean_obj_tag(v_x_1209_) == 0)
{
lean_dec(v_x_1207_);
return v_x_1208_;
}
else
{
lean_object* v_head_1210_; lean_object* v_tail_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1222_; 
v_head_1210_ = lean_ctor_get(v_x_1209_, 0);
v_tail_1211_ = lean_ctor_get(v_x_1209_, 1);
v_isSharedCheck_1222_ = !lean_is_exclusive(v_x_1209_);
if (v_isSharedCheck_1222_ == 0)
{
v___x_1213_ = v_x_1209_;
v_isShared_1214_ = v_isSharedCheck_1222_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_tail_1211_);
lean_inc(v_head_1210_);
lean_dec(v_x_1209_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1222_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1216_; 
lean_inc(v_x_1207_);
if (v_isShared_1214_ == 0)
{
lean_ctor_set_tag(v___x_1213_, 5);
lean_ctor_set(v___x_1213_, 1, v_x_1207_);
lean_ctor_set(v___x_1213_, 0, v_x_1208_);
v___x_1216_ = v___x_1213_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v_x_1208_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v_x_1207_);
v___x_1216_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1217_ = l_String_quote(v_head_1210_);
v___x_1218_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
v___x_1219_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1219_, 0, v___x_1216_);
lean_ctor_set(v___x_1219_, 1, v___x_1218_);
v_x_1208_ = v___x_1219_;
v_x_1209_ = v_tail_1211_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1(lean_object* v_x_1223_, lean_object* v_x_1224_, lean_object* v_x_1225_){
_start:
{
if (lean_obj_tag(v_x_1225_) == 0)
{
lean_dec(v_x_1223_);
return v_x_1224_;
}
else
{
lean_object* v_head_1226_; lean_object* v_tail_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1238_; 
v_head_1226_ = lean_ctor_get(v_x_1225_, 0);
v_tail_1227_ = lean_ctor_get(v_x_1225_, 1);
v_isSharedCheck_1238_ = !lean_is_exclusive(v_x_1225_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1229_ = v_x_1225_;
v_isShared_1230_ = v_isSharedCheck_1238_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_tail_1227_);
lean_inc(v_head_1226_);
lean_dec(v_x_1225_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1238_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v___x_1232_; 
lean_inc(v_x_1223_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set_tag(v___x_1229_, 5);
lean_ctor_set(v___x_1229_, 1, v_x_1223_);
lean_ctor_set(v___x_1229_, 0, v_x_1224_);
v___x_1232_ = v___x_1229_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_x_1224_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v_x_1223_);
v___x_1232_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1233_ = l_String_quote(v_head_1226_);
v___x_1234_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
v___x_1235_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1235_, 0, v___x_1232_);
lean_ctor_set(v___x_1235_, 1, v___x_1234_);
v___x_1236_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1_spec__3(v_x_1223_, v___x_1235_, v_tail_1227_);
return v___x_1236_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(lean_object* v___y_1239_){
_start:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1240_ = l_String_quote(v___y_1239_);
v___x_1241_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1240_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0(lean_object* v_x_1242_, lean_object* v_x_1243_){
_start:
{
if (lean_obj_tag(v_x_1242_) == 0)
{
lean_object* v___x_1244_; 
lean_dec(v_x_1243_);
v___x_1244_ = lean_box(0);
return v___x_1244_;
}
else
{
lean_object* v_tail_1245_; 
v_tail_1245_ = lean_ctor_get(v_x_1242_, 1);
if (lean_obj_tag(v_tail_1245_) == 0)
{
lean_object* v_head_1246_; lean_object* v___x_1247_; 
lean_dec(v_x_1243_);
v_head_1246_ = lean_ctor_get(v_x_1242_, 0);
lean_inc(v_head_1246_);
lean_dec_ref_known(v_x_1242_, 2);
v___x_1247_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(v_head_1246_);
return v___x_1247_;
}
else
{
lean_object* v_head_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; 
lean_inc(v_tail_1245_);
v_head_1248_ = lean_ctor_get(v_x_1242_, 0);
lean_inc(v_head_1248_);
lean_dec_ref_known(v_x_1242_, 2);
v___x_1249_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0___lam__0(v_head_1248_);
v___x_1250_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0_spec__1(v_x_1243_, v___x_1249_, v_tail_1245_);
return v___x_1250_;
}
}
}
}
static lean_object* _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1262_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__2));
v___x_1263_ = lean_string_length(v___x_1262_);
return v___x_1263_;
}
}
static lean_object* _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__7);
v___x_1265_ = lean_nat_to_int(v___x_1264_);
return v___x_1265_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(lean_object* v_a_1270_){
_start:
{
if (lean_obj_tag(v_a_1270_) == 0)
{
lean_object* v___x_1271_; 
v___x_1271_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1));
return v___x_1271_;
}
else
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1272_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1273_ = l_Std_Format_joinSep___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__0(v_a_1270_, v___x_1272_);
v___x_1274_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8);
v___x_1275_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9));
v___x_1276_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1275_);
lean_ctor_set(v___x_1276_, 1, v___x_1273_);
v___x_1277_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1278_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1276_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
v___x_1279_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1274_);
lean_ctor_set(v___x_1279_, 1, v___x_1278_);
v___x_1280_ = l_Std_Format_fill(v___x_1279_);
return v___x_1280_;
}
}
}
static lean_object* _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3(void){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = lean_unsigned_to_nat(2u);
v___x_1288_ = lean_nat_to_int(v___x_1287_);
return v___x_1288_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4(void){
_start:
{
lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1289_ = lean_unsigned_to_nat(1u);
v___x_1290_ = lean_nat_to_int(v___x_1289_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprPreresolved_repr(lean_object* v_x_1297_, lean_object* v_prec_1298_){
_start:
{
if (lean_obj_tag(v_x_1297_) == 0)
{
lean_object* v_ns_1299_; lean_object* v___y_1301_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v_ns_1299_ = lean_ctor_get(v_x_1297_, 0);
lean_inc(v_ns_1299_);
lean_dec_ref_known(v_x_1297_, 1);
v___x_1310_ = lean_unsigned_to_nat(1024u);
v___x_1311_ = lean_nat_dec_le(v___x_1310_, v_prec_1298_);
if (v___x_1311_ == 0)
{
lean_object* v___x_1312_; 
v___x_1312_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1301_ = v___x_1312_;
goto v___jp_1300_;
}
else
{
lean_object* v___x_1313_; 
v___x_1313_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1301_ = v___x_1313_;
goto v___jp_1300_;
}
v___jp_1300_:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1302_ = ((lean_object*)(l_Lean_Syntax_instReprPreresolved_repr___closed__2));
v___x_1303_ = lean_unsigned_to_nat(1024u);
v___x_1304_ = l_Lean_Name_reprPrec(v_ns_1299_, v___x_1303_);
v___x_1305_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1302_);
lean_ctor_set(v___x_1305_, 1, v___x_1304_);
lean_inc(v___y_1301_);
v___x_1306_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1306_, 0, v___y_1301_);
lean_ctor_set(v___x_1306_, 1, v___x_1305_);
v___x_1307_ = 0;
v___x_1308_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1308_, 0, v___x_1306_);
lean_ctor_set_uint8(v___x_1308_, sizeof(void*)*1, v___x_1307_);
v___x_1309_ = l_Repr_addAppParen(v___x_1308_, v_prec_1298_);
return v___x_1309_;
}
}
else
{
lean_object* v_n_1314_; lean_object* v_fields_1315_; lean_object* v___x_1317_; uint8_t v_isShared_1318_; uint8_t v_isSharedCheck_1339_; 
v_n_1314_ = lean_ctor_get(v_x_1297_, 0);
v_fields_1315_ = lean_ctor_get(v_x_1297_, 1);
v_isSharedCheck_1339_ = !lean_is_exclusive(v_x_1297_);
if (v_isSharedCheck_1339_ == 0)
{
v___x_1317_ = v_x_1297_;
v_isShared_1318_ = v_isSharedCheck_1339_;
goto v_resetjp_1316_;
}
else
{
lean_inc(v_fields_1315_);
lean_inc(v_n_1314_);
lean_dec(v_x_1297_);
v___x_1317_ = lean_box(0);
v_isShared_1318_ = v_isSharedCheck_1339_;
goto v_resetjp_1316_;
}
v_resetjp_1316_:
{
lean_object* v___y_1320_; lean_object* v___x_1335_; uint8_t v___x_1336_; 
v___x_1335_ = lean_unsigned_to_nat(1024u);
v___x_1336_ = lean_nat_dec_le(v___x_1335_, v_prec_1298_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; 
v___x_1337_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1320_ = v___x_1337_;
goto v___jp_1319_;
}
else
{
lean_object* v___x_1338_; 
v___x_1338_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1320_ = v___x_1338_;
goto v___jp_1319_;
}
v___jp_1319_:
{
lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1326_; 
v___x_1321_ = lean_box(1);
v___x_1322_ = ((lean_object*)(l_Lean_Syntax_instReprPreresolved_repr___closed__7));
v___x_1323_ = lean_unsigned_to_nat(1024u);
v___x_1324_ = l_Lean_Name_reprPrec(v_n_1314_, v___x_1323_);
if (v_isShared_1318_ == 0)
{
lean_ctor_set_tag(v___x_1317_, 5);
lean_ctor_set(v___x_1317_, 1, v___x_1324_);
lean_ctor_set(v___x_1317_, 0, v___x_1322_);
v___x_1326_ = v___x_1317_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1334_, 1, v___x_1324_);
v___x_1326_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; uint8_t v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1327_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
lean_ctor_set(v___x_1327_, 1, v___x_1321_);
v___x_1328_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(v_fields_1315_);
v___x_1329_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1327_);
lean_ctor_set(v___x_1329_, 1, v___x_1328_);
lean_inc(v___y_1320_);
v___x_1330_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1330_, 0, v___y_1320_);
lean_ctor_set(v___x_1330_, 1, v___x_1329_);
v___x_1331_ = 0;
v___x_1332_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1332_, 0, v___x_1330_);
lean_ctor_set_uint8(v___x_1332_, sizeof(void*)*1, v___x_1331_);
v___x_1333_ = l_Repr_addAppParen(v___x_1332_, v_prec_1298_);
return v___x_1333_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprPreresolved_repr___boxed(lean_object* v_x_1340_, lean_object* v_prec_1341_){
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l_Lean_Syntax_instReprPreresolved_repr(v_x_1340_, v_prec_1341_);
lean_dec(v_prec_1341_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0_spec__1(lean_object* v_a_1343_){
_start:
{
lean_object* v___x_1344_; 
v___x_1344_ = lean_nat_to_int(v_a_1343_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0(lean_object* v_a_1345_, lean_object* v_n_1346_){
_start:
{
lean_object* v___x_1347_; 
v___x_1347_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg(v_a_1345_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___boxed(lean_object* v_a_1348_, lean_object* v_n_1349_){
_start:
{
lean_object* v_res_1350_; 
v_res_1350_ = l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0(v_a_1348_, v_n_1349_);
lean_dec(v_n_1349_);
return v_res_1350_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(lean_object* v___y_1353_){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; 
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = l_Lean_Syntax_instReprPreresolved_repr(v___y_1353_, v___x_1354_);
return v___x_1355_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4_spec__6(lean_object* v_x_1356_, lean_object* v_x_1357_, lean_object* v_x_1358_){
_start:
{
if (lean_obj_tag(v_x_1358_) == 0)
{
lean_dec(v_x_1356_);
return v_x_1357_;
}
else
{
lean_object* v_head_1359_; lean_object* v_tail_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1371_; 
v_head_1359_ = lean_ctor_get(v_x_1358_, 0);
v_tail_1360_ = lean_ctor_get(v_x_1358_, 1);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_x_1358_);
if (v_isSharedCheck_1371_ == 0)
{
v___x_1362_ = v_x_1358_;
v_isShared_1363_ = v_isSharedCheck_1371_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_tail_1360_);
lean_inc(v_head_1359_);
lean_dec(v_x_1358_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1371_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v___x_1365_; 
lean_inc(v_x_1356_);
if (v_isShared_1363_ == 0)
{
lean_ctor_set_tag(v___x_1362_, 5);
lean_ctor_set(v___x_1362_, 1, v_x_1356_);
lean_ctor_set(v___x_1362_, 0, v_x_1357_);
v___x_1365_ = v___x_1362_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v_x_1357_);
lean_ctor_set(v_reuseFailAlloc_1370_, 1, v_x_1356_);
v___x_1365_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1366_ = lean_unsigned_to_nat(0u);
v___x_1367_ = l_Lean_Syntax_instReprPreresolved_repr(v_head_1359_, v___x_1366_);
v___x_1368_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1368_, 0, v___x_1365_);
lean_ctor_set(v___x_1368_, 1, v___x_1367_);
v_x_1357_ = v___x_1368_;
v_x_1358_ = v_tail_1360_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4(lean_object* v_x_1372_, lean_object* v_x_1373_, lean_object* v_x_1374_){
_start:
{
if (lean_obj_tag(v_x_1374_) == 0)
{
lean_dec(v_x_1372_);
return v_x_1373_;
}
else
{
lean_object* v_head_1375_; lean_object* v_tail_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1387_; 
v_head_1375_ = lean_ctor_get(v_x_1374_, 0);
v_tail_1376_ = lean_ctor_get(v_x_1374_, 1);
v_isSharedCheck_1387_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1387_ == 0)
{
v___x_1378_ = v_x_1374_;
v_isShared_1379_ = v_isSharedCheck_1387_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_tail_1376_);
lean_inc(v_head_1375_);
lean_dec(v_x_1374_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1387_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1381_; 
lean_inc(v_x_1372_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set_tag(v___x_1378_, 5);
lean_ctor_set(v___x_1378_, 1, v_x_1372_);
lean_ctor_set(v___x_1378_, 0, v_x_1373_);
v___x_1381_ = v___x_1378_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v_x_1373_);
lean_ctor_set(v_reuseFailAlloc_1386_, 1, v_x_1372_);
v___x_1381_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1382_ = lean_unsigned_to_nat(0u);
v___x_1383_ = l_Lean_Syntax_instReprPreresolved_repr(v_head_1375_, v___x_1382_);
v___x_1384_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1381_);
lean_ctor_set(v___x_1384_, 1, v___x_1383_);
v___x_1385_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4_spec__6(v_x_1372_, v___x_1384_, v_tail_1376_);
return v___x_1385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2(lean_object* v_x_1388_, lean_object* v_x_1389_){
_start:
{
if (lean_obj_tag(v_x_1388_) == 0)
{
lean_object* v___x_1390_; 
lean_dec(v_x_1389_);
v___x_1390_ = lean_box(0);
return v___x_1390_;
}
else
{
lean_object* v_tail_1391_; 
v_tail_1391_ = lean_ctor_get(v_x_1388_, 1);
if (lean_obj_tag(v_tail_1391_) == 0)
{
lean_object* v_head_1392_; lean_object* v___x_1393_; 
lean_dec(v_x_1389_);
v_head_1392_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_head_1392_);
lean_dec_ref_known(v_x_1388_, 2);
v___x_1393_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(v_head_1392_);
return v___x_1393_;
}
else
{
lean_object* v_head_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; 
lean_inc(v_tail_1391_);
v_head_1394_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_head_1394_);
lean_dec_ref_known(v_x_1388_, 2);
v___x_1395_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2___lam__0(v_head_1394_);
v___x_1396_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2_spec__4(v_x_1389_, v___x_1395_, v_tail_1391_);
return v___x_1396_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(lean_object* v_a_1397_){
_start:
{
if (lean_obj_tag(v_a_1397_) == 0)
{
lean_object* v___x_1398_; 
v___x_1398_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__1));
return v___x_1398_;
}
else
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; uint8_t v___x_1407_; lean_object* v___x_1408_; 
v___x_1399_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1400_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Syntax_instRepr_repr_spec__1_spec__2(v_a_1397_, v___x_1399_);
v___x_1401_ = lean_obj_once(&l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8, &l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8_once, _init_l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__8);
v___x_1402_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__9));
v___x_1403_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
lean_ctor_set(v___x_1403_, 1, v___x_1400_);
v___x_1404_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1405_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1403_);
lean_ctor_set(v___x_1405_, 1, v___x_1404_);
v___x_1406_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1401_);
lean_ctor_set(v___x_1406_, 1, v___x_1405_);
v___x_1407_ = 0;
v___x_1408_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1408_, 0, v___x_1406_);
lean_ctor_set_uint8(v___x_1408_, sizeof(void*)*1, v___x_1407_);
return v___x_1408_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1418_, lean_object* v_x_1419_, lean_object* v_x_1420_){
_start:
{
if (lean_obj_tag(v_x_1420_) == 0)
{
lean_dec(v_x_1418_);
return v_x_1419_;
}
else
{
lean_object* v_head_1421_; lean_object* v_tail_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1433_; 
v_head_1421_ = lean_ctor_get(v_x_1420_, 0);
v_tail_1422_ = lean_ctor_get(v_x_1420_, 1);
v_isSharedCheck_1433_ = !lean_is_exclusive(v_x_1420_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1424_ = v_x_1420_;
v_isShared_1425_ = v_isSharedCheck_1433_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_tail_1422_);
lean_inc(v_head_1421_);
lean_dec(v_x_1420_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1433_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v___x_1427_; 
lean_inc(v_x_1418_);
if (v_isShared_1425_ == 0)
{
lean_ctor_set_tag(v___x_1424_, 5);
lean_ctor_set(v___x_1424_, 1, v_x_1418_);
lean_ctor_set(v___x_1424_, 0, v_x_1419_);
v___x_1427_ = v___x_1424_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_x_1419_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v_x_1418_);
v___x_1427_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1428_ = lean_unsigned_to_nat(0u);
v___x_1429_ = l_Lean_Syntax_instRepr_repr(v_head_1421_, v___x_1428_);
v___x_1430_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1427_);
lean_ctor_set(v___x_1430_, 1, v___x_1429_);
v_x_1419_ = v___x_1430_;
v_x_1420_ = v_tail_1422_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1(lean_object* v_x_1434_, lean_object* v_x_1435_, lean_object* v_x_1436_){
_start:
{
if (lean_obj_tag(v_x_1436_) == 0)
{
lean_dec(v_x_1434_);
return v_x_1435_;
}
else
{
lean_object* v_head_1437_; lean_object* v_tail_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1449_; 
v_head_1437_ = lean_ctor_get(v_x_1436_, 0);
v_tail_1438_ = lean_ctor_get(v_x_1436_, 1);
v_isSharedCheck_1449_ = !lean_is_exclusive(v_x_1436_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1440_ = v_x_1436_;
v_isShared_1441_ = v_isSharedCheck_1449_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_tail_1438_);
lean_inc(v_head_1437_);
lean_dec(v_x_1436_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1449_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1443_; 
lean_inc(v_x_1434_);
if (v_isShared_1441_ == 0)
{
lean_ctor_set_tag(v___x_1440_, 5);
lean_ctor_set(v___x_1440_, 1, v_x_1434_);
lean_ctor_set(v___x_1440_, 0, v_x_1435_);
v___x_1443_ = v___x_1440_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v_x_1435_);
lean_ctor_set(v_reuseFailAlloc_1448_, 1, v_x_1434_);
v___x_1443_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1444_ = lean_unsigned_to_nat(0u);
v___x_1445_ = l_Lean_Syntax_instRepr_repr(v_head_1437_, v___x_1444_);
v___x_1446_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1443_);
lean_ctor_set(v___x_1446_, 1, v___x_1445_);
v___x_1447_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1_spec__3(v_x_1434_, v___x_1446_, v_tail_1438_);
return v___x_1447_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0(lean_object* v_x_1450_, lean_object* v_x_1451_){
_start:
{
if (lean_obj_tag(v_x_1450_) == 0)
{
lean_object* v___x_1452_; 
lean_dec(v_x_1451_);
v___x_1452_ = lean_box(0);
return v___x_1452_;
}
else
{
lean_object* v_tail_1453_; 
v_tail_1453_ = lean_ctor_get(v_x_1450_, 1);
if (lean_obj_tag(v_tail_1453_) == 0)
{
lean_object* v_head_1454_; lean_object* v___x_1455_; 
lean_dec(v_x_1451_);
v_head_1454_ = lean_ctor_get(v_x_1450_, 0);
lean_inc(v_head_1454_);
lean_dec_ref_known(v_x_1450_, 2);
v___x_1455_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(v_head_1454_);
return v___x_1455_;
}
else
{
lean_object* v_head_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
lean_inc(v_tail_1453_);
v_head_1456_ = lean_ctor_get(v_x_1450_, 0);
lean_inc(v_head_1456_);
lean_dec_ref_known(v_x_1450_, 2);
v___x_1457_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(v_head_1456_);
v___x_1458_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0_spec__1(v_x_1451_, v___x_1457_, v_tail_1453_);
return v___x_1458_;
}
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__0));
v___x_1461_ = lean_string_length(v___x_1460_);
return v___x_1461_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1462_ = lean_obj_once(&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1, &l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1_once, _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__1);
v___x_1463_ = lean_nat_to_int(v___x_1462_);
return v___x_1463_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0(lean_object* v_xs_1469_){
_start:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; uint8_t v___x_1472_; 
v___x_1470_ = lean_array_get_size(v_xs_1469_);
v___x_1471_ = lean_unsigned_to_nat(0u);
v___x_1472_ = lean_nat_dec_eq(v___x_1470_, v___x_1471_);
if (v___x_1472_ == 0)
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1473_ = lean_array_to_list(v_xs_1469_);
v___x_1474_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__5));
v___x_1475_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0(v___x_1473_, v___x_1474_);
v___x_1476_ = lean_obj_once(&l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2, &l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2_once, _init_l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__2);
v___x_1477_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__3));
v___x_1478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
lean_ctor_set(v___x_1478_, 1, v___x_1475_);
v___x_1479_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__10));
v___x_1480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1478_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
v___x_1481_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1476_);
lean_ctor_set(v___x_1481_, 1, v___x_1480_);
v___x_1482_ = l_Std_Format_fill(v___x_1481_);
return v___x_1482_;
}
else
{
lean_object* v___x_1483_; 
lean_dec_ref(v_xs_1469_);
v___x_1483_ = ((lean_object*)(l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0___closed__5));
return v___x_1483_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instRepr_repr(lean_object* v_x_1497_, lean_object* v_prec_1498_){
_start:
{
lean_object* v___y_1500_; 
switch(lean_obj_tag(v_x_1497_))
{
case 0:
{
lean_object* v___x_1506_; uint8_t v___x_1507_; 
v___x_1506_ = lean_unsigned_to_nat(1024u);
v___x_1507_ = lean_nat_dec_le(v___x_1506_, v_prec_1498_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; 
v___x_1508_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1500_ = v___x_1508_;
goto v___jp_1499_;
}
else
{
lean_object* v___x_1509_; 
v___x_1509_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1500_ = v___x_1509_;
goto v___jp_1499_;
}
}
case 1:
{
lean_object* v_info_1510_; lean_object* v_kind_1511_; lean_object* v_args_1512_; lean_object* v___y_1514_; lean_object* v___x_1530_; uint8_t v___x_1531_; 
v_info_1510_ = lean_ctor_get(v_x_1497_, 0);
lean_inc(v_info_1510_);
v_kind_1511_ = lean_ctor_get(v_x_1497_, 1);
lean_inc(v_kind_1511_);
v_args_1512_ = lean_ctor_get(v_x_1497_, 2);
lean_inc_ref(v_args_1512_);
lean_dec_ref_known(v_x_1497_, 3);
v___x_1530_ = lean_unsigned_to_nat(1024u);
v___x_1531_ = lean_nat_dec_le(v___x_1530_, v_prec_1498_);
if (v___x_1531_ == 0)
{
lean_object* v___x_1532_; 
v___x_1532_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1514_ = v___x_1532_;
goto v___jp_1513_;
}
else
{
lean_object* v___x_1533_; 
v___x_1533_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1514_ = v___x_1533_;
goto v___jp_1513_;
}
v___jp_1513_:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; uint8_t v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1515_ = lean_box(1);
v___x_1516_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__4));
v___x_1517_ = lean_unsigned_to_nat(1024u);
v___x_1518_ = l_instReprSourceInfo_repr(v_info_1510_, v___x_1517_);
v___x_1519_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1516_);
lean_ctor_set(v___x_1519_, 1, v___x_1518_);
v___x_1520_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1519_);
lean_ctor_set(v___x_1520_, 1, v___x_1515_);
v___x_1521_ = l_Lean_Name_reprPrec(v_kind_1511_, v___x_1517_);
v___x_1522_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1520_);
lean_ctor_set(v___x_1522_, 1, v___x_1521_);
v___x_1523_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1522_);
lean_ctor_set(v___x_1523_, 1, v___x_1515_);
v___x_1524_ = l_Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0(v_args_1512_);
v___x_1525_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1523_);
lean_ctor_set(v___x_1525_, 1, v___x_1524_);
lean_inc(v___y_1514_);
v___x_1526_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___y_1514_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
v___x_1527_ = 0;
v___x_1528_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1528_, 0, v___x_1526_);
lean_ctor_set_uint8(v___x_1528_, sizeof(void*)*1, v___x_1527_);
v___x_1529_ = l_Repr_addAppParen(v___x_1528_, v_prec_1498_);
return v___x_1529_;
}
}
case 2:
{
lean_object* v_info_1534_; lean_object* v_val_1535_; lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1560_; 
v_info_1534_ = lean_ctor_get(v_x_1497_, 0);
v_val_1535_ = lean_ctor_get(v_x_1497_, 1);
v_isSharedCheck_1560_ = !lean_is_exclusive(v_x_1497_);
if (v_isSharedCheck_1560_ == 0)
{
v___x_1537_ = v_x_1497_;
v_isShared_1538_ = v_isSharedCheck_1560_;
goto v_resetjp_1536_;
}
else
{
lean_inc(v_val_1535_);
lean_inc(v_info_1534_);
lean_dec(v_x_1497_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1560_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v___y_1540_; lean_object* v___x_1556_; uint8_t v___x_1557_; 
v___x_1556_ = lean_unsigned_to_nat(1024u);
v___x_1557_ = lean_nat_dec_le(v___x_1556_, v_prec_1498_);
if (v___x_1557_ == 0)
{
lean_object* v___x_1558_; 
v___x_1558_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1540_ = v___x_1558_;
goto v___jp_1539_;
}
else
{
lean_object* v___x_1559_; 
v___x_1559_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1540_ = v___x_1559_;
goto v___jp_1539_;
}
v___jp_1539_:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1546_; 
v___x_1541_ = lean_box(1);
v___x_1542_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__7));
v___x_1543_ = lean_unsigned_to_nat(1024u);
v___x_1544_ = l_instReprSourceInfo_repr(v_info_1534_, v___x_1543_);
if (v_isShared_1538_ == 0)
{
lean_ctor_set_tag(v___x_1537_, 5);
lean_ctor_set(v___x_1537_, 1, v___x_1544_);
lean_ctor_set(v___x_1537_, 0, v___x_1542_);
v___x_1546_ = v___x_1537_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1542_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v___x_1544_);
v___x_1546_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; uint8_t v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; 
v___x_1547_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
lean_ctor_set(v___x_1547_, 1, v___x_1541_);
v___x_1548_ = l_String_quote(v_val_1535_);
v___x_1549_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1548_);
v___x_1550_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1547_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
lean_inc(v___y_1540_);
v___x_1551_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___y_1540_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
v___x_1552_ = 0;
v___x_1553_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1553_, 0, v___x_1551_);
lean_ctor_set_uint8(v___x_1553_, sizeof(void*)*1, v___x_1552_);
v___x_1554_ = l_Repr_addAppParen(v___x_1553_, v_prec_1498_);
return v___x_1554_;
}
}
}
}
default: 
{
lean_object* v_info_1561_; lean_object* v_rawVal_1562_; lean_object* v_val_1563_; lean_object* v_preresolved_1564_; lean_object* v___y_1566_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v_info_1561_ = lean_ctor_get(v_x_1497_, 0);
lean_inc(v_info_1561_);
v_rawVal_1562_ = lean_ctor_get(v_x_1497_, 1);
lean_inc_ref(v_rawVal_1562_);
v_val_1563_ = lean_ctor_get(v_x_1497_, 2);
lean_inc(v_val_1563_);
v_preresolved_1564_ = lean_ctor_get(v_x_1497_, 3);
lean_inc(v_preresolved_1564_);
lean_dec_ref_known(v_x_1497_, 4);
v___x_1589_ = lean_unsigned_to_nat(1024u);
v___x_1590_ = lean_nat_dec_le(v___x_1589_, v_prec_1498_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_1566_ = v___x_1591_;
goto v___jp_1565_;
}
else
{
lean_object* v___x_1592_; 
v___x_1592_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_1566_ = v___x_1592_;
goto v___jp_1565_;
}
v___jp_1565_:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; uint8_t v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1567_ = lean_box(1);
v___x_1568_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__10));
v___x_1569_ = lean_unsigned_to_nat(1024u);
v___x_1570_ = l_instReprSourceInfo_repr(v_info_1561_, v___x_1569_);
v___x_1571_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1571_, 0, v___x_1568_);
lean_ctor_set(v___x_1571_, 1, v___x_1570_);
v___x_1572_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1571_);
lean_ctor_set(v___x_1572_, 1, v___x_1567_);
v___x_1573_ = lean_substring_tostring(v_rawVal_1562_);
v___x_1574_ = l_String_quote(v___x_1573_);
v___x_1575_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__11));
v___x_1576_ = lean_string_append(v___x_1574_, v___x_1575_);
v___x_1577_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1576_);
v___x_1578_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1572_);
lean_ctor_set(v___x_1578_, 1, v___x_1577_);
v___x_1579_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1578_);
lean_ctor_set(v___x_1579_, 1, v___x_1567_);
v___x_1580_ = l_Lean_Name_reprPrec(v_val_1563_, v___x_1569_);
v___x_1581_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1579_);
lean_ctor_set(v___x_1581_, 1, v___x_1580_);
v___x_1582_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1581_);
lean_ctor_set(v___x_1582_, 1, v___x_1567_);
v___x_1583_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(v_preresolved_1564_);
v___x_1584_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1584_, 0, v___x_1582_);
lean_ctor_set(v___x_1584_, 1, v___x_1583_);
lean_inc(v___y_1566_);
v___x_1585_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___y_1566_);
lean_ctor_set(v___x_1585_, 1, v___x_1584_);
v___x_1586_ = 0;
v___x_1587_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1587_, 0, v___x_1585_);
lean_ctor_set_uint8(v___x_1587_, sizeof(void*)*1, v___x_1586_);
v___x_1588_ = l_Repr_addAppParen(v___x_1587_, v_prec_1498_);
return v___x_1588_;
}
}
}
v___jp_1499_:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; uint8_t v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1501_ = ((lean_object*)(l_Lean_Syntax_instRepr_repr___closed__1));
lean_inc(v___y_1500_);
v___x_1502_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___y_1500_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = 0;
v___x_1504_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1504_, 0, v___x_1502_);
lean_ctor_set_uint8(v___x_1504_, sizeof(void*)*1, v___x_1503_);
v___x_1505_ = l_Repr_addAppParen(v___x_1504_, v_prec_1498_);
return v___x_1505_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Syntax_instRepr_repr_spec__0_spec__0___lam__0(lean_object* v___y_1593_){
_start:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1594_ = lean_unsigned_to_nat(0u);
v___x_1595_ = l_Lean_Syntax_instRepr_repr(v___y_1593_, v___x_1594_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instRepr_repr___boxed(lean_object* v_x_1596_, lean_object* v_prec_1597_){
_start:
{
lean_object* v_res_1598_; 
v_res_1598_ = l_Lean_Syntax_instRepr_repr(v_x_1596_, v_prec_1597_);
lean_dec(v_prec_1597_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1(lean_object* v_a_1599_, lean_object* v_n_1600_){
_start:
{
lean_object* v___x_1601_; 
v___x_1601_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___redArg(v_a_1599_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1___boxed(lean_object* v_a_1602_, lean_object* v_n_1603_){
_start:
{
lean_object* v_res_1604_; 
v_res_1604_ = l_List_repr___at___00Lean_Syntax_instRepr_repr_spec__1(v_a_1602_, v_n_1603_);
lean_dec(v_n_1603_);
return v_res_1604_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = lean_unsigned_to_nat(7u);
v___x_1621_ = lean_nat_to_int(v___x_1620_);
return v___x_1621_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1623_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__0));
v___x_1624_ = lean_string_length(v___x_1623_);
return v___x_1624_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__9);
v___x_1626_ = lean_nat_to_int(v___x_1625_);
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg(lean_object* v_x_1631_){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; uint8_t v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; 
v___x_1632_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__6));
v___x_1633_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_1634_ = lean_unsigned_to_nat(0u);
v___x_1635_ = l_Lean_Syntax_instRepr_repr(v_x_1631_, v___x_1634_);
v___x_1636_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1636_, 0, v___x_1633_);
lean_ctor_set(v___x_1636_, 1, v___x_1635_);
v___x_1637_ = 0;
v___x_1638_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1638_, 0, v___x_1636_);
lean_ctor_set_uint8(v___x_1638_, sizeof(void*)*1, v___x_1637_);
v___x_1639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1632_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
v___x_1640_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_1641_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_1642_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1641_);
lean_ctor_set(v___x_1642_, 1, v___x_1639_);
v___x_1643_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_1644_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1642_);
lean_ctor_set(v___x_1644_, 1, v___x_1643_);
v___x_1645_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1640_);
lean_ctor_set(v___x_1645_, 1, v___x_1644_);
v___x_1646_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1646_, 0, v___x_1645_);
lean_ctor_set_uint8(v___x_1646_, sizeof(void*)*1, v___x_1637_);
return v___x_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr(lean_object* v_ks_1647_, lean_object* v_x_1648_, lean_object* v_prec_1649_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_x_1648_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax_repr___boxed(lean_object* v_ks_1651_, lean_object* v_x_1652_, lean_object* v_prec_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l_Lean_Syntax_instReprTSyntax_repr(v_ks_1651_, v_x_1652_, v_prec_1653_);
lean_dec(v_prec_1653_);
lean_dec(v_ks_1651_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprTSyntax(lean_object* v_ks_1655_){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = lean_alloc_closure((void*)(l_Lean_Syntax_instReprTSyntax_repr___boxed), 3, 1);
lean_closure_set(v___x_1656_, 0, v_ks_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0(lean_object* v_stx_1657_){
_start:
{
lean_inc(v_stx_1657_);
return v_stx_1657_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0___boxed(lean_object* v_stx_1658_){
_start:
{
lean_object* v_res_1659_; 
v_res_1659_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___lam__0(v_stx_1658_);
lean_dec(v_stx_1658_);
return v_res_1659_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg(){
_start:
{
lean_object* v___f_1662_; 
v___f_1662_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___boxed(lean_object* v___dummy_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg();
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil(lean_object* v_k_1665_, lean_object* v_ks_1666_){
_start:
{
lean_object* v___f_1667_; 
v___f_1667_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___boxed(lean_object* v_k_1668_, lean_object* v_ks_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil(v_k_1668_, v_ks_1669_);
lean_dec(v_ks_1669_);
lean_dec(v_k_1668_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg(){
_start:
{
lean_object* v___f_1672_; 
v___f_1672_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg___boxed(lean_object* v___dummy_1673_){
_start:
{
lean_object* v_res_1674_; 
v_res_1674_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKind___redArg();
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind(lean_object* v_ks_1675_, lean_object* v_k_x27_1676_){
_start:
{
lean_object* v___f_1677_; 
v___f_1677_ = ((lean_object*)(l_Lean_TSyntax_instCoeConsSyntaxNodeKindNil___redArg___closed__0));
return v___f_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeConsSyntaxNodeKind___boxed(lean_object* v_ks_1678_, lean_object* v_k_x27_1679_){
_start:
{
lean_object* v_res_1680_; 
v_res_1680_ = l_Lean_TSyntax_instCoeConsSyntaxNodeKind(v_ks_1678_, v_k_x27_1679_);
lean_dec(v_k_x27_1679_);
lean_dec(v_ks_1678_);
return v_res_1680_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeIdentTerm___lam__0(lean_object* v_s_1681_){
_start:
{
lean_inc(v_s_1681_);
return v_s_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeIdentTerm___lam__0___boxed(lean_object* v_s_1682_){
_start:
{
lean_object* v_res_1683_; 
v_res_1683_ = l_Lean_TSyntax_instCoeIdentTerm___lam__0(v_s_1682_);
lean_dec(v_s_1682_);
return v_res_1683_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_instCoeDepTermMkIdentIdent(lean_object* v_info_1686_, lean_object* v_ss_1687_, lean_object* v_n_1688_, lean_object* v_res_1689_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1690_, 0, v_info_1686_);
lean_ctor_set(v___x_1690_, 1, v_ss_1687_);
lean_ctor_set(v___x_1690_, 2, v_n_1688_);
lean_ctor_set(v___x_1690_, 3, v_res_1689_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg(){
_start:
{
lean_object* v___f_1700_; 
v___f_1700_ = ((lean_object*)(l_Lean_TSyntax_instCoeIdentTerm___closed__0));
return v___f_1700_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg___boxed(lean_object* v___dummy_1701_){
_start:
{
lean_object* v_res_1702_; 
v_res_1702_ = l_Lean_TSyntax_Compat_instCoeTailSyntax___redArg();
return v_res_1702_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax(lean_object* v_k_1703_){
_start:
{
lean_object* v___f_1704_; 
v___f_1704_ = ((lean_object*)(l_Lean_TSyntax_instCoeIdentTerm___closed__0));
return v___f_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailSyntax___boxed(lean_object* v_k_1705_){
_start:
{
lean_object* v_res_1706_; 
v_res_1706_ = l_Lean_TSyntax_Compat_instCoeTailSyntax(v_k_1705_);
lean_dec(v_k_1705_);
return v_res_1706_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSyntaxArray(lean_object* v_k_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = lean_alloc_closure((void*)(l_Lean_TSyntaxArray_mkImpl___boxed), 2, 1);
lean_closure_set(v___x_1708_, 0, v_k_1707_);
return v___x_1708_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(lean_object* v_x_1709_, lean_object* v_x_1710_){
_start:
{
if (lean_obj_tag(v_x_1709_) == 0)
{
if (lean_obj_tag(v_x_1710_) == 0)
{
uint8_t v___x_1711_; 
v___x_1711_ = 1;
return v___x_1711_;
}
else
{
uint8_t v___x_1712_; 
v___x_1712_ = 0;
return v___x_1712_;
}
}
else
{
if (lean_obj_tag(v_x_1710_) == 0)
{
uint8_t v___x_1713_; 
v___x_1713_ = 0;
return v___x_1713_;
}
else
{
lean_object* v_head_1714_; lean_object* v_tail_1715_; lean_object* v_head_1716_; lean_object* v_tail_1717_; uint8_t v___x_1718_; 
v_head_1714_ = lean_ctor_get(v_x_1709_, 0);
v_tail_1715_ = lean_ctor_get(v_x_1709_, 1);
v_head_1716_ = lean_ctor_get(v_x_1710_, 0);
v_tail_1717_ = lean_ctor_get(v_x_1710_, 1);
v___x_1718_ = lean_string_dec_eq(v_head_1714_, v_head_1716_);
if (v___x_1718_ == 0)
{
return v___x_1718_;
}
else
{
v_x_1709_ = v_tail_1715_;
v_x_1710_ = v_tail_1717_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0___boxed(lean_object* v_x_1720_, lean_object* v_x_1721_){
_start:
{
uint8_t v_res_1722_; lean_object* v_r_1723_; 
v_res_1722_ = l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(v_x_1720_, v_x_1721_);
lean_dec(v_x_1721_);
lean_dec(v_x_1720_);
v_r_1723_ = lean_box(v_res_1722_);
return v_r_1723_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_instBEqPreresolved_beq(lean_object* v_x_1724_, lean_object* v_x_1725_){
_start:
{
if (lean_obj_tag(v_x_1724_) == 0)
{
if (lean_obj_tag(v_x_1725_) == 0)
{
lean_object* v_ns_1726_; lean_object* v_ns_1727_; uint8_t v___x_1728_; 
v_ns_1726_ = lean_ctor_get(v_x_1724_, 0);
v_ns_1727_ = lean_ctor_get(v_x_1725_, 0);
v___x_1728_ = lean_name_eq(v_ns_1726_, v_ns_1727_);
return v___x_1728_;
}
else
{
uint8_t v___x_1729_; 
v___x_1729_ = 0;
return v___x_1729_;
}
}
else
{
if (lean_obj_tag(v_x_1725_) == 1)
{
lean_object* v_n_1730_; lean_object* v_fields_1731_; lean_object* v_n_1732_; lean_object* v_fields_1733_; uint8_t v___x_1734_; 
v_n_1730_ = lean_ctor_get(v_x_1724_, 0);
v_fields_1731_ = lean_ctor_get(v_x_1724_, 1);
v_n_1732_ = lean_ctor_get(v_x_1725_, 0);
v_fields_1733_ = lean_ctor_get(v_x_1725_, 1);
v___x_1734_ = lean_name_eq(v_n_1730_, v_n_1732_);
if (v___x_1734_ == 0)
{
return v___x_1734_;
}
else
{
uint8_t v___x_1735_; 
v___x_1735_ = l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(v_fields_1731_, v_fields_1733_);
return v___x_1735_;
}
}
else
{
uint8_t v___x_1736_; 
v___x_1736_ = 0;
return v___x_1736_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqPreresolved_beq___boxed(lean_object* v_x_1737_, lean_object* v_x_1738_){
_start:
{
uint8_t v_res_1739_; lean_object* v_r_1740_; 
v_res_1739_ = l_Lean_Syntax_instBEqPreresolved_beq(v_x_1737_, v_x_1738_);
lean_dec_ref(v_x_1738_);
lean_dec_ref(v_x_1737_);
v_r_1740_ = lean_box(v_res_1739_);
return v_r_1740_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_structEq_spec__1(lean_object* v_x_1743_, lean_object* v_x_1744_){
_start:
{
if (lean_obj_tag(v_x_1743_) == 0)
{
if (lean_obj_tag(v_x_1744_) == 0)
{
uint8_t v___x_1745_; 
v___x_1745_ = 1;
return v___x_1745_;
}
else
{
uint8_t v___x_1746_; 
v___x_1746_ = 0;
return v___x_1746_;
}
}
else
{
if (lean_obj_tag(v_x_1744_) == 0)
{
uint8_t v___x_1747_; 
v___x_1747_ = 0;
return v___x_1747_;
}
else
{
lean_object* v_head_1748_; lean_object* v_tail_1749_; lean_object* v_head_1750_; lean_object* v_tail_1751_; uint8_t v___x_1752_; 
v_head_1748_ = lean_ctor_get(v_x_1743_, 0);
v_tail_1749_ = lean_ctor_get(v_x_1743_, 1);
v_head_1750_ = lean_ctor_get(v_x_1744_, 0);
v_tail_1751_ = lean_ctor_get(v_x_1744_, 1);
v___x_1752_ = l_Lean_Syntax_instBEqPreresolved_beq(v_head_1748_, v_head_1750_);
if (v___x_1752_ == 0)
{
return v___x_1752_;
}
else
{
v_x_1743_ = v_tail_1749_;
v_x_1744_ = v_tail_1751_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_structEq_spec__1___boxed(lean_object* v_x_1754_, lean_object* v_x_1755_){
_start:
{
uint8_t v_res_1756_; lean_object* v_r_1757_; 
v_res_1756_ = l_List_beq___at___00Lean_Syntax_structEq_spec__1(v_x_1754_, v_x_1755_);
lean_dec(v_x_1755_);
lean_dec(v_x_1754_);
v_r_1757_ = lean_box(v_res_1756_);
return v_r_1757_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structEq(lean_object* v_x_1758_, lean_object* v_x_1759_){
_start:
{
switch(lean_obj_tag(v_x_1758_))
{
case 0:
{
if (lean_obj_tag(v_x_1759_) == 0)
{
uint8_t v___x_1760_; 
v___x_1760_ = 1;
return v___x_1760_;
}
else
{
uint8_t v___x_1761_; 
v___x_1761_ = 0;
return v___x_1761_;
}
}
case 1:
{
if (lean_obj_tag(v_x_1759_) == 1)
{
lean_object* v_kind_1762_; lean_object* v_args_1763_; lean_object* v_kind_1764_; lean_object* v_args_1765_; uint8_t v___x_1766_; 
v_kind_1762_ = lean_ctor_get(v_x_1758_, 1);
v_args_1763_ = lean_ctor_get(v_x_1758_, 2);
v_kind_1764_ = lean_ctor_get(v_x_1759_, 1);
v_args_1765_ = lean_ctor_get(v_x_1759_, 2);
v___x_1766_ = lean_name_eq(v_kind_1762_, v_kind_1764_);
if (v___x_1766_ == 0)
{
return v___x_1766_;
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; uint8_t v___x_1769_; 
v___x_1767_ = lean_array_get_size(v_args_1763_);
v___x_1768_ = lean_array_get_size(v_args_1765_);
v___x_1769_ = lean_nat_dec_eq(v___x_1767_, v___x_1768_);
if (v___x_1769_ == 0)
{
return v___x_1769_;
}
else
{
uint8_t v___x_1770_; 
v___x_1770_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_args_1763_, v_args_1765_, v___x_1767_);
return v___x_1770_;
}
}
}
else
{
uint8_t v___x_1771_; 
v___x_1771_ = 0;
return v___x_1771_;
}
}
case 2:
{
if (lean_obj_tag(v_x_1759_) == 2)
{
lean_object* v_val_1772_; lean_object* v_val_1773_; uint8_t v___x_1774_; 
v_val_1772_ = lean_ctor_get(v_x_1758_, 1);
v_val_1773_ = lean_ctor_get(v_x_1759_, 1);
v___x_1774_ = lean_string_dec_eq(v_val_1772_, v_val_1773_);
return v___x_1774_;
}
else
{
uint8_t v___x_1775_; 
v___x_1775_ = 0;
return v___x_1775_;
}
}
default: 
{
if (lean_obj_tag(v_x_1759_) == 3)
{
lean_object* v_rawVal_1776_; lean_object* v_val_1777_; lean_object* v_preresolved_1778_; lean_object* v_rawVal_1779_; lean_object* v_val_1780_; lean_object* v_preresolved_1781_; uint8_t v___x_1782_; 
v_rawVal_1776_ = lean_ctor_get(v_x_1758_, 1);
v_val_1777_ = lean_ctor_get(v_x_1758_, 2);
v_preresolved_1778_ = lean_ctor_get(v_x_1758_, 3);
v_rawVal_1779_ = lean_ctor_get(v_x_1759_, 1);
v_val_1780_ = lean_ctor_get(v_x_1759_, 2);
v_preresolved_1781_ = lean_ctor_get(v_x_1759_, 3);
lean_inc_ref(v_rawVal_1779_);
lean_inc_ref(v_rawVal_1776_);
v___x_1782_ = lean_substring_beq(v_rawVal_1776_, v_rawVal_1779_);
if (v___x_1782_ == 0)
{
return v___x_1782_;
}
else
{
uint8_t v___x_1783_; 
v___x_1783_ = lean_name_eq(v_val_1777_, v_val_1780_);
if (v___x_1783_ == 0)
{
return v___x_1783_;
}
else
{
uint8_t v___x_1784_; 
v___x_1784_ = l_List_beq___at___00Lean_Syntax_structEq_spec__1(v_preresolved_1778_, v_preresolved_1781_);
return v___x_1784_;
}
}
}
else
{
uint8_t v___x_1785_; 
v___x_1785_ = 0;
return v___x_1785_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(lean_object* v_xs_1786_, lean_object* v_ys_1787_, lean_object* v_x_1788_){
_start:
{
lean_object* v_zero_1789_; uint8_t v_isZero_1790_; 
v_zero_1789_ = lean_unsigned_to_nat(0u);
v_isZero_1790_ = lean_nat_dec_eq(v_x_1788_, v_zero_1789_);
if (v_isZero_1790_ == 1)
{
lean_dec(v_x_1788_);
return v_isZero_1790_;
}
else
{
lean_object* v_one_1791_; lean_object* v_n_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; uint8_t v___x_1795_; 
v_one_1791_ = lean_unsigned_to_nat(1u);
v_n_1792_ = lean_nat_sub(v_x_1788_, v_one_1791_);
lean_dec(v_x_1788_);
v___x_1793_ = lean_array_fget_borrowed(v_xs_1786_, v_n_1792_);
v___x_1794_ = lean_array_fget_borrowed(v_ys_1787_, v_n_1792_);
v___x_1795_ = l_Lean_Syntax_structEq(v___x_1793_, v___x_1794_);
if (v___x_1795_ == 0)
{
lean_dec(v_n_1792_);
return v___x_1795_;
}
else
{
v_x_1788_ = v_n_1792_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg___boxed(lean_object* v_xs_1797_, lean_object* v_ys_1798_, lean_object* v_x_1799_){
_start:
{
uint8_t v_res_1800_; lean_object* v_r_1801_; 
v_res_1800_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_xs_1797_, v_ys_1798_, v_x_1799_);
lean_dec_ref(v_ys_1798_);
lean_dec_ref(v_xs_1797_);
v_r_1801_ = lean_box(v_res_1800_);
return v_r_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structEq___boxed(lean_object* v_x_1802_, lean_object* v_x_1803_){
_start:
{
uint8_t v_res_1804_; lean_object* v_r_1805_; 
v_res_1804_ = l_Lean_Syntax_structEq(v_x_1802_, v_x_1803_);
lean_dec(v_x_1803_);
lean_dec(v_x_1802_);
v_r_1805_ = lean_box(v_res_1804_);
return v_r_1805_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0(lean_object* v_xs_1806_, lean_object* v_ys_1807_, lean_object* v_hsz_1808_, lean_object* v_x_1809_, lean_object* v_x_1810_){
_start:
{
uint8_t v___x_1811_; 
v___x_1811_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___redArg(v_xs_1806_, v_ys_1807_, v_x_1809_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0___boxed(lean_object* v_xs_1812_, lean_object* v_ys_1813_, lean_object* v_hsz_1814_, lean_object* v_x_1815_, lean_object* v_x_1816_){
_start:
{
uint8_t v_res_1817_; lean_object* v_r_1818_; 
v_res_1817_ = l_Array_isEqvAux___at___00Lean_Syntax_structEq_spec__0(v_xs_1812_, v_ys_1813_, v_hsz_1814_, v_x_1815_, v_x_1816_);
lean_dec_ref(v_ys_1813_);
lean_dec_ref(v_xs_1812_);
v_r_1818_ = lean_box(v_res_1817_);
return v_r_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___redArg(){
_start:
{
lean_object* v___f_1823_; 
v___f_1823_ = ((lean_object*)(l_Lean_Syntax_instBEqTSyntax___redArg___closed__0));
return v___f_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___redArg___boxed(lean_object* v___dummy_1824_){
_start:
{
lean_object* v_res_1825_; 
v_res_1825_ = l_Lean_Syntax_instBEqTSyntax___redArg();
return v_res_1825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax(lean_object* v_k_1826_){
_start:
{
lean_object* v___f_1827_; 
v___f_1827_ = ((lean_object*)(l_Lean_Syntax_instBEqTSyntax___redArg___closed__0));
return v___f_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqTSyntax___boxed(lean_object* v_k_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l_Lean_Syntax_instBEqTSyntax(v_k_1828_);
lean_dec(v_k_1828_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(lean_object* v_as_1830_, lean_object* v_i_1831_){
_start:
{
lean_object* v_zero_1832_; uint8_t v_isZero_1833_; 
v_zero_1832_ = lean_unsigned_to_nat(0u);
v_isZero_1833_ = lean_nat_dec_eq(v_i_1831_, v_zero_1832_);
if (v_isZero_1833_ == 1)
{
lean_object* v___x_1834_; 
lean_dec(v_i_1831_);
v___x_1834_ = lean_box(0);
return v___x_1834_;
}
else
{
lean_object* v_one_1835_; lean_object* v_n_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v_one_1835_ = lean_unsigned_to_nat(1u);
v_n_1836_ = lean_nat_sub(v_i_1831_, v_one_1835_);
lean_dec(v_i_1831_);
v___x_1837_ = lean_array_fget_borrowed(v_as_1830_, v_n_1836_);
v___x_1838_ = l_Lean_Syntax_getTailInfo_x3f(v___x_1837_);
if (lean_obj_tag(v___x_1838_) == 0)
{
v_i_1831_ = v_n_1836_;
goto _start;
}
else
{
lean_dec(v_n_1836_);
return v___x_1838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f(lean_object* v_x_1840_){
_start:
{
switch(lean_obj_tag(v_x_1840_))
{
case 2:
{
lean_object* v_info_1841_; lean_object* v___x_1842_; 
v_info_1841_ = lean_ctor_get(v_x_1840_, 0);
lean_inc(v_info_1841_);
v___x_1842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1842_, 0, v_info_1841_);
return v___x_1842_;
}
case 3:
{
lean_object* v_info_1843_; lean_object* v___x_1844_; 
v_info_1843_ = lean_ctor_get(v_x_1840_, 0);
lean_inc(v_info_1843_);
v___x_1844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1844_, 0, v_info_1843_);
return v___x_1844_;
}
case 1:
{
lean_object* v_info_1845_; 
v_info_1845_ = lean_ctor_get(v_x_1840_, 0);
if (lean_obj_tag(v_info_1845_) == 2)
{
lean_object* v_args_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v_args_1846_ = lean_ctor_get(v_x_1840_, 2);
v___x_1847_ = lean_array_get_size(v_args_1846_);
v___x_1848_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_args_1846_, v___x_1847_);
return v___x_1848_;
}
else
{
lean_object* v___x_1849_; 
lean_inc(v_info_1845_);
v___x_1849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1849_, 0, v_info_1845_);
return v___x_1849_;
}
}
default: 
{
lean_object* v___x_1850_; 
v___x_1850_ = lean_box(0);
return v___x_1850_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f___boxed(lean_object* v_x_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_Lean_Syntax_getTailInfo_x3f(v_x_1851_);
lean_dec(v_x_1851_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg___boxed(lean_object* v_as_1853_, lean_object* v_i_1854_){
_start:
{
lean_object* v_res_1855_; 
v_res_1855_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_as_1853_, v_i_1854_);
lean_dec_ref(v_as_1853_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(lean_object* v_as_1856_, lean_object* v_i_1857_, lean_object* v_a_1858_){
_start:
{
lean_object* v___x_1859_; 
v___x_1859_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_as_1856_, v_i_1857_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___boxed(lean_object* v_as_1860_, lean_object* v_i_1861_, lean_object* v_a_1862_){
_start:
{
lean_object* v_res_1863_; 
v_res_1863_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(v_as_1860_, v_i_1861_, v_a_1862_);
lean_dec_ref(v_as_1860_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo(lean_object* v_stx_1864_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_1864_);
if (lean_obj_tag(v___x_1865_) == 0)
{
lean_object* v___x_1866_; 
v___x_1866_ = lean_box(2);
return v___x_1866_;
}
else
{
lean_object* v_val_1867_; 
v_val_1867_ = lean_ctor_get(v___x_1865_, 0);
lean_inc(v_val_1867_);
lean_dec_ref_known(v___x_1865_, 1);
return v_val_1867_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo___boxed(lean_object* v_stx_1868_){
_start:
{
lean_object* v_res_1869_; 
v_res_1869_ = l_Lean_Syntax_getTailInfo(v_stx_1868_);
lean_dec(v_stx_1868_);
return v_res_1869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize(lean_object* v_stx_1870_){
_start:
{
lean_object* v___x_1871_; 
v___x_1871_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_1870_);
if (lean_obj_tag(v___x_1871_) == 1)
{
lean_object* v_val_1872_; 
v_val_1872_ = lean_ctor_get(v___x_1871_, 0);
lean_inc(v_val_1872_);
lean_dec_ref_known(v___x_1871_, 1);
if (lean_obj_tag(v_val_1872_) == 0)
{
lean_object* v_trailing_1873_; lean_object* v_startPos_1874_; lean_object* v_stopPos_1875_; lean_object* v___x_1876_; 
v_trailing_1873_ = lean_ctor_get(v_val_1872_, 2);
lean_inc_ref(v_trailing_1873_);
lean_dec_ref_known(v_val_1872_, 4);
v_startPos_1874_ = lean_ctor_get(v_trailing_1873_, 1);
lean_inc(v_startPos_1874_);
v_stopPos_1875_ = lean_ctor_get(v_trailing_1873_, 2);
lean_inc(v_stopPos_1875_);
lean_dec_ref(v_trailing_1873_);
v___x_1876_ = lean_nat_sub(v_stopPos_1875_, v_startPos_1874_);
lean_dec(v_startPos_1874_);
lean_dec(v_stopPos_1875_);
return v___x_1876_;
}
else
{
lean_object* v___x_1877_; 
lean_dec(v_val_1872_);
v___x_1877_ = lean_unsigned_to_nat(0u);
return v___x_1877_;
}
}
else
{
lean_object* v___x_1878_; 
lean_dec(v___x_1871_);
v___x_1878_ = lean_unsigned_to_nat(0u);
return v___x_1878_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize___boxed(lean_object* v_stx_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l_Lean_Syntax_getTrailingSize(v_stx_1879_);
lean_dec(v_stx_1879_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f(lean_object* v_stx_1881_){
_start:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; 
v___x_1882_ = l_Lean_Syntax_getHeadInfo(v_stx_1881_);
v___x_1883_ = l_Lean_SourceInfo_getLeading_x3f(v___x_1882_);
lean_dec(v___x_1882_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f___boxed(lean_object* v_stx_1884_){
_start:
{
lean_object* v_res_1885_; 
v_res_1885_ = l_Lean_Syntax_getLeading_x3f(v_stx_1884_);
lean_dec(v_stx_1884_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f(lean_object* v_stx_1886_){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1887_ = l_Lean_Syntax_getTailInfo(v_stx_1886_);
v___x_1888_ = l_Lean_SourceInfo_getTrailing_x3f(v___x_1887_);
lean_dec(v___x_1887_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f___boxed(lean_object* v_stx_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = l_Lean_Syntax_getTrailing_x3f(v_stx_1889_);
lean_dec(v_stx_1889_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f(lean_object* v_stx_1891_, uint8_t v_canonicalOnly_1892_){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = l_Lean_Syntax_getTailInfo(v_stx_1891_);
v___x_1894_ = l_Lean_SourceInfo_getTrailingTailPos_x3f(v___x_1893_, v_canonicalOnly_1892_);
lean_dec(v___x_1893_);
return v___x_1894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f___boxed(lean_object* v_stx_1895_, lean_object* v_canonicalOnly_1896_){
_start:
{
uint8_t v_canonicalOnly_boxed_1897_; lean_object* v_res_1898_; 
v_canonicalOnly_boxed_1897_ = lean_unbox(v_canonicalOnly_1896_);
v_res_1898_ = l_Lean_Syntax_getTrailingTailPos_x3f(v_stx_1895_, v_canonicalOnly_boxed_1897_);
lean_dec(v_stx_1895_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object* v_stx_1899_, uint8_t v_withLeading_1900_, uint8_t v_withTrailing_1901_){
_start:
{
lean_object* v___x_1902_; 
v___x_1902_ = l_Lean_Syntax_getHeadInfo(v_stx_1899_);
if (lean_obj_tag(v___x_1902_) == 0)
{
lean_object* v_leading_1903_; lean_object* v_pos_1904_; lean_object* v___x_1905_; 
v_leading_1903_ = lean_ctor_get(v___x_1902_, 0);
lean_inc_ref(v_leading_1903_);
v_pos_1904_ = lean_ctor_get(v___x_1902_, 1);
lean_inc(v_pos_1904_);
lean_dec_ref_known(v___x_1902_, 4);
v___x_1905_ = l_Lean_Syntax_getTailInfo(v_stx_1899_);
if (lean_obj_tag(v___x_1905_) == 0)
{
lean_object* v_trailing_1906_; lean_object* v_endPos_1907_; lean_object* v_str_1908_; lean_object* v_startPos_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1923_; 
v_trailing_1906_ = lean_ctor_get(v___x_1905_, 2);
lean_inc_ref(v_trailing_1906_);
v_endPos_1907_ = lean_ctor_get(v___x_1905_, 3);
lean_inc(v_endPos_1907_);
lean_dec_ref_known(v___x_1905_, 4);
v_str_1908_ = lean_ctor_get(v_leading_1903_, 0);
v_startPos_1909_ = lean_ctor_get(v_leading_1903_, 1);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_leading_1903_);
if (v_isSharedCheck_1923_ == 0)
{
lean_object* v_unused_1924_; 
v_unused_1924_ = lean_ctor_get(v_leading_1903_, 2);
lean_dec(v_unused_1924_);
v___x_1911_ = v_leading_1903_;
v_isShared_1912_ = v_isSharedCheck_1923_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_startPos_1909_);
lean_inc(v_str_1908_);
lean_dec(v_leading_1903_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1923_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v___y_1921_; 
if (v_withLeading_1900_ == 0)
{
lean_dec(v_startPos_1909_);
v___y_1921_ = v_pos_1904_;
goto v___jp_1920_;
}
else
{
lean_dec(v_pos_1904_);
v___y_1921_ = v_startPos_1909_;
goto v___jp_1920_;
}
v___jp_1913_:
{
lean_object* v___x_1917_; 
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 2, v___y_1915_);
lean_ctor_set(v___x_1911_, 1, v___y_1914_);
v___x_1917_ = v___x_1911_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_str_1908_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v___y_1914_);
lean_ctor_set(v_reuseFailAlloc_1919_, 2, v___y_1915_);
v___x_1917_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
lean_object* v___x_1918_; 
v___x_1918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1917_);
return v___x_1918_;
}
}
v___jp_1920_:
{
if (v_withTrailing_1901_ == 0)
{
lean_dec_ref(v_trailing_1906_);
v___y_1914_ = v___y_1921_;
v___y_1915_ = v_endPos_1907_;
goto v___jp_1913_;
}
else
{
lean_object* v_stopPos_1922_; 
lean_dec(v_endPos_1907_);
v_stopPos_1922_ = lean_ctor_get(v_trailing_1906_, 2);
lean_inc(v_stopPos_1922_);
lean_dec_ref(v_trailing_1906_);
v___y_1914_ = v___y_1921_;
v___y_1915_ = v_stopPos_1922_;
goto v___jp_1913_;
}
}
}
}
else
{
lean_object* v___x_1925_; 
lean_dec(v___x_1905_);
lean_dec(v_pos_1904_);
lean_dec_ref(v_leading_1903_);
v___x_1925_ = lean_box(0);
return v___x_1925_;
}
}
else
{
lean_object* v___x_1926_; 
lean_dec(v___x_1902_);
v___x_1926_ = lean_box(0);
return v___x_1926_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f___boxed(lean_object* v_stx_1927_, lean_object* v_withLeading_1928_, lean_object* v_withTrailing_1929_){
_start:
{
uint8_t v_withLeading_boxed_1930_; uint8_t v_withTrailing_boxed_1931_; lean_object* v_res_1932_; 
v_withLeading_boxed_1930_ = lean_unbox(v_withLeading_1928_);
v_withTrailing_boxed_1931_ = lean_unbox(v_withTrailing_1929_);
v_res_1932_ = l_Lean_Syntax_getSubstring_x3f(v_stx_1927_, v_withLeading_boxed_1930_, v_withTrailing_boxed_1931_);
lean_dec(v_stx_1927_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(lean_object* v_a_1933_, lean_object* v_f_1934_, lean_object* v_i_1935_){
_start:
{
lean_object* v_zero_1936_; uint8_t v_isZero_1937_; 
v_zero_1936_ = lean_unsigned_to_nat(0u);
v_isZero_1937_ = lean_nat_dec_eq(v_i_1935_, v_zero_1936_);
if (v_isZero_1937_ == 1)
{
lean_object* v___x_1938_; 
lean_dec(v_i_1935_);
lean_dec_ref(v_f_1934_);
lean_dec_ref(v_a_1933_);
v___x_1938_ = lean_box(0);
return v___x_1938_;
}
else
{
lean_object* v_one_1939_; lean_object* v_n_1940_; lean_object* v_v_1941_; lean_object* v___x_1942_; 
v_one_1939_ = lean_unsigned_to_nat(1u);
v_n_1940_ = lean_nat_sub(v_i_1935_, v_one_1939_);
lean_dec(v_i_1935_);
v_v_1941_ = lean_array_fget_borrowed(v_a_1933_, v_n_1940_);
lean_inc_ref(v_f_1934_);
lean_inc(v_v_1941_);
v___x_1942_ = lean_apply_1(v_f_1934_, v_v_1941_);
if (lean_obj_tag(v___x_1942_) == 0)
{
v_i_1935_ = v_n_1940_;
goto _start;
}
else
{
lean_object* v_val_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1952_; 
lean_dec_ref(v_f_1934_);
v_val_1944_ = lean_ctor_get(v___x_1942_, 0);
v_isSharedCheck_1952_ = !lean_is_exclusive(v___x_1942_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1946_ = v___x_1942_;
v_isShared_1947_ = v_isSharedCheck_1952_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_val_1944_);
lean_dec(v___x_1942_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1952_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v___x_1948_; lean_object* v___x_1950_; 
v___x_1948_ = lean_array_fset(v_a_1933_, v_n_1940_, v_val_1944_);
lean_dec(v_n_1940_);
if (v_isShared_1947_ == 0)
{
lean_ctor_set(v___x_1946_, 0, v___x_1948_);
v___x_1950_ = v___x_1946_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v___x_1948_);
v___x_1950_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
return v___x_1950_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast(lean_object* v_00_u03b1_1953_, lean_object* v_a_1954_, lean_object* v_f_1955_, lean_object* v_i_1956_){
_start:
{
lean_object* v___x_1957_; 
v___x_1957_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(v_a_1954_, v_f_1955_, v_i_1956_);
return v___x_1957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfoAux(lean_object* v_info_1958_, lean_object* v_x_1959_){
_start:
{
switch(lean_obj_tag(v_x_1959_))
{
case 2:
{
lean_object* v_val_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1968_; 
v_val_1960_ = lean_ctor_get(v_x_1959_, 1);
v_isSharedCheck_1968_ = !lean_is_exclusive(v_x_1959_);
if (v_isSharedCheck_1968_ == 0)
{
lean_object* v_unused_1969_; 
v_unused_1969_ = lean_ctor_get(v_x_1959_, 0);
lean_dec(v_unused_1969_);
v___x_1962_ = v_x_1959_;
v_isShared_1963_ = v_isSharedCheck_1968_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_val_1960_);
lean_dec(v_x_1959_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1968_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v___x_1965_; 
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 0, v_info_1958_);
v___x_1965_ = v___x_1962_;
goto v_reusejp_1964_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_info_1958_);
lean_ctor_set(v_reuseFailAlloc_1967_, 1, v_val_1960_);
v___x_1965_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1964_;
}
v_reusejp_1964_:
{
lean_object* v___x_1966_; 
v___x_1966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1965_);
return v___x_1966_;
}
}
}
case 3:
{
lean_object* v_rawVal_1970_; lean_object* v_val_1971_; lean_object* v_preresolved_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1980_; 
v_rawVal_1970_ = lean_ctor_get(v_x_1959_, 1);
v_val_1971_ = lean_ctor_get(v_x_1959_, 2);
v_preresolved_1972_ = lean_ctor_get(v_x_1959_, 3);
v_isSharedCheck_1980_ = !lean_is_exclusive(v_x_1959_);
if (v_isSharedCheck_1980_ == 0)
{
lean_object* v_unused_1981_; 
v_unused_1981_ = lean_ctor_get(v_x_1959_, 0);
lean_dec(v_unused_1981_);
v___x_1974_ = v_x_1959_;
v_isShared_1975_ = v_isSharedCheck_1980_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_preresolved_1972_);
lean_inc(v_val_1971_);
lean_inc(v_rawVal_1970_);
lean_dec(v_x_1959_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1980_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
lean_object* v___x_1977_; 
if (v_isShared_1975_ == 0)
{
lean_ctor_set(v___x_1974_, 0, v_info_1958_);
v___x_1977_ = v___x_1974_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_info_1958_);
lean_ctor_set(v_reuseFailAlloc_1979_, 1, v_rawVal_1970_);
lean_ctor_set(v_reuseFailAlloc_1979_, 2, v_val_1971_);
lean_ctor_set(v_reuseFailAlloc_1979_, 3, v_preresolved_1972_);
v___x_1977_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
lean_object* v___x_1978_; 
v___x_1978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1977_);
return v___x_1978_;
}
}
}
case 1:
{
lean_object* v_info_1982_; lean_object* v_kind_1983_; lean_object* v_args_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_2002_; 
v_info_1982_ = lean_ctor_get(v_x_1959_, 0);
v_kind_1983_ = lean_ctor_get(v_x_1959_, 1);
v_args_1984_ = lean_ctor_get(v_x_1959_, 2);
v_isSharedCheck_2002_ = !lean_is_exclusive(v_x_1959_);
if (v_isSharedCheck_2002_ == 0)
{
v___x_1986_ = v_x_1959_;
v_isShared_1987_ = v_isSharedCheck_2002_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_args_1984_);
lean_inc(v_kind_1983_);
lean_inc(v_info_1982_);
lean_dec(v_x_1959_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_2002_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1988_ = lean_array_get_size(v_args_1984_);
v___x_1989_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(v_info_1958_, v_args_1984_, v___x_1988_);
if (lean_obj_tag(v___x_1989_) == 0)
{
lean_object* v___x_1990_; 
lean_del_object(v___x_1986_);
lean_dec(v_kind_1983_);
lean_dec(v_info_1982_);
v___x_1990_ = lean_box(0);
return v___x_1990_;
}
else
{
lean_object* v_val_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2001_; 
v_val_1991_ = lean_ctor_get(v___x_1989_, 0);
v_isSharedCheck_2001_ = !lean_is_exclusive(v___x_1989_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1993_ = v___x_1989_;
v_isShared_1994_ = v_isSharedCheck_2001_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_val_1991_);
lean_dec(v___x_1989_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2001_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
lean_object* v___x_1996_; 
if (v_isShared_1987_ == 0)
{
lean_ctor_set(v___x_1986_, 2, v_val_1991_);
v___x_1996_ = v___x_1986_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v_info_1982_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v_kind_1983_);
lean_ctor_set(v_reuseFailAlloc_2000_, 2, v_val_1991_);
v___x_1996_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
lean_object* v___x_1998_; 
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 0, v___x_1996_);
v___x_1998_ = v___x_1993_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v___x_1996_);
v___x_1998_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
return v___x_1998_;
}
}
}
}
}
}
default: 
{
lean_object* v___x_2003_; 
lean_dec(v_x_1959_);
lean_dec(v_info_1958_);
v___x_2003_ = lean_box(0);
return v___x_2003_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(lean_object* v_info_2004_, lean_object* v_a_2005_, lean_object* v_i_2006_){
_start:
{
lean_object* v_zero_2007_; uint8_t v_isZero_2008_; 
v_zero_2007_ = lean_unsigned_to_nat(0u);
v_isZero_2008_ = lean_nat_dec_eq(v_i_2006_, v_zero_2007_);
if (v_isZero_2008_ == 1)
{
lean_object* v___x_2009_; 
lean_dec(v_i_2006_);
lean_dec_ref(v_a_2005_);
lean_dec(v_info_2004_);
v___x_2009_ = lean_box(0);
return v___x_2009_;
}
else
{
lean_object* v_one_2010_; lean_object* v_n_2011_; lean_object* v_v_2012_; lean_object* v___x_2013_; 
v_one_2010_ = lean_unsigned_to_nat(1u);
v_n_2011_ = lean_nat_sub(v_i_2006_, v_one_2010_);
lean_dec(v_i_2006_);
v_v_2012_ = lean_array_fget_borrowed(v_a_2005_, v_n_2011_);
lean_inc(v_v_2012_);
lean_inc(v_info_2004_);
v___x_2013_ = l_Lean_Syntax_setTailInfoAux(v_info_2004_, v_v_2012_);
if (lean_obj_tag(v___x_2013_) == 0)
{
v_i_2006_ = v_n_2011_;
goto _start;
}
else
{
lean_object* v_val_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2023_; 
lean_dec(v_info_2004_);
v_val_2015_ = lean_ctor_get(v___x_2013_, 0);
v_isSharedCheck_2023_ = !lean_is_exclusive(v___x_2013_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2017_ = v___x_2013_;
v_isShared_2018_ = v_isSharedCheck_2023_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_val_2015_);
lean_dec(v___x_2013_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2023_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2019_; lean_object* v___x_2021_; 
v___x_2019_ = lean_array_fset(v_a_2005_, v_n_2011_, v_val_2015_);
lean_dec(v_n_2011_);
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 0, v___x_2019_);
v___x_2021_ = v___x_2017_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v___x_2019_);
v___x_2021_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
return v___x_2021_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfo(lean_object* v_stx_2024_, lean_object* v_info_2025_){
_start:
{
lean_object* v___x_2026_; 
lean_inc(v_stx_2024_);
v___x_2026_ = l_Lean_Syntax_setTailInfoAux(v_info_2025_, v_stx_2024_);
if (lean_obj_tag(v___x_2026_) == 0)
{
return v_stx_2024_;
}
else
{
lean_object* v_val_2027_; 
lean_dec(v_stx_2024_);
v_val_2027_ = lean_ctor_get(v___x_2026_, 0);
lean_inc(v_val_2027_);
lean_dec_ref_known(v___x_2026_, 1);
return v_val_2027_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_unsetTrailing(lean_object* v_stx_2028_){
_start:
{
lean_object* v___x_2029_; 
v___x_2029_ = l_Lean_Syntax_getTailInfo(v_stx_2028_);
if (lean_obj_tag(v___x_2029_) == 0)
{
lean_object* v_trailing_2030_; lean_object* v_leading_2031_; lean_object* v_pos_2032_; lean_object* v_endPos_2033_; lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2051_; 
v_trailing_2030_ = lean_ctor_get(v___x_2029_, 2);
v_leading_2031_ = lean_ctor_get(v___x_2029_, 0);
v_pos_2032_ = lean_ctor_get(v___x_2029_, 1);
v_endPos_2033_ = lean_ctor_get(v___x_2029_, 3);
v_isSharedCheck_2051_ = !lean_is_exclusive(v___x_2029_);
if (v_isSharedCheck_2051_ == 0)
{
v___x_2035_ = v___x_2029_;
v_isShared_2036_ = v_isSharedCheck_2051_;
goto v_resetjp_2034_;
}
else
{
lean_inc(v_endPos_2033_);
lean_inc(v_trailing_2030_);
lean_inc(v_pos_2032_);
lean_inc(v_leading_2031_);
lean_dec(v___x_2029_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2051_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v_str_2037_; lean_object* v_startPos_2038_; lean_object* v___x_2040_; uint8_t v_isShared_2041_; uint8_t v_isSharedCheck_2049_; 
v_str_2037_ = lean_ctor_get(v_trailing_2030_, 0);
v_startPos_2038_ = lean_ctor_get(v_trailing_2030_, 1);
v_isSharedCheck_2049_ = !lean_is_exclusive(v_trailing_2030_);
if (v_isSharedCheck_2049_ == 0)
{
lean_object* v_unused_2050_; 
v_unused_2050_ = lean_ctor_get(v_trailing_2030_, 2);
lean_dec(v_unused_2050_);
v___x_2040_ = v_trailing_2030_;
v_isShared_2041_ = v_isSharedCheck_2049_;
goto v_resetjp_2039_;
}
else
{
lean_inc(v_startPos_2038_);
lean_inc(v_str_2037_);
lean_dec(v_trailing_2030_);
v___x_2040_ = lean_box(0);
v_isShared_2041_ = v_isSharedCheck_2049_;
goto v_resetjp_2039_;
}
v_resetjp_2039_:
{
lean_object* v___x_2043_; 
lean_inc(v_startPos_2038_);
if (v_isShared_2041_ == 0)
{
lean_ctor_set(v___x_2040_, 2, v_startPos_2038_);
v___x_2043_ = v___x_2040_;
goto v_reusejp_2042_;
}
else
{
lean_object* v_reuseFailAlloc_2048_; 
v_reuseFailAlloc_2048_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2048_, 0, v_str_2037_);
lean_ctor_set(v_reuseFailAlloc_2048_, 1, v_startPos_2038_);
lean_ctor_set(v_reuseFailAlloc_2048_, 2, v_startPos_2038_);
v___x_2043_ = v_reuseFailAlloc_2048_;
goto v_reusejp_2042_;
}
v_reusejp_2042_:
{
lean_object* v___x_2045_; 
if (v_isShared_2036_ == 0)
{
lean_ctor_set(v___x_2035_, 2, v___x_2043_);
v___x_2045_ = v___x_2035_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_leading_2031_);
lean_ctor_set(v_reuseFailAlloc_2047_, 1, v_pos_2032_);
lean_ctor_set(v_reuseFailAlloc_2047_, 2, v___x_2043_);
lean_ctor_set(v_reuseFailAlloc_2047_, 3, v_endPos_2033_);
v___x_2045_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
lean_object* v___x_2046_; 
v___x_2046_ = l_Lean_Syntax_setTailInfo(v_stx_2028_, v___x_2045_);
return v___x_2046_;
}
}
}
}
}
else
{
lean_dec(v___x_2029_);
return v_stx_2028_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(lean_object* v_a_2052_, lean_object* v_f_2053_, lean_object* v_i_2054_){
_start:
{
lean_object* v___x_2055_; uint8_t v___x_2056_; 
v___x_2055_ = lean_array_get_size(v_a_2052_);
v___x_2056_ = lean_nat_dec_lt(v_i_2054_, v___x_2055_);
if (v___x_2056_ == 0)
{
lean_object* v___x_2057_; 
lean_dec(v_i_2054_);
lean_dec_ref(v_f_2053_);
lean_dec_ref(v_a_2052_);
v___x_2057_ = lean_box(0);
return v___x_2057_;
}
else
{
lean_object* v_v_2058_; lean_object* v___x_2059_; 
v_v_2058_ = lean_array_fget_borrowed(v_a_2052_, v_i_2054_);
lean_inc_ref(v_f_2053_);
lean_inc(v_v_2058_);
v___x_2059_ = lean_apply_1(v_f_2053_, v_v_2058_);
if (lean_obj_tag(v___x_2059_) == 0)
{
lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2060_ = lean_unsigned_to_nat(1u);
v___x_2061_ = lean_nat_add(v_i_2054_, v___x_2060_);
lean_dec(v_i_2054_);
v_i_2054_ = v___x_2061_;
goto _start;
}
else
{
lean_object* v_val_2063_; lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2071_; 
lean_dec_ref(v_f_2053_);
v_val_2063_ = lean_ctor_get(v___x_2059_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2059_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2065_ = v___x_2059_;
v_isShared_2066_ = v_isSharedCheck_2071_;
goto v_resetjp_2064_;
}
else
{
lean_inc(v_val_2063_);
lean_dec(v___x_2059_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2071_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2067_ = lean_array_fset(v_a_2052_, v_i_2054_, v_val_2063_);
lean_dec(v_i_2054_);
if (v_isShared_2066_ == 0)
{
lean_ctor_set(v___x_2065_, 0, v___x_2067_);
v___x_2069_ = v___x_2065_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2067_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(lean_object* v_00_u03b1_2072_, lean_object* v_inst_2073_, lean_object* v_a_2074_, lean_object* v_f_2075_, lean_object* v_i_2076_){
_start:
{
lean_object* v___x_2077_; 
v___x_2077_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(v_a_2074_, v_f_2075_, v_i_2076_);
return v___x_2077_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___boxed(lean_object* v_00_u03b1_2078_, lean_object* v_inst_2079_, lean_object* v_a_2080_, lean_object* v_f_2081_, lean_object* v_i_2082_){
_start:
{
lean_object* v_res_2083_; 
v_res_2083_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(v_00_u03b1_2078_, v_inst_2079_, v_a_2080_, v_f_2081_, v_i_2082_);
lean_dec(v_inst_2079_);
return v_res_2083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfoAux(lean_object* v_info_2084_, lean_object* v_x_2085_){
_start:
{
switch(lean_obj_tag(v_x_2085_))
{
case 2:
{
lean_object* v_val_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2094_; 
v_val_2086_ = lean_ctor_get(v_x_2085_, 1);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_x_2085_);
if (v_isSharedCheck_2094_ == 0)
{
lean_object* v_unused_2095_; 
v_unused_2095_ = lean_ctor_get(v_x_2085_, 0);
lean_dec(v_unused_2095_);
v___x_2088_ = v_x_2085_;
v_isShared_2089_ = v_isSharedCheck_2094_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_val_2086_);
lean_dec(v_x_2085_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2094_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
lean_object* v___x_2091_; 
if (v_isShared_2089_ == 0)
{
lean_ctor_set(v___x_2088_, 0, v_info_2084_);
v___x_2091_ = v___x_2088_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_info_2084_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v_val_2086_);
v___x_2091_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_object* v___x_2092_; 
v___x_2092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
return v___x_2092_;
}
}
}
case 3:
{
lean_object* v_rawVal_2096_; lean_object* v_val_2097_; lean_object* v_preresolved_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2106_; 
v_rawVal_2096_ = lean_ctor_get(v_x_2085_, 1);
v_val_2097_ = lean_ctor_get(v_x_2085_, 2);
v_preresolved_2098_ = lean_ctor_get(v_x_2085_, 3);
v_isSharedCheck_2106_ = !lean_is_exclusive(v_x_2085_);
if (v_isSharedCheck_2106_ == 0)
{
lean_object* v_unused_2107_; 
v_unused_2107_ = lean_ctor_get(v_x_2085_, 0);
lean_dec(v_unused_2107_);
v___x_2100_ = v_x_2085_;
v_isShared_2101_ = v_isSharedCheck_2106_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_preresolved_2098_);
lean_inc(v_val_2097_);
lean_inc(v_rawVal_2096_);
lean_dec(v_x_2085_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2106_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v___x_2103_; 
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 0, v_info_2084_);
v___x_2103_ = v___x_2100_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_info_2084_);
lean_ctor_set(v_reuseFailAlloc_2105_, 1, v_rawVal_2096_);
lean_ctor_set(v_reuseFailAlloc_2105_, 2, v_val_2097_);
lean_ctor_set(v_reuseFailAlloc_2105_, 3, v_preresolved_2098_);
v___x_2103_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
lean_object* v___x_2104_; 
v___x_2104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2103_);
return v___x_2104_;
}
}
}
case 1:
{
lean_object* v_info_2108_; lean_object* v_kind_2109_; lean_object* v_args_2110_; lean_object* v___x_2112_; uint8_t v_isShared_2113_; uint8_t v_isSharedCheck_2128_; 
v_info_2108_ = lean_ctor_get(v_x_2085_, 0);
v_kind_2109_ = lean_ctor_get(v_x_2085_, 1);
v_args_2110_ = lean_ctor_get(v_x_2085_, 2);
v_isSharedCheck_2128_ = !lean_is_exclusive(v_x_2085_);
if (v_isSharedCheck_2128_ == 0)
{
v___x_2112_ = v_x_2085_;
v_isShared_2113_ = v_isSharedCheck_2128_;
goto v_resetjp_2111_;
}
else
{
lean_inc(v_args_2110_);
lean_inc(v_kind_2109_);
lean_inc(v_info_2108_);
lean_dec(v_x_2085_);
v___x_2112_ = lean_box(0);
v_isShared_2113_ = v_isSharedCheck_2128_;
goto v_resetjp_2111_;
}
v_resetjp_2111_:
{
lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2114_ = lean_unsigned_to_nat(0u);
v___x_2115_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(v_info_2084_, v_args_2110_, v___x_2114_);
if (lean_obj_tag(v___x_2115_) == 1)
{
lean_object* v_val_2116_; lean_object* v___x_2118_; uint8_t v_isShared_2119_; uint8_t v_isSharedCheck_2126_; 
v_val_2116_ = lean_ctor_get(v___x_2115_, 0);
v_isSharedCheck_2126_ = !lean_is_exclusive(v___x_2115_);
if (v_isSharedCheck_2126_ == 0)
{
v___x_2118_ = v___x_2115_;
v_isShared_2119_ = v_isSharedCheck_2126_;
goto v_resetjp_2117_;
}
else
{
lean_inc(v_val_2116_);
lean_dec(v___x_2115_);
v___x_2118_ = lean_box(0);
v_isShared_2119_ = v_isSharedCheck_2126_;
goto v_resetjp_2117_;
}
v_resetjp_2117_:
{
lean_object* v___x_2121_; 
if (v_isShared_2113_ == 0)
{
lean_ctor_set(v___x_2112_, 2, v_val_2116_);
v___x_2121_ = v___x_2112_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v_info_2108_);
lean_ctor_set(v_reuseFailAlloc_2125_, 1, v_kind_2109_);
lean_ctor_set(v_reuseFailAlloc_2125_, 2, v_val_2116_);
v___x_2121_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
lean_object* v___x_2123_; 
if (v_isShared_2119_ == 0)
{
lean_ctor_set(v___x_2118_, 0, v___x_2121_);
v___x_2123_ = v___x_2118_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2121_);
v___x_2123_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
return v___x_2123_;
}
}
}
}
else
{
lean_object* v___x_2127_; 
lean_dec(v___x_2115_);
lean_del_object(v___x_2112_);
lean_dec(v_kind_2109_);
lean_dec(v_info_2108_);
v___x_2127_ = lean_box(0);
return v___x_2127_;
}
}
}
default: 
{
lean_object* v___x_2129_; 
lean_dec(v_x_2085_);
lean_dec(v_info_2084_);
v___x_2129_ = lean_box(0);
return v___x_2129_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(lean_object* v_info_2130_, lean_object* v_a_2131_, lean_object* v_i_2132_){
_start:
{
lean_object* v___x_2133_; uint8_t v___x_2134_; 
v___x_2133_ = lean_array_get_size(v_a_2131_);
v___x_2134_ = lean_nat_dec_lt(v_i_2132_, v___x_2133_);
if (v___x_2134_ == 0)
{
lean_object* v___x_2135_; 
lean_dec(v_i_2132_);
lean_dec_ref(v_a_2131_);
lean_dec(v_info_2130_);
v___x_2135_ = lean_box(0);
return v___x_2135_;
}
else
{
lean_object* v_v_2136_; lean_object* v___x_2137_; 
v_v_2136_ = lean_array_fget_borrowed(v_a_2131_, v_i_2132_);
lean_inc(v_v_2136_);
lean_inc(v_info_2130_);
v___x_2137_ = l_Lean_Syntax_setHeadInfoAux(v_info_2130_, v_v_2136_);
if (lean_obj_tag(v___x_2137_) == 0)
{
lean_object* v___x_2138_; lean_object* v___x_2139_; 
v___x_2138_ = lean_unsigned_to_nat(1u);
v___x_2139_ = lean_nat_add(v_i_2132_, v___x_2138_);
lean_dec(v_i_2132_);
v_i_2132_ = v___x_2139_;
goto _start;
}
else
{
lean_object* v_val_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2149_; 
lean_dec(v_info_2130_);
v_val_2141_ = lean_ctor_get(v___x_2137_, 0);
v_isSharedCheck_2149_ = !lean_is_exclusive(v___x_2137_);
if (v_isSharedCheck_2149_ == 0)
{
v___x_2143_ = v___x_2137_;
v_isShared_2144_ = v_isSharedCheck_2149_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_val_2141_);
lean_dec(v___x_2137_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2149_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2145_; lean_object* v___x_2147_; 
v___x_2145_ = lean_array_fset(v_a_2131_, v_i_2132_, v_val_2141_);
lean_dec(v_i_2132_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 0, v___x_2145_);
v___x_2147_ = v___x_2143_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v___x_2145_);
v___x_2147_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
return v___x_2147_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfo(lean_object* v_stx_2150_, lean_object* v_info_2151_){
_start:
{
lean_object* v___x_2152_; 
lean_inc(v_stx_2150_);
v___x_2152_ = l_Lean_Syntax_setHeadInfoAux(v_info_2151_, v_stx_2150_);
if (lean_obj_tag(v___x_2152_) == 0)
{
return v_stx_2150_;
}
else
{
lean_object* v_val_2153_; 
lean_dec(v_stx_2150_);
v_val_2153_ = lean_ctor_get(v___x_2152_, 0);
lean_inc(v_val_2153_);
lean_dec_ref_known(v___x_2152_, 1);
return v_val_2153_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setInfo(lean_object* v_info_2154_, lean_object* v_x_2155_){
_start:
{
switch(lean_obj_tag(v_x_2155_))
{
case 0:
{
lean_dec(v_info_2154_);
return v_x_2155_;
}
case 1:
{
lean_object* v_kind_2156_; lean_object* v_args_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2164_; 
v_kind_2156_ = lean_ctor_get(v_x_2155_, 1);
v_args_2157_ = lean_ctor_get(v_x_2155_, 2);
v_isSharedCheck_2164_ = !lean_is_exclusive(v_x_2155_);
if (v_isSharedCheck_2164_ == 0)
{
lean_object* v_unused_2165_; 
v_unused_2165_ = lean_ctor_get(v_x_2155_, 0);
lean_dec(v_unused_2165_);
v___x_2159_ = v_x_2155_;
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_args_2157_);
lean_inc(v_kind_2156_);
lean_dec(v_x_2155_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v___x_2162_; 
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 0, v_info_2154_);
v___x_2162_ = v___x_2159_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v_info_2154_);
lean_ctor_set(v_reuseFailAlloc_2163_, 1, v_kind_2156_);
lean_ctor_set(v_reuseFailAlloc_2163_, 2, v_args_2157_);
v___x_2162_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
return v___x_2162_;
}
}
}
case 2:
{
lean_object* v_val_2166_; lean_object* v___x_2168_; uint8_t v_isShared_2169_; uint8_t v_isSharedCheck_2173_; 
v_val_2166_ = lean_ctor_get(v_x_2155_, 1);
v_isSharedCheck_2173_ = !lean_is_exclusive(v_x_2155_);
if (v_isSharedCheck_2173_ == 0)
{
lean_object* v_unused_2174_; 
v_unused_2174_ = lean_ctor_get(v_x_2155_, 0);
lean_dec(v_unused_2174_);
v___x_2168_ = v_x_2155_;
v_isShared_2169_ = v_isSharedCheck_2173_;
goto v_resetjp_2167_;
}
else
{
lean_inc(v_val_2166_);
lean_dec(v_x_2155_);
v___x_2168_ = lean_box(0);
v_isShared_2169_ = v_isSharedCheck_2173_;
goto v_resetjp_2167_;
}
v_resetjp_2167_:
{
lean_object* v___x_2171_; 
if (v_isShared_2169_ == 0)
{
lean_ctor_set(v___x_2168_, 0, v_info_2154_);
v___x_2171_ = v___x_2168_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v_info_2154_);
lean_ctor_set(v_reuseFailAlloc_2172_, 1, v_val_2166_);
v___x_2171_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
return v___x_2171_;
}
}
}
default: 
{
lean_object* v_rawVal_2175_; lean_object* v_val_2176_; lean_object* v_preresolved_2177_; lean_object* v___x_2179_; uint8_t v_isShared_2180_; uint8_t v_isSharedCheck_2184_; 
v_rawVal_2175_ = lean_ctor_get(v_x_2155_, 1);
v_val_2176_ = lean_ctor_get(v_x_2155_, 2);
v_preresolved_2177_ = lean_ctor_get(v_x_2155_, 3);
v_isSharedCheck_2184_ = !lean_is_exclusive(v_x_2155_);
if (v_isSharedCheck_2184_ == 0)
{
lean_object* v_unused_2185_; 
v_unused_2185_ = lean_ctor_get(v_x_2155_, 0);
lean_dec(v_unused_2185_);
v___x_2179_ = v_x_2155_;
v_isShared_2180_ = v_isSharedCheck_2184_;
goto v_resetjp_2178_;
}
else
{
lean_inc(v_preresolved_2177_);
lean_inc(v_val_2176_);
lean_inc(v_rawVal_2175_);
lean_dec(v_x_2155_);
v___x_2179_ = lean_box(0);
v_isShared_2180_ = v_isSharedCheck_2184_;
goto v_resetjp_2178_;
}
v_resetjp_2178_:
{
lean_object* v___x_2182_; 
if (v_isShared_2180_ == 0)
{
lean_ctor_set(v___x_2179_, 0, v_info_2154_);
v___x_2182_ = v___x_2179_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v_info_2154_);
lean_ctor_set(v_reuseFailAlloc_2183_, 1, v_rawVal_2175_);
lean_ctor_set(v_reuseFailAlloc_2183_, 2, v_val_2176_);
lean_ctor_set(v_reuseFailAlloc_2183_, 3, v_preresolved_2177_);
v___x_2182_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
return v___x_2182_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getHead_x3f(lean_object* v_x_2189_){
_start:
{
switch(lean_obj_tag(v_x_2189_))
{
case 2:
{
lean_object* v_info_2190_; uint8_t v___x_2191_; lean_object* v___x_2192_; 
v_info_2190_ = lean_ctor_get(v_x_2189_, 0);
v___x_2191_ = 0;
v___x_2192_ = l_Lean_SourceInfo_getPos_x3f(v_info_2190_, v___x_2191_);
if (lean_obj_tag(v___x_2192_) == 0)
{
lean_object* v___x_2193_; 
lean_dec_ref_known(v_x_2189_, 2);
v___x_2193_ = lean_box(0);
return v___x_2193_;
}
else
{
lean_object* v___x_2195_; uint8_t v_isShared_2196_; uint8_t v_isSharedCheck_2200_; 
v_isSharedCheck_2200_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2200_ == 0)
{
lean_object* v_unused_2201_; 
v_unused_2201_ = lean_ctor_get(v___x_2192_, 0);
lean_dec(v_unused_2201_);
v___x_2195_ = v___x_2192_;
v_isShared_2196_ = v_isSharedCheck_2200_;
goto v_resetjp_2194_;
}
else
{
lean_dec(v___x_2192_);
v___x_2195_ = lean_box(0);
v_isShared_2196_ = v_isSharedCheck_2200_;
goto v_resetjp_2194_;
}
v_resetjp_2194_:
{
lean_object* v___x_2198_; 
if (v_isShared_2196_ == 0)
{
lean_ctor_set(v___x_2195_, 0, v_x_2189_);
v___x_2198_ = v___x_2195_;
goto v_reusejp_2197_;
}
else
{
lean_object* v_reuseFailAlloc_2199_; 
v_reuseFailAlloc_2199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2199_, 0, v_x_2189_);
v___x_2198_ = v_reuseFailAlloc_2199_;
goto v_reusejp_2197_;
}
v_reusejp_2197_:
{
return v___x_2198_;
}
}
}
}
case 3:
{
lean_object* v_info_2202_; uint8_t v___x_2203_; lean_object* v___x_2204_; 
v_info_2202_ = lean_ctor_get(v_x_2189_, 0);
v___x_2203_ = 0;
v___x_2204_ = l_Lean_SourceInfo_getPos_x3f(v_info_2202_, v___x_2203_);
if (lean_obj_tag(v___x_2204_) == 0)
{
lean_object* v___x_2205_; 
lean_dec_ref_known(v_x_2189_, 4);
v___x_2205_ = lean_box(0);
return v___x_2205_;
}
else
{
lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2212_; 
v_isSharedCheck_2212_ = !lean_is_exclusive(v___x_2204_);
if (v_isSharedCheck_2212_ == 0)
{
lean_object* v_unused_2213_; 
v_unused_2213_ = lean_ctor_get(v___x_2204_, 0);
lean_dec(v_unused_2213_);
v___x_2207_ = v___x_2204_;
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
else
{
lean_dec(v___x_2204_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2210_; 
if (v_isShared_2208_ == 0)
{
lean_ctor_set(v___x_2207_, 0, v_x_2189_);
v___x_2210_ = v___x_2207_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_x_2189_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
return v___x_2210_;
}
}
}
}
case 1:
{
lean_object* v_info_2214_; 
v_info_2214_ = lean_ctor_get(v_x_2189_, 0);
if (lean_obj_tag(v_info_2214_) == 2)
{
lean_object* v_args_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; size_t v_sz_2218_; size_t v___x_2219_; lean_object* v___x_2220_; lean_object* v_fst_2221_; 
v_args_2215_ = lean_ctor_get(v_x_2189_, 2);
lean_inc_ref(v_args_2215_);
lean_dec_ref_known(v_x_2189_, 3);
v___x_2216_ = lean_box(0);
v___x_2217_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v_sz_2218_ = lean_array_size(v_args_2215_);
v___x_2219_ = ((size_t)0ULL);
v___x_2220_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(v_args_2215_, v_sz_2218_, v___x_2219_, v___x_2217_);
lean_dec_ref(v_args_2215_);
v_fst_2221_ = lean_ctor_get(v___x_2220_, 0);
lean_inc(v_fst_2221_);
lean_dec_ref(v___x_2220_);
if (lean_obj_tag(v_fst_2221_) == 0)
{
return v___x_2216_;
}
else
{
lean_object* v_val_2222_; 
v_val_2222_ = lean_ctor_get(v_fst_2221_, 0);
lean_inc(v_val_2222_);
lean_dec_ref_known(v_fst_2221_, 1);
return v_val_2222_;
}
}
else
{
lean_object* v___x_2223_; 
v___x_2223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2223_, 0, v_x_2189_);
return v___x_2223_;
}
}
default: 
{
lean_object* v___x_2224_; 
lean_dec(v_x_2189_);
v___x_2224_ = lean_box(0);
return v___x_2224_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(lean_object* v_as_2225_, size_t v_sz_2226_, size_t v_i_2227_, lean_object* v_b_2228_){
_start:
{
uint8_t v___x_2229_; 
v___x_2229_ = lean_usize_dec_lt(v_i_2227_, v_sz_2226_);
if (v___x_2229_ == 0)
{
lean_inc_ref(v_b_2228_);
return v_b_2228_;
}
else
{
lean_object* v___x_2230_; lean_object* v_a_2231_; lean_object* v___x_2232_; 
v___x_2230_ = lean_box(0);
v_a_2231_ = lean_array_uget_borrowed(v_as_2225_, v_i_2227_);
lean_inc(v_a_2231_);
v___x_2232_ = l_Lean_Syntax_getHead_x3f(v_a_2231_);
if (lean_obj_tag(v___x_2232_) == 1)
{
lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2233_, 0, v___x_2232_);
v___x_2234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2233_);
lean_ctor_set(v___x_2234_, 1, v___x_2230_);
return v___x_2234_;
}
else
{
lean_object* v___x_2235_; size_t v___x_2236_; size_t v___x_2237_; 
lean_dec(v___x_2232_);
v___x_2235_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v___x_2236_ = ((size_t)1ULL);
v___x_2237_ = lean_usize_add(v_i_2227_, v___x_2236_);
v_i_2227_ = v___x_2237_;
v_b_2228_ = v___x_2235_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___boxed(lean_object* v_as_2239_, lean_object* v_sz_2240_, lean_object* v_i_2241_, lean_object* v_b_2242_){
_start:
{
size_t v_sz_boxed_2243_; size_t v_i_boxed_2244_; lean_object* v_res_2245_; 
v_sz_boxed_2243_ = lean_unbox_usize(v_sz_2240_);
lean_dec(v_sz_2240_);
v_i_boxed_2244_ = lean_unbox_usize(v_i_2241_);
lean_dec(v_i_2241_);
v_res_2245_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(v_as_2239_, v_sz_boxed_2243_, v_i_boxed_2244_, v_b_2242_);
lean_dec_ref(v_b_2242_);
lean_dec_ref(v_as_2239_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom(lean_object* v_target_2246_, lean_object* v_source_2247_){
_start:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2248_ = l_Lean_Syntax_getHeadInfo(v_source_2247_);
v___x_2249_ = l_Lean_Syntax_setHeadInfo(v_target_2246_, v___x_2248_);
v___x_2250_ = l_Lean_Syntax_getTailInfo(v_source_2247_);
v___x_2251_ = l_Lean_Syntax_setTailInfo(v___x_2249_, v___x_2250_);
return v___x_2251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom___boxed(lean_object* v_target_2252_, lean_object* v_source_2253_){
_start:
{
lean_object* v_res_2254_; 
v_res_2254_ = l_Lean_Syntax_copyHeadTailInfoFrom(v_target_2252_, v_source_2253_);
lean_dec(v_source_2253_);
return v_res_2254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSynthetic(lean_object* v_stx_2255_){
_start:
{
uint8_t v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2256_ = 0;
v___x_2257_ = l_Lean_SourceInfo_fromRef(v_stx_2255_, v___x_2256_);
v___x_2258_ = l_Lean_Syntax_setHeadInfo(v_stx_2255_, v___x_2257_);
return v___x_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0(lean_object* v_val_2259_, lean_object* v_withRef_2260_, lean_object* v_x_2261_, lean_object* v_oldRef_2262_){
_start:
{
lean_object* v_ref_2263_; lean_object* v___x_2264_; 
v_ref_2263_ = l_Lean_replaceRef(v_val_2259_, v_oldRef_2262_);
v___x_2264_ = lean_apply_3(v_withRef_2260_, lean_box(0), v_ref_2263_, v_x_2261_);
return v___x_2264_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0___boxed(lean_object* v_val_2265_, lean_object* v_withRef_2266_, lean_object* v_x_2267_, lean_object* v_oldRef_2268_){
_start:
{
lean_object* v_res_2269_; 
v_res_2269_ = l_Lean_withHeadRefOnly___redArg___lam__0(v_val_2265_, v_withRef_2266_, v_x_2267_, v_oldRef_2268_);
lean_dec(v_oldRef_2268_);
lean_dec(v_val_2265_);
return v_res_2269_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__1(lean_object* v_x_2270_, lean_object* v_withRef_2271_, lean_object* v_toBind_2272_, lean_object* v_getRef_2273_, lean_object* v_____do__lift_2274_){
_start:
{
lean_object* v___x_2275_; 
v___x_2275_ = l_Lean_Syntax_getHead_x3f(v_____do__lift_2274_);
if (lean_obj_tag(v___x_2275_) == 0)
{
lean_dec(v_getRef_2273_);
lean_dec(v_toBind_2272_);
lean_dec(v_withRef_2271_);
return v_x_2270_;
}
else
{
lean_object* v_val_2276_; lean_object* v___f_2277_; lean_object* v___x_2278_; 
v_val_2276_ = lean_ctor_get(v___x_2275_, 0);
lean_inc(v_val_2276_);
lean_dec_ref_known(v___x_2275_, 1);
v___f_2277_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2277_, 0, v_val_2276_);
lean_closure_set(v___f_2277_, 1, v_withRef_2271_);
lean_closure_set(v___f_2277_, 2, v_x_2270_);
v___x_2278_ = lean_apply_4(v_toBind_2272_, lean_box(0), lean_box(0), v_getRef_2273_, v___f_2277_);
return v___x_2278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg(lean_object* v_inst_2279_, lean_object* v_inst_2280_, lean_object* v_x_2281_){
_start:
{
lean_object* v_toBind_2282_; lean_object* v_getRef_2283_; lean_object* v_withRef_2284_; lean_object* v___f_2285_; lean_object* v___x_2286_; 
v_toBind_2282_ = lean_ctor_get(v_inst_2279_, 1);
lean_inc_n(v_toBind_2282_, 2);
lean_dec_ref(v_inst_2279_);
v_getRef_2283_ = lean_ctor_get(v_inst_2280_, 0);
lean_inc_n(v_getRef_2283_, 2);
v_withRef_2284_ = lean_ctor_get(v_inst_2280_, 1);
lean_inc(v_withRef_2284_);
lean_dec_ref(v_inst_2280_);
v___f_2285_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__1), 5, 4);
lean_closure_set(v___f_2285_, 0, v_x_2281_);
lean_closure_set(v___f_2285_, 1, v_withRef_2284_);
lean_closure_set(v___f_2285_, 2, v_toBind_2282_);
lean_closure_set(v___f_2285_, 3, v_getRef_2283_);
v___x_2286_ = lean_apply_4(v_toBind_2282_, lean_box(0), lean_box(0), v_getRef_2283_, v___f_2285_);
return v___x_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly(lean_object* v_m_2287_, lean_object* v_inst_2288_, lean_object* v_inst_2289_, lean_object* v_00_u03b1_2290_, lean_object* v_x_2291_){
_start:
{
lean_object* v_toBind_2292_; lean_object* v_getRef_2293_; lean_object* v_withRef_2294_; lean_object* v___f_2295_; lean_object* v___x_2296_; 
v_toBind_2292_ = lean_ctor_get(v_inst_2288_, 1);
lean_inc_n(v_toBind_2292_, 2);
lean_dec_ref(v_inst_2288_);
v_getRef_2293_ = lean_ctor_get(v_inst_2289_, 0);
lean_inc_n(v_getRef_2293_, 2);
v_withRef_2294_ = lean_ctor_get(v_inst_2289_, 1);
lean_inc(v_withRef_2294_);
lean_dec_ref(v_inst_2289_);
v___f_2295_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__1), 5, 4);
lean_closure_set(v___f_2295_, 0, v_x_2291_);
lean_closure_set(v___f_2295_, 1, v_withRef_2294_);
lean_closure_set(v___f_2295_, 2, v_toBind_2292_);
lean_closure_set(v___f_2295_, 3, v_getRef_2293_);
v___x_2296_ = lean_apply_4(v_toBind_2292_, lean_box(0), lean_box(0), v_getRef_2293_, v___f_2295_);
return v___x_2296_;
}
}
LEAN_EXPORT uint8_t l_Lean_expandMacros___lam__0(uint8_t v___x_2306_, lean_object* v_k_2307_){
_start:
{
lean_object* v___x_2308_; uint8_t v___x_2309_; 
v___x_2308_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__4));
v___x_2309_ = lean_name_eq(v_k_2307_, v___x_2308_);
if (v___x_2309_ == 0)
{
return v___x_2306_;
}
else
{
uint8_t v___x_2310_; 
v___x_2310_ = 0;
return v___x_2310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_expandMacros___lam__0___boxed(lean_object* v___x_2311_, lean_object* v_k_2312_){
_start:
{
uint8_t v___x_1884__boxed_2313_; uint8_t v_res_2314_; lean_object* v_r_2315_; 
v___x_1884__boxed_2313_ = lean_unbox(v___x_2311_);
v_res_2314_ = l_Lean_expandMacros___lam__0(v___x_1884__boxed_2313_, v_k_2312_);
lean_dec(v_k_2312_);
v_r_2315_ = lean_box(v_res_2314_);
return v_r_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_expandMacros(lean_object* v_stx_2317_, lean_object* v_p_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_){
_start:
{
if (lean_obj_tag(v_stx_2317_) == 1)
{
lean_object* v_info_2321_; lean_object* v_kind_2322_; lean_object* v_args_2323_; lean_object* v___x_2324_; lean_object* v_methods_2326_; lean_object* v_quotContext_2327_; lean_object* v_currMacroScope_2328_; lean_object* v_currRecDepth_2329_; lean_object* v_maxRecDepth_2330_; lean_object* v_ref_2331_; lean_object* v___y_2332_; uint8_t v___x_2359_; 
v_info_2321_ = lean_ctor_get(v_stx_2317_, 0);
v_kind_2322_ = lean_ctor_get(v_stx_2317_, 1);
v_args_2323_ = lean_ctor_get(v_stx_2317_, 2);
lean_inc(v_kind_2322_);
v___x_2324_ = lean_apply_1(v_p_2318_, v_kind_2322_);
v___x_2359_ = lean_unbox(v___x_2324_);
if (v___x_2359_ == 0)
{
lean_object* v___x_2360_; 
lean_dec_ref(v_a_2319_);
v___x_2360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2360_, 0, v_stx_2317_);
lean_ctor_set(v___x_2360_, 1, v_a_2320_);
return v___x_2360_;
}
else
{
lean_object* v_methods_2361_; lean_object* v_quotContext_2362_; lean_object* v_currMacroScope_2363_; lean_object* v_currRecDepth_2364_; lean_object* v_maxRecDepth_2365_; lean_object* v_ref_2366_; lean_object* v_ref_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; 
v_methods_2361_ = lean_ctor_get(v_a_2319_, 0);
lean_inc_n(v_methods_2361_, 2);
v_quotContext_2362_ = lean_ctor_get(v_a_2319_, 1);
lean_inc_n(v_quotContext_2362_, 2);
v_currMacroScope_2363_ = lean_ctor_get(v_a_2319_, 2);
lean_inc_n(v_currMacroScope_2363_, 2);
v_currRecDepth_2364_ = lean_ctor_get(v_a_2319_, 3);
lean_inc_n(v_currRecDepth_2364_, 2);
v_maxRecDepth_2365_ = lean_ctor_get(v_a_2319_, 4);
lean_inc_n(v_maxRecDepth_2365_, 2);
v_ref_2366_ = lean_ctor_get(v_a_2319_, 5);
lean_inc(v_ref_2366_);
lean_dec_ref(v_a_2319_);
v_ref_2367_ = l_Lean_replaceRef(v_stx_2317_, v_ref_2366_);
lean_dec(v_ref_2366_);
lean_inc(v_ref_2367_);
v___x_2368_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2368_, 0, v_methods_2361_);
lean_ctor_set(v___x_2368_, 1, v_quotContext_2362_);
lean_ctor_set(v___x_2368_, 2, v_currMacroScope_2363_);
lean_ctor_set(v___x_2368_, 3, v_currRecDepth_2364_);
lean_ctor_set(v___x_2368_, 4, v_maxRecDepth_2365_);
lean_ctor_set(v___x_2368_, 5, v_ref_2367_);
lean_inc_ref(v_stx_2317_);
v___x_2369_ = l_Lean_Macro_expandMacro_x3f(v_stx_2317_, v___x_2368_, v_a_2320_);
if (lean_obj_tag(v___x_2369_) == 0)
{
lean_object* v_a_2370_; 
v_a_2370_ = lean_ctor_get(v___x_2369_, 0);
if (lean_obj_tag(v_a_2370_) == 0)
{
lean_object* v_a_2371_; lean_object* v___x_2373_; uint8_t v_isShared_2374_; uint8_t v_isSharedCheck_2383_; 
lean_dec_ref_known(v___x_2368_, 6);
v_a_2371_ = lean_ctor_get(v___x_2369_, 1);
v_isSharedCheck_2383_ = !lean_is_exclusive(v___x_2369_);
if (v_isSharedCheck_2383_ == 0)
{
lean_object* v_unused_2384_; 
v_unused_2384_ = lean_ctor_get(v___x_2369_, 0);
lean_dec(v_unused_2384_);
v___x_2373_ = v___x_2369_;
v_isShared_2374_ = v_isSharedCheck_2383_;
goto v_resetjp_2372_;
}
else
{
lean_inc(v_a_2371_);
lean_dec(v___x_2369_);
v___x_2373_ = lean_box(0);
v_isShared_2374_ = v_isSharedCheck_2383_;
goto v_resetjp_2372_;
}
v_resetjp_2372_:
{
lean_object* v___x_2375_; uint8_t v___x_2376_; 
v___x_2375_ = lean_unsigned_to_nat(0u);
v___x_2376_ = lean_nat_dec_eq(v_maxRecDepth_2365_, v___x_2375_);
if (v___x_2376_ == 0)
{
uint8_t v___x_2377_; 
v___x_2377_ = lean_nat_dec_eq(v_currRecDepth_2364_, v_maxRecDepth_2365_);
if (v___x_2377_ == 0)
{
lean_inc_ref(v_args_2323_);
lean_inc(v_kind_2322_);
lean_inc(v_info_2321_);
lean_del_object(v___x_2373_);
lean_dec_ref_known(v_stx_2317_, 3);
v_methods_2326_ = v_methods_2361_;
v_quotContext_2327_ = v_quotContext_2362_;
v_currMacroScope_2328_ = v_currMacroScope_2363_;
v_currRecDepth_2329_ = v_currRecDepth_2364_;
v_maxRecDepth_2330_ = v_maxRecDepth_2365_;
v_ref_2331_ = v_ref_2367_;
v___y_2332_ = v_a_2371_;
goto v___jp_2325_;
}
else
{
lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2381_; 
lean_dec(v_ref_2367_);
lean_dec(v_maxRecDepth_2365_);
lean_dec(v_currRecDepth_2364_);
lean_dec(v_currMacroScope_2363_);
lean_dec(v_quotContext_2362_);
lean_dec(v_methods_2361_);
v___x_2378_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_2379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2379_, 0, v_stx_2317_);
lean_ctor_set(v___x_2379_, 1, v___x_2378_);
if (v_isShared_2374_ == 0)
{
lean_ctor_set_tag(v___x_2373_, 1);
lean_ctor_set(v___x_2373_, 0, v___x_2379_);
v___x_2381_ = v___x_2373_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___x_2379_);
lean_ctor_set(v_reuseFailAlloc_2382_, 1, v_a_2371_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
else
{
lean_inc_ref(v_args_2323_);
lean_inc(v_kind_2322_);
lean_inc(v_info_2321_);
lean_del_object(v___x_2373_);
lean_dec_ref_known(v_stx_2317_, 3);
v_methods_2326_ = v_methods_2361_;
v_quotContext_2327_ = v_quotContext_2362_;
v_currMacroScope_2328_ = v_currMacroScope_2363_;
v_currRecDepth_2329_ = v_currRecDepth_2364_;
v_maxRecDepth_2330_ = v_maxRecDepth_2365_;
v_ref_2331_ = v_ref_2367_;
v___y_2332_ = v_a_2371_;
goto v___jp_2325_;
}
}
}
else
{
lean_object* v_a_2385_; lean_object* v_val_2386_; lean_object* v___f_2387_; 
lean_inc_ref(v_a_2370_);
lean_dec(v_ref_2367_);
lean_dec(v_maxRecDepth_2365_);
lean_dec(v_currRecDepth_2364_);
lean_dec(v_currMacroScope_2363_);
lean_dec(v_quotContext_2362_);
lean_dec(v_methods_2361_);
lean_dec_ref_known(v_stx_2317_, 3);
v_a_2385_ = lean_ctor_get(v___x_2369_, 1);
lean_inc(v_a_2385_);
lean_dec_ref_known(v___x_2369_, 2);
v_val_2386_ = lean_ctor_get(v_a_2370_, 0);
lean_inc(v_val_2386_);
lean_dec_ref_known(v_a_2370_, 1);
v___f_2387_ = lean_alloc_closure((void*)(l_Lean_expandMacros___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2387_, 0, v___x_2324_);
v_stx_2317_ = v_val_2386_;
v_p_2318_ = v___f_2387_;
v_a_2319_ = v___x_2368_;
v_a_2320_ = v_a_2385_;
goto _start;
}
}
else
{
lean_object* v_a_2389_; lean_object* v_a_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2397_; 
lean_dec_ref_known(v___x_2368_, 6);
lean_dec(v_ref_2367_);
lean_dec(v_maxRecDepth_2365_);
lean_dec(v_currRecDepth_2364_);
lean_dec(v_currMacroScope_2363_);
lean_dec(v_quotContext_2362_);
lean_dec(v_methods_2361_);
lean_dec_ref_known(v_stx_2317_, 3);
v_a_2389_ = lean_ctor_get(v___x_2369_, 0);
v_a_2390_ = lean_ctor_get(v___x_2369_, 1);
v_isSharedCheck_2397_ = !lean_is_exclusive(v___x_2369_);
if (v_isSharedCheck_2397_ == 0)
{
v___x_2392_ = v___x_2369_;
v_isShared_2393_ = v_isSharedCheck_2397_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_a_2390_);
lean_inc(v_a_2389_);
lean_dec(v___x_2369_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2397_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v___x_2395_; 
if (v_isShared_2393_ == 0)
{
v___x_2395_ = v___x_2392_;
goto v_reusejp_2394_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v_a_2389_);
lean_ctor_set(v_reuseFailAlloc_2396_, 1, v_a_2390_);
v___x_2395_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2394_;
}
v_reusejp_2394_:
{
return v___x_2395_;
}
}
}
}
v___jp_2325_:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; size_t v_sz_2336_; size_t v___x_2337_; uint8_t v___x_2338_; lean_object* v___x_2339_; 
v___x_2333_ = lean_unsigned_to_nat(1u);
v___x_2334_ = lean_nat_add(v_currRecDepth_2329_, v___x_2333_);
lean_dec(v_currRecDepth_2329_);
v___x_2335_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2335_, 0, v_methods_2326_);
lean_ctor_set(v___x_2335_, 1, v_quotContext_2327_);
lean_ctor_set(v___x_2335_, 2, v_currMacroScope_2328_);
lean_ctor_set(v___x_2335_, 3, v___x_2334_);
lean_ctor_set(v___x_2335_, 4, v_maxRecDepth_2330_);
lean_ctor_set(v___x_2335_, 5, v_ref_2331_);
v_sz_2336_ = lean_array_size(v_args_2323_);
v___x_2337_ = ((size_t)0ULL);
v___x_2338_ = lean_unbox(v___x_2324_);
v___x_2339_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(v___x_2338_, v_sz_2336_, v___x_2337_, v_args_2323_, v___x_2335_, v___y_2332_);
lean_dec_ref_known(v___x_2335_, 6);
if (lean_obj_tag(v___x_2339_) == 0)
{
lean_object* v_a_2340_; lean_object* v_a_2341_; lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2349_; 
v_a_2340_ = lean_ctor_get(v___x_2339_, 0);
v_a_2341_ = lean_ctor_get(v___x_2339_, 1);
v_isSharedCheck_2349_ = !lean_is_exclusive(v___x_2339_);
if (v_isSharedCheck_2349_ == 0)
{
v___x_2343_ = v___x_2339_;
v_isShared_2344_ = v_isSharedCheck_2349_;
goto v_resetjp_2342_;
}
else
{
lean_inc(v_a_2341_);
lean_inc(v_a_2340_);
lean_dec(v___x_2339_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2349_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
lean_object* v___x_2345_; lean_object* v___x_2347_; 
v___x_2345_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2345_, 0, v_info_2321_);
lean_ctor_set(v___x_2345_, 1, v_kind_2322_);
lean_ctor_set(v___x_2345_, 2, v_a_2340_);
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 0, v___x_2345_);
v___x_2347_ = v___x_2343_;
goto v_reusejp_2346_;
}
else
{
lean_object* v_reuseFailAlloc_2348_; 
v_reuseFailAlloc_2348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2348_, 0, v___x_2345_);
lean_ctor_set(v_reuseFailAlloc_2348_, 1, v_a_2341_);
v___x_2347_ = v_reuseFailAlloc_2348_;
goto v_reusejp_2346_;
}
v_reusejp_2346_:
{
return v___x_2347_;
}
}
}
else
{
lean_object* v_a_2350_; lean_object* v_a_2351_; lean_object* v___x_2353_; uint8_t v_isShared_2354_; uint8_t v_isSharedCheck_2358_; 
lean_dec(v_kind_2322_);
lean_dec(v_info_2321_);
v_a_2350_ = lean_ctor_get(v___x_2339_, 0);
v_a_2351_ = lean_ctor_get(v___x_2339_, 1);
v_isSharedCheck_2358_ = !lean_is_exclusive(v___x_2339_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2353_ = v___x_2339_;
v_isShared_2354_ = v_isSharedCheck_2358_;
goto v_resetjp_2352_;
}
else
{
lean_inc(v_a_2351_);
lean_inc(v_a_2350_);
lean_dec(v___x_2339_);
v___x_2353_ = lean_box(0);
v_isShared_2354_ = v_isSharedCheck_2358_;
goto v_resetjp_2352_;
}
v_resetjp_2352_:
{
lean_object* v___x_2356_; 
if (v_isShared_2354_ == 0)
{
v___x_2356_ = v___x_2353_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2357_; 
v_reuseFailAlloc_2357_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2357_, 0, v_a_2350_);
lean_ctor_set(v_reuseFailAlloc_2357_, 1, v_a_2351_);
v___x_2356_ = v_reuseFailAlloc_2357_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
return v___x_2356_;
}
}
}
}
}
else
{
lean_object* v___x_2398_; 
lean_dec_ref(v_a_2319_);
lean_dec_ref(v_p_2318_);
v___x_2398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2398_, 0, v_stx_2317_);
lean_ctor_set(v___x_2398_, 1, v_a_2320_);
return v___x_2398_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(uint8_t v___x_2399_, size_t v_sz_2400_, size_t v_i_2401_, lean_object* v_bs_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_){
_start:
{
uint8_t v___x_2405_; 
v___x_2405_ = lean_usize_dec_lt(v_i_2401_, v_sz_2400_);
if (v___x_2405_ == 0)
{
lean_object* v___x_2406_; 
v___x_2406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2406_, 0, v_bs_2402_);
lean_ctor_set(v___x_2406_, 1, v___y_2404_);
return v___x_2406_;
}
else
{
lean_object* v___x_2407_; lean_object* v___f_2408_; lean_object* v_v_2409_; lean_object* v___x_2410_; 
v___x_2407_ = lean_box(v___x_2399_);
v___f_2408_ = lean_alloc_closure((void*)(l_Lean_expandMacros___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2408_, 0, v___x_2407_);
v_v_2409_ = lean_array_uget_borrowed(v_bs_2402_, v_i_2401_);
lean_inc_ref(v___y_2403_);
lean_inc(v_v_2409_);
v___x_2410_ = l_Lean_expandMacros(v_v_2409_, v___f_2408_, v___y_2403_, v___y_2404_);
if (lean_obj_tag(v___x_2410_) == 0)
{
lean_object* v_a_2411_; lean_object* v_a_2412_; lean_object* v___x_2413_; lean_object* v_bs_x27_2414_; size_t v___x_2415_; size_t v___x_2416_; lean_object* v___x_2417_; 
v_a_2411_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_a_2411_);
v_a_2412_ = lean_ctor_get(v___x_2410_, 1);
lean_inc(v_a_2412_);
lean_dec_ref_known(v___x_2410_, 2);
v___x_2413_ = lean_unsigned_to_nat(0u);
v_bs_x27_2414_ = lean_array_uset(v_bs_2402_, v_i_2401_, v___x_2413_);
v___x_2415_ = ((size_t)1ULL);
v___x_2416_ = lean_usize_add(v_i_2401_, v___x_2415_);
v___x_2417_ = lean_array_uset(v_bs_x27_2414_, v_i_2401_, v_a_2411_);
v_i_2401_ = v___x_2416_;
v_bs_2402_ = v___x_2417_;
v___y_2404_ = v_a_2412_;
goto _start;
}
else
{
lean_object* v_a_2419_; lean_object* v_a_2420_; lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2427_; 
lean_dec_ref(v_bs_2402_);
v_a_2419_ = lean_ctor_get(v___x_2410_, 0);
v_a_2420_ = lean_ctor_get(v___x_2410_, 1);
v_isSharedCheck_2427_ = !lean_is_exclusive(v___x_2410_);
if (v_isSharedCheck_2427_ == 0)
{
v___x_2422_ = v___x_2410_;
v_isShared_2423_ = v_isSharedCheck_2427_;
goto v_resetjp_2421_;
}
else
{
lean_inc(v_a_2420_);
lean_inc(v_a_2419_);
lean_dec(v___x_2410_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2427_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
lean_object* v___x_2425_; 
if (v_isShared_2423_ == 0)
{
v___x_2425_ = v___x_2422_;
goto v_reusejp_2424_;
}
else
{
lean_object* v_reuseFailAlloc_2426_; 
v_reuseFailAlloc_2426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2426_, 0, v_a_2419_);
lean_ctor_set(v_reuseFailAlloc_2426_, 1, v_a_2420_);
v___x_2425_ = v_reuseFailAlloc_2426_;
goto v_reusejp_2424_;
}
v_reusejp_2424_:
{
return v___x_2425_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0___boxed(lean_object* v___x_2428_, lean_object* v_sz_2429_, lean_object* v_i_2430_, lean_object* v_bs_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_){
_start:
{
uint8_t v___x_1903__boxed_2434_; size_t v_sz_boxed_2435_; size_t v_i_boxed_2436_; lean_object* v_res_2437_; 
v___x_1903__boxed_2434_ = lean_unbox(v___x_2428_);
v_sz_boxed_2435_ = lean_unbox_usize(v_sz_2429_);
lean_dec(v_sz_2429_);
v_i_boxed_2436_ = lean_unbox_usize(v_i_2430_);
lean_dec(v_i_2430_);
v_res_2437_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(v___x_1903__boxed_2434_, v_sz_boxed_2435_, v_i_boxed_2436_, v_bs_2431_, v___y_2432_, v___y_2433_);
lean_dec_ref(v___y_2432_);
return v_res_2437_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom(lean_object* v_src_2438_, lean_object* v_val_2439_, uint8_t v_canonical_2440_){
_start:
{
lean_object* v___x_2441_; uint8_t v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v___x_2441_ = l_Lean_SourceInfo_fromRef(v_src_2438_, v_canonical_2440_);
v___x_2442_ = 1;
lean_inc(v_val_2439_);
v___x_2443_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_2439_, v___x_2442_);
v___x_2444_ = lean_unsigned_to_nat(0u);
v___x_2445_ = lean_string_utf8_byte_size(v___x_2443_);
v___x_2446_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2446_, 0, v___x_2443_);
lean_ctor_set(v___x_2446_, 1, v___x_2444_);
lean_ctor_set(v___x_2446_, 2, v___x_2445_);
v___x_2447_ = lean_box(0);
v___x_2448_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2448_, 0, v___x_2441_);
lean_ctor_set(v___x_2448_, 1, v___x_2446_);
lean_ctor_set(v___x_2448_, 2, v_val_2439_);
lean_ctor_set(v___x_2448_, 3, v___x_2447_);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom___boxed(lean_object* v_src_2449_, lean_object* v_val_2450_, lean_object* v_canonical_2451_){
_start:
{
uint8_t v_canonical_boxed_2452_; lean_object* v_res_2453_; 
v_canonical_boxed_2452_ = lean_unbox(v_canonical_2451_);
v_res_2453_ = l_Lean_mkIdentFrom(v_src_2449_, v_val_2450_, v_canonical_boxed_2452_);
lean_dec(v_src_2449_);
return v_res_2453_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom(lean_object* v_src_2469_, lean_object* v_text_2470_, uint8_t v_canonical_2471_){
_start:
{
lean_object* v_info_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v_body_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; 
v_info_2472_ = l_Lean_SourceInfo_fromRef(v_src_2469_, v_canonical_2471_);
v___x_2473_ = lean_box(2);
v___x_2474_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__2));
lean_inc_n(v_info_2472_, 2);
v___x_2475_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2475_, 0, v_info_2472_);
lean_ctor_set(v___x_2475_, 1, v_text_2470_);
v___x_2476_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__3));
v___x_2477_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2477_, 0, v_info_2472_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v___x_2478_ = lean_unsigned_to_nat(2u);
v___x_2479_ = lean_mk_empty_array_with_capacity(v___x_2478_);
lean_inc_ref(v___x_2479_);
v___x_2480_ = lean_array_push(v___x_2479_, v___x_2475_);
v___x_2481_ = lean_array_push(v___x_2480_, v___x_2477_);
v_body_2482_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_body_2482_, 0, v___x_2473_);
lean_ctor_set(v_body_2482_, 1, v___x_2474_);
lean_ctor_set(v_body_2482_, 2, v___x_2481_);
v___x_2483_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__5));
v___x_2484_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__6));
v___x_2485_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2485_, 0, v_info_2472_);
lean_ctor_set(v___x_2485_, 1, v___x_2484_);
v___x_2486_ = lean_array_push(v___x_2479_, v___x_2485_);
v___x_2487_ = lean_array_push(v___x_2486_, v_body_2482_);
v___x_2488_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2488_, 0, v___x_2473_);
lean_ctor_set(v___x_2488_, 1, v___x_2483_);
lean_ctor_set(v___x_2488_, 2, v___x_2487_);
return v___x_2488_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom___boxed(lean_object* v_src_2489_, lean_object* v_text_2490_, lean_object* v_canonical_2491_){
_start:
{
uint8_t v_canonical_boxed_2492_; lean_object* v_res_2493_; 
v_canonical_boxed_2492_ = lean_unbox(v_canonical_2491_);
v_res_2493_ = l_Lean_mkMarkdownDocCommentFrom(v_src_2489_, v_text_2490_, v_canonical_boxed_2492_);
lean_dec(v_src_2489_);
return v_res_2493_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocComment(lean_object* v_text_2494_){
_start:
{
lean_object* v___x_2495_; uint8_t v___x_2496_; lean_object* v___x_2497_; 
v___x_2495_ = lean_box(0);
v___x_2496_ = 0;
v___x_2497_ = l_Lean_mkMarkdownDocCommentFrom(v___x_2495_, v_text_2494_, v___x_2496_);
return v___x_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0(lean_object* v_val_2498_, uint8_t v_canonical_2499_, lean_object* v_toPure_2500_, lean_object* v_____do__lift_2501_){
_start:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2502_ = l_Lean_mkIdentFrom(v_____do__lift_2501_, v_val_2498_, v_canonical_2499_);
v___x_2503_ = lean_apply_2(v_toPure_2500_, lean_box(0), v___x_2502_);
return v___x_2503_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0___boxed(lean_object* v_val_2504_, lean_object* v_canonical_2505_, lean_object* v_toPure_2506_, lean_object* v_____do__lift_2507_){
_start:
{
uint8_t v_canonical_boxed_2508_; lean_object* v_res_2509_; 
v_canonical_boxed_2508_ = lean_unbox(v_canonical_2505_);
v_res_2509_ = l_Lean_mkIdentFromRef___redArg___lam__0(v_val_2504_, v_canonical_boxed_2508_, v_toPure_2506_, v_____do__lift_2507_);
lean_dec(v_____do__lift_2507_);
return v_res_2509_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg(lean_object* v_inst_2510_, lean_object* v_inst_2511_, lean_object* v_val_2512_, uint8_t v_canonical_2513_){
_start:
{
lean_object* v_toApplicative_2514_; lean_object* v_toBind_2515_; lean_object* v_getRef_2516_; lean_object* v_toPure_2517_; lean_object* v___x_2518_; lean_object* v___f_2519_; lean_object* v___x_2520_; 
v_toApplicative_2514_ = lean_ctor_get(v_inst_2510_, 0);
lean_inc_ref(v_toApplicative_2514_);
v_toBind_2515_ = lean_ctor_get(v_inst_2510_, 1);
lean_inc(v_toBind_2515_);
lean_dec_ref(v_inst_2510_);
v_getRef_2516_ = lean_ctor_get(v_inst_2511_, 0);
lean_inc(v_getRef_2516_);
lean_dec_ref(v_inst_2511_);
v_toPure_2517_ = lean_ctor_get(v_toApplicative_2514_, 1);
lean_inc(v_toPure_2517_);
lean_dec_ref(v_toApplicative_2514_);
v___x_2518_ = lean_box(v_canonical_2513_);
v___f_2519_ = lean_alloc_closure((void*)(l_Lean_mkIdentFromRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2519_, 0, v_val_2512_);
lean_closure_set(v___f_2519_, 1, v___x_2518_);
lean_closure_set(v___f_2519_, 2, v_toPure_2517_);
v___x_2520_ = lean_apply_4(v_toBind_2515_, lean_box(0), lean_box(0), v_getRef_2516_, v___f_2519_);
return v___x_2520_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___boxed(lean_object* v_inst_2521_, lean_object* v_inst_2522_, lean_object* v_val_2523_, lean_object* v_canonical_2524_){
_start:
{
uint8_t v_canonical_boxed_2525_; lean_object* v_res_2526_; 
v_canonical_boxed_2525_ = lean_unbox(v_canonical_2524_);
v_res_2526_ = l_Lean_mkIdentFromRef___redArg(v_inst_2521_, v_inst_2522_, v_val_2523_, v_canonical_boxed_2525_);
return v_res_2526_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef(lean_object* v_m_2527_, lean_object* v_inst_2528_, lean_object* v_inst_2529_, lean_object* v_val_2530_, uint8_t v_canonical_2531_){
_start:
{
lean_object* v___x_2532_; 
v___x_2532_ = l_Lean_mkIdentFromRef___redArg(v_inst_2528_, v_inst_2529_, v_val_2530_, v_canonical_2531_);
return v___x_2532_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___boxed(lean_object* v_m_2533_, lean_object* v_inst_2534_, lean_object* v_inst_2535_, lean_object* v_val_2536_, lean_object* v_canonical_2537_){
_start:
{
uint8_t v_canonical_boxed_2538_; lean_object* v_res_2539_; 
v_canonical_boxed_2538_ = lean_unbox(v_canonical_2537_);
v_res_2539_ = l_Lean_mkIdentFromRef(v_m_2533_, v_inst_2534_, v_inst_2535_, v_val_2536_, v_canonical_boxed_2538_);
return v_res_2539_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom(lean_object* v_src_2543_, lean_object* v_c_2544_, uint8_t v_canonical_2545_){
_start:
{
lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v_id_2548_; lean_object* v___x_2549_; uint8_t v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2546_ = ((lean_object*)(l_Lean_mkCIdentFrom___closed__1));
v___x_2547_ = lean_unsigned_to_nat(0u);
lean_inc(v_c_2544_);
v_id_2548_ = l_Lean_addMacroScope(v___x_2546_, v_c_2544_, v___x_2547_);
v___x_2549_ = l_Lean_SourceInfo_fromRef(v_src_2543_, v_canonical_2545_);
v___x_2550_ = 1;
lean_inc(v_id_2548_);
v___x_2551_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_id_2548_, v___x_2550_);
v___x_2552_ = lean_string_utf8_byte_size(v___x_2551_);
v___x_2553_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2553_, 0, v___x_2551_);
lean_ctor_set(v___x_2553_, 1, v___x_2547_);
lean_ctor_set(v___x_2553_, 2, v___x_2552_);
v___x_2554_ = lean_box(0);
v___x_2555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2555_, 0, v_c_2544_);
lean_ctor_set(v___x_2555_, 1, v___x_2554_);
v___x_2556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2555_);
lean_ctor_set(v___x_2556_, 1, v___x_2554_);
v___x_2557_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2557_, 0, v___x_2549_);
lean_ctor_set(v___x_2557_, 1, v___x_2553_);
lean_ctor_set(v___x_2557_, 2, v_id_2548_);
lean_ctor_set(v___x_2557_, 3, v___x_2556_);
return v___x_2557_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom___boxed(lean_object* v_src_2558_, lean_object* v_c_2559_, lean_object* v_canonical_2560_){
_start:
{
uint8_t v_canonical_boxed_2561_; lean_object* v_res_2562_; 
v_canonical_boxed_2561_ = lean_unbox(v_canonical_2560_);
v_res_2562_ = l_Lean_mkCIdentFrom(v_src_2558_, v_c_2559_, v_canonical_boxed_2561_);
lean_dec(v_src_2558_);
return v_res_2562_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0(lean_object* v_c_2563_, uint8_t v_canonical_2564_, lean_object* v_toPure_2565_, lean_object* v_____do__lift_2566_){
_start:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2567_ = l_Lean_mkCIdentFrom(v_____do__lift_2566_, v_c_2563_, v_canonical_2564_);
v___x_2568_ = lean_apply_2(v_toPure_2565_, lean_box(0), v___x_2567_);
return v___x_2568_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0___boxed(lean_object* v_c_2569_, lean_object* v_canonical_2570_, lean_object* v_toPure_2571_, lean_object* v_____do__lift_2572_){
_start:
{
uint8_t v_canonical_boxed_2573_; lean_object* v_res_2574_; 
v_canonical_boxed_2573_ = lean_unbox(v_canonical_2570_);
v_res_2574_ = l_Lean_mkCIdentFromRef___redArg___lam__0(v_c_2569_, v_canonical_boxed_2573_, v_toPure_2571_, v_____do__lift_2572_);
lean_dec(v_____do__lift_2572_);
return v_res_2574_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg(lean_object* v_inst_2575_, lean_object* v_inst_2576_, lean_object* v_c_2577_, uint8_t v_canonical_2578_){
_start:
{
lean_object* v_toApplicative_2579_; lean_object* v_toBind_2580_; lean_object* v_getRef_2581_; lean_object* v_toPure_2582_; lean_object* v___x_2583_; lean_object* v___f_2584_; lean_object* v___x_2585_; 
v_toApplicative_2579_ = lean_ctor_get(v_inst_2575_, 0);
lean_inc_ref(v_toApplicative_2579_);
v_toBind_2580_ = lean_ctor_get(v_inst_2575_, 1);
lean_inc(v_toBind_2580_);
lean_dec_ref(v_inst_2575_);
v_getRef_2581_ = lean_ctor_get(v_inst_2576_, 0);
lean_inc(v_getRef_2581_);
lean_dec_ref(v_inst_2576_);
v_toPure_2582_ = lean_ctor_get(v_toApplicative_2579_, 1);
lean_inc(v_toPure_2582_);
lean_dec_ref(v_toApplicative_2579_);
v___x_2583_ = lean_box(v_canonical_2578_);
v___f_2584_ = lean_alloc_closure((void*)(l_Lean_mkCIdentFromRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2584_, 0, v_c_2577_);
lean_closure_set(v___f_2584_, 1, v___x_2583_);
lean_closure_set(v___f_2584_, 2, v_toPure_2582_);
v___x_2585_ = lean_apply_4(v_toBind_2580_, lean_box(0), lean_box(0), v_getRef_2581_, v___f_2584_);
return v___x_2585_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___boxed(lean_object* v_inst_2586_, lean_object* v_inst_2587_, lean_object* v_c_2588_, lean_object* v_canonical_2589_){
_start:
{
uint8_t v_canonical_boxed_2590_; lean_object* v_res_2591_; 
v_canonical_boxed_2590_ = lean_unbox(v_canonical_2589_);
v_res_2591_ = l_Lean_mkCIdentFromRef___redArg(v_inst_2586_, v_inst_2587_, v_c_2588_, v_canonical_boxed_2590_);
return v_res_2591_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef(lean_object* v_m_2592_, lean_object* v_inst_2593_, lean_object* v_inst_2594_, lean_object* v_c_2595_, uint8_t v_canonical_2596_){
_start:
{
lean_object* v___x_2597_; 
v___x_2597_ = l_Lean_mkCIdentFromRef___redArg(v_inst_2593_, v_inst_2594_, v_c_2595_, v_canonical_2596_);
return v___x_2597_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___boxed(lean_object* v_m_2598_, lean_object* v_inst_2599_, lean_object* v_inst_2600_, lean_object* v_c_2601_, lean_object* v_canonical_2602_){
_start:
{
uint8_t v_canonical_boxed_2603_; lean_object* v_res_2604_; 
v_canonical_boxed_2603_ = lean_unbox(v_canonical_2602_);
v_res_2604_ = l_Lean_mkCIdentFromRef(v_m_2598_, v_inst_2599_, v_inst_2600_, v_c_2601_, v_canonical_boxed_2603_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdent(lean_object* v_c_2605_){
_start:
{
lean_object* v___x_2606_; uint8_t v___x_2607_; lean_object* v___x_2608_; 
v___x_2606_ = lean_box(0);
v___x_2607_ = 0;
v___x_2608_ = l_Lean_mkCIdentFrom(v___x_2606_, v_c_2605_, v___x_2607_);
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdent(lean_object* v_val_2609_){
_start:
{
lean_object* v___x_2610_; uint8_t v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2610_ = lean_box(2);
v___x_2611_ = 1;
lean_inc(v_val_2609_);
v___x_2612_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_2609_, v___x_2611_);
v___x_2613_ = lean_unsigned_to_nat(0u);
v___x_2614_ = lean_string_utf8_byte_size(v___x_2612_);
v___x_2615_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2612_);
lean_ctor_set(v___x_2615_, 1, v___x_2613_);
lean_ctor_set(v___x_2615_, 2, v___x_2614_);
v___x_2616_ = lean_box(0);
v___x_2617_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2610_);
lean_ctor_set(v___x_2617_, 1, v___x_2615_);
lean_ctor_set(v___x_2617_, 2, v_val_2609_);
lean_ctor_set(v___x_2617_, 3, v___x_2616_);
return v___x_2617_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkGroupNode(lean_object* v_args_2621_){
_start:
{
lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v___x_2622_ = ((lean_object*)(l_Lean_mkGroupNode___closed__1));
v___x_2623_ = lean_box(2);
v___x_2624_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2623_);
lean_ctor_set(v___x_2624_, 1, v___x_2622_);
lean_ctor_set(v___x_2624_, 2, v_args_2621_);
return v___x_2624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(lean_object* v_sep_2625_, lean_object* v_as_2626_, size_t v_sz_2627_, size_t v_i_2628_, lean_object* v_b_2629_){
_start:
{
uint8_t v___x_2630_; 
v___x_2630_ = lean_usize_dec_lt(v_i_2628_, v_sz_2627_);
if (v___x_2630_ == 0)
{
lean_dec(v_sep_2625_);
return v_b_2629_;
}
else
{
lean_object* v_fst_2631_; lean_object* v_snd_2632_; lean_object* v___x_2634_; uint8_t v_isShared_2635_; uint8_t v_isSharedCheck_2652_; 
v_fst_2631_ = lean_ctor_get(v_b_2629_, 0);
v_snd_2632_ = lean_ctor_get(v_b_2629_, 1);
v_isSharedCheck_2652_ = !lean_is_exclusive(v_b_2629_);
if (v_isSharedCheck_2652_ == 0)
{
v___x_2634_ = v_b_2629_;
v_isShared_2635_ = v_isSharedCheck_2652_;
goto v_resetjp_2633_;
}
else
{
lean_inc(v_snd_2632_);
lean_inc(v_fst_2631_);
lean_dec(v_b_2629_);
v___x_2634_ = lean_box(0);
v_isShared_2635_ = v_isSharedCheck_2652_;
goto v_resetjp_2633_;
}
v_resetjp_2633_:
{
lean_object* v_r_2637_; lean_object* v_i_2646_; lean_object* v_a_2647_; uint8_t v___x_2648_; 
v_i_2646_ = lean_unsigned_to_nat(0u);
v_a_2647_ = lean_array_uget_borrowed(v_as_2626_, v_i_2628_);
v___x_2648_ = lean_nat_dec_lt(v_i_2646_, v_fst_2631_);
if (v___x_2648_ == 0)
{
lean_object* v___x_2649_; 
lean_inc(v_a_2647_);
v___x_2649_ = lean_array_push(v_snd_2632_, v_a_2647_);
v_r_2637_ = v___x_2649_;
goto v___jp_2636_;
}
else
{
lean_object* v___x_2650_; lean_object* v___x_2651_; 
lean_inc(v_sep_2625_);
v___x_2650_ = lean_array_push(v_snd_2632_, v_sep_2625_);
lean_inc(v_a_2647_);
v___x_2651_ = lean_array_push(v___x_2650_, v_a_2647_);
v_r_2637_ = v___x_2651_;
goto v___jp_2636_;
}
v___jp_2636_:
{
lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2641_; 
v___x_2638_ = lean_unsigned_to_nat(1u);
v___x_2639_ = lean_nat_add(v_fst_2631_, v___x_2638_);
lean_dec(v_fst_2631_);
if (v_isShared_2635_ == 0)
{
lean_ctor_set(v___x_2634_, 1, v_r_2637_);
lean_ctor_set(v___x_2634_, 0, v___x_2639_);
v___x_2641_ = v___x_2634_;
goto v_reusejp_2640_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___x_2639_);
lean_ctor_set(v_reuseFailAlloc_2645_, 1, v_r_2637_);
v___x_2641_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2640_;
}
v_reusejp_2640_:
{
size_t v___x_2642_; size_t v___x_2643_; 
v___x_2642_ = ((size_t)1ULL);
v___x_2643_ = lean_usize_add(v_i_2628_, v___x_2642_);
v_i_2628_ = v___x_2643_;
v_b_2629_ = v___x_2641_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0___boxed(lean_object* v_sep_2653_, lean_object* v_as_2654_, lean_object* v_sz_2655_, lean_object* v_i_2656_, lean_object* v_b_2657_){
_start:
{
size_t v_sz_boxed_2658_; size_t v_i_boxed_2659_; lean_object* v_res_2660_; 
v_sz_boxed_2658_ = lean_unbox_usize(v_sz_2655_);
lean_dec(v_sz_2655_);
v_i_boxed_2659_ = lean_unbox_usize(v_i_2656_);
lean_dec(v_i_2656_);
v_res_2660_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(v_sep_2653_, v_as_2654_, v_sz_boxed_2658_, v_i_boxed_2659_, v_b_2657_);
lean_dec_ref(v_as_2654_);
return v_res_2660_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSepArray(lean_object* v_as_2666_, lean_object* v_sep_2667_){
_start:
{
lean_object* v___x_2668_; size_t v_sz_2669_; size_t v___x_2670_; lean_object* v___x_2671_; lean_object* v_snd_2672_; 
v___x_2668_ = ((lean_object*)(l_Lean_mkSepArray___closed__1));
v_sz_2669_ = lean_array_size(v_as_2666_);
v___x_2670_ = ((size_t)0ULL);
v___x_2671_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(v_sep_2667_, v_as_2666_, v_sz_2669_, v___x_2670_, v___x_2668_);
v_snd_2672_ = lean_ctor_get(v___x_2671_, 1);
lean_inc(v_snd_2672_);
lean_dec_ref(v___x_2671_);
return v_snd_2672_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSepArray___boxed(lean_object* v_as_2673_, lean_object* v_sep_2674_){
_start:
{
lean_object* v_res_2675_; 
v_res_2675_ = l_Lean_mkSepArray(v_as_2673_, v_sep_2674_);
lean_dec_ref(v_as_2673_);
return v_res_2675_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkOptionalNode(lean_object* v_arg_2683_){
_start:
{
if (lean_obj_tag(v_arg_2683_) == 0)
{
lean_object* v___x_2684_; 
v___x_2684_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__2));
return v___x_2684_;
}
else
{
lean_object* v_val_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; 
v_val_2685_ = lean_ctor_get(v_arg_2683_, 0);
lean_inc(v_val_2685_);
lean_dec_ref_known(v_arg_2683_, 1);
v___x_2686_ = lean_unsigned_to_nat(1u);
v___x_2687_ = lean_mk_empty_array_with_capacity(v___x_2686_);
v___x_2688_ = lean_array_push(v___x_2687_, v_val_2685_);
v___x_2689_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2690_ = lean_box(2);
v___x_2691_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2690_);
lean_ctor_set(v___x_2691_, 1, v___x_2689_);
lean_ctor_set(v___x_2691_, 2, v___x_2688_);
return v___x_2691_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkHole(lean_object* v_ref_2698_, uint8_t v_canonical_2699_){
_start:
{
lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2700_ = ((lean_object*)(l_Lean_mkHole___closed__1));
v___x_2701_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0));
v___x_2702_ = l_Lean_mkAtomFrom(v_ref_2698_, v___x_2701_, v_canonical_2699_);
v___x_2703_ = lean_unsigned_to_nat(1u);
v___x_2704_ = lean_mk_empty_array_with_capacity(v___x_2703_);
v___x_2705_ = lean_array_push(v___x_2704_, v___x_2702_);
v___x_2706_ = lean_box(2);
v___x_2707_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2707_, 0, v___x_2706_);
lean_ctor_set(v___x_2707_, 1, v___x_2700_);
lean_ctor_set(v___x_2707_, 2, v___x_2705_);
return v___x_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHole___boxed(lean_object* v_ref_2708_, lean_object* v_canonical_2709_){
_start:
{
uint8_t v_canonical_boxed_2710_; lean_object* v_res_2711_; 
v_canonical_boxed_2710_ = lean_unbox(v_canonical_2709_);
v_res_2711_ = l_Lean_mkHole(v_ref_2708_, v_canonical_boxed_2710_);
lean_dec(v_ref_2708_);
return v_res_2711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep(lean_object* v_a_2712_, lean_object* v_sep_2713_){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
v___x_2714_ = l_Lean_mkSepArray(v_a_2712_, v_sep_2713_);
v___x_2715_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2716_ = lean_box(2);
v___x_2717_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2717_, 0, v___x_2716_);
lean_ctor_set(v___x_2717_, 1, v___x_2715_);
lean_ctor_set(v___x_2717_, 2, v___x_2714_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep___boxed(lean_object* v_a_2718_, lean_object* v_sep_2719_){
_start:
{
lean_object* v_res_2720_; 
v_res_2720_ = l_Lean_Syntax_mkSep(v_a_2718_, v_sep_2719_);
lean_dec_ref(v_a_2718_);
return v_res_2720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object* v_sep_2727_, lean_object* v_elems_2728_){
_start:
{
uint8_t v___x_2729_; 
lean_inc_ref(v_sep_2727_);
v___x_2729_ = lean_string_isempty(v_sep_2727_);
if (v___x_2729_ == 0)
{
lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2730_ = l_Lean_mkAtom(v_sep_2727_);
v___x_2731_ = l_Lean_mkSepArray(v_elems_2728_, v___x_2730_);
return v___x_2731_;
}
else
{
lean_object* v___x_2732_; lean_object* v___x_2733_; 
lean_dec_ref(v_sep_2727_);
v___x_2732_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__1));
v___x_2733_ = l_Lean_mkSepArray(v_elems_2728_, v___x_2732_);
return v___x_2733_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems___boxed(lean_object* v_sep_2734_, lean_object* v_elems_2735_){
_start:
{
lean_object* v_res_2736_; 
v_res_2736_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2734_, v_elems_2735_);
lean_dec_ref(v_elems_2735_);
return v_res_2736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(lean_object* v_elems_2737_, lean_object* v_toPure_2738_, lean_object* v_sep_2739_, lean_object* v_ref_2740_){
_start:
{
lean_object* v___y_2742_; uint8_t v___x_2745_; 
lean_inc_ref(v_sep_2739_);
v___x_2745_ = lean_string_isempty(v_sep_2739_);
if (v___x_2745_ == 0)
{
lean_object* v___x_2746_; 
v___x_2746_ = l_Lean_mkAtomFrom(v_ref_2740_, v_sep_2739_, v___x_2745_);
v___y_2742_ = v___x_2746_;
goto v___jp_2741_;
}
else
{
lean_object* v___x_2747_; 
lean_dec_ref(v_sep_2739_);
v___x_2747_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__1));
v___y_2742_ = v___x_2747_;
goto v___jp_2741_;
}
v___jp_2741_:
{
lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2743_ = l_Lean_mkSepArray(v_elems_2737_, v___y_2742_);
v___x_2744_ = lean_apply_2(v_toPure_2738_, lean_box(0), v___x_2743_);
return v___x_2744_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed(lean_object* v_elems_2748_, lean_object* v_toPure_2749_, lean_object* v_sep_2750_, lean_object* v_ref_2751_){
_start:
{
lean_object* v_res_2752_; 
v_res_2752_ = l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(v_elems_2748_, v_toPure_2749_, v_sep_2750_, v_ref_2751_);
lean_dec(v_ref_2751_);
lean_dec_ref(v_elems_2748_);
return v_res_2752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(lean_object* v_inst_2753_, lean_object* v_inst_2754_, lean_object* v_sep_2755_, lean_object* v_elems_2756_){
_start:
{
lean_object* v_toApplicative_2757_; lean_object* v_toBind_2758_; lean_object* v_getRef_2759_; lean_object* v_toPure_2760_; lean_object* v___f_2761_; lean_object* v___x_2762_; 
v_toApplicative_2757_ = lean_ctor_get(v_inst_2753_, 0);
lean_inc_ref(v_toApplicative_2757_);
v_toBind_2758_ = lean_ctor_get(v_inst_2753_, 1);
lean_inc(v_toBind_2758_);
lean_dec_ref(v_inst_2753_);
v_getRef_2759_ = lean_ctor_get(v_inst_2754_, 0);
lean_inc(v_getRef_2759_);
lean_dec_ref(v_inst_2754_);
v_toPure_2760_ = lean_ctor_get(v_toApplicative_2757_, 1);
lean_inc(v_toPure_2760_);
lean_dec_ref(v_toApplicative_2757_);
v___f_2761_ = lean_alloc_closure((void*)(l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2761_, 0, v_elems_2756_);
lean_closure_set(v___f_2761_, 1, v_toPure_2760_);
lean_closure_set(v___f_2761_, 2, v_sep_2755_);
v___x_2762_ = lean_apply_4(v_toBind_2758_, lean_box(0), lean_box(0), v_getRef_2759_, v___f_2761_);
return v___x_2762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef(lean_object* v_m_2763_, lean_object* v_inst_2764_, lean_object* v_inst_2765_, lean_object* v_sep_2766_, lean_object* v_elems_2767_){
_start:
{
lean_object* v___x_2768_; 
v___x_2768_ = l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(v_inst_2764_, v_inst_2765_, v_sep_2766_, v_elems_2767_);
return v___x_2768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg(lean_object* v_sep_2769_, lean_object* v_elems_2770_){
_start:
{
lean_object* v___x_2771_; 
v___x_2771_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2769_, v_elems_2770_);
return v___x_2771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg___boxed(lean_object* v_sep_2772_, lean_object* v_elems_2773_){
_start:
{
lean_object* v_res_2774_; 
v_res_2774_ = l_Lean_Syntax_TSepArray_ofElems___redArg(v_sep_2772_, v_elems_2773_);
lean_dec_ref(v_elems_2773_);
return v_res_2774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems(lean_object* v_k_2775_, lean_object* v_sep_2776_, lean_object* v_elems_2777_){
_start:
{
lean_object* v___x_2778_; 
v___x_2778_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2776_, v_elems_2777_);
return v___x_2778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___boxed(lean_object* v_k_2779_, lean_object* v_sep_2780_, lean_object* v_elems_2781_){
_start:
{
lean_object* v_res_2782_; 
v_res_2782_ = l_Lean_Syntax_TSepArray_ofElems(v_k_2779_, v_sep_2780_, v_elems_2781_);
lean_dec_ref(v_elems_2781_);
lean_dec(v_k_2779_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayTSepArray(lean_object* v_k_2783_, lean_object* v_sep_2784_){
_start:
{
lean_object* v___x_2785_; 
v___x_2785_ = lean_alloc_closure((void*)(l_Lean_Syntax_TSepArray_ofElems___boxed), 3, 2);
lean_closure_set(v___x_2785_, 0, v_k_2783_);
lean_closure_set(v___x_2785_, 1, v_sep_2784_);
return v___x_2785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkApp(lean_object* v_fn_2792_, lean_object* v_x_2793_){
_start:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; uint8_t v___x_2796_; 
v___x_2794_ = lean_array_get_size(v_x_2793_);
v___x_2795_ = lean_unsigned_to_nat(0u);
v___x_2796_ = lean_nat_dec_eq(v___x_2794_, v___x_2795_);
if (v___x_2796_ == 0)
{
lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2797_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_2798_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2799_ = lean_box(2);
v___x_2800_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2800_, 0, v___x_2799_);
lean_ctor_set(v___x_2800_, 1, v___x_2798_);
lean_ctor_set(v___x_2800_, 2, v_x_2793_);
v___x_2801_ = lean_unsigned_to_nat(2u);
v___x_2802_ = lean_mk_empty_array_with_capacity(v___x_2801_);
v___x_2803_ = lean_array_push(v___x_2802_, v_fn_2792_);
v___x_2804_ = lean_array_push(v___x_2803_, v___x_2800_);
v___x_2805_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2805_, 0, v___x_2799_);
lean_ctor_set(v___x_2805_, 1, v___x_2797_);
lean_ctor_set(v___x_2805_, 2, v___x_2804_);
return v___x_2805_;
}
else
{
lean_dec_ref(v_x_2793_);
return v_fn_2792_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCApp(lean_object* v_fn_2806_, lean_object* v_args_2807_){
_start:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = l_Lean_mkCIdent(v_fn_2806_);
v___x_2809_ = l_Lean_Syntax_mkApp(v___x_2808_, v_args_2807_);
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkLit(lean_object* v_kind_2810_, lean_object* v_val_2811_, lean_object* v_info_2812_){
_start:
{
lean_object* v_atom_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; 
v_atom_2813_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_2813_, 0, v_info_2812_);
lean_ctor_set(v_atom_2813_, 1, v_val_2811_);
v___x_2814_ = lean_unsigned_to_nat(1u);
v___x_2815_ = lean_mk_empty_array_with_capacity(v___x_2814_);
v___x_2816_ = lean_array_push(v___x_2815_, v_atom_2813_);
v___x_2817_ = lean_box(2);
v___x_2818_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2818_, 0, v___x_2817_);
lean_ctor_set(v___x_2818_, 1, v_kind_2810_);
lean_ctor_set(v___x_2818_, 2, v___x_2816_);
return v___x_2818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit(uint32_t v_val_2822_, lean_object* v_info_2823_){
_start:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v___x_2824_ = ((lean_object*)(l_Lean_Syntax_mkCharLit___closed__1));
v___x_2825_ = l_Char_quote(v_val_2822_);
v___x_2826_ = l_Lean_Syntax_mkLit(v___x_2824_, v___x_2825_, v_info_2823_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit___boxed(lean_object* v_val_2827_, lean_object* v_info_2828_){
_start:
{
uint32_t v_val_boxed_2829_; lean_object* v_res_2830_; 
v_val_boxed_2829_ = lean_unbox_uint32(v_val_2827_);
lean_dec(v_val_2827_);
v_res_2830_ = l_Lean_Syntax_mkCharLit(v_val_boxed_2829_, v_info_2828_);
return v_res_2830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkStrLit(lean_object* v_val_2834_, lean_object* v_info_2835_){
_start:
{
lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; 
v___x_2836_ = ((lean_object*)(l_Lean_Syntax_mkStrLit___closed__1));
v___x_2837_ = l_String_quote(v_val_2834_);
v___x_2838_ = l_Lean_Syntax_mkLit(v___x_2836_, v___x_2837_, v_info_2835_);
return v___x_2838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNumLit(lean_object* v_val_2842_, lean_object* v_info_2843_){
_start:
{
lean_object* v___x_2844_; lean_object* v___x_2845_; 
v___x_2844_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_2845_ = l_Lean_Syntax_mkLit(v___x_2844_, v_val_2842_, v_info_2843_);
return v___x_2845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit(lean_object* v_val_2846_, lean_object* v_info_2847_){
_start:
{
lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; 
v___x_2848_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_2849_ = l_Nat_reprFast(v_val_2846_);
v___x_2850_ = l_Lean_Syntax_mkLit(v___x_2848_, v___x_2849_, v_info_2847_);
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit___boxed(lean_object* v_val_2851_, lean_object* v_info_2852_){
_start:
{
lean_object* v_res_2853_; 
v_res_2853_ = l_Lean_Syntax_mkNatLit(v_val_2851_, v_info_2852_);
lean_dec(v_val_2851_);
return v_res_2853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkScientificLit(lean_object* v_val_2857_, lean_object* v_info_2858_){
_start:
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2859_ = ((lean_object*)(l_Lean_Syntax_mkScientificLit___closed__1));
v___x_2860_ = l_Lean_Syntax_mkLit(v___x_2859_, v_val_2857_, v_info_2858_);
return v___x_2860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNameLit(lean_object* v_val_2864_, lean_object* v_info_2865_){
_start:
{
lean_object* v___x_2866_; lean_object* v___x_2867_; 
v___x_2866_ = ((lean_object*)(l_Lean_Syntax_mkNameLit___closed__1));
v___x_2867_ = l_Lean_Syntax_mkLit(v___x_2866_, v_val_2864_, v_info_2865_);
return v___x_2867_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(lean_object* v_s_2868_, lean_object* v_i_2869_, lean_object* v_val_2870_){
_start:
{
uint8_t v___x_2871_; 
v___x_2871_ = lean_string_utf8_at_end(v_s_2868_, v_i_2869_);
if (v___x_2871_ == 0)
{
uint32_t v_c_2872_; uint32_t v___x_2873_; uint8_t v___x_2874_; 
v_c_2872_ = lean_string_utf8_get(v_s_2868_, v_i_2869_);
v___x_2873_ = 48;
v___x_2874_ = lean_uint32_dec_eq(v_c_2872_, v___x_2873_);
if (v___x_2874_ == 0)
{
uint32_t v___x_2875_; uint8_t v___x_2876_; 
v___x_2875_ = 49;
v___x_2876_ = lean_uint32_dec_eq(v_c_2872_, v___x_2875_);
if (v___x_2876_ == 0)
{
uint32_t v___x_2877_; uint8_t v___x_2878_; 
v___x_2877_ = 95;
v___x_2878_ = lean_uint32_dec_eq(v_c_2872_, v___x_2877_);
if (v___x_2878_ == 0)
{
lean_object* v___x_2879_; 
lean_dec(v_val_2870_);
lean_dec(v_i_2869_);
v___x_2879_ = lean_box(0);
return v___x_2879_;
}
else
{
lean_object* v___x_2880_; 
v___x_2880_ = lean_string_utf8_next(v_s_2868_, v_i_2869_);
lean_dec(v_i_2869_);
v_i_2869_ = v___x_2880_;
goto _start;
}
}
else
{
lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; 
v___x_2882_ = lean_string_utf8_next(v_s_2868_, v_i_2869_);
lean_dec(v_i_2869_);
v___x_2883_ = lean_unsigned_to_nat(2u);
v___x_2884_ = lean_nat_mul(v___x_2883_, v_val_2870_);
lean_dec(v_val_2870_);
v___x_2885_ = lean_unsigned_to_nat(1u);
v___x_2886_ = lean_nat_add(v___x_2884_, v___x_2885_);
lean_dec(v___x_2884_);
v_i_2869_ = v___x_2882_;
v_val_2870_ = v___x_2886_;
goto _start;
}
}
else
{
lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; 
v___x_2888_ = lean_string_utf8_next(v_s_2868_, v_i_2869_);
lean_dec(v_i_2869_);
v___x_2889_ = lean_unsigned_to_nat(2u);
v___x_2890_ = lean_nat_mul(v___x_2889_, v_val_2870_);
lean_dec(v_val_2870_);
v_i_2869_ = v___x_2888_;
v_val_2870_ = v___x_2890_;
goto _start;
}
}
else
{
lean_object* v___x_2892_; 
lean_dec(v_i_2869_);
v___x_2892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2892_, 0, v_val_2870_);
return v___x_2892_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux___boxed(lean_object* v_s_2893_, lean_object* v_i_2894_, lean_object* v_val_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(v_s_2893_, v_i_2894_, v_val_2895_);
lean_dec_ref(v_s_2893_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(lean_object* v_s_2897_, lean_object* v_i_2898_, lean_object* v_val_2899_){
_start:
{
uint8_t v___x_2900_; 
v___x_2900_ = lean_string_utf8_at_end(v_s_2897_, v_i_2898_);
if (v___x_2900_ == 0)
{
uint32_t v_c_2901_; uint32_t v___x_2908_; uint8_t v___x_2909_; 
v_c_2901_ = lean_string_utf8_get(v_s_2897_, v_i_2898_);
v___x_2908_ = 48;
v___x_2909_ = lean_uint32_dec_le(v___x_2908_, v_c_2901_);
if (v___x_2909_ == 0)
{
goto v___jp_2902_;
}
else
{
uint32_t v___x_2910_; uint8_t v___x_2911_; 
v___x_2910_ = 55;
v___x_2911_ = lean_uint32_dec_le(v_c_2901_, v___x_2910_);
if (v___x_2911_ == 0)
{
goto v___jp_2902_;
}
else
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; 
v___x_2912_ = lean_string_utf8_next(v_s_2897_, v_i_2898_);
lean_dec(v_i_2898_);
v___x_2913_ = lean_unsigned_to_nat(8u);
v___x_2914_ = lean_nat_mul(v___x_2913_, v_val_2899_);
lean_dec(v_val_2899_);
v___x_2915_ = lean_uint32_to_nat(v_c_2901_);
v___x_2916_ = lean_nat_add(v___x_2914_, v___x_2915_);
lean_dec(v___x_2915_);
lean_dec(v___x_2914_);
v___x_2917_ = lean_unsigned_to_nat(48u);
v___x_2918_ = lean_nat_sub(v___x_2916_, v___x_2917_);
lean_dec(v___x_2916_);
v_i_2898_ = v___x_2912_;
v_val_2899_ = v___x_2918_;
goto _start;
}
}
v___jp_2902_:
{
uint32_t v___x_2903_; uint8_t v___x_2904_; 
v___x_2903_ = 95;
v___x_2904_ = lean_uint32_dec_eq(v_c_2901_, v___x_2903_);
if (v___x_2904_ == 0)
{
lean_object* v___x_2905_; 
lean_dec(v_val_2899_);
lean_dec(v_i_2898_);
v___x_2905_ = lean_box(0);
return v___x_2905_;
}
else
{
lean_object* v___x_2906_; 
v___x_2906_ = lean_string_utf8_next(v_s_2897_, v_i_2898_);
lean_dec(v_i_2898_);
v_i_2898_ = v___x_2906_;
goto _start;
}
}
}
else
{
lean_object* v___x_2920_; 
lean_dec(v_i_2898_);
v___x_2920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2920_, 0, v_val_2899_);
return v___x_2920_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux___boxed(lean_object* v_s_2921_, lean_object* v_i_2922_, lean_object* v_val_2923_){
_start:
{
lean_object* v_res_2924_; 
v_res_2924_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(v_s_2921_, v_i_2922_, v_val_2923_);
lean_dec_ref(v_s_2921_);
return v_res_2924_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(lean_object* v_s_2925_, lean_object* v_i_2926_){
_start:
{
uint32_t v_c_2927_; lean_object* v_i_2928_; uint32_t v___x_2955_; uint8_t v___x_2956_; 
v_c_2927_ = lean_string_utf8_get(v_s_2925_, v_i_2926_);
v_i_2928_ = lean_string_utf8_next(v_s_2925_, v_i_2926_);
v___x_2955_ = 48;
v___x_2956_ = lean_uint32_dec_le(v___x_2955_, v_c_2927_);
if (v___x_2956_ == 0)
{
goto v___jp_2943_;
}
else
{
uint32_t v___x_2957_; uint8_t v___x_2958_; 
v___x_2957_ = 57;
v___x_2958_ = lean_uint32_dec_le(v_c_2927_, v___x_2957_);
if (v___x_2958_ == 0)
{
goto v___jp_2943_;
}
else
{
lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; 
v___x_2959_ = lean_uint32_to_nat(v_c_2927_);
v___x_2960_ = lean_unsigned_to_nat(48u);
v___x_2961_ = lean_nat_sub(v___x_2959_, v___x_2960_);
lean_dec(v___x_2959_);
v___x_2962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2961_);
lean_ctor_set(v___x_2962_, 1, v_i_2928_);
v___x_2963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2962_);
return v___x_2963_;
}
}
v___jp_2929_:
{
uint32_t v___x_2930_; uint8_t v___x_2931_; 
v___x_2930_ = 65;
v___x_2931_ = lean_uint32_dec_le(v___x_2930_, v_c_2927_);
if (v___x_2931_ == 0)
{
lean_object* v___x_2932_; 
lean_dec(v_i_2928_);
v___x_2932_ = lean_box(0);
return v___x_2932_;
}
else
{
uint32_t v___x_2933_; uint8_t v___x_2934_; 
v___x_2933_ = 70;
v___x_2934_ = lean_uint32_dec_le(v_c_2927_, v___x_2933_);
if (v___x_2934_ == 0)
{
lean_object* v___x_2935_; 
lean_dec(v_i_2928_);
v___x_2935_ = lean_box(0);
return v___x_2935_;
}
else
{
lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2936_ = lean_unsigned_to_nat(10u);
v___x_2937_ = lean_uint32_to_nat(v_c_2927_);
v___x_2938_ = lean_nat_add(v___x_2936_, v___x_2937_);
lean_dec(v___x_2937_);
v___x_2939_ = lean_unsigned_to_nat(65u);
v___x_2940_ = lean_nat_sub(v___x_2938_, v___x_2939_);
lean_dec(v___x_2938_);
v___x_2941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2941_, 0, v___x_2940_);
lean_ctor_set(v___x_2941_, 1, v_i_2928_);
v___x_2942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2941_);
return v___x_2942_;
}
}
}
v___jp_2943_:
{
uint32_t v___x_2944_; uint8_t v___x_2945_; 
v___x_2944_ = 97;
v___x_2945_ = lean_uint32_dec_le(v___x_2944_, v_c_2927_);
if (v___x_2945_ == 0)
{
goto v___jp_2929_;
}
else
{
uint32_t v___x_2946_; uint8_t v___x_2947_; 
v___x_2946_ = 102;
v___x_2947_ = lean_uint32_dec_le(v_c_2927_, v___x_2946_);
if (v___x_2947_ == 0)
{
goto v___jp_2929_;
}
else
{
lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; 
v___x_2948_ = lean_unsigned_to_nat(10u);
v___x_2949_ = lean_uint32_to_nat(v_c_2927_);
v___x_2950_ = lean_nat_add(v___x_2948_, v___x_2949_);
lean_dec(v___x_2949_);
v___x_2951_ = lean_unsigned_to_nat(97u);
v___x_2952_ = lean_nat_sub(v___x_2950_, v___x_2951_);
lean_dec(v___x_2950_);
v___x_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2953_, 0, v___x_2952_);
lean_ctor_set(v___x_2953_, 1, v_i_2928_);
v___x_2954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2954_, 0, v___x_2953_);
return v___x_2954_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit___boxed(lean_object* v_s_2964_, lean_object* v_i_2965_){
_start:
{
lean_object* v_res_2966_; 
v_res_2966_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_2964_, v_i_2965_);
lean_dec(v_i_2965_);
lean_dec_ref(v_s_2964_);
return v_res_2966_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(lean_object* v_s_2967_, lean_object* v_i_2968_, lean_object* v_val_2969_){
_start:
{
uint8_t v___x_2970_; 
v___x_2970_ = lean_string_utf8_at_end(v_s_2967_, v_i_2968_);
if (v___x_2970_ == 0)
{
lean_object* v___x_2971_; 
v___x_2971_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_2967_, v_i_2968_);
if (lean_obj_tag(v___x_2971_) == 0)
{
uint32_t v___x_2972_; uint32_t v___x_2973_; uint8_t v___x_2974_; 
v___x_2972_ = lean_string_utf8_get(v_s_2967_, v_i_2968_);
v___x_2973_ = 95;
v___x_2974_ = lean_uint32_dec_eq(v___x_2972_, v___x_2973_);
if (v___x_2974_ == 0)
{
lean_object* v___x_2975_; 
lean_dec(v_val_2969_);
lean_dec(v_i_2968_);
v___x_2975_ = lean_box(0);
return v___x_2975_;
}
else
{
lean_object* v___x_2976_; 
v___x_2976_ = lean_string_utf8_next(v_s_2967_, v_i_2968_);
lean_dec(v_i_2968_);
v_i_2968_ = v___x_2976_;
goto _start;
}
}
else
{
lean_object* v_val_2978_; lean_object* v_fst_2979_; lean_object* v_snd_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; 
lean_dec(v_i_2968_);
v_val_2978_ = lean_ctor_get(v___x_2971_, 0);
lean_inc(v_val_2978_);
lean_dec_ref_known(v___x_2971_, 1);
v_fst_2979_ = lean_ctor_get(v_val_2978_, 0);
lean_inc(v_fst_2979_);
v_snd_2980_ = lean_ctor_get(v_val_2978_, 1);
lean_inc(v_snd_2980_);
lean_dec(v_val_2978_);
v___x_2981_ = lean_unsigned_to_nat(16u);
v___x_2982_ = lean_nat_mul(v___x_2981_, v_val_2969_);
lean_dec(v_val_2969_);
v___x_2983_ = lean_nat_add(v___x_2982_, v_fst_2979_);
lean_dec(v_fst_2979_);
lean_dec(v___x_2982_);
v_i_2968_ = v_snd_2980_;
v_val_2969_ = v___x_2983_;
goto _start;
}
}
else
{
lean_object* v___x_2985_; 
lean_dec(v_i_2968_);
v___x_2985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2985_, 0, v_val_2969_);
return v___x_2985_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux___boxed(lean_object* v_s_2986_, lean_object* v_i_2987_, lean_object* v_val_2988_){
_start:
{
lean_object* v_res_2989_; 
v_res_2989_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_s_2986_, v_i_2987_, v_val_2988_);
lean_dec_ref(v_s_2986_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(lean_object* v_s_2990_, lean_object* v_i_2991_, lean_object* v_val_2992_){
_start:
{
uint8_t v___x_2993_; 
v___x_2993_ = lean_string_utf8_at_end(v_s_2990_, v_i_2991_);
if (v___x_2993_ == 0)
{
uint32_t v_c_2994_; uint32_t v___x_3001_; uint8_t v___x_3002_; 
v_c_2994_ = lean_string_utf8_get(v_s_2990_, v_i_2991_);
v___x_3001_ = 48;
v___x_3002_ = lean_uint32_dec_le(v___x_3001_, v_c_2994_);
if (v___x_3002_ == 0)
{
goto v___jp_2995_;
}
else
{
uint32_t v___x_3003_; uint8_t v___x_3004_; 
v___x_3003_ = 57;
v___x_3004_ = lean_uint32_dec_le(v_c_2994_, v___x_3003_);
if (v___x_3004_ == 0)
{
goto v___jp_2995_;
}
else
{
lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; 
v___x_3005_ = lean_string_utf8_next(v_s_2990_, v_i_2991_);
lean_dec(v_i_2991_);
v___x_3006_ = lean_unsigned_to_nat(10u);
v___x_3007_ = lean_nat_mul(v___x_3006_, v_val_2992_);
lean_dec(v_val_2992_);
v___x_3008_ = lean_uint32_to_nat(v_c_2994_);
v___x_3009_ = lean_nat_add(v___x_3007_, v___x_3008_);
lean_dec(v___x_3008_);
lean_dec(v___x_3007_);
v___x_3010_ = lean_unsigned_to_nat(48u);
v___x_3011_ = lean_nat_sub(v___x_3009_, v___x_3010_);
lean_dec(v___x_3009_);
v_i_2991_ = v___x_3005_;
v_val_2992_ = v___x_3011_;
goto _start;
}
}
v___jp_2995_:
{
uint32_t v___x_2996_; uint8_t v___x_2997_; 
v___x_2996_ = 95;
v___x_2997_ = lean_uint32_dec_eq(v_c_2994_, v___x_2996_);
if (v___x_2997_ == 0)
{
lean_object* v___x_2998_; 
lean_dec(v_val_2992_);
lean_dec(v_i_2991_);
v___x_2998_ = lean_box(0);
return v___x_2998_;
}
else
{
lean_object* v___x_2999_; 
v___x_2999_ = lean_string_utf8_next(v_s_2990_, v_i_2991_);
lean_dec(v_i_2991_);
v_i_2991_ = v___x_2999_;
goto _start;
}
}
}
else
{
lean_object* v___x_3013_; 
lean_dec(v_i_2991_);
v___x_3013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3013_, 0, v_val_2992_);
return v___x_3013_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux___boxed(lean_object* v_s_3014_, lean_object* v_i_3015_, lean_object* v_val_3016_){
_start:
{
lean_object* v_res_3017_; 
v_res_3017_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_3014_, v_i_3015_, v_val_3016_);
lean_dec_ref(v_s_3014_);
return v_res_3017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNatLitVal_x3f(lean_object* v_s_3020_){
_start:
{
lean_object* v_len_3021_; lean_object* v___x_3022_; uint8_t v___x_3032_; 
v_len_3021_ = lean_string_length(v_s_3020_);
v___x_3022_ = lean_unsigned_to_nat(0u);
v___x_3032_ = lean_nat_dec_eq(v_len_3021_, v___x_3022_);
if (v___x_3032_ == 0)
{
uint32_t v_c_3033_; uint32_t v___x_3034_; uint8_t v___x_3035_; 
v_c_3033_ = lean_string_utf8_get(v_s_3020_, v___x_3022_);
v___x_3034_ = 48;
v___x_3035_ = lean_uint32_dec_eq(v_c_3033_, v___x_3034_);
if (v___x_3035_ == 0)
{
uint8_t v___x_3036_; 
lean_dec(v_len_3021_);
v___x_3036_ = lean_uint32_dec_le(v___x_3034_, v_c_3033_);
if (v___x_3036_ == 0)
{
lean_object* v___x_3037_; 
v___x_3037_ = lean_box(0);
return v___x_3037_;
}
else
{
uint32_t v___x_3038_; uint8_t v___x_3039_; 
v___x_3038_ = 57;
v___x_3039_ = lean_uint32_dec_le(v_c_3033_, v___x_3038_);
if (v___x_3039_ == 0)
{
lean_object* v___x_3040_; 
v___x_3040_ = lean_box(0);
return v___x_3040_;
}
else
{
lean_object* v___x_3041_; 
v___x_3041_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_3020_, v___x_3022_, v___x_3022_);
return v___x_3041_;
}
}
}
else
{
lean_object* v___x_3042_; uint8_t v___x_3043_; 
v___x_3042_ = lean_unsigned_to_nat(1u);
v___x_3043_ = lean_nat_dec_eq(v_len_3021_, v___x_3042_);
lean_dec(v_len_3021_);
if (v___x_3043_ == 0)
{
uint32_t v_c_3044_; uint32_t v___x_3045_; uint8_t v___x_3046_; 
v_c_3044_ = lean_string_utf8_get(v_s_3020_, v___x_3042_);
v___x_3045_ = 120;
v___x_3046_ = lean_uint32_dec_eq(v_c_3044_, v___x_3045_);
if (v___x_3046_ == 0)
{
uint32_t v___x_3047_; uint8_t v___x_3048_; 
v___x_3047_ = 88;
v___x_3048_ = lean_uint32_dec_eq(v_c_3044_, v___x_3047_);
if (v___x_3048_ == 0)
{
uint32_t v___x_3049_; uint8_t v___x_3050_; 
v___x_3049_ = 98;
v___x_3050_ = lean_uint32_dec_eq(v_c_3044_, v___x_3049_);
if (v___x_3050_ == 0)
{
uint32_t v___x_3051_; uint8_t v___x_3052_; 
v___x_3051_ = 66;
v___x_3052_ = lean_uint32_dec_eq(v_c_3044_, v___x_3051_);
if (v___x_3052_ == 0)
{
uint32_t v___x_3053_; uint8_t v___x_3054_; 
v___x_3053_ = 111;
v___x_3054_ = lean_uint32_dec_eq(v_c_3044_, v___x_3053_);
if (v___x_3054_ == 0)
{
uint32_t v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = 79;
v___x_3056_ = lean_uint32_dec_eq(v_c_3044_, v___x_3055_);
if (v___x_3056_ == 0)
{
uint8_t v___x_3057_; 
v___x_3057_ = lean_uint32_dec_le(v___x_3034_, v_c_3044_);
if (v___x_3057_ == 0)
{
lean_object* v___x_3058_; 
v___x_3058_ = lean_box(0);
return v___x_3058_;
}
else
{
uint32_t v___x_3059_; uint8_t v___x_3060_; 
v___x_3059_ = 57;
v___x_3060_ = lean_uint32_dec_le(v_c_3044_, v___x_3059_);
if (v___x_3060_ == 0)
{
lean_object* v___x_3061_; 
v___x_3061_ = lean_box(0);
return v___x_3061_;
}
else
{
lean_object* v___x_3062_; 
v___x_3062_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_3020_, v___x_3022_, v___x_3022_);
return v___x_3062_;
}
}
}
else
{
goto v___jp_3023_;
}
}
else
{
goto v___jp_3023_;
}
}
else
{
goto v___jp_3026_;
}
}
else
{
goto v___jp_3026_;
}
}
else
{
goto v___jp_3029_;
}
}
else
{
goto v___jp_3029_;
}
}
else
{
lean_object* v___x_3063_; 
v___x_3063_ = ((lean_object*)(l_Lean_Syntax_decodeNatLitVal_x3f___closed__0));
return v___x_3063_;
}
}
}
else
{
lean_object* v___x_3064_; 
lean_dec(v_len_3021_);
v___x_3064_ = lean_box(0);
return v___x_3064_;
}
v___jp_3023_:
{
lean_object* v___x_3024_; lean_object* v___x_3025_; 
v___x_3024_ = lean_unsigned_to_nat(2u);
v___x_3025_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(v_s_3020_, v___x_3024_, v___x_3022_);
return v___x_3025_;
}
v___jp_3026_:
{
lean_object* v___x_3027_; lean_object* v___x_3028_; 
v___x_3027_ = lean_unsigned_to_nat(2u);
v___x_3028_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(v_s_3020_, v___x_3027_, v___x_3022_);
return v___x_3028_;
}
v___jp_3029_:
{
lean_object* v___x_3030_; lean_object* v___x_3031_; 
v___x_3030_ = lean_unsigned_to_nat(2u);
v___x_3031_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_s_3020_, v___x_3030_, v___x_3022_);
return v___x_3031_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNatLitVal_x3f___boxed(lean_object* v_s_3065_){
_start:
{
lean_object* v_res_3066_; 
v_res_3066_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_s_3065_);
lean_dec_ref(v_s_3065_);
return v_res_3066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f(lean_object* v_litKind_3067_, lean_object* v_stx_3068_){
_start:
{
if (lean_obj_tag(v_stx_3068_) == 1)
{
lean_object* v_kind_3069_; lean_object* v_args_3070_; uint8_t v___x_3071_; 
v_kind_3069_ = lean_ctor_get(v_stx_3068_, 1);
v_args_3070_ = lean_ctor_get(v_stx_3068_, 2);
v___x_3071_ = lean_name_eq(v_kind_3069_, v_litKind_3067_);
if (v___x_3071_ == 0)
{
lean_object* v___x_3072_; 
v___x_3072_ = lean_box(0);
return v___x_3072_;
}
else
{
lean_object* v___x_3073_; lean_object* v___x_3074_; uint8_t v___x_3075_; 
v___x_3073_ = lean_array_get_size(v_args_3070_);
v___x_3074_ = lean_unsigned_to_nat(1u);
v___x_3075_ = lean_nat_dec_eq(v___x_3073_, v___x_3074_);
if (v___x_3075_ == 0)
{
lean_object* v___x_3076_; 
v___x_3076_ = lean_box(0);
return v___x_3076_;
}
else
{
lean_object* v___x_3077_; lean_object* v___x_3078_; 
v___x_3077_ = lean_unsigned_to_nat(0u);
v___x_3078_ = lean_array_fget_borrowed(v_args_3070_, v___x_3077_);
if (lean_obj_tag(v___x_3078_) == 2)
{
lean_object* v_val_3079_; lean_object* v___x_3080_; 
v_val_3079_ = lean_ctor_get(v___x_3078_, 1);
lean_inc_ref(v_val_3079_);
v___x_3080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3080_, 0, v_val_3079_);
return v___x_3080_;
}
else
{
lean_object* v___x_3081_; 
v___x_3081_ = lean_box(0);
return v___x_3081_;
}
}
}
}
else
{
lean_object* v___x_3082_; 
v___x_3082_ = lean_box(0);
return v___x_3082_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f___boxed(lean_object* v_litKind_3083_, lean_object* v_stx_3084_){
_start:
{
lean_object* v_res_3085_; 
v_res_3085_ = l_Lean_Syntax_isLit_x3f(v_litKind_3083_, v_stx_3084_);
lean_dec(v_stx_3084_);
lean_dec(v_litKind_3083_);
return v_res_3085_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(lean_object* v_litKind_3086_, lean_object* v_stx_3087_){
_start:
{
lean_object* v___x_3088_; 
v___x_3088_ = l_Lean_Syntax_isLit_x3f(v_litKind_3086_, v_stx_3087_);
if (lean_obj_tag(v___x_3088_) == 1)
{
lean_object* v_val_3089_; lean_object* v___x_3090_; 
v_val_3089_ = lean_ctor_get(v___x_3088_, 0);
lean_inc(v_val_3089_);
lean_dec_ref_known(v___x_3088_, 1);
v___x_3090_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_val_3089_);
lean_dec(v_val_3089_);
return v___x_3090_;
}
else
{
lean_object* v___x_3091_; 
lean_dec(v___x_3088_);
v___x_3091_ = lean_box(0);
return v___x_3091_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux___boxed(lean_object* v_litKind_3092_, lean_object* v_stx_3093_){
_start:
{
lean_object* v_res_3094_; 
v_res_3094_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v_litKind_3092_, v_stx_3093_);
lean_dec(v_stx_3093_);
lean_dec(v_litKind_3092_);
return v_res_3094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object* v_s_3095_){
_start:
{
lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3096_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_3097_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v___x_3096_, v_s_3095_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f___boxed(lean_object* v_s_3098_){
_start:
{
lean_object* v_res_3099_; 
v_res_3099_ = l_Lean_Syntax_isNatLit_x3f(v_s_3098_);
lean_dec(v_s_3098_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f(lean_object* v_s_3103_){
_start:
{
lean_object* v___x_3104_; lean_object* v___x_3105_; 
v___x_3104_ = ((lean_object*)(l_Lean_Syntax_isFieldIdx_x3f___closed__1));
v___x_3105_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v___x_3104_, v_s_3103_);
return v___x_3105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f___boxed(lean_object* v_s_3106_){
_start:
{
lean_object* v_res_3107_; 
v_res_3107_ = l_Lean_Syntax_isFieldIdx_x3f(v_s_3106_);
lean_dec(v_s_3106_);
return v_res_3107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(lean_object* v_s_3108_, lean_object* v_i_3109_, lean_object* v_val_3110_, lean_object* v_e_3111_, uint8_t v_sign_3112_, lean_object* v_exp_3113_){
_start:
{
uint8_t v___x_3114_; 
v___x_3114_ = lean_string_utf8_at_end(v_s_3108_, v_i_3109_);
if (v___x_3114_ == 0)
{
uint32_t v_c_3115_; uint32_t v___x_3122_; uint8_t v___x_3123_; 
v_c_3115_ = lean_string_utf8_get(v_s_3108_, v_i_3109_);
v___x_3122_ = 48;
v___x_3123_ = lean_uint32_dec_le(v___x_3122_, v_c_3115_);
if (v___x_3123_ == 0)
{
goto v___jp_3116_;
}
else
{
uint32_t v___x_3124_; uint8_t v___x_3125_; 
v___x_3124_ = 57;
v___x_3125_ = lean_uint32_dec_le(v_c_3115_, v___x_3124_);
if (v___x_3125_ == 0)
{
goto v___jp_3116_;
}
else
{
lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; 
v___x_3126_ = lean_string_utf8_next(v_s_3108_, v_i_3109_);
lean_dec(v_i_3109_);
v___x_3127_ = lean_unsigned_to_nat(10u);
v___x_3128_ = lean_nat_mul(v___x_3127_, v_exp_3113_);
lean_dec(v_exp_3113_);
v___x_3129_ = lean_uint32_to_nat(v_c_3115_);
v___x_3130_ = lean_nat_add(v___x_3128_, v___x_3129_);
lean_dec(v___x_3129_);
lean_dec(v___x_3128_);
v___x_3131_ = lean_unsigned_to_nat(48u);
v___x_3132_ = lean_nat_sub(v___x_3130_, v___x_3131_);
lean_dec(v___x_3130_);
v_i_3109_ = v___x_3126_;
v_exp_3113_ = v___x_3132_;
goto _start;
}
}
v___jp_3116_:
{
uint32_t v___x_3117_; uint8_t v___x_3118_; 
v___x_3117_ = 95;
v___x_3118_ = lean_uint32_dec_eq(v_c_3115_, v___x_3117_);
if (v___x_3118_ == 0)
{
lean_object* v___x_3119_; 
lean_dec(v_exp_3113_);
lean_dec(v_val_3110_);
lean_dec(v_i_3109_);
v___x_3119_ = lean_box(0);
return v___x_3119_;
}
else
{
lean_object* v___x_3120_; 
v___x_3120_ = lean_string_utf8_next(v_s_3108_, v_i_3109_);
lean_dec(v_i_3109_);
v_i_3109_ = v___x_3120_;
goto _start;
}
}
}
else
{
lean_dec(v_i_3109_);
if (v_sign_3112_ == 0)
{
uint8_t v___x_3134_; 
v___x_3134_ = lean_nat_dec_le(v_e_3111_, v_exp_3113_);
if (v___x_3134_ == 0)
{
lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; 
v___x_3135_ = lean_nat_sub(v_e_3111_, v_exp_3113_);
lean_dec(v_exp_3113_);
v___x_3136_ = lean_box(v___x_3114_);
v___x_3137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
lean_ctor_set(v___x_3137_, 1, v___x_3135_);
v___x_3138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3138_, 0, v_val_3110_);
lean_ctor_set(v___x_3138_, 1, v___x_3137_);
v___x_3139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3139_, 0, v___x_3138_);
return v___x_3139_;
}
else
{
lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; 
v___x_3140_ = lean_nat_sub(v_exp_3113_, v_e_3111_);
lean_dec(v_exp_3113_);
v___x_3141_ = lean_box(v_sign_3112_);
v___x_3142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3142_, 0, v___x_3141_);
lean_ctor_set(v___x_3142_, 1, v___x_3140_);
v___x_3143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3143_, 0, v_val_3110_);
lean_ctor_set(v___x_3143_, 1, v___x_3142_);
v___x_3144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3144_, 0, v___x_3143_);
return v___x_3144_;
}
}
else
{
lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; 
v___x_3145_ = lean_nat_add(v_exp_3113_, v_e_3111_);
lean_dec(v_exp_3113_);
v___x_3146_ = lean_box(v_sign_3112_);
v___x_3147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3147_, 0, v___x_3146_);
lean_ctor_set(v___x_3147_, 1, v___x_3145_);
v___x_3148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3148_, 0, v_val_3110_);
lean_ctor_set(v___x_3148_, 1, v___x_3147_);
v___x_3149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3149_, 0, v___x_3148_);
return v___x_3149_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp___boxed(lean_object* v_s_3150_, lean_object* v_i_3151_, lean_object* v_val_3152_, lean_object* v_e_3153_, lean_object* v_sign_3154_, lean_object* v_exp_3155_){
_start:
{
uint8_t v_sign_boxed_3156_; lean_object* v_res_3157_; 
v_sign_boxed_3156_ = lean_unbox(v_sign_3154_);
v_res_3157_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3150_, v_i_3151_, v_val_3152_, v_e_3153_, v_sign_boxed_3156_, v_exp_3155_);
lean_dec(v_e_3153_);
lean_dec_ref(v_s_3150_);
return v_res_3157_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(lean_object* v_s_3158_, lean_object* v_i_3159_, lean_object* v_val_3160_, lean_object* v_e_3161_){
_start:
{
uint8_t v___x_3162_; 
v___x_3162_ = lean_string_utf8_at_end(v_s_3158_, v_i_3159_);
if (v___x_3162_ == 0)
{
uint32_t v_c_3163_; uint32_t v___x_3164_; uint8_t v___x_3165_; 
v_c_3163_ = lean_string_utf8_get(v_s_3158_, v_i_3159_);
v___x_3164_ = 45;
v___x_3165_ = lean_uint32_dec_eq(v_c_3163_, v___x_3164_);
if (v___x_3165_ == 0)
{
uint32_t v___x_3166_; uint8_t v___x_3167_; 
v___x_3166_ = 43;
v___x_3167_ = lean_uint32_dec_eq(v_c_3163_, v___x_3166_);
if (v___x_3167_ == 0)
{
lean_object* v___x_3168_; lean_object* v___x_3169_; 
v___x_3168_ = lean_unsigned_to_nat(0u);
v___x_3169_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3158_, v_i_3159_, v_val_3160_, v_e_3161_, v___x_3167_, v___x_3168_);
return v___x_3169_;
}
else
{
lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; 
v___x_3170_ = lean_string_utf8_next(v_s_3158_, v_i_3159_);
lean_dec(v_i_3159_);
v___x_3171_ = lean_unsigned_to_nat(0u);
v___x_3172_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3158_, v___x_3170_, v_val_3160_, v_e_3161_, v___x_3165_, v___x_3171_);
return v___x_3172_;
}
}
else
{
lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; 
v___x_3173_ = lean_string_utf8_next(v_s_3158_, v_i_3159_);
lean_dec(v_i_3159_);
v___x_3174_ = lean_unsigned_to_nat(0u);
v___x_3175_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3158_, v___x_3173_, v_val_3160_, v_e_3161_, v___x_3165_, v___x_3174_);
return v___x_3175_;
}
}
else
{
lean_object* v___x_3176_; 
lean_dec(v_val_3160_);
lean_dec(v_i_3159_);
v___x_3176_ = lean_box(0);
return v___x_3176_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp___boxed(lean_object* v_s_3177_, lean_object* v_i_3178_, lean_object* v_val_3179_, lean_object* v_e_3180_){
_start:
{
lean_object* v_res_3181_; 
v_res_3181_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3177_, v_i_3178_, v_val_3179_, v_e_3180_);
lean_dec(v_e_3180_);
lean_dec_ref(v_s_3177_);
return v_res_3181_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(lean_object* v_s_3182_, lean_object* v_i_3183_, lean_object* v_val_3184_, lean_object* v_e_3185_){
_start:
{
uint8_t v___x_3189_; 
v___x_3189_ = lean_string_utf8_at_end(v_s_3182_, v_i_3183_);
if (v___x_3189_ == 0)
{
uint32_t v_c_3190_; uint32_t v___x_3201_; uint8_t v___x_3202_; 
v_c_3190_ = lean_string_utf8_get(v_s_3182_, v_i_3183_);
v___x_3201_ = 48;
v___x_3202_ = lean_uint32_dec_le(v___x_3201_, v_c_3190_);
if (v___x_3202_ == 0)
{
goto v___jp_3191_;
}
else
{
uint32_t v___x_3203_; uint8_t v___x_3204_; 
v___x_3203_ = 57;
v___x_3204_ = lean_uint32_dec_le(v_c_3190_, v___x_3203_);
if (v___x_3204_ == 0)
{
goto v___jp_3191_;
}
else
{
lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; 
v___x_3205_ = lean_string_utf8_next(v_s_3182_, v_i_3183_);
lean_dec(v_i_3183_);
v___x_3206_ = lean_unsigned_to_nat(10u);
v___x_3207_ = lean_nat_mul(v___x_3206_, v_val_3184_);
lean_dec(v_val_3184_);
v___x_3208_ = lean_uint32_to_nat(v_c_3190_);
v___x_3209_ = lean_nat_add(v___x_3207_, v___x_3208_);
lean_dec(v___x_3208_);
lean_dec(v___x_3207_);
v___x_3210_ = lean_unsigned_to_nat(48u);
v___x_3211_ = lean_nat_sub(v___x_3209_, v___x_3210_);
lean_dec(v___x_3209_);
v___x_3212_ = lean_unsigned_to_nat(1u);
v___x_3213_ = lean_nat_add(v_e_3185_, v___x_3212_);
lean_dec(v_e_3185_);
v_i_3183_ = v___x_3205_;
v_val_3184_ = v___x_3211_;
v_e_3185_ = v___x_3213_;
goto _start;
}
}
v___jp_3191_:
{
uint32_t v___x_3192_; uint8_t v___x_3193_; 
v___x_3192_ = 95;
v___x_3193_ = lean_uint32_dec_eq(v_c_3190_, v___x_3192_);
if (v___x_3193_ == 0)
{
uint32_t v___x_3194_; uint8_t v___x_3195_; 
v___x_3194_ = 101;
v___x_3195_ = lean_uint32_dec_eq(v_c_3190_, v___x_3194_);
if (v___x_3195_ == 0)
{
uint32_t v___x_3196_; uint8_t v___x_3197_; 
v___x_3196_ = 69;
v___x_3197_ = lean_uint32_dec_eq(v_c_3190_, v___x_3196_);
if (v___x_3197_ == 0)
{
lean_object* v___x_3198_; 
lean_dec(v_e_3185_);
lean_dec(v_val_3184_);
lean_dec(v_i_3183_);
v___x_3198_ = lean_box(0);
return v___x_3198_;
}
else
{
goto v___jp_3186_;
}
}
else
{
goto v___jp_3186_;
}
}
else
{
lean_object* v___x_3199_; 
v___x_3199_ = lean_string_utf8_next(v_s_3182_, v_i_3183_);
lean_dec(v_i_3183_);
v_i_3183_ = v___x_3199_;
goto _start;
}
}
}
else
{
lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; 
lean_dec(v_i_3183_);
v___x_3215_ = lean_box(v___x_3189_);
v___x_3216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3216_, 0, v___x_3215_);
lean_ctor_set(v___x_3216_, 1, v_e_3185_);
v___x_3217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3217_, 0, v_val_3184_);
lean_ctor_set(v___x_3217_, 1, v___x_3216_);
v___x_3218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3217_);
return v___x_3218_;
}
v___jp_3186_:
{
lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3187_ = lean_string_utf8_next(v_s_3182_, v_i_3183_);
lean_dec(v_i_3183_);
v___x_3188_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3182_, v___x_3187_, v_val_3184_, v_e_3185_);
lean_dec(v_e_3185_);
return v___x_3188_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot___boxed(lean_object* v_s_3219_, lean_object* v_i_3220_, lean_object* v_val_3221_, lean_object* v_e_3222_){
_start:
{
lean_object* v_res_3223_; 
v_res_3223_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(v_s_3219_, v_i_3220_, v_val_3221_, v_e_3222_);
lean_dec_ref(v_s_3219_);
return v_res_3223_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(lean_object* v_s_3224_, lean_object* v_i_3225_, lean_object* v_val_3226_){
_start:
{
uint8_t v___x_3231_; 
v___x_3231_ = lean_string_utf8_at_end(v_s_3224_, v_i_3225_);
if (v___x_3231_ == 0)
{
uint32_t v_c_3232_; uint32_t v___x_3248_; uint8_t v___x_3249_; 
v_c_3232_ = lean_string_utf8_get(v_s_3224_, v_i_3225_);
v___x_3248_ = 48;
v___x_3249_ = lean_uint32_dec_le(v___x_3248_, v_c_3232_);
if (v___x_3249_ == 0)
{
goto v___jp_3233_;
}
else
{
uint32_t v___x_3250_; uint8_t v___x_3251_; 
v___x_3250_ = 57;
v___x_3251_ = lean_uint32_dec_le(v_c_3232_, v___x_3250_);
if (v___x_3251_ == 0)
{
goto v___jp_3233_;
}
else
{
lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; 
v___x_3252_ = lean_string_utf8_next(v_s_3224_, v_i_3225_);
lean_dec(v_i_3225_);
v___x_3253_ = lean_unsigned_to_nat(10u);
v___x_3254_ = lean_nat_mul(v___x_3253_, v_val_3226_);
lean_dec(v_val_3226_);
v___x_3255_ = lean_uint32_to_nat(v_c_3232_);
v___x_3256_ = lean_nat_add(v___x_3254_, v___x_3255_);
lean_dec(v___x_3255_);
lean_dec(v___x_3254_);
v___x_3257_ = lean_unsigned_to_nat(48u);
v___x_3258_ = lean_nat_sub(v___x_3256_, v___x_3257_);
lean_dec(v___x_3256_);
v_i_3225_ = v___x_3252_;
v_val_3226_ = v___x_3258_;
goto _start;
}
}
v___jp_3233_:
{
uint32_t v___x_3234_; uint8_t v___x_3235_; 
v___x_3234_ = 95;
v___x_3235_ = lean_uint32_dec_eq(v_c_3232_, v___x_3234_);
if (v___x_3235_ == 0)
{
uint32_t v___x_3236_; uint8_t v___x_3237_; 
v___x_3236_ = 46;
v___x_3237_ = lean_uint32_dec_eq(v_c_3232_, v___x_3236_);
if (v___x_3237_ == 0)
{
uint32_t v___x_3238_; uint8_t v___x_3239_; 
v___x_3238_ = 101;
v___x_3239_ = lean_uint32_dec_eq(v_c_3232_, v___x_3238_);
if (v___x_3239_ == 0)
{
uint32_t v___x_3240_; uint8_t v___x_3241_; 
v___x_3240_ = 69;
v___x_3241_ = lean_uint32_dec_eq(v_c_3232_, v___x_3240_);
if (v___x_3241_ == 0)
{
lean_object* v___x_3242_; 
lean_dec(v_val_3226_);
lean_dec(v_i_3225_);
v___x_3242_ = lean_box(0);
return v___x_3242_;
}
else
{
goto v___jp_3227_;
}
}
else
{
goto v___jp_3227_;
}
}
else
{
lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; 
v___x_3243_ = lean_string_utf8_next(v_s_3224_, v_i_3225_);
lean_dec(v_i_3225_);
v___x_3244_ = lean_unsigned_to_nat(0u);
v___x_3245_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(v_s_3224_, v___x_3243_, v_val_3226_, v___x_3244_);
return v___x_3245_;
}
}
else
{
lean_object* v___x_3246_; 
v___x_3246_ = lean_string_utf8_next(v_s_3224_, v_i_3225_);
lean_dec(v_i_3225_);
v_i_3225_ = v___x_3246_;
goto _start;
}
}
}
else
{
lean_object* v___x_3260_; 
lean_dec(v_val_3226_);
lean_dec(v_i_3225_);
v___x_3260_ = lean_box(0);
return v___x_3260_;
}
v___jp_3227_:
{
lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; 
v___x_3228_ = lean_string_utf8_next(v_s_3224_, v_i_3225_);
lean_dec(v_i_3225_);
v___x_3229_ = lean_unsigned_to_nat(0u);
v___x_3230_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3224_, v___x_3228_, v_val_3226_, v___x_3229_);
return v___x_3230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode___boxed(lean_object* v_s_3261_, lean_object* v_i_3262_, lean_object* v_val_3263_){
_start:
{
lean_object* v_res_3264_; 
v_res_3264_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(v_s_3261_, v_i_3262_, v_val_3263_);
lean_dec_ref(v_s_3261_);
return v_res_3264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f(lean_object* v_s_3265_){
_start:
{
lean_object* v_len_3266_; lean_object* v___x_3267_; uint8_t v___x_3268_; 
v_len_3266_ = lean_string_length(v_s_3265_);
v___x_3267_ = lean_unsigned_to_nat(0u);
v___x_3268_ = lean_nat_dec_eq(v_len_3266_, v___x_3267_);
lean_dec(v_len_3266_);
if (v___x_3268_ == 0)
{
uint32_t v_c_3269_; uint32_t v___x_3270_; uint8_t v___x_3271_; 
v_c_3269_ = lean_string_utf8_get(v_s_3265_, v___x_3267_);
v___x_3270_ = 48;
v___x_3271_ = lean_uint32_dec_le(v___x_3270_, v_c_3269_);
if (v___x_3271_ == 0)
{
lean_object* v___x_3272_; 
v___x_3272_ = lean_box(0);
return v___x_3272_;
}
else
{
uint32_t v___x_3273_; uint8_t v___x_3274_; 
v___x_3273_ = 57;
v___x_3274_ = lean_uint32_dec_le(v_c_3269_, v___x_3273_);
if (v___x_3274_ == 0)
{
lean_object* v___x_3275_; 
v___x_3275_ = lean_box(0);
return v___x_3275_;
}
else
{
lean_object* v___x_3276_; 
v___x_3276_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(v_s_3265_, v___x_3267_, v___x_3267_);
return v___x_3276_;
}
}
}
else
{
lean_object* v___x_3277_; 
v___x_3277_ = lean_box(0);
return v___x_3277_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f___boxed(lean_object* v_s_3278_){
_start:
{
lean_object* v_res_3279_; 
v_res_3279_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v_s_3278_);
lean_dec_ref(v_s_3278_);
return v_res_3279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f(lean_object* v_stx_3280_){
_start:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; 
v___x_3281_ = ((lean_object*)(l_Lean_Syntax_mkScientificLit___closed__1));
v___x_3282_ = l_Lean_Syntax_isLit_x3f(v___x_3281_, v_stx_3280_);
if (lean_obj_tag(v___x_3282_) == 1)
{
lean_object* v_val_3283_; lean_object* v___x_3284_; 
v_val_3283_ = lean_ctor_get(v___x_3282_, 0);
lean_inc(v_val_3283_);
lean_dec_ref_known(v___x_3282_, 1);
v___x_3284_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v_val_3283_);
lean_dec(v_val_3283_);
return v___x_3284_;
}
else
{
lean_object* v___x_3285_; 
lean_dec(v___x_3282_);
v___x_3285_ = lean_box(0);
return v___x_3285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f___boxed(lean_object* v_stx_3286_){
_start:
{
lean_object* v_res_3287_; 
v_res_3287_ = l_Lean_Syntax_isScientificLit_x3f(v_stx_3286_);
lean_dec(v_stx_3286_);
return v_res_3287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isIdOrAtom_x3f(lean_object* v_x_3288_){
_start:
{
switch(lean_obj_tag(v_x_3288_))
{
case 2:
{
lean_object* v_val_3289_; lean_object* v___x_3290_; 
v_val_3289_ = lean_ctor_get(v_x_3288_, 1);
lean_inc_ref(v_val_3289_);
lean_dec_ref_known(v_x_3288_, 2);
v___x_3290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3290_, 0, v_val_3289_);
return v___x_3290_;
}
case 3:
{
lean_object* v_rawVal_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; 
v_rawVal_3291_ = lean_ctor_get(v_x_3288_, 1);
lean_inc_ref(v_rawVal_3291_);
lean_dec_ref_known(v_x_3288_, 4);
v___x_3292_ = lean_substring_tostring(v_rawVal_3291_);
v___x_3293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3293_, 0, v___x_3292_);
return v___x_3293_;
}
default: 
{
lean_object* v___x_3294_; 
lean_dec(v_x_3288_);
v___x_3294_ = lean_box(0);
return v___x_3294_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat(lean_object* v_stx_3295_){
_start:
{
lean_object* v___x_3296_; 
v___x_3296_ = l_Lean_Syntax_isNatLit_x3f(v_stx_3295_);
if (lean_obj_tag(v___x_3296_) == 0)
{
lean_object* v___x_3297_; 
v___x_3297_ = lean_unsigned_to_nat(0u);
return v___x_3297_;
}
else
{
lean_object* v_val_3298_; 
v_val_3298_ = lean_ctor_get(v___x_3296_, 0);
lean_inc(v_val_3298_);
lean_dec_ref_known(v___x_3296_, 1);
return v_val_3298_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat___boxed(lean_object* v_stx_3299_){
_start:
{
lean_object* v_res_3300_; 
v_res_3300_ = l_Lean_Syntax_toNat(v_stx_3299_);
lean_dec(v_stx_3299_);
return v_res_3300_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_3301_; lean_object* v___x_3302_; 
v___x_3301_ = 9;
v___x_3302_ = lean_box_uint32(v___x_3301_);
return v___x_3302_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__2(void){
_start:
{
uint32_t v___x_3303_; lean_object* v___x_3304_; 
v___x_3303_ = 10;
v___x_3304_ = lean_box_uint32(v___x_3303_);
return v___x_3304_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__3(void){
_start:
{
uint32_t v___x_3305_; lean_object* v___x_3306_; 
v___x_3305_ = 13;
v___x_3306_ = lean_box_uint32(v___x_3305_);
return v___x_3306_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__4(void){
_start:
{
uint32_t v___x_3307_; lean_object* v___x_3308_; 
v___x_3307_ = 39;
v___x_3308_ = lean_box_uint32(v___x_3307_);
return v___x_3308_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__5(void){
_start:
{
uint32_t v___x_3309_; lean_object* v___x_3310_; 
v___x_3309_ = 34;
v___x_3310_ = lean_box_uint32(v___x_3309_);
return v___x_3310_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__6(void){
_start:
{
uint32_t v___x_3311_; lean_object* v___x_3312_; 
v___x_3311_ = 92;
v___x_3312_ = lean_box_uint32(v___x_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar(lean_object* v_s_3313_, lean_object* v_i_3314_){
_start:
{
uint32_t v_c_3315_; lean_object* v_i_3316_; uint32_t v___x_3317_; uint8_t v___x_3318_; 
v_c_3315_ = lean_string_utf8_get(v_s_3313_, v_i_3314_);
v_i_3316_ = lean_string_utf8_next(v_s_3313_, v_i_3314_);
v___x_3317_ = 92;
v___x_3318_ = lean_uint32_dec_eq(v_c_3315_, v___x_3317_);
if (v___x_3318_ == 0)
{
uint32_t v___x_3319_; uint8_t v___x_3320_; 
v___x_3319_ = 34;
v___x_3320_ = lean_uint32_dec_eq(v_c_3315_, v___x_3319_);
if (v___x_3320_ == 0)
{
uint32_t v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = 39;
v___x_3322_ = lean_uint32_dec_eq(v_c_3315_, v___x_3321_);
if (v___x_3322_ == 0)
{
uint32_t v___x_3323_; uint8_t v___x_3324_; 
v___x_3323_ = 114;
v___x_3324_ = lean_uint32_dec_eq(v_c_3315_, v___x_3323_);
if (v___x_3324_ == 0)
{
uint32_t v___x_3325_; uint8_t v___x_3326_; 
v___x_3325_ = 110;
v___x_3326_ = lean_uint32_dec_eq(v_c_3315_, v___x_3325_);
if (v___x_3326_ == 0)
{
uint32_t v___x_3327_; uint8_t v___x_3328_; 
v___x_3327_ = 116;
v___x_3328_ = lean_uint32_dec_eq(v_c_3315_, v___x_3327_);
if (v___x_3328_ == 0)
{
uint32_t v___x_3329_; uint8_t v___x_3330_; 
v___x_3329_ = 120;
v___x_3330_ = lean_uint32_dec_eq(v_c_3315_, v___x_3329_);
if (v___x_3330_ == 0)
{
uint32_t v___x_3331_; uint8_t v___x_3332_; 
v___x_3331_ = 117;
v___x_3332_ = lean_uint32_dec_eq(v_c_3315_, v___x_3331_);
if (v___x_3332_ == 0)
{
lean_object* v___x_3333_; 
lean_dec(v_i_3316_);
v___x_3333_ = lean_box(0);
return v___x_3333_;
}
else
{
lean_object* v___x_3334_; 
v___x_3334_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3313_, v_i_3316_);
lean_dec(v_i_3316_);
if (lean_obj_tag(v___x_3334_) == 0)
{
lean_object* v___x_3335_; 
v___x_3335_ = lean_box(0);
return v___x_3335_;
}
else
{
lean_object* v_val_3336_; lean_object* v_fst_3337_; lean_object* v_snd_3338_; lean_object* v___x_3339_; 
v_val_3336_ = lean_ctor_get(v___x_3334_, 0);
lean_inc(v_val_3336_);
lean_dec_ref_known(v___x_3334_, 1);
v_fst_3337_ = lean_ctor_get(v_val_3336_, 0);
lean_inc(v_fst_3337_);
v_snd_3338_ = lean_ctor_get(v_val_3336_, 1);
lean_inc(v_snd_3338_);
lean_dec(v_val_3336_);
v___x_3339_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3313_, v_snd_3338_);
lean_dec(v_snd_3338_);
if (lean_obj_tag(v___x_3339_) == 0)
{
lean_object* v___x_3340_; 
lean_dec(v_fst_3337_);
v___x_3340_ = lean_box(0);
return v___x_3340_;
}
else
{
lean_object* v_val_3341_; lean_object* v_fst_3342_; lean_object* v_snd_3343_; lean_object* v___x_3344_; 
v_val_3341_ = lean_ctor_get(v___x_3339_, 0);
lean_inc(v_val_3341_);
lean_dec_ref_known(v___x_3339_, 1);
v_fst_3342_ = lean_ctor_get(v_val_3341_, 0);
lean_inc(v_fst_3342_);
v_snd_3343_ = lean_ctor_get(v_val_3341_, 1);
lean_inc(v_snd_3343_);
lean_dec(v_val_3341_);
v___x_3344_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3313_, v_snd_3343_);
lean_dec(v_snd_3343_);
if (lean_obj_tag(v___x_3344_) == 0)
{
lean_object* v___x_3345_; 
lean_dec(v_fst_3342_);
lean_dec(v_fst_3337_);
v___x_3345_ = lean_box(0);
return v___x_3345_;
}
else
{
lean_object* v_val_3346_; lean_object* v_fst_3347_; lean_object* v_snd_3348_; lean_object* v___x_3349_; 
v_val_3346_ = lean_ctor_get(v___x_3344_, 0);
lean_inc(v_val_3346_);
lean_dec_ref_known(v___x_3344_, 1);
v_fst_3347_ = lean_ctor_get(v_val_3346_, 0);
lean_inc(v_fst_3347_);
v_snd_3348_ = lean_ctor_get(v_val_3346_, 1);
lean_inc(v_snd_3348_);
lean_dec(v_val_3346_);
v___x_3349_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3313_, v_snd_3348_);
lean_dec(v_snd_3348_);
if (lean_obj_tag(v___x_3349_) == 0)
{
lean_object* v___x_3350_; 
lean_dec(v_fst_3347_);
lean_dec(v_fst_3342_);
lean_dec(v_fst_3337_);
v___x_3350_ = lean_box(0);
return v___x_3350_;
}
else
{
lean_object* v_val_3351_; lean_object* v___x_3353_; uint8_t v_isShared_3354_; uint8_t v_isSharedCheck_3376_; 
v_val_3351_ = lean_ctor_get(v___x_3349_, 0);
v_isSharedCheck_3376_ = !lean_is_exclusive(v___x_3349_);
if (v_isSharedCheck_3376_ == 0)
{
v___x_3353_ = v___x_3349_;
v_isShared_3354_ = v_isSharedCheck_3376_;
goto v_resetjp_3352_;
}
else
{
lean_inc(v_val_3351_);
lean_dec(v___x_3349_);
v___x_3353_ = lean_box(0);
v_isShared_3354_ = v_isSharedCheck_3376_;
goto v_resetjp_3352_;
}
v_resetjp_3352_:
{
lean_object* v_fst_3355_; lean_object* v_snd_3356_; lean_object* v___x_3358_; uint8_t v_isShared_3359_; uint8_t v_isSharedCheck_3375_; 
v_fst_3355_ = lean_ctor_get(v_val_3351_, 0);
v_snd_3356_ = lean_ctor_get(v_val_3351_, 1);
v_isSharedCheck_3375_ = !lean_is_exclusive(v_val_3351_);
if (v_isSharedCheck_3375_ == 0)
{
v___x_3358_ = v_val_3351_;
v_isShared_3359_ = v_isSharedCheck_3375_;
goto v_resetjp_3357_;
}
else
{
lean_inc(v_snd_3356_);
lean_inc(v_fst_3355_);
lean_dec(v_val_3351_);
v___x_3358_ = lean_box(0);
v_isShared_3359_ = v_isSharedCheck_3375_;
goto v_resetjp_3357_;
}
v_resetjp_3357_:
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; uint32_t v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3370_; 
v___x_3360_ = lean_unsigned_to_nat(16u);
v___x_3361_ = lean_nat_mul(v___x_3360_, v_fst_3337_);
lean_dec(v_fst_3337_);
v___x_3362_ = lean_nat_add(v___x_3361_, v_fst_3342_);
lean_dec(v_fst_3342_);
lean_dec(v___x_3361_);
v___x_3363_ = lean_nat_mul(v___x_3360_, v___x_3362_);
lean_dec(v___x_3362_);
v___x_3364_ = lean_nat_add(v___x_3363_, v_fst_3347_);
lean_dec(v_fst_3347_);
lean_dec(v___x_3363_);
v___x_3365_ = lean_nat_mul(v___x_3360_, v___x_3364_);
lean_dec(v___x_3364_);
v___x_3366_ = lean_nat_add(v___x_3365_, v_fst_3355_);
lean_dec(v_fst_3355_);
lean_dec(v___x_3365_);
v___x_3367_ = l_Char_ofNat(v___x_3366_);
lean_dec(v___x_3366_);
v___x_3368_ = lean_box_uint32(v___x_3367_);
if (v_isShared_3359_ == 0)
{
lean_ctor_set(v___x_3358_, 0, v___x_3368_);
v___x_3370_ = v___x_3358_;
goto v_reusejp_3369_;
}
else
{
lean_object* v_reuseFailAlloc_3374_; 
v_reuseFailAlloc_3374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3374_, 0, v___x_3368_);
lean_ctor_set(v_reuseFailAlloc_3374_, 1, v_snd_3356_);
v___x_3370_ = v_reuseFailAlloc_3374_;
goto v_reusejp_3369_;
}
v_reusejp_3369_:
{
lean_object* v___x_3372_; 
if (v_isShared_3354_ == 0)
{
lean_ctor_set(v___x_3353_, 0, v___x_3370_);
v___x_3372_ = v___x_3353_;
goto v_reusejp_3371_;
}
else
{
lean_object* v_reuseFailAlloc_3373_; 
v_reuseFailAlloc_3373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3373_, 0, v___x_3370_);
v___x_3372_ = v_reuseFailAlloc_3373_;
goto v_reusejp_3371_;
}
v_reusejp_3371_:
{
return v___x_3372_;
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
lean_object* v___x_3377_; 
v___x_3377_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3313_, v_i_3316_);
lean_dec(v_i_3316_);
if (lean_obj_tag(v___x_3377_) == 0)
{
lean_object* v___x_3378_; 
v___x_3378_ = lean_box(0);
return v___x_3378_;
}
else
{
lean_object* v_val_3379_; lean_object* v_fst_3380_; lean_object* v_snd_3381_; lean_object* v___x_3382_; 
v_val_3379_ = lean_ctor_get(v___x_3377_, 0);
lean_inc(v_val_3379_);
lean_dec_ref_known(v___x_3377_, 1);
v_fst_3380_ = lean_ctor_get(v_val_3379_, 0);
lean_inc(v_fst_3380_);
v_snd_3381_ = lean_ctor_get(v_val_3379_, 1);
lean_inc(v_snd_3381_);
lean_dec(v_val_3379_);
v___x_3382_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3313_, v_snd_3381_);
lean_dec(v_snd_3381_);
if (lean_obj_tag(v___x_3382_) == 0)
{
lean_object* v___x_3383_; 
lean_dec(v_fst_3380_);
v___x_3383_ = lean_box(0);
return v___x_3383_;
}
else
{
lean_object* v_val_3384_; lean_object* v___x_3386_; uint8_t v_isShared_3387_; uint8_t v_isSharedCheck_3405_; 
v_val_3384_ = lean_ctor_get(v___x_3382_, 0);
v_isSharedCheck_3405_ = !lean_is_exclusive(v___x_3382_);
if (v_isSharedCheck_3405_ == 0)
{
v___x_3386_ = v___x_3382_;
v_isShared_3387_ = v_isSharedCheck_3405_;
goto v_resetjp_3385_;
}
else
{
lean_inc(v_val_3384_);
lean_dec(v___x_3382_);
v___x_3386_ = lean_box(0);
v_isShared_3387_ = v_isSharedCheck_3405_;
goto v_resetjp_3385_;
}
v_resetjp_3385_:
{
lean_object* v_fst_3388_; lean_object* v_snd_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3404_; 
v_fst_3388_ = lean_ctor_get(v_val_3384_, 0);
v_snd_3389_ = lean_ctor_get(v_val_3384_, 1);
v_isSharedCheck_3404_ = !lean_is_exclusive(v_val_3384_);
if (v_isSharedCheck_3404_ == 0)
{
v___x_3391_ = v_val_3384_;
v_isShared_3392_ = v_isSharedCheck_3404_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_snd_3389_);
lean_inc(v_fst_3388_);
lean_dec(v_val_3384_);
v___x_3391_ = lean_box(0);
v_isShared_3392_ = v_isSharedCheck_3404_;
goto v_resetjp_3390_;
}
v_resetjp_3390_:
{
lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; uint32_t v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3399_; 
v___x_3393_ = lean_unsigned_to_nat(16u);
v___x_3394_ = lean_nat_mul(v___x_3393_, v_fst_3380_);
lean_dec(v_fst_3380_);
v___x_3395_ = lean_nat_add(v___x_3394_, v_fst_3388_);
lean_dec(v_fst_3388_);
lean_dec(v___x_3394_);
v___x_3396_ = l_Char_ofNat(v___x_3395_);
lean_dec(v___x_3395_);
v___x_3397_ = lean_box_uint32(v___x_3396_);
if (v_isShared_3392_ == 0)
{
lean_ctor_set(v___x_3391_, 0, v___x_3397_);
v___x_3399_ = v___x_3391_;
goto v_reusejp_3398_;
}
else
{
lean_object* v_reuseFailAlloc_3403_; 
v_reuseFailAlloc_3403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3403_, 0, v___x_3397_);
lean_ctor_set(v_reuseFailAlloc_3403_, 1, v_snd_3389_);
v___x_3399_ = v_reuseFailAlloc_3403_;
goto v_reusejp_3398_;
}
v_reusejp_3398_:
{
lean_object* v___x_3401_; 
if (v_isShared_3387_ == 0)
{
lean_ctor_set(v___x_3386_, 0, v___x_3399_);
v___x_3401_ = v___x_3386_;
goto v_reusejp_3400_;
}
else
{
lean_object* v_reuseFailAlloc_3402_; 
v_reuseFailAlloc_3402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3402_, 0, v___x_3399_);
v___x_3401_ = v_reuseFailAlloc_3402_;
goto v_reusejp_3400_;
}
v_reusejp_3400_:
{
return v___x_3401_;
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
lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3406_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__1;
v___x_3407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3407_, 0, v___x_3406_);
lean_ctor_set(v___x_3407_, 1, v_i_3316_);
v___x_3408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3408_, 0, v___x_3407_);
return v___x_3408_;
}
}
else
{
lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; 
v___x_3409_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__2;
v___x_3410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3410_, 0, v___x_3409_);
lean_ctor_set(v___x_3410_, 1, v_i_3316_);
v___x_3411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3411_, 0, v___x_3410_);
return v___x_3411_;
}
}
else
{
lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; 
v___x_3412_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__3;
v___x_3413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3412_);
lean_ctor_set(v___x_3413_, 1, v_i_3316_);
v___x_3414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3414_, 0, v___x_3413_);
return v___x_3414_;
}
}
else
{
lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; 
v___x_3415_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__4;
v___x_3416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3416_, 0, v___x_3415_);
lean_ctor_set(v___x_3416_, 1, v_i_3316_);
v___x_3417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3417_, 0, v___x_3416_);
return v___x_3417_;
}
}
else
{
lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; 
v___x_3418_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__5;
v___x_3419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3418_);
lean_ctor_set(v___x_3419_, 1, v_i_3316_);
v___x_3420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3420_, 0, v___x_3419_);
return v___x_3420_;
}
}
else
{
lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; 
v___x_3421_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__6;
v___x_3422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3422_, 0, v___x_3421_);
lean_ctor_set(v___x_3422_, 1, v_i_3316_);
v___x_3423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3423_, 0, v___x_3422_);
return v___x_3423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed(lean_object* v_s_3424_, lean_object* v_i_3425_){
_start:
{
lean_object* v_res_3426_; 
v_res_3426_ = l_Lean_Syntax_decodeQuotedChar(v_s_3424_, v_i_3425_);
lean_dec(v_i_3425_);
lean_dec_ref(v_s_3424_);
return v_res_3426_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_decodeStringGap___lam__0(uint32_t v___y_3427_){
_start:
{
uint32_t v___x_3428_; uint8_t v___x_3429_; 
v___x_3428_ = 32;
v___x_3429_ = lean_uint32_dec_eq(v___y_3427_, v___x_3428_);
if (v___x_3429_ == 0)
{
uint32_t v___x_3430_; uint8_t v___x_3431_; 
v___x_3430_ = 9;
v___x_3431_ = lean_uint32_dec_eq(v___y_3427_, v___x_3430_);
if (v___x_3431_ == 0)
{
uint32_t v___x_3432_; uint8_t v___x_3433_; 
v___x_3432_ = 13;
v___x_3433_ = lean_uint32_dec_eq(v___y_3427_, v___x_3432_);
if (v___x_3433_ == 0)
{
uint32_t v___x_3434_; uint8_t v___x_3435_; 
v___x_3434_ = 10;
v___x_3435_ = lean_uint32_dec_eq(v___y_3427_, v___x_3434_);
return v___x_3435_;
}
else
{
return v___x_3433_;
}
}
else
{
return v___x_3431_;
}
}
else
{
return v___x_3429_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___lam__0___boxed(lean_object* v___y_3436_){
_start:
{
uint32_t v___y_270__boxed_3437_; uint8_t v_res_3438_; lean_object* v_r_3439_; 
v___y_270__boxed_3437_ = lean_unbox_uint32(v___y_3436_);
lean_dec(v___y_3436_);
v_res_3438_ = l_Lean_Syntax_decodeStringGap___lam__0(v___y_270__boxed_3437_);
v_r_3439_ = lean_box(v_res_3438_);
return v_r_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap(lean_object* v_s_3441_, lean_object* v_i_3442_){
_start:
{
lean_object* v___f_3443_; uint32_t v___x_3448_; uint32_t v___x_3449_; uint8_t v___x_3450_; 
v___f_3443_ = ((lean_object*)(l_Lean_Syntax_decodeStringGap___closed__0));
v___x_3448_ = lean_string_utf8_get(v_s_3441_, v_i_3442_);
v___x_3449_ = 32;
v___x_3450_ = lean_uint32_dec_eq(v___x_3448_, v___x_3449_);
if (v___x_3450_ == 0)
{
uint32_t v___x_3451_; uint8_t v___x_3452_; 
v___x_3451_ = 9;
v___x_3452_ = lean_uint32_dec_eq(v___x_3448_, v___x_3451_);
if (v___x_3452_ == 0)
{
uint32_t v___x_3453_; uint8_t v___x_3454_; 
v___x_3453_ = 13;
v___x_3454_ = lean_uint32_dec_eq(v___x_3448_, v___x_3453_);
if (v___x_3454_ == 0)
{
uint32_t v___x_3455_; uint8_t v___x_3456_; 
v___x_3455_ = 10;
v___x_3456_ = lean_uint32_dec_eq(v___x_3448_, v___x_3455_);
if (v___x_3456_ == 0)
{
lean_object* v___x_3457_; 
lean_dec_ref(v_s_3441_);
v___x_3457_ = lean_box(0);
return v___x_3457_;
}
else
{
goto v___jp_3444_;
}
}
else
{
goto v___jp_3444_;
}
}
else
{
goto v___jp_3444_;
}
}
else
{
goto v___jp_3444_;
}
v___jp_3444_:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; 
v___x_3445_ = lean_string_utf8_next(v_s_3441_, v_i_3442_);
v___x_3446_ = lean_string_nextwhile(v_s_3441_, v___f_3443_, v___x_3445_);
v___x_3447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3447_, 0, v___x_3446_);
return v___x_3447_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___boxed(lean_object* v_s_3458_, lean_object* v_i_3459_){
_start:
{
lean_object* v_res_3460_; 
v_res_3460_ = l_Lean_Syntax_decodeStringGap(v_s_3458_, v_i_3459_);
lean_dec(v_i_3459_);
return v_res_3460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLitAux(lean_object* v_s_3461_, lean_object* v_i_3462_, lean_object* v_acc_3463_){
_start:
{
uint32_t v_c_3464_; uint32_t v___x_3465_; uint8_t v___x_3466_; 
v_c_3464_ = lean_string_utf8_get(v_s_3461_, v_i_3462_);
v___x_3465_ = 34;
v___x_3466_ = lean_uint32_dec_eq(v_c_3464_, v___x_3465_);
if (v___x_3466_ == 0)
{
lean_object* v_i_3467_; uint8_t v___x_3468_; 
v_i_3467_ = lean_string_utf8_next(v_s_3461_, v_i_3462_);
lean_dec(v_i_3462_);
v___x_3468_ = lean_string_utf8_at_end(v_s_3461_, v_i_3467_);
if (v___x_3468_ == 0)
{
uint32_t v___x_3469_; uint8_t v___x_3470_; 
v___x_3469_ = 92;
v___x_3470_ = lean_uint32_dec_eq(v_c_3464_, v___x_3469_);
if (v___x_3470_ == 0)
{
lean_object* v___x_3471_; 
v___x_3471_ = lean_string_push(v_acc_3463_, v_c_3464_);
v_i_3462_ = v_i_3467_;
v_acc_3463_ = v___x_3471_;
goto _start;
}
else
{
lean_object* v___x_3473_; 
v___x_3473_ = l_Lean_Syntax_decodeQuotedChar(v_s_3461_, v_i_3467_);
if (lean_obj_tag(v___x_3473_) == 1)
{
lean_object* v_val_3474_; lean_object* v_fst_3475_; lean_object* v_snd_3476_; uint32_t v___x_3477_; lean_object* v___x_3478_; 
lean_dec(v_i_3467_);
v_val_3474_ = lean_ctor_get(v___x_3473_, 0);
lean_inc(v_val_3474_);
lean_dec_ref_known(v___x_3473_, 1);
v_fst_3475_ = lean_ctor_get(v_val_3474_, 0);
lean_inc(v_fst_3475_);
v_snd_3476_ = lean_ctor_get(v_val_3474_, 1);
lean_inc(v_snd_3476_);
lean_dec(v_val_3474_);
v___x_3477_ = lean_unbox_uint32(v_fst_3475_);
lean_dec(v_fst_3475_);
v___x_3478_ = lean_string_push(v_acc_3463_, v___x_3477_);
v_i_3462_ = v_snd_3476_;
v_acc_3463_ = v___x_3478_;
goto _start;
}
else
{
lean_object* v___x_3480_; 
lean_dec(v___x_3473_);
lean_inc_ref(v_s_3461_);
v___x_3480_ = l_Lean_Syntax_decodeStringGap(v_s_3461_, v_i_3467_);
lean_dec(v_i_3467_);
if (lean_obj_tag(v___x_3480_) == 1)
{
lean_object* v_val_3481_; 
v_val_3481_ = lean_ctor_get(v___x_3480_, 0);
lean_inc(v_val_3481_);
lean_dec_ref_known(v___x_3480_, 1);
v_i_3462_ = v_val_3481_;
goto _start;
}
else
{
lean_object* v___x_3483_; 
lean_dec(v___x_3480_);
lean_dec_ref(v_acc_3463_);
lean_dec_ref(v_s_3461_);
v___x_3483_ = lean_box(0);
return v___x_3483_;
}
}
}
}
else
{
lean_object* v___x_3484_; 
lean_dec(v_i_3467_);
lean_dec_ref(v_acc_3463_);
lean_dec_ref(v_s_3461_);
v___x_3484_ = lean_box(0);
return v___x_3484_;
}
}
else
{
lean_object* v___x_3485_; 
lean_dec(v_i_3462_);
lean_dec_ref(v_s_3461_);
v___x_3485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3485_, 0, v_acc_3463_);
return v___x_3485_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux(lean_object* v_s_3486_, lean_object* v_i_3487_, lean_object* v_num_3488_){
_start:
{
uint32_t v_c_3489_; lean_object* v_i_3490_; uint32_t v___x_3491_; uint8_t v___x_3492_; 
v_c_3489_ = lean_string_utf8_get(v_s_3486_, v_i_3487_);
v_i_3490_ = lean_string_utf8_next(v_s_3486_, v_i_3487_);
lean_dec(v_i_3487_);
v___x_3491_ = 35;
v___x_3492_ = lean_uint32_dec_eq(v_c_3489_, v___x_3491_);
if (v___x_3492_ == 0)
{
lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; 
v___x_3493_ = lean_string_utf8_byte_size(v_s_3486_);
v___x_3494_ = lean_unsigned_to_nat(1u);
v___x_3495_ = lean_nat_add(v_num_3488_, v___x_3494_);
lean_dec(v_num_3488_);
v___x_3496_ = lean_nat_sub(v___x_3493_, v___x_3495_);
lean_dec(v___x_3495_);
v___x_3497_ = lean_string_utf8_extract(v_s_3486_, v_i_3490_, v___x_3496_);
lean_dec(v___x_3496_);
lean_dec(v_i_3490_);
return v___x_3497_;
}
else
{
lean_object* v___x_3498_; lean_object* v___x_3499_; 
v___x_3498_ = lean_unsigned_to_nat(1u);
v___x_3499_ = lean_nat_add(v_num_3488_, v___x_3498_);
lean_dec(v_num_3488_);
v_i_3487_ = v_i_3490_;
v_num_3488_ = v___x_3499_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux___boxed(lean_object* v_s_3501_, lean_object* v_i_3502_, lean_object* v_num_3503_){
_start:
{
lean_object* v_res_3504_; 
v_res_3504_ = l_Lean_Syntax_decodeRawStrLitAux(v_s_3501_, v_i_3502_, v_num_3503_);
lean_dec_ref(v_s_3501_);
return v_res_3504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLit(lean_object* v_s_3505_){
_start:
{
lean_object* v___x_3506_; uint32_t v___x_3507_; uint32_t v___x_3508_; uint8_t v___x_3509_; 
v___x_3506_ = lean_unsigned_to_nat(0u);
v___x_3507_ = lean_string_utf8_get(v_s_3505_, v___x_3506_);
v___x_3508_ = 114;
v___x_3509_ = lean_uint32_dec_eq(v___x_3507_, v___x_3508_);
if (v___x_3509_ == 0)
{
lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; 
v___x_3510_ = lean_unsigned_to_nat(1u);
v___x_3511_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_3512_ = l_Lean_Syntax_decodeStrLitAux(v_s_3505_, v___x_3510_, v___x_3511_);
return v___x_3512_;
}
else
{
lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; 
v___x_3513_ = lean_unsigned_to_nat(1u);
v___x_3514_ = l_Lean_Syntax_decodeRawStrLitAux(v_s_3505_, v___x_3513_, v___x_3506_);
lean_dec_ref(v_s_3505_);
v___x_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3515_, 0, v___x_3514_);
return v___x_3515_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f(lean_object* v_stx_3516_){
_start:
{
lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3517_ = ((lean_object*)(l_Lean_Syntax_mkStrLit___closed__1));
v___x_3518_ = l_Lean_Syntax_isLit_x3f(v___x_3517_, v_stx_3516_);
if (lean_obj_tag(v___x_3518_) == 1)
{
lean_object* v_val_3519_; lean_object* v___x_3520_; 
v_val_3519_ = lean_ctor_get(v___x_3518_, 0);
lean_inc(v_val_3519_);
lean_dec_ref_known(v___x_3518_, 1);
v___x_3520_ = l_Lean_Syntax_decodeStrLit(v_val_3519_);
return v___x_3520_;
}
else
{
lean_object* v___x_3521_; 
lean_dec(v___x_3518_);
v___x_3521_ = lean_box(0);
return v___x_3521_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f___boxed(lean_object* v_stx_3522_){
_start:
{
lean_object* v_res_3523_; 
v_res_3523_ = l_Lean_Syntax_isStrLit_x3f(v_stx_3522_);
lean_dec(v_stx_3522_);
return v_res_3523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit(lean_object* v_s_3524_){
_start:
{
lean_object* v___x_3525_; uint32_t v_c_3526_; uint32_t v___x_3527_; uint8_t v___x_3528_; 
v___x_3525_ = lean_unsigned_to_nat(1u);
v_c_3526_ = lean_string_utf8_get(v_s_3524_, v___x_3525_);
v___x_3527_ = 92;
v___x_3528_ = lean_uint32_dec_eq(v_c_3526_, v___x_3527_);
if (v___x_3528_ == 0)
{
lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3529_ = lean_box_uint32(v_c_3526_);
v___x_3530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3530_, 0, v___x_3529_);
return v___x_3530_;
}
else
{
lean_object* v___x_3531_; lean_object* v___x_3532_; 
v___x_3531_ = lean_unsigned_to_nat(2u);
v___x_3532_ = l_Lean_Syntax_decodeQuotedChar(v_s_3524_, v___x_3531_);
if (lean_obj_tag(v___x_3532_) == 0)
{
lean_object* v___x_3533_; 
v___x_3533_ = lean_box(0);
return v___x_3533_;
}
else
{
lean_object* v_val_3534_; lean_object* v___x_3536_; uint8_t v_isShared_3537_; uint8_t v_isSharedCheck_3542_; 
v_val_3534_ = lean_ctor_get(v___x_3532_, 0);
v_isSharedCheck_3542_ = !lean_is_exclusive(v___x_3532_);
if (v_isSharedCheck_3542_ == 0)
{
v___x_3536_ = v___x_3532_;
v_isShared_3537_ = v_isSharedCheck_3542_;
goto v_resetjp_3535_;
}
else
{
lean_inc(v_val_3534_);
lean_dec(v___x_3532_);
v___x_3536_ = lean_box(0);
v_isShared_3537_ = v_isSharedCheck_3542_;
goto v_resetjp_3535_;
}
v_resetjp_3535_:
{
lean_object* v_fst_3538_; lean_object* v___x_3540_; 
v_fst_3538_ = lean_ctor_get(v_val_3534_, 0);
lean_inc(v_fst_3538_);
lean_dec(v_val_3534_);
if (v_isShared_3537_ == 0)
{
lean_ctor_set(v___x_3536_, 0, v_fst_3538_);
v___x_3540_ = v___x_3536_;
goto v_reusejp_3539_;
}
else
{
lean_object* v_reuseFailAlloc_3541_; 
v_reuseFailAlloc_3541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3541_, 0, v_fst_3538_);
v___x_3540_ = v_reuseFailAlloc_3541_;
goto v_reusejp_3539_;
}
v_reusejp_3539_:
{
return v___x_3540_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit___boxed(lean_object* v_s_3543_){
_start:
{
lean_object* v_res_3544_; 
v_res_3544_ = l_Lean_Syntax_decodeCharLit(v_s_3543_);
lean_dec_ref(v_s_3543_);
return v_res_3544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f(lean_object* v_stx_3545_){
_start:
{
lean_object* v___x_3546_; lean_object* v___x_3547_; 
v___x_3546_ = ((lean_object*)(l_Lean_Syntax_mkCharLit___closed__1));
v___x_3547_ = l_Lean_Syntax_isLit_x3f(v___x_3546_, v_stx_3545_);
if (lean_obj_tag(v___x_3547_) == 1)
{
lean_object* v_val_3548_; lean_object* v___x_3549_; 
v_val_3548_ = lean_ctor_get(v___x_3547_, 0);
lean_inc(v_val_3548_);
lean_dec_ref_known(v___x_3547_, 1);
v___x_3549_ = l_Lean_Syntax_decodeCharLit(v_val_3548_);
lean_dec(v_val_3548_);
return v___x_3549_;
}
else
{
lean_object* v___x_3550_; 
lean_dec(v___x_3547_);
v___x_3550_ = lean_box(0);
return v___x_3550_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f___boxed(lean_object* v_stx_3551_){
_start:
{
lean_object* v_res_3552_; 
v_res_3552_ = l_Lean_Syntax_isCharLit_x3f(v_stx_3551_);
lean_dec(v_stx_3551_);
return v_res_3552_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(uint32_t v___y_3553_){
_start:
{
uint32_t v___x_3575_; uint8_t v___x_3576_; 
v___x_3575_ = 65;
v___x_3576_ = lean_uint32_dec_le(v___x_3575_, v___y_3553_);
if (v___x_3576_ == 0)
{
goto v___jp_3570_;
}
else
{
uint32_t v___x_3577_; uint8_t v___x_3578_; 
v___x_3577_ = 90;
v___x_3578_ = lean_uint32_dec_le(v___y_3553_, v___x_3577_);
if (v___x_3578_ == 0)
{
goto v___jp_3570_;
}
else
{
return v___x_3578_;
}
}
v___jp_3554_:
{
uint32_t v___x_3555_; uint8_t v___x_3556_; 
v___x_3555_ = 95;
v___x_3556_ = lean_uint32_dec_eq(v___y_3553_, v___x_3555_);
if (v___x_3556_ == 0)
{
uint32_t v___x_3557_; uint8_t v___x_3558_; 
v___x_3557_ = 39;
v___x_3558_ = lean_uint32_dec_eq(v___y_3553_, v___x_3557_);
if (v___x_3558_ == 0)
{
uint32_t v___x_3559_; uint8_t v___x_3560_; 
v___x_3559_ = 33;
v___x_3560_ = lean_uint32_dec_eq(v___y_3553_, v___x_3559_);
if (v___x_3560_ == 0)
{
uint32_t v___x_3561_; uint8_t v___x_3562_; 
v___x_3561_ = 63;
v___x_3562_ = lean_uint32_dec_eq(v___y_3553_, v___x_3561_);
if (v___x_3562_ == 0)
{
uint8_t v___x_3563_; 
v___x_3563_ = l_Lean_isLetterLike(v___y_3553_);
if (v___x_3563_ == 0)
{
uint8_t v___x_3564_; 
v___x_3564_ = l_Lean_isSubScriptAlnum(v___y_3553_);
return v___x_3564_;
}
else
{
return v___x_3563_;
}
}
else
{
return v___x_3562_;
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
v___jp_3565_:
{
uint32_t v___x_3566_; uint8_t v___x_3567_; 
v___x_3566_ = 48;
v___x_3567_ = lean_uint32_dec_le(v___x_3566_, v___y_3553_);
if (v___x_3567_ == 0)
{
goto v___jp_3554_;
}
else
{
uint32_t v___x_3568_; uint8_t v___x_3569_; 
v___x_3568_ = 57;
v___x_3569_ = lean_uint32_dec_le(v___y_3553_, v___x_3568_);
if (v___x_3569_ == 0)
{
goto v___jp_3554_;
}
else
{
return v___x_3569_;
}
}
}
v___jp_3570_:
{
uint32_t v___x_3571_; uint8_t v___x_3572_; 
v___x_3571_ = 97;
v___x_3572_ = lean_uint32_dec_le(v___x_3571_, v___y_3553_);
if (v___x_3572_ == 0)
{
goto v___jp_3565_;
}
else
{
uint32_t v___x_3573_; uint8_t v___x_3574_; 
v___x_3573_ = 122;
v___x_3574_ = lean_uint32_dec_le(v___y_3553_, v___x_3573_);
if (v___x_3574_ == 0)
{
goto v___jp_3565_;
}
else
{
return v___x_3574_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0___boxed(lean_object* v___y_3579_){
_start:
{
uint32_t v___y_513__boxed_3580_; uint8_t v_res_3581_; lean_object* v_r_3582_; 
v___y_513__boxed_3580_ = lean_unbox_uint32(v___y_3579_);
lean_dec(v___y_3579_);
v_res_3581_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(v___y_513__boxed_3580_);
v_r_3582_ = lean_box(v_res_3581_);
return v_r_3582_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(uint32_t v___x_3583_, uint32_t v___x_3584_, uint32_t v___y_3585_){
_start:
{
uint8_t v___x_3586_; 
v___x_3586_ = lean_uint32_dec_le(v___x_3583_, v___y_3585_);
if (v___x_3586_ == 0)
{
return v___x_3586_;
}
else
{
uint8_t v___x_3587_; 
v___x_3587_ = lean_uint32_dec_le(v___y_3585_, v___x_3584_);
return v___x_3587_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed(lean_object* v___x_3588_, lean_object* v___x_3589_, lean_object* v___y_3590_){
_start:
{
uint32_t v___x_566__boxed_3591_; uint32_t v___x_567__boxed_3592_; uint32_t v___y_568__boxed_3593_; uint8_t v_res_3594_; lean_object* v_r_3595_; 
v___x_566__boxed_3591_ = lean_unbox_uint32(v___x_3588_);
lean_dec(v___x_3588_);
v___x_567__boxed_3592_ = lean_unbox_uint32(v___x_3589_);
lean_dec(v___x_3589_);
v___y_568__boxed_3593_ = lean_unbox_uint32(v___y_3590_);
lean_dec(v___y_3590_);
v_res_3594_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(v___x_566__boxed_3591_, v___x_567__boxed_3592_, v___y_568__boxed_3593_);
v_r_3595_ = lean_box(v_res_3594_);
return v_r_3595_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(uint8_t v___x_3596_, uint8_t v___x_3597_, uint32_t v_x_3598_){
_start:
{
uint32_t v___x_3599_; uint8_t v___x_3600_; 
v___x_3599_ = 187;
v___x_3600_ = lean_uint32_dec_eq(v_x_3598_, v___x_3599_);
if (v___x_3600_ == 0)
{
return v___x_3596_;
}
else
{
return v___x_3597_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed(lean_object* v___x_3601_, lean_object* v___x_3602_, lean_object* v_x_3603_){
_start:
{
uint8_t v___x_579__boxed_3604_; uint8_t v___x_580__boxed_3605_; uint32_t v_x_581__boxed_3606_; uint8_t v_res_3607_; lean_object* v_r_3608_; 
v___x_579__boxed_3604_ = lean_unbox(v___x_3601_);
v___x_580__boxed_3605_ = lean_unbox(v___x_3602_);
v_x_581__boxed_3606_ = lean_unbox_uint32(v_x_3603_);
lean_dec(v_x_3603_);
v_res_3607_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(v___x_579__boxed_3604_, v___x_580__boxed_3605_, v_x_581__boxed_3606_);
v_r_3608_ = lean_box(v_res_3607_);
return v_r_3608_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_3610_; lean_object* v___x_3611_; 
v___x_3610_ = 48;
v___x_3611_ = lean_box_uint32(v___x_3610_);
return v___x_3611_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2(void){
_start:
{
uint32_t v___x_3612_; lean_object* v___x_3613_; 
v___x_3612_ = 57;
v___x_3613_ = lean_box_uint32(v___x_3612_);
return v___x_3613_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1(void){
_start:
{
lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___f_3616_; 
v___x_3614_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1;
v___x_3615_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2;
v___f_3616_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3616_, 0, v___x_3614_);
lean_closure_set(v___f_3616_, 1, v___x_3615_);
return v___f_3616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(lean_object* v_ss_3617_, lean_object* v_acc_3618_){
_start:
{
lean_object* v_ss_3620_; lean_object* v_acc_3621_; uint8_t v___x_3630_; 
lean_inc_ref(v_ss_3617_);
v___x_3630_ = lean_substring_isempty(v_ss_3617_);
if (v___x_3630_ == 0)
{
uint32_t v_curr_3631_; uint32_t v___x_3632_; uint8_t v___x_3633_; 
lean_inc_ref(v_ss_3617_);
v_curr_3631_ = lean_substring_front(v_ss_3617_);
v___x_3632_ = 171;
v___x_3633_ = lean_uint32_dec_eq(v_curr_3631_, v___x_3632_);
if (v___x_3633_ == 0)
{
lean_object* v___f_3634_; uint32_t v___x_3670_; uint8_t v___x_3671_; 
v___f_3634_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__0));
v___x_3670_ = 65;
v___x_3671_ = lean_uint32_dec_le(v___x_3670_, v_curr_3631_);
if (v___x_3671_ == 0)
{
goto v___jp_3665_;
}
else
{
uint32_t v___x_3672_; uint8_t v___x_3673_; 
v___x_3672_ = 90;
v___x_3673_ = lean_uint32_dec_le(v_curr_3631_, v___x_3672_);
if (v___x_3673_ == 0)
{
goto v___jp_3665_;
}
else
{
goto v___jp_3635_;
}
}
v___jp_3635_:
{
lean_object* v_idPart_3636_; lean_object* v_startPos_3637_; lean_object* v_stopPos_3638_; lean_object* v_startPos_3639_; lean_object* v_stopPos_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; 
lean_inc_ref(v_ss_3617_);
v_idPart_3636_ = lean_substring_takewhile(v_ss_3617_, v___f_3634_);
v_startPos_3637_ = lean_ctor_get(v_idPart_3636_, 1);
v_stopPos_3638_ = lean_ctor_get(v_idPart_3636_, 2);
v_startPos_3639_ = lean_ctor_get(v_ss_3617_, 1);
v_stopPos_3640_ = lean_ctor_get(v_ss_3617_, 2);
v___x_3641_ = lean_nat_sub(v_stopPos_3638_, v_startPos_3637_);
v___x_3642_ = lean_nat_sub(v_stopPos_3640_, v_startPos_3639_);
v___x_3643_ = lean_substring_extract(v_ss_3617_, v___x_3641_, v___x_3642_);
v___x_3644_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3644_, 0, v_idPart_3636_);
lean_ctor_set(v___x_3644_, 1, v_acc_3618_);
v_ss_3620_ = v___x_3643_;
v_acc_3621_ = v___x_3644_;
goto v___jp_3619_;
}
v___jp_3645_:
{
uint32_t v___x_3646_; uint8_t v___x_3647_; 
v___x_3646_ = 95;
v___x_3647_ = lean_uint32_dec_eq(v_curr_3631_, v___x_3646_);
if (v___x_3647_ == 0)
{
uint8_t v___x_3648_; 
v___x_3648_ = l_Lean_isLetterLike(v_curr_3631_);
if (v___x_3648_ == 0)
{
uint32_t v___x_3649_; uint8_t v___x_3650_; 
v___x_3649_ = 48;
v___x_3650_ = lean_uint32_dec_le(v___x_3649_, v_curr_3631_);
if (v___x_3650_ == 0)
{
lean_object* v___x_3651_; 
lean_dec(v_acc_3618_);
lean_dec_ref(v_ss_3617_);
v___x_3651_ = lean_box(0);
return v___x_3651_;
}
else
{
uint32_t v___x_3652_; uint8_t v___x_3653_; 
v___x_3652_ = 57;
v___x_3653_ = lean_uint32_dec_le(v_curr_3631_, v___x_3652_);
if (v___x_3653_ == 0)
{
lean_object* v___x_3654_; 
lean_dec(v_acc_3618_);
lean_dec_ref(v_ss_3617_);
v___x_3654_ = lean_box(0);
return v___x_3654_;
}
else
{
lean_object* v___f_3655_; lean_object* v_idPart_3656_; lean_object* v_startPos_3657_; lean_object* v_stopPos_3658_; lean_object* v_startPos_3659_; lean_object* v_stopPos_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; 
v___f_3655_ = lean_obj_once(&l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1, &l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1_once, _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1);
lean_inc_ref(v_ss_3617_);
v_idPart_3656_ = lean_substring_takewhile(v_ss_3617_, v___f_3655_);
v_startPos_3657_ = lean_ctor_get(v_idPart_3656_, 1);
v_stopPos_3658_ = lean_ctor_get(v_idPart_3656_, 2);
v_startPos_3659_ = lean_ctor_get(v_ss_3617_, 1);
v_stopPos_3660_ = lean_ctor_get(v_ss_3617_, 2);
v___x_3661_ = lean_nat_sub(v_stopPos_3658_, v_startPos_3657_);
v___x_3662_ = lean_nat_sub(v_stopPos_3660_, v_startPos_3659_);
v___x_3663_ = lean_substring_extract(v_ss_3617_, v___x_3661_, v___x_3662_);
v___x_3664_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3664_, 0, v_idPart_3656_);
lean_ctor_set(v___x_3664_, 1, v_acc_3618_);
v_ss_3620_ = v___x_3663_;
v_acc_3621_ = v___x_3664_;
goto v___jp_3619_;
}
}
}
else
{
goto v___jp_3635_;
}
}
else
{
goto v___jp_3635_;
}
}
v___jp_3665_:
{
uint32_t v___x_3666_; uint8_t v___x_3667_; 
v___x_3666_ = 97;
v___x_3667_ = lean_uint32_dec_le(v___x_3666_, v_curr_3631_);
if (v___x_3667_ == 0)
{
goto v___jp_3645_;
}
else
{
uint32_t v___x_3668_; uint8_t v___x_3669_; 
v___x_3668_ = 122;
v___x_3669_ = lean_uint32_dec_le(v_curr_3631_, v___x_3668_);
if (v___x_3669_ == 0)
{
goto v___jp_3645_;
}
else
{
goto v___jp_3635_;
}
}
}
}
else
{
lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___f_3676_; lean_object* v_escapedPart_3677_; lean_object* v_str_3678_; lean_object* v_startPos_3679_; lean_object* v_stopPos_3680_; lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3700_; 
v___x_3674_ = lean_box(v___x_3633_);
v___x_3675_ = lean_box(v___x_3630_);
v___f_3676_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed), 3, 2);
lean_closure_set(v___f_3676_, 0, v___x_3674_);
lean_closure_set(v___f_3676_, 1, v___x_3675_);
lean_inc_ref(v_ss_3617_);
v_escapedPart_3677_ = lean_substring_takewhile(v_ss_3617_, v___f_3676_);
v_str_3678_ = lean_ctor_get(v_escapedPart_3677_, 0);
v_startPos_3679_ = lean_ctor_get(v_escapedPart_3677_, 1);
v_stopPos_3680_ = lean_ctor_get(v_escapedPart_3677_, 2);
v_isSharedCheck_3700_ = !lean_is_exclusive(v_escapedPart_3677_);
if (v_isSharedCheck_3700_ == 0)
{
v___x_3682_ = v_escapedPart_3677_;
v_isShared_3683_ = v_isSharedCheck_3700_;
goto v_resetjp_3681_;
}
else
{
lean_inc(v_stopPos_3680_);
lean_inc(v_startPos_3679_);
lean_inc(v_str_3678_);
lean_dec(v_escapedPart_3677_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3700_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v_startPos_3684_; lean_object* v_stopPos_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v_escapedPart_3689_; 
v_startPos_3684_ = lean_ctor_get(v_ss_3617_, 1);
v_stopPos_3685_ = lean_ctor_get(v_ss_3617_, 2);
v___x_3686_ = lean_string_utf8_next(v_str_3678_, v_stopPos_3680_);
lean_dec(v_stopPos_3680_);
lean_inc(v_stopPos_3685_);
v___x_3687_ = lean_string_pos_min(v_stopPos_3685_, v___x_3686_);
lean_inc(v___x_3687_);
lean_inc(v_startPos_3679_);
if (v_isShared_3683_ == 0)
{
lean_ctor_set(v___x_3682_, 2, v___x_3687_);
v_escapedPart_3689_ = v___x_3682_;
goto v_reusejp_3688_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v_str_3678_);
lean_ctor_set(v_reuseFailAlloc_3699_, 1, v_startPos_3679_);
lean_ctor_set(v_reuseFailAlloc_3699_, 2, v___x_3687_);
v_escapedPart_3689_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3688_;
}
v_reusejp_3688_:
{
lean_object* v___x_3690_; lean_object* v___x_3691_; uint32_t v___x_3692_; uint32_t v___x_3693_; uint8_t v___x_3694_; 
v___x_3690_ = lean_nat_sub(v___x_3687_, v_startPos_3679_);
lean_dec(v_startPos_3679_);
lean_dec(v___x_3687_);
lean_inc(v___x_3690_);
lean_inc_ref_n(v_escapedPart_3689_, 2);
v___x_3691_ = lean_substring_prev(v_escapedPart_3689_, v___x_3690_);
v___x_3692_ = lean_substring_get(v_escapedPart_3689_, v___x_3691_);
v___x_3693_ = 187;
v___x_3694_ = lean_uint32_dec_eq(v___x_3692_, v___x_3693_);
if (v___x_3694_ == 0)
{
lean_object* v___x_3695_; 
lean_dec(v___x_3690_);
lean_dec_ref(v_escapedPart_3689_);
lean_dec(v_acc_3618_);
lean_dec_ref(v_ss_3617_);
v___x_3695_ = lean_box(0);
return v___x_3695_;
}
else
{
lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; 
v___x_3696_ = lean_nat_sub(v_stopPos_3685_, v_startPos_3684_);
v___x_3697_ = lean_substring_extract(v_ss_3617_, v___x_3690_, v___x_3696_);
v___x_3698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3698_, 0, v_escapedPart_3689_);
lean_ctor_set(v___x_3698_, 1, v_acc_3618_);
v_ss_3620_ = v___x_3697_;
v_acc_3621_ = v___x_3698_;
goto v___jp_3619_;
}
}
}
}
}
else
{
lean_object* v___x_3701_; 
lean_dec(v_acc_3618_);
lean_dec_ref(v_ss_3617_);
v___x_3701_ = lean_box(0);
return v___x_3701_;
}
v___jp_3619_:
{
uint32_t v___x_3622_; uint32_t v___x_3623_; uint8_t v___x_3624_; 
lean_inc_ref(v_ss_3620_);
v___x_3622_ = lean_substring_front(v_ss_3620_);
v___x_3623_ = 46;
v___x_3624_ = lean_uint32_dec_eq(v___x_3622_, v___x_3623_);
if (v___x_3624_ == 0)
{
uint8_t v___x_3625_; 
v___x_3625_ = lean_substring_isempty(v_ss_3620_);
if (v___x_3625_ == 0)
{
lean_object* v___x_3626_; 
lean_dec(v_acc_3621_);
v___x_3626_ = lean_box(0);
return v___x_3626_;
}
else
{
return v_acc_3621_;
}
}
else
{
lean_object* v___x_3627_; lean_object* v___x_3628_; 
v___x_3627_ = lean_unsigned_to_nat(1u);
v___x_3628_ = lean_substring_drop(v_ss_3620_, v___x_3627_);
v_ss_3617_ = v___x_3628_;
v_acc_3618_ = v_acc_3621_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_splitNameLit(lean_object* v_ss_3702_){
_start:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; 
v___x_3703_ = lean_box(0);
v___x_3704_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(v_ss_3702_, v___x_3703_);
v___x_3705_ = l_List_reverse___redArg(v___x_3704_);
return v___x_3705_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3(void){
_start:
{
lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; 
v___x_3709_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__2));
v___x_3710_ = lean_unsigned_to_nat(10u);
v___x_3711_ = lean_unsigned_to_nat(1265u);
v___x_3712_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__1));
v___x_3713_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__0));
v___x_3714_ = l_mkPanicMessageWithDecl(v___x_3713_, v___x_3712_, v___x_3711_, v___x_3710_, v___x_3709_);
return v___x_3714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(lean_object* v_as_3715_, size_t v_i_3716_, size_t v_stop_3717_, lean_object* v_b_3718_){
_start:
{
uint8_t v___x_3719_; 
v___x_3719_ = lean_usize_dec_eq(v_i_3716_, v_stop_3717_);
if (v___x_3719_ == 0)
{
size_t v___x_3720_; size_t v___x_3721_; lean_object* v___x_3722_; lean_object* v_comp_3723_; uint32_t v___x_3724_; uint32_t v___x_3725_; uint8_t v___x_3726_; 
v___x_3720_ = ((size_t)1ULL);
v___x_3721_ = lean_usize_sub(v_i_3716_, v___x_3720_);
v___x_3722_ = lean_array_uget_borrowed(v_as_3715_, v___x_3721_);
lean_inc(v___x_3722_);
v_comp_3723_ = lean_substring_tostring(v___x_3722_);
lean_inc_ref(v_comp_3723_);
v___x_3724_ = lean_string_front(v_comp_3723_);
v___x_3725_ = 171;
v___x_3726_ = lean_uint32_dec_eq(v___x_3724_, v___x_3725_);
if (v___x_3726_ == 0)
{
uint32_t v___x_3727_; uint8_t v___x_3728_; 
v___x_3727_ = 48;
v___x_3728_ = lean_uint32_dec_le(v___x_3727_, v___x_3724_);
if (v___x_3728_ == 0)
{
lean_object* v___x_3729_; 
v___x_3729_ = l_Lean_Name_str___override(v_b_3718_, v_comp_3723_);
v_i_3716_ = v___x_3721_;
v_b_3718_ = v___x_3729_;
goto _start;
}
else
{
uint32_t v___x_3731_; uint8_t v___x_3732_; 
v___x_3731_ = 57;
v___x_3732_ = lean_uint32_dec_le(v___x_3724_, v___x_3731_);
if (v___x_3732_ == 0)
{
lean_object* v___x_3733_; 
v___x_3733_ = l_Lean_Name_str___override(v_b_3718_, v_comp_3723_);
v_i_3716_ = v___x_3721_;
v_b_3718_ = v___x_3733_;
goto _start;
}
else
{
lean_object* v___x_3735_; 
v___x_3735_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_comp_3723_);
lean_dec_ref(v_comp_3723_);
if (lean_obj_tag(v___x_3735_) == 1)
{
lean_object* v_val_3736_; lean_object* v___x_3737_; 
v_val_3736_ = lean_ctor_get(v___x_3735_, 0);
lean_inc(v_val_3736_);
lean_dec_ref_known(v___x_3735_, 1);
v___x_3737_ = l_Lean_Name_num___override(v_b_3718_, v_val_3736_);
v_i_3716_ = v___x_3721_;
v_b_3718_ = v___x_3737_;
goto _start;
}
else
{
lean_object* v___x_3739_; lean_object* v___x_3740_; 
lean_dec(v___x_3735_);
lean_dec(v_b_3718_);
v___x_3739_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___closed__3);
v___x_3740_ = l_panic___at___00__private_Init_Prelude_0__Lean_assembleParts_spec__0(v___x_3739_);
v_i_3716_ = v___x_3721_;
v_b_3718_ = v___x_3740_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; 
v___x_3742_ = lean_unsigned_to_nat(1u);
v___x_3743_ = lean_string_drop(v_comp_3723_, v___x_3742_);
v___x_3744_ = lean_string_dropright(v___x_3743_, v___x_3742_);
v___x_3745_ = l_Lean_Name_str___override(v_b_3718_, v___x_3744_);
v_i_3716_ = v___x_3721_;
v_b_3718_ = v___x_3745_;
goto _start;
}
}
else
{
return v_b_3718_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0___boxed(lean_object* v_as_3747_, lean_object* v_i_3748_, lean_object* v_stop_3749_, lean_object* v_b_3750_){
_start:
{
size_t v_i_boxed_3751_; size_t v_stop_boxed_3752_; lean_object* v_res_3753_; 
v_i_boxed_3751_ = lean_unbox_usize(v_i_3748_);
lean_dec(v_i_3748_);
v_stop_boxed_3752_ = lean_unbox_usize(v_stop_3749_);
lean_dec(v_stop_3749_);
v_res_3753_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(v_as_3747_, v_i_boxed_3751_, v_stop_boxed_3752_, v_b_3750_);
lean_dec_ref(v_as_3747_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toName(lean_object* v_s_3754_){
_start:
{
lean_object* v___x_3755_; lean_object* v___x_3756_; 
v___x_3755_ = lean_box(0);
v___x_3756_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(v_s_3754_, v___x_3755_);
if (lean_obj_tag(v___x_3756_) == 0)
{
lean_object* v___x_3757_; 
v___x_3757_ = lean_box(0);
return v___x_3757_;
}
else
{
lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; uint8_t v___x_3762_; 
v___x_3758_ = lean_box(0);
v___x_3759_ = lean_array_mk(v___x_3756_);
v___x_3760_ = lean_array_get_size(v___x_3759_);
v___x_3761_ = lean_unsigned_to_nat(0u);
v___x_3762_ = lean_nat_dec_lt(v___x_3761_, v___x_3760_);
if (v___x_3762_ == 0)
{
lean_dec_ref(v___x_3759_);
return v___x_3758_;
}
else
{
size_t v___x_3763_; size_t v___x_3764_; lean_object* v___x_3765_; 
v___x_3763_ = lean_usize_of_nat(v___x_3760_);
v___x_3764_ = ((size_t)0ULL);
v___x_3765_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__0(v___x_3759_, v___x_3763_, v___x_3764_, v___x_3758_);
lean_dec_ref(v___x_3759_);
return v___x_3765_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_toName(lean_object* v_s_3766_){
_start:
{
lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; 
v___x_3767_ = lean_unsigned_to_nat(0u);
v___x_3768_ = lean_string_utf8_byte_size(v_s_3766_);
v___x_3769_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3769_, 0, v_s_3766_);
lean_ctor_set(v___x_3769_, 1, v___x_3767_);
lean_ctor_set(v___x_3769_, 2, v___x_3768_);
v___x_3770_ = l_Substring_Raw_toName(v___x_3769_);
return v___x_3770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNameLit(lean_object* v_s_3771_){
_start:
{
lean_object* v___x_3772_; uint32_t v___x_3773_; uint32_t v___x_3774_; uint8_t v___x_3775_; 
v___x_3772_ = lean_unsigned_to_nat(0u);
v___x_3773_ = lean_string_utf8_get(v_s_3771_, v___x_3772_);
v___x_3774_ = 96;
v___x_3775_ = lean_uint32_dec_eq(v___x_3773_, v___x_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3776_; 
lean_dec_ref(v_s_3771_);
v___x_3776_ = lean_box(0);
return v___x_3776_;
}
else
{
lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; 
v___x_3777_ = lean_string_utf8_byte_size(v_s_3771_);
v___x_3778_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3778_, 0, v_s_3771_);
lean_ctor_set(v___x_3778_, 1, v___x_3772_);
lean_ctor_set(v___x_3778_, 2, v___x_3777_);
v___x_3779_ = lean_unsigned_to_nat(1u);
v___x_3780_ = lean_substring_drop(v___x_3778_, v___x_3779_);
v___x_3781_ = l_Substring_Raw_toName(v___x_3780_);
if (lean_obj_tag(v___x_3781_) == 0)
{
lean_object* v___x_3782_; 
v___x_3782_ = lean_box(0);
return v___x_3782_;
}
else
{
lean_object* v___x_3783_; 
v___x_3783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3783_, 0, v___x_3781_);
return v___x_3783_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f(lean_object* v_stx_3784_){
_start:
{
lean_object* v___x_3785_; lean_object* v___x_3786_; 
v___x_3785_ = ((lean_object*)(l_Lean_Syntax_mkNameLit___closed__1));
v___x_3786_ = l_Lean_Syntax_isLit_x3f(v___x_3785_, v_stx_3784_);
if (lean_obj_tag(v___x_3786_) == 1)
{
lean_object* v_val_3787_; lean_object* v___x_3788_; 
v_val_3787_ = lean_ctor_get(v___x_3786_, 0);
lean_inc(v_val_3787_);
lean_dec_ref_known(v___x_3786_, 1);
v___x_3788_ = l_Lean_Syntax_decodeNameLit(v_val_3787_);
return v___x_3788_;
}
else
{
lean_object* v___x_3789_; 
lean_dec(v___x_3786_);
v___x_3789_ = lean_box(0);
return v___x_3789_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f___boxed(lean_object* v_stx_3790_){
_start:
{
lean_object* v_res_3791_; 
v_res_3791_ = l_Lean_Syntax_isNameLit_x3f(v_stx_3790_);
lean_dec(v_stx_3790_);
return v_res_3791_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasArgs(lean_object* v_x_3792_){
_start:
{
if (lean_obj_tag(v_x_3792_) == 1)
{
lean_object* v_args_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; uint8_t v___x_3796_; 
v_args_3793_ = lean_ctor_get(v_x_3792_, 2);
v___x_3794_ = lean_unsigned_to_nat(0u);
v___x_3795_ = lean_array_get_size(v_args_3793_);
v___x_3796_ = lean_nat_dec_lt(v___x_3794_, v___x_3795_);
return v___x_3796_;
}
else
{
uint8_t v___x_3797_; 
v___x_3797_ = 0;
return v___x_3797_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasArgs___boxed(lean_object* v_x_3798_){
_start:
{
uint8_t v_res_3799_; lean_object* v_r_3800_; 
v_res_3799_ = l_Lean_Syntax_hasArgs(v_x_3798_);
lean_dec(v_x_3798_);
v_r_3800_ = lean_box(v_res_3799_);
return v_r_3800_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAtom(lean_object* v_x_3801_){
_start:
{
if (lean_obj_tag(v_x_3801_) == 2)
{
uint8_t v___x_3802_; 
v___x_3802_ = 1;
return v___x_3802_;
}
else
{
uint8_t v___x_3803_; 
v___x_3803_ = 0;
return v___x_3803_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAtom___boxed(lean_object* v_x_3804_){
_start:
{
uint8_t v_res_3805_; lean_object* v_r_3806_; 
v_res_3805_ = l_Lean_Syntax_isAtom(v_x_3804_);
lean_dec(v_x_3804_);
v_r_3806_ = lean_box(v_res_3805_);
return v_r_3806_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isToken(lean_object* v_token_3807_, lean_object* v_x_3808_){
_start:
{
if (lean_obj_tag(v_x_3808_) == 2)
{
lean_object* v_val_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; uint8_t v___x_3812_; 
v_val_3809_ = lean_ctor_get(v_x_3808_, 1);
lean_inc_ref(v_val_3809_);
lean_dec_ref_known(v_x_3808_, 2);
v___x_3810_ = lean_string_trim(v_val_3809_);
v___x_3811_ = lean_string_trim(v_token_3807_);
v___x_3812_ = lean_string_dec_eq(v___x_3810_, v___x_3811_);
lean_dec_ref(v___x_3811_);
lean_dec_ref(v___x_3810_);
return v___x_3812_;
}
else
{
uint8_t v___x_3813_; 
lean_dec(v_x_3808_);
lean_dec_ref(v_token_3807_);
v___x_3813_ = 0;
return v___x_3813_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isToken___boxed(lean_object* v_token_3814_, lean_object* v_x_3815_){
_start:
{
uint8_t v_res_3816_; lean_object* v_r_3817_; 
v_res_3816_ = l_Lean_Syntax_isToken(v_token_3814_, v_x_3815_);
v_r_3817_ = lean_box(v_res_3816_);
return v_r_3817_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isNone(lean_object* v_stx_3818_){
_start:
{
switch(lean_obj_tag(v_stx_3818_))
{
case 1:
{
lean_object* v_kind_3819_; lean_object* v_args_3820_; lean_object* v___x_3821_; uint8_t v___x_3822_; 
v_kind_3819_ = lean_ctor_get(v_stx_3818_, 1);
v_args_3820_ = lean_ctor_get(v_stx_3818_, 2);
v___x_3821_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_3822_ = lean_name_eq(v_kind_3819_, v___x_3821_);
if (v___x_3822_ == 0)
{
return v___x_3822_;
}
else
{
lean_object* v___x_3823_; lean_object* v___x_3824_; uint8_t v___x_3825_; 
v___x_3823_ = lean_array_get_size(v_args_3820_);
v___x_3824_ = lean_unsigned_to_nat(0u);
v___x_3825_ = lean_nat_dec_eq(v___x_3823_, v___x_3824_);
return v___x_3825_;
}
}
case 0:
{
uint8_t v___x_3826_; 
v___x_3826_ = 1;
return v___x_3826_;
}
default: 
{
uint8_t v___x_3827_; 
v___x_3827_ = 0;
return v___x_3827_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNone___boxed(lean_object* v_stx_3828_){
_start:
{
uint8_t v_res_3829_; lean_object* v_r_3830_; 
v_res_3829_ = l_Lean_Syntax_isNone(v_stx_3828_);
lean_dec(v_stx_3828_);
v_r_3830_ = lean_box(v_res_3829_);
return v_r_3830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f(lean_object* v_stx_3831_){
_start:
{
lean_object* v___x_3832_; 
v___x_3832_ = l_Lean_Syntax_getOptional_x3f(v_stx_3831_);
if (lean_obj_tag(v___x_3832_) == 0)
{
lean_object* v___x_3833_; 
v___x_3833_ = lean_box(0);
return v___x_3833_;
}
else
{
lean_object* v_val_3834_; lean_object* v___x_3836_; uint8_t v_isShared_3837_; uint8_t v_isSharedCheck_3842_; 
v_val_3834_ = lean_ctor_get(v___x_3832_, 0);
v_isSharedCheck_3842_ = !lean_is_exclusive(v___x_3832_);
if (v_isSharedCheck_3842_ == 0)
{
v___x_3836_ = v___x_3832_;
v_isShared_3837_ = v_isSharedCheck_3842_;
goto v_resetjp_3835_;
}
else
{
lean_inc(v_val_3834_);
lean_dec(v___x_3832_);
v___x_3836_ = lean_box(0);
v_isShared_3837_ = v_isSharedCheck_3842_;
goto v_resetjp_3835_;
}
v_resetjp_3835_:
{
lean_object* v___x_3838_; lean_object* v___x_3840_; 
v___x_3838_ = l_Lean_Syntax_getId(v_val_3834_);
lean_dec(v_val_3834_);
if (v_isShared_3837_ == 0)
{
lean_ctor_set(v___x_3836_, 0, v___x_3838_);
v___x_3840_ = v___x_3836_;
goto v_reusejp_3839_;
}
else
{
lean_object* v_reuseFailAlloc_3841_; 
v_reuseFailAlloc_3841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3841_, 0, v___x_3838_);
v___x_3840_ = v_reuseFailAlloc_3841_;
goto v_reusejp_3839_;
}
v_reusejp_3839_:
{
return v___x_3840_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f___boxed(lean_object* v_stx_3843_){
_start:
{
lean_object* v_res_3844_; 
v_res_3844_ = l_Lean_Syntax_getOptionalIdent_x3f(v_stx_3843_);
lean_dec(v_stx_3843_);
return v_res_3844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_findAux(lean_object* v_p_3845_, lean_object* v_x_3846_){
_start:
{
if (lean_obj_tag(v_x_3846_) == 1)
{
lean_object* v_args_3847_; lean_object* v___x_3848_; uint8_t v___x_3849_; 
v_args_3847_ = lean_ctor_get(v_x_3846_, 2);
lean_inc_ref(v_p_3845_);
lean_inc_ref(v_x_3846_);
v___x_3848_ = lean_apply_1(v_p_3845_, v_x_3846_);
v___x_3849_ = lean_unbox(v___x_3848_);
if (v___x_3849_ == 0)
{
lean_object* v___x_3850_; lean_object* v___x_3851_; size_t v_sz_3852_; size_t v___x_3853_; lean_object* v___x_3854_; lean_object* v_fst_3855_; 
lean_inc_ref(v_args_3847_);
lean_dec_ref_known(v_x_3846_, 3);
v___x_3850_ = lean_box(0);
v___x_3851_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v_sz_3852_ = lean_array_size(v_args_3847_);
v___x_3853_ = ((size_t)0ULL);
v___x_3854_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(v_p_3845_, v_args_3847_, v_sz_3852_, v___x_3853_, v___x_3851_);
lean_dec_ref(v_args_3847_);
v_fst_3855_ = lean_ctor_get(v___x_3854_, 0);
lean_inc(v_fst_3855_);
lean_dec_ref(v___x_3854_);
if (lean_obj_tag(v_fst_3855_) == 0)
{
return v___x_3850_;
}
else
{
lean_object* v_val_3856_; 
v_val_3856_ = lean_ctor_get(v_fst_3855_, 0);
lean_inc(v_val_3856_);
lean_dec_ref_known(v_fst_3855_, 1);
return v_val_3856_;
}
}
else
{
lean_object* v___x_3857_; 
lean_dec_ref(v_p_3845_);
v___x_3857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3857_, 0, v_x_3846_);
return v___x_3857_;
}
}
else
{
lean_object* v___x_3858_; uint8_t v___x_3859_; 
lean_inc(v_x_3846_);
v___x_3858_ = lean_apply_1(v_p_3845_, v_x_3846_);
v___x_3859_ = lean_unbox(v___x_3858_);
if (v___x_3859_ == 0)
{
lean_object* v___x_3860_; 
lean_dec(v_x_3846_);
v___x_3860_ = lean_box(0);
return v___x_3860_;
}
else
{
lean_object* v___x_3861_; 
v___x_3861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3861_, 0, v_x_3846_);
return v___x_3861_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(lean_object* v_p_3862_, lean_object* v_as_3863_, size_t v_sz_3864_, size_t v_i_3865_, lean_object* v_b_3866_){
_start:
{
uint8_t v___x_3867_; 
v___x_3867_ = lean_usize_dec_lt(v_i_3865_, v_sz_3864_);
if (v___x_3867_ == 0)
{
lean_dec_ref(v_p_3862_);
lean_inc_ref(v_b_3866_);
return v_b_3866_;
}
else
{
lean_object* v___x_3868_; lean_object* v_a_3869_; lean_object* v___x_3870_; 
v___x_3868_ = lean_box(0);
v_a_3869_ = lean_array_uget_borrowed(v_as_3863_, v_i_3865_);
lean_inc(v_a_3869_);
lean_inc_ref(v_p_3862_);
v___x_3870_ = l_Lean_Syntax_findAux(v_p_3862_, v_a_3869_);
if (lean_obj_tag(v___x_3870_) == 1)
{
lean_object* v___x_3871_; lean_object* v___x_3872_; 
lean_dec_ref(v_p_3862_);
v___x_3871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3871_, 0, v___x_3870_);
v___x_3872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3872_, 0, v___x_3871_);
lean_ctor_set(v___x_3872_, 1, v___x_3868_);
return v___x_3872_;
}
else
{
lean_object* v___x_3873_; size_t v___x_3874_; size_t v___x_3875_; 
lean_dec(v___x_3870_);
v___x_3873_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v___x_3874_ = ((size_t)1ULL);
v___x_3875_ = lean_usize_add(v_i_3865_, v___x_3874_);
v_i_3865_ = v___x_3875_;
v_b_3866_ = v___x_3873_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0___boxed(lean_object* v_p_3877_, lean_object* v_as_3878_, lean_object* v_sz_3879_, lean_object* v_i_3880_, lean_object* v_b_3881_){
_start:
{
size_t v_sz_boxed_3882_; size_t v_i_boxed_3883_; lean_object* v_res_3884_; 
v_sz_boxed_3882_ = lean_unbox_usize(v_sz_3879_);
lean_dec(v_sz_3879_);
v_i_boxed_3883_ = lean_unbox_usize(v_i_3880_);
lean_dec(v_i_3880_);
v_res_3884_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(v_p_3877_, v_as_3878_, v_sz_boxed_3882_, v_i_boxed_3883_, v_b_3881_);
lean_dec_ref(v_b_3881_);
lean_dec_ref(v_as_3878_);
return v_res_3884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_find_x3f(lean_object* v_stx_3885_, lean_object* v_p_3886_){
_start:
{
lean_object* v___x_3887_; 
v___x_3887_ = l_Lean_Syntax_findAux(v_p_3886_, v_stx_3885_);
return v___x_3887_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat(lean_object* v_s_3888_){
_start:
{
lean_object* v___x_3889_; 
v___x_3889_ = l_Lean_Syntax_isNatLit_x3f(v_s_3888_);
if (lean_obj_tag(v___x_3889_) == 0)
{
lean_object* v___x_3890_; 
v___x_3890_ = lean_unsigned_to_nat(0u);
return v___x_3890_;
}
else
{
lean_object* v_val_3891_; 
v_val_3891_ = lean_ctor_get(v___x_3889_, 0);
lean_inc(v_val_3891_);
lean_dec_ref_known(v___x_3889_, 1);
return v_val_3891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat___boxed(lean_object* v_s_3892_){
_start:
{
lean_object* v_res_3893_; 
v_res_3893_ = l_Lean_TSyntax_getNat(v_s_3892_);
lean_dec(v_s_3892_);
return v_res_3893_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(lean_object* v_stx_3897_){
_start:
{
lean_object* v___x_3898_; lean_object* v___x_3899_; 
v___x_3898_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1));
v___x_3899_ = l_Lean_Syntax_isLit_x3f(v___x_3898_, v_stx_3897_);
if (lean_obj_tag(v___x_3899_) == 1)
{
lean_object* v_val_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; 
v_val_3900_ = lean_ctor_get(v___x_3899_, 0);
lean_inc(v_val_3900_);
lean_dec_ref_known(v___x_3899_, 1);
v___x_3901_ = lean_unsigned_to_nat(0u);
v___x_3902_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_val_3900_, v___x_3901_, v___x_3901_);
lean_dec(v_val_3900_);
return v___x_3902_;
}
else
{
lean_object* v___x_3903_; 
lean_dec(v___x_3899_);
v___x_3903_ = lean_box(0);
return v___x_3903_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___boxed(lean_object* v_stx_3904_){
_start:
{
lean_object* v_res_3905_; 
v_res_3905_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(v_stx_3904_);
lean_dec(v_stx_3904_);
return v_res_3905_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal(lean_object* v_s_3906_){
_start:
{
lean_object* v___x_3907_; 
v___x_3907_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(v_s_3906_);
if (lean_obj_tag(v___x_3907_) == 0)
{
lean_object* v___x_3908_; 
v___x_3908_ = lean_unsigned_to_nat(0u);
return v___x_3908_;
}
else
{
lean_object* v_val_3909_; 
v_val_3909_ = lean_ctor_get(v___x_3907_, 0);
lean_inc(v_val_3909_);
lean_dec_ref_known(v___x_3907_, 1);
return v_val_3909_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal___boxed(lean_object* v_s_3910_){
_start:
{
lean_object* v_res_3911_; 
v_res_3911_ = l_Lean_TSyntax_getHexNumVal(v_s_3910_);
lean_dec(v_s_3910_);
return v_res_3911_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(lean_object* v_s_3912_, lean_object* v_p_3913_, lean_object* v_n_3914_){
_start:
{
uint8_t v___x_3915_; 
v___x_3915_ = lean_string_utf8_at_end(v_s_3912_, v_p_3913_);
if (v___x_3915_ == 0)
{
lean_object* v___x_3916_; uint32_t v___x_3917_; uint32_t v___x_3918_; uint8_t v___x_3919_; 
v___x_3916_ = lean_string_utf8_next(v_s_3912_, v_p_3913_);
v___x_3917_ = lean_string_utf8_get(v_s_3912_, v_p_3913_);
lean_dec(v_p_3913_);
v___x_3918_ = 95;
v___x_3919_ = lean_uint32_dec_eq(v___x_3917_, v___x_3918_);
if (v___x_3919_ == 0)
{
lean_object* v___x_3920_; lean_object* v___x_3921_; 
v___x_3920_ = lean_unsigned_to_nat(1u);
v___x_3921_ = lean_nat_add(v_n_3914_, v___x_3920_);
lean_dec(v_n_3914_);
v_p_3913_ = v___x_3916_;
v_n_3914_ = v___x_3921_;
goto _start;
}
else
{
v_p_3913_ = v___x_3916_;
goto _start;
}
}
else
{
lean_dec(v_p_3913_);
return v_n_3914_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go___boxed(lean_object* v_s_3924_, lean_object* v_p_3925_, lean_object* v_n_3926_){
_start:
{
lean_object* v_res_3927_; 
v_res_3927_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(v_s_3924_, v_p_3925_, v_n_3926_);
lean_dec_ref(v_s_3924_);
return v_res_3927_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize(lean_object* v_s_3928_){
_start:
{
lean_object* v___x_3929_; lean_object* v___x_3930_; 
v___x_3929_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1));
v___x_3930_ = l_Lean_Syntax_isLit_x3f(v___x_3929_, v_s_3928_);
if (lean_obj_tag(v___x_3930_) == 1)
{
lean_object* v_val_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; 
v_val_3931_ = lean_ctor_get(v___x_3930_, 0);
lean_inc(v_val_3931_);
lean_dec_ref_known(v___x_3930_, 1);
v___x_3932_ = lean_unsigned_to_nat(0u);
v___x_3933_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(v_val_3931_, v___x_3932_, v___x_3932_);
lean_dec(v_val_3931_);
return v___x_3933_;
}
else
{
lean_object* v___x_3934_; 
lean_dec(v___x_3930_);
v___x_3934_ = lean_unsigned_to_nat(0u);
return v___x_3934_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize___boxed(lean_object* v_s_3935_){
_start:
{
lean_object* v_res_3936_; 
v_res_3936_ = l_Lean_TSyntax_getHexNumSize(v_s_3935_);
lean_dec(v_s_3935_);
return v_res_3936_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId(lean_object* v_s_3937_){
_start:
{
lean_object* v___x_3938_; 
v___x_3938_ = l_Lean_Syntax_getId(v_s_3937_);
return v___x_3938_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId___boxed(lean_object* v_s_3939_){
_start:
{
lean_object* v_res_3940_; 
v_res_3940_ = l_Lean_TSyntax_getId(v_s_3939_);
lean_dec(v_s_3939_);
return v_res_3940_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific(lean_object* v_s_3948_){
_start:
{
lean_object* v___x_3949_; 
v___x_3949_ = l_Lean_Syntax_isScientificLit_x3f(v_s_3948_);
if (lean_obj_tag(v___x_3949_) == 0)
{
lean_object* v___x_3950_; 
v___x_3950_ = ((lean_object*)(l_Lean_TSyntax_getScientific___closed__1));
return v___x_3950_;
}
else
{
lean_object* v_val_3951_; 
v_val_3951_ = lean_ctor_get(v___x_3949_, 0);
lean_inc(v_val_3951_);
lean_dec_ref_known(v___x_3949_, 1);
return v_val_3951_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific___boxed(lean_object* v_s_3952_){
_start:
{
lean_object* v_res_3953_; 
v_res_3953_ = l_Lean_TSyntax_getScientific(v_s_3952_);
lean_dec(v_s_3952_);
return v_res_3953_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString(lean_object* v_s_3954_){
_start:
{
lean_object* v___x_3955_; 
v___x_3955_ = l_Lean_Syntax_isStrLit_x3f(v_s_3954_);
if (lean_obj_tag(v___x_3955_) == 0)
{
lean_object* v___x_3956_; 
v___x_3956_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_3956_;
}
else
{
lean_object* v_val_3957_; 
v_val_3957_ = lean_ctor_get(v___x_3955_, 0);
lean_inc(v_val_3957_);
lean_dec_ref_known(v___x_3955_, 1);
return v_val_3957_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString___boxed(lean_object* v_s_3958_){
_start:
{
lean_object* v_res_3959_; 
v_res_3959_ = l_Lean_TSyntax_getString(v_s_3958_);
lean_dec(v_s_3958_);
return v_res_3959_;
}
}
LEAN_EXPORT uint32_t l_Lean_TSyntax_getChar(lean_object* v_s_3960_){
_start:
{
lean_object* v___x_3961_; 
v___x_3961_ = l_Lean_Syntax_isCharLit_x3f(v_s_3960_);
if (lean_obj_tag(v___x_3961_) == 0)
{
uint32_t v___x_3962_; 
v___x_3962_ = 65;
return v___x_3962_;
}
else
{
lean_object* v_val_3963_; uint32_t v___x_3964_; 
v_val_3963_ = lean_ctor_get(v___x_3961_, 0);
lean_inc(v_val_3963_);
lean_dec_ref_known(v___x_3961_, 1);
v___x_3964_ = lean_unbox_uint32(v_val_3963_);
lean_dec(v_val_3963_);
return v___x_3964_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getChar___boxed(lean_object* v_s_3965_){
_start:
{
uint32_t v_res_3966_; lean_object* v_r_3967_; 
v_res_3966_ = l_Lean_TSyntax_getChar(v_s_3965_);
lean_dec(v_s_3965_);
v_r_3967_ = lean_box_uint32(v_res_3966_);
return v_r_3967_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName(lean_object* v_s_3968_){
_start:
{
lean_object* v___x_3969_; 
v___x_3969_ = l_Lean_Syntax_isNameLit_x3f(v_s_3968_);
if (lean_obj_tag(v___x_3969_) == 0)
{
lean_object* v___x_3970_; 
v___x_3970_ = lean_box(0);
return v___x_3970_;
}
else
{
lean_object* v_val_3971_; 
v_val_3971_ = lean_ctor_get(v___x_3969_, 0);
lean_inc(v_val_3971_);
lean_dec_ref_known(v___x_3969_, 1);
return v_val_3971_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName___boxed(lean_object* v_s_3972_){
_start:
{
lean_object* v_res_3973_; 
v_res_3973_ = l_Lean_TSyntax_getName(v_s_3972_);
lean_dec(v_s_3972_);
return v_res_3973_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo(lean_object* v_s_3974_){
_start:
{
lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; 
v___x_3975_ = lean_unsigned_to_nat(0u);
v___x_3976_ = l_Lean_Syntax_getArg(v_s_3974_, v___x_3975_);
v___x_3977_ = l_Lean_Syntax_getId(v___x_3976_);
lean_dec(v___x_3976_);
return v___x_3977_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo___boxed(lean_object* v_s_3978_){
_start:
{
lean_object* v_res_3979_; 
v_res_3979_ = l_Lean_TSyntax_getHygieneInfo(v_s_3978_);
lean_dec(v_s_3978_);
return v_res_3979_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(lean_object* v_sep_3980_, lean_object* v_a_3981_){
_start:
{
lean_object* v___x_3982_; 
v___x_3982_ = l_Lean_Syntax_SepArray_ofElems(v_sep_3980_, v_a_3981_);
return v___x_3982_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed(lean_object* v_sep_3983_, lean_object* v_a_3984_){
_start:
{
lean_object* v_res_3985_; 
v_res_3985_ = l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(v_sep_3983_, v_a_3984_);
lean_dec_ref(v_a_3984_);
return v_res_3985_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg(lean_object* v_sep_3986_){
_start:
{
lean_object* v___f_3987_; 
v___f_3987_ = lean_alloc_closure((void*)(l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3987_, 0, v_sep_3986_);
return v___f_3987_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(lean_object* v_k_3988_, lean_object* v_sep_3989_){
_start:
{
lean_object* v___f_3990_; 
v___f_3990_ = lean_alloc_closure((void*)(l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3990_, 0, v_sep_3989_);
return v___f_3990_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___boxed(lean_object* v_k_3991_, lean_object* v_sep_3992_){
_start:
{
lean_object* v_res_3993_; 
v_res_3993_ = l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(v_k_3991_, v_sep_3992_);
lean_dec(v_k_3991_);
return v_res_3993_;
}
}
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent(lean_object* v_s_3994_, lean_object* v_val_3995_, uint8_t v_canonical_3996_){
_start:
{
lean_object* v___x_3997_; lean_object* v_src_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v_imported_4001_; lean_object* v_ctx_4002_; lean_object* v_scopes_4003_; lean_object* v___x_4005_; uint8_t v_isShared_4006_; uint8_t v_isSharedCheck_4019_; 
v___x_3997_ = lean_unsigned_to_nat(0u);
v_src_3998_ = l_Lean_Syntax_getArg(v_s_3994_, v___x_3997_);
v___x_3999_ = l_Lean_Syntax_getId(v_src_3998_);
v___x_4000_ = l_Lean_extractMacroScopes(v___x_3999_);
v_imported_4001_ = lean_ctor_get(v___x_4000_, 1);
v_ctx_4002_ = lean_ctor_get(v___x_4000_, 2);
v_scopes_4003_ = lean_ctor_get(v___x_4000_, 3);
v_isSharedCheck_4019_ = !lean_is_exclusive(v___x_4000_);
if (v_isSharedCheck_4019_ == 0)
{
lean_object* v_unused_4020_; 
v_unused_4020_ = lean_ctor_get(v___x_4000_, 0);
lean_dec(v_unused_4020_);
v___x_4005_ = v___x_4000_;
v_isShared_4006_ = v_isSharedCheck_4019_;
goto v_resetjp_4004_;
}
else
{
lean_inc(v_scopes_4003_);
lean_inc(v_ctx_4002_);
lean_inc(v_imported_4001_);
lean_dec(v___x_4000_);
v___x_4005_ = lean_box(0);
v_isShared_4006_ = v_isSharedCheck_4019_;
goto v_resetjp_4004_;
}
v_resetjp_4004_:
{
lean_object* v___x_4007_; lean_object* v___x_4009_; 
v___x_4007_ = l_Lean_Name_eraseMacroScopes(v_val_3995_);
if (v_isShared_4006_ == 0)
{
lean_ctor_set(v___x_4005_, 0, v___x_4007_);
v___x_4009_ = v___x_4005_;
goto v_reusejp_4008_;
}
else
{
lean_object* v_reuseFailAlloc_4018_; 
v_reuseFailAlloc_4018_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4018_, 0, v___x_4007_);
lean_ctor_set(v_reuseFailAlloc_4018_, 1, v_imported_4001_);
lean_ctor_set(v_reuseFailAlloc_4018_, 2, v_ctx_4002_);
lean_ctor_set(v_reuseFailAlloc_4018_, 3, v_scopes_4003_);
v___x_4009_ = v_reuseFailAlloc_4018_;
goto v_reusejp_4008_;
}
v_reusejp_4008_:
{
lean_object* v_id_4010_; lean_object* v___x_4011_; uint8_t v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; 
v_id_4010_ = l_Lean_MacroScopesView_review(v___x_4009_);
v___x_4011_ = l_Lean_SourceInfo_fromRef(v_src_3998_, v_canonical_3996_);
lean_dec(v_src_3998_);
v___x_4012_ = 1;
v___x_4013_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_3995_, v___x_4012_);
v___x_4014_ = lean_string_utf8_byte_size(v___x_4013_);
v___x_4015_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4015_, 0, v___x_4013_);
lean_ctor_set(v___x_4015_, 1, v___x_3997_);
lean_ctor_set(v___x_4015_, 2, v___x_4014_);
v___x_4016_ = lean_box(0);
v___x_4017_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4017_, 0, v___x_4011_);
lean_ctor_set(v___x_4017_, 1, v___x_4015_);
lean_ctor_set(v___x_4017_, 2, v_id_4010_);
lean_ctor_set(v___x_4017_, 3, v___x_4016_);
return v___x_4017_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent___boxed(lean_object* v_s_4021_, lean_object* v_val_4022_, lean_object* v_canonical_4023_){
_start:
{
uint8_t v_canonical_boxed_4024_; lean_object* v_res_4025_; 
v_canonical_boxed_4024_ = lean_unbox(v_canonical_4023_);
v_res_4025_ = l_Lean_HygieneInfo_mkIdent(v_s_4021_, v_val_4022_, v_canonical_boxed_4024_);
lean_dec(v_s_4021_);
return v_res_4025_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0(lean_object* v_inst_4026_, lean_object* v_inst_4027_, lean_object* v_a_4028_){
_start:
{
lean_object* v___x_4029_; lean_object* v___x_4030_; 
v___x_4029_ = lean_apply_1(v_inst_4026_, v_a_4028_);
v___x_4030_ = lean_apply_1(v_inst_4027_, v___x_4029_);
return v___x_4030_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg(lean_object* v_inst_4031_, lean_object* v_inst_4032_){
_start:
{
lean_object* v___f_4033_; 
v___f_4033_ = lean_alloc_closure((void*)(l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4033_, 0, v_inst_4031_);
lean_closure_set(v___f_4033_, 1, v_inst_4032_);
return v___f_4033_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(lean_object* v_00_u03b1_4034_, lean_object* v_k_4035_, lean_object* v_k_x27_4036_, lean_object* v_inst_4037_, lean_object* v_inst_4038_){
_start:
{
lean_object* v___f_4039_; 
v___f_4039_ = lean_alloc_closure((void*)(l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4039_, 0, v_inst_4037_);
lean_closure_set(v___f_4039_, 1, v_inst_4038_);
return v___f_4039_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___boxed(lean_object* v_00_u03b1_4040_, lean_object* v_k_4041_, lean_object* v_k_x27_4042_, lean_object* v_inst_4043_, lean_object* v_inst_4044_){
_start:
{
lean_object* v_res_4045_; 
v_res_4045_ = l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(v_00_u03b1_4040_, v_k_4041_, v_k_x27_4042_, v_inst_4043_, v_inst_4044_);
lean_dec(v_k_x27_4042_);
lean_dec(v_k_4041_);
return v_res_4045_;
}
}
static lean_object* _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4053_; lean_object* v___x_4054_; 
v___x_4053_ = ((lean_object*)(l_Lean_instQuoteBoolMkStr1___lam__0___closed__2));
v___x_4054_ = l_Lean_mkCIdent(v___x_4053_);
return v___x_4054_;
}
}
static lean_object* _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__6(void){
_start:
{
lean_object* v___x_4059_; lean_object* v___x_4060_; 
v___x_4059_ = ((lean_object*)(l_Lean_instQuoteBoolMkStr1___lam__0___closed__5));
v___x_4060_ = l_Lean_mkCIdent(v___x_4059_);
return v___x_4060_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0(uint8_t v_x_4061_){
_start:
{
if (v_x_4061_ == 0)
{
lean_object* v___x_4062_; 
v___x_4062_ = lean_obj_once(&l_Lean_instQuoteBoolMkStr1___lam__0___closed__3, &l_Lean_instQuoteBoolMkStr1___lam__0___closed__3_once, _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__3);
return v___x_4062_;
}
else
{
lean_object* v___x_4063_; 
v___x_4063_ = lean_obj_once(&l_Lean_instQuoteBoolMkStr1___lam__0___closed__6, &l_Lean_instQuoteBoolMkStr1___lam__0___closed__6_once, _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__6);
return v___x_4063_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___boxed(lean_object* v_x_4064_){
_start:
{
uint8_t v_x_85__boxed_4065_; lean_object* v_res_4066_; 
v_x_85__boxed_4065_ = lean_unbox(v_x_4064_);
v_res_4066_ = l_Lean_instQuoteBoolMkStr1___lam__0(v_x_85__boxed_4065_);
return v_res_4066_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0(uint32_t v_val_4069_){
_start:
{
lean_object* v___x_4070_; lean_object* v___x_4071_; 
v___x_4070_ = lean_box(2);
v___x_4071_ = l_Lean_Syntax_mkCharLit(v_val_4069_, v___x_4070_);
return v___x_4071_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0___boxed(lean_object* v_val_4072_){
_start:
{
uint32_t v_val_boxed_4073_; lean_object* v_res_4074_; 
v_val_boxed_4073_ = lean_unbox_uint32(v_val_4072_);
lean_dec(v_val_4072_);
v_res_4074_ = l_Lean_instQuoteCharCharLitKind___lam__0(v_val_boxed_4073_);
return v_res_4074_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteStringStrLitKind___lam__0(lean_object* v_val_4077_){
_start:
{
lean_object* v___x_4078_; lean_object* v___x_4079_; 
v___x_4078_ = lean_box(2);
v___x_4079_ = l_Lean_Syntax_mkStrLit(v_val_4077_, v___x_4078_);
return v___x_4079_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0(lean_object* v_n_4082_){
_start:
{
lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; 
v___x_4083_ = l_Nat_reprFast(v_n_4082_);
v___x_4084_ = lean_box(2);
v___x_4085_ = l_Lean_Syntax_mkNumLit(v___x_4083_, v___x_4084_);
return v___x_4085_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0___boxed(lean_object* v_n_4086_){
_start:
{
lean_object* v_res_4087_; 
v_res_4087_ = l_Lean_instQuoteNatNumLitKind___lam__0(v_n_4086_);
lean_dec(v_n_4086_);
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteRawMkStr1___lam__0(lean_object* v_s_4095_){
_start:
{
lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; 
v___x_4096_ = ((lean_object*)(l_Lean_instQuoteRawMkStr1___lam__0___closed__2));
v___x_4097_ = lean_substring_tostring(v_s_4095_);
v___x_4098_ = lean_box(2);
v___x_4099_ = l_Lean_Syntax_mkStrLit(v___x_4097_, v___x_4098_);
v___x_4100_ = lean_unsigned_to_nat(1u);
v___x_4101_ = lean_mk_empty_array_with_capacity(v___x_4100_);
v___x_4102_ = lean_array_push(v___x_4101_, v___x_4099_);
v___x_4103_ = l_Lean_Syntax_mkCApp(v___x_4096_, v___x_4102_);
return v___x_4103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_object* v_acc_4106_, lean_object* v_x_4107_){
_start:
{
switch(lean_obj_tag(v_x_4107_))
{
case 0:
{
uint8_t v___x_4108_; 
v___x_4108_ = l_List_isEmpty___redArg(v_acc_4106_);
if (v___x_4108_ == 0)
{
lean_object* v___x_4109_; 
v___x_4109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4109_, 0, v_acc_4106_);
return v___x_4109_;
}
else
{
lean_object* v___x_4110_; 
lean_dec(v_acc_4106_);
v___x_4110_ = lean_box(0);
return v___x_4110_;
}
}
case 1:
{
lean_object* v_pre_4111_; lean_object* v_str_4112_; lean_object* v_val_4114_; lean_object* v___x_4117_; lean_object* v___x_4118_; uint8_t v___x_4119_; 
v_pre_4111_ = lean_ctor_get(v_x_4107_, 0);
lean_inc(v_pre_4111_);
v_str_4112_ = lean_ctor_get(v_x_4107_, 1);
lean_inc_ref(v_str_4112_);
lean_dec_ref_known(v_x_4107_, 2);
v___x_4117_ = lean_unsigned_to_nat(0u);
v___x_4118_ = lean_string_utf8_byte_size(v_str_4112_);
v___x_4119_ = lean_nat_dec_lt(v___x_4117_, v___x_4118_);
if (v___x_4119_ == 0)
{
lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; lean_object* v___x_4123_; 
v___x_4120_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_4121_ = lean_string_append(v___x_4120_, v_str_4112_);
lean_dec_ref(v_str_4112_);
v___x_4122_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_4123_ = lean_string_append(v___x_4121_, v___x_4122_);
v_val_4114_ = v___x_4123_;
goto v___jp_4113_;
}
else
{
lean_object* v___f_4124_; lean_object* v___f_4132_; uint32_t v___y_4139_; uint32_t v___y_4144_; uint8_t v_c_4158_; uint8_t v___x_4167_; uint8_t v___x_4168_; 
v___f_4124_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__0));
v___f_4132_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__1));
v_c_4158_ = lean_string_get_byte_fast(v_str_4112_, v___x_4117_);
v___x_4167_ = 97;
v___x_4168_ = lean_uint8_dec_le(v___x_4167_, v_c_4158_);
if (v___x_4168_ == 0)
{
goto v___jp_4162_;
}
else
{
uint8_t v___x_4169_; uint8_t v___x_4170_; 
v___x_4169_ = 122;
v___x_4170_ = lean_uint8_dec_le(v_c_4158_, v___x_4169_);
if (v___x_4170_ == 0)
{
goto v___jp_4162_;
}
else
{
goto v___jp_4155_;
}
}
v___jp_4125_:
{
uint8_t v___x_4126_; 
lean_inc_ref(v_str_4112_);
v___x_4126_ = lean_string_any(v_str_4112_, v___f_4124_);
if (v___x_4126_ == 0)
{
lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; 
v___x_4127_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_4128_ = lean_string_append(v___x_4127_, v_str_4112_);
lean_dec_ref(v_str_4112_);
v___x_4129_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_4130_ = lean_string_append(v___x_4128_, v___x_4129_);
v_val_4114_ = v___x_4130_;
goto v___jp_4113_;
}
else
{
lean_object* v___x_4131_; 
lean_dec_ref(v_str_4112_);
lean_dec(v_pre_4111_);
lean_dec(v_acc_4106_);
v___x_4131_ = lean_box(0);
return v___x_4131_;
}
}
v___jp_4133_:
{
lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; uint8_t v___x_4137_; 
lean_inc_ref(v_str_4112_);
v___x_4134_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4134_, 0, v_str_4112_);
lean_ctor_set(v___x_4134_, 1, v___x_4117_);
lean_ctor_set(v___x_4134_, 2, v___x_4118_);
v___x_4135_ = lean_unsigned_to_nat(1u);
v___x_4136_ = lean_substring_drop(v___x_4134_, v___x_4135_);
v___x_4137_ = lean_substring_all(v___x_4136_, v___f_4132_);
if (v___x_4137_ == 0)
{
goto v___jp_4125_;
}
else
{
v_val_4114_ = v_str_4112_;
goto v___jp_4113_;
}
}
v___jp_4138_:
{
uint32_t v___x_4140_; uint8_t v___x_4141_; 
v___x_4140_ = 95;
v___x_4141_ = lean_uint32_dec_eq(v___y_4139_, v___x_4140_);
if (v___x_4141_ == 0)
{
uint8_t v___x_4142_; 
v___x_4142_ = l_Lean_isLetterLike(v___y_4139_);
if (v___x_4142_ == 0)
{
goto v___jp_4125_;
}
else
{
goto v___jp_4133_;
}
}
else
{
goto v___jp_4133_;
}
}
v___jp_4143_:
{
uint32_t v___x_4145_; uint8_t v___x_4146_; 
v___x_4145_ = 97;
v___x_4146_ = lean_uint32_dec_le(v___x_4145_, v___y_4144_);
if (v___x_4146_ == 0)
{
v___y_4139_ = v___y_4144_;
goto v___jp_4138_;
}
else
{
uint32_t v___x_4147_; uint8_t v___x_4148_; 
v___x_4147_ = 122;
v___x_4148_ = lean_uint32_dec_le(v___y_4144_, v___x_4147_);
if (v___x_4148_ == 0)
{
v___y_4139_ = v___y_4144_;
goto v___jp_4138_;
}
else
{
goto v___jp_4133_;
}
}
}
v___jp_4149_:
{
uint32_t v___x_4150_; uint32_t v___x_4151_; uint8_t v___x_4152_; 
v___x_4150_ = lean_string_utf8_get(v_str_4112_, v___x_4117_);
v___x_4151_ = 65;
v___x_4152_ = lean_uint32_dec_le(v___x_4151_, v___x_4150_);
if (v___x_4152_ == 0)
{
v___y_4144_ = v___x_4150_;
goto v___jp_4143_;
}
else
{
uint32_t v___x_4153_; uint8_t v___x_4154_; 
v___x_4153_ = 90;
v___x_4154_ = lean_uint32_dec_le(v___x_4150_, v___x_4153_);
if (v___x_4154_ == 0)
{
v___y_4144_ = v___x_4150_;
goto v___jp_4143_;
}
else
{
goto v___jp_4133_;
}
}
}
v___jp_4155_:
{
lean_object* v___x_4156_; uint8_t v___x_4157_; 
v___x_4156_ = lean_unsigned_to_nat(1u);
v___x_4157_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_str_4112_, v___x_4156_);
if (v___x_4157_ == 0)
{
goto v___jp_4149_;
}
else
{
v_val_4114_ = v_str_4112_;
goto v___jp_4113_;
}
}
v___jp_4159_:
{
uint8_t v___x_4160_; uint8_t v___x_4161_; 
v___x_4160_ = 95;
v___x_4161_ = lean_uint8_dec_eq(v_c_4158_, v___x_4160_);
if (v___x_4161_ == 0)
{
goto v___jp_4149_;
}
else
{
goto v___jp_4155_;
}
}
v___jp_4162_:
{
uint8_t v___x_4163_; uint8_t v___x_4164_; 
v___x_4163_ = 65;
v___x_4164_ = lean_uint8_dec_le(v___x_4163_, v_c_4158_);
if (v___x_4164_ == 0)
{
goto v___jp_4159_;
}
else
{
uint8_t v___x_4165_; uint8_t v___x_4166_; 
v___x_4165_ = 90;
v___x_4166_ = lean_uint8_dec_le(v_c_4158_, v___x_4165_);
if (v___x_4166_ == 0)
{
goto v___jp_4159_;
}
else
{
goto v___jp_4155_;
}
}
}
}
v___jp_4113_:
{
lean_object* v___x_4115_; 
v___x_4115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4115_, 0, v_val_4114_);
lean_ctor_set(v___x_4115_, 1, v_acc_4106_);
v_acc_4106_ = v___x_4115_;
v_x_4107_ = v_pre_4111_;
goto _start;
}
}
default: 
{
lean_object* v___x_4171_; 
lean_dec_ref_known(v_x_4107_, 2);
lean_dec(v_acc_4106_);
v___x_4171_ = lean_box(0);
return v___x_4171_;
}
}
}
}
static lean_object* _init_l_Lean_quoteNameMk___closed__3(void){
_start:
{
lean_object* v___x_4178_; lean_object* v___x_4179_; 
v___x_4178_ = ((lean_object*)(l_Lean_quoteNameMk___closed__2));
v___x_4179_ = l_Lean_mkCIdent(v___x_4178_);
return v___x_4179_;
}
}
LEAN_EXPORT lean_object* l_Lean_quoteNameMk(lean_object* v_x_4190_){
_start:
{
switch(lean_obj_tag(v_x_4190_))
{
case 0:
{
lean_object* v___x_4191_; 
v___x_4191_ = lean_obj_once(&l_Lean_quoteNameMk___closed__3, &l_Lean_quoteNameMk___closed__3_once, _init_l_Lean_quoteNameMk___closed__3);
return v___x_4191_;
}
case 1:
{
lean_object* v_pre_4192_; lean_object* v_str_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; 
v_pre_4192_ = lean_ctor_get(v_x_4190_, 0);
lean_inc(v_pre_4192_);
v_str_4193_ = lean_ctor_get(v_x_4190_, 1);
lean_inc_ref(v_str_4193_);
lean_dec_ref_known(v_x_4190_, 2);
v___x_4194_ = ((lean_object*)(l_Lean_quoteNameMk___closed__5));
v___x_4195_ = l_Lean_quoteNameMk(v_pre_4192_);
v___x_4196_ = lean_box(2);
v___x_4197_ = l_Lean_Syntax_mkStrLit(v_str_4193_, v___x_4196_);
v___x_4198_ = lean_unsigned_to_nat(2u);
v___x_4199_ = lean_mk_empty_array_with_capacity(v___x_4198_);
v___x_4200_ = lean_array_push(v___x_4199_, v___x_4195_);
v___x_4201_ = lean_array_push(v___x_4200_, v___x_4197_);
v___x_4202_ = l_Lean_Syntax_mkCApp(v___x_4194_, v___x_4201_);
return v___x_4202_;
}
default: 
{
lean_object* v_pre_4203_; lean_object* v_i_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; 
v_pre_4203_ = lean_ctor_get(v_x_4190_, 0);
lean_inc(v_pre_4203_);
v_i_4204_ = lean_ctor_get(v_x_4190_, 1);
lean_inc(v_i_4204_);
lean_dec_ref_known(v_x_4190_, 2);
v___x_4205_ = ((lean_object*)(l_Lean_quoteNameMk___closed__7));
v___x_4206_ = l_Lean_quoteNameMk(v_pre_4203_);
v___x_4207_ = l_Nat_reprFast(v_i_4204_);
lean_dec(v_i_4204_);
v___x_4208_ = lean_box(2);
v___x_4209_ = l_Lean_Syntax_mkNumLit(v___x_4207_, v___x_4208_);
v___x_4210_ = lean_unsigned_to_nat(2u);
v___x_4211_ = lean_mk_empty_array_with_capacity(v___x_4210_);
v___x_4212_ = lean_array_push(v___x_4211_, v___x_4206_);
v___x_4213_ = lean_array_push(v___x_4212_, v___x_4209_);
v___x_4214_ = l_Lean_Syntax_mkCApp(v___x_4205_, v___x_4213_);
return v___x_4214_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___private__1(lean_object* v_n_4221_){
_start:
{
lean_object* v___x_4222_; lean_object* v___x_4223_; 
v___x_4222_ = lean_box(0);
lean_inc(v_n_4221_);
v___x_4223_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_4222_, v_n_4221_);
if (lean_obj_tag(v___x_4223_) == 0)
{
lean_object* v___x_4224_; 
v___x_4224_ = l_Lean_quoteNameMk(v_n_4221_);
return v___x_4224_;
}
else
{
lean_object* v_val_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; lean_object* v___x_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; 
lean_dec(v_n_4221_);
v_val_4225_ = lean_ctor_get(v___x_4223_, 0);
lean_inc(v_val_4225_);
lean_dec_ref_known(v___x_4223_, 1);
v___x_4226_ = ((lean_object*)(l_Lean_instQuoteNameMkStr1___private__1___closed__1));
v___x_4227_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__2));
v___x_4228_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_4229_ = lean_string_intercalate(v___x_4228_, v_val_4225_);
v___x_4230_ = lean_string_append(v___x_4227_, v___x_4229_);
lean_dec_ref(v___x_4229_);
v___x_4231_ = lean_box(2);
v___x_4232_ = l_Lean_Syntax_mkNameLit(v___x_4230_, v___x_4231_);
v___x_4233_ = lean_unsigned_to_nat(1u);
v___x_4234_ = lean_mk_empty_array_with_capacity(v___x_4233_);
v___x_4235_ = lean_array_push(v___x_4234_, v___x_4232_);
v___x_4236_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4236_, 0, v___x_4231_);
lean_ctor_set(v___x_4236_, 1, v___x_4226_);
lean_ctor_set(v___x_4236_, 2, v___x_4235_);
return v___x_4236_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___lam__0(lean_object* v_n_4237_){
_start:
{
lean_object* v___x_4238_; lean_object* v___x_4239_; 
v___x_4238_ = lean_box(0);
lean_inc(v_n_4237_);
v___x_4239_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_4238_, v_n_4237_);
if (lean_obj_tag(v___x_4239_) == 0)
{
lean_object* v___x_4240_; 
v___x_4240_ = l_Lean_quoteNameMk(v_n_4237_);
return v___x_4240_;
}
else
{
lean_object* v_val_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; 
lean_dec(v_n_4237_);
v_val_4241_ = lean_ctor_get(v___x_4239_, 0);
lean_inc(v_val_4241_);
lean_dec_ref_known(v___x_4239_, 1);
v___x_4242_ = ((lean_object*)(l_Lean_instQuoteNameMkStr1___private__1___closed__1));
v___x_4243_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__2));
v___x_4244_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_4245_ = lean_string_intercalate(v___x_4244_, v_val_4241_);
v___x_4246_ = lean_string_append(v___x_4243_, v___x_4245_);
lean_dec_ref(v___x_4245_);
v___x_4247_ = lean_box(2);
v___x_4248_ = l_Lean_Syntax_mkNameLit(v___x_4246_, v___x_4247_);
v___x_4249_ = lean_unsigned_to_nat(1u);
v___x_4250_ = lean_mk_empty_array_with_capacity(v___x_4249_);
v___x_4251_ = lean_array_push(v___x_4250_, v___x_4248_);
v___x_4252_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4252_, 0, v___x_4247_);
lean_ctor_set(v___x_4252_, 1, v___x_4242_);
lean_ctor_set(v___x_4252_, 2, v___x_4251_);
return v___x_4252_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg___lam__0(lean_object* v_inst_4260_, lean_object* v_inst_4261_, lean_object* v_x_4262_){
_start:
{
lean_object* v_fst_4263_; lean_object* v_snd_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; 
v_fst_4263_ = lean_ctor_get(v_x_4262_, 0);
lean_inc(v_fst_4263_);
v_snd_4264_ = lean_ctor_get(v_x_4262_, 1);
lean_inc(v_snd_4264_);
lean_dec_ref(v_x_4262_);
v___x_4265_ = ((lean_object*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2));
v___x_4266_ = lean_apply_1(v_inst_4260_, v_fst_4263_);
v___x_4267_ = lean_apply_1(v_inst_4261_, v_snd_4264_);
v___x_4268_ = lean_unsigned_to_nat(2u);
v___x_4269_ = lean_mk_empty_array_with_capacity(v___x_4268_);
v___x_4270_ = lean_array_push(v___x_4269_, v___x_4266_);
v___x_4271_ = lean_array_push(v___x_4270_, v___x_4267_);
v___x_4272_ = l_Lean_Syntax_mkCApp(v___x_4265_, v___x_4271_);
return v___x_4272_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg(lean_object* v_inst_4273_, lean_object* v_inst_4274_){
_start:
{
lean_object* v___f_4275_; 
v___f_4275_ = lean_alloc_closure((void*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4275_, 0, v_inst_4273_);
lean_closure_set(v___f_4275_, 1, v_inst_4274_);
return v___f_4275_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1(lean_object* v_00_u03b1_4276_, lean_object* v_00_u03b2_4277_, lean_object* v_inst_4278_, lean_object* v_inst_4279_){
_start:
{
lean_object* v___f_4280_; 
v___f_4280_ = lean_alloc_closure((void*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4280_, 0, v_inst_4278_);
lean_closure_set(v___f_4280_, 1, v_inst_4279_);
return v___f_4280_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3(void){
_start:
{
lean_object* v___x_4286_; lean_object* v___x_4287_; 
v___x_4286_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2));
v___x_4287_ = l_Lean_mkCIdent(v___x_4286_);
return v___x_4287_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(lean_object* v_inst_4292_, lean_object* v_x_4293_){
_start:
{
if (lean_obj_tag(v_x_4293_) == 0)
{
lean_object* v___x_4294_; 
lean_dec_ref(v_inst_4292_);
v___x_4294_ = lean_obj_once(&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3, &l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3_once, _init_l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3);
return v___x_4294_;
}
else
{
lean_object* v_head_4295_; lean_object* v_tail_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___x_4303_; lean_object* v___x_4304_; 
v_head_4295_ = lean_ctor_get(v_x_4293_, 0);
lean_inc(v_head_4295_);
v_tail_4296_ = lean_ctor_get(v_x_4293_, 1);
lean_inc(v_tail_4296_);
lean_dec_ref_known(v_x_4293_, 2);
v___x_4297_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5));
lean_inc_ref(v_inst_4292_);
v___x_4298_ = lean_apply_1(v_inst_4292_, v_head_4295_);
v___x_4299_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4292_, v_tail_4296_);
v___x_4300_ = lean_unsigned_to_nat(2u);
v___x_4301_ = lean_mk_empty_array_with_capacity(v___x_4300_);
v___x_4302_ = lean_array_push(v___x_4301_, v___x_4298_);
v___x_4303_ = lean_array_push(v___x_4302_, v___x_4299_);
v___x_4304_ = l_Lean_Syntax_mkCApp(v___x_4297_, v___x_4303_);
return v___x_4304_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList(lean_object* v_00_u03b1_4305_, lean_object* v_inst_4306_, lean_object* v_x_4307_){
_start:
{
lean_object* v___x_4308_; 
v___x_4308_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4306_, v_x_4307_);
return v___x_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1___redArg(lean_object* v_inst_4309_, lean_object* v_a_4310_){
_start:
{
lean_object* v___x_4311_; 
v___x_4311_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4309_, v_a_4310_);
return v___x_4311_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1(lean_object* v_00_u03b1_4312_, lean_object* v_inst_4313_, lean_object* v_a_4314_){
_start:
{
lean_object* v___x_4315_; 
v___x_4315_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4313_, v_a_4314_);
return v___x_4315_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___redArg(lean_object* v_inst_4316_){
_start:
{
lean_object* v___x_4317_; 
v___x_4317_ = lean_alloc_closure((void*)(l_Lean_instQuoteListMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4317_, 0, lean_box(0));
lean_closure_set(v___x_4317_, 1, v_inst_4316_);
return v___x_4317_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1(lean_object* v_00_u03b1_4318_, lean_object* v_inst_4319_){
_start:
{
lean_object* v___x_4320_; 
v___x_4320_ = lean_alloc_closure((void*)(l_Lean_instQuoteListMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4320_, 0, lean_box(0));
lean_closure_set(v___x_4320_, 1, v_inst_4319_);
return v___x_4320_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(lean_object* v_inst_4323_, lean_object* v_xs_4324_, lean_object* v_i_4325_, lean_object* v_args_4326_){
_start:
{
lean_object* v___x_4327_; uint8_t v___x_4328_; 
v___x_4327_ = lean_array_get_size(v_xs_4324_);
v___x_4328_ = lean_nat_dec_lt(v_i_4325_, v___x_4327_);
if (v___x_4328_ == 0)
{
lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; 
lean_dec(v_i_4325_);
lean_dec_ref(v_inst_4323_);
v___x_4329_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__0));
v___x_4330_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__1));
v___x_4331_ = l_Nat_reprFast(v___x_4327_);
v___x_4332_ = lean_string_append(v___x_4330_, v___x_4331_);
lean_dec_ref(v___x_4331_);
v___x_4333_ = l_Lean_Name_mkStr2(v___x_4329_, v___x_4332_);
v___x_4334_ = l_Lean_Syntax_mkCApp(v___x_4333_, v_args_4326_);
return v___x_4334_;
}
else
{
lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; lean_object* v___x_4339_; 
v___x_4335_ = lean_unsigned_to_nat(1u);
v___x_4336_ = lean_nat_add(v_i_4325_, v___x_4335_);
v___x_4337_ = lean_array_fget_borrowed(v_xs_4324_, v_i_4325_);
lean_dec(v_i_4325_);
lean_inc_ref(v_inst_4323_);
lean_inc(v___x_4337_);
v___x_4338_ = lean_apply_1(v_inst_4323_, v___x_4337_);
v___x_4339_ = lean_array_push(v_args_4326_, v___x_4338_);
v_i_4325_ = v___x_4336_;
v_args_4326_ = v___x_4339_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___boxed(lean_object* v_inst_4341_, lean_object* v_xs_4342_, lean_object* v_i_4343_, lean_object* v_args_4344_){
_start:
{
lean_object* v_res_4345_; 
v_res_4345_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4341_, v_xs_4342_, v_i_4343_, v_args_4344_);
lean_dec_ref(v_xs_4342_);
return v_res_4345_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go(lean_object* v_00_u03b1_4346_, lean_object* v_inst_4347_, lean_object* v_xs_4348_, lean_object* v_i_4349_, lean_object* v_args_4350_){
_start:
{
lean_object* v___x_4351_; 
v___x_4351_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4347_, v_xs_4348_, v_i_4349_, v_args_4350_);
return v___x_4351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___boxed(lean_object* v_00_u03b1_4352_, lean_object* v_inst_4353_, lean_object* v_xs_4354_, lean_object* v_i_4355_, lean_object* v_args_4356_){
_start:
{
lean_object* v_res_4357_; 
v_res_4357_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go(v_00_u03b1_4352_, v_inst_4353_, v_xs_4354_, v_i_4355_, v_args_4356_);
lean_dec_ref(v_xs_4354_);
return v_res_4357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(lean_object* v_inst_4362_, lean_object* v_xs_4363_){
_start:
{
lean_object* v___x_4364_; lean_object* v___x_4365_; uint8_t v___x_4366_; 
v___x_4364_ = lean_array_get_size(v_xs_4363_);
v___x_4365_ = lean_unsigned_to_nat(8u);
v___x_4366_ = lean_nat_dec_le(v___x_4364_, v___x_4365_);
if (v___x_4366_ == 0)
{
lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; 
v___x_4367_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1));
v___x_4368_ = lean_array_to_list(v_xs_4363_);
v___x_4369_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4362_, v___x_4368_);
v___x_4370_ = lean_unsigned_to_nat(1u);
v___x_4371_ = lean_mk_empty_array_with_capacity(v___x_4370_);
v___x_4372_ = lean_array_push(v___x_4371_, v___x_4369_);
v___x_4373_ = l_Lean_Syntax_mkCApp(v___x_4367_, v___x_4372_);
return v___x_4373_;
}
else
{
lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; 
v___x_4374_ = lean_unsigned_to_nat(0u);
v___x_4375_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4376_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4362_, v_xs_4363_, v___x_4374_, v___x_4375_);
lean_dec_ref(v_xs_4363_);
return v___x_4376_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray(lean_object* v_00_u03b1_4377_, lean_object* v_inst_4378_, lean_object* v_xs_4379_){
_start:
{
lean_object* v___x_4380_; 
v___x_4380_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4378_, v_xs_4379_);
return v___x_4380_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1___redArg(lean_object* v_inst_4381_, lean_object* v_xs_4382_){
_start:
{
lean_object* v___x_4383_; 
v___x_4383_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4381_, v_xs_4382_);
return v___x_4383_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1(lean_object* v_00_u03b1_4384_, lean_object* v_inst_4385_, lean_object* v_xs_4386_){
_start:
{
lean_object* v___x_4387_; 
v___x_4387_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4385_, v_xs_4386_);
return v___x_4387_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___redArg(lean_object* v_inst_4388_){
_start:
{
lean_object* v___x_4389_; 
v___x_4389_ = lean_alloc_closure((void*)(l_Lean_instQuoteArrayMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4389_, 0, lean_box(0));
lean_closure_set(v___x_4389_, 1, v_inst_4388_);
return v___x_4389_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1(lean_object* v_00_u03b1_4390_, lean_object* v_inst_4391_){
_start:
{
lean_object* v___x_4392_; 
v___x_4392_ = lean_alloc_closure((void*)(l_Lean_instQuoteArrayMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4392_, 0, lean_box(0));
lean_closure_set(v___x_4392_, 1, v_inst_4391_);
return v___x_4392_;
}
}
static lean_object* _init_l_Lean_Option_hasQuote___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4398_; lean_object* v___x_4399_; 
v___x_4398_ = ((lean_object*)(l_Lean_Option_hasQuote___redArg___lam__0___closed__2));
v___x_4399_ = l_Lean_mkIdent(v___x_4398_);
return v___x_4399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg___lam__0(lean_object* v_inst_4404_, lean_object* v_x_4405_){
_start:
{
if (lean_obj_tag(v_x_4405_) == 0)
{
lean_object* v___x_4406_; 
lean_dec_ref(v_inst_4404_);
v___x_4406_ = lean_obj_once(&l_Lean_Option_hasQuote___redArg___lam__0___closed__3, &l_Lean_Option_hasQuote___redArg___lam__0___closed__3_once, _init_l_Lean_Option_hasQuote___redArg___lam__0___closed__3);
return v___x_4406_;
}
else
{
lean_object* v_val_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; 
v_val_4407_ = lean_ctor_get(v_x_4405_, 0);
lean_inc(v_val_4407_);
lean_dec_ref_known(v_x_4405_, 1);
v___x_4408_ = ((lean_object*)(l_Lean_Option_hasQuote___redArg___lam__0___closed__5));
v___x_4409_ = lean_apply_1(v_inst_4404_, v_val_4407_);
v___x_4410_ = lean_unsigned_to_nat(1u);
v___x_4411_ = lean_mk_empty_array_with_capacity(v___x_4410_);
v___x_4412_ = lean_array_push(v___x_4411_, v___x_4409_);
v___x_4413_ = l_Lean_Syntax_mkCApp(v___x_4408_, v___x_4412_);
return v___x_4413_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg(lean_object* v_inst_4414_){
_start:
{
lean_object* v___f_4415_; 
v___f_4415_ = lean_alloc_closure((void*)(l_Lean_Option_hasQuote___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4415_, 0, v_inst_4414_);
return v___f_4415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote(lean_object* v_00_u03b1_4416_, lean_object* v_inst_4417_){
_start:
{
lean_object* v___f_4418_; 
v___f_4418_ = lean_alloc_closure((void*)(l_Lean_Option_hasQuote___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4418_, 0, v_inst_4417_);
return v___f_4418_;
}
}
LEAN_EXPORT uint8_t l_Lean_evalPrec___lam__0(lean_object* v_k_4419_){
_start:
{
lean_object* v___x_4420_; uint8_t v___x_4421_; 
v___x_4420_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__4));
v___x_4421_ = lean_name_eq(v_k_4419_, v___x_4420_);
if (v___x_4421_ == 0)
{
uint8_t v___x_4422_; 
v___x_4422_ = 1;
return v___x_4422_;
}
else
{
uint8_t v___x_4423_; 
v___x_4423_ = 0;
return v___x_4423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec___lam__0___boxed(lean_object* v_k_4424_){
_start:
{
uint8_t v_res_4425_; lean_object* v_r_4426_; 
v_res_4425_ = l_Lean_evalPrec___lam__0(v_k_4424_);
lean_dec(v_k_4424_);
v_r_4426_ = lean_box(v_res_4425_);
return v_r_4426_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec(lean_object* v_stx_4429_, lean_object* v_a_4430_, lean_object* v_a_4431_){
_start:
{
lean_object* v_methods_4432_; lean_object* v_quotContext_4433_; lean_object* v_currMacroScope_4434_; lean_object* v_currRecDepth_4435_; lean_object* v_maxRecDepth_4436_; lean_object* v_ref_4437_; lean_object* v___f_4438_; lean_object* v_methods_4440_; lean_object* v_quotContext_4441_; lean_object* v_currMacroScope_4442_; lean_object* v_currRecDepth_4443_; lean_object* v_maxRecDepth_4444_; lean_object* v_ref_4445_; lean_object* v___y_4446_; lean_object* v___x_4474_; uint8_t v___x_4475_; 
v_methods_4432_ = lean_ctor_get(v_a_4430_, 0);
v_quotContext_4433_ = lean_ctor_get(v_a_4430_, 1);
v_currMacroScope_4434_ = lean_ctor_get(v_a_4430_, 2);
v_currRecDepth_4435_ = lean_ctor_get(v_a_4430_, 3);
v_maxRecDepth_4436_ = lean_ctor_get(v_a_4430_, 4);
v_ref_4437_ = lean_ctor_get(v_a_4430_, 5);
v___f_4438_ = ((lean_object*)(l_Lean_evalPrec___closed__0));
v___x_4474_ = lean_unsigned_to_nat(0u);
v___x_4475_ = lean_nat_dec_eq(v_maxRecDepth_4436_, v___x_4474_);
if (v___x_4475_ == 0)
{
uint8_t v___x_4476_; 
v___x_4476_ = lean_nat_dec_eq(v_currRecDepth_4435_, v_maxRecDepth_4436_);
if (v___x_4476_ == 0)
{
v_methods_4440_ = v_methods_4432_;
v_quotContext_4441_ = v_quotContext_4433_;
v_currMacroScope_4442_ = v_currMacroScope_4434_;
v_currRecDepth_4443_ = v_currRecDepth_4435_;
v_maxRecDepth_4444_ = v_maxRecDepth_4436_;
v_ref_4445_ = v_ref_4437_;
v___y_4446_ = v_a_4431_;
goto v___jp_4439_;
}
else
{
lean_object* v___x_4477_; lean_object* v___x_4478_; lean_object* v___x_4479_; 
v___x_4477_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_4478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4478_, 0, v_stx_4429_);
lean_ctor_set(v___x_4478_, 1, v___x_4477_);
v___x_4479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4479_, 0, v___x_4478_);
lean_ctor_set(v___x_4479_, 1, v_a_4431_);
return v___x_4479_;
}
}
else
{
v_methods_4440_ = v_methods_4432_;
v_quotContext_4441_ = v_quotContext_4433_;
v_currMacroScope_4442_ = v_currMacroScope_4434_;
v_currRecDepth_4443_ = v_currRecDepth_4435_;
v_maxRecDepth_4444_ = v_maxRecDepth_4436_;
v_ref_4445_ = v_ref_4437_;
v___y_4446_ = v_a_4431_;
goto v___jp_4439_;
}
v___jp_4439_:
{
lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; 
v___x_4447_ = lean_unsigned_to_nat(1u);
v___x_4448_ = lean_nat_add(v_currRecDepth_4443_, v___x_4447_);
lean_inc(v_ref_4445_);
lean_inc(v_maxRecDepth_4444_);
lean_inc(v_currMacroScope_4442_);
lean_inc(v_quotContext_4441_);
lean_inc(v_methods_4440_);
v___x_4449_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4449_, 0, v_methods_4440_);
lean_ctor_set(v___x_4449_, 1, v_quotContext_4441_);
lean_ctor_set(v___x_4449_, 2, v_currMacroScope_4442_);
lean_ctor_set(v___x_4449_, 3, v___x_4448_);
lean_ctor_set(v___x_4449_, 4, v_maxRecDepth_4444_);
lean_ctor_set(v___x_4449_, 5, v_ref_4445_);
lean_inc_ref(v___x_4449_);
v___x_4450_ = l_Lean_expandMacros(v_stx_4429_, v___f_4438_, v___x_4449_, v___y_4446_);
if (lean_obj_tag(v___x_4450_) == 0)
{
lean_object* v_a_4451_; lean_object* v_a_4452_; lean_object* v___x_4454_; uint8_t v_isShared_4455_; uint8_t v_isSharedCheck_4464_; 
v_a_4451_ = lean_ctor_get(v___x_4450_, 0);
v_a_4452_ = lean_ctor_get(v___x_4450_, 1);
v_isSharedCheck_4464_ = !lean_is_exclusive(v___x_4450_);
if (v_isSharedCheck_4464_ == 0)
{
v___x_4454_ = v___x_4450_;
v_isShared_4455_ = v_isSharedCheck_4464_;
goto v_resetjp_4453_;
}
else
{
lean_inc(v_a_4452_);
lean_inc(v_a_4451_);
lean_dec(v___x_4450_);
v___x_4454_ = lean_box(0);
v_isShared_4455_ = v_isSharedCheck_4464_;
goto v_resetjp_4453_;
}
v_resetjp_4453_:
{
lean_object* v___x_4456_; uint8_t v___x_4457_; 
v___x_4456_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
lean_inc(v_a_4451_);
v___x_4457_ = l_Lean_Syntax_isOfKind(v_a_4451_, v___x_4456_);
if (v___x_4457_ == 0)
{
lean_object* v___x_4458_; lean_object* v___x_4459_; 
lean_del_object(v___x_4454_);
v___x_4458_ = ((lean_object*)(l_Lean_evalPrec___closed__1));
v___x_4459_ = l_Lean_Macro_throwErrorAt___redArg(v_a_4451_, v___x_4458_, v___x_4449_, v_a_4452_);
lean_dec_ref_known(v___x_4449_, 6);
lean_dec(v_a_4451_);
return v___x_4459_;
}
else
{
lean_object* v___x_4460_; lean_object* v___x_4462_; 
lean_dec_ref_known(v___x_4449_, 6);
v___x_4460_ = l_Lean_TSyntax_getNat(v_a_4451_);
lean_dec(v_a_4451_);
if (v_isShared_4455_ == 0)
{
lean_ctor_set(v___x_4454_, 0, v___x_4460_);
v___x_4462_ = v___x_4454_;
goto v_reusejp_4461_;
}
else
{
lean_object* v_reuseFailAlloc_4463_; 
v_reuseFailAlloc_4463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4463_, 0, v___x_4460_);
lean_ctor_set(v_reuseFailAlloc_4463_, 1, v_a_4452_);
v___x_4462_ = v_reuseFailAlloc_4463_;
goto v_reusejp_4461_;
}
v_reusejp_4461_:
{
return v___x_4462_;
}
}
}
}
else
{
lean_object* v_a_4465_; lean_object* v_a_4466_; lean_object* v___x_4468_; uint8_t v_isShared_4469_; uint8_t v_isSharedCheck_4473_; 
lean_dec_ref_known(v___x_4449_, 6);
v_a_4465_ = lean_ctor_get(v___x_4450_, 0);
v_a_4466_ = lean_ctor_get(v___x_4450_, 1);
v_isSharedCheck_4473_ = !lean_is_exclusive(v___x_4450_);
if (v_isSharedCheck_4473_ == 0)
{
v___x_4468_ = v___x_4450_;
v_isShared_4469_ = v_isSharedCheck_4473_;
goto v_resetjp_4467_;
}
else
{
lean_inc(v_a_4466_);
lean_inc(v_a_4465_);
lean_dec(v___x_4450_);
v___x_4468_ = lean_box(0);
v_isShared_4469_ = v_isSharedCheck_4473_;
goto v_resetjp_4467_;
}
v_resetjp_4467_:
{
lean_object* v___x_4471_; 
if (v_isShared_4469_ == 0)
{
v___x_4471_ = v___x_4468_;
goto v_reusejp_4470_;
}
else
{
lean_object* v_reuseFailAlloc_4472_; 
v_reuseFailAlloc_4472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4472_, 0, v_a_4465_);
lean_ctor_set(v_reuseFailAlloc_4472_, 1, v_a_4466_);
v___x_4471_ = v_reuseFailAlloc_4472_;
goto v_reusejp_4470_;
}
v_reusejp_4470_:
{
return v___x_4471_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec___boxed(lean_object* v_stx_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_){
_start:
{
lean_object* v_res_4483_; 
v_res_4483_ = l_Lean_evalPrec(v_stx_4480_, v_a_4481_, v_a_4482_);
lean_dec_ref(v_a_4481_);
return v_res_4483_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrio(lean_object* v_stx_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_){
_start:
{
lean_object* v_methods_4488_; lean_object* v_quotContext_4489_; lean_object* v_currMacroScope_4490_; lean_object* v_currRecDepth_4491_; lean_object* v_maxRecDepth_4492_; lean_object* v_ref_4493_; lean_object* v___f_4494_; lean_object* v_methods_4496_; lean_object* v_quotContext_4497_; lean_object* v_currMacroScope_4498_; lean_object* v_currRecDepth_4499_; lean_object* v_maxRecDepth_4500_; lean_object* v_ref_4501_; lean_object* v___y_4502_; lean_object* v___x_4530_; uint8_t v___x_4531_; 
v_methods_4488_ = lean_ctor_get(v_a_4486_, 0);
v_quotContext_4489_ = lean_ctor_get(v_a_4486_, 1);
v_currMacroScope_4490_ = lean_ctor_get(v_a_4486_, 2);
v_currRecDepth_4491_ = lean_ctor_get(v_a_4486_, 3);
v_maxRecDepth_4492_ = lean_ctor_get(v_a_4486_, 4);
v_ref_4493_ = lean_ctor_get(v_a_4486_, 5);
v___f_4494_ = ((lean_object*)(l_Lean_evalPrec___closed__0));
v___x_4530_ = lean_unsigned_to_nat(0u);
v___x_4531_ = lean_nat_dec_eq(v_maxRecDepth_4492_, v___x_4530_);
if (v___x_4531_ == 0)
{
uint8_t v___x_4532_; 
v___x_4532_ = lean_nat_dec_eq(v_currRecDepth_4491_, v_maxRecDepth_4492_);
if (v___x_4532_ == 0)
{
v_methods_4496_ = v_methods_4488_;
v_quotContext_4497_ = v_quotContext_4489_;
v_currMacroScope_4498_ = v_currMacroScope_4490_;
v_currRecDepth_4499_ = v_currRecDepth_4491_;
v_maxRecDepth_4500_ = v_maxRecDepth_4492_;
v_ref_4501_ = v_ref_4493_;
v___y_4502_ = v_a_4487_;
goto v___jp_4495_;
}
else
{
lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; 
v___x_4533_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_4534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4534_, 0, v_stx_4485_);
lean_ctor_set(v___x_4534_, 1, v___x_4533_);
v___x_4535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4535_, 0, v___x_4534_);
lean_ctor_set(v___x_4535_, 1, v_a_4487_);
return v___x_4535_;
}
}
else
{
v_methods_4496_ = v_methods_4488_;
v_quotContext_4497_ = v_quotContext_4489_;
v_currMacroScope_4498_ = v_currMacroScope_4490_;
v_currRecDepth_4499_ = v_currRecDepth_4491_;
v_maxRecDepth_4500_ = v_maxRecDepth_4492_;
v_ref_4501_ = v_ref_4493_;
v___y_4502_ = v_a_4487_;
goto v___jp_4495_;
}
v___jp_4495_:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; lean_object* v___x_4506_; 
v___x_4503_ = lean_unsigned_to_nat(1u);
v___x_4504_ = lean_nat_add(v_currRecDepth_4499_, v___x_4503_);
lean_inc(v_ref_4501_);
lean_inc(v_maxRecDepth_4500_);
lean_inc(v_currMacroScope_4498_);
lean_inc(v_quotContext_4497_);
lean_inc(v_methods_4496_);
v___x_4505_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4505_, 0, v_methods_4496_);
lean_ctor_set(v___x_4505_, 1, v_quotContext_4497_);
lean_ctor_set(v___x_4505_, 2, v_currMacroScope_4498_);
lean_ctor_set(v___x_4505_, 3, v___x_4504_);
lean_ctor_set(v___x_4505_, 4, v_maxRecDepth_4500_);
lean_ctor_set(v___x_4505_, 5, v_ref_4501_);
lean_inc_ref(v___x_4505_);
v___x_4506_ = l_Lean_expandMacros(v_stx_4485_, v___f_4494_, v___x_4505_, v___y_4502_);
if (lean_obj_tag(v___x_4506_) == 0)
{
lean_object* v_a_4507_; lean_object* v_a_4508_; lean_object* v___x_4510_; uint8_t v_isShared_4511_; uint8_t v_isSharedCheck_4520_; 
v_a_4507_ = lean_ctor_get(v___x_4506_, 0);
v_a_4508_ = lean_ctor_get(v___x_4506_, 1);
v_isSharedCheck_4520_ = !lean_is_exclusive(v___x_4506_);
if (v_isSharedCheck_4520_ == 0)
{
v___x_4510_ = v___x_4506_;
v_isShared_4511_ = v_isSharedCheck_4520_;
goto v_resetjp_4509_;
}
else
{
lean_inc(v_a_4508_);
lean_inc(v_a_4507_);
lean_dec(v___x_4506_);
v___x_4510_ = lean_box(0);
v_isShared_4511_ = v_isSharedCheck_4520_;
goto v_resetjp_4509_;
}
v_resetjp_4509_:
{
lean_object* v___x_4512_; uint8_t v___x_4513_; 
v___x_4512_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
lean_inc(v_a_4507_);
v___x_4513_ = l_Lean_Syntax_isOfKind(v_a_4507_, v___x_4512_);
if (v___x_4513_ == 0)
{
lean_object* v___x_4514_; lean_object* v___x_4515_; 
lean_del_object(v___x_4510_);
v___x_4514_ = ((lean_object*)(l_Lean_evalPrio___closed__0));
v___x_4515_ = l_Lean_Macro_throwErrorAt___redArg(v_a_4507_, v___x_4514_, v___x_4505_, v_a_4508_);
lean_dec_ref_known(v___x_4505_, 6);
lean_dec(v_a_4507_);
return v___x_4515_;
}
else
{
lean_object* v___x_4516_; lean_object* v___x_4518_; 
lean_dec_ref_known(v___x_4505_, 6);
v___x_4516_ = l_Lean_TSyntax_getNat(v_a_4507_);
lean_dec(v_a_4507_);
if (v_isShared_4511_ == 0)
{
lean_ctor_set(v___x_4510_, 0, v___x_4516_);
v___x_4518_ = v___x_4510_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v___x_4516_);
lean_ctor_set(v_reuseFailAlloc_4519_, 1, v_a_4508_);
v___x_4518_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
return v___x_4518_;
}
}
}
}
else
{
lean_object* v_a_4521_; lean_object* v_a_4522_; lean_object* v___x_4524_; uint8_t v_isShared_4525_; uint8_t v_isSharedCheck_4529_; 
lean_dec_ref_known(v___x_4505_, 6);
v_a_4521_ = lean_ctor_get(v___x_4506_, 0);
v_a_4522_ = lean_ctor_get(v___x_4506_, 1);
v_isSharedCheck_4529_ = !lean_is_exclusive(v___x_4506_);
if (v_isSharedCheck_4529_ == 0)
{
v___x_4524_ = v___x_4506_;
v_isShared_4525_ = v_isSharedCheck_4529_;
goto v_resetjp_4523_;
}
else
{
lean_inc(v_a_4522_);
lean_inc(v_a_4521_);
lean_dec(v___x_4506_);
v___x_4524_ = lean_box(0);
v_isShared_4525_ = v_isSharedCheck_4529_;
goto v_resetjp_4523_;
}
v_resetjp_4523_:
{
lean_object* v___x_4527_; 
if (v_isShared_4525_ == 0)
{
v___x_4527_ = v___x_4524_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4528_; 
v_reuseFailAlloc_4528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4528_, 0, v_a_4521_);
lean_ctor_set(v_reuseFailAlloc_4528_, 1, v_a_4522_);
v___x_4527_ = v_reuseFailAlloc_4528_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
return v___x_4527_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrio___boxed(lean_object* v_stx_4536_, lean_object* v_a_4537_, lean_object* v_a_4538_){
_start:
{
lean_object* v_res_4539_; 
v_res_4539_ = l_Lean_evalPrio(v_stx_4536_, v_a_4537_, v_a_4538_);
lean_dec_ref(v_a_4537_);
return v_res_4539_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalOptPrio(lean_object* v_x_4540_, lean_object* v_a_4541_, lean_object* v_a_4542_){
_start:
{
if (lean_obj_tag(v_x_4540_) == 0)
{
lean_object* v___x_4543_; lean_object* v___x_4544_; 
v___x_4543_ = lean_unsigned_to_nat(1000u);
v___x_4544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4544_, 0, v___x_4543_);
lean_ctor_set(v___x_4544_, 1, v_a_4542_);
return v___x_4544_;
}
else
{
lean_object* v_val_4545_; lean_object* v___x_4546_; 
v_val_4545_ = lean_ctor_get(v_x_4540_, 0);
lean_inc(v_val_4545_);
lean_dec_ref_known(v_x_4540_, 1);
v___x_4546_ = l_Lean_evalPrio(v_val_4545_, v_a_4541_, v_a_4542_);
return v___x_4546_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalOptPrio___boxed(lean_object* v_x_4547_, lean_object* v_a_4548_, lean_object* v_a_4549_){
_start:
{
lean_object* v_res_4550_; 
v_res_4550_ = l_Lean_evalOptPrio(v_x_4547_, v_a_4548_, v_a_4549_);
lean_dec_ref(v_a_4548_);
return v_res_4550_;
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0(uint8_t v___x_4551_, lean_object* v_x1_4552_, lean_object* v_x2_4553_){
_start:
{
lean_object* v_fst_4554_; uint8_t v___x_4555_; 
v_fst_4554_ = lean_ctor_get(v_x1_4552_, 0);
v___x_4555_ = lean_unbox(v_fst_4554_);
if (v___x_4555_ == 0)
{
lean_object* v_snd_4556_; lean_object* v___x_4558_; uint8_t v_isShared_4559_; uint8_t v_isSharedCheck_4564_; 
lean_dec(v_x2_4553_);
v_snd_4556_ = lean_ctor_get(v_x1_4552_, 1);
v_isSharedCheck_4564_ = !lean_is_exclusive(v_x1_4552_);
if (v_isSharedCheck_4564_ == 0)
{
lean_object* v_unused_4565_; 
v_unused_4565_ = lean_ctor_get(v_x1_4552_, 0);
lean_dec(v_unused_4565_);
v___x_4558_ = v_x1_4552_;
v_isShared_4559_ = v_isSharedCheck_4564_;
goto v_resetjp_4557_;
}
else
{
lean_inc(v_snd_4556_);
lean_dec(v_x1_4552_);
v___x_4558_ = lean_box(0);
v_isShared_4559_ = v_isSharedCheck_4564_;
goto v_resetjp_4557_;
}
v_resetjp_4557_:
{
lean_object* v___x_4560_; lean_object* v___x_4562_; 
v___x_4560_ = lean_box(v___x_4551_);
if (v_isShared_4559_ == 0)
{
lean_ctor_set(v___x_4558_, 0, v___x_4560_);
v___x_4562_ = v___x_4558_;
goto v_reusejp_4561_;
}
else
{
lean_object* v_reuseFailAlloc_4563_; 
v_reuseFailAlloc_4563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4563_, 0, v___x_4560_);
lean_ctor_set(v_reuseFailAlloc_4563_, 1, v_snd_4556_);
v___x_4562_ = v_reuseFailAlloc_4563_;
goto v_reusejp_4561_;
}
v_reusejp_4561_:
{
return v___x_4562_;
}
}
}
else
{
lean_object* v_snd_4566_; lean_object* v___x_4568_; uint8_t v_isShared_4569_; uint8_t v_isSharedCheck_4576_; 
v_snd_4566_ = lean_ctor_get(v_x1_4552_, 1);
v_isSharedCheck_4576_ = !lean_is_exclusive(v_x1_4552_);
if (v_isSharedCheck_4576_ == 0)
{
lean_object* v_unused_4577_; 
v_unused_4577_ = lean_ctor_get(v_x1_4552_, 0);
lean_dec(v_unused_4577_);
v___x_4568_ = v_x1_4552_;
v_isShared_4569_ = v_isSharedCheck_4576_;
goto v_resetjp_4567_;
}
else
{
lean_inc(v_snd_4566_);
lean_dec(v_x1_4552_);
v___x_4568_ = lean_box(0);
v_isShared_4569_ = v_isSharedCheck_4576_;
goto v_resetjp_4567_;
}
v_resetjp_4567_:
{
uint8_t v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4574_; 
v___x_4570_ = 0;
v___x_4571_ = lean_array_push(v_snd_4566_, v_x2_4553_);
v___x_4572_ = lean_box(v___x_4570_);
if (v_isShared_4569_ == 0)
{
lean_ctor_set(v___x_4568_, 1, v___x_4571_);
lean_ctor_set(v___x_4568_, 0, v___x_4572_);
v___x_4574_ = v___x_4568_;
goto v_reusejp_4573_;
}
else
{
lean_object* v_reuseFailAlloc_4575_; 
v_reuseFailAlloc_4575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4575_, 0, v___x_4572_);
lean_ctor_set(v_reuseFailAlloc_4575_, 1, v___x_4571_);
v___x_4574_ = v_reuseFailAlloc_4575_;
goto v_reusejp_4573_;
}
v_reusejp_4573_:
{
return v___x_4574_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0___boxed(lean_object* v___x_4578_, lean_object* v_x1_4579_, lean_object* v_x2_4580_){
_start:
{
uint8_t v___x_87__boxed_4581_; lean_object* v_res_4582_; 
v___x_87__boxed_4581_ = lean_unbox(v___x_4578_);
v_res_4582_ = l_Array_getSepElems___redArg___lam__0(v___x_87__boxed_4581_, v_x1_4579_, v_x2_4580_);
return v_res_4582_;
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg(lean_object* v_as_4604_){
_start:
{
lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; uint8_t v___x_4609_; 
v___x_4605_ = lean_unsigned_to_nat(0u);
v___x_4606_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__0));
v___x_4607_ = lean_array_get_size(v_as_4604_);
v___x_4608_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v___x_4609_ = lean_nat_dec_lt(v___x_4605_, v___x_4607_);
if (v___x_4609_ == 0)
{
lean_dec_ref(v_as_4604_);
return v___x_4606_;
}
else
{
lean_object* v___x_4610_; lean_object* v___f_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; size_t v___x_4614_; size_t v___x_4615_; lean_object* v___x_4616_; lean_object* v_snd_4617_; 
v___x_4610_ = lean_box(v___x_4609_);
v___f_4611_ = lean_alloc_closure((void*)(l_Array_getSepElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4611_, 0, v___x_4610_);
v___x_4612_ = lean_box(v___x_4609_);
v___x_4613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4613_, 0, v___x_4612_);
lean_ctor_set(v___x_4613_, 1, v___x_4606_);
v___x_4614_ = ((size_t)0ULL);
v___x_4615_ = lean_usize_of_nat(v___x_4607_);
v___x_4616_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4608_, v___f_4611_, v_as_4604_, v___x_4614_, v___x_4615_, v___x_4613_);
v_snd_4617_ = lean_ctor_get(v___x_4616_, 1);
lean_inc(v_snd_4617_);
lean_dec(v___x_4616_);
return v_snd_4617_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems(lean_object* v_00_u03b1_4618_, lean_object* v_as_4619_){
_start:
{
lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; uint8_t v___x_4624_; 
v___x_4620_ = lean_unsigned_to_nat(0u);
v___x_4621_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__0));
v___x_4622_ = lean_array_get_size(v_as_4619_);
v___x_4623_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v___x_4624_ = lean_nat_dec_lt(v___x_4620_, v___x_4622_);
if (v___x_4624_ == 0)
{
lean_dec_ref(v_as_4619_);
return v___x_4621_;
}
else
{
lean_object* v___x_4625_; lean_object* v___f_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; size_t v___x_4629_; size_t v___x_4630_; lean_object* v___x_4631_; lean_object* v_snd_4632_; 
v___x_4625_ = lean_box(v___x_4624_);
v___f_4626_ = lean_alloc_closure((void*)(l_Array_getSepElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4626_, 0, v___x_4625_);
v___x_4627_ = lean_box(v___x_4624_);
v___x_4628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4628_, 0, v___x_4627_);
lean_ctor_set(v___x_4628_, 1, v___x_4621_);
v___x_4629_ = ((size_t)0ULL);
v___x_4630_ = lean_usize_of_nat(v___x_4622_);
v___x_4631_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4623_, v___f_4626_, v_as_4619_, v___x_4629_, v___x_4630_, v___x_4628_);
v_snd_4632_ = lean_ctor_get(v___x_4631_, 1);
lean_inc(v_snd_4632_);
lean_dec(v___x_4631_);
return v_snd_4632_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(lean_object* v_i_4633_, lean_object* v_inst_4634_, lean_object* v_a_4635_, lean_object* v_p_4636_, lean_object* v_acc_4637_, lean_object* v_stx_4638_, uint8_t v_____do__lift_4639_){
_start:
{
if (v_____do__lift_4639_ == 0)
{
lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; 
lean_dec(v_stx_4638_);
v___x_4640_ = lean_unsigned_to_nat(2u);
v___x_4641_ = lean_nat_add(v_i_4633_, v___x_4640_);
v___x_4642_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4634_, v_a_4635_, v_p_4636_, v___x_4641_, v_acc_4637_);
return v___x_4642_;
}
else
{
lean_object* v___x_4643_; lean_object* v___x_4644_; uint8_t v___x_4645_; 
v___x_4643_ = lean_array_get_size(v_acc_4637_);
v___x_4644_ = lean_unsigned_to_nat(0u);
v___x_4645_ = lean_nat_dec_eq(v___x_4643_, v___x_4644_);
if (v___x_4645_ == 0)
{
uint8_t v___x_4646_; 
v___x_4646_ = lean_nat_dec_eq(v_i_4633_, v___x_4644_);
if (v___x_4646_ == 0)
{
lean_object* v___x_4647_; lean_object* v_sepStx_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; 
v___x_4647_ = lean_nat_pred(v_i_4633_);
v_sepStx_4648_ = lean_array_fget_borrowed(v_a_4635_, v___x_4647_);
lean_dec(v___x_4647_);
v___x_4649_ = lean_unsigned_to_nat(2u);
v___x_4650_ = lean_nat_add(v_i_4633_, v___x_4649_);
lean_inc(v_sepStx_4648_);
v___x_4651_ = lean_array_push(v_acc_4637_, v_sepStx_4648_);
v___x_4652_ = lean_array_push(v___x_4651_, v_stx_4638_);
v___x_4653_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4634_, v_a_4635_, v_p_4636_, v___x_4650_, v___x_4652_);
return v___x_4653_;
}
else
{
lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; 
v___x_4654_ = lean_unsigned_to_nat(2u);
v___x_4655_ = lean_nat_add(v_i_4633_, v___x_4654_);
v___x_4656_ = lean_array_push(v_acc_4637_, v_stx_4638_);
v___x_4657_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4634_, v_a_4635_, v_p_4636_, v___x_4655_, v___x_4656_);
return v___x_4657_;
}
}
else
{
lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; 
v___x_4658_ = lean_unsigned_to_nat(2u);
v___x_4659_ = lean_nat_add(v_i_4633_, v___x_4658_);
v___x_4660_ = lean_array_push(v_acc_4637_, v_stx_4638_);
v___x_4661_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4634_, v_a_4635_, v_p_4636_, v___x_4659_, v___x_4660_);
return v___x_4661_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed(lean_object* v_i_4662_, lean_object* v_inst_4663_, lean_object* v_a_4664_, lean_object* v_p_4665_, lean_object* v_acc_4666_, lean_object* v_stx_4667_, lean_object* v_____do__lift_4668_){
_start:
{
uint8_t v_____do__lift_218__boxed_4669_; lean_object* v_res_4670_; 
v_____do__lift_218__boxed_4669_ = lean_unbox(v_____do__lift_4668_);
v_res_4670_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(v_i_4662_, v_inst_4663_, v_a_4664_, v_p_4665_, v_acc_4666_, v_stx_4667_, v_____do__lift_218__boxed_4669_);
lean_dec(v_i_4662_);
return v_res_4670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(lean_object* v_inst_4671_, lean_object* v_a_4672_, lean_object* v_p_4673_, lean_object* v_i_4674_, lean_object* v_acc_4675_){
_start:
{
lean_object* v_toApplicative_4676_; lean_object* v_toBind_4677_; lean_object* v_toPure_4678_; lean_object* v___x_4679_; uint8_t v___x_4680_; 
v_toApplicative_4676_ = lean_ctor_get(v_inst_4671_, 0);
v_toBind_4677_ = lean_ctor_get(v_inst_4671_, 1);
lean_inc(v_toBind_4677_);
v_toPure_4678_ = lean_ctor_get(v_toApplicative_4676_, 1);
v___x_4679_ = lean_array_get_size(v_a_4672_);
v___x_4680_ = lean_nat_dec_lt(v_i_4674_, v___x_4679_);
if (v___x_4680_ == 0)
{
lean_object* v___x_4681_; 
lean_inc(v_toPure_4678_);
lean_dec(v_toBind_4677_);
lean_dec(v_i_4674_);
lean_dec(v_p_4673_);
lean_dec_ref(v_a_4672_);
lean_dec_ref(v_inst_4671_);
v___x_4681_ = lean_apply_2(v_toPure_4678_, lean_box(0), v_acc_4675_);
return v___x_4681_;
}
else
{
lean_object* v_stx_4682_; lean_object* v___f_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; 
v_stx_4682_ = lean_array_fget(v_a_4672_, v_i_4674_);
lean_inc(v_stx_4682_);
lean_inc(v_p_4673_);
v___f_4683_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4683_, 0, v_i_4674_);
lean_closure_set(v___f_4683_, 1, v_inst_4671_);
lean_closure_set(v___f_4683_, 2, v_a_4672_);
lean_closure_set(v___f_4683_, 3, v_p_4673_);
lean_closure_set(v___f_4683_, 4, v_acc_4675_);
lean_closure_set(v___f_4683_, 5, v_stx_4682_);
v___x_4684_ = lean_apply_1(v_p_4673_, v_stx_4682_);
v___x_4685_ = lean_apply_4(v_toBind_4677_, lean_box(0), lean_box(0), v___x_4684_, v___f_4683_);
return v___x_4685_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux(lean_object* v_m_4686_, lean_object* v_inst_4687_, lean_object* v_a_4688_, lean_object* v_p_4689_, lean_object* v_i_4690_, lean_object* v_acc_4691_){
_start:
{
lean_object* v___x_4692_; 
v___x_4692_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4687_, v_a_4688_, v_p_4689_, v_i_4690_, v_acc_4691_);
return v___x_4692_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___redArg(lean_object* v_inst_4693_, lean_object* v_a_4694_, lean_object* v_p_4695_){
_start:
{
lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; 
v___x_4696_ = lean_unsigned_to_nat(0u);
v___x_4697_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4698_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4693_, v_a_4694_, v_p_4695_, v___x_4696_, v___x_4697_);
return v___x_4698_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM(lean_object* v_m_4699_, lean_object* v_inst_4700_, lean_object* v_a_4701_, lean_object* v_p_4702_){
_start:
{
lean_object* v___x_4703_; 
v___x_4703_ = l_Array_filterSepElemsM___redArg(v_inst_4700_, v_a_4701_, v_p_4702_);
return v___x_4703_;
}
}
LEAN_EXPORT uint8_t l_Array_filterSepElems___lam__0(lean_object* v_p_4704_, lean_object* v_x_4705_){
_start:
{
lean_object* v___x_4706_; uint8_t v___x_4707_; 
v___x_4706_ = lean_apply_1(v_p_4704_, v_x_4705_);
v___x_4707_ = lean_unbox(v___x_4706_);
return v___x_4707_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems___lam__0___boxed(lean_object* v_p_4708_, lean_object* v_x_4709_){
_start:
{
uint8_t v_res_4710_; lean_object* v_r_4711_; 
v_res_4710_ = l_Array_filterSepElems___lam__0(v_p_4708_, v_x_4709_);
v_r_4711_ = lean_box(v_res_4710_);
return v_r_4711_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(lean_object* v_a_4712_, lean_object* v_p_4713_, lean_object* v_i_4714_, lean_object* v_acc_4715_){
_start:
{
lean_object* v___x_4716_; uint8_t v___x_4717_; 
v___x_4716_ = lean_array_get_size(v_a_4712_);
v___x_4717_ = lean_nat_dec_lt(v_i_4714_, v___x_4716_);
if (v___x_4717_ == 0)
{
lean_dec(v_i_4714_);
lean_dec_ref(v_p_4713_);
return v_acc_4715_;
}
else
{
lean_object* v_stx_4718_; lean_object* v___x_4719_; uint8_t v___x_4720_; 
v_stx_4718_ = lean_array_fget_borrowed(v_a_4712_, v_i_4714_);
lean_inc_ref(v_p_4713_);
lean_inc(v_stx_4718_);
v___x_4719_ = lean_apply_1(v_p_4713_, v_stx_4718_);
v___x_4720_ = lean_unbox(v___x_4719_);
if (v___x_4720_ == 0)
{
lean_object* v___x_4721_; lean_object* v___x_4722_; 
v___x_4721_ = lean_unsigned_to_nat(2u);
v___x_4722_ = lean_nat_add(v_i_4714_, v___x_4721_);
lean_dec(v_i_4714_);
v_i_4714_ = v___x_4722_;
goto _start;
}
else
{
lean_object* v___x_4724_; lean_object* v___x_4725_; uint8_t v___x_4726_; 
v___x_4724_ = lean_array_get_size(v_acc_4715_);
v___x_4725_ = lean_unsigned_to_nat(0u);
v___x_4726_ = lean_nat_dec_eq(v___x_4724_, v___x_4725_);
if (v___x_4726_ == 0)
{
uint8_t v___x_4727_; 
v___x_4727_ = lean_nat_dec_eq(v_i_4714_, v___x_4725_);
if (v___x_4727_ == 0)
{
lean_object* v___x_4728_; lean_object* v_sepStx_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; 
v___x_4728_ = lean_nat_pred(v_i_4714_);
v_sepStx_4729_ = lean_array_fget_borrowed(v_a_4712_, v___x_4728_);
lean_dec(v___x_4728_);
v___x_4730_ = lean_unsigned_to_nat(2u);
v___x_4731_ = lean_nat_add(v_i_4714_, v___x_4730_);
lean_dec(v_i_4714_);
lean_inc(v_sepStx_4729_);
v___x_4732_ = lean_array_push(v_acc_4715_, v_sepStx_4729_);
lean_inc(v_stx_4718_);
v___x_4733_ = lean_array_push(v___x_4732_, v_stx_4718_);
v_i_4714_ = v___x_4731_;
v_acc_4715_ = v___x_4733_;
goto _start;
}
else
{
lean_object* v___x_4735_; lean_object* v___x_4736_; lean_object* v___x_4737_; 
v___x_4735_ = lean_unsigned_to_nat(2u);
v___x_4736_ = lean_nat_add(v_i_4714_, v___x_4735_);
lean_dec(v_i_4714_);
lean_inc(v_stx_4718_);
v___x_4737_ = lean_array_push(v_acc_4715_, v_stx_4718_);
v_i_4714_ = v___x_4736_;
v_acc_4715_ = v___x_4737_;
goto _start;
}
}
else
{
lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; 
v___x_4739_ = lean_unsigned_to_nat(2u);
v___x_4740_ = lean_nat_add(v_i_4714_, v___x_4739_);
lean_dec(v_i_4714_);
lean_inc(v_stx_4718_);
v___x_4741_ = lean_array_push(v_acc_4715_, v_stx_4718_);
v_i_4714_ = v___x_4740_;
v_acc_4715_ = v___x_4741_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0___boxed(lean_object* v_a_4743_, lean_object* v_p_4744_, lean_object* v_i_4745_, lean_object* v_acc_4746_){
_start:
{
lean_object* v_res_4747_; 
v_res_4747_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(v_a_4743_, v_p_4744_, v_i_4745_, v_acc_4746_);
lean_dec_ref(v_a_4743_);
return v_res_4747_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(lean_object* v_a_4748_, lean_object* v_p_4749_){
_start:
{
lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; 
v___x_4750_ = lean_unsigned_to_nat(0u);
v___x_4751_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4752_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(v_a_4748_, v_p_4749_, v___x_4750_, v___x_4751_);
return v___x_4752_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0___boxed(lean_object* v_a_4753_, lean_object* v_p_4754_){
_start:
{
lean_object* v_res_4755_; 
v_res_4755_ = l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(v_a_4753_, v_p_4754_);
lean_dec_ref(v_a_4753_);
return v_res_4755_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems(lean_object* v_a_4756_, lean_object* v_p_4757_){
_start:
{
lean_object* v___f_4758_; lean_object* v___x_4759_; 
v___f_4758_ = lean_alloc_closure((void*)(l_Array_filterSepElems___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4758_, 0, v_p_4757_);
v___x_4759_ = l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(v_a_4756_, v___f_4758_);
return v___x_4759_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems___boxed(lean_object* v_a_4760_, lean_object* v_p_4761_){
_start:
{
lean_object* v_res_4762_; 
v_res_4762_ = l_Array_filterSepElems(v_a_4760_, v_p_4761_);
lean_dec_ref(v_a_4760_);
return v_res_4762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed(lean_object* v_i_4763_, lean_object* v_acc_4764_, lean_object* v_inst_4765_, lean_object* v_a_4766_, lean_object* v_f_4767_, lean_object* v_stx_4768_){
_start:
{
lean_object* v_res_4769_; 
v_res_4769_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(v_i_4763_, v_acc_4764_, v_inst_4765_, v_a_4766_, v_f_4767_, v_stx_4768_);
lean_dec(v_i_4763_);
return v_res_4769_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(lean_object* v_inst_4770_, lean_object* v_a_4771_, lean_object* v_f_4772_, lean_object* v_i_4773_, lean_object* v_acc_4774_){
_start:
{
lean_object* v_toApplicative_4775_; lean_object* v_toBind_4776_; lean_object* v_toPure_4777_; lean_object* v___x_4778_; uint8_t v___x_4779_; 
v_toApplicative_4775_ = lean_ctor_get(v_inst_4770_, 0);
v_toBind_4776_ = lean_ctor_get(v_inst_4770_, 1);
v_toPure_4777_ = lean_ctor_get(v_toApplicative_4775_, 1);
v___x_4778_ = lean_array_get_size(v_a_4771_);
v___x_4779_ = lean_nat_dec_lt(v_i_4773_, v___x_4778_);
if (v___x_4779_ == 0)
{
lean_object* v___x_4780_; 
lean_inc(v_toPure_4777_);
lean_dec(v_i_4773_);
lean_dec(v_f_4772_);
lean_dec_ref(v_a_4771_);
lean_dec_ref(v_inst_4770_);
v___x_4780_ = lean_apply_2(v_toPure_4777_, lean_box(0), v_acc_4774_);
return v___x_4780_;
}
else
{
lean_object* v_stx_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; uint8_t v___x_4785_; 
v_stx_4781_ = lean_array_fget_borrowed(v_a_4771_, v_i_4773_);
v___x_4782_ = lean_unsigned_to_nat(2u);
v___x_4783_ = lean_nat_mod(v_i_4773_, v___x_4782_);
v___x_4784_ = lean_unsigned_to_nat(0u);
v___x_4785_ = lean_nat_dec_eq(v___x_4783_, v___x_4784_);
lean_dec(v___x_4783_);
if (v___x_4785_ == 0)
{
lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; 
v___x_4786_ = lean_unsigned_to_nat(1u);
v___x_4787_ = lean_nat_add(v_i_4773_, v___x_4786_);
lean_dec(v_i_4773_);
lean_inc(v_stx_4781_);
v___x_4788_ = lean_array_push(v_acc_4774_, v_stx_4781_);
v_i_4773_ = v___x_4787_;
v_acc_4774_ = v___x_4788_;
goto _start;
}
else
{
lean_object* v___f_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; 
lean_inc(v_stx_4781_);
lean_inc(v_toBind_4776_);
lean_inc(v_f_4772_);
v___f_4790_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_4790_, 0, v_i_4773_);
lean_closure_set(v___f_4790_, 1, v_acc_4774_);
lean_closure_set(v___f_4790_, 2, v_inst_4770_);
lean_closure_set(v___f_4790_, 3, v_a_4771_);
lean_closure_set(v___f_4790_, 4, v_f_4772_);
v___x_4791_ = lean_apply_1(v_f_4772_, v_stx_4781_);
v___x_4792_ = lean_apply_4(v_toBind_4776_, lean_box(0), lean_box(0), v___x_4791_, v___f_4790_);
return v___x_4792_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(lean_object* v_i_4793_, lean_object* v_acc_4794_, lean_object* v_inst_4795_, lean_object* v_a_4796_, lean_object* v_f_4797_, lean_object* v_stx_4798_){
_start:
{
lean_object* v___x_4799_; lean_object* v___x_4800_; lean_object* v___x_4801_; lean_object* v___x_4802_; 
v___x_4799_ = lean_unsigned_to_nat(1u);
v___x_4800_ = lean_nat_add(v_i_4793_, v___x_4799_);
v___x_4801_ = lean_array_push(v_acc_4794_, v_stx_4798_);
v___x_4802_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4795_, v_a_4796_, v_f_4797_, v___x_4800_, v___x_4801_);
return v___x_4802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux(lean_object* v_m_4803_, lean_object* v_inst_4804_, lean_object* v_a_4805_, lean_object* v_f_4806_, lean_object* v_i_4807_, lean_object* v_acc_4808_){
_start:
{
lean_object* v___x_4809_; 
v___x_4809_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4804_, v_a_4805_, v_f_4806_, v_i_4807_, v_acc_4808_);
return v___x_4809_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___redArg(lean_object* v_inst_4810_, lean_object* v_a_4811_, lean_object* v_f_4812_){
_start:
{
lean_object* v___x_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; 
v___x_4813_ = lean_unsigned_to_nat(0u);
v___x_4814_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4815_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4810_, v_a_4811_, v_f_4812_, v___x_4813_, v___x_4814_);
return v___x_4815_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM(lean_object* v_m_4816_, lean_object* v_inst_4817_, lean_object* v_a_4818_, lean_object* v_f_4819_){
_start:
{
lean_object* v___x_4820_; 
v___x_4820_ = l_Array_mapSepElemsM___redArg(v_inst_4817_, v_a_4818_, v_f_4819_);
return v___x_4820_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems___lam__0(lean_object* v_f_4821_, lean_object* v_x_4822_){
_start:
{
lean_object* v___x_4823_; 
v___x_4823_ = lean_apply_1(v_f_4821_, v_x_4822_);
return v___x_4823_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(lean_object* v_a_4824_, lean_object* v_f_4825_, lean_object* v_i_4826_, lean_object* v_acc_4827_){
_start:
{
lean_object* v___x_4828_; uint8_t v___x_4829_; 
v___x_4828_ = lean_array_get_size(v_a_4824_);
v___x_4829_ = lean_nat_dec_lt(v_i_4826_, v___x_4828_);
if (v___x_4829_ == 0)
{
lean_dec(v_i_4826_);
lean_dec_ref(v_f_4825_);
return v_acc_4827_;
}
else
{
lean_object* v_stx_4830_; lean_object* v___x_4831_; lean_object* v___x_4832_; lean_object* v___x_4833_; uint8_t v___x_4834_; 
v_stx_4830_ = lean_array_fget_borrowed(v_a_4824_, v_i_4826_);
v___x_4831_ = lean_unsigned_to_nat(2u);
v___x_4832_ = lean_nat_mod(v_i_4826_, v___x_4831_);
v___x_4833_ = lean_unsigned_to_nat(0u);
v___x_4834_ = lean_nat_dec_eq(v___x_4832_, v___x_4833_);
lean_dec(v___x_4832_);
if (v___x_4834_ == 0)
{
lean_object* v___x_4835_; lean_object* v___x_4836_; lean_object* v___x_4837_; 
v___x_4835_ = lean_unsigned_to_nat(1u);
v___x_4836_ = lean_nat_add(v_i_4826_, v___x_4835_);
lean_dec(v_i_4826_);
lean_inc(v_stx_4830_);
v___x_4837_ = lean_array_push(v_acc_4827_, v_stx_4830_);
v_i_4826_ = v___x_4836_;
v_acc_4827_ = v___x_4837_;
goto _start;
}
else
{
lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; 
lean_inc_ref(v_f_4825_);
lean_inc(v_stx_4830_);
v___x_4839_ = lean_apply_1(v_f_4825_, v_stx_4830_);
v___x_4840_ = lean_unsigned_to_nat(1u);
v___x_4841_ = lean_nat_add(v_i_4826_, v___x_4840_);
lean_dec(v_i_4826_);
v___x_4842_ = lean_array_push(v_acc_4827_, v___x_4839_);
v_i_4826_ = v___x_4841_;
v_acc_4827_ = v___x_4842_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0___boxed(lean_object* v_a_4844_, lean_object* v_f_4845_, lean_object* v_i_4846_, lean_object* v_acc_4847_){
_start:
{
lean_object* v_res_4848_; 
v_res_4848_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(v_a_4844_, v_f_4845_, v_i_4846_, v_acc_4847_);
lean_dec_ref(v_a_4844_);
return v_res_4848_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(lean_object* v_a_4849_, lean_object* v_f_4850_){
_start:
{
lean_object* v___x_4851_; lean_object* v___x_4852_; lean_object* v___x_4853_; 
v___x_4851_ = lean_unsigned_to_nat(0u);
v___x_4852_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4853_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(v_a_4849_, v_f_4850_, v___x_4851_, v___x_4852_);
return v___x_4853_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0___boxed(lean_object* v_a_4854_, lean_object* v_f_4855_){
_start:
{
lean_object* v_res_4856_; 
v_res_4856_ = l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(v_a_4854_, v_f_4855_);
lean_dec_ref(v_a_4854_);
return v_res_4856_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems(lean_object* v_a_4857_, lean_object* v_f_4858_){
_start:
{
lean_object* v___f_4859_; lean_object* v___x_4860_; 
v___f_4859_ = lean_alloc_closure((void*)(l_Array_mapSepElems___lam__0), 2, 1);
lean_closure_set(v___f_4859_, 0, v_f_4858_);
v___x_4860_ = l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(v_a_4857_, v___f_4859_);
return v___x_4860_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems___boxed(lean_object* v_a_4861_, lean_object* v_f_4862_){
_start:
{
lean_object* v_res_4863_; 
v_res_4863_ = l_Array_mapSepElems(v_a_4861_, v_f_4862_);
lean_dec_ref(v_a_4861_);
return v_res_4863_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(lean_object* v_as_4864_, size_t v_i_4865_, size_t v_stop_4866_, lean_object* v_b_4867_){
_start:
{
lean_object* v___y_4869_; uint8_t v___x_4873_; 
v___x_4873_ = lean_usize_dec_eq(v_i_4865_, v_stop_4866_);
if (v___x_4873_ == 0)
{
lean_object* v_fst_4874_; uint8_t v___x_4875_; 
v_fst_4874_ = lean_ctor_get(v_b_4867_, 0);
v___x_4875_ = lean_unbox(v_fst_4874_);
if (v___x_4875_ == 0)
{
lean_object* v_snd_4876_; lean_object* v___x_4878_; uint8_t v_isShared_4879_; uint8_t v_isSharedCheck_4885_; 
v_snd_4876_ = lean_ctor_get(v_b_4867_, 1);
v_isSharedCheck_4885_ = !lean_is_exclusive(v_b_4867_);
if (v_isSharedCheck_4885_ == 0)
{
lean_object* v_unused_4886_; 
v_unused_4886_ = lean_ctor_get(v_b_4867_, 0);
lean_dec(v_unused_4886_);
v___x_4878_ = v_b_4867_;
v_isShared_4879_ = v_isSharedCheck_4885_;
goto v_resetjp_4877_;
}
else
{
lean_inc(v_snd_4876_);
lean_dec(v_b_4867_);
v___x_4878_ = lean_box(0);
v_isShared_4879_ = v_isSharedCheck_4885_;
goto v_resetjp_4877_;
}
v_resetjp_4877_:
{
uint8_t v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4883_; 
v___x_4880_ = 1;
v___x_4881_ = lean_box(v___x_4880_);
if (v_isShared_4879_ == 0)
{
lean_ctor_set(v___x_4878_, 0, v___x_4881_);
v___x_4883_ = v___x_4878_;
goto v_reusejp_4882_;
}
else
{
lean_object* v_reuseFailAlloc_4884_; 
v_reuseFailAlloc_4884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4884_, 0, v___x_4881_);
lean_ctor_set(v_reuseFailAlloc_4884_, 1, v_snd_4876_);
v___x_4883_ = v_reuseFailAlloc_4884_;
goto v_reusejp_4882_;
}
v_reusejp_4882_:
{
v___y_4869_ = v___x_4883_;
goto v___jp_4868_;
}
}
}
else
{
lean_object* v_snd_4887_; lean_object* v___x_4889_; uint8_t v_isShared_4890_; uint8_t v_isSharedCheck_4897_; 
v_snd_4887_ = lean_ctor_get(v_b_4867_, 1);
v_isSharedCheck_4897_ = !lean_is_exclusive(v_b_4867_);
if (v_isSharedCheck_4897_ == 0)
{
lean_object* v_unused_4898_; 
v_unused_4898_ = lean_ctor_get(v_b_4867_, 0);
lean_dec(v_unused_4898_);
v___x_4889_ = v_b_4867_;
v_isShared_4890_ = v_isSharedCheck_4897_;
goto v_resetjp_4888_;
}
else
{
lean_inc(v_snd_4887_);
lean_dec(v_b_4867_);
v___x_4889_ = lean_box(0);
v_isShared_4890_ = v_isSharedCheck_4897_;
goto v_resetjp_4888_;
}
v_resetjp_4888_:
{
lean_object* v___x_4891_; lean_object* v___x_4892_; lean_object* v___x_4893_; lean_object* v___x_4895_; 
v___x_4891_ = lean_array_uget_borrowed(v_as_4864_, v_i_4865_);
lean_inc(v___x_4891_);
v___x_4892_ = lean_array_push(v_snd_4887_, v___x_4891_);
v___x_4893_ = lean_box(v___x_4873_);
if (v_isShared_4890_ == 0)
{
lean_ctor_set(v___x_4889_, 1, v___x_4892_);
lean_ctor_set(v___x_4889_, 0, v___x_4893_);
v___x_4895_ = v___x_4889_;
goto v_reusejp_4894_;
}
else
{
lean_object* v_reuseFailAlloc_4896_; 
v_reuseFailAlloc_4896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4896_, 0, v___x_4893_);
lean_ctor_set(v_reuseFailAlloc_4896_, 1, v___x_4892_);
v___x_4895_ = v_reuseFailAlloc_4896_;
goto v_reusejp_4894_;
}
v_reusejp_4894_:
{
v___y_4869_ = v___x_4895_;
goto v___jp_4868_;
}
}
}
}
else
{
return v_b_4867_;
}
v___jp_4868_:
{
size_t v___x_4870_; size_t v___x_4871_; 
v___x_4870_ = ((size_t)1ULL);
v___x_4871_ = lean_usize_add(v_i_4865_, v___x_4870_);
v_i_4865_ = v___x_4871_;
v_b_4867_ = v___y_4869_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0___boxed(lean_object* v_as_4899_, lean_object* v_i_4900_, lean_object* v_stop_4901_, lean_object* v_b_4902_){
_start:
{
size_t v_i_boxed_4903_; size_t v_stop_boxed_4904_; lean_object* v_res_4905_; 
v_i_boxed_4903_ = lean_unbox_usize(v_i_4900_);
lean_dec(v_i_4900_);
v_stop_boxed_4904_ = lean_unbox_usize(v_stop_4901_);
lean_dec(v_stop_4901_);
v_res_4905_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_as_4899_, v_i_boxed_4903_, v_stop_boxed_4904_, v_b_4902_);
lean_dec_ref(v_as_4899_);
return v_res_4905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg(lean_object* v_sa_4906_){
_start:
{
lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; uint8_t v___x_4910_; 
v___x_4907_ = lean_unsigned_to_nat(0u);
v___x_4908_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_4909_ = lean_array_get_size(v_sa_4906_);
v___x_4910_ = lean_nat_dec_lt(v___x_4907_, v___x_4909_);
if (v___x_4910_ == 0)
{
return v___x_4908_;
}
else
{
lean_object* v___x_4911_; lean_object* v___x_4912_; size_t v___x_4913_; size_t v___x_4914_; lean_object* v___x_4915_; lean_object* v_snd_4916_; 
v___x_4911_ = lean_box(v___x_4910_);
v___x_4912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4912_, 0, v___x_4911_);
lean_ctor_set(v___x_4912_, 1, v___x_4908_);
v___x_4913_ = ((size_t)0ULL);
v___x_4914_ = lean_usize_of_nat(v___x_4909_);
v___x_4915_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_sa_4906_, v___x_4913_, v___x_4914_, v___x_4912_);
v_snd_4916_ = lean_ctor_get(v___x_4915_, 1);
lean_inc(v_snd_4916_);
lean_dec_ref(v___x_4915_);
return v_snd_4916_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg___boxed(lean_object* v_sa_4917_){
_start:
{
lean_object* v_res_4918_; 
v_res_4918_ = l_Lean_Syntax_SepArray_getElems___redArg(v_sa_4917_);
lean_dec_ref(v_sa_4917_);
return v_res_4918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems(lean_object* v_sep_4919_, lean_object* v_sa_4920_){
_start:
{
lean_object* v___x_4921_; 
v___x_4921_ = l_Lean_Syntax_SepArray_getElems___redArg(v_sa_4920_);
return v___x_4921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___boxed(lean_object* v_sep_4922_, lean_object* v_sa_4923_){
_start:
{
lean_object* v_res_4924_; 
v_res_4924_ = l_Lean_Syntax_SepArray_getElems(v_sep_4922_, v_sa_4923_);
lean_dec_ref(v_sa_4923_);
lean_dec_ref(v_sep_4922_);
return v_res_4924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object* v_sa_4925_){
_start:
{
lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; uint8_t v___x_4929_; 
v___x_4926_ = lean_unsigned_to_nat(0u);
v___x_4927_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_4928_ = lean_array_get_size(v_sa_4925_);
v___x_4929_ = lean_nat_dec_lt(v___x_4926_, v___x_4928_);
if (v___x_4929_ == 0)
{
return v___x_4927_;
}
else
{
lean_object* v___x_4930_; lean_object* v___x_4931_; size_t v___x_4932_; size_t v___x_4933_; lean_object* v___x_4934_; lean_object* v_snd_4935_; 
v___x_4930_ = lean_box(v___x_4929_);
v___x_4931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4931_, 0, v___x_4930_);
lean_ctor_set(v___x_4931_, 1, v___x_4927_);
v___x_4932_ = ((size_t)0ULL);
v___x_4933_ = lean_usize_of_nat(v___x_4928_);
v___x_4934_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_sa_4925_, v___x_4932_, v___x_4933_, v___x_4931_);
v_snd_4935_ = lean_ctor_get(v___x_4934_, 1);
lean_inc(v_snd_4935_);
lean_dec_ref(v___x_4934_);
return v_snd_4935_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg___boxed(lean_object* v_sa_4936_){
_start:
{
lean_object* v_res_4937_; 
v_res_4937_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_sa_4936_);
lean_dec_ref(v_sa_4936_);
return v_res_4937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems(lean_object* v_k_4938_, lean_object* v_sep_4939_, lean_object* v_sa_4940_){
_start:
{
lean_object* v___x_4941_; 
v___x_4941_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_sa_4940_);
return v___x_4941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___boxed(lean_object* v_k_4942_, lean_object* v_sep_4943_, lean_object* v_sa_4944_){
_start:
{
lean_object* v_res_4945_; 
v_res_4945_ = l_Lean_Syntax_TSepArray_getElems(v_k_4942_, v_sep_4943_, v_sa_4944_);
lean_dec_ref(v_sa_4944_);
lean_dec_ref(v_sep_4943_);
lean_dec(v_k_4942_);
return v_res_4945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___redArg(lean_object* v_sep_4946_, lean_object* v_sa_4947_, lean_object* v_e_4948_){
_start:
{
lean_object* v___x_4949_; lean_object* v___x_4950_; uint8_t v___x_4951_; 
v___x_4949_ = lean_array_get_size(v_sa_4947_);
v___x_4950_ = lean_unsigned_to_nat(0u);
v___x_4951_ = lean_nat_dec_eq(v___x_4949_, v___x_4950_);
if (v___x_4951_ == 0)
{
lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; 
v___x_4952_ = l_Lean_mkAtom(v_sep_4946_);
v___x_4953_ = lean_array_push(v_sa_4947_, v___x_4952_);
v___x_4954_ = lean_array_push(v___x_4953_, v_e_4948_);
return v___x_4954_;
}
else
{
lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; 
lean_dec_ref(v_sa_4947_);
lean_dec_ref(v_sep_4946_);
v___x_4955_ = lean_unsigned_to_nat(1u);
v___x_4956_ = lean_mk_empty_array_with_capacity(v___x_4955_);
v___x_4957_ = lean_array_push(v___x_4956_, v_e_4948_);
return v___x_4957_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push(lean_object* v_k_4958_, lean_object* v_sep_4959_, lean_object* v_sa_4960_, lean_object* v_e_4961_){
_start:
{
lean_object* v___x_4962_; 
v___x_4962_ = l_Lean_Syntax_TSepArray_push___redArg(v_sep_4959_, v_sa_4960_, v_e_4961_);
return v___x_4962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___boxed(lean_object* v_k_4963_, lean_object* v_sep_4964_, lean_object* v_sa_4965_, lean_object* v_e_4966_){
_start:
{
lean_object* v_res_4967_; 
v_res_4967_ = l_Lean_Syntax_TSepArray_push(v_k_4963_, v_sep_4964_, v_sa_4965_, v_e_4966_);
lean_dec(v_k_4963_);
return v_res_4967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg(){
_start:
{
lean_object* v___x_4969_; 
v___x_4969_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
return v___x_4969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg___boxed(lean_object* v___dummy_4970_){
_start:
{
lean_object* v_res_4971_; 
v_res_4971_ = l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
return v_res_4971_;
}
}
static lean_object* _init_l_Lean_Syntax_instEmptyCollectionSepArray___closed__0(void){
_start:
{
lean_object* v___x_4972_; 
v___x_4972_ = l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
return v___x_4972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray(lean_object* v_sep_4973_){
_start:
{
lean_object* v___x_4974_; 
v___x_4974_ = lean_obj_once(&l_Lean_Syntax_instEmptyCollectionSepArray___closed__0, &l_Lean_Syntax_instEmptyCollectionSepArray___closed__0_once, _init_l_Lean_Syntax_instEmptyCollectionSepArray___closed__0);
return v___x_4974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___boxed(lean_object* v_sep_4975_){
_start:
{
lean_object* v_res_4976_; 
v_res_4976_ = l_Lean_Syntax_instEmptyCollectionSepArray(v_sep_4975_);
lean_dec_ref(v_sep_4975_);
return v_res_4976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg(){
_start:
{
lean_object* v___x_4978_; 
v___x_4978_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
return v___x_4978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg___boxed(lean_object* v___dummy_4979_){
_start:
{
lean_object* v_res_4980_; 
v_res_4980_ = l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
return v_res_4980_;
}
}
static lean_object* _init_l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0(void){
_start:
{
lean_object* v___x_4981_; 
v___x_4981_ = l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
return v___x_4981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray(lean_object* v_sep_4982_, lean_object* v_k_4983_){
_start:
{
lean_object* v___x_4984_; 
v___x_4984_ = lean_obj_once(&l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0, &l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0_once, _init_l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0);
return v___x_4984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___boxed(lean_object* v_sep_4985_, lean_object* v_k_4986_){
_start:
{
lean_object* v_res_4987_; 
v_res_4987_ = l_Lean_Syntax_instEmptyCollectionTSepArray(v_sep_4985_, v_k_4986_);
lean_dec_ref(v_k_4986_);
lean_dec(v_sep_4985_);
return v_res_4987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(lean_object* v_v_4988_){
_start:
{
lean_inc_ref(v_v_4988_);
return v_v_4988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0___boxed(lean_object* v_v_4989_){
_start:
{
lean_object* v_res_4990_; 
v_res_4990_ = l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(v_v_4989_);
lean_dec_ref(v_v_4989_);
return v_res_4990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg(){
_start:
{
lean_object* v___f_4993_; 
v___f_4993_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0));
return v___f_4993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___boxed(lean_object* v___dummy_4994_){
_start:
{
lean_object* v_res_4995_; 
v_res_4995_ = l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg();
return v_res_4995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray(lean_object* v_k_4996_, lean_object* v_sep_4997_){
_start:
{
lean_object* v___f_4998_; 
v___f_4998_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0));
return v___f_4998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___boxed(lean_object* v_k_4999_, lean_object* v_sep_5000_){
_start:
{
lean_object* v_res_5001_; 
v_res_5001_ = l_Lean_Syntax_instCoeOutTSepArraySepArray(v_k_4999_, v_sep_5000_);
lean_dec_ref(v_sep_5000_);
lean_dec(v_k_4999_);
return v_res_5001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArrayTSyntaxArray(lean_object* v_k_5002_, lean_object* v_sep_5003_){
_start:
{
lean_object* v___x_5004_; 
v___x_5004_ = lean_alloc_closure((void*)(l_Lean_Syntax_TSepArray_getElems___boxed), 3, 2);
lean_closure_set(v___x_5004_, 0, v_k_5002_);
lean_closure_set(v___x_5004_, 1, v_sep_5003_);
return v___x_5004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0(lean_object* v_inst_5005_, lean_object* v_x_5006_){
_start:
{
lean_object* v___x_5007_; 
v___x_5007_ = lean_apply_1(v_inst_5005_, v_x_5006_);
return v___x_5007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1(lean_object* v___f_5008_, lean_object* v_a_5009_){
_start:
{
lean_object* v___x_5010_; size_t v_sz_5011_; size_t v___x_5012_; lean_object* v___x_5013_; 
v___x_5010_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v_sz_5011_ = lean_array_size(v_a_5009_);
v___x_5012_ = ((size_t)0ULL);
v___x_5013_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5010_, v___f_5008_, v_sz_5011_, v___x_5012_, v_a_5009_);
return v___x_5013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(lean_object* v_inst_5014_){
_start:
{
lean_object* v___f_5015_; lean_object* v___f_5016_; 
v___f_5015_ = lean_alloc_closure((void*)(l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5015_, 0, v_inst_5014_);
v___f_5016_ = lean_alloc_closure((void*)(l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1), 2, 1);
lean_closure_set(v___f_5016_, 0, v___f_5015_);
return v___f_5016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(lean_object* v_k_5017_, lean_object* v_k_x27_5018_, lean_object* v_inst_5019_){
_start:
{
lean_object* v___x_5020_; 
v___x_5020_ = l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(v_inst_5019_);
return v___x_5020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___boxed(lean_object* v_k_5021_, lean_object* v_k_x27_5022_, lean_object* v_inst_5023_){
_start:
{
lean_object* v_res_5024_; 
v_res_5024_ = l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(v_k_5021_, v_k_x27_5022_, v_inst_5023_);
lean_dec(v_k_x27_5022_);
lean_dec(v_k_5021_);
return v_res_5024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(lean_object* v_a_5025_){
_start:
{
lean_inc_ref(v_a_5025_);
return v_a_5025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0___boxed(lean_object* v_a_5026_){
_start:
{
lean_object* v_res_5027_; 
v_res_5027_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(v_a_5026_);
lean_dec_ref(v_a_5026_);
return v_res_5027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg(){
_start:
{
lean_object* v___f_5030_; 
v___f_5030_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0));
return v___f_5030_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___boxed(lean_object* v___dummy_5031_){
_start:
{
lean_object* v_res_5032_; 
v_res_5032_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg();
return v_res_5032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray(lean_object* v_k_5033_){
_start:
{
lean_object* v___f_5034_; 
v___f_5034_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0));
return v___f_5034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___boxed(lean_object* v_k_5035_){
_start:
{
lean_object* v_res_5036_; 
v_res_5036_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray(v_k_5035_);
lean_dec(v_k_5035_);
return v_res_5036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0(lean_object* v_id_5043_){
_start:
{
lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; 
v___x_5044_ = ((lean_object*)(l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1));
v___x_5045_ = lean_box(2);
v___x_5046_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__2));
v___x_5047_ = lean_unsigned_to_nat(2u);
v___x_5048_ = lean_mk_empty_array_with_capacity(v___x_5047_);
v___x_5049_ = lean_array_push(v___x_5048_, v_id_5043_);
v___x_5050_ = lean_array_push(v___x_5049_, v___x_5046_);
v___x_5051_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5051_, 0, v___x_5045_);
lean_ctor_set(v___x_5051_, 1, v___x_5044_);
lean_ctor_set(v___x_5051_, 2, v___x_5050_);
return v___x_5051_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_5055_; lean_object* v___x_5056_; 
v___x_5055_ = 123;
v___x_5056_ = lean_box_uint32(v___x_5055_);
return v___x_5056_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(lean_object* v_s_5057_, lean_object* v_i_5058_){
_start:
{
lean_object* v___x_5059_; 
v___x_5059_ = l_Lean_Syntax_decodeQuotedChar(v_s_5057_, v_i_5058_);
if (lean_obj_tag(v___x_5059_) == 0)
{
uint32_t v_c_5060_; uint32_t v___x_5061_; uint8_t v___x_5062_; 
v_c_5060_ = lean_string_utf8_get(v_s_5057_, v_i_5058_);
v___x_5061_ = 123;
v___x_5062_ = lean_uint32_dec_eq(v_c_5060_, v___x_5061_);
if (v___x_5062_ == 0)
{
return v___x_5059_;
}
else
{
lean_object* v_i_5063_; lean_object* v___x_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; 
v_i_5063_ = lean_string_utf8_next(v_s_5057_, v_i_5058_);
v___x_5064_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1;
v___x_5065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5065_, 0, v___x_5064_);
lean_ctor_set(v___x_5065_, 1, v_i_5063_);
v___x_5066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5066_, 0, v___x_5065_);
return v___x_5066_;
}
}
else
{
return v___x_5059_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed(lean_object* v_s_5067_, lean_object* v_i_5068_){
_start:
{
lean_object* v_res_5069_; 
v_res_5069_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(v_s_5067_, v_i_5068_);
lean_dec(v_i_5068_);
lean_dec_ref(v_s_5067_);
return v_res_5069_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(lean_object* v_s_5070_, lean_object* v_i_5071_, lean_object* v_acc_5072_){
_start:
{
uint32_t v_c_5073_; uint32_t v___x_5074_; uint8_t v___x_5075_; 
v_c_5073_ = lean_string_utf8_get(v_s_5070_, v_i_5071_);
v___x_5074_ = 34;
v___x_5075_ = lean_uint32_dec_eq(v_c_5073_, v___x_5074_);
if (v___x_5075_ == 0)
{
uint32_t v___x_5076_; uint8_t v___x_5077_; 
v___x_5076_ = 123;
v___x_5077_ = lean_uint32_dec_eq(v_c_5073_, v___x_5076_);
if (v___x_5077_ == 0)
{
lean_object* v_i_5078_; uint8_t v___x_5079_; 
v_i_5078_ = lean_string_utf8_next(v_s_5070_, v_i_5071_);
lean_dec(v_i_5071_);
v___x_5079_ = lean_string_utf8_at_end(v_s_5070_, v_i_5078_);
if (v___x_5079_ == 0)
{
uint32_t v___x_5080_; uint8_t v___x_5081_; 
v___x_5080_ = 92;
v___x_5081_ = lean_uint32_dec_eq(v_c_5073_, v___x_5080_);
if (v___x_5081_ == 0)
{
lean_object* v___x_5082_; 
v___x_5082_ = lean_string_push(v_acc_5072_, v_c_5073_);
v_i_5071_ = v_i_5078_;
v_acc_5072_ = v___x_5082_;
goto _start;
}
else
{
lean_object* v___x_5084_; 
v___x_5084_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(v_s_5070_, v_i_5078_);
if (lean_obj_tag(v___x_5084_) == 1)
{
lean_object* v_val_5085_; lean_object* v_fst_5086_; lean_object* v_snd_5087_; uint32_t v___x_5088_; lean_object* v___x_5089_; 
lean_dec(v_i_5078_);
v_val_5085_ = lean_ctor_get(v___x_5084_, 0);
lean_inc(v_val_5085_);
lean_dec_ref_known(v___x_5084_, 1);
v_fst_5086_ = lean_ctor_get(v_val_5085_, 0);
lean_inc(v_fst_5086_);
v_snd_5087_ = lean_ctor_get(v_val_5085_, 1);
lean_inc(v_snd_5087_);
lean_dec(v_val_5085_);
v___x_5088_ = lean_unbox_uint32(v_fst_5086_);
lean_dec(v_fst_5086_);
v___x_5089_ = lean_string_push(v_acc_5072_, v___x_5088_);
v_i_5071_ = v_snd_5087_;
v_acc_5072_ = v___x_5089_;
goto _start;
}
else
{
lean_object* v___x_5091_; 
lean_dec(v___x_5084_);
lean_inc_ref(v_s_5070_);
v___x_5091_ = l_Lean_Syntax_decodeStringGap(v_s_5070_, v_i_5078_);
lean_dec(v_i_5078_);
if (lean_obj_tag(v___x_5091_) == 1)
{
lean_object* v_val_5092_; 
v_val_5092_ = lean_ctor_get(v___x_5091_, 0);
lean_inc(v_val_5092_);
lean_dec_ref_known(v___x_5091_, 1);
v_i_5071_ = v_val_5092_;
goto _start;
}
else
{
lean_object* v___x_5094_; 
lean_dec(v___x_5091_);
lean_dec_ref(v_acc_5072_);
lean_dec_ref(v_s_5070_);
v___x_5094_ = lean_box(0);
return v___x_5094_;
}
}
}
}
else
{
lean_object* v___x_5095_; 
lean_dec(v_i_5078_);
lean_dec_ref(v_acc_5072_);
lean_dec_ref(v_s_5070_);
v___x_5095_ = lean_box(0);
return v___x_5095_;
}
}
else
{
lean_object* v___x_5096_; 
lean_dec(v_i_5071_);
lean_dec_ref(v_s_5070_);
v___x_5096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5096_, 0, v_acc_5072_);
return v___x_5096_;
}
}
else
{
lean_object* v___x_5097_; 
lean_dec(v_i_5071_);
lean_dec_ref(v_s_5070_);
v___x_5097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5097_, 0, v_acc_5072_);
return v___x_5097_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(lean_object* v_s_5098_){
_start:
{
lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; 
v___x_5099_ = lean_unsigned_to_nat(1u);
v___x_5100_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_5101_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(v_s_5098_, v___x_5099_, v___x_5100_);
return v___x_5101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f(lean_object* v_stx_5105_){
_start:
{
lean_object* v___x_5106_; lean_object* v___x_5107_; 
v___x_5106_ = ((lean_object*)(l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__1));
v___x_5107_ = l_Lean_Syntax_isLit_x3f(v___x_5106_, v_stx_5105_);
if (lean_obj_tag(v___x_5107_) == 0)
{
return v___x_5107_;
}
else
{
lean_object* v_val_5108_; lean_object* v___x_5109_; 
v_val_5108_ = lean_ctor_get(v___x_5107_, 0);
lean_inc(v_val_5108_);
lean_dec_ref_known(v___x_5107_, 1);
v___x_5109_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(v_val_5108_);
return v___x_5109_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f___boxed(lean_object* v_stx_5110_){
_start:
{
lean_object* v_res_5111_; 
v_res_5111_ = l_Lean_Syntax_isInterpolatedStrLit_x3f(v_stx_5110_);
lean_dec(v_stx_5110_);
return v_res_5111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs(lean_object* v_stx_5112_){
_start:
{
lean_object* v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; uint8_t v___x_5117_; 
v___x_5113_ = l_Lean_Syntax_getArgs(v_stx_5112_);
v___x_5114_ = lean_unsigned_to_nat(0u);
v___x_5115_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_5116_ = lean_array_get_size(v___x_5113_);
v___x_5117_ = lean_nat_dec_lt(v___x_5114_, v___x_5116_);
if (v___x_5117_ == 0)
{
lean_dec_ref(v___x_5113_);
return v___x_5115_;
}
else
{
lean_object* v___x_5118_; lean_object* v___x_5119_; size_t v___x_5120_; size_t v___x_5121_; lean_object* v___x_5122_; lean_object* v_snd_5123_; 
v___x_5118_ = lean_box(v___x_5117_);
v___x_5119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5119_, 0, v___x_5118_);
lean_ctor_set(v___x_5119_, 1, v___x_5115_);
v___x_5120_ = ((size_t)0ULL);
v___x_5121_ = lean_usize_of_nat(v___x_5116_);
v___x_5122_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v___x_5113_, v___x_5120_, v___x_5121_, v___x_5119_);
lean_dec_ref(v___x_5113_);
v_snd_5123_ = lean_ctor_get(v___x_5122_, 1);
lean_inc(v_snd_5123_);
lean_dec_ref(v___x_5122_);
return v_snd_5123_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs___boxed(lean_object* v_stx_5124_){
_start:
{
lean_object* v_res_5125_; 
v_res_5125_ = l_Lean_Syntax_getSepArgs(v_stx_5124_);
lean_dec(v_stx_5124_);
return v_res_5125_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(lean_object* v_mkAppend_5126_, lean_object* v_mkElem_5127_, lean_object* v_mkLit_5128_, lean_object* v_as_5129_, size_t v_sz_5130_, size_t v_i_5131_, lean_object* v_b_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_){
_start:
{
lean_object* v_a_5136_; lean_object* v_a_5137_; lean_object* v_elem_5142_; lean_object* v___y_5143_; lean_object* v___y_5144_; uint8_t v___x_5149_; 
v___x_5149_ = lean_usize_dec_lt(v_i_5131_, v_sz_5130_);
if (v___x_5149_ == 0)
{
lean_object* v___x_5150_; 
lean_dec_ref(v_mkLit_5128_);
lean_dec_ref(v_mkElem_5127_);
lean_dec_ref(v_mkAppend_5126_);
v___x_5150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5150_, 0, v_b_5132_);
lean_ctor_set(v___x_5150_, 1, v___y_5134_);
return v___x_5150_;
}
else
{
lean_object* v_a_5151_; lean_object* v___x_5152_; 
v_a_5151_ = lean_array_uget_borrowed(v_as_5129_, v_i_5131_);
v___x_5152_ = l_Lean_Syntax_isInterpolatedStrLit_x3f(v_a_5151_);
if (lean_obj_tag(v___x_5152_) == 0)
{
lean_object* v_methods_5153_; lean_object* v_quotContext_5154_; lean_object* v_currMacroScope_5155_; lean_object* v_currRecDepth_5156_; lean_object* v_maxRecDepth_5157_; lean_object* v_ref_5158_; lean_object* v_ref_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; 
v_methods_5153_ = lean_ctor_get(v___y_5133_, 0);
v_quotContext_5154_ = lean_ctor_get(v___y_5133_, 1);
v_currMacroScope_5155_ = lean_ctor_get(v___y_5133_, 2);
v_currRecDepth_5156_ = lean_ctor_get(v___y_5133_, 3);
v_maxRecDepth_5157_ = lean_ctor_get(v___y_5133_, 4);
v_ref_5158_ = lean_ctor_get(v___y_5133_, 5);
v_ref_5159_ = l_Lean_replaceRef(v_a_5151_, v_ref_5158_);
lean_inc(v_maxRecDepth_5157_);
lean_inc(v_currRecDepth_5156_);
lean_inc(v_currMacroScope_5155_);
lean_inc(v_quotContext_5154_);
lean_inc(v_methods_5153_);
v___x_5160_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5160_, 0, v_methods_5153_);
lean_ctor_set(v___x_5160_, 1, v_quotContext_5154_);
lean_ctor_set(v___x_5160_, 2, v_currMacroScope_5155_);
lean_ctor_set(v___x_5160_, 3, v_currRecDepth_5156_);
lean_ctor_set(v___x_5160_, 4, v_maxRecDepth_5157_);
lean_ctor_set(v___x_5160_, 5, v_ref_5159_);
lean_inc_ref(v_mkElem_5127_);
lean_inc(v_a_5151_);
v___x_5161_ = lean_apply_3(v_mkElem_5127_, v_a_5151_, v___x_5160_, v___y_5134_);
if (lean_obj_tag(v___x_5161_) == 0)
{
lean_object* v_a_5162_; lean_object* v_a_5163_; 
v_a_5162_ = lean_ctor_get(v___x_5161_, 0);
lean_inc(v_a_5162_);
v_a_5163_ = lean_ctor_get(v___x_5161_, 1);
lean_inc(v_a_5163_);
lean_dec_ref_known(v___x_5161_, 2);
v_elem_5142_ = v_a_5162_;
v___y_5143_ = v___y_5133_;
v___y_5144_ = v_a_5163_;
goto v___jp_5141_;
}
else
{
lean_dec(v_b_5132_);
lean_dec_ref(v_mkLit_5128_);
lean_dec_ref(v_mkElem_5127_);
lean_dec_ref(v_mkAppend_5126_);
return v___x_5161_;
}
}
else
{
lean_object* v_val_5164_; uint8_t v___x_5165_; 
v_val_5164_ = lean_ctor_get(v___x_5152_, 0);
lean_inc_n(v_val_5164_, 2);
lean_dec_ref_known(v___x_5152_, 1);
v___x_5165_ = lean_string_isempty(v_val_5164_);
if (v___x_5165_ == 0)
{
lean_object* v_methods_5166_; lean_object* v_quotContext_5167_; lean_object* v_currMacroScope_5168_; lean_object* v_currRecDepth_5169_; lean_object* v_maxRecDepth_5170_; lean_object* v_ref_5171_; lean_object* v_ref_5172_; lean_object* v___x_5173_; lean_object* v___x_5174_; 
v_methods_5166_ = lean_ctor_get(v___y_5133_, 0);
v_quotContext_5167_ = lean_ctor_get(v___y_5133_, 1);
v_currMacroScope_5168_ = lean_ctor_get(v___y_5133_, 2);
v_currRecDepth_5169_ = lean_ctor_get(v___y_5133_, 3);
v_maxRecDepth_5170_ = lean_ctor_get(v___y_5133_, 4);
v_ref_5171_ = lean_ctor_get(v___y_5133_, 5);
v_ref_5172_ = l_Lean_replaceRef(v_a_5151_, v_ref_5171_);
lean_inc(v_maxRecDepth_5170_);
lean_inc(v_currRecDepth_5169_);
lean_inc(v_currMacroScope_5168_);
lean_inc(v_quotContext_5167_);
lean_inc(v_methods_5166_);
v___x_5173_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5173_, 0, v_methods_5166_);
lean_ctor_set(v___x_5173_, 1, v_quotContext_5167_);
lean_ctor_set(v___x_5173_, 2, v_currMacroScope_5168_);
lean_ctor_set(v___x_5173_, 3, v_currRecDepth_5169_);
lean_ctor_set(v___x_5173_, 4, v_maxRecDepth_5170_);
lean_ctor_set(v___x_5173_, 5, v_ref_5172_);
lean_inc_ref(v_mkLit_5128_);
v___x_5174_ = lean_apply_3(v_mkLit_5128_, v_val_5164_, v___x_5173_, v___y_5134_);
if (lean_obj_tag(v___x_5174_) == 0)
{
lean_object* v_a_5175_; lean_object* v_a_5176_; 
v_a_5175_ = lean_ctor_get(v___x_5174_, 0);
lean_inc(v_a_5175_);
v_a_5176_ = lean_ctor_get(v___x_5174_, 1);
lean_inc(v_a_5176_);
lean_dec_ref_known(v___x_5174_, 2);
v_elem_5142_ = v_a_5175_;
v___y_5143_ = v___y_5133_;
v___y_5144_ = v_a_5176_;
goto v___jp_5141_;
}
else
{
lean_dec(v_b_5132_);
lean_dec_ref(v_mkLit_5128_);
lean_dec_ref(v_mkElem_5127_);
lean_dec_ref(v_mkAppend_5126_);
return v___x_5174_;
}
}
else
{
lean_dec(v_val_5164_);
v_a_5136_ = v_b_5132_;
v_a_5137_ = v___y_5134_;
goto v___jp_5135_;
}
}
}
v___jp_5135_:
{
size_t v___x_5138_; size_t v___x_5139_; 
v___x_5138_ = ((size_t)1ULL);
v___x_5139_ = lean_usize_add(v_i_5131_, v___x_5138_);
v_i_5131_ = v___x_5139_;
v_b_5132_ = v_a_5136_;
v___y_5134_ = v_a_5137_;
goto _start;
}
v___jp_5141_:
{
uint8_t v___x_5145_; 
v___x_5145_ = l_Lean_Syntax_isMissing(v_b_5132_);
if (v___x_5145_ == 0)
{
lean_object* v___x_5146_; 
lean_inc_ref(v_mkAppend_5126_);
lean_inc_ref(v___y_5143_);
v___x_5146_ = lean_apply_4(v_mkAppend_5126_, v_b_5132_, v_elem_5142_, v___y_5143_, v___y_5144_);
if (lean_obj_tag(v___x_5146_) == 0)
{
lean_object* v_a_5147_; lean_object* v_a_5148_; 
v_a_5147_ = lean_ctor_get(v___x_5146_, 0);
lean_inc(v_a_5147_);
v_a_5148_ = lean_ctor_get(v___x_5146_, 1);
lean_inc(v_a_5148_);
lean_dec_ref_known(v___x_5146_, 2);
v_a_5136_ = v_a_5147_;
v_a_5137_ = v_a_5148_;
goto v___jp_5135_;
}
else
{
lean_dec_ref(v_mkLit_5128_);
lean_dec_ref(v_mkElem_5127_);
lean_dec_ref(v_mkAppend_5126_);
return v___x_5146_;
}
}
else
{
lean_dec(v_b_5132_);
v_a_5136_ = v_elem_5142_;
v_a_5137_ = v___y_5144_;
goto v___jp_5135_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0___boxed(lean_object* v_mkAppend_5177_, lean_object* v_mkElem_5178_, lean_object* v_mkLit_5179_, lean_object* v_as_5180_, lean_object* v_sz_5181_, lean_object* v_i_5182_, lean_object* v_b_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_){
_start:
{
size_t v_sz_boxed_5186_; size_t v_i_boxed_5187_; lean_object* v_res_5188_; 
v_sz_boxed_5186_ = lean_unbox_usize(v_sz_5181_);
lean_dec(v_sz_5181_);
v_i_boxed_5187_ = lean_unbox_usize(v_i_5182_);
lean_dec(v_i_5182_);
v_res_5188_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(v_mkAppend_5177_, v_mkElem_5178_, v_mkLit_5179_, v_as_5180_, v_sz_boxed_5186_, v_i_boxed_5187_, v_b_5183_, v___y_5184_, v___y_5185_);
lean_dec_ref(v___y_5184_);
lean_dec_ref(v_as_5180_);
return v_res_5188_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks(lean_object* v_chunks_5189_, lean_object* v_mkAppend_5190_, lean_object* v_mkElem_5191_, lean_object* v_mkLit_5192_, lean_object* v_a_5193_, lean_object* v_a_5194_){
_start:
{
lean_object* v_result_5195_; size_t v_sz_5196_; size_t v___x_5197_; lean_object* v___x_5198_; 
v_result_5195_ = lean_box(0);
v_sz_5196_ = lean_array_size(v_chunks_5189_);
v___x_5197_ = ((size_t)0ULL);
lean_inc_ref(v_mkLit_5192_);
v___x_5198_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(v_mkAppend_5190_, v_mkElem_5191_, v_mkLit_5192_, v_chunks_5189_, v_sz_5196_, v___x_5197_, v_result_5195_, v_a_5193_, v_a_5194_);
if (lean_obj_tag(v___x_5198_) == 0)
{
lean_object* v_a_5199_; lean_object* v_a_5200_; uint8_t v___x_5201_; 
v_a_5199_ = lean_ctor_get(v___x_5198_, 0);
v_a_5200_ = lean_ctor_get(v___x_5198_, 1);
v___x_5201_ = l_Lean_Syntax_isMissing(v_a_5199_);
if (v___x_5201_ == 0)
{
lean_dec_ref(v_mkLit_5192_);
return v___x_5198_;
}
else
{
lean_object* v___x_5202_; lean_object* v___x_5203_; 
lean_inc(v_a_5200_);
lean_dec_ref_known(v___x_5198_, 2);
v___x_5202_ = ((lean_object*)(l_Lean_versionString___closed__0));
lean_inc_ref(v_a_5193_);
v___x_5203_ = lean_apply_3(v_mkLit_5192_, v___x_5202_, v_a_5193_, v_a_5200_);
return v___x_5203_;
}
}
else
{
lean_dec_ref(v_mkLit_5192_);
return v___x_5198_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks___boxed(lean_object* v_chunks_5204_, lean_object* v_mkAppend_5205_, lean_object* v_mkElem_5206_, lean_object* v_mkLit_5207_, lean_object* v_a_5208_, lean_object* v_a_5209_){
_start:
{
lean_object* v_res_5210_; 
v_res_5210_ = l_Lean_TSyntax_expandInterpolatedStrChunks(v_chunks_5204_, v_mkAppend_5205_, v_mkElem_5206_, v_mkLit_5207_, v_a_5208_, v_a_5209_);
lean_dec_ref(v_a_5208_);
lean_dec_ref(v_chunks_5204_);
return v_res_5210_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0(lean_object* v_a_5215_, lean_object* v_b_5216_, lean_object* v___y_5217_, lean_object* v___y_5218_){
_start:
{
lean_object* v_ref_5219_; uint8_t v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5222_; lean_object* v___x_5223_; lean_object* v___x_5224_; lean_object* v___x_5225_; lean_object* v___x_5226_; 
v_ref_5219_ = lean_ctor_get(v___y_5217_, 5);
v___x_5220_ = 0;
v___x_5221_ = l_Lean_SourceInfo_fromRef(v_ref_5219_, v___x_5220_);
v___x_5222_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__1));
v___x_5223_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__2));
lean_inc(v___x_5221_);
v___x_5224_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5224_, 0, v___x_5221_);
lean_ctor_set(v___x_5224_, 1, v___x_5223_);
v___x_5225_ = l_Lean_Syntax_node3(v___x_5221_, v___x_5222_, v_a_5215_, v___x_5224_, v_b_5216_);
v___x_5226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5226_, 0, v___x_5225_);
lean_ctor_set(v___x_5226_, 1, v___y_5218_);
return v___x_5226_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0___boxed(lean_object* v_a_5227_, lean_object* v_b_5228_, lean_object* v___y_5229_, lean_object* v___y_5230_){
_start:
{
lean_object* v_res_5231_; 
v_res_5231_ = l_Lean_TSyntax_expandInterpolatedStr___lam__0(v_a_5227_, v_b_5228_, v___y_5229_, v___y_5230_);
lean_dec_ref(v___y_5229_);
return v_res_5231_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1(lean_object* v_ofInterpFn_5232_, lean_object* v_a_5233_, lean_object* v___y_5234_, lean_object* v___y_5235_){
_start:
{
lean_object* v_ref_5236_; uint8_t v___x_5237_; lean_object* v___x_5238_; lean_object* v___x_5239_; lean_object* v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; 
v_ref_5236_ = lean_ctor_get(v___y_5234_, 5);
v___x_5237_ = 0;
v___x_5238_ = l_Lean_SourceInfo_fromRef(v_ref_5236_, v___x_5237_);
v___x_5239_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_5240_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
lean_inc(v___x_5238_);
v___x_5241_ = l_Lean_Syntax_node1(v___x_5238_, v___x_5240_, v_a_5233_);
v___x_5242_ = l_Lean_Syntax_node2(v___x_5238_, v___x_5239_, v_ofInterpFn_5232_, v___x_5241_);
v___x_5243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5243_, 0, v___x_5242_);
lean_ctor_set(v___x_5243_, 1, v___y_5235_);
return v___x_5243_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed(lean_object* v_ofInterpFn_5244_, lean_object* v_a_5245_, lean_object* v___y_5246_, lean_object* v___y_5247_){
_start:
{
lean_object* v_res_5248_; 
v_res_5248_ = l_Lean_TSyntax_expandInterpolatedStr___lam__1(v_ofInterpFn_5244_, v_a_5245_, v___y_5246_, v___y_5247_);
lean_dec_ref(v___y_5246_);
return v_res_5248_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2(lean_object* v_ofLitFn_5249_, lean_object* v_s_5250_, lean_object* v___y_5251_, lean_object* v___y_5252_){
_start:
{
lean_object* v_ref_5253_; uint8_t v___x_5254_; lean_object* v___x_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; lean_object* v___x_5262_; 
v_ref_5253_ = lean_ctor_get(v___y_5251_, 5);
v___x_5254_ = 0;
v___x_5255_ = l_Lean_SourceInfo_fromRef(v_ref_5253_, v___x_5254_);
v___x_5256_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_5257_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_5258_ = lean_box(2);
v___x_5259_ = l_Lean_Syntax_mkStrLit(v_s_5250_, v___x_5258_);
lean_inc(v___x_5255_);
v___x_5260_ = l_Lean_Syntax_node1(v___x_5255_, v___x_5257_, v___x_5259_);
v___x_5261_ = l_Lean_Syntax_node2(v___x_5255_, v___x_5256_, v_ofLitFn_5249_, v___x_5260_);
v___x_5262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5262_, 0, v___x_5261_);
lean_ctor_set(v___x_5262_, 1, v___y_5252_);
return v___x_5262_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed(lean_object* v_ofLitFn_5263_, lean_object* v_s_5264_, lean_object* v___y_5265_, lean_object* v___y_5266_){
_start:
{
lean_object* v_res_5267_; 
v_res_5267_ = l_Lean_TSyntax_expandInterpolatedStr___lam__2(v_ofLitFn_5263_, v_s_5264_, v___y_5265_, v___y_5266_);
lean_dec_ref(v___y_5265_);
return v_res_5267_;
}
}
static lean_object* _init_l_Lean_TSyntax_expandInterpolatedStr___closed__8(void){
_start:
{
lean_object* v___x_5285_; lean_object* v___x_5286_; 
v___x_5285_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_5286_ = l_String_toRawSubstring_x27(v___x_5285_);
return v___x_5286_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr(lean_object* v_interpStr_5307_, lean_object* v_type_5308_, lean_object* v_ofInterpFn_5309_, lean_object* v_ofLitFn_5310_, lean_object* v_a_5311_, lean_object* v_a_5312_){
_start:
{
lean_object* v___f_5313_; lean_object* v___f_5314_; lean_object* v___f_5315_; lean_object* v___x_5316_; lean_object* v___x_5317_; 
v___f_5313_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__0));
v___f_5314_ = lean_alloc_closure((void*)(l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed), 4, 1);
lean_closure_set(v___f_5314_, 0, v_ofInterpFn_5309_);
v___f_5315_ = lean_alloc_closure((void*)(l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed), 4, 1);
lean_closure_set(v___f_5315_, 0, v_ofLitFn_5310_);
v___x_5316_ = l_Lean_Syntax_getArgs(v_interpStr_5307_);
v___x_5317_ = l_Lean_TSyntax_expandInterpolatedStrChunks(v___x_5316_, v___f_5313_, v___f_5314_, v___f_5315_, v_a_5311_, v_a_5312_);
lean_dec_ref(v___x_5316_);
if (lean_obj_tag(v___x_5317_) == 0)
{
lean_object* v_a_5318_; lean_object* v_a_5319_; lean_object* v___x_5321_; uint8_t v_isShared_5322_; uint8_t v_isSharedCheck_5350_; 
v_a_5318_ = lean_ctor_get(v___x_5317_, 0);
v_a_5319_ = lean_ctor_get(v___x_5317_, 1);
v_isSharedCheck_5350_ = !lean_is_exclusive(v___x_5317_);
if (v_isSharedCheck_5350_ == 0)
{
v___x_5321_ = v___x_5317_;
v_isShared_5322_ = v_isSharedCheck_5350_;
goto v_resetjp_5320_;
}
else
{
lean_inc(v_a_5319_);
lean_inc(v_a_5318_);
lean_dec(v___x_5317_);
v___x_5321_ = lean_box(0);
v_isShared_5322_ = v_isSharedCheck_5350_;
goto v_resetjp_5320_;
}
v_resetjp_5320_:
{
lean_object* v_quotContext_5323_; lean_object* v_currMacroScope_5324_; lean_object* v_ref_5325_; uint8_t v___x_5326_; lean_object* v___x_5327_; lean_object* v___x_5328_; lean_object* v___x_5329_; lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; lean_object* v___x_5339_; lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; lean_object* v___x_5348_; 
v_quotContext_5323_ = lean_ctor_get(v_a_5311_, 1);
v_currMacroScope_5324_ = lean_ctor_get(v_a_5311_, 2);
v_ref_5325_ = lean_ctor_get(v_a_5311_, 5);
v___x_5326_ = 0;
v___x_5327_ = l_Lean_SourceInfo_fromRef(v_ref_5325_, v___x_5326_);
v___x_5328_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__2));
v___x_5329_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__4));
v___x_5330_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__5));
lean_inc_n(v___x_5327_, 7);
v___x_5331_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5331_, 0, v___x_5327_);
lean_ctor_set(v___x_5331_, 1, v___x_5330_);
v___x_5332_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__7));
v___x_5333_ = lean_obj_once(&l_Lean_TSyntax_expandInterpolatedStr___closed__8, &l_Lean_TSyntax_expandInterpolatedStr___closed__8_once, _init_l_Lean_TSyntax_expandInterpolatedStr___closed__8);
v___x_5334_ = lean_box(0);
lean_inc(v_currMacroScope_5324_);
lean_inc(v_quotContext_5323_);
v___x_5335_ = l_Lean_addMacroScope(v_quotContext_5323_, v___x_5334_, v_currMacroScope_5324_);
v___x_5336_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__16));
v___x_5337_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5337_, 0, v___x_5327_);
lean_ctor_set(v___x_5337_, 1, v___x_5333_);
lean_ctor_set(v___x_5337_, 2, v___x_5335_);
lean_ctor_set(v___x_5337_, 3, v___x_5336_);
v___x_5338_ = l_Lean_Syntax_node1(v___x_5327_, v___x_5332_, v___x_5337_);
v___x_5339_ = l_Lean_Syntax_node2(v___x_5327_, v___x_5329_, v___x_5331_, v___x_5338_);
v___x_5340_ = ((lean_object*)(l_Lean_toolchain___closed__0));
v___x_5341_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5341_, 0, v___x_5327_);
lean_ctor_set(v___x_5341_, 1, v___x_5340_);
v___x_5342_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_5343_ = l_Lean_Syntax_node1(v___x_5327_, v___x_5342_, v_type_5308_);
v___x_5344_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__17));
v___x_5345_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5345_, 0, v___x_5327_);
lean_ctor_set(v___x_5345_, 1, v___x_5344_);
v___x_5346_ = l_Lean_Syntax_node5(v___x_5327_, v___x_5328_, v___x_5339_, v_a_5318_, v___x_5341_, v___x_5343_, v___x_5345_);
if (v_isShared_5322_ == 0)
{
lean_ctor_set(v___x_5321_, 0, v___x_5346_);
v___x_5348_ = v___x_5321_;
goto v_reusejp_5347_;
}
else
{
lean_object* v_reuseFailAlloc_5349_; 
v_reuseFailAlloc_5349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5349_, 0, v___x_5346_);
lean_ctor_set(v_reuseFailAlloc_5349_, 1, v_a_5319_);
v___x_5348_ = v_reuseFailAlloc_5349_;
goto v_reusejp_5347_;
}
v_reusejp_5347_:
{
return v___x_5348_;
}
}
}
else
{
lean_object* v_a_5351_; lean_object* v_a_5352_; lean_object* v___x_5354_; uint8_t v_isShared_5355_; uint8_t v_isSharedCheck_5359_; 
lean_dec(v_type_5308_);
v_a_5351_ = lean_ctor_get(v___x_5317_, 0);
v_a_5352_ = lean_ctor_get(v___x_5317_, 1);
v_isSharedCheck_5359_ = !lean_is_exclusive(v___x_5317_);
if (v_isSharedCheck_5359_ == 0)
{
v___x_5354_ = v___x_5317_;
v_isShared_5355_ = v_isSharedCheck_5359_;
goto v_resetjp_5353_;
}
else
{
lean_inc(v_a_5352_);
lean_inc(v_a_5351_);
lean_dec(v___x_5317_);
v___x_5354_ = lean_box(0);
v_isShared_5355_ = v_isSharedCheck_5359_;
goto v_resetjp_5353_;
}
v_resetjp_5353_:
{
lean_object* v___x_5357_; 
if (v_isShared_5355_ == 0)
{
v___x_5357_ = v___x_5354_;
goto v_reusejp_5356_;
}
else
{
lean_object* v_reuseFailAlloc_5358_; 
v_reuseFailAlloc_5358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5358_, 0, v_a_5351_);
lean_ctor_set(v_reuseFailAlloc_5358_, 1, v_a_5352_);
v___x_5357_ = v_reuseFailAlloc_5358_;
goto v_reusejp_5356_;
}
v_reusejp_5356_:
{
return v___x_5357_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___boxed(lean_object* v_interpStr_5360_, lean_object* v_type_5361_, lean_object* v_ofInterpFn_5362_, lean_object* v_ofLitFn_5363_, lean_object* v_a_5364_, lean_object* v_a_5365_){
_start:
{
lean_object* v_res_5366_; 
v_res_5366_ = l_Lean_TSyntax_expandInterpolatedStr(v_interpStr_5360_, v_type_5361_, v_ofInterpFn_5362_, v_ofLitFn_5363_, v_a_5364_, v_a_5365_);
lean_dec_ref(v_a_5364_);
lean_dec(v_interpStr_5360_);
return v_res_5366_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString(lean_object* v_stx_5367_){
_start:
{
lean_object* v___x_5368_; lean_object* v___x_5369_; 
v___x_5368_ = lean_unsigned_to_nat(1u);
v___x_5369_ = l_Lean_Syntax_getArg(v_stx_5367_, v___x_5368_);
if (lean_obj_tag(v___x_5369_) == 1)
{
lean_object* v_kind_5370_; 
v_kind_5370_ = lean_ctor_get(v___x_5369_, 1);
lean_inc(v_kind_5370_);
if (lean_obj_tag(v_kind_5370_) == 1)
{
lean_object* v_pre_5371_; 
v_pre_5371_ = lean_ctor_get(v_kind_5370_, 0);
lean_inc(v_pre_5371_);
if (lean_obj_tag(v_pre_5371_) == 1)
{
lean_object* v_pre_5372_; 
v_pre_5372_ = lean_ctor_get(v_pre_5371_, 0);
lean_inc(v_pre_5372_);
if (lean_obj_tag(v_pre_5372_) == 1)
{
lean_object* v_pre_5373_; 
v_pre_5373_ = lean_ctor_get(v_pre_5372_, 0);
lean_inc(v_pre_5373_);
if (lean_obj_tag(v_pre_5373_) == 1)
{
lean_object* v_pre_5374_; 
v_pre_5374_ = lean_ctor_get(v_pre_5373_, 0);
if (lean_obj_tag(v_pre_5374_) == 0)
{
lean_object* v_args_5375_; lean_object* v_str_5376_; lean_object* v_str_5377_; lean_object* v_str_5378_; lean_object* v_str_5379_; lean_object* v___x_5380_; uint8_t v___x_5381_; 
v_args_5375_ = lean_ctor_get(v___x_5369_, 2);
lean_inc_ref(v_args_5375_);
lean_dec_ref_known(v___x_5369_, 3);
v_str_5376_ = lean_ctor_get(v_kind_5370_, 1);
lean_inc_ref(v_str_5376_);
lean_dec_ref_known(v_kind_5370_, 2);
v_str_5377_ = lean_ctor_get(v_pre_5371_, 1);
lean_inc_ref(v_str_5377_);
lean_dec_ref_known(v_pre_5371_, 2);
v_str_5378_ = lean_ctor_get(v_pre_5372_, 1);
lean_inc_ref(v_str_5378_);
lean_dec_ref_known(v_pre_5372_, 2);
v_str_5379_ = lean_ctor_get(v_pre_5373_, 1);
lean_inc_ref(v_str_5379_);
lean_dec_ref_known(v_pre_5373_, 2);
v___x_5380_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__0));
v___x_5381_ = lean_string_dec_eq(v_str_5379_, v___x_5380_);
lean_dec_ref(v_str_5379_);
if (v___x_5381_ == 0)
{
lean_object* v___x_5382_; 
lean_dec_ref(v_str_5378_);
lean_dec_ref(v_str_5377_);
lean_dec_ref(v_str_5376_);
lean_dec_ref(v_args_5375_);
v___x_5382_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5382_;
}
else
{
lean_object* v___x_5383_; uint8_t v___x_5384_; 
v___x_5383_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__1));
v___x_5384_ = lean_string_dec_eq(v_str_5378_, v___x_5383_);
lean_dec_ref(v_str_5378_);
if (v___x_5384_ == 0)
{
lean_object* v___x_5385_; 
lean_dec_ref(v_str_5377_);
lean_dec_ref(v_str_5376_);
lean_dec_ref(v_args_5375_);
v___x_5385_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5385_;
}
else
{
lean_object* v___x_5386_; uint8_t v___x_5387_; 
v___x_5386_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__0));
v___x_5387_ = lean_string_dec_eq(v_str_5377_, v___x_5386_);
lean_dec_ref(v_str_5377_);
if (v___x_5387_ == 0)
{
lean_object* v___x_5388_; 
lean_dec_ref(v_str_5376_);
lean_dec_ref(v_args_5375_);
v___x_5388_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5388_;
}
else
{
lean_object* v___x_5389_; uint8_t v___x_5390_; 
v___x_5389_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__1));
v___x_5390_ = lean_string_dec_eq(v_str_5376_, v___x_5389_);
lean_dec_ref(v_str_5376_);
if (v___x_5390_ == 0)
{
lean_object* v___x_5391_; 
lean_dec_ref(v_args_5375_);
v___x_5391_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5391_;
}
else
{
lean_object* v___x_5392_; lean_object* v___x_5393_; uint8_t v___x_5394_; 
v___x_5392_ = lean_array_get_size(v_args_5375_);
v___x_5393_ = lean_unsigned_to_nat(2u);
v___x_5394_ = lean_nat_dec_eq(v___x_5392_, v___x_5393_);
if (v___x_5394_ == 0)
{
lean_object* v___x_5395_; 
lean_dec_ref(v_args_5375_);
v___x_5395_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5395_;
}
else
{
lean_object* v___x_5396_; lean_object* v___x_5397_; 
v___x_5396_ = lean_unsigned_to_nat(0u);
v___x_5397_ = lean_array_fget(v_args_5375_, v___x_5396_);
lean_dec_ref(v_args_5375_);
if (lean_obj_tag(v___x_5397_) == 2)
{
lean_object* v_val_5398_; 
v_val_5398_ = lean_ctor_get(v___x_5397_, 1);
lean_inc_ref(v_val_5398_);
lean_dec_ref_known(v___x_5397_, 2);
return v_val_5398_;
}
else
{
lean_object* v___x_5399_; 
lean_dec(v___x_5397_);
v___x_5399_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5399_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_5400_; 
lean_dec_ref_known(v_pre_5373_, 2);
lean_dec_ref_known(v_pre_5372_, 2);
lean_dec_ref_known(v_pre_5371_, 2);
lean_dec_ref_known(v_kind_5370_, 2);
lean_dec_ref_known(v___x_5369_, 3);
v___x_5400_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5400_;
}
}
else
{
lean_object* v___x_5401_; 
lean_dec_ref_known(v_pre_5372_, 2);
lean_dec(v_pre_5373_);
lean_dec_ref_known(v_pre_5371_, 2);
lean_dec_ref_known(v_kind_5370_, 2);
lean_dec_ref_known(v___x_5369_, 3);
v___x_5401_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5401_;
}
}
else
{
lean_object* v___x_5402_; 
lean_dec(v_pre_5372_);
lean_dec_ref_known(v_pre_5371_, 2);
lean_dec_ref_known(v_kind_5370_, 2);
lean_dec_ref_known(v___x_5369_, 3);
v___x_5402_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5402_;
}
}
else
{
lean_object* v___x_5403_; 
lean_dec(v_pre_5371_);
lean_dec_ref_known(v_kind_5370_, 2);
lean_dec_ref_known(v___x_5369_, 3);
v___x_5403_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5403_;
}
}
else
{
lean_object* v___x_5404_; 
lean_dec_ref_known(v___x_5369_, 3);
lean_dec(v_kind_5370_);
v___x_5404_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5404_;
}
}
else
{
lean_object* v___x_5405_; 
lean_dec(v___x_5369_);
v___x_5405_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5405_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString___boxed(lean_object* v_stx_5406_){
_start:
{
lean_object* v_res_5407_; 
v_res_5407_ = l_Lean_TSyntax_getDocString(v_stx_5406_);
lean_dec(v_stx_5406_);
return v_res_5407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr(uint8_t v_x_5426_, lean_object* v_prec_5427_){
_start:
{
lean_object* v___y_5429_; lean_object* v___y_5436_; lean_object* v___y_5443_; lean_object* v___y_5450_; lean_object* v___y_5457_; lean_object* v___y_5464_; 
switch(v_x_5426_)
{
case 0:
{
lean_object* v___x_5470_; uint8_t v___x_5471_; 
v___x_5470_ = lean_unsigned_to_nat(1024u);
v___x_5471_ = lean_nat_dec_le(v___x_5470_, v_prec_5427_);
if (v___x_5471_ == 0)
{
lean_object* v___x_5472_; 
v___x_5472_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5429_ = v___x_5472_;
goto v___jp_5428_;
}
else
{
lean_object* v___x_5473_; 
v___x_5473_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5429_ = v___x_5473_;
goto v___jp_5428_;
}
}
case 1:
{
lean_object* v___x_5474_; uint8_t v___x_5475_; 
v___x_5474_ = lean_unsigned_to_nat(1024u);
v___x_5475_ = lean_nat_dec_le(v___x_5474_, v_prec_5427_);
if (v___x_5475_ == 0)
{
lean_object* v___x_5476_; 
v___x_5476_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5436_ = v___x_5476_;
goto v___jp_5435_;
}
else
{
lean_object* v___x_5477_; 
v___x_5477_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5436_ = v___x_5477_;
goto v___jp_5435_;
}
}
case 2:
{
lean_object* v___x_5478_; uint8_t v___x_5479_; 
v___x_5478_ = lean_unsigned_to_nat(1024u);
v___x_5479_ = lean_nat_dec_le(v___x_5478_, v_prec_5427_);
if (v___x_5479_ == 0)
{
lean_object* v___x_5480_; 
v___x_5480_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5443_ = v___x_5480_;
goto v___jp_5442_;
}
else
{
lean_object* v___x_5481_; 
v___x_5481_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5443_ = v___x_5481_;
goto v___jp_5442_;
}
}
case 3:
{
lean_object* v___x_5482_; uint8_t v___x_5483_; 
v___x_5482_ = lean_unsigned_to_nat(1024u);
v___x_5483_ = lean_nat_dec_le(v___x_5482_, v_prec_5427_);
if (v___x_5483_ == 0)
{
lean_object* v___x_5484_; 
v___x_5484_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5450_ = v___x_5484_;
goto v___jp_5449_;
}
else
{
lean_object* v___x_5485_; 
v___x_5485_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5450_ = v___x_5485_;
goto v___jp_5449_;
}
}
case 4:
{
lean_object* v___x_5486_; uint8_t v___x_5487_; 
v___x_5486_ = lean_unsigned_to_nat(1024u);
v___x_5487_ = lean_nat_dec_le(v___x_5486_, v_prec_5427_);
if (v___x_5487_ == 0)
{
lean_object* v___x_5488_; 
v___x_5488_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5457_ = v___x_5488_;
goto v___jp_5456_;
}
else
{
lean_object* v___x_5489_; 
v___x_5489_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5457_ = v___x_5489_;
goto v___jp_5456_;
}
}
default: 
{
lean_object* v___x_5490_; uint8_t v___x_5491_; 
v___x_5490_ = lean_unsigned_to_nat(1024u);
v___x_5491_ = lean_nat_dec_le(v___x_5490_, v_prec_5427_);
if (v___x_5491_ == 0)
{
lean_object* v___x_5492_; 
v___x_5492_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5464_ = v___x_5492_;
goto v___jp_5463_;
}
else
{
lean_object* v___x_5493_; 
v___x_5493_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5464_ = v___x_5493_;
goto v___jp_5463_;
}
}
}
v___jp_5428_:
{
lean_object* v___x_5430_; lean_object* v___x_5431_; uint8_t v___x_5432_; lean_object* v___x_5433_; lean_object* v___x_5434_; 
v___x_5430_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__1));
lean_inc(v___y_5429_);
v___x_5431_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5431_, 0, v___y_5429_);
lean_ctor_set(v___x_5431_, 1, v___x_5430_);
v___x_5432_ = 0;
v___x_5433_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5433_, 0, v___x_5431_);
lean_ctor_set_uint8(v___x_5433_, sizeof(void*)*1, v___x_5432_);
v___x_5434_ = l_Repr_addAppParen(v___x_5433_, v_prec_5427_);
return v___x_5434_;
}
v___jp_5435_:
{
lean_object* v___x_5437_; lean_object* v___x_5438_; uint8_t v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; 
v___x_5437_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__3));
lean_inc(v___y_5436_);
v___x_5438_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5438_, 0, v___y_5436_);
lean_ctor_set(v___x_5438_, 1, v___x_5437_);
v___x_5439_ = 0;
v___x_5440_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5440_, 0, v___x_5438_);
lean_ctor_set_uint8(v___x_5440_, sizeof(void*)*1, v___x_5439_);
v___x_5441_ = l_Repr_addAppParen(v___x_5440_, v_prec_5427_);
return v___x_5441_;
}
v___jp_5442_:
{
lean_object* v___x_5444_; lean_object* v___x_5445_; uint8_t v___x_5446_; lean_object* v___x_5447_; lean_object* v___x_5448_; 
v___x_5444_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__5));
lean_inc(v___y_5443_);
v___x_5445_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5445_, 0, v___y_5443_);
lean_ctor_set(v___x_5445_, 1, v___x_5444_);
v___x_5446_ = 0;
v___x_5447_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5447_, 0, v___x_5445_);
lean_ctor_set_uint8(v___x_5447_, sizeof(void*)*1, v___x_5446_);
v___x_5448_ = l_Repr_addAppParen(v___x_5447_, v_prec_5427_);
return v___x_5448_;
}
v___jp_5449_:
{
lean_object* v___x_5451_; lean_object* v___x_5452_; uint8_t v___x_5453_; lean_object* v___x_5454_; lean_object* v___x_5455_; 
v___x_5451_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__7));
lean_inc(v___y_5450_);
v___x_5452_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5452_, 0, v___y_5450_);
lean_ctor_set(v___x_5452_, 1, v___x_5451_);
v___x_5453_ = 0;
v___x_5454_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5454_, 0, v___x_5452_);
lean_ctor_set_uint8(v___x_5454_, sizeof(void*)*1, v___x_5453_);
v___x_5455_ = l_Repr_addAppParen(v___x_5454_, v_prec_5427_);
return v___x_5455_;
}
v___jp_5456_:
{
lean_object* v___x_5458_; lean_object* v___x_5459_; uint8_t v___x_5460_; lean_object* v___x_5461_; lean_object* v___x_5462_; 
v___x_5458_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__9));
lean_inc(v___y_5457_);
v___x_5459_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5459_, 0, v___y_5457_);
lean_ctor_set(v___x_5459_, 1, v___x_5458_);
v___x_5460_ = 0;
v___x_5461_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5461_, 0, v___x_5459_);
lean_ctor_set_uint8(v___x_5461_, sizeof(void*)*1, v___x_5460_);
v___x_5462_ = l_Repr_addAppParen(v___x_5461_, v_prec_5427_);
return v___x_5462_;
}
v___jp_5463_:
{
lean_object* v___x_5465_; lean_object* v___x_5466_; uint8_t v___x_5467_; lean_object* v___x_5468_; lean_object* v___x_5469_; 
v___x_5465_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__11));
lean_inc(v___y_5464_);
v___x_5466_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5466_, 0, v___y_5464_);
lean_ctor_set(v___x_5466_, 1, v___x_5465_);
v___x_5467_ = 0;
v___x_5468_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5468_, 0, v___x_5466_);
lean_ctor_set_uint8(v___x_5468_, sizeof(void*)*1, v___x_5467_);
v___x_5469_ = l_Repr_addAppParen(v___x_5468_, v_prec_5427_);
return v___x_5469_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr___boxed(lean_object* v_x_5494_, lean_object* v_prec_5495_){
_start:
{
uint8_t v_x_329__boxed_5496_; lean_object* v_res_5497_; 
v_x_329__boxed_5496_ = lean_unbox(v_x_5494_);
v_res_5497_ = l_Lean_Meta_instReprTransparencyMode_repr(v_x_329__boxed_5496_, v_prec_5495_);
lean_dec(v_prec_5495_);
return v_res_5497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr(uint8_t v_x_5509_, lean_object* v_prec_5510_){
_start:
{
lean_object* v___y_5512_; lean_object* v___y_5519_; lean_object* v___y_5526_; 
switch(v_x_5509_)
{
case 0:
{
lean_object* v___x_5532_; uint8_t v___x_5533_; 
v___x_5532_ = lean_unsigned_to_nat(1024u);
v___x_5533_ = lean_nat_dec_le(v___x_5532_, v_prec_5510_);
if (v___x_5533_ == 0)
{
lean_object* v___x_5534_; 
v___x_5534_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5512_ = v___x_5534_;
goto v___jp_5511_;
}
else
{
lean_object* v___x_5535_; 
v___x_5535_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5512_ = v___x_5535_;
goto v___jp_5511_;
}
}
case 1:
{
lean_object* v___x_5536_; uint8_t v___x_5537_; 
v___x_5536_ = lean_unsigned_to_nat(1024u);
v___x_5537_ = lean_nat_dec_le(v___x_5536_, v_prec_5510_);
if (v___x_5537_ == 0)
{
lean_object* v___x_5538_; 
v___x_5538_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5519_ = v___x_5538_;
goto v___jp_5518_;
}
else
{
lean_object* v___x_5539_; 
v___x_5539_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5519_ = v___x_5539_;
goto v___jp_5518_;
}
}
default: 
{
lean_object* v___x_5540_; uint8_t v___x_5541_; 
v___x_5540_ = lean_unsigned_to_nat(1024u);
v___x_5541_ = lean_nat_dec_le(v___x_5540_, v_prec_5510_);
if (v___x_5541_ == 0)
{
lean_object* v___x_5542_; 
v___x_5542_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5526_ = v___x_5542_;
goto v___jp_5525_;
}
else
{
lean_object* v___x_5543_; 
v___x_5543_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5526_ = v___x_5543_;
goto v___jp_5525_;
}
}
}
v___jp_5511_:
{
lean_object* v___x_5513_; lean_object* v___x_5514_; uint8_t v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; 
v___x_5513_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__1));
lean_inc(v___y_5512_);
v___x_5514_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5514_, 0, v___y_5512_);
lean_ctor_set(v___x_5514_, 1, v___x_5513_);
v___x_5515_ = 0;
v___x_5516_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5516_, 0, v___x_5514_);
lean_ctor_set_uint8(v___x_5516_, sizeof(void*)*1, v___x_5515_);
v___x_5517_ = l_Repr_addAppParen(v___x_5516_, v_prec_5510_);
return v___x_5517_;
}
v___jp_5518_:
{
lean_object* v___x_5520_; lean_object* v___x_5521_; uint8_t v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; 
v___x_5520_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__3));
lean_inc(v___y_5519_);
v___x_5521_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5521_, 0, v___y_5519_);
lean_ctor_set(v___x_5521_, 1, v___x_5520_);
v___x_5522_ = 0;
v___x_5523_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5523_, 0, v___x_5521_);
lean_ctor_set_uint8(v___x_5523_, sizeof(void*)*1, v___x_5522_);
v___x_5524_ = l_Repr_addAppParen(v___x_5523_, v_prec_5510_);
return v___x_5524_;
}
v___jp_5525_:
{
lean_object* v___x_5527_; lean_object* v___x_5528_; uint8_t v___x_5529_; lean_object* v___x_5530_; lean_object* v___x_5531_; 
v___x_5527_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__5));
lean_inc(v___y_5526_);
v___x_5528_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5528_, 0, v___y_5526_);
lean_ctor_set(v___x_5528_, 1, v___x_5527_);
v___x_5529_ = 0;
v___x_5530_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5530_, 0, v___x_5528_);
lean_ctor_set_uint8(v___x_5530_, sizeof(void*)*1, v___x_5529_);
v___x_5531_ = l_Repr_addAppParen(v___x_5530_, v_prec_5510_);
return v___x_5531_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr___boxed(lean_object* v_x_5544_, lean_object* v_prec_5545_){
_start:
{
uint8_t v_x_167__boxed_5546_; lean_object* v_res_5547_; 
v_x_167__boxed_5546_ = lean_unbox(v_x_5544_);
v_res_5547_ = l_Lean_Meta_instReprEtaStructMode_repr(v_x_167__boxed_5546_, v_prec_5545_);
lean_dec(v_prec_5545_);
return v_res_5547_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_5559_; lean_object* v___x_5560_; 
v___x_5559_ = lean_unsigned_to_nat(8u);
v___x_5560_ = lean_nat_to_int(v___x_5559_);
return v___x_5560_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_5570_; lean_object* v___x_5571_; 
v___x_5570_ = lean_unsigned_to_nat(13u);
v___x_5571_ = lean_nat_to_int(v___x_5570_);
return v___x_5571_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_5581_; lean_object* v___x_5582_; 
v___x_5581_ = lean_unsigned_to_nat(10u);
v___x_5582_ = lean_nat_to_int(v___x_5581_);
return v___x_5582_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21(void){
_start:
{
lean_object* v___x_5586_; lean_object* v___x_5587_; 
v___x_5586_ = lean_unsigned_to_nat(14u);
v___x_5587_ = lean_nat_to_int(v___x_5586_);
return v___x_5587_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24(void){
_start:
{
lean_object* v___x_5591_; lean_object* v___x_5592_; 
v___x_5591_ = lean_unsigned_to_nat(19u);
v___x_5592_ = lean_nat_to_int(v___x_5591_);
return v___x_5592_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27(void){
_start:
{
lean_object* v___x_5596_; lean_object* v___x_5597_; 
v___x_5596_ = lean_unsigned_to_nat(20u);
v___x_5597_ = lean_nat_to_int(v___x_5596_);
return v___x_5597_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32(void){
_start:
{
lean_object* v___x_5604_; lean_object* v___x_5605_; 
v___x_5604_ = lean_unsigned_to_nat(9u);
v___x_5605_ = lean_nat_to_int(v___x_5604_);
return v___x_5605_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37(void){
_start:
{
lean_object* v___x_5612_; lean_object* v___x_5613_; 
v___x_5612_ = lean_unsigned_to_nat(12u);
v___x_5613_ = lean_nat_to_int(v___x_5612_);
return v___x_5613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg(lean_object* v_x_5620_){
_start:
{
uint8_t v_zeta_5621_; uint8_t v_beta_5622_; uint8_t v_eta_5623_; uint8_t v_etaStruct_5624_; uint8_t v_iota_5625_; uint8_t v_proj_5626_; uint8_t v_decide_5627_; uint8_t v_autoUnfold_5628_; uint8_t v_failIfUnchanged_5629_; uint8_t v_unfoldPartialApp_5630_; uint8_t v_zetaDelta_5631_; uint8_t v_index_5632_; uint8_t v_zetaUnused_5633_; uint8_t v_zetaHave_5634_; uint8_t v_locals_5635_; uint8_t v_instances_5636_; lean_object* v___x_5637_; lean_object* v___x_5638_; lean_object* v___x_5639_; lean_object* v___x_5640_; lean_object* v___x_5641_; lean_object* v___x_5642_; uint8_t v___x_5643_; lean_object* v___x_5644_; lean_object* v___x_5645_; lean_object* v___x_5646_; lean_object* v___x_5647_; lean_object* v___x_5648_; lean_object* v___x_5649_; lean_object* v___x_5650_; lean_object* v___x_5651_; lean_object* v___x_5652_; lean_object* v___x_5653_; lean_object* v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5657_; lean_object* v___x_5658_; lean_object* v___x_5659_; lean_object* v___x_5660_; lean_object* v___x_5661_; lean_object* v___x_5662_; lean_object* v___x_5663_; lean_object* v___x_5664_; lean_object* v___x_5665_; lean_object* v___x_5666_; lean_object* v___x_5667_; lean_object* v___x_5668_; lean_object* v___x_5669_; lean_object* v___x_5670_; lean_object* v___x_5671_; lean_object* v___x_5672_; lean_object* v___x_5673_; lean_object* v___x_5674_; lean_object* v___x_5675_; lean_object* v___x_5676_; lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; lean_object* v___x_5682_; lean_object* v___x_5683_; lean_object* v___x_5684_; lean_object* v___x_5685_; lean_object* v___x_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; lean_object* v___x_5690_; lean_object* v___x_5691_; lean_object* v___x_5692_; lean_object* v___x_5693_; lean_object* v___x_5694_; lean_object* v___x_5695_; lean_object* v___x_5696_; lean_object* v___x_5697_; lean_object* v___x_5698_; lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; lean_object* v___x_5718_; lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5721_; lean_object* v___x_5722_; lean_object* v___x_5723_; lean_object* v___x_5724_; lean_object* v___x_5725_; lean_object* v___x_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; lean_object* v___x_5731_; lean_object* v___x_5732_; lean_object* v___x_5733_; lean_object* v___x_5734_; lean_object* v___x_5735_; lean_object* v___x_5736_; lean_object* v___x_5737_; lean_object* v___x_5738_; lean_object* v___x_5739_; lean_object* v___x_5740_; lean_object* v___x_5741_; lean_object* v___x_5742_; lean_object* v___x_5743_; lean_object* v___x_5744_; lean_object* v___x_5745_; lean_object* v___x_5746_; lean_object* v___x_5747_; lean_object* v___x_5748_; lean_object* v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5760_; lean_object* v___x_5761_; lean_object* v___x_5762_; lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; lean_object* v___x_5768_; lean_object* v___x_5769_; lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; lean_object* v___x_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; 
v_zeta_5621_ = lean_ctor_get_uint8(v_x_5620_, 0);
v_beta_5622_ = lean_ctor_get_uint8(v_x_5620_, 1);
v_eta_5623_ = lean_ctor_get_uint8(v_x_5620_, 2);
v_etaStruct_5624_ = lean_ctor_get_uint8(v_x_5620_, 3);
v_iota_5625_ = lean_ctor_get_uint8(v_x_5620_, 4);
v_proj_5626_ = lean_ctor_get_uint8(v_x_5620_, 5);
v_decide_5627_ = lean_ctor_get_uint8(v_x_5620_, 6);
v_autoUnfold_5628_ = lean_ctor_get_uint8(v_x_5620_, 7);
v_failIfUnchanged_5629_ = lean_ctor_get_uint8(v_x_5620_, 8);
v_unfoldPartialApp_5630_ = lean_ctor_get_uint8(v_x_5620_, 9);
v_zetaDelta_5631_ = lean_ctor_get_uint8(v_x_5620_, 10);
v_index_5632_ = lean_ctor_get_uint8(v_x_5620_, 11);
v_zetaUnused_5633_ = lean_ctor_get_uint8(v_x_5620_, 12);
v_zetaHave_5634_ = lean_ctor_get_uint8(v_x_5620_, 13);
v_locals_5635_ = lean_ctor_get_uint8(v_x_5620_, 14);
v_instances_5636_ = lean_ctor_get_uint8(v_x_5620_, 15);
v___x_5637_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5));
v___x_5638_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__3));
v___x_5639_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__4, &l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4);
v___x_5640_ = lean_unsigned_to_nat(0u);
v___x_5641_ = l_Bool_repr___redArg(v_zeta_5621_);
v___x_5642_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5642_, 0, v___x_5639_);
lean_ctor_set(v___x_5642_, 1, v___x_5641_);
v___x_5643_ = 0;
v___x_5644_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5644_, 0, v___x_5642_);
lean_ctor_set_uint8(v___x_5644_, sizeof(void*)*1, v___x_5643_);
v___x_5645_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5645_, 0, v___x_5638_);
lean_ctor_set(v___x_5645_, 1, v___x_5644_);
v___x_5646_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4));
v___x_5647_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5647_, 0, v___x_5645_);
lean_ctor_set(v___x_5647_, 1, v___x_5646_);
v___x_5648_ = lean_box(1);
v___x_5649_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5649_, 0, v___x_5647_);
lean_ctor_set(v___x_5649_, 1, v___x_5648_);
v___x_5650_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__6));
v___x_5651_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5651_, 0, v___x_5649_);
lean_ctor_set(v___x_5651_, 1, v___x_5650_);
v___x_5652_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5652_, 0, v___x_5651_);
lean_ctor_set(v___x_5652_, 1, v___x_5637_);
v___x_5653_ = l_Bool_repr___redArg(v_beta_5622_);
v___x_5654_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5654_, 0, v___x_5639_);
lean_ctor_set(v___x_5654_, 1, v___x_5653_);
v___x_5655_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5655_, 0, v___x_5654_);
lean_ctor_set_uint8(v___x_5655_, sizeof(void*)*1, v___x_5643_);
v___x_5656_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5656_, 0, v___x_5652_);
lean_ctor_set(v___x_5656_, 1, v___x_5655_);
v___x_5657_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5657_, 0, v___x_5656_);
lean_ctor_set(v___x_5657_, 1, v___x_5646_);
v___x_5658_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5658_, 0, v___x_5657_);
lean_ctor_set(v___x_5658_, 1, v___x_5648_);
v___x_5659_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__8));
v___x_5660_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5660_, 0, v___x_5658_);
lean_ctor_set(v___x_5660_, 1, v___x_5659_);
v___x_5661_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5661_, 0, v___x_5660_);
lean_ctor_set(v___x_5661_, 1, v___x_5637_);
v___x_5662_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_5663_ = l_Bool_repr___redArg(v_eta_5623_);
v___x_5664_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5664_, 0, v___x_5662_);
lean_ctor_set(v___x_5664_, 1, v___x_5663_);
v___x_5665_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5665_, 0, v___x_5664_);
lean_ctor_set_uint8(v___x_5665_, sizeof(void*)*1, v___x_5643_);
v___x_5666_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5666_, 0, v___x_5661_);
lean_ctor_set(v___x_5666_, 1, v___x_5665_);
v___x_5667_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5667_, 0, v___x_5666_);
lean_ctor_set(v___x_5667_, 1, v___x_5646_);
v___x_5668_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5668_, 0, v___x_5667_);
lean_ctor_set(v___x_5668_, 1, v___x_5648_);
v___x_5669_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__10));
v___x_5670_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5670_, 0, v___x_5668_);
lean_ctor_set(v___x_5670_, 1, v___x_5669_);
v___x_5671_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5671_, 0, v___x_5670_);
lean_ctor_set(v___x_5671_, 1, v___x_5637_);
v___x_5672_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11);
v___x_5673_ = l_Lean_Meta_instReprEtaStructMode_repr(v_etaStruct_5624_, v___x_5640_);
v___x_5674_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5674_, 0, v___x_5672_);
lean_ctor_set(v___x_5674_, 1, v___x_5673_);
v___x_5675_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5675_, 0, v___x_5674_);
lean_ctor_set_uint8(v___x_5675_, sizeof(void*)*1, v___x_5643_);
v___x_5676_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5676_, 0, v___x_5671_);
lean_ctor_set(v___x_5676_, 1, v___x_5675_);
v___x_5677_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5677_, 0, v___x_5676_);
lean_ctor_set(v___x_5677_, 1, v___x_5646_);
v___x_5678_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5678_, 0, v___x_5677_);
lean_ctor_set(v___x_5678_, 1, v___x_5648_);
v___x_5679_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__13));
v___x_5680_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5680_, 0, v___x_5678_);
lean_ctor_set(v___x_5680_, 1, v___x_5679_);
v___x_5681_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5681_, 0, v___x_5680_);
lean_ctor_set(v___x_5681_, 1, v___x_5637_);
v___x_5682_ = l_Bool_repr___redArg(v_iota_5625_);
v___x_5683_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5683_, 0, v___x_5639_);
lean_ctor_set(v___x_5683_, 1, v___x_5682_);
v___x_5684_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5684_, 0, v___x_5683_);
lean_ctor_set_uint8(v___x_5684_, sizeof(void*)*1, v___x_5643_);
v___x_5685_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5685_, 0, v___x_5681_);
lean_ctor_set(v___x_5685_, 1, v___x_5684_);
v___x_5686_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5686_, 0, v___x_5685_);
lean_ctor_set(v___x_5686_, 1, v___x_5646_);
v___x_5687_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5687_, 0, v___x_5686_);
lean_ctor_set(v___x_5687_, 1, v___x_5648_);
v___x_5688_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__15));
v___x_5689_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5689_, 0, v___x_5687_);
lean_ctor_set(v___x_5689_, 1, v___x_5688_);
v___x_5690_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5690_, 0, v___x_5689_);
lean_ctor_set(v___x_5690_, 1, v___x_5637_);
v___x_5691_ = l_Bool_repr___redArg(v_proj_5626_);
v___x_5692_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5692_, 0, v___x_5639_);
lean_ctor_set(v___x_5692_, 1, v___x_5691_);
v___x_5693_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5693_, 0, v___x_5692_);
lean_ctor_set_uint8(v___x_5693_, sizeof(void*)*1, v___x_5643_);
v___x_5694_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5694_, 0, v___x_5690_);
lean_ctor_set(v___x_5694_, 1, v___x_5693_);
v___x_5695_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5695_, 0, v___x_5694_);
lean_ctor_set(v___x_5695_, 1, v___x_5646_);
v___x_5696_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5696_, 0, v___x_5695_);
lean_ctor_set(v___x_5696_, 1, v___x_5648_);
v___x_5697_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__17));
v___x_5698_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5698_, 0, v___x_5696_);
lean_ctor_set(v___x_5698_, 1, v___x_5697_);
v___x_5699_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5699_, 0, v___x_5698_);
lean_ctor_set(v___x_5699_, 1, v___x_5637_);
v___x_5700_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__18, &l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18);
v___x_5701_ = l_Bool_repr___redArg(v_decide_5627_);
v___x_5702_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5702_, 0, v___x_5700_);
lean_ctor_set(v___x_5702_, 1, v___x_5701_);
v___x_5703_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5703_, 0, v___x_5702_);
lean_ctor_set_uint8(v___x_5703_, sizeof(void*)*1, v___x_5643_);
v___x_5704_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5704_, 0, v___x_5699_);
lean_ctor_set(v___x_5704_, 1, v___x_5703_);
v___x_5705_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5705_, 0, v___x_5704_);
lean_ctor_set(v___x_5705_, 1, v___x_5646_);
v___x_5706_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5706_, 0, v___x_5705_);
lean_ctor_set(v___x_5706_, 1, v___x_5648_);
v___x_5707_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__20));
v___x_5708_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5708_, 0, v___x_5706_);
lean_ctor_set(v___x_5708_, 1, v___x_5707_);
v___x_5709_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5709_, 0, v___x_5708_);
lean_ctor_set(v___x_5709_, 1, v___x_5637_);
v___x_5710_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__21, &l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21);
v___x_5711_ = l_Bool_repr___redArg(v_autoUnfold_5628_);
v___x_5712_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5712_, 0, v___x_5710_);
lean_ctor_set(v___x_5712_, 1, v___x_5711_);
v___x_5713_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5713_, 0, v___x_5712_);
lean_ctor_set_uint8(v___x_5713_, sizeof(void*)*1, v___x_5643_);
v___x_5714_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5714_, 0, v___x_5709_);
lean_ctor_set(v___x_5714_, 1, v___x_5713_);
v___x_5715_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5715_, 0, v___x_5714_);
lean_ctor_set(v___x_5715_, 1, v___x_5646_);
v___x_5716_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5716_, 0, v___x_5715_);
lean_ctor_set(v___x_5716_, 1, v___x_5648_);
v___x_5717_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__23));
v___x_5718_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5718_, 0, v___x_5716_);
lean_ctor_set(v___x_5718_, 1, v___x_5717_);
v___x_5719_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5719_, 0, v___x_5718_);
lean_ctor_set(v___x_5719_, 1, v___x_5637_);
v___x_5720_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__24, &l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24);
v___x_5721_ = l_Bool_repr___redArg(v_failIfUnchanged_5629_);
v___x_5722_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5722_, 0, v___x_5720_);
lean_ctor_set(v___x_5722_, 1, v___x_5721_);
v___x_5723_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5723_, 0, v___x_5722_);
lean_ctor_set_uint8(v___x_5723_, sizeof(void*)*1, v___x_5643_);
v___x_5724_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5724_, 0, v___x_5719_);
lean_ctor_set(v___x_5724_, 1, v___x_5723_);
v___x_5725_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5725_, 0, v___x_5724_);
lean_ctor_set(v___x_5725_, 1, v___x_5646_);
v___x_5726_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5726_, 0, v___x_5725_);
lean_ctor_set(v___x_5726_, 1, v___x_5648_);
v___x_5727_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__26));
v___x_5728_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5728_, 0, v___x_5726_);
lean_ctor_set(v___x_5728_, 1, v___x_5727_);
v___x_5729_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5729_, 0, v___x_5728_);
lean_ctor_set(v___x_5729_, 1, v___x_5637_);
v___x_5730_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__27, &l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27);
v___x_5731_ = l_Bool_repr___redArg(v_unfoldPartialApp_5630_);
v___x_5732_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5732_, 0, v___x_5730_);
lean_ctor_set(v___x_5732_, 1, v___x_5731_);
v___x_5733_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5733_, 0, v___x_5732_);
lean_ctor_set_uint8(v___x_5733_, sizeof(void*)*1, v___x_5643_);
v___x_5734_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5734_, 0, v___x_5729_);
lean_ctor_set(v___x_5734_, 1, v___x_5733_);
v___x_5735_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5735_, 0, v___x_5734_);
lean_ctor_set(v___x_5735_, 1, v___x_5646_);
v___x_5736_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5736_, 0, v___x_5735_);
lean_ctor_set(v___x_5736_, 1, v___x_5648_);
v___x_5737_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__29));
v___x_5738_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5738_, 0, v___x_5736_);
lean_ctor_set(v___x_5738_, 1, v___x_5737_);
v___x_5739_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5739_, 0, v___x_5738_);
lean_ctor_set(v___x_5739_, 1, v___x_5637_);
v___x_5740_ = l_Bool_repr___redArg(v_zetaDelta_5631_);
v___x_5741_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5741_, 0, v___x_5672_);
lean_ctor_set(v___x_5741_, 1, v___x_5740_);
v___x_5742_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5742_, 0, v___x_5741_);
lean_ctor_set_uint8(v___x_5742_, sizeof(void*)*1, v___x_5643_);
v___x_5743_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5743_, 0, v___x_5739_);
lean_ctor_set(v___x_5743_, 1, v___x_5742_);
v___x_5744_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5744_, 0, v___x_5743_);
lean_ctor_set(v___x_5744_, 1, v___x_5646_);
v___x_5745_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5745_, 0, v___x_5744_);
lean_ctor_set(v___x_5745_, 1, v___x_5648_);
v___x_5746_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__31));
v___x_5747_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5747_, 0, v___x_5745_);
lean_ctor_set(v___x_5747_, 1, v___x_5746_);
v___x_5748_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5748_, 0, v___x_5747_);
lean_ctor_set(v___x_5748_, 1, v___x_5637_);
v___x_5749_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__32, &l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32);
v___x_5750_ = l_Bool_repr___redArg(v_index_5632_);
v___x_5751_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5751_, 0, v___x_5749_);
lean_ctor_set(v___x_5751_, 1, v___x_5750_);
v___x_5752_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5752_, 0, v___x_5751_);
lean_ctor_set_uint8(v___x_5752_, sizeof(void*)*1, v___x_5643_);
v___x_5753_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5753_, 0, v___x_5748_);
lean_ctor_set(v___x_5753_, 1, v___x_5752_);
v___x_5754_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5754_, 0, v___x_5753_);
lean_ctor_set(v___x_5754_, 1, v___x_5646_);
v___x_5755_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5755_, 0, v___x_5754_);
lean_ctor_set(v___x_5755_, 1, v___x_5648_);
v___x_5756_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__34));
v___x_5757_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5757_, 0, v___x_5755_);
lean_ctor_set(v___x_5757_, 1, v___x_5756_);
v___x_5758_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5758_, 0, v___x_5757_);
lean_ctor_set(v___x_5758_, 1, v___x_5637_);
v___x_5759_ = l_Bool_repr___redArg(v_zetaUnused_5633_);
v___x_5760_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5760_, 0, v___x_5710_);
lean_ctor_set(v___x_5760_, 1, v___x_5759_);
v___x_5761_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5761_, 0, v___x_5760_);
lean_ctor_set_uint8(v___x_5761_, sizeof(void*)*1, v___x_5643_);
v___x_5762_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5762_, 0, v___x_5758_);
lean_ctor_set(v___x_5762_, 1, v___x_5761_);
v___x_5763_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5763_, 0, v___x_5762_);
lean_ctor_set(v___x_5763_, 1, v___x_5646_);
v___x_5764_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5764_, 0, v___x_5763_);
lean_ctor_set(v___x_5764_, 1, v___x_5648_);
v___x_5765_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__36));
v___x_5766_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5766_, 0, v___x_5764_);
lean_ctor_set(v___x_5766_, 1, v___x_5765_);
v___x_5767_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5767_, 0, v___x_5766_);
lean_ctor_set(v___x_5767_, 1, v___x_5637_);
v___x_5768_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__37, &l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37);
v___x_5769_ = l_Bool_repr___redArg(v_zetaHave_5634_);
v___x_5770_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5770_, 0, v___x_5768_);
lean_ctor_set(v___x_5770_, 1, v___x_5769_);
v___x_5771_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5771_, 0, v___x_5770_);
lean_ctor_set_uint8(v___x_5771_, sizeof(void*)*1, v___x_5643_);
v___x_5772_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5772_, 0, v___x_5767_);
lean_ctor_set(v___x_5772_, 1, v___x_5771_);
v___x_5773_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5773_, 0, v___x_5772_);
lean_ctor_set(v___x_5773_, 1, v___x_5646_);
v___x_5774_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5774_, 0, v___x_5773_);
lean_ctor_set(v___x_5774_, 1, v___x_5648_);
v___x_5775_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__39));
v___x_5776_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5776_, 0, v___x_5774_);
lean_ctor_set(v___x_5776_, 1, v___x_5775_);
v___x_5777_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5777_, 0, v___x_5776_);
lean_ctor_set(v___x_5777_, 1, v___x_5637_);
v___x_5778_ = l_Bool_repr___redArg(v_locals_5635_);
v___x_5779_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5779_, 0, v___x_5700_);
lean_ctor_set(v___x_5779_, 1, v___x_5778_);
v___x_5780_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5780_, 0, v___x_5779_);
lean_ctor_set_uint8(v___x_5780_, sizeof(void*)*1, v___x_5643_);
v___x_5781_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5781_, 0, v___x_5777_);
lean_ctor_set(v___x_5781_, 1, v___x_5780_);
v___x_5782_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5782_, 0, v___x_5781_);
lean_ctor_set(v___x_5782_, 1, v___x_5646_);
v___x_5783_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5783_, 0, v___x_5782_);
lean_ctor_set(v___x_5783_, 1, v___x_5648_);
v___x_5784_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__41));
v___x_5785_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5785_, 0, v___x_5783_);
lean_ctor_set(v___x_5785_, 1, v___x_5784_);
v___x_5786_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5786_, 0, v___x_5785_);
lean_ctor_set(v___x_5786_, 1, v___x_5637_);
v___x_5787_ = l_Bool_repr___redArg(v_instances_5636_);
v___x_5788_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5788_, 0, v___x_5672_);
lean_ctor_set(v___x_5788_, 1, v___x_5787_);
v___x_5789_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5789_, 0, v___x_5788_);
lean_ctor_set_uint8(v___x_5789_, sizeof(void*)*1, v___x_5643_);
v___x_5790_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5790_, 0, v___x_5786_);
lean_ctor_set(v___x_5790_, 1, v___x_5789_);
v___x_5791_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_5792_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_5793_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5793_, 0, v___x_5792_);
lean_ctor_set(v___x_5793_, 1, v___x_5790_);
v___x_5794_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_5795_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5795_, 0, v___x_5793_);
lean_ctor_set(v___x_5795_, 1, v___x_5794_);
v___x_5796_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5796_, 0, v___x_5791_);
lean_ctor_set(v___x_5796_, 1, v___x_5795_);
v___x_5797_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5797_, 0, v___x_5796_);
lean_ctor_set_uint8(v___x_5797_, sizeof(void*)*1, v___x_5643_);
return v___x_5797_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg___boxed(lean_object* v_x_5798_){
_start:
{
lean_object* v_res_5799_; 
v_res_5799_ = l_Lean_Meta_instReprConfig_repr___redArg(v_x_5798_);
lean_dec_ref(v_x_5798_);
return v_res_5799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr(lean_object* v_x_5800_, lean_object* v_prec_5801_){
_start:
{
lean_object* v___x_5802_; 
v___x_5802_ = l_Lean_Meta_instReprConfig_repr___redArg(v_x_5800_);
return v___x_5802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___boxed(lean_object* v_x_5803_, lean_object* v_prec_5804_){
_start:
{
lean_object* v_res_5805_; 
v_res_5805_ = l_Lean_Meta_instReprConfig_repr(v_x_5803_, v_prec_5804_);
lean_dec(v_prec_5804_);
lean_dec_ref(v_x_5803_);
return v_res_5805_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(lean_object* v_x_5813_, lean_object* v_x_5814_){
_start:
{
if (lean_obj_tag(v_x_5813_) == 0)
{
lean_object* v___x_5815_; 
v___x_5815_ = ((lean_object*)(l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__0));
return v___x_5815_;
}
else
{
lean_object* v_val_5816_; lean_object* v___x_5818_; uint8_t v_isShared_5819_; uint8_t v_isSharedCheck_5827_; 
v_val_5816_ = lean_ctor_get(v_x_5813_, 0);
v_isSharedCheck_5827_ = !lean_is_exclusive(v_x_5813_);
if (v_isSharedCheck_5827_ == 0)
{
v___x_5818_ = v_x_5813_;
v_isShared_5819_ = v_isSharedCheck_5827_;
goto v_resetjp_5817_;
}
else
{
lean_inc(v_val_5816_);
lean_dec(v_x_5813_);
v___x_5818_ = lean_box(0);
v_isShared_5819_ = v_isSharedCheck_5827_;
goto v_resetjp_5817_;
}
v_resetjp_5817_:
{
lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5823_; 
v___x_5820_ = ((lean_object*)(l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__2));
v___x_5821_ = l_Nat_reprFast(v_val_5816_);
lean_dec(v_val_5816_);
if (v_isShared_5819_ == 0)
{
lean_ctor_set_tag(v___x_5818_, 3);
lean_ctor_set(v___x_5818_, 0, v___x_5821_);
v___x_5823_ = v___x_5818_;
goto v_reusejp_5822_;
}
else
{
lean_object* v_reuseFailAlloc_5826_; 
v_reuseFailAlloc_5826_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5826_, 0, v___x_5821_);
v___x_5823_ = v_reuseFailAlloc_5826_;
goto v_reusejp_5822_;
}
v_reusejp_5822_:
{
lean_object* v___x_5824_; lean_object* v___x_5825_; 
v___x_5824_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5824_, 0, v___x_5820_);
lean_ctor_set(v___x_5824_, 1, v___x_5823_);
v___x_5825_ = l_Repr_addAppParen(v___x_5824_, v_x_5814_);
return v___x_5825_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___boxed(lean_object* v_x_5828_, lean_object* v_x_5829_){
_start:
{
lean_object* v_res_5830_; 
v_res_5830_ = l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(v_x_5828_, v_x_5829_);
lean_dec(v_x_5829_);
return v_res_5830_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6(void){
_start:
{
lean_object* v___x_5843_; lean_object* v___x_5844_; 
v___x_5843_ = lean_unsigned_to_nat(21u);
v___x_5844_ = lean_nat_to_int(v___x_5843_);
return v___x_5844_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_5851_; lean_object* v___x_5852_; 
v___x_5851_ = lean_unsigned_to_nat(11u);
v___x_5852_ = lean_nat_to_int(v___x_5851_);
return v___x_5852_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22(void){
_start:
{
lean_object* v___x_5868_; lean_object* v___x_5869_; 
v___x_5868_ = lean_unsigned_to_nat(23u);
v___x_5869_ = lean_nat_to_int(v___x_5868_);
return v___x_5869_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25(void){
_start:
{
lean_object* v___x_5873_; lean_object* v___x_5874_; 
v___x_5873_ = lean_unsigned_to_nat(16u);
v___x_5874_ = lean_nat_to_int(v___x_5873_);
return v___x_5874_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30(void){
_start:
{
lean_object* v___x_5881_; lean_object* v___x_5882_; 
v___x_5881_ = lean_unsigned_to_nat(15u);
v___x_5882_ = lean_nat_to_int(v___x_5881_);
return v___x_5882_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35(void){
_start:
{
lean_object* v___x_5889_; lean_object* v___x_5890_; 
v___x_5889_ = lean_unsigned_to_nat(17u);
v___x_5890_ = lean_nat_to_int(v___x_5889_);
return v___x_5890_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40(void){
_start:
{
lean_object* v___x_5897_; lean_object* v___x_5898_; 
v___x_5897_ = lean_unsigned_to_nat(18u);
v___x_5898_ = lean_nat_to_int(v___x_5897_);
return v___x_5898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg(lean_object* v_x_5899_){
_start:
{
lean_object* v_maxSteps_5900_; lean_object* v_maxDischargeDepth_5901_; uint8_t v_contextual_5902_; uint8_t v_memoize_5903_; uint8_t v_singlePass_5904_; uint8_t v_zeta_5905_; uint8_t v_beta_5906_; uint8_t v_eta_5907_; uint8_t v_etaStruct_5908_; uint8_t v_iota_5909_; uint8_t v_proj_5910_; uint8_t v_decide_5911_; uint8_t v_arith_5912_; uint8_t v_autoUnfold_5913_; uint8_t v_dsimp_5914_; uint8_t v_failIfUnchanged_5915_; uint8_t v_ground_5916_; uint8_t v_unfoldPartialApp_5917_; uint8_t v_zetaDelta_5918_; uint8_t v_index_5919_; uint8_t v_implicitDefEqProofs_5920_; uint8_t v_zetaUnused_5921_; uint8_t v_catchRuntime_5922_; uint8_t v_zetaHave_5923_; uint8_t v_letToHave_5924_; uint8_t v_congrConsts_5925_; uint8_t v_bitVecOfNat_5926_; uint8_t v_warnExponents_5927_; uint8_t v_suggestions_5928_; lean_object* v_maxSuggestions_5929_; uint8_t v_locals_5930_; uint8_t v_instances_5931_; lean_object* v___x_5932_; lean_object* v___x_5933_; lean_object* v___x_5934_; lean_object* v___x_5935_; lean_object* v___x_5936_; lean_object* v___x_5937_; uint8_t v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; lean_object* v___x_5954_; lean_object* v___x_5955_; lean_object* v___x_5956_; lean_object* v___x_5957_; lean_object* v___x_5958_; lean_object* v___x_5959_; lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; lean_object* v___x_5970_; lean_object* v___x_5971_; lean_object* v___x_5972_; lean_object* v___x_5973_; lean_object* v___x_5974_; lean_object* v___x_5975_; lean_object* v___x_5976_; lean_object* v___x_5977_; lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___x_5980_; lean_object* v___x_5981_; lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v___x_5989_; lean_object* v___x_5990_; lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; lean_object* v___x_5999_; lean_object* v___x_6000_; lean_object* v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; lean_object* v___x_6008_; lean_object* v___x_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; lean_object* v___x_6015_; lean_object* v___x_6016_; lean_object* v___x_6017_; lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6020_; lean_object* v___x_6021_; lean_object* v___x_6022_; lean_object* v___x_6023_; lean_object* v___x_6024_; lean_object* v___x_6025_; lean_object* v___x_6026_; lean_object* v___x_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; lean_object* v___x_6033_; lean_object* v___x_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; lean_object* v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6060_; lean_object* v___x_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v___x_6064_; lean_object* v___x_6065_; lean_object* v___x_6066_; lean_object* v___x_6067_; lean_object* v___x_6068_; lean_object* v___x_6069_; lean_object* v___x_6070_; lean_object* v___x_6071_; lean_object* v___x_6072_; lean_object* v___x_6073_; lean_object* v___x_6074_; lean_object* v___x_6075_; lean_object* v___x_6076_; lean_object* v___x_6077_; lean_object* v___x_6078_; lean_object* v___x_6079_; lean_object* v___x_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; lean_object* v___x_6083_; lean_object* v___x_6084_; lean_object* v___x_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; lean_object* v___x_6090_; lean_object* v___x_6091_; lean_object* v___x_6092_; lean_object* v___x_6093_; lean_object* v___x_6094_; lean_object* v___x_6095_; lean_object* v___x_6096_; lean_object* v___x_6097_; lean_object* v___x_6098_; lean_object* v___x_6099_; lean_object* v___x_6100_; lean_object* v___x_6101_; lean_object* v___x_6102_; lean_object* v___x_6103_; lean_object* v___x_6104_; lean_object* v___x_6105_; lean_object* v___x_6106_; lean_object* v___x_6107_; lean_object* v___x_6108_; lean_object* v___x_6109_; lean_object* v___x_6110_; lean_object* v___x_6111_; lean_object* v___x_6112_; lean_object* v___x_6113_; lean_object* v___x_6114_; lean_object* v___x_6115_; lean_object* v___x_6116_; lean_object* v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; lean_object* v___x_6120_; lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6123_; lean_object* v___x_6124_; lean_object* v___x_6125_; lean_object* v___x_6126_; lean_object* v___x_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6130_; lean_object* v___x_6131_; lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; lean_object* v___x_6135_; lean_object* v___x_6136_; lean_object* v___x_6137_; lean_object* v___x_6138_; lean_object* v___x_6139_; lean_object* v___x_6140_; lean_object* v___x_6141_; lean_object* v___x_6142_; lean_object* v___x_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; lean_object* v___x_6149_; lean_object* v___x_6150_; lean_object* v___x_6151_; lean_object* v___x_6152_; lean_object* v___x_6153_; lean_object* v___x_6154_; lean_object* v___x_6155_; lean_object* v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6158_; lean_object* v___x_6159_; lean_object* v___x_6160_; lean_object* v___x_6161_; lean_object* v___x_6162_; lean_object* v___x_6163_; lean_object* v___x_6164_; lean_object* v___x_6165_; lean_object* v___x_6166_; lean_object* v___x_6167_; lean_object* v___x_6168_; lean_object* v___x_6169_; lean_object* v___x_6170_; lean_object* v___x_6171_; lean_object* v___x_6172_; lean_object* v___x_6173_; lean_object* v___x_6174_; lean_object* v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; lean_object* v___x_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; lean_object* v___x_6181_; lean_object* v___x_6182_; lean_object* v___x_6183_; lean_object* v___x_6184_; lean_object* v___x_6185_; lean_object* v___x_6186_; lean_object* v___x_6187_; lean_object* v___x_6188_; lean_object* v___x_6189_; lean_object* v___x_6190_; lean_object* v___x_6191_; lean_object* v___x_6192_; lean_object* v___x_6193_; lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6196_; lean_object* v___x_6197_; lean_object* v___x_6198_; lean_object* v___x_6199_; lean_object* v___x_6200_; lean_object* v___x_6201_; lean_object* v___x_6202_; lean_object* v___x_6203_; lean_object* v___x_6204_; lean_object* v___x_6205_; lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; lean_object* v___x_6216_; lean_object* v___x_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; lean_object* v___x_6220_; lean_object* v___x_6221_; lean_object* v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; lean_object* v___x_6234_; lean_object* v___x_6235_; lean_object* v___x_6236_; lean_object* v___x_6237_; lean_object* v___x_6238_; lean_object* v___x_6239_; lean_object* v___x_6240_; lean_object* v___x_6241_; lean_object* v___x_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; lean_object* v___x_6245_; 
v_maxSteps_5900_ = lean_ctor_get(v_x_5899_, 0);
lean_inc(v_maxSteps_5900_);
v_maxDischargeDepth_5901_ = lean_ctor_get(v_x_5899_, 1);
lean_inc(v_maxDischargeDepth_5901_);
v_contextual_5902_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3);
v_memoize_5903_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 1);
v_singlePass_5904_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 2);
v_zeta_5905_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 3);
v_beta_5906_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 4);
v_eta_5907_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 5);
v_etaStruct_5908_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 6);
v_iota_5909_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 7);
v_proj_5910_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 8);
v_decide_5911_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 9);
v_arith_5912_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 10);
v_autoUnfold_5913_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 11);
v_dsimp_5914_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 12);
v_failIfUnchanged_5915_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 13);
v_ground_5916_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 14);
v_unfoldPartialApp_5917_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 15);
v_zetaDelta_5918_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 16);
v_index_5919_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 17);
v_implicitDefEqProofs_5920_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 18);
v_zetaUnused_5921_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 19);
v_catchRuntime_5922_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 20);
v_zetaHave_5923_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 21);
v_letToHave_5924_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 22);
v_congrConsts_5925_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 23);
v_bitVecOfNat_5926_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 24);
v_warnExponents_5927_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 25);
v_suggestions_5928_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 26);
v_maxSuggestions_5929_ = lean_ctor_get(v_x_5899_, 2);
lean_inc(v_maxSuggestions_5929_);
v_locals_5930_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 27);
v_instances_5931_ = lean_ctor_get_uint8(v_x_5899_, sizeof(void*)*3 + 28);
lean_dec_ref(v_x_5899_);
v___x_5932_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5));
v___x_5933_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__3));
v___x_5934_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__37, &l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37);
v___x_5935_ = l_Nat_reprFast(v_maxSteps_5900_);
lean_dec(v_maxSteps_5900_);
v___x_5936_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5936_, 0, v___x_5935_);
v___x_5937_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5937_, 0, v___x_5934_);
lean_ctor_set(v___x_5937_, 1, v___x_5936_);
v___x_5938_ = 0;
v___x_5939_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5939_, 0, v___x_5937_);
lean_ctor_set_uint8(v___x_5939_, sizeof(void*)*1, v___x_5938_);
v___x_5940_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5940_, 0, v___x_5933_);
lean_ctor_set(v___x_5940_, 1, v___x_5939_);
v___x_5941_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4));
v___x_5942_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5942_, 0, v___x_5940_);
lean_ctor_set(v___x_5942_, 1, v___x_5941_);
v___x_5943_ = lean_box(1);
v___x_5944_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5944_, 0, v___x_5942_);
lean_ctor_set(v___x_5944_, 1, v___x_5943_);
v___x_5945_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__5));
v___x_5946_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5946_, 0, v___x_5944_);
lean_ctor_set(v___x_5946_, 1, v___x_5945_);
v___x_5947_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5947_, 0, v___x_5946_);
lean_ctor_set(v___x_5947_, 1, v___x_5932_);
v___x_5948_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6);
v___x_5949_ = l_Nat_reprFast(v_maxDischargeDepth_5901_);
lean_dec(v_maxDischargeDepth_5901_);
v___x_5950_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5950_, 0, v___x_5949_);
v___x_5951_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5951_, 0, v___x_5948_);
lean_ctor_set(v___x_5951_, 1, v___x_5950_);
v___x_5952_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5952_, 0, v___x_5951_);
lean_ctor_set_uint8(v___x_5952_, sizeof(void*)*1, v___x_5938_);
v___x_5953_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5953_, 0, v___x_5947_);
lean_ctor_set(v___x_5953_, 1, v___x_5952_);
v___x_5954_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5954_, 0, v___x_5953_);
lean_ctor_set(v___x_5954_, 1, v___x_5941_);
v___x_5955_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5955_, 0, v___x_5954_);
lean_ctor_set(v___x_5955_, 1, v___x_5943_);
v___x_5956_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__8));
v___x_5957_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5957_, 0, v___x_5955_);
lean_ctor_set(v___x_5957_, 1, v___x_5956_);
v___x_5958_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5958_, 0, v___x_5957_);
lean_ctor_set(v___x_5958_, 1, v___x_5932_);
v___x_5959_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__21, &l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21);
v___x_5960_ = lean_unsigned_to_nat(0u);
v___x_5961_ = l_Bool_repr___redArg(v_contextual_5902_);
v___x_5962_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5962_, 0, v___x_5959_);
lean_ctor_set(v___x_5962_, 1, v___x_5961_);
v___x_5963_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5963_, 0, v___x_5962_);
lean_ctor_set_uint8(v___x_5963_, sizeof(void*)*1, v___x_5938_);
v___x_5964_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5964_, 0, v___x_5958_);
lean_ctor_set(v___x_5964_, 1, v___x_5963_);
v___x_5965_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5965_, 0, v___x_5964_);
lean_ctor_set(v___x_5965_, 1, v___x_5941_);
v___x_5966_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5966_, 0, v___x_5965_);
lean_ctor_set(v___x_5966_, 1, v___x_5943_);
v___x_5967_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__10));
v___x_5968_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5968_, 0, v___x_5966_);
lean_ctor_set(v___x_5968_, 1, v___x_5967_);
v___x_5969_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5969_, 0, v___x_5968_);
lean_ctor_set(v___x_5969_, 1, v___x_5932_);
v___x_5970_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11);
v___x_5971_ = l_Bool_repr___redArg(v_memoize_5903_);
v___x_5972_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5972_, 0, v___x_5970_);
lean_ctor_set(v___x_5972_, 1, v___x_5971_);
v___x_5973_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5973_, 0, v___x_5972_);
lean_ctor_set_uint8(v___x_5973_, sizeof(void*)*1, v___x_5938_);
v___x_5974_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5974_, 0, v___x_5969_);
lean_ctor_set(v___x_5974_, 1, v___x_5973_);
v___x_5975_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5975_, 0, v___x_5974_);
lean_ctor_set(v___x_5975_, 1, v___x_5941_);
v___x_5976_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5976_, 0, v___x_5975_);
lean_ctor_set(v___x_5976_, 1, v___x_5943_);
v___x_5977_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__13));
v___x_5978_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5978_, 0, v___x_5976_);
lean_ctor_set(v___x_5978_, 1, v___x_5977_);
v___x_5979_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5979_, 0, v___x_5978_);
lean_ctor_set(v___x_5979_, 1, v___x_5932_);
v___x_5980_ = l_Bool_repr___redArg(v_singlePass_5904_);
v___x_5981_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5981_, 0, v___x_5959_);
lean_ctor_set(v___x_5981_, 1, v___x_5980_);
v___x_5982_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5982_, 0, v___x_5981_);
lean_ctor_set_uint8(v___x_5982_, sizeof(void*)*1, v___x_5938_);
v___x_5983_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5983_, 0, v___x_5979_);
lean_ctor_set(v___x_5983_, 1, v___x_5982_);
v___x_5984_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5984_, 0, v___x_5983_);
lean_ctor_set(v___x_5984_, 1, v___x_5941_);
v___x_5985_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5985_, 0, v___x_5984_);
lean_ctor_set(v___x_5985_, 1, v___x_5943_);
v___x_5986_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__1));
v___x_5987_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5987_, 0, v___x_5985_);
lean_ctor_set(v___x_5987_, 1, v___x_5986_);
v___x_5988_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5988_, 0, v___x_5987_);
lean_ctor_set(v___x_5988_, 1, v___x_5932_);
v___x_5989_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__4, &l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4);
v___x_5990_ = l_Bool_repr___redArg(v_zeta_5905_);
v___x_5991_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5991_, 0, v___x_5989_);
lean_ctor_set(v___x_5991_, 1, v___x_5990_);
v___x_5992_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5992_, 0, v___x_5991_);
lean_ctor_set_uint8(v___x_5992_, sizeof(void*)*1, v___x_5938_);
v___x_5993_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5993_, 0, v___x_5988_);
lean_ctor_set(v___x_5993_, 1, v___x_5992_);
v___x_5994_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5994_, 0, v___x_5993_);
lean_ctor_set(v___x_5994_, 1, v___x_5941_);
v___x_5995_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5995_, 0, v___x_5994_);
lean_ctor_set(v___x_5995_, 1, v___x_5943_);
v___x_5996_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__6));
v___x_5997_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5997_, 0, v___x_5995_);
lean_ctor_set(v___x_5997_, 1, v___x_5996_);
v___x_5998_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5998_, 0, v___x_5997_);
lean_ctor_set(v___x_5998_, 1, v___x_5932_);
v___x_5999_ = l_Bool_repr___redArg(v_beta_5906_);
v___x_6000_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6000_, 0, v___x_5989_);
lean_ctor_set(v___x_6000_, 1, v___x_5999_);
v___x_6001_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6001_, 0, v___x_6000_);
lean_ctor_set_uint8(v___x_6001_, sizeof(void*)*1, v___x_5938_);
v___x_6002_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6002_, 0, v___x_5998_);
lean_ctor_set(v___x_6002_, 1, v___x_6001_);
v___x_6003_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6003_, 0, v___x_6002_);
lean_ctor_set(v___x_6003_, 1, v___x_5941_);
v___x_6004_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6004_, 0, v___x_6003_);
lean_ctor_set(v___x_6004_, 1, v___x_5943_);
v___x_6005_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__8));
v___x_6006_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6006_, 0, v___x_6004_);
lean_ctor_set(v___x_6006_, 1, v___x_6005_);
v___x_6007_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6007_, 0, v___x_6006_);
lean_ctor_set(v___x_6007_, 1, v___x_5932_);
v___x_6008_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_6009_ = l_Bool_repr___redArg(v_eta_5907_);
v___x_6010_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6010_, 0, v___x_6008_);
lean_ctor_set(v___x_6010_, 1, v___x_6009_);
v___x_6011_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6011_, 0, v___x_6010_);
lean_ctor_set_uint8(v___x_6011_, sizeof(void*)*1, v___x_5938_);
v___x_6012_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6012_, 0, v___x_6007_);
lean_ctor_set(v___x_6012_, 1, v___x_6011_);
v___x_6013_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6013_, 0, v___x_6012_);
lean_ctor_set(v___x_6013_, 1, v___x_5941_);
v___x_6014_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6014_, 0, v___x_6013_);
lean_ctor_set(v___x_6014_, 1, v___x_5943_);
v___x_6015_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__10));
v___x_6016_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6016_, 0, v___x_6014_);
lean_ctor_set(v___x_6016_, 1, v___x_6015_);
v___x_6017_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6017_, 0, v___x_6016_);
lean_ctor_set(v___x_6017_, 1, v___x_5932_);
v___x_6018_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11);
v___x_6019_ = l_Lean_Meta_instReprEtaStructMode_repr(v_etaStruct_5908_, v___x_5960_);
v___x_6020_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6020_, 0, v___x_6018_);
lean_ctor_set(v___x_6020_, 1, v___x_6019_);
v___x_6021_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6021_, 0, v___x_6020_);
lean_ctor_set_uint8(v___x_6021_, sizeof(void*)*1, v___x_5938_);
v___x_6022_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6022_, 0, v___x_6017_);
lean_ctor_set(v___x_6022_, 1, v___x_6021_);
v___x_6023_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6023_, 0, v___x_6022_);
lean_ctor_set(v___x_6023_, 1, v___x_5941_);
v___x_6024_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6024_, 0, v___x_6023_);
lean_ctor_set(v___x_6024_, 1, v___x_5943_);
v___x_6025_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__13));
v___x_6026_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6026_, 0, v___x_6024_);
lean_ctor_set(v___x_6026_, 1, v___x_6025_);
v___x_6027_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6027_, 0, v___x_6026_);
lean_ctor_set(v___x_6027_, 1, v___x_5932_);
v___x_6028_ = l_Bool_repr___redArg(v_iota_5909_);
v___x_6029_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6029_, 0, v___x_5989_);
lean_ctor_set(v___x_6029_, 1, v___x_6028_);
v___x_6030_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6030_, 0, v___x_6029_);
lean_ctor_set_uint8(v___x_6030_, sizeof(void*)*1, v___x_5938_);
v___x_6031_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6031_, 0, v___x_6027_);
lean_ctor_set(v___x_6031_, 1, v___x_6030_);
v___x_6032_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6032_, 0, v___x_6031_);
lean_ctor_set(v___x_6032_, 1, v___x_5941_);
v___x_6033_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6033_, 0, v___x_6032_);
lean_ctor_set(v___x_6033_, 1, v___x_5943_);
v___x_6034_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__15));
v___x_6035_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6035_, 0, v___x_6033_);
lean_ctor_set(v___x_6035_, 1, v___x_6034_);
v___x_6036_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6036_, 0, v___x_6035_);
lean_ctor_set(v___x_6036_, 1, v___x_5932_);
v___x_6037_ = l_Bool_repr___redArg(v_proj_5910_);
v___x_6038_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6038_, 0, v___x_5989_);
lean_ctor_set(v___x_6038_, 1, v___x_6037_);
v___x_6039_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6039_, 0, v___x_6038_);
lean_ctor_set_uint8(v___x_6039_, sizeof(void*)*1, v___x_5938_);
v___x_6040_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6040_, 0, v___x_6036_);
lean_ctor_set(v___x_6040_, 1, v___x_6039_);
v___x_6041_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6041_, 0, v___x_6040_);
lean_ctor_set(v___x_6041_, 1, v___x_5941_);
v___x_6042_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6042_, 0, v___x_6041_);
lean_ctor_set(v___x_6042_, 1, v___x_5943_);
v___x_6043_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__17));
v___x_6044_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6044_, 0, v___x_6042_);
lean_ctor_set(v___x_6044_, 1, v___x_6043_);
v___x_6045_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6045_, 0, v___x_6044_);
lean_ctor_set(v___x_6045_, 1, v___x_5932_);
v___x_6046_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__18, &l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18);
v___x_6047_ = l_Bool_repr___redArg(v_decide_5911_);
v___x_6048_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6048_, 0, v___x_6046_);
lean_ctor_set(v___x_6048_, 1, v___x_6047_);
v___x_6049_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6049_, 0, v___x_6048_);
lean_ctor_set_uint8(v___x_6049_, sizeof(void*)*1, v___x_5938_);
v___x_6050_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6050_, 0, v___x_6045_);
lean_ctor_set(v___x_6050_, 1, v___x_6049_);
v___x_6051_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6051_, 0, v___x_6050_);
lean_ctor_set(v___x_6051_, 1, v___x_5941_);
v___x_6052_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6052_, 0, v___x_6051_);
lean_ctor_set(v___x_6052_, 1, v___x_5943_);
v___x_6053_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__15));
v___x_6054_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6054_, 0, v___x_6052_);
lean_ctor_set(v___x_6054_, 1, v___x_6053_);
v___x_6055_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6055_, 0, v___x_6054_);
lean_ctor_set(v___x_6055_, 1, v___x_5932_);
v___x_6056_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__32, &l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32);
v___x_6057_ = l_Bool_repr___redArg(v_arith_5912_);
v___x_6058_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6058_, 0, v___x_6056_);
lean_ctor_set(v___x_6058_, 1, v___x_6057_);
v___x_6059_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6059_, 0, v___x_6058_);
lean_ctor_set_uint8(v___x_6059_, sizeof(void*)*1, v___x_5938_);
v___x_6060_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6060_, 0, v___x_6055_);
lean_ctor_set(v___x_6060_, 1, v___x_6059_);
v___x_6061_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6061_, 0, v___x_6060_);
lean_ctor_set(v___x_6061_, 1, v___x_5941_);
v___x_6062_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6062_, 0, v___x_6061_);
lean_ctor_set(v___x_6062_, 1, v___x_5943_);
v___x_6063_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__20));
v___x_6064_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6064_, 0, v___x_6062_);
lean_ctor_set(v___x_6064_, 1, v___x_6063_);
v___x_6065_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6065_, 0, v___x_6064_);
lean_ctor_set(v___x_6065_, 1, v___x_5932_);
v___x_6066_ = l_Bool_repr___redArg(v_autoUnfold_5913_);
v___x_6067_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6067_, 0, v___x_5959_);
lean_ctor_set(v___x_6067_, 1, v___x_6066_);
v___x_6068_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6068_, 0, v___x_6067_);
lean_ctor_set_uint8(v___x_6068_, sizeof(void*)*1, v___x_5938_);
v___x_6069_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6069_, 0, v___x_6065_);
lean_ctor_set(v___x_6069_, 1, v___x_6068_);
v___x_6070_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6070_, 0, v___x_6069_);
lean_ctor_set(v___x_6070_, 1, v___x_5941_);
v___x_6071_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6071_, 0, v___x_6070_);
lean_ctor_set(v___x_6071_, 1, v___x_5943_);
v___x_6072_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__17));
v___x_6073_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6073_, 0, v___x_6071_);
lean_ctor_set(v___x_6073_, 1, v___x_6072_);
v___x_6074_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6074_, 0, v___x_6073_);
lean_ctor_set(v___x_6074_, 1, v___x_5932_);
v___x_6075_ = l_Bool_repr___redArg(v_dsimp_5914_);
v___x_6076_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6076_, 0, v___x_6056_);
lean_ctor_set(v___x_6076_, 1, v___x_6075_);
v___x_6077_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6077_, 0, v___x_6076_);
lean_ctor_set_uint8(v___x_6077_, sizeof(void*)*1, v___x_5938_);
v___x_6078_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6078_, 0, v___x_6074_);
lean_ctor_set(v___x_6078_, 1, v___x_6077_);
v___x_6079_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6079_, 0, v___x_6078_);
lean_ctor_set(v___x_6079_, 1, v___x_5941_);
v___x_6080_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6080_, 0, v___x_6079_);
lean_ctor_set(v___x_6080_, 1, v___x_5943_);
v___x_6081_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__23));
v___x_6082_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6082_, 0, v___x_6080_);
lean_ctor_set(v___x_6082_, 1, v___x_6081_);
v___x_6083_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6083_, 0, v___x_6082_);
lean_ctor_set(v___x_6083_, 1, v___x_5932_);
v___x_6084_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__24, &l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24);
v___x_6085_ = l_Bool_repr___redArg(v_failIfUnchanged_5915_);
v___x_6086_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6086_, 0, v___x_6084_);
lean_ctor_set(v___x_6086_, 1, v___x_6085_);
v___x_6087_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6087_, 0, v___x_6086_);
lean_ctor_set_uint8(v___x_6087_, sizeof(void*)*1, v___x_5938_);
v___x_6088_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6088_, 0, v___x_6083_);
lean_ctor_set(v___x_6088_, 1, v___x_6087_);
v___x_6089_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6089_, 0, v___x_6088_);
lean_ctor_set(v___x_6089_, 1, v___x_5941_);
v___x_6090_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6090_, 0, v___x_6089_);
lean_ctor_set(v___x_6090_, 1, v___x_5943_);
v___x_6091_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__19));
v___x_6092_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6092_, 0, v___x_6090_);
lean_ctor_set(v___x_6092_, 1, v___x_6091_);
v___x_6093_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6093_, 0, v___x_6092_);
lean_ctor_set(v___x_6093_, 1, v___x_5932_);
v___x_6094_ = l_Bool_repr___redArg(v_ground_5916_);
v___x_6095_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6095_, 0, v___x_6046_);
lean_ctor_set(v___x_6095_, 1, v___x_6094_);
v___x_6096_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6096_, 0, v___x_6095_);
lean_ctor_set_uint8(v___x_6096_, sizeof(void*)*1, v___x_5938_);
v___x_6097_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6097_, 0, v___x_6093_);
lean_ctor_set(v___x_6097_, 1, v___x_6096_);
v___x_6098_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6098_, 0, v___x_6097_);
lean_ctor_set(v___x_6098_, 1, v___x_5941_);
v___x_6099_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6099_, 0, v___x_6098_);
lean_ctor_set(v___x_6099_, 1, v___x_5943_);
v___x_6100_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__26));
v___x_6101_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6101_, 0, v___x_6099_);
lean_ctor_set(v___x_6101_, 1, v___x_6100_);
v___x_6102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6102_, 0, v___x_6101_);
lean_ctor_set(v___x_6102_, 1, v___x_5932_);
v___x_6103_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__27, &l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27);
v___x_6104_ = l_Bool_repr___redArg(v_unfoldPartialApp_5917_);
v___x_6105_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6105_, 0, v___x_6103_);
lean_ctor_set(v___x_6105_, 1, v___x_6104_);
v___x_6106_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6106_, 0, v___x_6105_);
lean_ctor_set_uint8(v___x_6106_, sizeof(void*)*1, v___x_5938_);
v___x_6107_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6107_, 0, v___x_6102_);
lean_ctor_set(v___x_6107_, 1, v___x_6106_);
v___x_6108_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6108_, 0, v___x_6107_);
lean_ctor_set(v___x_6108_, 1, v___x_5941_);
v___x_6109_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6109_, 0, v___x_6108_);
lean_ctor_set(v___x_6109_, 1, v___x_5943_);
v___x_6110_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__29));
v___x_6111_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6111_, 0, v___x_6109_);
lean_ctor_set(v___x_6111_, 1, v___x_6110_);
v___x_6112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6112_, 0, v___x_6111_);
lean_ctor_set(v___x_6112_, 1, v___x_5932_);
v___x_6113_ = l_Bool_repr___redArg(v_zetaDelta_5918_);
v___x_6114_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6114_, 0, v___x_6018_);
lean_ctor_set(v___x_6114_, 1, v___x_6113_);
v___x_6115_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6115_, 0, v___x_6114_);
lean_ctor_set_uint8(v___x_6115_, sizeof(void*)*1, v___x_5938_);
v___x_6116_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6116_, 0, v___x_6112_);
lean_ctor_set(v___x_6116_, 1, v___x_6115_);
v___x_6117_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6117_, 0, v___x_6116_);
lean_ctor_set(v___x_6117_, 1, v___x_5941_);
v___x_6118_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6118_, 0, v___x_6117_);
lean_ctor_set(v___x_6118_, 1, v___x_5943_);
v___x_6119_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__31));
v___x_6120_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6120_, 0, v___x_6118_);
lean_ctor_set(v___x_6120_, 1, v___x_6119_);
v___x_6121_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6121_, 0, v___x_6120_);
lean_ctor_set(v___x_6121_, 1, v___x_5932_);
v___x_6122_ = l_Bool_repr___redArg(v_index_5919_);
v___x_6123_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6123_, 0, v___x_6056_);
lean_ctor_set(v___x_6123_, 1, v___x_6122_);
v___x_6124_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6124_, 0, v___x_6123_);
lean_ctor_set_uint8(v___x_6124_, sizeof(void*)*1, v___x_5938_);
v___x_6125_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6125_, 0, v___x_6121_);
lean_ctor_set(v___x_6125_, 1, v___x_6124_);
v___x_6126_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6126_, 0, v___x_6125_);
lean_ctor_set(v___x_6126_, 1, v___x_5941_);
v___x_6127_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6127_, 0, v___x_6126_);
lean_ctor_set(v___x_6127_, 1, v___x_5943_);
v___x_6128_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__21));
v___x_6129_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6129_, 0, v___x_6127_);
lean_ctor_set(v___x_6129_, 1, v___x_6128_);
v___x_6130_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6130_, 0, v___x_6129_);
lean_ctor_set(v___x_6130_, 1, v___x_5932_);
v___x_6131_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22);
v___x_6132_ = l_Bool_repr___redArg(v_implicitDefEqProofs_5920_);
v___x_6133_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6133_, 0, v___x_6131_);
lean_ctor_set(v___x_6133_, 1, v___x_6132_);
v___x_6134_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6134_, 0, v___x_6133_);
lean_ctor_set_uint8(v___x_6134_, sizeof(void*)*1, v___x_5938_);
v___x_6135_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6135_, 0, v___x_6130_);
lean_ctor_set(v___x_6135_, 1, v___x_6134_);
v___x_6136_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6136_, 0, v___x_6135_);
lean_ctor_set(v___x_6136_, 1, v___x_5941_);
v___x_6137_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6137_, 0, v___x_6136_);
lean_ctor_set(v___x_6137_, 1, v___x_5943_);
v___x_6138_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__34));
v___x_6139_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6139_, 0, v___x_6137_);
lean_ctor_set(v___x_6139_, 1, v___x_6138_);
v___x_6140_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6140_, 0, v___x_6139_);
lean_ctor_set(v___x_6140_, 1, v___x_5932_);
v___x_6141_ = l_Bool_repr___redArg(v_zetaUnused_5921_);
v___x_6142_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6142_, 0, v___x_5959_);
lean_ctor_set(v___x_6142_, 1, v___x_6141_);
v___x_6143_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6143_, 0, v___x_6142_);
lean_ctor_set_uint8(v___x_6143_, sizeof(void*)*1, v___x_5938_);
v___x_6144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6144_, 0, v___x_6140_);
lean_ctor_set(v___x_6144_, 1, v___x_6143_);
v___x_6145_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6145_, 0, v___x_6144_);
lean_ctor_set(v___x_6145_, 1, v___x_5941_);
v___x_6146_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6146_, 0, v___x_6145_);
lean_ctor_set(v___x_6146_, 1, v___x_5943_);
v___x_6147_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__24));
v___x_6148_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6148_, 0, v___x_6146_);
lean_ctor_set(v___x_6148_, 1, v___x_6147_);
v___x_6149_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6149_, 0, v___x_6148_);
lean_ctor_set(v___x_6149_, 1, v___x_5932_);
v___x_6150_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25);
v___x_6151_ = l_Bool_repr___redArg(v_catchRuntime_5922_);
v___x_6152_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6152_, 0, v___x_6150_);
lean_ctor_set(v___x_6152_, 1, v___x_6151_);
v___x_6153_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6153_, 0, v___x_6152_);
lean_ctor_set_uint8(v___x_6153_, sizeof(void*)*1, v___x_5938_);
v___x_6154_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6154_, 0, v___x_6149_);
lean_ctor_set(v___x_6154_, 1, v___x_6153_);
v___x_6155_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6155_, 0, v___x_6154_);
lean_ctor_set(v___x_6155_, 1, v___x_5941_);
v___x_6156_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6156_, 0, v___x_6155_);
lean_ctor_set(v___x_6156_, 1, v___x_5943_);
v___x_6157_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__36));
v___x_6158_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6158_, 0, v___x_6156_);
lean_ctor_set(v___x_6158_, 1, v___x_6157_);
v___x_6159_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6159_, 0, v___x_6158_);
lean_ctor_set(v___x_6159_, 1, v___x_5932_);
v___x_6160_ = l_Bool_repr___redArg(v_zetaHave_5923_);
v___x_6161_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6161_, 0, v___x_5934_);
lean_ctor_set(v___x_6161_, 1, v___x_6160_);
v___x_6162_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6162_, 0, v___x_6161_);
lean_ctor_set_uint8(v___x_6162_, sizeof(void*)*1, v___x_5938_);
v___x_6163_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6163_, 0, v___x_6159_);
lean_ctor_set(v___x_6163_, 1, v___x_6162_);
v___x_6164_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6164_, 0, v___x_6163_);
lean_ctor_set(v___x_6164_, 1, v___x_5941_);
v___x_6165_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6165_, 0, v___x_6164_);
lean_ctor_set(v___x_6165_, 1, v___x_5943_);
v___x_6166_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__27));
v___x_6167_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6167_, 0, v___x_6165_);
lean_ctor_set(v___x_6167_, 1, v___x_6166_);
v___x_6168_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6168_, 0, v___x_6167_);
lean_ctor_set(v___x_6168_, 1, v___x_5932_);
v___x_6169_ = l_Bool_repr___redArg(v_letToHave_5924_);
v___x_6170_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6170_, 0, v___x_6018_);
lean_ctor_set(v___x_6170_, 1, v___x_6169_);
v___x_6171_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6171_, 0, v___x_6170_);
lean_ctor_set_uint8(v___x_6171_, sizeof(void*)*1, v___x_5938_);
v___x_6172_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6172_, 0, v___x_6168_);
lean_ctor_set(v___x_6172_, 1, v___x_6171_);
v___x_6173_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6173_, 0, v___x_6172_);
lean_ctor_set(v___x_6173_, 1, v___x_5941_);
v___x_6174_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6174_, 0, v___x_6173_);
lean_ctor_set(v___x_6174_, 1, v___x_5943_);
v___x_6175_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__29));
v___x_6176_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6176_, 0, v___x_6174_);
lean_ctor_set(v___x_6176_, 1, v___x_6175_);
v___x_6177_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6177_, 0, v___x_6176_);
lean_ctor_set(v___x_6177_, 1, v___x_5932_);
v___x_6178_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30);
v___x_6179_ = l_Bool_repr___redArg(v_congrConsts_5925_);
v___x_6180_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6180_, 0, v___x_6178_);
lean_ctor_set(v___x_6180_, 1, v___x_6179_);
v___x_6181_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6181_, 0, v___x_6180_);
lean_ctor_set_uint8(v___x_6181_, sizeof(void*)*1, v___x_5938_);
v___x_6182_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6182_, 0, v___x_6177_);
lean_ctor_set(v___x_6182_, 1, v___x_6181_);
v___x_6183_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6183_, 0, v___x_6182_);
lean_ctor_set(v___x_6183_, 1, v___x_5941_);
v___x_6184_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6184_, 0, v___x_6183_);
lean_ctor_set(v___x_6184_, 1, v___x_5943_);
v___x_6185_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__32));
v___x_6186_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6186_, 0, v___x_6184_);
lean_ctor_set(v___x_6186_, 1, v___x_6185_);
v___x_6187_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6187_, 0, v___x_6186_);
lean_ctor_set(v___x_6187_, 1, v___x_5932_);
v___x_6188_ = l_Bool_repr___redArg(v_bitVecOfNat_5926_);
v___x_6189_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6189_, 0, v___x_6178_);
lean_ctor_set(v___x_6189_, 1, v___x_6188_);
v___x_6190_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6190_, 0, v___x_6189_);
lean_ctor_set_uint8(v___x_6190_, sizeof(void*)*1, v___x_5938_);
v___x_6191_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6191_, 0, v___x_6187_);
lean_ctor_set(v___x_6191_, 1, v___x_6190_);
v___x_6192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6192_, 0, v___x_6191_);
lean_ctor_set(v___x_6192_, 1, v___x_5941_);
v___x_6193_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6193_, 0, v___x_6192_);
lean_ctor_set(v___x_6193_, 1, v___x_5943_);
v___x_6194_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__34));
v___x_6195_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6195_, 0, v___x_6193_);
lean_ctor_set(v___x_6195_, 1, v___x_6194_);
v___x_6196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6196_, 0, v___x_6195_);
lean_ctor_set(v___x_6196_, 1, v___x_5932_);
v___x_6197_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35);
v___x_6198_ = l_Bool_repr___redArg(v_warnExponents_5927_);
v___x_6199_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6199_, 0, v___x_6197_);
lean_ctor_set(v___x_6199_, 1, v___x_6198_);
v___x_6200_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6200_, 0, v___x_6199_);
lean_ctor_set_uint8(v___x_6200_, sizeof(void*)*1, v___x_5938_);
v___x_6201_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6201_, 0, v___x_6196_);
lean_ctor_set(v___x_6201_, 1, v___x_6200_);
v___x_6202_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6202_, 0, v___x_6201_);
lean_ctor_set(v___x_6202_, 1, v___x_5941_);
v___x_6203_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6203_, 0, v___x_6202_);
lean_ctor_set(v___x_6203_, 1, v___x_5943_);
v___x_6204_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__37));
v___x_6205_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6205_, 0, v___x_6203_);
lean_ctor_set(v___x_6205_, 1, v___x_6204_);
v___x_6206_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6206_, 0, v___x_6205_);
lean_ctor_set(v___x_6206_, 1, v___x_5932_);
v___x_6207_ = l_Bool_repr___redArg(v_suggestions_5928_);
v___x_6208_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6208_, 0, v___x_6178_);
lean_ctor_set(v___x_6208_, 1, v___x_6207_);
v___x_6209_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6209_, 0, v___x_6208_);
lean_ctor_set_uint8(v___x_6209_, sizeof(void*)*1, v___x_5938_);
v___x_6210_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6210_, 0, v___x_6206_);
lean_ctor_set(v___x_6210_, 1, v___x_6209_);
v___x_6211_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6211_, 0, v___x_6210_);
lean_ctor_set(v___x_6211_, 1, v___x_5941_);
v___x_6212_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6212_, 0, v___x_6211_);
lean_ctor_set(v___x_6212_, 1, v___x_5943_);
v___x_6213_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__39));
v___x_6214_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6214_, 0, v___x_6212_);
lean_ctor_set(v___x_6214_, 1, v___x_6213_);
v___x_6215_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6215_, 0, v___x_6214_);
lean_ctor_set(v___x_6215_, 1, v___x_5932_);
v___x_6216_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40);
v___x_6217_ = l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(v_maxSuggestions_5929_, v___x_5960_);
v___x_6218_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6218_, 0, v___x_6216_);
lean_ctor_set(v___x_6218_, 1, v___x_6217_);
v___x_6219_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6219_, 0, v___x_6218_);
lean_ctor_set_uint8(v___x_6219_, sizeof(void*)*1, v___x_5938_);
v___x_6220_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6220_, 0, v___x_6215_);
lean_ctor_set(v___x_6220_, 1, v___x_6219_);
v___x_6221_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6221_, 0, v___x_6220_);
lean_ctor_set(v___x_6221_, 1, v___x_5941_);
v___x_6222_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6222_, 0, v___x_6221_);
lean_ctor_set(v___x_6222_, 1, v___x_5943_);
v___x_6223_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__39));
v___x_6224_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6224_, 0, v___x_6222_);
lean_ctor_set(v___x_6224_, 1, v___x_6223_);
v___x_6225_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6225_, 0, v___x_6224_);
lean_ctor_set(v___x_6225_, 1, v___x_5932_);
v___x_6226_ = l_Bool_repr___redArg(v_locals_5930_);
v___x_6227_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6227_, 0, v___x_6046_);
lean_ctor_set(v___x_6227_, 1, v___x_6226_);
v___x_6228_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6228_, 0, v___x_6227_);
lean_ctor_set_uint8(v___x_6228_, sizeof(void*)*1, v___x_5938_);
v___x_6229_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6229_, 0, v___x_6225_);
lean_ctor_set(v___x_6229_, 1, v___x_6228_);
v___x_6230_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6230_, 0, v___x_6229_);
lean_ctor_set(v___x_6230_, 1, v___x_5941_);
v___x_6231_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6231_, 0, v___x_6230_);
lean_ctor_set(v___x_6231_, 1, v___x_5943_);
v___x_6232_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__41));
v___x_6233_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6233_, 0, v___x_6231_);
lean_ctor_set(v___x_6233_, 1, v___x_6232_);
v___x_6234_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6234_, 0, v___x_6233_);
lean_ctor_set(v___x_6234_, 1, v___x_5932_);
v___x_6235_ = l_Bool_repr___redArg(v_instances_5931_);
v___x_6236_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6236_, 0, v___x_6018_);
lean_ctor_set(v___x_6236_, 1, v___x_6235_);
v___x_6237_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6237_, 0, v___x_6236_);
lean_ctor_set_uint8(v___x_6237_, sizeof(void*)*1, v___x_5938_);
v___x_6238_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6238_, 0, v___x_6234_);
lean_ctor_set(v___x_6238_, 1, v___x_6237_);
v___x_6239_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_6240_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_6241_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6241_, 0, v___x_6240_);
lean_ctor_set(v___x_6241_, 1, v___x_6238_);
v___x_6242_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_6243_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6243_, 0, v___x_6241_);
lean_ctor_set(v___x_6243_, 1, v___x_6242_);
v___x_6244_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6244_, 0, v___x_6239_);
lean_ctor_set(v___x_6244_, 1, v___x_6243_);
v___x_6245_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6245_, 0, v___x_6244_);
lean_ctor_set_uint8(v___x_6245_, sizeof(void*)*1, v___x_5938_);
return v___x_6245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr(lean_object* v_x_6246_, lean_object* v_prec_6247_){
_start:
{
lean_object* v___x_6248_; 
v___x_6248_ = l_Lean_Meta_instReprConfig__1_repr___redArg(v_x_6246_);
return v___x_6248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___boxed(lean_object* v_x_6249_, lean_object* v_prec_6250_){
_start:
{
lean_object* v_res_6251_; 
v_res_6251_ = l_Lean_Meta_instReprConfig__1_repr(v_x_6249_, v_prec_6250_);
lean_dec(v_prec_6250_);
return v_res_6251_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(lean_object* v_a_6254_, lean_object* v_x_6255_){
_start:
{
if (lean_obj_tag(v_x_6255_) == 0)
{
uint8_t v___x_6256_; 
v___x_6256_ = 0;
return v___x_6256_;
}
else
{
lean_object* v_head_6257_; lean_object* v_tail_6258_; uint8_t v___x_6259_; 
v_head_6257_ = lean_ctor_get(v_x_6255_, 0);
v_tail_6258_ = lean_ctor_get(v_x_6255_, 1);
v___x_6259_ = lean_nat_dec_eq(v_a_6254_, v_head_6257_);
if (v___x_6259_ == 0)
{
v_x_6255_ = v_tail_6258_;
goto _start;
}
else
{
return v___x_6259_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0___boxed(lean_object* v_a_6261_, lean_object* v_x_6262_){
_start:
{
uint8_t v_res_6263_; lean_object* v_r_6264_; 
v_res_6263_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_a_6261_, v_x_6262_);
lean_dec(v_x_6262_);
lean_dec(v_a_6261_);
v_r_6264_ = lean_box(v_res_6263_);
return v_r_6264_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_contains(lean_object* v_x_6265_, lean_object* v_x_6266_){
_start:
{
switch(lean_obj_tag(v_x_6265_))
{
case 0:
{
uint8_t v___x_6267_; 
v___x_6267_ = 1;
return v___x_6267_;
}
case 1:
{
lean_object* v_idxs_6268_; uint8_t v___x_6269_; 
v_idxs_6268_ = lean_ctor_get(v_x_6265_, 0);
v___x_6269_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_x_6266_, v_idxs_6268_);
return v___x_6269_;
}
default: 
{
lean_object* v_idxs_6270_; uint8_t v___x_6271_; 
v_idxs_6270_ = lean_ctor_get(v_x_6265_, 0);
v___x_6271_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_x_6266_, v_idxs_6270_);
if (v___x_6271_ == 0)
{
uint8_t v___x_6272_; 
v___x_6272_ = 1;
return v___x_6272_;
}
else
{
uint8_t v___x_6273_; 
v___x_6273_ = 0;
return v___x_6273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_contains___boxed(lean_object* v_x_6274_, lean_object* v_x_6275_){
_start:
{
uint8_t v_res_6276_; lean_object* v_r_6277_; 
v_res_6276_ = l_Lean_Meta_Occurrences_contains(v_x_6274_, v_x_6275_);
lean_dec(v_x_6275_);
lean_dec(v_x_6274_);
v_r_6277_ = lean_box(v_res_6276_);
return v_r_6277_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_isAll(lean_object* v_x_6278_){
_start:
{
if (lean_obj_tag(v_x_6278_) == 0)
{
uint8_t v___x_6279_; 
v___x_6279_ = 1;
return v___x_6279_;
}
else
{
uint8_t v___x_6280_; 
v___x_6280_ = 0;
return v___x_6280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_isAll___boxed(lean_object* v_x_6281_){
_start:
{
uint8_t v_res_6282_; lean_object* v_r_6283_; 
v_res_6282_ = l_Lean_Meta_Occurrences_isAll(v_x_6281_);
lean_dec(v_x_6281_);
v_r_6283_ = lean_box(v_res_6282_);
return v_r_6283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(uint8_t v_x_6284_){
_start:
{
lean_object* v___x_6285_; lean_object* v___x_6286_; 
v___x_6285_ = lean_box(v_x_6284_);
v___x_6286_ = lean_obj_tag_nat(v___x_6285_);
lean_dec(v___x_6285_);
return v___x_6286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl___boxed(lean_object* v_x_6287_){
_start:
{
uint8_t v_x_4__boxed_6288_; lean_object* v_res_6289_; 
v_x_4__boxed_6288_ = lean_unbox(v_x_6287_);
v_res_6289_ = l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(v_x_4__boxed_6288_);
return v_res_6289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(lean_object* v_k_6290_){
_start:
{
lean_inc(v_k_6290_);
return v_k_6290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg___boxed(lean_object* v_k_6291_){
_start:
{
lean_object* v_res_6292_; 
v_res_6292_ = l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(v_k_6291_);
lean_dec(v_k_6291_);
return v_res_6292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim(lean_object* v_motive_6293_, lean_object* v_ctorIdx_6294_, uint8_t v_t_6295_, lean_object* v_h_6296_, lean_object* v_k_6297_){
_start:
{
lean_inc(v_k_6297_);
return v_k_6297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___boxed(lean_object* v_motive_6298_, lean_object* v_ctorIdx_6299_, lean_object* v_t_6300_, lean_object* v_h_6301_, lean_object* v_k_6302_){
_start:
{
uint8_t v_t_boxed_6303_; lean_object* v_res_6304_; 
v_t_boxed_6303_ = lean_unbox(v_t_6300_);
v_res_6304_ = l_Lean_Meta_ApplyNewGoals_ctorElim(v_motive_6298_, v_ctorIdx_6299_, v_t_boxed_6303_, v_h_6301_, v_k_6302_);
lean_dec(v_k_6302_);
lean_dec(v_ctorIdx_6299_);
return v_res_6304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(lean_object* v_nonDependentFirst_6305_){
_start:
{
lean_inc(v_nonDependentFirst_6305_);
return v_nonDependentFirst_6305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg___boxed(lean_object* v_nonDependentFirst_6306_){
_start:
{
lean_object* v_res_6307_; 
v_res_6307_ = l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(v_nonDependentFirst_6306_);
lean_dec(v_nonDependentFirst_6306_);
return v_res_6307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(lean_object* v_motive_6308_, uint8_t v_t_6309_, lean_object* v_h_6310_, lean_object* v_nonDependentFirst_6311_){
_start:
{
lean_inc(v_nonDependentFirst_6311_);
return v_nonDependentFirst_6311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___boxed(lean_object* v_motive_6312_, lean_object* v_t_6313_, lean_object* v_h_6314_, lean_object* v_nonDependentFirst_6315_){
_start:
{
uint8_t v_t_boxed_6316_; lean_object* v_res_6317_; 
v_t_boxed_6316_ = lean_unbox(v_t_6313_);
v_res_6317_ = l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(v_motive_6312_, v_t_boxed_6316_, v_h_6314_, v_nonDependentFirst_6315_);
lean_dec(v_nonDependentFirst_6315_);
return v_res_6317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(lean_object* v_nonDependentOnly_6318_){
_start:
{
lean_inc(v_nonDependentOnly_6318_);
return v_nonDependentOnly_6318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg___boxed(lean_object* v_nonDependentOnly_6319_){
_start:
{
lean_object* v_res_6320_; 
v_res_6320_ = l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(v_nonDependentOnly_6319_);
lean_dec(v_nonDependentOnly_6319_);
return v_res_6320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(lean_object* v_motive_6321_, uint8_t v_t_6322_, lean_object* v_h_6323_, lean_object* v_nonDependentOnly_6324_){
_start:
{
lean_inc(v_nonDependentOnly_6324_);
return v_nonDependentOnly_6324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___boxed(lean_object* v_motive_6325_, lean_object* v_t_6326_, lean_object* v_h_6327_, lean_object* v_nonDependentOnly_6328_){
_start:
{
uint8_t v_t_boxed_6329_; lean_object* v_res_6330_; 
v_t_boxed_6329_ = lean_unbox(v_t_6326_);
v_res_6330_ = l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(v_motive_6325_, v_t_boxed_6329_, v_h_6327_, v_nonDependentOnly_6328_);
lean_dec(v_nonDependentOnly_6328_);
return v_res_6330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg(lean_object* v_all_6331_){
_start:
{
lean_inc(v_all_6331_);
return v_all_6331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg___boxed(lean_object* v_all_6332_){
_start:
{
lean_object* v_res_6333_; 
v_res_6333_ = l_Lean_Meta_ApplyNewGoals_all_elim___redArg(v_all_6332_);
lean_dec(v_all_6332_);
return v_res_6333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim(lean_object* v_motive_6334_, uint8_t v_t_6335_, lean_object* v_h_6336_, lean_object* v_all_6337_){
_start:
{
lean_inc(v_all_6337_);
return v_all_6337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___boxed(lean_object* v_motive_6338_, lean_object* v_t_6339_, lean_object* v_h_6340_, lean_object* v_all_6341_){
_start:
{
uint8_t v_t_boxed_6342_; lean_object* v_res_6343_; 
v_t_boxed_6342_ = lean_unbox(v_t_6339_);
v_res_6343_ = l_Lean_Meta_ApplyNewGoals_all_elim(v_motive_6338_, v_t_boxed_6342_, v_h_6340_, v_all_6341_);
lean_dec(v_all_6341_);
return v_res_6343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_getConfigItems(lean_object* v_c_6357_){
_start:
{
lean_object* v___x_6358_; uint8_t v___x_6359_; 
v___x_6358_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
lean_inc(v_c_6357_);
v___x_6359_ = l_Lean_Syntax_isOfKind(v_c_6357_, v___x_6358_);
if (v___x_6359_ == 0)
{
lean_object* v___x_6360_; uint8_t v___x_6361_; 
v___x_6360_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__2));
lean_inc(v_c_6357_);
v___x_6361_ = l_Lean_Syntax_isOfKind(v_c_6357_, v___x_6360_);
if (v___x_6361_ == 0)
{
lean_object* v___x_6362_; uint8_t v___x_6363_; 
v___x_6362_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__4));
lean_inc(v_c_6357_);
v___x_6363_ = l_Lean_Syntax_isOfKind(v_c_6357_, v___x_6362_);
if (v___x_6363_ == 0)
{
lean_object* v___x_6364_; 
lean_dec(v_c_6357_);
v___x_6364_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
return v___x_6364_;
}
else
{
lean_object* v___x_6365_; lean_object* v___x_6366_; lean_object* v___x_6367_; 
v___x_6365_ = lean_unsigned_to_nat(1u);
v___x_6366_ = lean_mk_empty_array_with_capacity(v___x_6365_);
v___x_6367_ = lean_array_push(v___x_6366_, v_c_6357_);
return v___x_6367_;
}
}
else
{
lean_object* v___x_6368_; lean_object* v___x_6369_; lean_object* v___x_6370_; 
v___x_6368_ = lean_unsigned_to_nat(0u);
v___x_6369_ = l_Lean_Syntax_getArg(v_c_6357_, v___x_6368_);
lean_dec(v_c_6357_);
v___x_6370_ = l_Lean_Syntax_getArgs(v___x_6369_);
lean_dec(v___x_6369_);
return v___x_6370_;
}
}
else
{
lean_object* v___x_6371_; lean_object* v___x_6372_; lean_object* v___x_6373_; lean_object* v___x_6374_; uint8_t v___x_6375_; 
v___x_6371_ = l_Lean_Syntax_getArgs(v_c_6357_);
lean_dec(v_c_6357_);
v___x_6372_ = lean_unsigned_to_nat(0u);
v___x_6373_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_6374_ = lean_array_get_size(v___x_6371_);
v___x_6375_ = lean_nat_dec_lt(v___x_6372_, v___x_6374_);
if (v___x_6375_ == 0)
{
lean_dec_ref(v___x_6371_);
return v___x_6373_;
}
else
{
size_t v___x_6376_; size_t v___x_6377_; lean_object* v___x_6378_; 
v___x_6376_ = ((size_t)0ULL);
v___x_6377_ = lean_usize_of_nat(v___x_6374_);
v___x_6378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(v___x_6371_, v___x_6376_, v___x_6377_, v___x_6373_);
lean_dec_ref(v___x_6371_);
return v___x_6378_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(lean_object* v_as_6379_, size_t v_i_6380_, size_t v_stop_6381_, lean_object* v_b_6382_){
_start:
{
uint8_t v___x_6383_; 
v___x_6383_ = lean_usize_dec_eq(v_i_6380_, v_stop_6381_);
if (v___x_6383_ == 0)
{
lean_object* v___x_6384_; lean_object* v___x_6385_; lean_object* v___x_6386_; size_t v___x_6387_; size_t v___x_6388_; 
v___x_6384_ = lean_array_uget_borrowed(v_as_6379_, v_i_6380_);
lean_inc(v___x_6384_);
v___x_6385_ = l_Lean_Parser_Tactic_getConfigItems(v___x_6384_);
v___x_6386_ = l_Array_append___redArg(v_b_6382_, v___x_6385_);
lean_dec_ref(v___x_6385_);
v___x_6387_ = ((size_t)1ULL);
v___x_6388_ = lean_usize_add(v_i_6380_, v___x_6387_);
v_i_6380_ = v___x_6388_;
v_b_6382_ = v___x_6386_;
goto _start;
}
else
{
return v_b_6382_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0___boxed(lean_object* v_as_6390_, lean_object* v_i_6391_, lean_object* v_stop_6392_, lean_object* v_b_6393_){
_start:
{
size_t v_i_boxed_6394_; size_t v_stop_boxed_6395_; lean_object* v_res_6396_; 
v_i_boxed_6394_ = lean_unbox_usize(v_i_6391_);
lean_dec(v_i_6391_);
v_stop_boxed_6395_ = lean_unbox_usize(v_stop_6392_);
lean_dec(v_stop_6392_);
v_res_6396_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(v_as_6390_, v_i_boxed_6394_, v_stop_boxed_6395_, v_b_6393_);
lean_dec_ref(v_as_6390_);
return v_res_6396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_mkOptConfig(lean_object* v_items_6397_){
_start:
{
lean_object* v___x_6398_; lean_object* v___x_6399_; lean_object* v___x_6400_; lean_object* v___x_6401_; lean_object* v___x_6402_; 
v___x_6398_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__2));
v___x_6399_ = lean_box(2);
v___x_6400_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_6401_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6401_, 0, v___x_6399_);
lean_ctor_set(v___x_6401_, 1, v___x_6400_);
lean_ctor_set(v___x_6401_, 2, v_items_6397_);
v___x_6402_ = l_Lean_Syntax_node1(v___x_6399_, v___x_6398_, v___x_6401_);
return v___x_6402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_appendConfig(lean_object* v_cfg_6403_, lean_object* v_cfg_x27_6404_){
_start:
{
lean_object* v___x_6405_; lean_object* v___x_6406_; lean_object* v___x_6407_; lean_object* v___x_6408_; 
v___x_6405_ = l_Lean_Parser_Tactic_getConfigItems(v_cfg_6403_);
v___x_6406_ = l_Lean_Parser_Tactic_getConfigItems(v_cfg_x27_6404_);
v___x_6407_ = l_Array_append___redArg(v___x_6405_, v___x_6406_);
lean_dec_ref(v___x_6406_);
v___x_6408_ = l_Lean_Parser_Tactic_mkOptConfig(v___x_6407_);
return v___x_6408_;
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
