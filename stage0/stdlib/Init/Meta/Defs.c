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
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Substring_Raw_toName_spec__0(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Init.Meta.Defs"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Substring.Raw.toName"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_inc_ref(v_tail_1249_);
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
lean_inc_ref(v_tail_1395_);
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
lean_inc_ref(v_tail_1457_);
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
if (lean_obj_tag(v_x_1730_) == 0)
{
uint8_t v___x_1735_; 
v___x_1735_ = 0;
return v___x_1735_;
}
else
{
lean_object* v_n_1736_; lean_object* v_fields_1737_; lean_object* v_n_1738_; lean_object* v_fields_1739_; uint8_t v___x_1740_; 
v_n_1736_ = lean_ctor_get(v_x_1729_, 0);
v_fields_1737_ = lean_ctor_get(v_x_1729_, 1);
v_n_1738_ = lean_ctor_get(v_x_1730_, 0);
v_fields_1739_ = lean_ctor_get(v_x_1730_, 1);
v___x_1740_ = lean_name_eq(v_n_1736_, v_n_1738_);
if (v___x_1740_ == 0)
{
return v___x_1740_;
}
else
{
uint8_t v___x_1741_; 
v___x_1741_ = l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0(v_fields_1737_, v_fields_1739_);
return v___x_1741_;
}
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
case 0:
{
lean_object* v___x_1846_; 
v___x_1846_ = lean_box(0);
return v___x_1846_;
}
case 1:
{
lean_object* v_info_1847_; 
v_info_1847_ = lean_ctor_get(v_x_1845_, 0);
if (lean_obj_tag(v_info_1847_) == 2)
{
lean_object* v_args_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
v_args_1848_ = lean_ctor_get(v_x_1845_, 2);
v___x_1849_ = lean_array_get_size(v_args_1848_);
v___x_1850_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_args_1848_, v___x_1849_);
return v___x_1850_;
}
else
{
lean_object* v___x_1851_; 
lean_inc(v_info_1847_);
v___x_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1851_, 0, v_info_1847_);
return v___x_1851_;
}
}
default: 
{
lean_object* v_info_1852_; lean_object* v___x_1853_; 
v_info_1852_ = lean_ctor_get(v_x_1845_, 0);
lean_inc(v_info_1852_);
v___x_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1853_, 0, v_info_1852_);
return v___x_1853_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo_x3f___boxed(lean_object* v_x_1854_){
_start:
{
lean_object* v_res_1855_; 
v_res_1855_ = l_Lean_Syntax_getTailInfo_x3f(v_x_1854_);
lean_dec(v_x_1854_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg___boxed(lean_object* v_as_1856_, lean_object* v_i_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_as_1856_, v_i_1857_);
lean_dec_ref(v_as_1856_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(lean_object* v_as_1859_, lean_object* v_i_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v___x_1862_; 
v___x_1862_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___redArg(v_as_1859_, v_i_1860_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0___boxed(lean_object* v_as_1863_, lean_object* v_i_1864_, lean_object* v_a_1865_){
_start:
{
lean_object* v_res_1866_; 
v_res_1866_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_Syntax_getTailInfo_x3f_spec__0(v_as_1863_, v_i_1864_, v_a_1865_);
lean_dec_ref(v_as_1863_);
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo(lean_object* v_stx_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_1867_);
if (lean_obj_tag(v___x_1868_) == 0)
{
lean_object* v___x_1869_; 
v___x_1869_ = lean_box(2);
return v___x_1869_;
}
else
{
lean_object* v_val_1870_; 
v_val_1870_ = lean_ctor_get(v___x_1868_, 0);
lean_inc(v_val_1870_);
lean_dec_ref_known(v___x_1868_, 1);
return v_val_1870_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTailInfo___boxed(lean_object* v_stx_1871_){
_start:
{
lean_object* v_res_1872_; 
v_res_1872_ = l_Lean_Syntax_getTailInfo(v_stx_1871_);
lean_dec(v_stx_1871_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize(lean_object* v_stx_1873_){
_start:
{
lean_object* v___x_1874_; 
v___x_1874_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_1873_);
if (lean_obj_tag(v___x_1874_) == 0)
{
lean_object* v___x_1875_; 
v___x_1875_ = lean_unsigned_to_nat(0u);
return v___x_1875_;
}
else
{
lean_object* v_val_1876_; 
v_val_1876_ = lean_ctor_get(v___x_1874_, 0);
lean_inc(v_val_1876_);
lean_dec_ref_known(v___x_1874_, 1);
if (lean_obj_tag(v_val_1876_) == 0)
{
lean_object* v_trailing_1877_; lean_object* v_startPos_1878_; lean_object* v_stopPos_1879_; lean_object* v___x_1880_; 
v_trailing_1877_ = lean_ctor_get(v_val_1876_, 2);
lean_inc_ref(v_trailing_1877_);
lean_dec_ref_known(v_val_1876_, 4);
v_startPos_1878_ = lean_ctor_get(v_trailing_1877_, 1);
lean_inc(v_startPos_1878_);
v_stopPos_1879_ = lean_ctor_get(v_trailing_1877_, 2);
lean_inc(v_stopPos_1879_);
lean_dec_ref(v_trailing_1877_);
v___x_1880_ = lean_nat_sub(v_stopPos_1879_, v_startPos_1878_);
lean_dec(v_startPos_1878_);
lean_dec(v_stopPos_1879_);
return v___x_1880_;
}
else
{
lean_object* v___x_1881_; 
lean_dec(v_val_1876_);
v___x_1881_ = lean_unsigned_to_nat(0u);
return v___x_1881_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingSize___boxed(lean_object* v_stx_1882_){
_start:
{
lean_object* v_res_1883_; 
v_res_1883_ = l_Lean_Syntax_getTrailingSize(v_stx_1882_);
lean_dec(v_stx_1882_);
return v_res_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f(lean_object* v_stx_1884_){
_start:
{
lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1885_ = l_Lean_Syntax_getHeadInfo(v_stx_1884_);
v___x_1886_ = l_Lean_SourceInfo_getLeading_x3f(v___x_1885_);
lean_dec(v___x_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getLeading_x3f___boxed(lean_object* v_stx_1887_){
_start:
{
lean_object* v_res_1888_; 
v_res_1888_ = l_Lean_Syntax_getLeading_x3f(v_stx_1887_);
lean_dec(v_stx_1887_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f(lean_object* v_stx_1889_){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1890_ = l_Lean_Syntax_getTailInfo(v_stx_1889_);
v___x_1891_ = l_Lean_SourceInfo_getTrailing_x3f(v___x_1890_);
lean_dec(v___x_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailing_x3f___boxed(lean_object* v_stx_1892_){
_start:
{
lean_object* v_res_1893_; 
v_res_1893_ = l_Lean_Syntax_getTrailing_x3f(v_stx_1892_);
lean_dec(v_stx_1892_);
return v_res_1893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f(lean_object* v_stx_1894_, uint8_t v_canonicalOnly_1895_){
_start:
{
lean_object* v___x_1896_; lean_object* v___x_1897_; 
v___x_1896_ = l_Lean_Syntax_getTailInfo(v_stx_1894_);
v___x_1897_ = l_Lean_SourceInfo_getTrailingTailPos_x3f(v___x_1896_, v_canonicalOnly_1895_);
lean_dec(v___x_1896_);
return v___x_1897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getTrailingTailPos_x3f___boxed(lean_object* v_stx_1898_, lean_object* v_canonicalOnly_1899_){
_start:
{
uint8_t v_canonicalOnly_boxed_1900_; lean_object* v_res_1901_; 
v_canonicalOnly_boxed_1900_ = lean_unbox(v_canonicalOnly_1899_);
v_res_1901_ = l_Lean_Syntax_getTrailingTailPos_x3f(v_stx_1898_, v_canonicalOnly_boxed_1900_);
lean_dec(v_stx_1898_);
return v_res_1901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object* v_stx_1902_, uint8_t v_withLeading_1903_, uint8_t v_withTrailing_1904_){
_start:
{
lean_object* v___x_1905_; 
v___x_1905_ = l_Lean_Syntax_getHeadInfo(v_stx_1902_);
if (lean_obj_tag(v___x_1905_) == 0)
{
lean_object* v_leading_1906_; lean_object* v_pos_1907_; lean_object* v___x_1908_; 
v_leading_1906_ = lean_ctor_get(v___x_1905_, 0);
lean_inc_ref(v_leading_1906_);
v_pos_1907_ = lean_ctor_get(v___x_1905_, 1);
lean_inc(v_pos_1907_);
lean_dec_ref_known(v___x_1905_, 4);
v___x_1908_ = l_Lean_Syntax_getTailInfo(v_stx_1902_);
if (lean_obj_tag(v___x_1908_) == 0)
{
lean_object* v_trailing_1909_; lean_object* v_endPos_1910_; lean_object* v_str_1911_; lean_object* v_startPos_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1926_; 
v_trailing_1909_ = lean_ctor_get(v___x_1908_, 2);
lean_inc_ref(v_trailing_1909_);
v_endPos_1910_ = lean_ctor_get(v___x_1908_, 3);
lean_inc(v_endPos_1910_);
lean_dec_ref_known(v___x_1908_, 4);
v_str_1911_ = lean_ctor_get(v_leading_1906_, 0);
v_startPos_1912_ = lean_ctor_get(v_leading_1906_, 1);
v_isSharedCheck_1926_ = !lean_is_exclusive(v_leading_1906_);
if (v_isSharedCheck_1926_ == 0)
{
lean_object* v_unused_1927_; 
v_unused_1927_ = lean_ctor_get(v_leading_1906_, 2);
lean_dec(v_unused_1927_);
v___x_1914_ = v_leading_1906_;
v_isShared_1915_ = v_isSharedCheck_1926_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_startPos_1912_);
lean_inc(v_str_1911_);
lean_dec(v_leading_1906_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1926_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___y_1917_; lean_object* v___y_1918_; lean_object* v___y_1924_; 
if (v_withLeading_1903_ == 0)
{
lean_dec(v_startPos_1912_);
v___y_1924_ = v_pos_1907_;
goto v___jp_1923_;
}
else
{
lean_dec(v_pos_1907_);
v___y_1924_ = v_startPos_1912_;
goto v___jp_1923_;
}
v___jp_1916_:
{
lean_object* v___x_1920_; 
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 2, v___y_1918_);
lean_ctor_set(v___x_1914_, 1, v___y_1917_);
v___x_1920_ = v___x_1914_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_str_1911_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v___y_1917_);
lean_ctor_set(v_reuseFailAlloc_1922_, 2, v___y_1918_);
v___x_1920_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
lean_object* v___x_1921_; 
v___x_1921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
return v___x_1921_;
}
}
v___jp_1923_:
{
if (v_withTrailing_1904_ == 0)
{
lean_dec_ref(v_trailing_1909_);
v___y_1917_ = v___y_1924_;
v___y_1918_ = v_endPos_1910_;
goto v___jp_1916_;
}
else
{
lean_object* v_stopPos_1925_; 
lean_dec(v_endPos_1910_);
v_stopPos_1925_ = lean_ctor_get(v_trailing_1909_, 2);
lean_inc(v_stopPos_1925_);
lean_dec_ref(v_trailing_1909_);
v___y_1917_ = v___y_1924_;
v___y_1918_ = v_stopPos_1925_;
goto v___jp_1916_;
}
}
}
}
else
{
lean_object* v___x_1928_; 
lean_dec(v___x_1908_);
lean_dec(v_pos_1907_);
lean_dec_ref(v_leading_1906_);
v___x_1928_ = lean_box(0);
return v___x_1928_;
}
}
else
{
lean_object* v___x_1929_; 
lean_dec(v___x_1905_);
v___x_1929_ = lean_box(0);
return v___x_1929_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSubstring_x3f___boxed(lean_object* v_stx_1930_, lean_object* v_withLeading_1931_, lean_object* v_withTrailing_1932_){
_start:
{
uint8_t v_withLeading_boxed_1933_; uint8_t v_withTrailing_boxed_1934_; lean_object* v_res_1935_; 
v_withLeading_boxed_1933_ = lean_unbox(v_withLeading_1931_);
v_withTrailing_boxed_1934_ = lean_unbox(v_withTrailing_1932_);
v_res_1935_ = l_Lean_Syntax_getSubstring_x3f(v_stx_1930_, v_withLeading_boxed_1933_, v_withTrailing_boxed_1934_);
lean_dec(v_stx_1930_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(lean_object* v_a_1936_, lean_object* v_f_1937_, lean_object* v_i_1938_){
_start:
{
lean_object* v_zero_1939_; uint8_t v_isZero_1940_; 
v_zero_1939_ = lean_unsigned_to_nat(0u);
v_isZero_1940_ = lean_nat_dec_eq(v_i_1938_, v_zero_1939_);
if (v_isZero_1940_ == 1)
{
lean_object* v___x_1941_; 
lean_dec(v_i_1938_);
lean_dec_ref(v_f_1937_);
lean_dec_ref(v_a_1936_);
v___x_1941_ = lean_box(0);
return v___x_1941_;
}
else
{
lean_object* v_one_1942_; lean_object* v_n_1943_; lean_object* v_v_1944_; lean_object* v___x_1945_; 
v_one_1942_ = lean_unsigned_to_nat(1u);
v_n_1943_ = lean_nat_sub(v_i_1938_, v_one_1942_);
lean_dec(v_i_1938_);
v_v_1944_ = lean_array_fget_borrowed(v_a_1936_, v_n_1943_);
lean_inc_ref(v_f_1937_);
lean_inc(v_v_1944_);
v___x_1945_ = lean_apply_1(v_f_1937_, v_v_1944_);
if (lean_obj_tag(v___x_1945_) == 0)
{
v_i_1938_ = v_n_1943_;
goto _start;
}
else
{
lean_object* v_val_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1955_; 
lean_dec_ref(v_f_1937_);
v_val_1947_ = lean_ctor_get(v___x_1945_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1949_ = v___x_1945_;
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_val_1947_);
lean_dec(v___x_1945_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1951_; lean_object* v___x_1953_; 
v___x_1951_ = lean_array_fset(v_a_1936_, v_n_1943_, v_val_1947_);
lean_dec(v_n_1943_);
if (v_isShared_1950_ == 0)
{
lean_ctor_set(v___x_1949_, 0, v___x_1951_);
v___x_1953_ = v___x_1949_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast(lean_object* v_00_u03b1_1956_, lean_object* v_a_1957_, lean_object* v_f_1958_, lean_object* v_i_1959_){
_start:
{
lean_object* v___x_1960_; 
v___x_1960_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___redArg(v_a_1957_, v_f_1958_, v_i_1959_);
return v___x_1960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfoAux(lean_object* v_info_1961_, lean_object* v_x_1962_){
_start:
{
switch(lean_obj_tag(v_x_1962_))
{
case 0:
{
lean_object* v___x_1963_; 
lean_dec(v_info_1961_);
v___x_1963_ = lean_box(0);
return v___x_1963_;
}
case 1:
{
lean_object* v_info_1964_; lean_object* v_kind_1965_; lean_object* v_args_1966_; lean_object* v___x_1968_; uint8_t v_isShared_1969_; uint8_t v_isSharedCheck_1984_; 
v_info_1964_ = lean_ctor_get(v_x_1962_, 0);
v_kind_1965_ = lean_ctor_get(v_x_1962_, 1);
v_args_1966_ = lean_ctor_get(v_x_1962_, 2);
v_isSharedCheck_1984_ = !lean_is_exclusive(v_x_1962_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1968_ = v_x_1962_;
v_isShared_1969_ = v_isSharedCheck_1984_;
goto v_resetjp_1967_;
}
else
{
lean_inc(v_args_1966_);
lean_inc(v_kind_1965_);
lean_inc(v_info_1964_);
lean_dec(v_x_1962_);
v___x_1968_ = lean_box(0);
v_isShared_1969_ = v_isSharedCheck_1984_;
goto v_resetjp_1967_;
}
v_resetjp_1967_:
{
lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1970_ = lean_array_get_size(v_args_1966_);
v___x_1971_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(v_info_1961_, v_args_1966_, v___x_1970_);
if (lean_obj_tag(v___x_1971_) == 0)
{
lean_object* v___x_1972_; 
lean_del_object(v___x_1968_);
lean_dec(v_kind_1965_);
lean_dec(v_info_1964_);
v___x_1972_ = lean_box(0);
return v___x_1972_;
}
else
{
lean_object* v_val_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1983_; 
v_val_1973_ = lean_ctor_get(v___x_1971_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v___x_1971_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1975_ = v___x_1971_;
v_isShared_1976_ = v_isSharedCheck_1983_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_val_1973_);
lean_dec(v___x_1971_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_1983_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v___x_1978_; 
if (v_isShared_1969_ == 0)
{
lean_ctor_set(v___x_1968_, 2, v_val_1973_);
v___x_1978_ = v___x_1968_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_info_1964_);
lean_ctor_set(v_reuseFailAlloc_1982_, 1, v_kind_1965_);
lean_ctor_set(v_reuseFailAlloc_1982_, 2, v_val_1973_);
v___x_1978_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
lean_object* v___x_1980_; 
if (v_isShared_1976_ == 0)
{
lean_ctor_set(v___x_1975_, 0, v___x_1978_);
v___x_1980_ = v___x_1975_;
goto v_reusejp_1979_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v___x_1978_);
v___x_1980_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1979_;
}
v_reusejp_1979_:
{
return v___x_1980_;
}
}
}
}
}
}
case 2:
{
lean_object* v_val_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1993_; 
v_val_1985_ = lean_ctor_get(v_x_1962_, 1);
v_isSharedCheck_1993_ = !lean_is_exclusive(v_x_1962_);
if (v_isSharedCheck_1993_ == 0)
{
lean_object* v_unused_1994_; 
v_unused_1994_ = lean_ctor_get(v_x_1962_, 0);
lean_dec(v_unused_1994_);
v___x_1987_ = v_x_1962_;
v_isShared_1988_ = v_isSharedCheck_1993_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_val_1985_);
lean_dec(v_x_1962_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1993_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1990_; 
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 0, v_info_1961_);
v___x_1990_ = v___x_1987_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_info_1961_);
lean_ctor_set(v_reuseFailAlloc_1992_, 1, v_val_1985_);
v___x_1990_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
lean_object* v___x_1991_; 
v___x_1991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
return v___x_1991_;
}
}
}
default: 
{
lean_object* v_rawVal_1995_; lean_object* v_val_1996_; lean_object* v_preresolved_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2005_; 
v_rawVal_1995_ = lean_ctor_get(v_x_1962_, 1);
v_val_1996_ = lean_ctor_get(v_x_1962_, 2);
v_preresolved_1997_ = lean_ctor_get(v_x_1962_, 3);
v_isSharedCheck_2005_ = !lean_is_exclusive(v_x_1962_);
if (v_isSharedCheck_2005_ == 0)
{
lean_object* v_unused_2006_; 
v_unused_2006_ = lean_ctor_get(v_x_1962_, 0);
lean_dec(v_unused_2006_);
v___x_1999_ = v_x_1962_;
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_preresolved_1997_);
lean_inc(v_val_1996_);
lean_inc(v_rawVal_1995_);
lean_dec(v_x_1962_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___x_2002_; 
if (v_isShared_2000_ == 0)
{
lean_ctor_set(v___x_1999_, 0, v_info_1961_);
v___x_2002_ = v___x_1999_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v_info_1961_);
lean_ctor_set(v_reuseFailAlloc_2004_, 1, v_rawVal_1995_);
lean_ctor_set(v_reuseFailAlloc_2004_, 2, v_val_1996_);
lean_ctor_set(v_reuseFailAlloc_2004_, 3, v_preresolved_1997_);
v___x_2002_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
lean_object* v___x_2003_; 
v___x_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
return v___x_2003_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateLast___at___00Lean_Syntax_setTailInfoAux_spec__0(lean_object* v_info_2007_, lean_object* v_a_2008_, lean_object* v_i_2009_){
_start:
{
lean_object* v_zero_2010_; uint8_t v_isZero_2011_; 
v_zero_2010_ = lean_unsigned_to_nat(0u);
v_isZero_2011_ = lean_nat_dec_eq(v_i_2009_, v_zero_2010_);
if (v_isZero_2011_ == 1)
{
lean_object* v___x_2012_; 
lean_dec(v_i_2009_);
lean_dec_ref(v_a_2008_);
lean_dec(v_info_2007_);
v___x_2012_ = lean_box(0);
return v___x_2012_;
}
else
{
lean_object* v_one_2013_; lean_object* v_n_2014_; lean_object* v_v_2015_; lean_object* v___x_2016_; 
v_one_2013_ = lean_unsigned_to_nat(1u);
v_n_2014_ = lean_nat_sub(v_i_2009_, v_one_2013_);
lean_dec(v_i_2009_);
v_v_2015_ = lean_array_fget_borrowed(v_a_2008_, v_n_2014_);
lean_inc(v_v_2015_);
lean_inc(v_info_2007_);
v___x_2016_ = l_Lean_Syntax_setTailInfoAux(v_info_2007_, v_v_2015_);
if (lean_obj_tag(v___x_2016_) == 0)
{
v_i_2009_ = v_n_2014_;
goto _start;
}
else
{
lean_object* v_val_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2026_; 
lean_dec(v_info_2007_);
v_val_2018_ = lean_ctor_get(v___x_2016_, 0);
v_isSharedCheck_2026_ = !lean_is_exclusive(v___x_2016_);
if (v_isSharedCheck_2026_ == 0)
{
v___x_2020_ = v___x_2016_;
v_isShared_2021_ = v_isSharedCheck_2026_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_val_2018_);
lean_dec(v___x_2016_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2026_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2022_; lean_object* v___x_2024_; 
v___x_2022_ = lean_array_fset(v_a_2008_, v_n_2014_, v_val_2018_);
lean_dec(v_n_2014_);
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 0, v___x_2022_);
v___x_2024_ = v___x_2020_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v___x_2022_);
v___x_2024_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
return v___x_2024_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setTailInfo(lean_object* v_stx_2027_, lean_object* v_info_2028_){
_start:
{
lean_object* v___x_2029_; 
lean_inc(v_stx_2027_);
v___x_2029_ = l_Lean_Syntax_setTailInfoAux(v_info_2028_, v_stx_2027_);
if (lean_obj_tag(v___x_2029_) == 0)
{
return v_stx_2027_;
}
else
{
lean_object* v_val_2030_; 
lean_dec(v_stx_2027_);
v_val_2030_ = lean_ctor_get(v___x_2029_, 0);
lean_inc(v_val_2030_);
lean_dec_ref_known(v___x_2029_, 1);
return v_val_2030_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_unsetTrailing(lean_object* v_stx_2031_){
_start:
{
lean_object* v___x_2032_; 
v___x_2032_ = l_Lean_Syntax_getTailInfo(v_stx_2031_);
if (lean_obj_tag(v___x_2032_) == 0)
{
lean_object* v_trailing_2033_; lean_object* v_leading_2034_; lean_object* v_pos_2035_; lean_object* v_endPos_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2054_; 
v_trailing_2033_ = lean_ctor_get(v___x_2032_, 2);
v_leading_2034_ = lean_ctor_get(v___x_2032_, 0);
v_pos_2035_ = lean_ctor_get(v___x_2032_, 1);
v_endPos_2036_ = lean_ctor_get(v___x_2032_, 3);
v_isSharedCheck_2054_ = !lean_is_exclusive(v___x_2032_);
if (v_isSharedCheck_2054_ == 0)
{
v___x_2038_ = v___x_2032_;
v_isShared_2039_ = v_isSharedCheck_2054_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_endPos_2036_);
lean_inc(v_trailing_2033_);
lean_inc(v_pos_2035_);
lean_inc(v_leading_2034_);
lean_dec(v___x_2032_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2054_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v_str_2040_; lean_object* v_startPos_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2052_; 
v_str_2040_ = lean_ctor_get(v_trailing_2033_, 0);
v_startPos_2041_ = lean_ctor_get(v_trailing_2033_, 1);
v_isSharedCheck_2052_ = !lean_is_exclusive(v_trailing_2033_);
if (v_isSharedCheck_2052_ == 0)
{
lean_object* v_unused_2053_; 
v_unused_2053_ = lean_ctor_get(v_trailing_2033_, 2);
lean_dec(v_unused_2053_);
v___x_2043_ = v_trailing_2033_;
v_isShared_2044_ = v_isSharedCheck_2052_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_startPos_2041_);
lean_inc(v_str_2040_);
lean_dec(v_trailing_2033_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2052_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v___x_2046_; 
lean_inc(v_startPos_2041_);
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 2, v_startPos_2041_);
v___x_2046_ = v___x_2043_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v_str_2040_);
lean_ctor_set(v_reuseFailAlloc_2051_, 1, v_startPos_2041_);
lean_ctor_set(v_reuseFailAlloc_2051_, 2, v_startPos_2041_);
v___x_2046_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
lean_object* v___x_2048_; 
if (v_isShared_2039_ == 0)
{
lean_ctor_set(v___x_2038_, 2, v___x_2046_);
v___x_2048_ = v___x_2038_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2050_; 
v_reuseFailAlloc_2050_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2050_, 0, v_leading_2034_);
lean_ctor_set(v_reuseFailAlloc_2050_, 1, v_pos_2035_);
lean_ctor_set(v_reuseFailAlloc_2050_, 2, v___x_2046_);
lean_ctor_set(v_reuseFailAlloc_2050_, 3, v_endPos_2036_);
v___x_2048_ = v_reuseFailAlloc_2050_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
lean_object* v___x_2049_; 
v___x_2049_ = l_Lean_Syntax_setTailInfo(v_stx_2031_, v___x_2048_);
return v___x_2049_;
}
}
}
}
}
else
{
lean_dec(v___x_2032_);
return v_stx_2031_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(lean_object* v_a_2055_, lean_object* v_f_2056_, lean_object* v_i_2057_){
_start:
{
lean_object* v___x_2058_; uint8_t v___x_2059_; 
v___x_2058_ = lean_array_get_size(v_a_2055_);
v___x_2059_ = lean_nat_dec_lt(v_i_2057_, v___x_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; 
lean_dec(v_i_2057_);
lean_dec_ref(v_f_2056_);
lean_dec_ref(v_a_2055_);
v___x_2060_ = lean_box(0);
return v___x_2060_;
}
else
{
lean_object* v_v_2061_; lean_object* v___x_2062_; 
v_v_2061_ = lean_array_fget_borrowed(v_a_2055_, v_i_2057_);
lean_inc_ref(v_f_2056_);
lean_inc(v_v_2061_);
v___x_2062_ = lean_apply_1(v_f_2056_, v_v_2061_);
if (lean_obj_tag(v___x_2062_) == 0)
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2063_ = lean_unsigned_to_nat(1u);
v___x_2064_ = lean_nat_add(v_i_2057_, v___x_2063_);
lean_dec(v_i_2057_);
v_i_2057_ = v___x_2064_;
goto _start;
}
else
{
lean_object* v_val_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2074_; 
lean_dec_ref(v_f_2056_);
v_val_2066_ = lean_ctor_get(v___x_2062_, 0);
v_isSharedCheck_2074_ = !lean_is_exclusive(v___x_2062_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2068_ = v___x_2062_;
v_isShared_2069_ = v_isSharedCheck_2074_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_val_2066_);
lean_dec(v___x_2062_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2074_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___x_2070_; lean_object* v___x_2072_; 
v___x_2070_ = lean_array_fset(v_a_2055_, v_i_2057_, v_val_2066_);
lean_dec(v_i_2057_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 0, v___x_2070_);
v___x_2072_ = v___x_2068_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v___x_2070_);
v___x_2072_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
return v___x_2072_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(lean_object* v_00_u03b1_2075_, lean_object* v_inst_2076_, lean_object* v_a_2077_, lean_object* v_f_2078_, lean_object* v_i_2079_){
_start:
{
lean_object* v___x_2080_; 
v___x_2080_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___redArg(v_a_2077_, v_f_2078_, v_i_2079_);
return v___x_2080_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___boxed(lean_object* v_00_u03b1_2081_, lean_object* v_inst_2082_, lean_object* v_a_2083_, lean_object* v_f_2084_, lean_object* v_i_2085_){
_start:
{
lean_object* v_res_2086_; 
v_res_2086_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst(v_00_u03b1_2081_, v_inst_2082_, v_a_2083_, v_f_2084_, v_i_2085_);
lean_dec(v_inst_2082_);
return v_res_2086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfoAux(lean_object* v_info_2087_, lean_object* v_x_2088_){
_start:
{
switch(lean_obj_tag(v_x_2088_))
{
case 0:
{
lean_object* v___x_2089_; 
lean_dec(v_info_2087_);
v___x_2089_ = lean_box(0);
return v___x_2089_;
}
case 1:
{
lean_object* v_info_2090_; lean_object* v_kind_2091_; lean_object* v_args_2092_; lean_object* v___x_2094_; uint8_t v_isShared_2095_; uint8_t v_isSharedCheck_2110_; 
v_info_2090_ = lean_ctor_get(v_x_2088_, 0);
v_kind_2091_ = lean_ctor_get(v_x_2088_, 1);
v_args_2092_ = lean_ctor_get(v_x_2088_, 2);
v_isSharedCheck_2110_ = !lean_is_exclusive(v_x_2088_);
if (v_isSharedCheck_2110_ == 0)
{
v___x_2094_ = v_x_2088_;
v_isShared_2095_ = v_isSharedCheck_2110_;
goto v_resetjp_2093_;
}
else
{
lean_inc(v_args_2092_);
lean_inc(v_kind_2091_);
lean_inc(v_info_2090_);
lean_dec(v_x_2088_);
v___x_2094_ = lean_box(0);
v_isShared_2095_ = v_isSharedCheck_2110_;
goto v_resetjp_2093_;
}
v_resetjp_2093_:
{
lean_object* v___x_2096_; lean_object* v___x_2097_; 
v___x_2096_ = lean_unsigned_to_nat(0u);
v___x_2097_ = l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(v_info_2087_, v_args_2092_, v___x_2096_);
if (lean_obj_tag(v___x_2097_) == 0)
{
lean_object* v___x_2098_; 
lean_del_object(v___x_2094_);
lean_dec(v_kind_2091_);
lean_dec(v_info_2090_);
v___x_2098_ = lean_box(0);
return v___x_2098_;
}
else
{
lean_object* v_val_2099_; lean_object* v___x_2101_; uint8_t v_isShared_2102_; uint8_t v_isSharedCheck_2109_; 
v_val_2099_ = lean_ctor_get(v___x_2097_, 0);
v_isSharedCheck_2109_ = !lean_is_exclusive(v___x_2097_);
if (v_isSharedCheck_2109_ == 0)
{
v___x_2101_ = v___x_2097_;
v_isShared_2102_ = v_isSharedCheck_2109_;
goto v_resetjp_2100_;
}
else
{
lean_inc(v_val_2099_);
lean_dec(v___x_2097_);
v___x_2101_ = lean_box(0);
v_isShared_2102_ = v_isSharedCheck_2109_;
goto v_resetjp_2100_;
}
v_resetjp_2100_:
{
lean_object* v___x_2104_; 
if (v_isShared_2095_ == 0)
{
lean_ctor_set(v___x_2094_, 2, v_val_2099_);
v___x_2104_ = v___x_2094_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v_info_2090_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_kind_2091_);
lean_ctor_set(v_reuseFailAlloc_2108_, 2, v_val_2099_);
v___x_2104_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2106_; 
if (v_isShared_2102_ == 0)
{
lean_ctor_set(v___x_2101_, 0, v___x_2104_);
v___x_2106_ = v___x_2101_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v___x_2104_);
v___x_2106_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
return v___x_2106_;
}
}
}
}
}
}
case 2:
{
lean_object* v_val_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2119_; 
v_val_2111_ = lean_ctor_get(v_x_2088_, 1);
v_isSharedCheck_2119_ = !lean_is_exclusive(v_x_2088_);
if (v_isSharedCheck_2119_ == 0)
{
lean_object* v_unused_2120_; 
v_unused_2120_ = lean_ctor_get(v_x_2088_, 0);
lean_dec(v_unused_2120_);
v___x_2113_ = v_x_2088_;
v_isShared_2114_ = v_isSharedCheck_2119_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_val_2111_);
lean_dec(v_x_2088_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2119_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2116_; 
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 0, v_info_2087_);
v___x_2116_ = v___x_2113_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v_info_2087_);
lean_ctor_set(v_reuseFailAlloc_2118_, 1, v_val_2111_);
v___x_2116_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
lean_object* v___x_2117_; 
v___x_2117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2117_, 0, v___x_2116_);
return v___x_2117_;
}
}
}
default: 
{
lean_object* v_rawVal_2121_; lean_object* v_val_2122_; lean_object* v_preresolved_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2131_; 
v_rawVal_2121_ = lean_ctor_get(v_x_2088_, 1);
v_val_2122_ = lean_ctor_get(v_x_2088_, 2);
v_preresolved_2123_ = lean_ctor_get(v_x_2088_, 3);
v_isSharedCheck_2131_ = !lean_is_exclusive(v_x_2088_);
if (v_isSharedCheck_2131_ == 0)
{
lean_object* v_unused_2132_; 
v_unused_2132_ = lean_ctor_get(v_x_2088_, 0);
lean_dec(v_unused_2132_);
v___x_2125_ = v_x_2088_;
v_isShared_2126_ = v_isSharedCheck_2131_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_preresolved_2123_);
lean_inc(v_val_2122_);
lean_inc(v_rawVal_2121_);
lean_dec(v_x_2088_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2131_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2128_; 
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v_info_2087_);
v___x_2128_ = v___x_2125_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v_info_2087_);
lean_ctor_set(v_reuseFailAlloc_2130_, 1, v_rawVal_2121_);
lean_ctor_set(v_reuseFailAlloc_2130_, 2, v_val_2122_);
lean_ctor_set(v_reuseFailAlloc_2130_, 3, v_preresolved_2123_);
v___x_2128_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
lean_object* v___x_2129_; 
v___x_2129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2128_);
return v___x_2129_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_updateFirst___at___00Lean_Syntax_setHeadInfoAux_spec__0(lean_object* v_info_2133_, lean_object* v_a_2134_, lean_object* v_i_2135_){
_start:
{
lean_object* v___x_2136_; uint8_t v___x_2137_; 
v___x_2136_ = lean_array_get_size(v_a_2134_);
v___x_2137_ = lean_nat_dec_lt(v_i_2135_, v___x_2136_);
if (v___x_2137_ == 0)
{
lean_object* v___x_2138_; 
lean_dec(v_i_2135_);
lean_dec_ref(v_a_2134_);
lean_dec(v_info_2133_);
v___x_2138_ = lean_box(0);
return v___x_2138_;
}
else
{
lean_object* v_v_2139_; lean_object* v___x_2140_; 
v_v_2139_ = lean_array_fget_borrowed(v_a_2134_, v_i_2135_);
lean_inc(v_v_2139_);
lean_inc(v_info_2133_);
v___x_2140_ = l_Lean_Syntax_setHeadInfoAux(v_info_2133_, v_v_2139_);
if (lean_obj_tag(v___x_2140_) == 0)
{
lean_object* v___x_2141_; lean_object* v___x_2142_; 
v___x_2141_ = lean_unsigned_to_nat(1u);
v___x_2142_ = lean_nat_add(v_i_2135_, v___x_2141_);
lean_dec(v_i_2135_);
v_i_2135_ = v___x_2142_;
goto _start;
}
else
{
lean_object* v_val_2144_; lean_object* v___x_2146_; uint8_t v_isShared_2147_; uint8_t v_isSharedCheck_2152_; 
lean_dec(v_info_2133_);
v_val_2144_ = lean_ctor_get(v___x_2140_, 0);
v_isSharedCheck_2152_ = !lean_is_exclusive(v___x_2140_);
if (v_isSharedCheck_2152_ == 0)
{
v___x_2146_ = v___x_2140_;
v_isShared_2147_ = v_isSharedCheck_2152_;
goto v_resetjp_2145_;
}
else
{
lean_inc(v_val_2144_);
lean_dec(v___x_2140_);
v___x_2146_ = lean_box(0);
v_isShared_2147_ = v_isSharedCheck_2152_;
goto v_resetjp_2145_;
}
v_resetjp_2145_:
{
lean_object* v___x_2148_; lean_object* v___x_2150_; 
v___x_2148_ = lean_array_fset(v_a_2134_, v_i_2135_, v_val_2144_);
lean_dec(v_i_2135_);
if (v_isShared_2147_ == 0)
{
lean_ctor_set(v___x_2146_, 0, v___x_2148_);
v___x_2150_ = v___x_2146_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v___x_2148_);
v___x_2150_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
return v___x_2150_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setHeadInfo(lean_object* v_stx_2153_, lean_object* v_info_2154_){
_start:
{
lean_object* v___x_2155_; 
lean_inc(v_stx_2153_);
v___x_2155_ = l_Lean_Syntax_setHeadInfoAux(v_info_2154_, v_stx_2153_);
if (lean_obj_tag(v___x_2155_) == 0)
{
return v_stx_2153_;
}
else
{
lean_object* v_val_2156_; 
lean_dec(v_stx_2153_);
v_val_2156_ = lean_ctor_get(v___x_2155_, 0);
lean_inc(v_val_2156_);
lean_dec_ref_known(v___x_2155_, 1);
return v_val_2156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setInfo(lean_object* v_info_2157_, lean_object* v_x_2158_){
_start:
{
switch(lean_obj_tag(v_x_2158_))
{
case 0:
{
lean_dec(v_info_2157_);
return v_x_2158_;
}
case 1:
{
lean_object* v_kind_2159_; lean_object* v_args_2160_; lean_object* v___x_2162_; uint8_t v_isShared_2163_; uint8_t v_isSharedCheck_2167_; 
v_kind_2159_ = lean_ctor_get(v_x_2158_, 1);
v_args_2160_ = lean_ctor_get(v_x_2158_, 2);
v_isSharedCheck_2167_ = !lean_is_exclusive(v_x_2158_);
if (v_isSharedCheck_2167_ == 0)
{
lean_object* v_unused_2168_; 
v_unused_2168_ = lean_ctor_get(v_x_2158_, 0);
lean_dec(v_unused_2168_);
v___x_2162_ = v_x_2158_;
v_isShared_2163_ = v_isSharedCheck_2167_;
goto v_resetjp_2161_;
}
else
{
lean_inc(v_args_2160_);
lean_inc(v_kind_2159_);
lean_dec(v_x_2158_);
v___x_2162_ = lean_box(0);
v_isShared_2163_ = v_isSharedCheck_2167_;
goto v_resetjp_2161_;
}
v_resetjp_2161_:
{
lean_object* v___x_2165_; 
if (v_isShared_2163_ == 0)
{
lean_ctor_set(v___x_2162_, 0, v_info_2157_);
v___x_2165_ = v___x_2162_;
goto v_reusejp_2164_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v_info_2157_);
lean_ctor_set(v_reuseFailAlloc_2166_, 1, v_kind_2159_);
lean_ctor_set(v_reuseFailAlloc_2166_, 2, v_args_2160_);
v___x_2165_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2164_;
}
v_reusejp_2164_:
{
return v___x_2165_;
}
}
}
case 2:
{
lean_object* v_val_2169_; lean_object* v___x_2171_; uint8_t v_isShared_2172_; uint8_t v_isSharedCheck_2176_; 
v_val_2169_ = lean_ctor_get(v_x_2158_, 1);
v_isSharedCheck_2176_ = !lean_is_exclusive(v_x_2158_);
if (v_isSharedCheck_2176_ == 0)
{
lean_object* v_unused_2177_; 
v_unused_2177_ = lean_ctor_get(v_x_2158_, 0);
lean_dec(v_unused_2177_);
v___x_2171_ = v_x_2158_;
v_isShared_2172_ = v_isSharedCheck_2176_;
goto v_resetjp_2170_;
}
else
{
lean_inc(v_val_2169_);
lean_dec(v_x_2158_);
v___x_2171_ = lean_box(0);
v_isShared_2172_ = v_isSharedCheck_2176_;
goto v_resetjp_2170_;
}
v_resetjp_2170_:
{
lean_object* v___x_2174_; 
if (v_isShared_2172_ == 0)
{
lean_ctor_set(v___x_2171_, 0, v_info_2157_);
v___x_2174_ = v___x_2171_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v_info_2157_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v_val_2169_);
v___x_2174_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
return v___x_2174_;
}
}
}
default: 
{
lean_object* v_rawVal_2178_; lean_object* v_val_2179_; lean_object* v_preresolved_2180_; lean_object* v___x_2182_; uint8_t v_isShared_2183_; uint8_t v_isSharedCheck_2187_; 
v_rawVal_2178_ = lean_ctor_get(v_x_2158_, 1);
v_val_2179_ = lean_ctor_get(v_x_2158_, 2);
v_preresolved_2180_ = lean_ctor_get(v_x_2158_, 3);
v_isSharedCheck_2187_ = !lean_is_exclusive(v_x_2158_);
if (v_isSharedCheck_2187_ == 0)
{
lean_object* v_unused_2188_; 
v_unused_2188_ = lean_ctor_get(v_x_2158_, 0);
lean_dec(v_unused_2188_);
v___x_2182_ = v_x_2158_;
v_isShared_2183_ = v_isSharedCheck_2187_;
goto v_resetjp_2181_;
}
else
{
lean_inc(v_preresolved_2180_);
lean_inc(v_val_2179_);
lean_inc(v_rawVal_2178_);
lean_dec(v_x_2158_);
v___x_2182_ = lean_box(0);
v_isShared_2183_ = v_isSharedCheck_2187_;
goto v_resetjp_2181_;
}
v_resetjp_2181_:
{
lean_object* v___x_2185_; 
if (v_isShared_2183_ == 0)
{
lean_ctor_set(v___x_2182_, 0, v_info_2157_);
v___x_2185_ = v___x_2182_;
goto v_reusejp_2184_;
}
else
{
lean_object* v_reuseFailAlloc_2186_; 
v_reuseFailAlloc_2186_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2186_, 0, v_info_2157_);
lean_ctor_set(v_reuseFailAlloc_2186_, 1, v_rawVal_2178_);
lean_ctor_set(v_reuseFailAlloc_2186_, 2, v_val_2179_);
lean_ctor_set(v_reuseFailAlloc_2186_, 3, v_preresolved_2180_);
v___x_2185_ = v_reuseFailAlloc_2186_;
goto v_reusejp_2184_;
}
v_reusejp_2184_:
{
return v___x_2185_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getHead_x3f(lean_object* v_x_2192_){
_start:
{
switch(lean_obj_tag(v_x_2192_))
{
case 0:
{
lean_object* v___x_2193_; 
v___x_2193_ = lean_box(0);
return v___x_2193_;
}
case 1:
{
lean_object* v_info_2194_; 
v_info_2194_ = lean_ctor_get(v_x_2192_, 0);
if (lean_obj_tag(v_info_2194_) == 2)
{
lean_object* v_args_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; size_t v_sz_2198_; size_t v___x_2199_; lean_object* v___x_2200_; lean_object* v_fst_2201_; 
v_args_2195_ = lean_ctor_get(v_x_2192_, 2);
lean_inc_ref(v_args_2195_);
lean_dec_ref_known(v_x_2192_, 3);
v___x_2196_ = lean_box(0);
v___x_2197_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v_sz_2198_ = lean_array_size(v_args_2195_);
v___x_2199_ = ((size_t)0ULL);
v___x_2200_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(v_args_2195_, v_sz_2198_, v___x_2199_, v___x_2197_);
lean_dec_ref(v_args_2195_);
v_fst_2201_ = lean_ctor_get(v___x_2200_, 0);
lean_inc(v_fst_2201_);
lean_dec_ref(v___x_2200_);
if (lean_obj_tag(v_fst_2201_) == 0)
{
return v___x_2196_;
}
else
{
lean_object* v_val_2202_; 
v_val_2202_ = lean_ctor_get(v_fst_2201_, 0);
lean_inc(v_val_2202_);
lean_dec_ref_known(v_fst_2201_, 1);
return v_val_2202_;
}
}
else
{
lean_object* v___x_2203_; 
v___x_2203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2203_, 0, v_x_2192_);
return v___x_2203_;
}
}
default: 
{
lean_object* v_info_2204_; uint8_t v___x_2205_; lean_object* v___x_2206_; 
v_info_2204_ = lean_ctor_get(v_x_2192_, 0);
v___x_2205_ = 0;
v___x_2206_ = l_Lean_SourceInfo_getPos_x3f(v_info_2204_, v___x_2205_);
if (lean_obj_tag(v___x_2206_) == 0)
{
lean_object* v___x_2207_; 
lean_dec(v_x_2192_);
v___x_2207_ = lean_box(0);
return v___x_2207_;
}
else
{
lean_object* v___x_2209_; uint8_t v_isShared_2210_; uint8_t v_isSharedCheck_2214_; 
v_isSharedCheck_2214_ = !lean_is_exclusive(v___x_2206_);
if (v_isSharedCheck_2214_ == 0)
{
lean_object* v_unused_2215_; 
v_unused_2215_ = lean_ctor_get(v___x_2206_, 0);
lean_dec(v_unused_2215_);
v___x_2209_ = v___x_2206_;
v_isShared_2210_ = v_isSharedCheck_2214_;
goto v_resetjp_2208_;
}
else
{
lean_dec(v___x_2206_);
v___x_2209_ = lean_box(0);
v_isShared_2210_ = v_isSharedCheck_2214_;
goto v_resetjp_2208_;
}
v_resetjp_2208_:
{
lean_object* v___x_2212_; 
if (v_isShared_2210_ == 0)
{
lean_ctor_set(v___x_2209_, 0, v_x_2192_);
v___x_2212_ = v___x_2209_;
goto v_reusejp_2211_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v_x_2192_);
v___x_2212_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2211_;
}
v_reusejp_2211_:
{
return v___x_2212_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(lean_object* v_as_2216_, size_t v_sz_2217_, size_t v_i_2218_, lean_object* v_b_2219_){
_start:
{
uint8_t v___x_2220_; 
v___x_2220_ = lean_usize_dec_lt(v_i_2218_, v_sz_2217_);
if (v___x_2220_ == 0)
{
lean_inc_ref(v_b_2219_);
return v_b_2219_;
}
else
{
lean_object* v___x_2221_; lean_object* v_a_2222_; lean_object* v___x_2223_; 
v___x_2221_ = lean_box(0);
v_a_2222_ = lean_array_uget_borrowed(v_as_2216_, v_i_2218_);
lean_inc(v_a_2222_);
v___x_2223_ = l_Lean_Syntax_getHead_x3f(v_a_2222_);
if (lean_obj_tag(v___x_2223_) == 0)
{
lean_object* v___x_2224_; size_t v___x_2225_; size_t v___x_2226_; 
v___x_2224_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v___x_2225_ = ((size_t)1ULL);
v___x_2226_ = lean_usize_add(v_i_2218_, v___x_2225_);
v_i_2218_ = v___x_2226_;
v_b_2219_ = v___x_2224_;
goto _start;
}
else
{
lean_object* v___x_2228_; lean_object* v___x_2229_; 
v___x_2228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2223_);
v___x_2229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2228_);
lean_ctor_set(v___x_2229_, 1, v___x_2221_);
return v___x_2229_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___boxed(lean_object* v_as_2230_, lean_object* v_sz_2231_, lean_object* v_i_2232_, lean_object* v_b_2233_){
_start:
{
size_t v_sz_boxed_2234_; size_t v_i_boxed_2235_; lean_object* v_res_2236_; 
v_sz_boxed_2234_ = lean_unbox_usize(v_sz_2231_);
lean_dec(v_sz_2231_);
v_i_boxed_2235_ = lean_unbox_usize(v_i_2232_);
lean_dec(v_i_2232_);
v_res_2236_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0(v_as_2230_, v_sz_boxed_2234_, v_i_boxed_2235_, v_b_2233_);
lean_dec_ref(v_b_2233_);
lean_dec_ref(v_as_2230_);
return v_res_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom(lean_object* v_target_2237_, lean_object* v_source_2238_){
_start:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; 
v___x_2239_ = l_Lean_Syntax_getHeadInfo(v_source_2238_);
v___x_2240_ = l_Lean_Syntax_setHeadInfo(v_target_2237_, v___x_2239_);
v___x_2241_ = l_Lean_Syntax_getTailInfo(v_source_2238_);
v___x_2242_ = l_Lean_Syntax_setTailInfo(v___x_2240_, v___x_2241_);
return v___x_2242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_copyHeadTailInfoFrom___boxed(lean_object* v_target_2243_, lean_object* v_source_2244_){
_start:
{
lean_object* v_res_2245_; 
v_res_2245_ = l_Lean_Syntax_copyHeadTailInfoFrom(v_target_2243_, v_source_2244_);
lean_dec(v_source_2244_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSynthetic(lean_object* v_stx_2246_){
_start:
{
uint8_t v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2247_ = 0;
v___x_2248_ = l_Lean_SourceInfo_fromRef(v_stx_2246_, v___x_2247_);
v___x_2249_ = l_Lean_Syntax_setHeadInfo(v_stx_2246_, v___x_2248_);
return v___x_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0(lean_object* v_val_2250_, lean_object* v_withRef_2251_, lean_object* v_x_2252_, lean_object* v_oldRef_2253_){
_start:
{
lean_object* v_ref_2254_; lean_object* v___x_2255_; 
v_ref_2254_ = l_Lean_replaceRef(v_val_2250_, v_oldRef_2253_);
v___x_2255_ = lean_apply_3(v_withRef_2251_, lean_box(0), v_ref_2254_, v_x_2252_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__0___boxed(lean_object* v_val_2256_, lean_object* v_withRef_2257_, lean_object* v_x_2258_, lean_object* v_oldRef_2259_){
_start:
{
lean_object* v_res_2260_; 
v_res_2260_ = l_Lean_withHeadRefOnly___redArg___lam__0(v_val_2256_, v_withRef_2257_, v_x_2258_, v_oldRef_2259_);
lean_dec(v_oldRef_2259_);
lean_dec(v_val_2256_);
return v_res_2260_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg___lam__1(lean_object* v_x_2261_, lean_object* v_withRef_2262_, lean_object* v_toBind_2263_, lean_object* v_getRef_2264_, lean_object* v_____do__lift_2265_){
_start:
{
lean_object* v___x_2266_; 
v___x_2266_ = l_Lean_Syntax_getHead_x3f(v_____do__lift_2265_);
if (lean_obj_tag(v___x_2266_) == 0)
{
lean_dec(v_getRef_2264_);
lean_dec(v_toBind_2263_);
lean_dec(v_withRef_2262_);
return v_x_2261_;
}
else
{
lean_object* v_val_2267_; lean_object* v___f_2268_; lean_object* v___x_2269_; 
v_val_2267_ = lean_ctor_get(v___x_2266_, 0);
lean_inc(v_val_2267_);
lean_dec_ref_known(v___x_2266_, 1);
v___f_2268_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2268_, 0, v_val_2267_);
lean_closure_set(v___f_2268_, 1, v_withRef_2262_);
lean_closure_set(v___f_2268_, 2, v_x_2261_);
v___x_2269_ = lean_apply_4(v_toBind_2263_, lean_box(0), lean_box(0), v_getRef_2264_, v___f_2268_);
return v___x_2269_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly___redArg(lean_object* v_inst_2270_, lean_object* v_inst_2271_, lean_object* v_x_2272_){
_start:
{
lean_object* v_toBind_2273_; lean_object* v_getRef_2274_; lean_object* v_withRef_2275_; lean_object* v___f_2276_; lean_object* v___x_2277_; 
v_toBind_2273_ = lean_ctor_get(v_inst_2270_, 1);
lean_inc_n(v_toBind_2273_, 2);
lean_dec_ref(v_inst_2270_);
v_getRef_2274_ = lean_ctor_get(v_inst_2271_, 0);
lean_inc_n(v_getRef_2274_, 2);
v_withRef_2275_ = lean_ctor_get(v_inst_2271_, 1);
lean_inc(v_withRef_2275_);
lean_dec_ref(v_inst_2271_);
v___f_2276_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__1), 5, 4);
lean_closure_set(v___f_2276_, 0, v_x_2272_);
lean_closure_set(v___f_2276_, 1, v_withRef_2275_);
lean_closure_set(v___f_2276_, 2, v_toBind_2273_);
lean_closure_set(v___f_2276_, 3, v_getRef_2274_);
v___x_2277_ = lean_apply_4(v_toBind_2273_, lean_box(0), lean_box(0), v_getRef_2274_, v___f_2276_);
return v___x_2277_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeadRefOnly(lean_object* v_m_2278_, lean_object* v_inst_2279_, lean_object* v_inst_2280_, lean_object* v_00_u03b1_2281_, lean_object* v_x_2282_){
_start:
{
lean_object* v_toBind_2283_; lean_object* v_getRef_2284_; lean_object* v_withRef_2285_; lean_object* v___f_2286_; lean_object* v___x_2287_; 
v_toBind_2283_ = lean_ctor_get(v_inst_2279_, 1);
lean_inc_n(v_toBind_2283_, 2);
lean_dec_ref(v_inst_2279_);
v_getRef_2284_ = lean_ctor_get(v_inst_2280_, 0);
lean_inc_n(v_getRef_2284_, 2);
v_withRef_2285_ = lean_ctor_get(v_inst_2280_, 1);
lean_inc(v_withRef_2285_);
lean_dec_ref(v_inst_2280_);
v___f_2286_ = lean_alloc_closure((void*)(l_Lean_withHeadRefOnly___redArg___lam__1), 5, 4);
lean_closure_set(v___f_2286_, 0, v_x_2282_);
lean_closure_set(v___f_2286_, 1, v_withRef_2285_);
lean_closure_set(v___f_2286_, 2, v_toBind_2283_);
lean_closure_set(v___f_2286_, 3, v_getRef_2284_);
v___x_2287_ = lean_apply_4(v_toBind_2283_, lean_box(0), lean_box(0), v_getRef_2284_, v___f_2286_);
return v___x_2287_;
}
}
LEAN_EXPORT uint8_t l_Lean_expandMacros___lam__0(uint8_t v___x_2297_, lean_object* v_k_2298_){
_start:
{
lean_object* v___x_2299_; uint8_t v___x_2300_; 
v___x_2299_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__4));
v___x_2300_ = lean_name_eq(v_k_2298_, v___x_2299_);
if (v___x_2300_ == 0)
{
return v___x_2297_;
}
else
{
uint8_t v___x_2301_; 
v___x_2301_ = 0;
return v___x_2301_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_expandMacros___lam__0___boxed(lean_object* v___x_2302_, lean_object* v_k_2303_){
_start:
{
uint8_t v___x_1897__boxed_2304_; uint8_t v_res_2305_; lean_object* v_r_2306_; 
v___x_1897__boxed_2304_ = lean_unbox(v___x_2302_);
v_res_2305_ = l_Lean_expandMacros___lam__0(v___x_1897__boxed_2304_, v_k_2303_);
lean_dec(v_k_2303_);
v_r_2306_ = lean_box(v_res_2305_);
return v_r_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_expandMacros(lean_object* v_stx_2308_, lean_object* v_p_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_){
_start:
{
if (lean_obj_tag(v_stx_2308_) == 1)
{
lean_object* v_info_2312_; lean_object* v_kind_2313_; lean_object* v_args_2314_; lean_object* v___x_2315_; lean_object* v_methods_2317_; lean_object* v_quotContext_2318_; lean_object* v_currMacroScope_2319_; lean_object* v_currRecDepth_2320_; lean_object* v_maxRecDepth_2321_; lean_object* v_ref_2322_; lean_object* v___y_2323_; uint8_t v___x_2350_; 
v_info_2312_ = lean_ctor_get(v_stx_2308_, 0);
v_kind_2313_ = lean_ctor_get(v_stx_2308_, 1);
v_args_2314_ = lean_ctor_get(v_stx_2308_, 2);
lean_inc(v_kind_2313_);
v___x_2315_ = lean_apply_1(v_p_2309_, v_kind_2313_);
v___x_2350_ = lean_unbox(v___x_2315_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2351_; 
lean_dec_ref(v_a_2310_);
v___x_2351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2351_, 0, v_stx_2308_);
lean_ctor_set(v___x_2351_, 1, v_a_2311_);
return v___x_2351_;
}
else
{
lean_object* v_methods_2352_; lean_object* v_quotContext_2353_; lean_object* v_currMacroScope_2354_; lean_object* v_currRecDepth_2355_; lean_object* v_maxRecDepth_2356_; lean_object* v_ref_2357_; lean_object* v_ref_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; 
v_methods_2352_ = lean_ctor_get(v_a_2310_, 0);
lean_inc_n(v_methods_2352_, 2);
v_quotContext_2353_ = lean_ctor_get(v_a_2310_, 1);
lean_inc_n(v_quotContext_2353_, 2);
v_currMacroScope_2354_ = lean_ctor_get(v_a_2310_, 2);
lean_inc_n(v_currMacroScope_2354_, 2);
v_currRecDepth_2355_ = lean_ctor_get(v_a_2310_, 3);
lean_inc_n(v_currRecDepth_2355_, 2);
v_maxRecDepth_2356_ = lean_ctor_get(v_a_2310_, 4);
lean_inc_n(v_maxRecDepth_2356_, 2);
v_ref_2357_ = lean_ctor_get(v_a_2310_, 5);
lean_inc(v_ref_2357_);
lean_dec_ref(v_a_2310_);
v_ref_2358_ = l_Lean_replaceRef(v_stx_2308_, v_ref_2357_);
lean_dec(v_ref_2357_);
lean_inc(v_ref_2358_);
v___x_2359_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2359_, 0, v_methods_2352_);
lean_ctor_set(v___x_2359_, 1, v_quotContext_2353_);
lean_ctor_set(v___x_2359_, 2, v_currMacroScope_2354_);
lean_ctor_set(v___x_2359_, 3, v_currRecDepth_2355_);
lean_ctor_set(v___x_2359_, 4, v_maxRecDepth_2356_);
lean_ctor_set(v___x_2359_, 5, v_ref_2358_);
lean_inc_ref(v_stx_2308_);
v___x_2360_ = l_Lean_Macro_expandMacro_x3f(v_stx_2308_, v___x_2359_, v_a_2311_);
if (lean_obj_tag(v___x_2360_) == 0)
{
lean_object* v_a_2361_; 
v_a_2361_ = lean_ctor_get(v___x_2360_, 0);
if (lean_obj_tag(v_a_2361_) == 0)
{
lean_object* v_a_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2374_; 
lean_dec_ref_known(v___x_2359_, 6);
v_a_2362_ = lean_ctor_get(v___x_2360_, 1);
v_isSharedCheck_2374_ = !lean_is_exclusive(v___x_2360_);
if (v_isSharedCheck_2374_ == 0)
{
lean_object* v_unused_2375_; 
v_unused_2375_ = lean_ctor_get(v___x_2360_, 0);
lean_dec(v_unused_2375_);
v___x_2364_ = v___x_2360_;
v_isShared_2365_ = v_isSharedCheck_2374_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_a_2362_);
lean_dec(v___x_2360_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2374_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v___x_2366_; uint8_t v___x_2367_; 
v___x_2366_ = lean_unsigned_to_nat(0u);
v___x_2367_ = lean_nat_dec_eq(v_maxRecDepth_2356_, v___x_2366_);
if (v___x_2367_ == 0)
{
uint8_t v___x_2368_; 
v___x_2368_ = lean_nat_dec_eq(v_currRecDepth_2355_, v_maxRecDepth_2356_);
if (v___x_2368_ == 0)
{
lean_inc_ref(v_args_2314_);
lean_inc(v_kind_2313_);
lean_inc(v_info_2312_);
lean_del_object(v___x_2364_);
lean_dec_ref_known(v_stx_2308_, 3);
v_methods_2317_ = v_methods_2352_;
v_quotContext_2318_ = v_quotContext_2353_;
v_currMacroScope_2319_ = v_currMacroScope_2354_;
v_currRecDepth_2320_ = v_currRecDepth_2355_;
v_maxRecDepth_2321_ = v_maxRecDepth_2356_;
v_ref_2322_ = v_ref_2358_;
v___y_2323_ = v_a_2362_;
goto v___jp_2316_;
}
else
{
lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2372_; 
lean_dec(v_ref_2358_);
lean_dec(v_maxRecDepth_2356_);
lean_dec(v_currRecDepth_2355_);
lean_dec(v_currMacroScope_2354_);
lean_dec(v_quotContext_2353_);
lean_dec(v_methods_2352_);
v___x_2369_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2370_, 0, v_stx_2308_);
lean_ctor_set(v___x_2370_, 1, v___x_2369_);
if (v_isShared_2365_ == 0)
{
lean_ctor_set_tag(v___x_2364_, 1);
lean_ctor_set(v___x_2364_, 0, v___x_2370_);
v___x_2372_ = v___x_2364_;
goto v_reusejp_2371_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v___x_2370_);
lean_ctor_set(v_reuseFailAlloc_2373_, 1, v_a_2362_);
v___x_2372_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2371_;
}
v_reusejp_2371_:
{
return v___x_2372_;
}
}
}
else
{
lean_inc_ref(v_args_2314_);
lean_inc(v_kind_2313_);
lean_inc(v_info_2312_);
lean_del_object(v___x_2364_);
lean_dec_ref_known(v_stx_2308_, 3);
v_methods_2317_ = v_methods_2352_;
v_quotContext_2318_ = v_quotContext_2353_;
v_currMacroScope_2319_ = v_currMacroScope_2354_;
v_currRecDepth_2320_ = v_currRecDepth_2355_;
v_maxRecDepth_2321_ = v_maxRecDepth_2356_;
v_ref_2322_ = v_ref_2358_;
v___y_2323_ = v_a_2362_;
goto v___jp_2316_;
}
}
}
else
{
lean_object* v_a_2376_; lean_object* v_val_2377_; lean_object* v___f_2378_; 
lean_inc_ref(v_a_2361_);
lean_dec(v_ref_2358_);
lean_dec(v_maxRecDepth_2356_);
lean_dec(v_currRecDepth_2355_);
lean_dec(v_currMacroScope_2354_);
lean_dec(v_quotContext_2353_);
lean_dec(v_methods_2352_);
lean_dec_ref_known(v_stx_2308_, 3);
v_a_2376_ = lean_ctor_get(v___x_2360_, 1);
lean_inc(v_a_2376_);
lean_dec_ref_known(v___x_2360_, 2);
v_val_2377_ = lean_ctor_get(v_a_2361_, 0);
lean_inc(v_val_2377_);
lean_dec_ref_known(v_a_2361_, 1);
v___f_2378_ = lean_alloc_closure((void*)(l_Lean_expandMacros___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2378_, 0, v___x_2315_);
v_stx_2308_ = v_val_2377_;
v_p_2309_ = v___f_2378_;
v_a_2310_ = v___x_2359_;
v_a_2311_ = v_a_2376_;
goto _start;
}
}
else
{
lean_object* v_a_2380_; lean_object* v_a_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2388_; 
lean_dec_ref_known(v___x_2359_, 6);
lean_dec(v_ref_2358_);
lean_dec(v_maxRecDepth_2356_);
lean_dec(v_currRecDepth_2355_);
lean_dec(v_currMacroScope_2354_);
lean_dec(v_quotContext_2353_);
lean_dec(v_methods_2352_);
lean_dec_ref_known(v_stx_2308_, 3);
v_a_2380_ = lean_ctor_get(v___x_2360_, 0);
v_a_2381_ = lean_ctor_get(v___x_2360_, 1);
v_isSharedCheck_2388_ = !lean_is_exclusive(v___x_2360_);
if (v_isSharedCheck_2388_ == 0)
{
v___x_2383_ = v___x_2360_;
v_isShared_2384_ = v_isSharedCheck_2388_;
goto v_resetjp_2382_;
}
else
{
lean_inc(v_a_2381_);
lean_inc(v_a_2380_);
lean_dec(v___x_2360_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2388_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
lean_object* v___x_2386_; 
if (v_isShared_2384_ == 0)
{
v___x_2386_ = v___x_2383_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v_a_2380_);
lean_ctor_set(v_reuseFailAlloc_2387_, 1, v_a_2381_);
v___x_2386_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
return v___x_2386_;
}
}
}
}
v___jp_2316_:
{
lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; size_t v_sz_2327_; size_t v___x_2328_; uint8_t v___x_2329_; lean_object* v___x_2330_; 
v___x_2324_ = lean_unsigned_to_nat(1u);
v___x_2325_ = lean_nat_add(v_currRecDepth_2320_, v___x_2324_);
lean_dec(v_currRecDepth_2320_);
v___x_2326_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2326_, 0, v_methods_2317_);
lean_ctor_set(v___x_2326_, 1, v_quotContext_2318_);
lean_ctor_set(v___x_2326_, 2, v_currMacroScope_2319_);
lean_ctor_set(v___x_2326_, 3, v___x_2325_);
lean_ctor_set(v___x_2326_, 4, v_maxRecDepth_2321_);
lean_ctor_set(v___x_2326_, 5, v_ref_2322_);
v_sz_2327_ = lean_array_size(v_args_2314_);
v___x_2328_ = ((size_t)0ULL);
v___x_2329_ = lean_unbox(v___x_2315_);
v___x_2330_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(v___x_2329_, v_sz_2327_, v___x_2328_, v_args_2314_, v___x_2326_, v___y_2323_);
lean_dec_ref_known(v___x_2326_, 6);
if (lean_obj_tag(v___x_2330_) == 0)
{
lean_object* v_a_2331_; lean_object* v_a_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2340_; 
v_a_2331_ = lean_ctor_get(v___x_2330_, 0);
v_a_2332_ = lean_ctor_get(v___x_2330_, 1);
v_isSharedCheck_2340_ = !lean_is_exclusive(v___x_2330_);
if (v_isSharedCheck_2340_ == 0)
{
v___x_2334_ = v___x_2330_;
v_isShared_2335_ = v_isSharedCheck_2340_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_a_2332_);
lean_inc(v_a_2331_);
lean_dec(v___x_2330_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2340_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2336_; lean_object* v___x_2338_; 
v___x_2336_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2336_, 0, v_info_2312_);
lean_ctor_set(v___x_2336_, 1, v_kind_2313_);
lean_ctor_set(v___x_2336_, 2, v_a_2331_);
if (v_isShared_2335_ == 0)
{
lean_ctor_set(v___x_2334_, 0, v___x_2336_);
v___x_2338_ = v___x_2334_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v___x_2336_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v_a_2332_);
v___x_2338_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
return v___x_2338_;
}
}
}
else
{
lean_object* v_a_2341_; lean_object* v_a_2342_; lean_object* v___x_2344_; uint8_t v_isShared_2345_; uint8_t v_isSharedCheck_2349_; 
lean_dec(v_kind_2313_);
lean_dec(v_info_2312_);
v_a_2341_ = lean_ctor_get(v___x_2330_, 0);
v_a_2342_ = lean_ctor_get(v___x_2330_, 1);
v_isSharedCheck_2349_ = !lean_is_exclusive(v___x_2330_);
if (v_isSharedCheck_2349_ == 0)
{
v___x_2344_ = v___x_2330_;
v_isShared_2345_ = v_isSharedCheck_2349_;
goto v_resetjp_2343_;
}
else
{
lean_inc(v_a_2342_);
lean_inc(v_a_2341_);
lean_dec(v___x_2330_);
v___x_2344_ = lean_box(0);
v_isShared_2345_ = v_isSharedCheck_2349_;
goto v_resetjp_2343_;
}
v_resetjp_2343_:
{
lean_object* v___x_2347_; 
if (v_isShared_2345_ == 0)
{
v___x_2347_ = v___x_2344_;
goto v_reusejp_2346_;
}
else
{
lean_object* v_reuseFailAlloc_2348_; 
v_reuseFailAlloc_2348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2348_, 0, v_a_2341_);
lean_ctor_set(v_reuseFailAlloc_2348_, 1, v_a_2342_);
v___x_2347_ = v_reuseFailAlloc_2348_;
goto v_reusejp_2346_;
}
v_reusejp_2346_:
{
return v___x_2347_;
}
}
}
}
}
else
{
lean_object* v___x_2389_; 
lean_dec_ref(v_a_2310_);
lean_dec_ref(v_p_2309_);
v___x_2389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2389_, 0, v_stx_2308_);
lean_ctor_set(v___x_2389_, 1, v_a_2311_);
return v___x_2389_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(uint8_t v___x_2390_, size_t v_sz_2391_, size_t v_i_2392_, lean_object* v_bs_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_){
_start:
{
uint8_t v___x_2396_; 
v___x_2396_ = lean_usize_dec_lt(v_i_2392_, v_sz_2391_);
if (v___x_2396_ == 0)
{
lean_object* v___x_2397_; 
v___x_2397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2397_, 0, v_bs_2393_);
lean_ctor_set(v___x_2397_, 1, v___y_2395_);
return v___x_2397_;
}
else
{
lean_object* v___x_2398_; lean_object* v___f_2399_; lean_object* v_v_2400_; lean_object* v___x_2401_; 
v___x_2398_ = lean_box(v___x_2390_);
v___f_2399_ = lean_alloc_closure((void*)(l_Lean_expandMacros___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2399_, 0, v___x_2398_);
v_v_2400_ = lean_array_uget_borrowed(v_bs_2393_, v_i_2392_);
lean_inc_ref(v___y_2394_);
lean_inc(v_v_2400_);
v___x_2401_ = l_Lean_expandMacros(v_v_2400_, v___f_2399_, v___y_2394_, v___y_2395_);
if (lean_obj_tag(v___x_2401_) == 0)
{
lean_object* v_a_2402_; lean_object* v_a_2403_; lean_object* v___x_2404_; lean_object* v_bs_x27_2405_; size_t v___x_2406_; size_t v___x_2407_; lean_object* v___x_2408_; 
v_a_2402_ = lean_ctor_get(v___x_2401_, 0);
lean_inc(v_a_2402_);
v_a_2403_ = lean_ctor_get(v___x_2401_, 1);
lean_inc(v_a_2403_);
lean_dec_ref_known(v___x_2401_, 2);
v___x_2404_ = lean_unsigned_to_nat(0u);
v_bs_x27_2405_ = lean_array_uset(v_bs_2393_, v_i_2392_, v___x_2404_);
v___x_2406_ = ((size_t)1ULL);
v___x_2407_ = lean_usize_add(v_i_2392_, v___x_2406_);
v___x_2408_ = lean_array_uset(v_bs_x27_2405_, v_i_2392_, v_a_2402_);
v_i_2392_ = v___x_2407_;
v_bs_2393_ = v___x_2408_;
v___y_2395_ = v_a_2403_;
goto _start;
}
else
{
lean_object* v_a_2410_; lean_object* v_a_2411_; lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2418_; 
lean_dec_ref(v_bs_2393_);
v_a_2410_ = lean_ctor_get(v___x_2401_, 0);
v_a_2411_ = lean_ctor_get(v___x_2401_, 1);
v_isSharedCheck_2418_ = !lean_is_exclusive(v___x_2401_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2413_ = v___x_2401_;
v_isShared_2414_ = v_isSharedCheck_2418_;
goto v_resetjp_2412_;
}
else
{
lean_inc(v_a_2411_);
lean_inc(v_a_2410_);
lean_dec(v___x_2401_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2418_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v___x_2416_; 
if (v_isShared_2414_ == 0)
{
v___x_2416_ = v___x_2413_;
goto v_reusejp_2415_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v_a_2410_);
lean_ctor_set(v_reuseFailAlloc_2417_, 1, v_a_2411_);
v___x_2416_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2415_;
}
v_reusejp_2415_:
{
return v___x_2416_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0___boxed(lean_object* v___x_2419_, lean_object* v_sz_2420_, lean_object* v_i_2421_, lean_object* v_bs_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_){
_start:
{
uint8_t v___x_1916__boxed_2425_; size_t v_sz_boxed_2426_; size_t v_i_boxed_2427_; lean_object* v_res_2428_; 
v___x_1916__boxed_2425_ = lean_unbox(v___x_2419_);
v_sz_boxed_2426_ = lean_unbox_usize(v_sz_2420_);
lean_dec(v_sz_2420_);
v_i_boxed_2427_ = lean_unbox_usize(v_i_2421_);
lean_dec(v_i_2421_);
v_res_2428_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_expandMacros_spec__0(v___x_1916__boxed_2425_, v_sz_boxed_2426_, v_i_boxed_2427_, v_bs_2422_, v___y_2423_, v___y_2424_);
lean_dec_ref(v___y_2423_);
return v_res_2428_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom(lean_object* v_src_2429_, lean_object* v_val_2430_, uint8_t v_canonical_2431_){
_start:
{
lean_object* v___x_2432_; uint8_t v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; 
v___x_2432_ = l_Lean_SourceInfo_fromRef(v_src_2429_, v_canonical_2431_);
v___x_2433_ = 1;
lean_inc(v_val_2430_);
v___x_2434_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_2430_, v___x_2433_);
v___x_2435_ = lean_unsigned_to_nat(0u);
v___x_2436_ = lean_string_utf8_byte_size(v___x_2434_);
v___x_2437_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2434_);
lean_ctor_set(v___x_2437_, 1, v___x_2435_);
lean_ctor_set(v___x_2437_, 2, v___x_2436_);
v___x_2438_ = lean_box(0);
v___x_2439_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2439_, 0, v___x_2432_);
lean_ctor_set(v___x_2439_, 1, v___x_2437_);
lean_ctor_set(v___x_2439_, 2, v_val_2430_);
lean_ctor_set(v___x_2439_, 3, v___x_2438_);
return v___x_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFrom___boxed(lean_object* v_src_2440_, lean_object* v_val_2441_, lean_object* v_canonical_2442_){
_start:
{
uint8_t v_canonical_boxed_2443_; lean_object* v_res_2444_; 
v_canonical_boxed_2443_ = lean_unbox(v_canonical_2442_);
v_res_2444_ = l_Lean_mkIdentFrom(v_src_2440_, v_val_2441_, v_canonical_boxed_2443_);
lean_dec(v_src_2440_);
return v_res_2444_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom(lean_object* v_src_2460_, lean_object* v_text_2461_, uint8_t v_canonical_2462_){
_start:
{
lean_object* v_info_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v_body_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
v_info_2463_ = l_Lean_SourceInfo_fromRef(v_src_2460_, v_canonical_2462_);
v___x_2464_ = lean_box(2);
v___x_2465_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__2));
lean_inc_n(v_info_2463_, 2);
v___x_2466_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2466_, 0, v_info_2463_);
lean_ctor_set(v___x_2466_, 1, v_text_2461_);
v___x_2467_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__3));
v___x_2468_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2468_, 0, v_info_2463_);
lean_ctor_set(v___x_2468_, 1, v___x_2467_);
v___x_2469_ = lean_unsigned_to_nat(2u);
v___x_2470_ = lean_mk_empty_array_with_capacity(v___x_2469_);
lean_inc_ref(v___x_2470_);
v___x_2471_ = lean_array_push(v___x_2470_, v___x_2466_);
v___x_2472_ = lean_array_push(v___x_2471_, v___x_2468_);
v_body_2473_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_body_2473_, 0, v___x_2464_);
lean_ctor_set(v_body_2473_, 1, v___x_2465_);
lean_ctor_set(v_body_2473_, 2, v___x_2472_);
v___x_2474_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__5));
v___x_2475_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__6));
v___x_2476_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2476_, 0, v_info_2463_);
lean_ctor_set(v___x_2476_, 1, v___x_2475_);
v___x_2477_ = lean_array_push(v___x_2470_, v___x_2476_);
v___x_2478_ = lean_array_push(v___x_2477_, v_body_2473_);
v___x_2479_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2479_, 0, v___x_2464_);
lean_ctor_set(v___x_2479_, 1, v___x_2474_);
lean_ctor_set(v___x_2479_, 2, v___x_2478_);
return v___x_2479_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocCommentFrom___boxed(lean_object* v_src_2480_, lean_object* v_text_2481_, lean_object* v_canonical_2482_){
_start:
{
uint8_t v_canonical_boxed_2483_; lean_object* v_res_2484_; 
v_canonical_boxed_2483_ = lean_unbox(v_canonical_2482_);
v_res_2484_ = l_Lean_mkMarkdownDocCommentFrom(v_src_2480_, v_text_2481_, v_canonical_boxed_2483_);
lean_dec(v_src_2480_);
return v_res_2484_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMarkdownDocComment(lean_object* v_text_2485_){
_start:
{
lean_object* v___x_2486_; uint8_t v___x_2487_; lean_object* v___x_2488_; 
v___x_2486_ = lean_box(0);
v___x_2487_ = 0;
v___x_2488_ = l_Lean_mkMarkdownDocCommentFrom(v___x_2486_, v_text_2485_, v___x_2487_);
return v___x_2488_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0(lean_object* v_val_2489_, uint8_t v_canonical_2490_, lean_object* v_toPure_2491_, lean_object* v_____do__lift_2492_){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2493_ = l_Lean_mkIdentFrom(v_____do__lift_2492_, v_val_2489_, v_canonical_2490_);
v___x_2494_ = lean_apply_2(v_toPure_2491_, lean_box(0), v___x_2493_);
return v___x_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___lam__0___boxed(lean_object* v_val_2495_, lean_object* v_canonical_2496_, lean_object* v_toPure_2497_, lean_object* v_____do__lift_2498_){
_start:
{
uint8_t v_canonical_boxed_2499_; lean_object* v_res_2500_; 
v_canonical_boxed_2499_ = lean_unbox(v_canonical_2496_);
v_res_2500_ = l_Lean_mkIdentFromRef___redArg___lam__0(v_val_2495_, v_canonical_boxed_2499_, v_toPure_2497_, v_____do__lift_2498_);
lean_dec(v_____do__lift_2498_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg(lean_object* v_inst_2501_, lean_object* v_inst_2502_, lean_object* v_val_2503_, uint8_t v_canonical_2504_){
_start:
{
lean_object* v_toApplicative_2505_; lean_object* v_toBind_2506_; lean_object* v_getRef_2507_; lean_object* v_toPure_2508_; lean_object* v___x_2509_; lean_object* v___f_2510_; lean_object* v___x_2511_; 
v_toApplicative_2505_ = lean_ctor_get(v_inst_2501_, 0);
lean_inc_ref(v_toApplicative_2505_);
v_toBind_2506_ = lean_ctor_get(v_inst_2501_, 1);
lean_inc(v_toBind_2506_);
lean_dec_ref(v_inst_2501_);
v_getRef_2507_ = lean_ctor_get(v_inst_2502_, 0);
lean_inc(v_getRef_2507_);
lean_dec_ref(v_inst_2502_);
v_toPure_2508_ = lean_ctor_get(v_toApplicative_2505_, 1);
lean_inc(v_toPure_2508_);
lean_dec_ref(v_toApplicative_2505_);
v___x_2509_ = lean_box(v_canonical_2504_);
v___f_2510_ = lean_alloc_closure((void*)(l_Lean_mkIdentFromRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2510_, 0, v_val_2503_);
lean_closure_set(v___f_2510_, 1, v___x_2509_);
lean_closure_set(v___f_2510_, 2, v_toPure_2508_);
v___x_2511_ = lean_apply_4(v_toBind_2506_, lean_box(0), lean_box(0), v_getRef_2507_, v___f_2510_);
return v___x_2511_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___redArg___boxed(lean_object* v_inst_2512_, lean_object* v_inst_2513_, lean_object* v_val_2514_, lean_object* v_canonical_2515_){
_start:
{
uint8_t v_canonical_boxed_2516_; lean_object* v_res_2517_; 
v_canonical_boxed_2516_ = lean_unbox(v_canonical_2515_);
v_res_2517_ = l_Lean_mkIdentFromRef___redArg(v_inst_2512_, v_inst_2513_, v_val_2514_, v_canonical_boxed_2516_);
return v_res_2517_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef(lean_object* v_m_2518_, lean_object* v_inst_2519_, lean_object* v_inst_2520_, lean_object* v_val_2521_, uint8_t v_canonical_2522_){
_start:
{
lean_object* v___x_2523_; 
v___x_2523_ = l_Lean_mkIdentFromRef___redArg(v_inst_2519_, v_inst_2520_, v_val_2521_, v_canonical_2522_);
return v___x_2523_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdentFromRef___boxed(lean_object* v_m_2524_, lean_object* v_inst_2525_, lean_object* v_inst_2526_, lean_object* v_val_2527_, lean_object* v_canonical_2528_){
_start:
{
uint8_t v_canonical_boxed_2529_; lean_object* v_res_2530_; 
v_canonical_boxed_2529_ = lean_unbox(v_canonical_2528_);
v_res_2530_ = l_Lean_mkIdentFromRef(v_m_2524_, v_inst_2525_, v_inst_2526_, v_val_2527_, v_canonical_boxed_2529_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom(lean_object* v_src_2534_, lean_object* v_c_2535_, uint8_t v_canonical_2536_){
_start:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v_id_2539_; lean_object* v___x_2540_; uint8_t v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2537_ = ((lean_object*)(l_Lean_mkCIdentFrom___closed__1));
v___x_2538_ = lean_unsigned_to_nat(0u);
lean_inc(v_c_2535_);
v_id_2539_ = l_Lean_addMacroScope(v___x_2537_, v_c_2535_, v___x_2538_);
v___x_2540_ = l_Lean_SourceInfo_fromRef(v_src_2534_, v_canonical_2536_);
v___x_2541_ = 1;
lean_inc(v_id_2539_);
v___x_2542_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_id_2539_, v___x_2541_);
v___x_2543_ = lean_string_utf8_byte_size(v___x_2542_);
v___x_2544_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2544_, 0, v___x_2542_);
lean_ctor_set(v___x_2544_, 1, v___x_2538_);
lean_ctor_set(v___x_2544_, 2, v___x_2543_);
v___x_2545_ = lean_box(0);
v___x_2546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2546_, 0, v_c_2535_);
lean_ctor_set(v___x_2546_, 1, v___x_2545_);
v___x_2547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2547_, 0, v___x_2546_);
lean_ctor_set(v___x_2547_, 1, v___x_2545_);
v___x_2548_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2540_);
lean_ctor_set(v___x_2548_, 1, v___x_2544_);
lean_ctor_set(v___x_2548_, 2, v_id_2539_);
lean_ctor_set(v___x_2548_, 3, v___x_2547_);
return v___x_2548_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFrom___boxed(lean_object* v_src_2549_, lean_object* v_c_2550_, lean_object* v_canonical_2551_){
_start:
{
uint8_t v_canonical_boxed_2552_; lean_object* v_res_2553_; 
v_canonical_boxed_2552_ = lean_unbox(v_canonical_2551_);
v_res_2553_ = l_Lean_mkCIdentFrom(v_src_2549_, v_c_2550_, v_canonical_boxed_2552_);
lean_dec(v_src_2549_);
return v_res_2553_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0(lean_object* v_c_2554_, uint8_t v_canonical_2555_, lean_object* v_toPure_2556_, lean_object* v_____do__lift_2557_){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2558_ = l_Lean_mkCIdentFrom(v_____do__lift_2557_, v_c_2554_, v_canonical_2555_);
v___x_2559_ = lean_apply_2(v_toPure_2556_, lean_box(0), v___x_2558_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___lam__0___boxed(lean_object* v_c_2560_, lean_object* v_canonical_2561_, lean_object* v_toPure_2562_, lean_object* v_____do__lift_2563_){
_start:
{
uint8_t v_canonical_boxed_2564_; lean_object* v_res_2565_; 
v_canonical_boxed_2564_ = lean_unbox(v_canonical_2561_);
v_res_2565_ = l_Lean_mkCIdentFromRef___redArg___lam__0(v_c_2560_, v_canonical_boxed_2564_, v_toPure_2562_, v_____do__lift_2563_);
lean_dec(v_____do__lift_2563_);
return v_res_2565_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg(lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v_c_2568_, uint8_t v_canonical_2569_){
_start:
{
lean_object* v_toApplicative_2570_; lean_object* v_toBind_2571_; lean_object* v_getRef_2572_; lean_object* v_toPure_2573_; lean_object* v___x_2574_; lean_object* v___f_2575_; lean_object* v___x_2576_; 
v_toApplicative_2570_ = lean_ctor_get(v_inst_2566_, 0);
lean_inc_ref(v_toApplicative_2570_);
v_toBind_2571_ = lean_ctor_get(v_inst_2566_, 1);
lean_inc(v_toBind_2571_);
lean_dec_ref(v_inst_2566_);
v_getRef_2572_ = lean_ctor_get(v_inst_2567_, 0);
lean_inc(v_getRef_2572_);
lean_dec_ref(v_inst_2567_);
v_toPure_2573_ = lean_ctor_get(v_toApplicative_2570_, 1);
lean_inc(v_toPure_2573_);
lean_dec_ref(v_toApplicative_2570_);
v___x_2574_ = lean_box(v_canonical_2569_);
v___f_2575_ = lean_alloc_closure((void*)(l_Lean_mkCIdentFromRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2575_, 0, v_c_2568_);
lean_closure_set(v___f_2575_, 1, v___x_2574_);
lean_closure_set(v___f_2575_, 2, v_toPure_2573_);
v___x_2576_ = lean_apply_4(v_toBind_2571_, lean_box(0), lean_box(0), v_getRef_2572_, v___f_2575_);
return v___x_2576_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___redArg___boxed(lean_object* v_inst_2577_, lean_object* v_inst_2578_, lean_object* v_c_2579_, lean_object* v_canonical_2580_){
_start:
{
uint8_t v_canonical_boxed_2581_; lean_object* v_res_2582_; 
v_canonical_boxed_2581_ = lean_unbox(v_canonical_2580_);
v_res_2582_ = l_Lean_mkCIdentFromRef___redArg(v_inst_2577_, v_inst_2578_, v_c_2579_, v_canonical_boxed_2581_);
return v_res_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef(lean_object* v_m_2583_, lean_object* v_inst_2584_, lean_object* v_inst_2585_, lean_object* v_c_2586_, uint8_t v_canonical_2587_){
_start:
{
lean_object* v___x_2588_; 
v___x_2588_ = l_Lean_mkCIdentFromRef___redArg(v_inst_2584_, v_inst_2585_, v_c_2586_, v_canonical_2587_);
return v___x_2588_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdentFromRef___boxed(lean_object* v_m_2589_, lean_object* v_inst_2590_, lean_object* v_inst_2591_, lean_object* v_c_2592_, lean_object* v_canonical_2593_){
_start:
{
uint8_t v_canonical_boxed_2594_; lean_object* v_res_2595_; 
v_canonical_boxed_2594_ = lean_unbox(v_canonical_2593_);
v_res_2595_ = l_Lean_mkCIdentFromRef(v_m_2589_, v_inst_2590_, v_inst_2591_, v_c_2592_, v_canonical_boxed_2594_);
return v_res_2595_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCIdent(lean_object* v_c_2596_){
_start:
{
lean_object* v___x_2597_; uint8_t v___x_2598_; lean_object* v___x_2599_; 
v___x_2597_ = lean_box(0);
v___x_2598_ = 0;
v___x_2599_ = l_Lean_mkCIdentFrom(v___x_2597_, v_c_2596_, v___x_2598_);
return v___x_2599_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIdent(lean_object* v_val_2600_){
_start:
{
lean_object* v___x_2601_; uint8_t v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; 
v___x_2601_ = lean_box(2);
v___x_2602_ = 1;
lean_inc(v_val_2600_);
v___x_2603_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_2600_, v___x_2602_);
v___x_2604_ = lean_unsigned_to_nat(0u);
v___x_2605_ = lean_string_utf8_byte_size(v___x_2603_);
v___x_2606_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2606_, 0, v___x_2603_);
lean_ctor_set(v___x_2606_, 1, v___x_2604_);
lean_ctor_set(v___x_2606_, 2, v___x_2605_);
v___x_2607_ = lean_box(0);
v___x_2608_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2608_, 0, v___x_2601_);
lean_ctor_set(v___x_2608_, 1, v___x_2606_);
lean_ctor_set(v___x_2608_, 2, v_val_2600_);
lean_ctor_set(v___x_2608_, 3, v___x_2607_);
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkGroupNode(lean_object* v_args_2612_){
_start:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2613_ = ((lean_object*)(l_Lean_mkGroupNode___closed__1));
v___x_2614_ = lean_box(2);
v___x_2615_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2614_);
lean_ctor_set(v___x_2615_, 1, v___x_2613_);
lean_ctor_set(v___x_2615_, 2, v_args_2612_);
return v___x_2615_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(lean_object* v_sep_2616_, lean_object* v_as_2617_, size_t v_sz_2618_, size_t v_i_2619_, lean_object* v_b_2620_){
_start:
{
uint8_t v___x_2621_; 
v___x_2621_ = lean_usize_dec_lt(v_i_2619_, v_sz_2618_);
if (v___x_2621_ == 0)
{
lean_dec(v_sep_2616_);
return v_b_2620_;
}
else
{
lean_object* v_fst_2622_; lean_object* v_snd_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2643_; 
v_fst_2622_ = lean_ctor_get(v_b_2620_, 0);
v_snd_2623_ = lean_ctor_get(v_b_2620_, 1);
v_isSharedCheck_2643_ = !lean_is_exclusive(v_b_2620_);
if (v_isSharedCheck_2643_ == 0)
{
v___x_2625_ = v_b_2620_;
v_isShared_2626_ = v_isSharedCheck_2643_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_snd_2623_);
lean_inc(v_fst_2622_);
lean_dec(v_b_2620_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2643_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
lean_object* v_r_2628_; lean_object* v_i_2637_; lean_object* v_a_2638_; uint8_t v___x_2639_; 
v_i_2637_ = lean_unsigned_to_nat(0u);
v_a_2638_ = lean_array_uget_borrowed(v_as_2617_, v_i_2619_);
v___x_2639_ = lean_nat_dec_lt(v_i_2637_, v_fst_2622_);
if (v___x_2639_ == 0)
{
lean_object* v___x_2640_; 
lean_inc(v_a_2638_);
v___x_2640_ = lean_array_push(v_snd_2623_, v_a_2638_);
v_r_2628_ = v___x_2640_;
goto v___jp_2627_;
}
else
{
lean_object* v___x_2641_; lean_object* v___x_2642_; 
lean_inc(v_sep_2616_);
v___x_2641_ = lean_array_push(v_snd_2623_, v_sep_2616_);
lean_inc(v_a_2638_);
v___x_2642_ = lean_array_push(v___x_2641_, v_a_2638_);
v_r_2628_ = v___x_2642_;
goto v___jp_2627_;
}
v___jp_2627_:
{
lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2632_; 
v___x_2629_ = lean_unsigned_to_nat(1u);
v___x_2630_ = lean_nat_add(v_fst_2622_, v___x_2629_);
lean_dec(v_fst_2622_);
if (v_isShared_2626_ == 0)
{
lean_ctor_set(v___x_2625_, 1, v_r_2628_);
lean_ctor_set(v___x_2625_, 0, v___x_2630_);
v___x_2632_ = v___x_2625_;
goto v_reusejp_2631_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v___x_2630_);
lean_ctor_set(v_reuseFailAlloc_2636_, 1, v_r_2628_);
v___x_2632_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2631_;
}
v_reusejp_2631_:
{
size_t v___x_2633_; size_t v___x_2634_; 
v___x_2633_ = ((size_t)1ULL);
v___x_2634_ = lean_usize_add(v_i_2619_, v___x_2633_);
v_i_2619_ = v___x_2634_;
v_b_2620_ = v___x_2632_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0___boxed(lean_object* v_sep_2644_, lean_object* v_as_2645_, lean_object* v_sz_2646_, lean_object* v_i_2647_, lean_object* v_b_2648_){
_start:
{
size_t v_sz_boxed_2649_; size_t v_i_boxed_2650_; lean_object* v_res_2651_; 
v_sz_boxed_2649_ = lean_unbox_usize(v_sz_2646_);
lean_dec(v_sz_2646_);
v_i_boxed_2650_ = lean_unbox_usize(v_i_2647_);
lean_dec(v_i_2647_);
v_res_2651_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(v_sep_2644_, v_as_2645_, v_sz_boxed_2649_, v_i_boxed_2650_, v_b_2648_);
lean_dec_ref(v_as_2645_);
return v_res_2651_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSepArray(lean_object* v_as_2657_, lean_object* v_sep_2658_){
_start:
{
lean_object* v___x_2659_; size_t v_sz_2660_; size_t v___x_2661_; lean_object* v___x_2662_; lean_object* v_snd_2663_; 
v___x_2659_ = ((lean_object*)(l_Lean_mkSepArray___closed__1));
v_sz_2660_ = lean_array_size(v_as_2657_);
v___x_2661_ = ((size_t)0ULL);
v___x_2662_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkSepArray_spec__0(v_sep_2658_, v_as_2657_, v_sz_2660_, v___x_2661_, v___x_2659_);
v_snd_2663_ = lean_ctor_get(v___x_2662_, 1);
lean_inc(v_snd_2663_);
lean_dec_ref(v___x_2662_);
return v_snd_2663_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSepArray___boxed(lean_object* v_as_2664_, lean_object* v_sep_2665_){
_start:
{
lean_object* v_res_2666_; 
v_res_2666_ = l_Lean_mkSepArray(v_as_2664_, v_sep_2665_);
lean_dec_ref(v_as_2664_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkOptionalNode(lean_object* v_arg_2674_){
_start:
{
if (lean_obj_tag(v_arg_2674_) == 0)
{
lean_object* v___x_2675_; 
v___x_2675_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__2));
return v___x_2675_;
}
else
{
lean_object* v_val_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; 
v_val_2676_ = lean_ctor_get(v_arg_2674_, 0);
lean_inc(v_val_2676_);
lean_dec_ref_known(v_arg_2674_, 1);
v___x_2677_ = lean_unsigned_to_nat(1u);
v___x_2678_ = lean_mk_empty_array_with_capacity(v___x_2677_);
v___x_2679_ = lean_array_push(v___x_2678_, v_val_2676_);
v___x_2680_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2681_ = lean_box(2);
v___x_2682_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2682_, 0, v___x_2681_);
lean_ctor_set(v___x_2682_, 1, v___x_2680_);
lean_ctor_set(v___x_2682_, 2, v___x_2679_);
return v___x_2682_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkHole(lean_object* v_ref_2689_, uint8_t v_canonical_2690_){
_start:
{
lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; 
v___x_2691_ = ((lean_object*)(l_Lean_mkHole___closed__1));
v___x_2692_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken_maybePseudoSyntax___closed__0));
v___x_2693_ = l_Lean_mkAtomFrom(v_ref_2689_, v___x_2692_, v_canonical_2690_);
v___x_2694_ = lean_unsigned_to_nat(1u);
v___x_2695_ = lean_mk_empty_array_with_capacity(v___x_2694_);
v___x_2696_ = lean_array_push(v___x_2695_, v___x_2693_);
v___x_2697_ = lean_box(2);
v___x_2698_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2697_);
lean_ctor_set(v___x_2698_, 1, v___x_2691_);
lean_ctor_set(v___x_2698_, 2, v___x_2696_);
return v___x_2698_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHole___boxed(lean_object* v_ref_2699_, lean_object* v_canonical_2700_){
_start:
{
uint8_t v_canonical_boxed_2701_; lean_object* v_res_2702_; 
v_canonical_boxed_2701_ = lean_unbox(v_canonical_2700_);
v_res_2702_ = l_Lean_mkHole(v_ref_2699_, v_canonical_boxed_2701_);
lean_dec(v_ref_2699_);
return v_res_2702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep(lean_object* v_a_2703_, lean_object* v_sep_2704_){
_start:
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; 
v___x_2705_ = l_Lean_mkSepArray(v_a_2703_, v_sep_2704_);
v___x_2706_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2707_ = lean_box(2);
v___x_2708_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2708_, 0, v___x_2707_);
lean_ctor_set(v___x_2708_, 1, v___x_2706_);
lean_ctor_set(v___x_2708_, 2, v___x_2705_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkSep___boxed(lean_object* v_a_2709_, lean_object* v_sep_2710_){
_start:
{
lean_object* v_res_2711_; 
v_res_2711_ = l_Lean_Syntax_mkSep(v_a_2709_, v_sep_2710_);
lean_dec_ref(v_a_2709_);
return v_res_2711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object* v_sep_2718_, lean_object* v_elems_2719_){
_start:
{
uint8_t v___x_2720_; 
lean_inc_ref(v_sep_2718_);
v___x_2720_ = lean_string_isempty(v_sep_2718_);
if (v___x_2720_ == 0)
{
lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2721_ = l_Lean_mkAtom(v_sep_2718_);
v___x_2722_ = l_Lean_mkSepArray(v_elems_2719_, v___x_2721_);
return v___x_2722_;
}
else
{
lean_object* v___x_2723_; lean_object* v___x_2724_; 
lean_dec_ref(v_sep_2718_);
v___x_2723_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__1));
v___x_2724_ = l_Lean_mkSepArray(v_elems_2719_, v___x_2723_);
return v___x_2724_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElems___boxed(lean_object* v_sep_2725_, lean_object* v_elems_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2725_, v_elems_2726_);
lean_dec_ref(v_elems_2726_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(lean_object* v_elems_2728_, lean_object* v_toPure_2729_, lean_object* v_sep_2730_, lean_object* v_ref_2731_){
_start:
{
lean_object* v___y_2733_; uint8_t v___x_2736_; 
lean_inc_ref(v_sep_2730_);
v___x_2736_ = lean_string_isempty(v_sep_2730_);
if (v___x_2736_ == 0)
{
lean_object* v___x_2737_; 
v___x_2737_ = l_Lean_mkAtomFrom(v_ref_2731_, v_sep_2730_, v___x_2736_);
v___y_2733_ = v___x_2737_;
goto v___jp_2732_;
}
else
{
lean_object* v___x_2738_; 
lean_dec_ref(v_sep_2730_);
v___x_2738_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__1));
v___y_2733_ = v___x_2738_;
goto v___jp_2732_;
}
v___jp_2732_:
{
lean_object* v___x_2734_; lean_object* v___x_2735_; 
v___x_2734_ = l_Lean_mkSepArray(v_elems_2728_, v___y_2733_);
v___x_2735_ = lean_apply_2(v_toPure_2729_, lean_box(0), v___x_2734_);
return v___x_2735_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed(lean_object* v_elems_2739_, lean_object* v_toPure_2740_, lean_object* v_sep_2741_, lean_object* v_ref_2742_){
_start:
{
lean_object* v_res_2743_; 
v_res_2743_ = l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0(v_elems_2739_, v_toPure_2740_, v_sep_2741_, v_ref_2742_);
lean_dec(v_ref_2742_);
lean_dec_ref(v_elems_2739_);
return v_res_2743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(lean_object* v_inst_2744_, lean_object* v_inst_2745_, lean_object* v_sep_2746_, lean_object* v_elems_2747_){
_start:
{
lean_object* v_toApplicative_2748_; lean_object* v_toBind_2749_; lean_object* v_getRef_2750_; lean_object* v_toPure_2751_; lean_object* v___f_2752_; lean_object* v___x_2753_; 
v_toApplicative_2748_ = lean_ctor_get(v_inst_2744_, 0);
lean_inc_ref(v_toApplicative_2748_);
v_toBind_2749_ = lean_ctor_get(v_inst_2744_, 1);
lean_inc(v_toBind_2749_);
lean_dec_ref(v_inst_2744_);
v_getRef_2750_ = lean_ctor_get(v_inst_2745_, 0);
lean_inc(v_getRef_2750_);
lean_dec_ref(v_inst_2745_);
v_toPure_2751_ = lean_ctor_get(v_toApplicative_2748_, 1);
lean_inc(v_toPure_2751_);
lean_dec_ref(v_toApplicative_2748_);
v___f_2752_ = lean_alloc_closure((void*)(l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2752_, 0, v_elems_2747_);
lean_closure_set(v___f_2752_, 1, v_toPure_2751_);
lean_closure_set(v___f_2752_, 2, v_sep_2746_);
v___x_2753_ = lean_apply_4(v_toBind_2749_, lean_box(0), lean_box(0), v_getRef_2750_, v___f_2752_);
return v___x_2753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_ofElemsUsingRef(lean_object* v_m_2754_, lean_object* v_inst_2755_, lean_object* v_inst_2756_, lean_object* v_sep_2757_, lean_object* v_elems_2758_){
_start:
{
lean_object* v___x_2759_; 
v___x_2759_ = l_Lean_Syntax_SepArray_ofElemsUsingRef___redArg(v_inst_2755_, v_inst_2756_, v_sep_2757_, v_elems_2758_);
return v___x_2759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg(lean_object* v_sep_2760_, lean_object* v_elems_2761_){
_start:
{
lean_object* v___x_2762_; 
v___x_2762_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2760_, v_elems_2761_);
return v___x_2762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___redArg___boxed(lean_object* v_sep_2763_, lean_object* v_elems_2764_){
_start:
{
lean_object* v_res_2765_; 
v_res_2765_ = l_Lean_Syntax_TSepArray_ofElems___redArg(v_sep_2763_, v_elems_2764_);
lean_dec_ref(v_elems_2764_);
return v_res_2765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems(lean_object* v_k_2766_, lean_object* v_sep_2767_, lean_object* v_elems_2768_){
_start:
{
lean_object* v___x_2769_; 
v___x_2769_ = l_Lean_Syntax_SepArray_ofElems(v_sep_2767_, v_elems_2768_);
return v___x_2769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_ofElems___boxed(lean_object* v_k_2770_, lean_object* v_sep_2771_, lean_object* v_elems_2772_){
_start:
{
lean_object* v_res_2773_; 
v_res_2773_ = l_Lean_Syntax_TSepArray_ofElems(v_k_2770_, v_sep_2771_, v_elems_2772_);
lean_dec_ref(v_elems_2772_);
lean_dec(v_k_2770_);
return v_res_2773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayTSepArray(lean_object* v_k_2774_, lean_object* v_sep_2775_){
_start:
{
lean_object* v___x_2776_; 
v___x_2776_ = lean_alloc_closure((void*)(l_Lean_Syntax_TSepArray_ofElems___boxed), 3, 2);
lean_closure_set(v___x_2776_, 0, v_k_2774_);
lean_closure_set(v___x_2776_, 1, v_sep_2775_);
return v___x_2776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkApp(lean_object* v_fn_2783_, lean_object* v_x_2784_){
_start:
{
lean_object* v___x_2785_; lean_object* v___x_2786_; uint8_t v___x_2787_; 
v___x_2785_ = lean_array_get_size(v_x_2784_);
v___x_2786_ = lean_unsigned_to_nat(0u);
v___x_2787_ = lean_nat_dec_eq(v___x_2785_, v___x_2786_);
if (v___x_2787_ == 0)
{
lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; 
v___x_2788_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_2789_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_2790_ = lean_box(2);
v___x_2791_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2791_, 0, v___x_2790_);
lean_ctor_set(v___x_2791_, 1, v___x_2789_);
lean_ctor_set(v___x_2791_, 2, v_x_2784_);
v___x_2792_ = lean_unsigned_to_nat(2u);
v___x_2793_ = lean_mk_empty_array_with_capacity(v___x_2792_);
v___x_2794_ = lean_array_push(v___x_2793_, v_fn_2783_);
v___x_2795_ = lean_array_push(v___x_2794_, v___x_2791_);
v___x_2796_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2790_);
lean_ctor_set(v___x_2796_, 1, v___x_2788_);
lean_ctor_set(v___x_2796_, 2, v___x_2795_);
return v___x_2796_;
}
else
{
lean_dec_ref(v_x_2784_);
return v_fn_2783_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCApp(lean_object* v_fn_2797_, lean_object* v_args_2798_){
_start:
{
lean_object* v___x_2799_; lean_object* v___x_2800_; 
v___x_2799_ = l_Lean_mkCIdent(v_fn_2797_);
v___x_2800_ = l_Lean_Syntax_mkApp(v___x_2799_, v_args_2798_);
return v___x_2800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkLit(lean_object* v_kind_2801_, lean_object* v_val_2802_, lean_object* v_info_2803_){
_start:
{
lean_object* v_atom_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v_atom_2804_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_2804_, 0, v_info_2803_);
lean_ctor_set(v_atom_2804_, 1, v_val_2802_);
v___x_2805_ = lean_unsigned_to_nat(1u);
v___x_2806_ = lean_mk_empty_array_with_capacity(v___x_2805_);
v___x_2807_ = lean_array_push(v___x_2806_, v_atom_2804_);
v___x_2808_ = lean_box(2);
v___x_2809_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
lean_ctor_set(v___x_2809_, 1, v_kind_2801_);
lean_ctor_set(v___x_2809_, 2, v___x_2807_);
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit(uint32_t v_val_2813_, lean_object* v_info_2814_){
_start:
{
lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; 
v___x_2815_ = ((lean_object*)(l_Lean_Syntax_mkCharLit___closed__1));
v___x_2816_ = l_Char_quote(v_val_2813_);
v___x_2817_ = l_Lean_Syntax_mkLit(v___x_2815_, v___x_2816_, v_info_2814_);
return v___x_2817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkCharLit___boxed(lean_object* v_val_2818_, lean_object* v_info_2819_){
_start:
{
uint32_t v_val_boxed_2820_; lean_object* v_res_2821_; 
v_val_boxed_2820_ = lean_unbox_uint32(v_val_2818_);
lean_dec(v_val_2818_);
v_res_2821_ = l_Lean_Syntax_mkCharLit(v_val_boxed_2820_, v_info_2819_);
return v_res_2821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkStrLit(lean_object* v_val_2825_, lean_object* v_info_2826_){
_start:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2827_ = ((lean_object*)(l_Lean_Syntax_mkStrLit___closed__1));
v___x_2828_ = l_String_quote(v_val_2825_);
v___x_2829_ = l_Lean_Syntax_mkLit(v___x_2827_, v___x_2828_, v_info_2826_);
return v___x_2829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNumLit(lean_object* v_val_2833_, lean_object* v_info_2834_){
_start:
{
lean_object* v___x_2835_; lean_object* v___x_2836_; 
v___x_2835_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_2836_ = l_Lean_Syntax_mkLit(v___x_2835_, v_val_2833_, v_info_2834_);
return v___x_2836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit(lean_object* v_val_2837_, lean_object* v_info_2838_){
_start:
{
lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; 
v___x_2839_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_2840_ = l_Nat_reprFast(v_val_2837_);
v___x_2841_ = l_Lean_Syntax_mkLit(v___x_2839_, v___x_2840_, v_info_2838_);
return v___x_2841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNatLit___boxed(lean_object* v_val_2842_, lean_object* v_info_2843_){
_start:
{
lean_object* v_res_2844_; 
v_res_2844_ = l_Lean_Syntax_mkNatLit(v_val_2842_, v_info_2843_);
lean_dec(v_val_2842_);
return v_res_2844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkScientificLit(lean_object* v_val_2848_, lean_object* v_info_2849_){
_start:
{
lean_object* v___x_2850_; lean_object* v___x_2851_; 
v___x_2850_ = ((lean_object*)(l_Lean_Syntax_mkScientificLit___closed__1));
v___x_2851_ = l_Lean_Syntax_mkLit(v___x_2850_, v_val_2848_, v_info_2849_);
return v___x_2851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkNameLit(lean_object* v_val_2855_, lean_object* v_info_2856_){
_start:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; 
v___x_2857_ = ((lean_object*)(l_Lean_Syntax_mkNameLit___closed__1));
v___x_2858_ = l_Lean_Syntax_mkLit(v___x_2857_, v_val_2855_, v_info_2856_);
return v___x_2858_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(lean_object* v_s_2859_, lean_object* v_i_2860_, lean_object* v_val_2861_){
_start:
{
uint8_t v___x_2862_; 
v___x_2862_ = lean_string_utf8_at_end(v_s_2859_, v_i_2860_);
if (v___x_2862_ == 0)
{
uint32_t v_c_2863_; uint32_t v___x_2864_; uint8_t v___x_2865_; 
v_c_2863_ = lean_string_utf8_get(v_s_2859_, v_i_2860_);
v___x_2864_ = 48;
v___x_2865_ = lean_uint32_dec_eq(v_c_2863_, v___x_2864_);
if (v___x_2865_ == 0)
{
uint32_t v___x_2866_; uint8_t v___x_2867_; 
v___x_2866_ = 49;
v___x_2867_ = lean_uint32_dec_eq(v_c_2863_, v___x_2866_);
if (v___x_2867_ == 0)
{
uint32_t v___x_2868_; uint8_t v___x_2869_; 
v___x_2868_ = 95;
v___x_2869_ = lean_uint32_dec_eq(v_c_2863_, v___x_2868_);
if (v___x_2869_ == 0)
{
lean_object* v___x_2870_; 
lean_dec(v_val_2861_);
lean_dec(v_i_2860_);
v___x_2870_ = lean_box(0);
return v___x_2870_;
}
else
{
lean_object* v___x_2871_; 
v___x_2871_ = lean_string_utf8_next(v_s_2859_, v_i_2860_);
lean_dec(v_i_2860_);
v_i_2860_ = v___x_2871_;
goto _start;
}
}
else
{
lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; 
v___x_2873_ = lean_string_utf8_next(v_s_2859_, v_i_2860_);
lean_dec(v_i_2860_);
v___x_2874_ = lean_unsigned_to_nat(2u);
v___x_2875_ = lean_nat_mul(v___x_2874_, v_val_2861_);
lean_dec(v_val_2861_);
v___x_2876_ = lean_unsigned_to_nat(1u);
v___x_2877_ = lean_nat_add(v___x_2875_, v___x_2876_);
lean_dec(v___x_2875_);
v_i_2860_ = v___x_2873_;
v_val_2861_ = v___x_2877_;
goto _start;
}
}
else
{
lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2879_ = lean_string_utf8_next(v_s_2859_, v_i_2860_);
lean_dec(v_i_2860_);
v___x_2880_ = lean_unsigned_to_nat(2u);
v___x_2881_ = lean_nat_mul(v___x_2880_, v_val_2861_);
lean_dec(v_val_2861_);
v_i_2860_ = v___x_2879_;
v_val_2861_ = v___x_2881_;
goto _start;
}
}
else
{
lean_object* v___x_2883_; 
lean_dec(v_i_2860_);
v___x_2883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2883_, 0, v_val_2861_);
return v___x_2883_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux___boxed(lean_object* v_s_2884_, lean_object* v_i_2885_, lean_object* v_val_2886_){
_start:
{
lean_object* v_res_2887_; 
v_res_2887_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(v_s_2884_, v_i_2885_, v_val_2886_);
lean_dec_ref(v_s_2884_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(lean_object* v_s_2888_, lean_object* v_i_2889_, lean_object* v_val_2890_){
_start:
{
uint8_t v___x_2891_; 
v___x_2891_ = lean_string_utf8_at_end(v_s_2888_, v_i_2889_);
if (v___x_2891_ == 0)
{
uint32_t v_c_2892_; uint32_t v___x_2899_; uint8_t v___x_2900_; 
v_c_2892_ = lean_string_utf8_get(v_s_2888_, v_i_2889_);
v___x_2899_ = 48;
v___x_2900_ = lean_uint32_dec_le(v___x_2899_, v_c_2892_);
if (v___x_2900_ == 0)
{
goto v___jp_2893_;
}
else
{
uint32_t v___x_2901_; uint8_t v___x_2902_; 
v___x_2901_ = 55;
v___x_2902_ = lean_uint32_dec_le(v_c_2892_, v___x_2901_);
if (v___x_2902_ == 0)
{
goto v___jp_2893_;
}
else
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2903_ = lean_string_utf8_next(v_s_2888_, v_i_2889_);
lean_dec(v_i_2889_);
v___x_2904_ = lean_unsigned_to_nat(8u);
v___x_2905_ = lean_nat_mul(v___x_2904_, v_val_2890_);
lean_dec(v_val_2890_);
v___x_2906_ = lean_uint32_to_nat(v_c_2892_);
v___x_2907_ = lean_nat_add(v___x_2905_, v___x_2906_);
lean_dec(v___x_2906_);
lean_dec(v___x_2905_);
v___x_2908_ = lean_unsigned_to_nat(48u);
v___x_2909_ = lean_nat_sub(v___x_2907_, v___x_2908_);
lean_dec(v___x_2907_);
v_i_2889_ = v___x_2903_;
v_val_2890_ = v___x_2909_;
goto _start;
}
}
v___jp_2893_:
{
uint32_t v___x_2894_; uint8_t v___x_2895_; 
v___x_2894_ = 95;
v___x_2895_ = lean_uint32_dec_eq(v_c_2892_, v___x_2894_);
if (v___x_2895_ == 0)
{
lean_object* v___x_2896_; 
lean_dec(v_val_2890_);
lean_dec(v_i_2889_);
v___x_2896_ = lean_box(0);
return v___x_2896_;
}
else
{
lean_object* v___x_2897_; 
v___x_2897_ = lean_string_utf8_next(v_s_2888_, v_i_2889_);
lean_dec(v_i_2889_);
v_i_2889_ = v___x_2897_;
goto _start;
}
}
}
else
{
lean_object* v___x_2911_; 
lean_dec(v_i_2889_);
v___x_2911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2911_, 0, v_val_2890_);
return v___x_2911_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux___boxed(lean_object* v_s_2912_, lean_object* v_i_2913_, lean_object* v_val_2914_){
_start:
{
lean_object* v_res_2915_; 
v_res_2915_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(v_s_2912_, v_i_2913_, v_val_2914_);
lean_dec_ref(v_s_2912_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(lean_object* v_s_2916_, lean_object* v_i_2917_){
_start:
{
uint32_t v_c_2918_; lean_object* v_i_2919_; uint32_t v___x_2946_; uint8_t v___x_2947_; 
v_c_2918_ = lean_string_utf8_get(v_s_2916_, v_i_2917_);
v_i_2919_ = lean_string_utf8_next(v_s_2916_, v_i_2917_);
v___x_2946_ = 48;
v___x_2947_ = lean_uint32_dec_le(v___x_2946_, v_c_2918_);
if (v___x_2947_ == 0)
{
goto v___jp_2934_;
}
else
{
uint32_t v___x_2948_; uint8_t v___x_2949_; 
v___x_2948_ = 57;
v___x_2949_ = lean_uint32_dec_le(v_c_2918_, v___x_2948_);
if (v___x_2949_ == 0)
{
goto v___jp_2934_;
}
else
{
lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; 
v___x_2950_ = lean_uint32_to_nat(v_c_2918_);
v___x_2951_ = lean_unsigned_to_nat(48u);
v___x_2952_ = lean_nat_sub(v___x_2950_, v___x_2951_);
lean_dec(v___x_2950_);
v___x_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2953_, 0, v___x_2952_);
lean_ctor_set(v___x_2953_, 1, v_i_2919_);
v___x_2954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2954_, 0, v___x_2953_);
return v___x_2954_;
}
}
v___jp_2920_:
{
uint32_t v___x_2921_; uint8_t v___x_2922_; 
v___x_2921_ = 65;
v___x_2922_ = lean_uint32_dec_le(v___x_2921_, v_c_2918_);
if (v___x_2922_ == 0)
{
lean_object* v___x_2923_; 
lean_dec(v_i_2919_);
v___x_2923_ = lean_box(0);
return v___x_2923_;
}
else
{
uint32_t v___x_2924_; uint8_t v___x_2925_; 
v___x_2924_ = 70;
v___x_2925_ = lean_uint32_dec_le(v_c_2918_, v___x_2924_);
if (v___x_2925_ == 0)
{
lean_object* v___x_2926_; 
lean_dec(v_i_2919_);
v___x_2926_ = lean_box(0);
return v___x_2926_;
}
else
{
lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2927_ = lean_unsigned_to_nat(10u);
v___x_2928_ = lean_uint32_to_nat(v_c_2918_);
v___x_2929_ = lean_nat_add(v___x_2927_, v___x_2928_);
lean_dec(v___x_2928_);
v___x_2930_ = lean_unsigned_to_nat(65u);
v___x_2931_ = lean_nat_sub(v___x_2929_, v___x_2930_);
lean_dec(v___x_2929_);
v___x_2932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2932_, 0, v___x_2931_);
lean_ctor_set(v___x_2932_, 1, v_i_2919_);
v___x_2933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2932_);
return v___x_2933_;
}
}
}
v___jp_2934_:
{
uint32_t v___x_2935_; uint8_t v___x_2936_; 
v___x_2935_ = 97;
v___x_2936_ = lean_uint32_dec_le(v___x_2935_, v_c_2918_);
if (v___x_2936_ == 0)
{
goto v___jp_2920_;
}
else
{
uint32_t v___x_2937_; uint8_t v___x_2938_; 
v___x_2937_ = 102;
v___x_2938_ = lean_uint32_dec_le(v_c_2918_, v___x_2937_);
if (v___x_2938_ == 0)
{
goto v___jp_2920_;
}
else
{
lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; 
v___x_2939_ = lean_unsigned_to_nat(10u);
v___x_2940_ = lean_uint32_to_nat(v_c_2918_);
v___x_2941_ = lean_nat_add(v___x_2939_, v___x_2940_);
lean_dec(v___x_2940_);
v___x_2942_ = lean_unsigned_to_nat(97u);
v___x_2943_ = lean_nat_sub(v___x_2941_, v___x_2942_);
lean_dec(v___x_2941_);
v___x_2944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2944_, 0, v___x_2943_);
lean_ctor_set(v___x_2944_, 1, v_i_2919_);
v___x_2945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2944_);
return v___x_2945_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit___boxed(lean_object* v_s_2955_, lean_object* v_i_2956_){
_start:
{
lean_object* v_res_2957_; 
v_res_2957_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_2955_, v_i_2956_);
lean_dec(v_i_2956_);
lean_dec_ref(v_s_2955_);
return v_res_2957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(lean_object* v_s_2958_, lean_object* v_i_2959_, lean_object* v_val_2960_){
_start:
{
uint8_t v___x_2961_; 
v___x_2961_ = lean_string_utf8_at_end(v_s_2958_, v_i_2959_);
if (v___x_2961_ == 0)
{
lean_object* v___x_2962_; 
v___x_2962_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_2958_, v_i_2959_);
if (lean_obj_tag(v___x_2962_) == 0)
{
uint32_t v___x_2963_; uint32_t v___x_2964_; uint8_t v___x_2965_; 
v___x_2963_ = lean_string_utf8_get(v_s_2958_, v_i_2959_);
v___x_2964_ = 95;
v___x_2965_ = lean_uint32_dec_eq(v___x_2963_, v___x_2964_);
if (v___x_2965_ == 0)
{
lean_object* v___x_2966_; 
lean_dec(v_val_2960_);
lean_dec(v_i_2959_);
v___x_2966_ = lean_box(0);
return v___x_2966_;
}
else
{
lean_object* v___x_2967_; 
v___x_2967_ = lean_string_utf8_next(v_s_2958_, v_i_2959_);
lean_dec(v_i_2959_);
v_i_2959_ = v___x_2967_;
goto _start;
}
}
else
{
lean_object* v_val_2969_; lean_object* v_fst_2970_; lean_object* v_snd_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; 
lean_dec(v_i_2959_);
v_val_2969_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_val_2969_);
lean_dec_ref_known(v___x_2962_, 1);
v_fst_2970_ = lean_ctor_get(v_val_2969_, 0);
lean_inc(v_fst_2970_);
v_snd_2971_ = lean_ctor_get(v_val_2969_, 1);
lean_inc(v_snd_2971_);
lean_dec(v_val_2969_);
v___x_2972_ = lean_unsigned_to_nat(16u);
v___x_2973_ = lean_nat_mul(v___x_2972_, v_val_2960_);
lean_dec(v_val_2960_);
v___x_2974_ = lean_nat_add(v___x_2973_, v_fst_2970_);
lean_dec(v_fst_2970_);
lean_dec(v___x_2973_);
v_i_2959_ = v_snd_2971_;
v_val_2960_ = v___x_2974_;
goto _start;
}
}
else
{
lean_object* v___x_2976_; 
lean_dec(v_i_2959_);
v___x_2976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2976_, 0, v_val_2960_);
return v___x_2976_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux___boxed(lean_object* v_s_2977_, lean_object* v_i_2978_, lean_object* v_val_2979_){
_start:
{
lean_object* v_res_2980_; 
v_res_2980_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_s_2977_, v_i_2978_, v_val_2979_);
lean_dec_ref(v_s_2977_);
return v_res_2980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLit___boxed(lean_object* v_s_2982_){
_start:
{
lean_object* v_res_2983_; 
v_res_2983_ = lean_decode_decimal_lit(v_s_2982_);
return v_res_2983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(lean_object* v_s_2984_, lean_object* v_i_2985_, lean_object* v_val_2986_){
_start:
{
uint32_t v___y_2988_; lean_object* v___x_3010_; uint8_t v___x_3011_; 
v___x_3010_ = lean_unsigned_to_nat(0u);
v___x_3011_ = lean_nat_dec_eq(v_i_2985_, v___x_3010_);
if (v___x_3011_ == 0)
{
goto v___jp_2994_;
}
else
{
uint8_t v___x_3012_; 
v___x_3012_ = lean_nat_dec_eq(v_val_2986_, v___x_3010_);
if (v___x_3012_ == 0)
{
goto v___jp_2994_;
}
else
{
lean_object* v___x_3013_; 
lean_dec(v_val_2986_);
lean_dec(v_i_2985_);
v___x_3013_ = lean_decode_decimal_lit(v_s_2984_);
return v___x_3013_;
}
}
v___jp_2987_:
{
uint32_t v___x_2989_; uint8_t v___x_2990_; 
v___x_2989_ = 95;
v___x_2990_ = lean_uint32_dec_eq(v___y_2988_, v___x_2989_);
if (v___x_2990_ == 0)
{
lean_object* v___x_2991_; 
lean_dec(v_val_2986_);
lean_dec(v_i_2985_);
lean_dec_ref(v_s_2984_);
v___x_2991_ = lean_box(0);
return v___x_2991_;
}
else
{
lean_object* v___x_2992_; 
v___x_2992_ = lean_string_utf8_next(v_s_2984_, v_i_2985_);
lean_dec(v_i_2985_);
v_i_2985_ = v___x_2992_;
goto _start;
}
}
v___jp_2994_:
{
uint8_t v___x_2995_; 
v___x_2995_ = lean_string_utf8_at_end(v_s_2984_, v_i_2985_);
if (v___x_2995_ == 0)
{
uint32_t v_c_2996_; uint32_t v___x_2997_; uint8_t v___x_2998_; 
v_c_2996_ = lean_string_utf8_get(v_s_2984_, v_i_2985_);
v___x_2997_ = 48;
v___x_2998_ = lean_uint32_dec_le(v___x_2997_, v_c_2996_);
if (v___x_2998_ == 0)
{
v___y_2988_ = v_c_2996_;
goto v___jp_2987_;
}
else
{
uint32_t v___x_2999_; uint8_t v___x_3000_; 
v___x_2999_ = 57;
v___x_3000_ = lean_uint32_dec_le(v_c_2996_, v___x_2999_);
if (v___x_3000_ == 0)
{
v___y_2988_ = v_c_2996_;
goto v___jp_2987_;
}
else
{
lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; 
v___x_3001_ = lean_string_utf8_next(v_s_2984_, v_i_2985_);
lean_dec(v_i_2985_);
v___x_3002_ = lean_unsigned_to_nat(10u);
v___x_3003_ = lean_nat_mul(v___x_3002_, v_val_2986_);
lean_dec(v_val_2986_);
v___x_3004_ = lean_uint32_to_nat(v_c_2996_);
v___x_3005_ = lean_nat_add(v___x_3003_, v___x_3004_);
lean_dec(v___x_3004_);
lean_dec(v___x_3003_);
v___x_3006_ = lean_unsigned_to_nat(48u);
v___x_3007_ = lean_nat_sub(v___x_3005_, v___x_3006_);
lean_dec(v___x_3005_);
v_i_2985_ = v___x_3001_;
v_val_2986_ = v___x_3007_;
goto _start;
}
}
}
else
{
lean_object* v___x_3009_; 
lean_dec(v_i_2985_);
lean_dec_ref(v_s_2984_);
v___x_3009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3009_, 0, v_val_2986_);
return v___x_3009_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNatLitVal_x3f(lean_object* v_s_3016_){
_start:
{
lean_object* v_len_3017_; lean_object* v___x_3018_; uint8_t v___x_3028_; 
v_len_3017_ = lean_string_length(v_s_3016_);
v___x_3018_ = lean_unsigned_to_nat(0u);
v___x_3028_ = lean_nat_dec_eq(v_len_3017_, v___x_3018_);
if (v___x_3028_ == 0)
{
uint32_t v_c_3029_; uint32_t v___x_3030_; uint8_t v___x_3031_; 
v_c_3029_ = lean_string_utf8_get(v_s_3016_, v___x_3018_);
v___x_3030_ = 48;
v___x_3031_ = lean_uint32_dec_eq(v_c_3029_, v___x_3030_);
if (v___x_3031_ == 0)
{
uint8_t v___x_3032_; 
lean_dec(v_len_3017_);
v___x_3032_ = lean_uint32_dec_le(v___x_3030_, v_c_3029_);
if (v___x_3032_ == 0)
{
lean_object* v___x_3033_; 
lean_dec_ref(v_s_3016_);
v___x_3033_ = lean_box(0);
return v___x_3033_;
}
else
{
uint32_t v___x_3034_; uint8_t v___x_3035_; 
v___x_3034_ = 57;
v___x_3035_ = lean_uint32_dec_le(v_c_3029_, v___x_3034_);
if (v___x_3035_ == 0)
{
lean_object* v___x_3036_; 
lean_dec_ref(v_s_3016_);
v___x_3036_ = lean_box(0);
return v___x_3036_;
}
else
{
lean_object* v___x_3037_; 
v___x_3037_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_3016_, v___x_3018_, v___x_3018_);
return v___x_3037_;
}
}
}
else
{
lean_object* v___x_3038_; uint8_t v___x_3039_; 
v___x_3038_ = lean_unsigned_to_nat(1u);
v___x_3039_ = lean_nat_dec_eq(v_len_3017_, v___x_3038_);
lean_dec(v_len_3017_);
if (v___x_3039_ == 0)
{
uint32_t v_c_3040_; uint32_t v___x_3041_; uint8_t v___x_3042_; 
v_c_3040_ = lean_string_utf8_get(v_s_3016_, v___x_3038_);
v___x_3041_ = 120;
v___x_3042_ = lean_uint32_dec_eq(v_c_3040_, v___x_3041_);
if (v___x_3042_ == 0)
{
uint32_t v___x_3043_; uint8_t v___x_3044_; 
v___x_3043_ = 88;
v___x_3044_ = lean_uint32_dec_eq(v_c_3040_, v___x_3043_);
if (v___x_3044_ == 0)
{
uint32_t v___x_3045_; uint8_t v___x_3046_; 
v___x_3045_ = 98;
v___x_3046_ = lean_uint32_dec_eq(v_c_3040_, v___x_3045_);
if (v___x_3046_ == 0)
{
uint32_t v___x_3047_; uint8_t v___x_3048_; 
v___x_3047_ = 66;
v___x_3048_ = lean_uint32_dec_eq(v_c_3040_, v___x_3047_);
if (v___x_3048_ == 0)
{
uint32_t v___x_3049_; uint8_t v___x_3050_; 
v___x_3049_ = 111;
v___x_3050_ = lean_uint32_dec_eq(v_c_3040_, v___x_3049_);
if (v___x_3050_ == 0)
{
uint32_t v___x_3051_; uint8_t v___x_3052_; 
v___x_3051_ = 79;
v___x_3052_ = lean_uint32_dec_eq(v_c_3040_, v___x_3051_);
if (v___x_3052_ == 0)
{
uint8_t v___x_3053_; 
v___x_3053_ = lean_uint32_dec_le(v___x_3030_, v_c_3040_);
if (v___x_3053_ == 0)
{
lean_object* v___x_3054_; 
lean_dec_ref(v_s_3016_);
v___x_3054_ = lean_box(0);
return v___x_3054_;
}
else
{
uint32_t v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = 57;
v___x_3056_ = lean_uint32_dec_le(v_c_3040_, v___x_3055_);
if (v___x_3056_ == 0)
{
lean_object* v___x_3057_; 
lean_dec_ref(v_s_3016_);
v___x_3057_ = lean_box(0);
return v___x_3057_;
}
else
{
lean_object* v___x_3058_; 
v___x_3058_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeDecimalLitAux(v_s_3016_, v___x_3018_, v___x_3018_);
return v___x_3058_;
}
}
}
else
{
goto v___jp_3019_;
}
}
else
{
goto v___jp_3019_;
}
}
else
{
goto v___jp_3022_;
}
}
else
{
goto v___jp_3022_;
}
}
else
{
goto v___jp_3025_;
}
}
else
{
goto v___jp_3025_;
}
}
else
{
lean_object* v___x_3059_; 
lean_dec_ref(v_s_3016_);
v___x_3059_ = ((lean_object*)(l_Lean_Syntax_decodeNatLitVal_x3f___closed__0));
return v___x_3059_;
}
}
}
else
{
lean_object* v___x_3060_; 
lean_dec(v_len_3017_);
lean_dec_ref(v_s_3016_);
v___x_3060_ = lean_box(0);
return v___x_3060_;
}
v___jp_3019_:
{
lean_object* v___x_3020_; lean_object* v___x_3021_; 
v___x_3020_ = lean_unsigned_to_nat(2u);
v___x_3021_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeOctalLitAux(v_s_3016_, v___x_3020_, v___x_3018_);
lean_dec_ref(v_s_3016_);
return v___x_3021_;
}
v___jp_3022_:
{
lean_object* v___x_3023_; lean_object* v___x_3024_; 
v___x_3023_ = lean_unsigned_to_nat(2u);
v___x_3024_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeBinLitAux(v_s_3016_, v___x_3023_, v___x_3018_);
lean_dec_ref(v_s_3016_);
return v___x_3024_;
}
v___jp_3025_:
{
lean_object* v___x_3026_; lean_object* v___x_3027_; 
v___x_3026_ = lean_unsigned_to_nat(2u);
v___x_3027_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_s_3016_, v___x_3026_, v___x_3018_);
lean_dec_ref(v_s_3016_);
return v___x_3027_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f(lean_object* v_litKind_3061_, lean_object* v_stx_3062_){
_start:
{
if (lean_obj_tag(v_stx_3062_) == 1)
{
lean_object* v_kind_3063_; lean_object* v_args_3064_; uint8_t v___x_3065_; 
v_kind_3063_ = lean_ctor_get(v_stx_3062_, 1);
v_args_3064_ = lean_ctor_get(v_stx_3062_, 2);
v___x_3065_ = lean_name_eq(v_kind_3063_, v_litKind_3061_);
if (v___x_3065_ == 0)
{
lean_object* v___x_3066_; 
v___x_3066_ = lean_box(0);
return v___x_3066_;
}
else
{
lean_object* v___x_3067_; lean_object* v___x_3068_; uint8_t v___x_3069_; 
v___x_3067_ = lean_array_get_size(v_args_3064_);
v___x_3068_ = lean_unsigned_to_nat(1u);
v___x_3069_ = lean_nat_dec_eq(v___x_3067_, v___x_3068_);
if (v___x_3069_ == 0)
{
lean_object* v___x_3070_; 
v___x_3070_ = lean_box(0);
return v___x_3070_;
}
else
{
lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3071_ = lean_unsigned_to_nat(0u);
v___x_3072_ = lean_array_fget_borrowed(v_args_3064_, v___x_3071_);
if (lean_obj_tag(v___x_3072_) == 2)
{
lean_object* v_val_3073_; lean_object* v___x_3074_; 
v_val_3073_ = lean_ctor_get(v___x_3072_, 1);
lean_inc_ref(v_val_3073_);
v___x_3074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3074_, 0, v_val_3073_);
return v___x_3074_;
}
else
{
lean_object* v___x_3075_; 
v___x_3075_ = lean_box(0);
return v___x_3075_;
}
}
}
}
else
{
lean_object* v___x_3076_; 
v___x_3076_ = lean_box(0);
return v___x_3076_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isLit_x3f___boxed(lean_object* v_litKind_3077_, lean_object* v_stx_3078_){
_start:
{
lean_object* v_res_3079_; 
v_res_3079_ = l_Lean_Syntax_isLit_x3f(v_litKind_3077_, v_stx_3078_);
lean_dec(v_stx_3078_);
lean_dec(v_litKind_3077_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(lean_object* v_litKind_3080_, lean_object* v_stx_3081_){
_start:
{
lean_object* v___x_3082_; 
v___x_3082_ = l_Lean_Syntax_isLit_x3f(v_litKind_3080_, v_stx_3081_);
if (lean_obj_tag(v___x_3082_) == 0)
{
lean_object* v___x_3083_; 
v___x_3083_ = lean_box(0);
return v___x_3083_;
}
else
{
lean_object* v_val_3084_; lean_object* v___x_3085_; 
v_val_3084_ = lean_ctor_get(v___x_3082_, 0);
lean_inc(v_val_3084_);
lean_dec_ref_known(v___x_3082_, 1);
v___x_3085_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_val_3084_);
return v___x_3085_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux___boxed(lean_object* v_litKind_3086_, lean_object* v_stx_3087_){
_start:
{
lean_object* v_res_3088_; 
v_res_3088_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v_litKind_3086_, v_stx_3087_);
lean_dec(v_stx_3087_);
lean_dec(v_litKind_3086_);
return v_res_3088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object* v_s_3089_){
_start:
{
lean_object* v___x_3090_; lean_object* v___x_3091_; 
v___x_3090_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
v___x_3091_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v___x_3090_, v_s_3089_);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNatLit_x3f___boxed(lean_object* v_s_3092_){
_start:
{
lean_object* v_res_3093_; 
v_res_3093_ = l_Lean_Syntax_isNatLit_x3f(v_s_3092_);
lean_dec(v_s_3092_);
return v_res_3093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f(lean_object* v_s_3097_){
_start:
{
lean_object* v___x_3098_; lean_object* v___x_3099_; 
v___x_3098_ = ((lean_object*)(l_Lean_Syntax_isFieldIdx_x3f___closed__1));
v___x_3099_ = l___private_Init_Meta_Defs_0__Lean_Syntax_isNatLitAux(v___x_3098_, v_s_3097_);
return v___x_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isFieldIdx_x3f___boxed(lean_object* v_s_3100_){
_start:
{
lean_object* v_res_3101_; 
v_res_3101_ = l_Lean_Syntax_isFieldIdx_x3f(v_s_3100_);
lean_dec(v_s_3100_);
return v_res_3101_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(lean_object* v_s_3102_, lean_object* v_i_3103_, lean_object* v_val_3104_, lean_object* v_e_3105_, uint8_t v_sign_3106_, lean_object* v_exp_3107_){
_start:
{
uint8_t v___x_3108_; 
v___x_3108_ = lean_string_utf8_at_end(v_s_3102_, v_i_3103_);
if (v___x_3108_ == 0)
{
uint32_t v_c_3109_; uint32_t v___x_3116_; uint8_t v___x_3117_; 
v_c_3109_ = lean_string_utf8_get(v_s_3102_, v_i_3103_);
v___x_3116_ = 48;
v___x_3117_ = lean_uint32_dec_le(v___x_3116_, v_c_3109_);
if (v___x_3117_ == 0)
{
goto v___jp_3110_;
}
else
{
uint32_t v___x_3118_; uint8_t v___x_3119_; 
v___x_3118_ = 57;
v___x_3119_ = lean_uint32_dec_le(v_c_3109_, v___x_3118_);
if (v___x_3119_ == 0)
{
goto v___jp_3110_;
}
else
{
lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
v___x_3120_ = lean_string_utf8_next(v_s_3102_, v_i_3103_);
lean_dec(v_i_3103_);
v___x_3121_ = lean_unsigned_to_nat(10u);
v___x_3122_ = lean_nat_mul(v___x_3121_, v_exp_3107_);
lean_dec(v_exp_3107_);
v___x_3123_ = lean_uint32_to_nat(v_c_3109_);
v___x_3124_ = lean_nat_add(v___x_3122_, v___x_3123_);
lean_dec(v___x_3123_);
lean_dec(v___x_3122_);
v___x_3125_ = lean_unsigned_to_nat(48u);
v___x_3126_ = lean_nat_sub(v___x_3124_, v___x_3125_);
lean_dec(v___x_3124_);
v_i_3103_ = v___x_3120_;
v_exp_3107_ = v___x_3126_;
goto _start;
}
}
v___jp_3110_:
{
uint32_t v___x_3111_; uint8_t v___x_3112_; 
v___x_3111_ = 95;
v___x_3112_ = lean_uint32_dec_eq(v_c_3109_, v___x_3111_);
if (v___x_3112_ == 0)
{
lean_object* v___x_3113_; 
lean_dec(v_exp_3107_);
lean_dec(v_val_3104_);
lean_dec(v_i_3103_);
v___x_3113_ = lean_box(0);
return v___x_3113_;
}
else
{
lean_object* v___x_3114_; 
v___x_3114_ = lean_string_utf8_next(v_s_3102_, v_i_3103_);
lean_dec(v_i_3103_);
v_i_3103_ = v___x_3114_;
goto _start;
}
}
}
else
{
lean_dec(v_i_3103_);
if (v_sign_3106_ == 0)
{
uint8_t v___x_3128_; 
v___x_3128_ = lean_nat_dec_le(v_e_3105_, v_exp_3107_);
if (v___x_3128_ == 0)
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; 
v___x_3129_ = lean_nat_sub(v_e_3105_, v_exp_3107_);
lean_dec(v_exp_3107_);
v___x_3130_ = lean_box(v___x_3108_);
v___x_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3130_);
lean_ctor_set(v___x_3131_, 1, v___x_3129_);
v___x_3132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3132_, 0, v_val_3104_);
lean_ctor_set(v___x_3132_, 1, v___x_3131_);
v___x_3133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3133_, 0, v___x_3132_);
return v___x_3133_;
}
else
{
lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; 
v___x_3134_ = lean_nat_sub(v_exp_3107_, v_e_3105_);
lean_dec(v_exp_3107_);
v___x_3135_ = lean_box(v_sign_3106_);
v___x_3136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3136_, 0, v___x_3135_);
lean_ctor_set(v___x_3136_, 1, v___x_3134_);
v___x_3137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3137_, 0, v_val_3104_);
lean_ctor_set(v___x_3137_, 1, v___x_3136_);
v___x_3138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3138_, 0, v___x_3137_);
return v___x_3138_;
}
}
else
{
lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; 
v___x_3139_ = lean_nat_add(v_exp_3107_, v_e_3105_);
lean_dec(v_exp_3107_);
v___x_3140_ = lean_box(v_sign_3106_);
v___x_3141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3140_);
lean_ctor_set(v___x_3141_, 1, v___x_3139_);
v___x_3142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3142_, 0, v_val_3104_);
lean_ctor_set(v___x_3142_, 1, v___x_3141_);
v___x_3143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3143_, 0, v___x_3142_);
return v___x_3143_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp___boxed(lean_object* v_s_3144_, lean_object* v_i_3145_, lean_object* v_val_3146_, lean_object* v_e_3147_, lean_object* v_sign_3148_, lean_object* v_exp_3149_){
_start:
{
uint8_t v_sign_boxed_3150_; lean_object* v_res_3151_; 
v_sign_boxed_3150_ = lean_unbox(v_sign_3148_);
v_res_3151_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3144_, v_i_3145_, v_val_3146_, v_e_3147_, v_sign_boxed_3150_, v_exp_3149_);
lean_dec(v_e_3147_);
lean_dec_ref(v_s_3144_);
return v_res_3151_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(lean_object* v_s_3152_, lean_object* v_i_3153_, lean_object* v_val_3154_, lean_object* v_e_3155_){
_start:
{
uint8_t v___x_3156_; 
v___x_3156_ = lean_string_utf8_at_end(v_s_3152_, v_i_3153_);
if (v___x_3156_ == 0)
{
uint32_t v_c_3157_; uint32_t v___x_3158_; uint8_t v___x_3159_; 
v_c_3157_ = lean_string_utf8_get(v_s_3152_, v_i_3153_);
v___x_3158_ = 45;
v___x_3159_ = lean_uint32_dec_eq(v_c_3157_, v___x_3158_);
if (v___x_3159_ == 0)
{
uint32_t v___x_3160_; uint8_t v___x_3161_; 
v___x_3160_ = 43;
v___x_3161_ = lean_uint32_dec_eq(v_c_3157_, v___x_3160_);
if (v___x_3161_ == 0)
{
lean_object* v___x_3162_; lean_object* v___x_3163_; 
v___x_3162_ = lean_unsigned_to_nat(0u);
v___x_3163_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3152_, v_i_3153_, v_val_3154_, v_e_3155_, v___x_3161_, v___x_3162_);
return v___x_3163_;
}
else
{
lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3164_ = lean_string_utf8_next(v_s_3152_, v_i_3153_);
lean_dec(v_i_3153_);
v___x_3165_ = lean_unsigned_to_nat(0u);
v___x_3166_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3152_, v___x_3164_, v_val_3154_, v_e_3155_, v___x_3159_, v___x_3165_);
return v___x_3166_;
}
}
else
{
lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; 
v___x_3167_ = lean_string_utf8_next(v_s_3152_, v_i_3153_);
lean_dec(v_i_3153_);
v___x_3168_ = lean_unsigned_to_nat(0u);
v___x_3169_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterExp(v_s_3152_, v___x_3167_, v_val_3154_, v_e_3155_, v___x_3159_, v___x_3168_);
return v___x_3169_;
}
}
else
{
lean_object* v___x_3170_; 
lean_dec(v_val_3154_);
lean_dec(v_i_3153_);
v___x_3170_ = lean_box(0);
return v___x_3170_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp___boxed(lean_object* v_s_3171_, lean_object* v_i_3172_, lean_object* v_val_3173_, lean_object* v_e_3174_){
_start:
{
lean_object* v_res_3175_; 
v_res_3175_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3171_, v_i_3172_, v_val_3173_, v_e_3174_);
lean_dec(v_e_3174_);
lean_dec_ref(v_s_3171_);
return v_res_3175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(lean_object* v_s_3176_, lean_object* v_i_3177_, lean_object* v_val_3178_, lean_object* v_e_3179_){
_start:
{
uint8_t v___x_3183_; 
v___x_3183_ = lean_string_utf8_at_end(v_s_3176_, v_i_3177_);
if (v___x_3183_ == 0)
{
uint32_t v_c_3184_; uint32_t v___x_3195_; uint8_t v___x_3196_; 
v_c_3184_ = lean_string_utf8_get(v_s_3176_, v_i_3177_);
v___x_3195_ = 48;
v___x_3196_ = lean_uint32_dec_le(v___x_3195_, v_c_3184_);
if (v___x_3196_ == 0)
{
goto v___jp_3185_;
}
else
{
uint32_t v___x_3197_; uint8_t v___x_3198_; 
v___x_3197_ = 57;
v___x_3198_ = lean_uint32_dec_le(v_c_3184_, v___x_3197_);
if (v___x_3198_ == 0)
{
goto v___jp_3185_;
}
else
{
lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; 
v___x_3199_ = lean_string_utf8_next(v_s_3176_, v_i_3177_);
lean_dec(v_i_3177_);
v___x_3200_ = lean_unsigned_to_nat(10u);
v___x_3201_ = lean_nat_mul(v___x_3200_, v_val_3178_);
lean_dec(v_val_3178_);
v___x_3202_ = lean_uint32_to_nat(v_c_3184_);
v___x_3203_ = lean_nat_add(v___x_3201_, v___x_3202_);
lean_dec(v___x_3202_);
lean_dec(v___x_3201_);
v___x_3204_ = lean_unsigned_to_nat(48u);
v___x_3205_ = lean_nat_sub(v___x_3203_, v___x_3204_);
lean_dec(v___x_3203_);
v___x_3206_ = lean_unsigned_to_nat(1u);
v___x_3207_ = lean_nat_add(v_e_3179_, v___x_3206_);
lean_dec(v_e_3179_);
v_i_3177_ = v___x_3199_;
v_val_3178_ = v___x_3205_;
v_e_3179_ = v___x_3207_;
goto _start;
}
}
v___jp_3185_:
{
uint32_t v___x_3186_; uint8_t v___x_3187_; 
v___x_3186_ = 95;
v___x_3187_ = lean_uint32_dec_eq(v_c_3184_, v___x_3186_);
if (v___x_3187_ == 0)
{
uint32_t v___x_3188_; uint8_t v___x_3189_; 
v___x_3188_ = 101;
v___x_3189_ = lean_uint32_dec_eq(v_c_3184_, v___x_3188_);
if (v___x_3189_ == 0)
{
uint32_t v___x_3190_; uint8_t v___x_3191_; 
v___x_3190_ = 69;
v___x_3191_ = lean_uint32_dec_eq(v_c_3184_, v___x_3190_);
if (v___x_3191_ == 0)
{
lean_object* v___x_3192_; 
lean_dec(v_e_3179_);
lean_dec(v_val_3178_);
lean_dec(v_i_3177_);
v___x_3192_ = lean_box(0);
return v___x_3192_;
}
else
{
goto v___jp_3180_;
}
}
else
{
goto v___jp_3180_;
}
}
else
{
lean_object* v___x_3193_; 
v___x_3193_ = lean_string_utf8_next(v_s_3176_, v_i_3177_);
lean_dec(v_i_3177_);
v_i_3177_ = v___x_3193_;
goto _start;
}
}
}
else
{
lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; 
lean_dec(v_i_3177_);
v___x_3209_ = lean_box(v___x_3183_);
v___x_3210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3210_, 0, v___x_3209_);
lean_ctor_set(v___x_3210_, 1, v_e_3179_);
v___x_3211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3211_, 0, v_val_3178_);
lean_ctor_set(v___x_3211_, 1, v___x_3210_);
v___x_3212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3212_, 0, v___x_3211_);
return v___x_3212_;
}
v___jp_3180_:
{
lean_object* v___x_3181_; lean_object* v___x_3182_; 
v___x_3181_ = lean_string_utf8_next(v_s_3176_, v_i_3177_);
lean_dec(v_i_3177_);
v___x_3182_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3176_, v___x_3181_, v_val_3178_, v_e_3179_);
lean_dec(v_e_3179_);
return v___x_3182_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot___boxed(lean_object* v_s_3213_, lean_object* v_i_3214_, lean_object* v_val_3215_, lean_object* v_e_3216_){
_start:
{
lean_object* v_res_3217_; 
v_res_3217_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(v_s_3213_, v_i_3214_, v_val_3215_, v_e_3216_);
lean_dec_ref(v_s_3213_);
return v_res_3217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(lean_object* v_s_3218_, lean_object* v_i_3219_, lean_object* v_val_3220_){
_start:
{
uint8_t v___x_3225_; 
v___x_3225_ = lean_string_utf8_at_end(v_s_3218_, v_i_3219_);
if (v___x_3225_ == 0)
{
uint32_t v_c_3226_; uint32_t v___x_3242_; uint8_t v___x_3243_; 
v_c_3226_ = lean_string_utf8_get(v_s_3218_, v_i_3219_);
v___x_3242_ = 48;
v___x_3243_ = lean_uint32_dec_le(v___x_3242_, v_c_3226_);
if (v___x_3243_ == 0)
{
goto v___jp_3227_;
}
else
{
uint32_t v___x_3244_; uint8_t v___x_3245_; 
v___x_3244_ = 57;
v___x_3245_ = lean_uint32_dec_le(v_c_3226_, v___x_3244_);
if (v___x_3245_ == 0)
{
goto v___jp_3227_;
}
else
{
lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; 
v___x_3246_ = lean_string_utf8_next(v_s_3218_, v_i_3219_);
lean_dec(v_i_3219_);
v___x_3247_ = lean_unsigned_to_nat(10u);
v___x_3248_ = lean_nat_mul(v___x_3247_, v_val_3220_);
lean_dec(v_val_3220_);
v___x_3249_ = lean_uint32_to_nat(v_c_3226_);
v___x_3250_ = lean_nat_add(v___x_3248_, v___x_3249_);
lean_dec(v___x_3249_);
lean_dec(v___x_3248_);
v___x_3251_ = lean_unsigned_to_nat(48u);
v___x_3252_ = lean_nat_sub(v___x_3250_, v___x_3251_);
lean_dec(v___x_3250_);
v_i_3219_ = v___x_3246_;
v_val_3220_ = v___x_3252_;
goto _start;
}
}
v___jp_3227_:
{
uint32_t v___x_3228_; uint8_t v___x_3229_; 
v___x_3228_ = 95;
v___x_3229_ = lean_uint32_dec_eq(v_c_3226_, v___x_3228_);
if (v___x_3229_ == 0)
{
uint32_t v___x_3230_; uint8_t v___x_3231_; 
v___x_3230_ = 46;
v___x_3231_ = lean_uint32_dec_eq(v_c_3226_, v___x_3230_);
if (v___x_3231_ == 0)
{
uint32_t v___x_3232_; uint8_t v___x_3233_; 
v___x_3232_ = 101;
v___x_3233_ = lean_uint32_dec_eq(v_c_3226_, v___x_3232_);
if (v___x_3233_ == 0)
{
uint32_t v___x_3234_; uint8_t v___x_3235_; 
v___x_3234_ = 69;
v___x_3235_ = lean_uint32_dec_eq(v_c_3226_, v___x_3234_);
if (v___x_3235_ == 0)
{
lean_object* v___x_3236_; 
lean_dec(v_val_3220_);
lean_dec(v_i_3219_);
v___x_3236_ = lean_box(0);
return v___x_3236_;
}
else
{
goto v___jp_3221_;
}
}
else
{
goto v___jp_3221_;
}
}
else
{
lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; 
v___x_3237_ = lean_string_utf8_next(v_s_3218_, v_i_3219_);
lean_dec(v_i_3219_);
v___x_3238_ = lean_unsigned_to_nat(0u);
v___x_3239_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeAfterDot(v_s_3218_, v___x_3237_, v_val_3220_, v___x_3238_);
return v___x_3239_;
}
}
else
{
lean_object* v___x_3240_; 
v___x_3240_ = lean_string_utf8_next(v_s_3218_, v_i_3219_);
lean_dec(v_i_3219_);
v_i_3219_ = v___x_3240_;
goto _start;
}
}
}
else
{
lean_object* v___x_3254_; 
lean_dec(v_val_3220_);
lean_dec(v_i_3219_);
v___x_3254_ = lean_box(0);
return v___x_3254_;
}
v___jp_3221_:
{
lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; 
v___x_3222_ = lean_string_utf8_next(v_s_3218_, v_i_3219_);
lean_dec(v_i_3219_);
v___x_3223_ = lean_unsigned_to_nat(0u);
v___x_3224_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decodeExp(v_s_3218_, v___x_3222_, v_val_3220_, v___x_3223_);
return v___x_3224_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode___boxed(lean_object* v_s_3255_, lean_object* v_i_3256_, lean_object* v_val_3257_){
_start:
{
lean_object* v_res_3258_; 
v_res_3258_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(v_s_3255_, v_i_3256_, v_val_3257_);
lean_dec_ref(v_s_3255_);
return v_res_3258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f(lean_object* v_s_3259_){
_start:
{
lean_object* v_len_3260_; lean_object* v___x_3261_; uint8_t v___x_3262_; 
v_len_3260_ = lean_string_length(v_s_3259_);
v___x_3261_ = lean_unsigned_to_nat(0u);
v___x_3262_ = lean_nat_dec_eq(v_len_3260_, v___x_3261_);
lean_dec(v_len_3260_);
if (v___x_3262_ == 0)
{
uint32_t v_c_3263_; uint32_t v___x_3264_; uint8_t v___x_3265_; 
v_c_3263_ = lean_string_utf8_get(v_s_3259_, v___x_3261_);
v___x_3264_ = 48;
v___x_3265_ = lean_uint32_dec_le(v___x_3264_, v_c_3263_);
if (v___x_3265_ == 0)
{
lean_object* v___x_3266_; 
v___x_3266_ = lean_box(0);
return v___x_3266_;
}
else
{
uint32_t v___x_3267_; uint8_t v___x_3268_; 
v___x_3267_ = 57;
v___x_3268_ = lean_uint32_dec_le(v_c_3263_, v___x_3267_);
if (v___x_3268_ == 0)
{
lean_object* v___x_3269_; 
v___x_3269_ = lean_box(0);
return v___x_3269_;
}
else
{
lean_object* v___x_3270_; 
v___x_3270_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeScientificLitVal_x3f_decode(v_s_3259_, v___x_3261_, v___x_3261_);
return v___x_3270_;
}
}
}
else
{
lean_object* v___x_3271_; 
v___x_3271_ = lean_box(0);
return v___x_3271_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f___boxed(lean_object* v_s_3272_){
_start:
{
lean_object* v_res_3273_; 
v_res_3273_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v_s_3272_);
lean_dec_ref(v_s_3272_);
return v_res_3273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f(lean_object* v_stx_3274_){
_start:
{
lean_object* v___x_3275_; lean_object* v___x_3276_; 
v___x_3275_ = ((lean_object*)(l_Lean_Syntax_mkScientificLit___closed__1));
v___x_3276_ = l_Lean_Syntax_isLit_x3f(v___x_3275_, v_stx_3274_);
if (lean_obj_tag(v___x_3276_) == 0)
{
lean_object* v___x_3277_; 
v___x_3277_ = lean_box(0);
return v___x_3277_;
}
else
{
lean_object* v_val_3278_; lean_object* v___x_3279_; 
v_val_3278_ = lean_ctor_get(v___x_3276_, 0);
lean_inc(v_val_3278_);
lean_dec_ref_known(v___x_3276_, 1);
v___x_3279_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v_val_3278_);
lean_dec(v_val_3278_);
return v___x_3279_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isScientificLit_x3f___boxed(lean_object* v_stx_3280_){
_start:
{
lean_object* v_res_3281_; 
v_res_3281_ = l_Lean_Syntax_isScientificLit_x3f(v_stx_3280_);
lean_dec(v_stx_3280_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isIdOrAtom_x3f(lean_object* v_x_3282_){
_start:
{
switch(lean_obj_tag(v_x_3282_))
{
case 2:
{
lean_object* v_val_3283_; lean_object* v___x_3284_; 
v_val_3283_ = lean_ctor_get(v_x_3282_, 1);
lean_inc_ref(v_val_3283_);
lean_dec_ref_known(v_x_3282_, 2);
v___x_3284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3284_, 0, v_val_3283_);
return v___x_3284_;
}
case 3:
{
lean_object* v_rawVal_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; 
v_rawVal_3285_ = lean_ctor_get(v_x_3282_, 1);
lean_inc_ref(v_rawVal_3285_);
lean_dec_ref_known(v_x_3282_, 4);
v___x_3286_ = lean_substring_tostring(v_rawVal_3285_);
v___x_3287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3287_, 0, v___x_3286_);
return v___x_3287_;
}
default: 
{
lean_object* v___x_3288_; 
lean_dec(v_x_3282_);
v___x_3288_ = lean_box(0);
return v___x_3288_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat(lean_object* v_stx_3289_){
_start:
{
lean_object* v___x_3290_; 
v___x_3290_ = l_Lean_Syntax_isNatLit_x3f(v_stx_3289_);
if (lean_obj_tag(v___x_3290_) == 0)
{
lean_object* v___x_3291_; 
v___x_3291_ = lean_unsigned_to_nat(0u);
return v___x_3291_;
}
else
{
lean_object* v_val_3292_; 
v_val_3292_ = lean_ctor_get(v___x_3290_, 0);
lean_inc(v_val_3292_);
lean_dec_ref_known(v___x_3290_, 1);
return v_val_3292_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_toNat___boxed(lean_object* v_stx_3293_){
_start:
{
lean_object* v_res_3294_; 
v_res_3294_ = l_Lean_Syntax_toNat(v_stx_3293_);
lean_dec(v_stx_3293_);
return v_res_3294_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_3295_; lean_object* v___x_3296_; 
v___x_3295_ = 9;
v___x_3296_ = lean_box_uint32(v___x_3295_);
return v___x_3296_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__2(void){
_start:
{
uint32_t v___x_3297_; lean_object* v___x_3298_; 
v___x_3297_ = 10;
v___x_3298_ = lean_box_uint32(v___x_3297_);
return v___x_3298_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__3(void){
_start:
{
uint32_t v___x_3299_; lean_object* v___x_3300_; 
v___x_3299_ = 13;
v___x_3300_ = lean_box_uint32(v___x_3299_);
return v___x_3300_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__4(void){
_start:
{
uint32_t v___x_3301_; lean_object* v___x_3302_; 
v___x_3301_ = 39;
v___x_3302_ = lean_box_uint32(v___x_3301_);
return v___x_3302_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__5(void){
_start:
{
uint32_t v___x_3303_; lean_object* v___x_3304_; 
v___x_3303_ = 34;
v___x_3304_ = lean_box_uint32(v___x_3303_);
return v___x_3304_;
}
}
static lean_object* _init_l_Lean_Syntax_decodeQuotedChar___boxed__const__6(void){
_start:
{
uint32_t v___x_3305_; lean_object* v___x_3306_; 
v___x_3305_ = 92;
v___x_3306_ = lean_box_uint32(v___x_3305_);
return v___x_3306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar(lean_object* v_s_3307_, lean_object* v_i_3308_){
_start:
{
uint32_t v_c_3309_; lean_object* v_i_3310_; uint32_t v___x_3311_; uint8_t v___x_3312_; 
v_c_3309_ = lean_string_utf8_get(v_s_3307_, v_i_3308_);
v_i_3310_ = lean_string_utf8_next(v_s_3307_, v_i_3308_);
v___x_3311_ = 92;
v___x_3312_ = lean_uint32_dec_eq(v_c_3309_, v___x_3311_);
if (v___x_3312_ == 0)
{
uint32_t v___x_3313_; uint8_t v___x_3314_; 
v___x_3313_ = 34;
v___x_3314_ = lean_uint32_dec_eq(v_c_3309_, v___x_3313_);
if (v___x_3314_ == 0)
{
uint32_t v___x_3315_; uint8_t v___x_3316_; 
v___x_3315_ = 39;
v___x_3316_ = lean_uint32_dec_eq(v_c_3309_, v___x_3315_);
if (v___x_3316_ == 0)
{
uint32_t v___x_3317_; uint8_t v___x_3318_; 
v___x_3317_ = 114;
v___x_3318_ = lean_uint32_dec_eq(v_c_3309_, v___x_3317_);
if (v___x_3318_ == 0)
{
uint32_t v___x_3319_; uint8_t v___x_3320_; 
v___x_3319_ = 110;
v___x_3320_ = lean_uint32_dec_eq(v_c_3309_, v___x_3319_);
if (v___x_3320_ == 0)
{
uint32_t v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = 116;
v___x_3322_ = lean_uint32_dec_eq(v_c_3309_, v___x_3321_);
if (v___x_3322_ == 0)
{
uint32_t v___x_3323_; uint8_t v___x_3324_; 
v___x_3323_ = 120;
v___x_3324_ = lean_uint32_dec_eq(v_c_3309_, v___x_3323_);
if (v___x_3324_ == 0)
{
uint32_t v___x_3325_; uint8_t v___x_3326_; 
v___x_3325_ = 117;
v___x_3326_ = lean_uint32_dec_eq(v_c_3309_, v___x_3325_);
if (v___x_3326_ == 0)
{
lean_object* v___x_3327_; 
lean_dec(v_i_3310_);
v___x_3327_ = lean_box(0);
return v___x_3327_;
}
else
{
lean_object* v___x_3328_; 
v___x_3328_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3307_, v_i_3310_);
lean_dec(v_i_3310_);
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
v___x_3333_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3307_, v_snd_3332_);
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
lean_object* v_val_3335_; lean_object* v_fst_3336_; lean_object* v_snd_3337_; lean_object* v___x_3338_; 
v_val_3335_ = lean_ctor_get(v___x_3333_, 0);
lean_inc(v_val_3335_);
lean_dec_ref_known(v___x_3333_, 1);
v_fst_3336_ = lean_ctor_get(v_val_3335_, 0);
lean_inc(v_fst_3336_);
v_snd_3337_ = lean_ctor_get(v_val_3335_, 1);
lean_inc(v_snd_3337_);
lean_dec(v_val_3335_);
v___x_3338_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3307_, v_snd_3337_);
lean_dec(v_snd_3337_);
if (lean_obj_tag(v___x_3338_) == 0)
{
lean_object* v___x_3339_; 
lean_dec(v_fst_3336_);
lean_dec(v_fst_3331_);
v___x_3339_ = lean_box(0);
return v___x_3339_;
}
else
{
lean_object* v_val_3340_; lean_object* v_fst_3341_; lean_object* v_snd_3342_; lean_object* v___x_3343_; 
v_val_3340_ = lean_ctor_get(v___x_3338_, 0);
lean_inc(v_val_3340_);
lean_dec_ref_known(v___x_3338_, 1);
v_fst_3341_ = lean_ctor_get(v_val_3340_, 0);
lean_inc(v_fst_3341_);
v_snd_3342_ = lean_ctor_get(v_val_3340_, 1);
lean_inc(v_snd_3342_);
lean_dec(v_val_3340_);
v___x_3343_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3307_, v_snd_3342_);
lean_dec(v_snd_3342_);
if (lean_obj_tag(v___x_3343_) == 0)
{
lean_object* v___x_3344_; 
lean_dec(v_fst_3341_);
lean_dec(v_fst_3336_);
lean_dec(v_fst_3331_);
v___x_3344_ = lean_box(0);
return v___x_3344_;
}
else
{
lean_object* v_val_3345_; lean_object* v___x_3347_; uint8_t v_isShared_3348_; uint8_t v_isSharedCheck_3370_; 
v_val_3345_ = lean_ctor_get(v___x_3343_, 0);
v_isSharedCheck_3370_ = !lean_is_exclusive(v___x_3343_);
if (v_isSharedCheck_3370_ == 0)
{
v___x_3347_ = v___x_3343_;
v_isShared_3348_ = v_isSharedCheck_3370_;
goto v_resetjp_3346_;
}
else
{
lean_inc(v_val_3345_);
lean_dec(v___x_3343_);
v___x_3347_ = lean_box(0);
v_isShared_3348_ = v_isSharedCheck_3370_;
goto v_resetjp_3346_;
}
v_resetjp_3346_:
{
lean_object* v_fst_3349_; lean_object* v_snd_3350_; lean_object* v___x_3352_; uint8_t v_isShared_3353_; uint8_t v_isSharedCheck_3369_; 
v_fst_3349_ = lean_ctor_get(v_val_3345_, 0);
v_snd_3350_ = lean_ctor_get(v_val_3345_, 1);
v_isSharedCheck_3369_ = !lean_is_exclusive(v_val_3345_);
if (v_isSharedCheck_3369_ == 0)
{
v___x_3352_ = v_val_3345_;
v_isShared_3353_ = v_isSharedCheck_3369_;
goto v_resetjp_3351_;
}
else
{
lean_inc(v_snd_3350_);
lean_inc(v_fst_3349_);
lean_dec(v_val_3345_);
v___x_3352_ = lean_box(0);
v_isShared_3353_ = v_isSharedCheck_3369_;
goto v_resetjp_3351_;
}
v_resetjp_3351_:
{
lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; uint32_t v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3364_; 
v___x_3354_ = lean_unsigned_to_nat(16u);
v___x_3355_ = lean_nat_mul(v___x_3354_, v_fst_3331_);
lean_dec(v_fst_3331_);
v___x_3356_ = lean_nat_add(v___x_3355_, v_fst_3336_);
lean_dec(v_fst_3336_);
lean_dec(v___x_3355_);
v___x_3357_ = lean_nat_mul(v___x_3354_, v___x_3356_);
lean_dec(v___x_3356_);
v___x_3358_ = lean_nat_add(v___x_3357_, v_fst_3341_);
lean_dec(v_fst_3341_);
lean_dec(v___x_3357_);
v___x_3359_ = lean_nat_mul(v___x_3354_, v___x_3358_);
lean_dec(v___x_3358_);
v___x_3360_ = lean_nat_add(v___x_3359_, v_fst_3349_);
lean_dec(v_fst_3349_);
lean_dec(v___x_3359_);
v___x_3361_ = l_Char_ofNat(v___x_3360_);
lean_dec(v___x_3360_);
v___x_3362_ = lean_box_uint32(v___x_3361_);
if (v_isShared_3353_ == 0)
{
lean_ctor_set(v___x_3352_, 0, v___x_3362_);
v___x_3364_ = v___x_3352_;
goto v_reusejp_3363_;
}
else
{
lean_object* v_reuseFailAlloc_3368_; 
v_reuseFailAlloc_3368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3368_, 0, v___x_3362_);
lean_ctor_set(v_reuseFailAlloc_3368_, 1, v_snd_3350_);
v___x_3364_ = v_reuseFailAlloc_3368_;
goto v_reusejp_3363_;
}
v_reusejp_3363_:
{
lean_object* v___x_3366_; 
if (v_isShared_3348_ == 0)
{
lean_ctor_set(v___x_3347_, 0, v___x_3364_);
v___x_3366_ = v___x_3347_;
goto v_reusejp_3365_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v___x_3364_);
v___x_3366_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3365_;
}
v_reusejp_3365_:
{
return v___x_3366_;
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
lean_object* v___x_3371_; 
v___x_3371_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3307_, v_i_3310_);
lean_dec(v_i_3310_);
if (lean_obj_tag(v___x_3371_) == 0)
{
lean_object* v___x_3372_; 
v___x_3372_ = lean_box(0);
return v___x_3372_;
}
else
{
lean_object* v_val_3373_; lean_object* v_fst_3374_; lean_object* v_snd_3375_; lean_object* v___x_3376_; 
v_val_3373_ = lean_ctor_get(v___x_3371_, 0);
lean_inc(v_val_3373_);
lean_dec_ref_known(v___x_3371_, 1);
v_fst_3374_ = lean_ctor_get(v_val_3373_, 0);
lean_inc(v_fst_3374_);
v_snd_3375_ = lean_ctor_get(v_val_3373_, 1);
lean_inc(v_snd_3375_);
lean_dec(v_val_3373_);
v___x_3376_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexDigit(v_s_3307_, v_snd_3375_);
lean_dec(v_snd_3375_);
if (lean_obj_tag(v___x_3376_) == 0)
{
lean_object* v___x_3377_; 
lean_dec(v_fst_3374_);
v___x_3377_ = lean_box(0);
return v___x_3377_;
}
else
{
lean_object* v_val_3378_; lean_object* v___x_3380_; uint8_t v_isShared_3381_; uint8_t v_isSharedCheck_3399_; 
v_val_3378_ = lean_ctor_get(v___x_3376_, 0);
v_isSharedCheck_3399_ = !lean_is_exclusive(v___x_3376_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3380_ = v___x_3376_;
v_isShared_3381_ = v_isSharedCheck_3399_;
goto v_resetjp_3379_;
}
else
{
lean_inc(v_val_3378_);
lean_dec(v___x_3376_);
v___x_3380_ = lean_box(0);
v_isShared_3381_ = v_isSharedCheck_3399_;
goto v_resetjp_3379_;
}
v_resetjp_3379_:
{
lean_object* v_fst_3382_; lean_object* v_snd_3383_; lean_object* v___x_3385_; uint8_t v_isShared_3386_; uint8_t v_isSharedCheck_3398_; 
v_fst_3382_ = lean_ctor_get(v_val_3378_, 0);
v_snd_3383_ = lean_ctor_get(v_val_3378_, 1);
v_isSharedCheck_3398_ = !lean_is_exclusive(v_val_3378_);
if (v_isSharedCheck_3398_ == 0)
{
v___x_3385_ = v_val_3378_;
v_isShared_3386_ = v_isSharedCheck_3398_;
goto v_resetjp_3384_;
}
else
{
lean_inc(v_snd_3383_);
lean_inc(v_fst_3382_);
lean_dec(v_val_3378_);
v___x_3385_ = lean_box(0);
v_isShared_3386_ = v_isSharedCheck_3398_;
goto v_resetjp_3384_;
}
v_resetjp_3384_:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; uint32_t v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3393_; 
v___x_3387_ = lean_unsigned_to_nat(16u);
v___x_3388_ = lean_nat_mul(v___x_3387_, v_fst_3374_);
lean_dec(v_fst_3374_);
v___x_3389_ = lean_nat_add(v___x_3388_, v_fst_3382_);
lean_dec(v_fst_3382_);
lean_dec(v___x_3388_);
v___x_3390_ = l_Char_ofNat(v___x_3389_);
lean_dec(v___x_3389_);
v___x_3391_ = lean_box_uint32(v___x_3390_);
if (v_isShared_3386_ == 0)
{
lean_ctor_set(v___x_3385_, 0, v___x_3391_);
v___x_3393_ = v___x_3385_;
goto v_reusejp_3392_;
}
else
{
lean_object* v_reuseFailAlloc_3397_; 
v_reuseFailAlloc_3397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3397_, 0, v___x_3391_);
lean_ctor_set(v_reuseFailAlloc_3397_, 1, v_snd_3383_);
v___x_3393_ = v_reuseFailAlloc_3397_;
goto v_reusejp_3392_;
}
v_reusejp_3392_:
{
lean_object* v___x_3395_; 
if (v_isShared_3381_ == 0)
{
lean_ctor_set(v___x_3380_, 0, v___x_3393_);
v___x_3395_ = v___x_3380_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v___x_3393_);
v___x_3395_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3394_;
}
v_reusejp_3394_:
{
return v___x_3395_;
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
lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; 
v___x_3400_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__1;
v___x_3401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3401_, 0, v___x_3400_);
lean_ctor_set(v___x_3401_, 1, v_i_3310_);
v___x_3402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3402_, 0, v___x_3401_);
return v___x_3402_;
}
}
else
{
lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; 
v___x_3403_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__2;
v___x_3404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3404_, 0, v___x_3403_);
lean_ctor_set(v___x_3404_, 1, v_i_3310_);
v___x_3405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3405_, 0, v___x_3404_);
return v___x_3405_;
}
}
else
{
lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3406_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__3;
v___x_3407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3407_, 0, v___x_3406_);
lean_ctor_set(v___x_3407_, 1, v_i_3310_);
v___x_3408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3408_, 0, v___x_3407_);
return v___x_3408_;
}
}
else
{
lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; 
v___x_3409_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__4;
v___x_3410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3410_, 0, v___x_3409_);
lean_ctor_set(v___x_3410_, 1, v_i_3310_);
v___x_3411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3411_, 0, v___x_3410_);
return v___x_3411_;
}
}
else
{
lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; 
v___x_3412_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__5;
v___x_3413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3412_);
lean_ctor_set(v___x_3413_, 1, v_i_3310_);
v___x_3414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3414_, 0, v___x_3413_);
return v___x_3414_;
}
}
else
{
lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; 
v___x_3415_ = l_Lean_Syntax_decodeQuotedChar___boxed__const__6;
v___x_3416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3416_, 0, v___x_3415_);
lean_ctor_set(v___x_3416_, 1, v_i_3310_);
v___x_3417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3417_, 0, v___x_3416_);
return v___x_3417_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeQuotedChar___boxed(lean_object* v_s_3418_, lean_object* v_i_3419_){
_start:
{
lean_object* v_res_3420_; 
v_res_3420_ = l_Lean_Syntax_decodeQuotedChar(v_s_3418_, v_i_3419_);
lean_dec(v_i_3419_);
lean_dec_ref(v_s_3418_);
return v_res_3420_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_decodeStringGap___lam__0(uint32_t v___y_3421_){
_start:
{
uint32_t v___x_3422_; uint8_t v___x_3423_; 
v___x_3422_ = 32;
v___x_3423_ = lean_uint32_dec_eq(v___y_3421_, v___x_3422_);
if (v___x_3423_ == 0)
{
uint32_t v___x_3424_; uint8_t v___x_3425_; 
v___x_3424_ = 9;
v___x_3425_ = lean_uint32_dec_eq(v___y_3421_, v___x_3424_);
if (v___x_3425_ == 0)
{
uint32_t v___x_3426_; uint8_t v___x_3427_; 
v___x_3426_ = 13;
v___x_3427_ = lean_uint32_dec_eq(v___y_3421_, v___x_3426_);
if (v___x_3427_ == 0)
{
uint32_t v___x_3428_; uint8_t v___x_3429_; 
v___x_3428_ = 10;
v___x_3429_ = lean_uint32_dec_eq(v___y_3421_, v___x_3428_);
return v___x_3429_;
}
else
{
return v___x_3427_;
}
}
else
{
return v___x_3425_;
}
}
else
{
return v___x_3423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___lam__0___boxed(lean_object* v___y_3430_){
_start:
{
uint32_t v___y_270__boxed_3431_; uint8_t v_res_3432_; lean_object* v_r_3433_; 
v___y_270__boxed_3431_ = lean_unbox_uint32(v___y_3430_);
lean_dec(v___y_3430_);
v_res_3432_ = l_Lean_Syntax_decodeStringGap___lam__0(v___y_270__boxed_3431_);
v_r_3433_ = lean_box(v_res_3432_);
return v_r_3433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap(lean_object* v_s_3435_, lean_object* v_i_3436_){
_start:
{
lean_object* v___f_3437_; uint32_t v___x_3442_; uint32_t v___x_3443_; uint8_t v___x_3444_; 
v___f_3437_ = ((lean_object*)(l_Lean_Syntax_decodeStringGap___closed__0));
v___x_3442_ = lean_string_utf8_get(v_s_3435_, v_i_3436_);
v___x_3443_ = 32;
v___x_3444_ = lean_uint32_dec_eq(v___x_3442_, v___x_3443_);
if (v___x_3444_ == 0)
{
uint32_t v___x_3445_; uint8_t v___x_3446_; 
v___x_3445_ = 9;
v___x_3446_ = lean_uint32_dec_eq(v___x_3442_, v___x_3445_);
if (v___x_3446_ == 0)
{
uint32_t v___x_3447_; uint8_t v___x_3448_; 
v___x_3447_ = 13;
v___x_3448_ = lean_uint32_dec_eq(v___x_3442_, v___x_3447_);
if (v___x_3448_ == 0)
{
uint32_t v___x_3449_; uint8_t v___x_3450_; 
v___x_3449_ = 10;
v___x_3450_ = lean_uint32_dec_eq(v___x_3442_, v___x_3449_);
if (v___x_3450_ == 0)
{
lean_object* v___x_3451_; 
lean_dec_ref(v_s_3435_);
v___x_3451_ = lean_box(0);
return v___x_3451_;
}
else
{
goto v___jp_3438_;
}
}
else
{
goto v___jp_3438_;
}
}
else
{
goto v___jp_3438_;
}
}
else
{
goto v___jp_3438_;
}
v___jp_3438_:
{
lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; 
v___x_3439_ = lean_string_utf8_next(v_s_3435_, v_i_3436_);
v___x_3440_ = lean_string_nextwhile(v_s_3435_, v___f_3437_, v___x_3439_);
v___x_3441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3441_, 0, v___x_3440_);
return v___x_3441_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStringGap___boxed(lean_object* v_s_3452_, lean_object* v_i_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l_Lean_Syntax_decodeStringGap(v_s_3452_, v_i_3453_);
lean_dec(v_i_3453_);
return v_res_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLitAux(lean_object* v_s_3455_, lean_object* v_i_3456_, lean_object* v_acc_3457_){
_start:
{
uint32_t v_c_3458_; uint32_t v___x_3459_; uint8_t v___x_3460_; 
v_c_3458_ = lean_string_utf8_get(v_s_3455_, v_i_3456_);
v___x_3459_ = 34;
v___x_3460_ = lean_uint32_dec_eq(v_c_3458_, v___x_3459_);
if (v___x_3460_ == 0)
{
lean_object* v_i_3461_; uint8_t v___x_3462_; 
v_i_3461_ = lean_string_utf8_next(v_s_3455_, v_i_3456_);
lean_dec(v_i_3456_);
v___x_3462_ = lean_string_utf8_at_end(v_s_3455_, v_i_3461_);
if (v___x_3462_ == 0)
{
uint32_t v___x_3463_; uint8_t v___x_3464_; 
v___x_3463_ = 92;
v___x_3464_ = lean_uint32_dec_eq(v_c_3458_, v___x_3463_);
if (v___x_3464_ == 0)
{
lean_object* v___x_3465_; 
v___x_3465_ = lean_string_push(v_acc_3457_, v_c_3458_);
v_i_3456_ = v_i_3461_;
v_acc_3457_ = v___x_3465_;
goto _start;
}
else
{
lean_object* v___x_3467_; 
v___x_3467_ = l_Lean_Syntax_decodeQuotedChar(v_s_3455_, v_i_3461_);
if (lean_obj_tag(v___x_3467_) == 0)
{
lean_object* v___x_3468_; 
lean_inc_ref(v_s_3455_);
v___x_3468_ = l_Lean_Syntax_decodeStringGap(v_s_3455_, v_i_3461_);
lean_dec(v_i_3461_);
if (lean_obj_tag(v___x_3468_) == 0)
{
lean_object* v___x_3469_; 
lean_dec_ref(v_acc_3457_);
lean_dec_ref(v_s_3455_);
v___x_3469_ = lean_box(0);
return v___x_3469_;
}
else
{
lean_object* v_val_3470_; 
v_val_3470_ = lean_ctor_get(v___x_3468_, 0);
lean_inc(v_val_3470_);
lean_dec_ref_known(v___x_3468_, 1);
v_i_3456_ = v_val_3470_;
goto _start;
}
}
else
{
lean_object* v_val_3472_; lean_object* v_fst_3473_; lean_object* v_snd_3474_; uint32_t v___x_3475_; lean_object* v___x_3476_; 
lean_dec(v_i_3461_);
v_val_3472_ = lean_ctor_get(v___x_3467_, 0);
lean_inc(v_val_3472_);
lean_dec_ref_known(v___x_3467_, 1);
v_fst_3473_ = lean_ctor_get(v_val_3472_, 0);
lean_inc(v_fst_3473_);
v_snd_3474_ = lean_ctor_get(v_val_3472_, 1);
lean_inc(v_snd_3474_);
lean_dec(v_val_3472_);
v___x_3475_ = lean_unbox_uint32(v_fst_3473_);
lean_dec(v_fst_3473_);
v___x_3476_ = lean_string_push(v_acc_3457_, v___x_3475_);
v_i_3456_ = v_snd_3474_;
v_acc_3457_ = v___x_3476_;
goto _start;
}
}
}
else
{
lean_object* v___x_3478_; 
lean_dec(v_i_3461_);
lean_dec_ref(v_acc_3457_);
lean_dec_ref(v_s_3455_);
v___x_3478_ = lean_box(0);
return v___x_3478_;
}
}
else
{
lean_object* v___x_3479_; 
lean_dec(v_i_3456_);
lean_dec_ref(v_s_3455_);
v___x_3479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3479_, 0, v_acc_3457_);
return v___x_3479_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux(lean_object* v_s_3480_, lean_object* v_i_3481_, lean_object* v_num_3482_){
_start:
{
uint32_t v_c_3483_; lean_object* v_i_3484_; uint32_t v___x_3485_; uint8_t v___x_3486_; 
v_c_3483_ = lean_string_utf8_get(v_s_3480_, v_i_3481_);
v_i_3484_ = lean_string_utf8_next(v_s_3480_, v_i_3481_);
lean_dec(v_i_3481_);
v___x_3485_ = 35;
v___x_3486_ = lean_uint32_dec_eq(v_c_3483_, v___x_3485_);
if (v___x_3486_ == 0)
{
lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; 
v___x_3487_ = lean_string_utf8_byte_size(v_s_3480_);
v___x_3488_ = lean_unsigned_to_nat(1u);
v___x_3489_ = lean_nat_add(v_num_3482_, v___x_3488_);
lean_dec(v_num_3482_);
v___x_3490_ = lean_nat_sub(v___x_3487_, v___x_3489_);
lean_dec(v___x_3489_);
v___x_3491_ = lean_string_utf8_extract(v_s_3480_, v_i_3484_, v___x_3490_);
lean_dec(v___x_3490_);
lean_dec(v_i_3484_);
return v___x_3491_;
}
else
{
lean_object* v___x_3492_; lean_object* v___x_3493_; 
v___x_3492_ = lean_unsigned_to_nat(1u);
v___x_3493_ = lean_nat_add(v_num_3482_, v___x_3492_);
lean_dec(v_num_3482_);
v_i_3481_ = v_i_3484_;
v_num_3482_ = v___x_3493_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeRawStrLitAux___boxed(lean_object* v_s_3495_, lean_object* v_i_3496_, lean_object* v_num_3497_){
_start:
{
lean_object* v_res_3498_; 
v_res_3498_ = l_Lean_Syntax_decodeRawStrLitAux(v_s_3495_, v_i_3496_, v_num_3497_);
lean_dec_ref(v_s_3495_);
return v_res_3498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeStrLit(lean_object* v_s_3499_){
_start:
{
lean_object* v___x_3500_; uint32_t v___x_3501_; uint32_t v___x_3502_; uint8_t v___x_3503_; 
v___x_3500_ = lean_unsigned_to_nat(0u);
v___x_3501_ = lean_string_utf8_get(v_s_3499_, v___x_3500_);
v___x_3502_ = 114;
v___x_3503_ = lean_uint32_dec_eq(v___x_3501_, v___x_3502_);
if (v___x_3503_ == 0)
{
lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; 
v___x_3504_ = lean_unsigned_to_nat(1u);
v___x_3505_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_3506_ = l_Lean_Syntax_decodeStrLitAux(v_s_3499_, v___x_3504_, v___x_3505_);
return v___x_3506_;
}
else
{
lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; 
v___x_3507_ = lean_unsigned_to_nat(1u);
v___x_3508_ = l_Lean_Syntax_decodeRawStrLitAux(v_s_3499_, v___x_3507_, v___x_3500_);
lean_dec_ref(v_s_3499_);
v___x_3509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3509_, 0, v___x_3508_);
return v___x_3509_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f(lean_object* v_stx_3510_){
_start:
{
lean_object* v___x_3511_; lean_object* v___x_3512_; 
v___x_3511_ = ((lean_object*)(l_Lean_Syntax_mkStrLit___closed__1));
v___x_3512_ = l_Lean_Syntax_isLit_x3f(v___x_3511_, v_stx_3510_);
if (lean_obj_tag(v___x_3512_) == 0)
{
return v___x_3512_;
}
else
{
lean_object* v_val_3513_; lean_object* v___x_3514_; 
v_val_3513_ = lean_ctor_get(v___x_3512_, 0);
lean_inc(v_val_3513_);
lean_dec_ref_known(v___x_3512_, 1);
v___x_3514_ = l_Lean_Syntax_decodeStrLit(v_val_3513_);
return v___x_3514_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isStrLit_x3f___boxed(lean_object* v_stx_3515_){
_start:
{
lean_object* v_res_3516_; 
v_res_3516_ = l_Lean_Syntax_isStrLit_x3f(v_stx_3515_);
lean_dec(v_stx_3515_);
return v_res_3516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit(lean_object* v_s_3517_){
_start:
{
lean_object* v___x_3518_; uint32_t v_c_3519_; uint32_t v___x_3520_; uint8_t v___x_3521_; 
v___x_3518_ = lean_unsigned_to_nat(1u);
v_c_3519_ = lean_string_utf8_get(v_s_3517_, v___x_3518_);
v___x_3520_ = 92;
v___x_3521_ = lean_uint32_dec_eq(v_c_3519_, v___x_3520_);
if (v___x_3521_ == 0)
{
lean_object* v___x_3522_; lean_object* v___x_3523_; 
v___x_3522_ = lean_box_uint32(v_c_3519_);
v___x_3523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3523_, 0, v___x_3522_);
return v___x_3523_;
}
else
{
lean_object* v___x_3524_; lean_object* v___x_3525_; 
v___x_3524_ = lean_unsigned_to_nat(2u);
v___x_3525_ = l_Lean_Syntax_decodeQuotedChar(v_s_3517_, v___x_3524_);
if (lean_obj_tag(v___x_3525_) == 0)
{
lean_object* v___x_3526_; 
v___x_3526_ = lean_box(0);
return v___x_3526_;
}
else
{
lean_object* v_val_3527_; lean_object* v___x_3529_; uint8_t v_isShared_3530_; uint8_t v_isSharedCheck_3535_; 
v_val_3527_ = lean_ctor_get(v___x_3525_, 0);
v_isSharedCheck_3535_ = !lean_is_exclusive(v___x_3525_);
if (v_isSharedCheck_3535_ == 0)
{
v___x_3529_ = v___x_3525_;
v_isShared_3530_ = v_isSharedCheck_3535_;
goto v_resetjp_3528_;
}
else
{
lean_inc(v_val_3527_);
lean_dec(v___x_3525_);
v___x_3529_ = lean_box(0);
v_isShared_3530_ = v_isSharedCheck_3535_;
goto v_resetjp_3528_;
}
v_resetjp_3528_:
{
lean_object* v_fst_3531_; lean_object* v___x_3533_; 
v_fst_3531_ = lean_ctor_get(v_val_3527_, 0);
lean_inc(v_fst_3531_);
lean_dec(v_val_3527_);
if (v_isShared_3530_ == 0)
{
lean_ctor_set(v___x_3529_, 0, v_fst_3531_);
v___x_3533_ = v___x_3529_;
goto v_reusejp_3532_;
}
else
{
lean_object* v_reuseFailAlloc_3534_; 
v_reuseFailAlloc_3534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3534_, 0, v_fst_3531_);
v___x_3533_ = v_reuseFailAlloc_3534_;
goto v_reusejp_3532_;
}
v_reusejp_3532_:
{
return v___x_3533_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeCharLit___boxed(lean_object* v_s_3536_){
_start:
{
lean_object* v_res_3537_; 
v_res_3537_ = l_Lean_Syntax_decodeCharLit(v_s_3536_);
lean_dec_ref(v_s_3536_);
return v_res_3537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f(lean_object* v_stx_3538_){
_start:
{
lean_object* v___x_3539_; lean_object* v___x_3540_; 
v___x_3539_ = ((lean_object*)(l_Lean_Syntax_mkCharLit___closed__1));
v___x_3540_ = l_Lean_Syntax_isLit_x3f(v___x_3539_, v_stx_3538_);
if (lean_obj_tag(v___x_3540_) == 0)
{
lean_object* v___x_3541_; 
v___x_3541_ = lean_box(0);
return v___x_3541_;
}
else
{
lean_object* v_val_3542_; lean_object* v___x_3543_; 
v_val_3542_ = lean_ctor_get(v___x_3540_, 0);
lean_inc(v_val_3542_);
lean_dec_ref_known(v___x_3540_, 1);
v___x_3543_ = l_Lean_Syntax_decodeCharLit(v_val_3542_);
lean_dec(v_val_3542_);
return v___x_3543_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isCharLit_x3f___boxed(lean_object* v_stx_3544_){
_start:
{
lean_object* v_res_3545_; 
v_res_3545_ = l_Lean_Syntax_isCharLit_x3f(v_stx_3544_);
lean_dec(v_stx_3544_);
return v_res_3545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeByteStrLitAux(lean_object* v_s_3546_, lean_object* v_i_3547_, lean_object* v_acc_3548_){
_start:
{
uint32_t v_c_3549_; uint32_t v___x_3550_; uint8_t v___x_3551_; 
v_c_3549_ = lean_string_utf8_get(v_s_3546_, v_i_3547_);
v___x_3550_ = 34;
v___x_3551_ = lean_uint32_dec_eq(v_c_3549_, v___x_3550_);
if (v___x_3551_ == 0)
{
lean_object* v_i_3552_; uint8_t v___x_3553_; 
v_i_3552_ = lean_string_utf8_next(v_s_3546_, v_i_3547_);
lean_dec(v_i_3547_);
v___x_3553_ = lean_string_utf8_at_end(v_s_3546_, v_i_3552_);
if (v___x_3553_ == 0)
{
uint32_t v___x_3554_; uint8_t v___x_3555_; 
v___x_3554_ = 92;
v___x_3555_ = lean_uint32_dec_eq(v_c_3549_, v___x_3554_);
if (v___x_3555_ == 0)
{
lean_object* v___x_3556_; lean_object* v___x_3557_; uint8_t v___x_3558_; 
v___x_3556_ = lean_uint32_to_nat(v_c_3549_);
v___x_3557_ = lean_unsigned_to_nat(128u);
v___x_3558_ = lean_nat_dec_lt(v___x_3556_, v___x_3557_);
if (v___x_3558_ == 0)
{
lean_object* v___x_3559_; 
lean_dec(v___x_3556_);
lean_dec(v_i_3552_);
lean_dec_ref(v_acc_3548_);
lean_dec_ref(v_s_3546_);
v___x_3559_ = lean_box(0);
return v___x_3559_;
}
else
{
uint8_t v___x_3560_; lean_object* v___x_3561_; 
v___x_3560_ = lean_uint8_of_nat(v___x_3556_);
lean_dec(v___x_3556_);
v___x_3561_ = lean_byte_array_push(v_acc_3548_, v___x_3560_);
v_i_3547_ = v_i_3552_;
v_acc_3548_ = v___x_3561_;
goto _start;
}
}
else
{
uint32_t v___x_3563_; uint32_t v___x_3564_; uint8_t v___x_3565_; 
v___x_3563_ = lean_string_utf8_get(v_s_3546_, v_i_3552_);
v___x_3564_ = 117;
v___x_3565_ = lean_uint32_dec_eq(v___x_3563_, v___x_3564_);
if (v___x_3565_ == 0)
{
lean_object* v___x_3566_; 
v___x_3566_ = l_Lean_Syntax_decodeQuotedChar(v_s_3546_, v_i_3552_);
if (lean_obj_tag(v___x_3566_) == 0)
{
lean_object* v___x_3567_; 
lean_inc_ref(v_s_3546_);
v___x_3567_ = l_Lean_Syntax_decodeStringGap(v_s_3546_, v_i_3552_);
lean_dec(v_i_3552_);
if (lean_obj_tag(v___x_3567_) == 0)
{
lean_object* v___x_3568_; 
lean_dec_ref(v_acc_3548_);
lean_dec_ref(v_s_3546_);
v___x_3568_ = lean_box(0);
return v___x_3568_;
}
else
{
lean_object* v_val_3569_; 
v_val_3569_ = lean_ctor_get(v___x_3567_, 0);
lean_inc(v_val_3569_);
lean_dec_ref_known(v___x_3567_, 1);
v_i_3547_ = v_val_3569_;
goto _start;
}
}
else
{
lean_object* v_val_3571_; lean_object* v_fst_3572_; lean_object* v_snd_3573_; uint32_t v___x_3574_; lean_object* v___x_3575_; uint8_t v___x_3576_; lean_object* v___x_3577_; 
lean_dec(v_i_3552_);
v_val_3571_ = lean_ctor_get(v___x_3566_, 0);
lean_inc(v_val_3571_);
lean_dec_ref_known(v___x_3566_, 1);
v_fst_3572_ = lean_ctor_get(v_val_3571_, 0);
lean_inc(v_fst_3572_);
v_snd_3573_ = lean_ctor_get(v_val_3571_, 1);
lean_inc(v_snd_3573_);
lean_dec(v_val_3571_);
v___x_3574_ = lean_unbox_uint32(v_fst_3572_);
lean_dec(v_fst_3572_);
v___x_3575_ = lean_uint32_to_nat(v___x_3574_);
v___x_3576_ = lean_uint8_of_nat(v___x_3575_);
lean_dec(v___x_3575_);
v___x_3577_ = lean_byte_array_push(v_acc_3548_, v___x_3576_);
v_i_3547_ = v_snd_3573_;
v_acc_3548_ = v___x_3577_;
goto _start;
}
}
else
{
lean_object* v___x_3579_; 
lean_dec(v_i_3552_);
lean_dec_ref(v_acc_3548_);
lean_dec_ref(v_s_3546_);
v___x_3579_ = lean_box(0);
return v___x_3579_;
}
}
}
else
{
lean_object* v___x_3580_; 
lean_dec(v_i_3552_);
lean_dec_ref(v_acc_3548_);
lean_dec_ref(v_s_3546_);
v___x_3580_ = lean_box(0);
return v___x_3580_;
}
}
else
{
lean_object* v___x_3581_; 
lean_dec(v_i_3547_);
lean_dec_ref(v_s_3546_);
v___x_3581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3581_, 0, v_acc_3548_);
return v___x_3581_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeByteStrLit(lean_object* v_s_3582_){
_start:
{
lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3583_ = lean_unsigned_to_nat(2u);
v___x_3584_ = l_ByteArray_empty;
v___x_3585_ = l_Lean_Syntax_decodeByteStrLitAux(v_s_3582_, v___x_3583_, v___x_3584_);
return v___x_3585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isByteStrLit_x3f(lean_object* v_stx_3586_){
_start:
{
lean_object* v___x_3587_; lean_object* v___x_3588_; 
v___x_3587_ = ((lean_object*)(l_Lean_byteStrLitKind___closed__1));
v___x_3588_ = l_Lean_Syntax_isLit_x3f(v___x_3587_, v_stx_3586_);
if (lean_obj_tag(v___x_3588_) == 0)
{
lean_object* v___x_3589_; 
v___x_3589_ = lean_box(0);
return v___x_3589_;
}
else
{
lean_object* v_val_3590_; lean_object* v___x_3591_; 
v_val_3590_ = lean_ctor_get(v___x_3588_, 0);
lean_inc(v_val_3590_);
lean_dec_ref_known(v___x_3588_, 1);
v___x_3591_ = l_Lean_Syntax_decodeByteStrLit(v_val_3590_);
return v___x_3591_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isByteStrLit_x3f___boxed(lean_object* v_stx_3592_){
_start:
{
lean_object* v_res_3593_; 
v_res_3593_ = l_Lean_Syntax_isByteStrLit_x3f(v_stx_3592_);
lean_dec(v_stx_3592_);
return v_res_3593_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(uint32_t v___y_3594_){
_start:
{
uint32_t v___x_3616_; uint8_t v___x_3617_; 
v___x_3616_ = 65;
v___x_3617_ = lean_uint32_dec_le(v___x_3616_, v___y_3594_);
if (v___x_3617_ == 0)
{
goto v___jp_3611_;
}
else
{
uint32_t v___x_3618_; uint8_t v___x_3619_; 
v___x_3618_ = 90;
v___x_3619_ = lean_uint32_dec_le(v___y_3594_, v___x_3618_);
if (v___x_3619_ == 0)
{
goto v___jp_3611_;
}
else
{
return v___x_3619_;
}
}
v___jp_3595_:
{
uint32_t v___x_3596_; uint8_t v___x_3597_; 
v___x_3596_ = 95;
v___x_3597_ = lean_uint32_dec_eq(v___y_3594_, v___x_3596_);
if (v___x_3597_ == 0)
{
uint32_t v___x_3598_; uint8_t v___x_3599_; 
v___x_3598_ = 39;
v___x_3599_ = lean_uint32_dec_eq(v___y_3594_, v___x_3598_);
if (v___x_3599_ == 0)
{
uint32_t v___x_3600_; uint8_t v___x_3601_; 
v___x_3600_ = 33;
v___x_3601_ = lean_uint32_dec_eq(v___y_3594_, v___x_3600_);
if (v___x_3601_ == 0)
{
uint32_t v___x_3602_; uint8_t v___x_3603_; 
v___x_3602_ = 63;
v___x_3603_ = lean_uint32_dec_eq(v___y_3594_, v___x_3602_);
if (v___x_3603_ == 0)
{
uint8_t v___x_3604_; 
v___x_3604_ = l_Lean_isLetterLike(v___y_3594_);
if (v___x_3604_ == 0)
{
uint8_t v___x_3605_; 
v___x_3605_ = l_Lean_isSubScriptAlnum(v___y_3594_);
return v___x_3605_;
}
else
{
return v___x_3604_;
}
}
else
{
return v___x_3603_;
}
}
else
{
return v___x_3601_;
}
}
else
{
return v___x_3599_;
}
}
else
{
return v___x_3597_;
}
}
v___jp_3606_:
{
uint32_t v___x_3607_; uint8_t v___x_3608_; 
v___x_3607_ = 48;
v___x_3608_ = lean_uint32_dec_le(v___x_3607_, v___y_3594_);
if (v___x_3608_ == 0)
{
goto v___jp_3595_;
}
else
{
uint32_t v___x_3609_; uint8_t v___x_3610_; 
v___x_3609_ = 57;
v___x_3610_ = lean_uint32_dec_le(v___y_3594_, v___x_3609_);
if (v___x_3610_ == 0)
{
goto v___jp_3595_;
}
else
{
return v___x_3610_;
}
}
}
v___jp_3611_:
{
uint32_t v___x_3612_; uint8_t v___x_3613_; 
v___x_3612_ = 97;
v___x_3613_ = lean_uint32_dec_le(v___x_3612_, v___y_3594_);
if (v___x_3613_ == 0)
{
goto v___jp_3606_;
}
else
{
uint32_t v___x_3614_; uint8_t v___x_3615_; 
v___x_3614_ = 122;
v___x_3615_ = lean_uint32_dec_le(v___y_3594_, v___x_3614_);
if (v___x_3615_ == 0)
{
goto v___jp_3606_;
}
else
{
return v___x_3615_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0___boxed(lean_object* v___y_3620_){
_start:
{
uint32_t v___y_513__boxed_3621_; uint8_t v_res_3622_; lean_object* v_r_3623_; 
v___y_513__boxed_3621_ = lean_unbox_uint32(v___y_3620_);
lean_dec(v___y_3620_);
v_res_3622_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__0(v___y_513__boxed_3621_);
v_r_3623_ = lean_box(v_res_3622_);
return v_r_3623_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(uint32_t v___x_3624_, uint32_t v___x_3625_, uint32_t v___y_3626_){
_start:
{
uint8_t v___x_3627_; 
v___x_3627_ = lean_uint32_dec_le(v___x_3624_, v___y_3626_);
if (v___x_3627_ == 0)
{
return v___x_3627_;
}
else
{
uint8_t v___x_3628_; 
v___x_3628_ = lean_uint32_dec_le(v___y_3626_, v___x_3625_);
return v___x_3628_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed(lean_object* v___x_3629_, lean_object* v___x_3630_, lean_object* v___y_3631_){
_start:
{
uint32_t v___x_566__boxed_3632_; uint32_t v___x_567__boxed_3633_; uint32_t v___y_568__boxed_3634_; uint8_t v_res_3635_; lean_object* v_r_3636_; 
v___x_566__boxed_3632_ = lean_unbox_uint32(v___x_3629_);
lean_dec(v___x_3629_);
v___x_567__boxed_3633_ = lean_unbox_uint32(v___x_3630_);
lean_dec(v___x_3630_);
v___y_568__boxed_3634_ = lean_unbox_uint32(v___y_3631_);
lean_dec(v___y_3631_);
v_res_3635_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1(v___x_566__boxed_3632_, v___x_567__boxed_3633_, v___y_568__boxed_3634_);
v_r_3636_ = lean_box(v_res_3635_);
return v_r_3636_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(uint8_t v___x_3637_, uint8_t v___x_3638_, uint32_t v_x_3639_){
_start:
{
uint32_t v___x_3640_; uint8_t v___x_3641_; 
v___x_3640_ = 187;
v___x_3641_ = lean_uint32_dec_eq(v_x_3639_, v___x_3640_);
if (v___x_3641_ == 0)
{
return v___x_3637_;
}
else
{
return v___x_3638_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed(lean_object* v___x_3642_, lean_object* v___x_3643_, lean_object* v_x_3644_){
_start:
{
uint8_t v___x_579__boxed_3645_; uint8_t v___x_580__boxed_3646_; uint32_t v_x_581__boxed_3647_; uint8_t v_res_3648_; lean_object* v_r_3649_; 
v___x_579__boxed_3645_ = lean_unbox(v___x_3642_);
v___x_580__boxed_3646_ = lean_unbox(v___x_3643_);
v_x_581__boxed_3647_ = lean_unbox_uint32(v_x_3644_);
lean_dec(v_x_3644_);
v_res_3648_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2(v___x_579__boxed_3645_, v___x_580__boxed_3646_, v_x_581__boxed_3647_);
v_r_3649_ = lean_box(v_res_3648_);
return v_r_3649_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_3651_; lean_object* v___x_3652_; 
v___x_3651_ = 48;
v___x_3652_ = lean_box_uint32(v___x_3651_);
return v___x_3652_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2(void){
_start:
{
uint32_t v___x_3653_; lean_object* v___x_3654_; 
v___x_3653_ = 57;
v___x_3654_ = lean_box_uint32(v___x_3653_);
return v___x_3654_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1(void){
_start:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___f_3657_; 
v___x_3655_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1;
v___x_3656_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2;
v___f_3657_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3657_, 0, v___x_3655_);
lean_closure_set(v___f_3657_, 1, v___x_3656_);
return v___f_3657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(lean_object* v_ss_3658_, lean_object* v_acc_3659_){
_start:
{
lean_object* v_ss_3661_; lean_object* v_acc_3662_; uint8_t v___x_3671_; 
lean_inc_ref(v_ss_3658_);
v___x_3671_ = lean_substring_isempty(v_ss_3658_);
if (v___x_3671_ == 0)
{
uint32_t v_curr_3672_; uint32_t v___x_3673_; uint8_t v___x_3674_; 
lean_inc_ref(v_ss_3658_);
v_curr_3672_ = lean_substring_front(v_ss_3658_);
v___x_3673_ = 171;
v___x_3674_ = lean_uint32_dec_eq(v_curr_3672_, v___x_3673_);
if (v___x_3674_ == 0)
{
lean_object* v___f_3675_; uint32_t v___x_3711_; uint8_t v___x_3712_; 
v___f_3675_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__0));
v___x_3711_ = 65;
v___x_3712_ = lean_uint32_dec_le(v___x_3711_, v_curr_3672_);
if (v___x_3712_ == 0)
{
goto v___jp_3706_;
}
else
{
uint32_t v___x_3713_; uint8_t v___x_3714_; 
v___x_3713_ = 90;
v___x_3714_ = lean_uint32_dec_le(v_curr_3672_, v___x_3713_);
if (v___x_3714_ == 0)
{
goto v___jp_3706_;
}
else
{
goto v___jp_3676_;
}
}
v___jp_3676_:
{
lean_object* v_idPart_3677_; lean_object* v_startPos_3678_; lean_object* v_stopPos_3679_; lean_object* v_startPos_3680_; lean_object* v_stopPos_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; 
lean_inc_ref(v_ss_3658_);
v_idPart_3677_ = lean_substring_takewhile(v_ss_3658_, v___f_3675_);
v_startPos_3678_ = lean_ctor_get(v_idPart_3677_, 1);
v_stopPos_3679_ = lean_ctor_get(v_idPart_3677_, 2);
v_startPos_3680_ = lean_ctor_get(v_ss_3658_, 1);
v_stopPos_3681_ = lean_ctor_get(v_ss_3658_, 2);
v___x_3682_ = lean_nat_sub(v_stopPos_3679_, v_startPos_3678_);
v___x_3683_ = lean_nat_sub(v_stopPos_3681_, v_startPos_3680_);
v___x_3684_ = lean_substring_extract(v_ss_3658_, v___x_3682_, v___x_3683_);
v___x_3685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3685_, 0, v_idPart_3677_);
lean_ctor_set(v___x_3685_, 1, v_acc_3659_);
v_ss_3661_ = v___x_3684_;
v_acc_3662_ = v___x_3685_;
goto v___jp_3660_;
}
v___jp_3686_:
{
uint32_t v___x_3687_; uint8_t v___x_3688_; 
v___x_3687_ = 95;
v___x_3688_ = lean_uint32_dec_eq(v_curr_3672_, v___x_3687_);
if (v___x_3688_ == 0)
{
uint8_t v___x_3689_; 
v___x_3689_ = l_Lean_isLetterLike(v_curr_3672_);
if (v___x_3689_ == 0)
{
uint32_t v___x_3690_; uint8_t v___x_3691_; 
v___x_3690_ = 48;
v___x_3691_ = lean_uint32_dec_le(v___x_3690_, v_curr_3672_);
if (v___x_3691_ == 0)
{
lean_object* v___x_3692_; 
lean_dec(v_acc_3659_);
lean_dec_ref(v_ss_3658_);
v___x_3692_ = lean_box(0);
return v___x_3692_;
}
else
{
uint32_t v___x_3693_; uint8_t v___x_3694_; 
v___x_3693_ = 57;
v___x_3694_ = lean_uint32_dec_le(v_curr_3672_, v___x_3693_);
if (v___x_3694_ == 0)
{
lean_object* v___x_3695_; 
lean_dec(v_acc_3659_);
lean_dec_ref(v_ss_3658_);
v___x_3695_ = lean_box(0);
return v___x_3695_;
}
else
{
lean_object* v___f_3696_; lean_object* v_idPart_3697_; lean_object* v_startPos_3698_; lean_object* v_stopPos_3699_; lean_object* v_startPos_3700_; lean_object* v_stopPos_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; 
v___f_3696_ = lean_obj_once(&l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1, &l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1_once, _init_l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1);
lean_inc_ref(v_ss_3658_);
v_idPart_3697_ = lean_substring_takewhile(v_ss_3658_, v___f_3696_);
v_startPos_3698_ = lean_ctor_get(v_idPart_3697_, 1);
v_stopPos_3699_ = lean_ctor_get(v_idPart_3697_, 2);
v_startPos_3700_ = lean_ctor_get(v_ss_3658_, 1);
v_stopPos_3701_ = lean_ctor_get(v_ss_3658_, 2);
v___x_3702_ = lean_nat_sub(v_stopPos_3699_, v_startPos_3698_);
v___x_3703_ = lean_nat_sub(v_stopPos_3701_, v_startPos_3700_);
v___x_3704_ = lean_substring_extract(v_ss_3658_, v___x_3702_, v___x_3703_);
v___x_3705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3705_, 0, v_idPart_3697_);
lean_ctor_set(v___x_3705_, 1, v_acc_3659_);
v_ss_3661_ = v___x_3704_;
v_acc_3662_ = v___x_3705_;
goto v___jp_3660_;
}
}
}
else
{
goto v___jp_3676_;
}
}
else
{
goto v___jp_3676_;
}
}
v___jp_3706_:
{
uint32_t v___x_3707_; uint8_t v___x_3708_; 
v___x_3707_ = 97;
v___x_3708_ = lean_uint32_dec_le(v___x_3707_, v_curr_3672_);
if (v___x_3708_ == 0)
{
goto v___jp_3686_;
}
else
{
uint32_t v___x_3709_; uint8_t v___x_3710_; 
v___x_3709_ = 122;
v___x_3710_ = lean_uint32_dec_le(v_curr_3672_, v___x_3709_);
if (v___x_3710_ == 0)
{
goto v___jp_3686_;
}
else
{
goto v___jp_3676_;
}
}
}
}
else
{
lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___f_3717_; lean_object* v_escapedPart_3718_; lean_object* v_str_3719_; lean_object* v_startPos_3720_; lean_object* v_stopPos_3721_; lean_object* v___x_3723_; uint8_t v_isShared_3724_; uint8_t v_isSharedCheck_3741_; 
v___x_3715_ = lean_box(v___x_3674_);
v___x_3716_ = lean_box(v___x_3671_);
v___f_3717_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___lam__2___boxed), 3, 2);
lean_closure_set(v___f_3717_, 0, v___x_3715_);
lean_closure_set(v___f_3717_, 1, v___x_3716_);
lean_inc_ref(v_ss_3658_);
v_escapedPart_3718_ = lean_substring_takewhile(v_ss_3658_, v___f_3717_);
v_str_3719_ = lean_ctor_get(v_escapedPart_3718_, 0);
v_startPos_3720_ = lean_ctor_get(v_escapedPart_3718_, 1);
v_stopPos_3721_ = lean_ctor_get(v_escapedPart_3718_, 2);
v_isSharedCheck_3741_ = !lean_is_exclusive(v_escapedPart_3718_);
if (v_isSharedCheck_3741_ == 0)
{
v___x_3723_ = v_escapedPart_3718_;
v_isShared_3724_ = v_isSharedCheck_3741_;
goto v_resetjp_3722_;
}
else
{
lean_inc(v_stopPos_3721_);
lean_inc(v_startPos_3720_);
lean_inc(v_str_3719_);
lean_dec(v_escapedPart_3718_);
v___x_3723_ = lean_box(0);
v_isShared_3724_ = v_isSharedCheck_3741_;
goto v_resetjp_3722_;
}
v_resetjp_3722_:
{
lean_object* v_startPos_3725_; lean_object* v_stopPos_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v_escapedPart_3730_; 
v_startPos_3725_ = lean_ctor_get(v_ss_3658_, 1);
v_stopPos_3726_ = lean_ctor_get(v_ss_3658_, 2);
v___x_3727_ = lean_string_utf8_next(v_str_3719_, v_stopPos_3721_);
lean_dec(v_stopPos_3721_);
lean_inc(v_stopPos_3726_);
v___x_3728_ = lean_string_pos_min(v_stopPos_3726_, v___x_3727_);
lean_inc(v___x_3728_);
lean_inc(v_startPos_3720_);
if (v_isShared_3724_ == 0)
{
lean_ctor_set(v___x_3723_, 2, v___x_3728_);
v_escapedPart_3730_ = v___x_3723_;
goto v_reusejp_3729_;
}
else
{
lean_object* v_reuseFailAlloc_3740_; 
v_reuseFailAlloc_3740_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3740_, 0, v_str_3719_);
lean_ctor_set(v_reuseFailAlloc_3740_, 1, v_startPos_3720_);
lean_ctor_set(v_reuseFailAlloc_3740_, 2, v___x_3728_);
v_escapedPart_3730_ = v_reuseFailAlloc_3740_;
goto v_reusejp_3729_;
}
v_reusejp_3729_:
{
lean_object* v___x_3731_; lean_object* v___x_3732_; uint32_t v___x_3733_; uint32_t v___x_3734_; uint8_t v___x_3735_; 
v___x_3731_ = lean_nat_sub(v___x_3728_, v_startPos_3720_);
lean_dec(v_startPos_3720_);
lean_dec(v___x_3728_);
lean_inc(v___x_3731_);
lean_inc_ref_n(v_escapedPart_3730_, 2);
v___x_3732_ = lean_substring_prev(v_escapedPart_3730_, v___x_3731_);
v___x_3733_ = lean_substring_get(v_escapedPart_3730_, v___x_3732_);
v___x_3734_ = 187;
v___x_3735_ = lean_uint32_dec_eq(v___x_3733_, v___x_3734_);
if (v___x_3735_ == 0)
{
lean_object* v___x_3736_; 
lean_dec(v___x_3731_);
lean_dec_ref(v_escapedPart_3730_);
lean_dec(v_acc_3659_);
lean_dec_ref(v_ss_3658_);
v___x_3736_ = lean_box(0);
return v___x_3736_;
}
else
{
lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; 
v___x_3737_ = lean_nat_sub(v_stopPos_3726_, v_startPos_3725_);
v___x_3738_ = lean_substring_extract(v_ss_3658_, v___x_3731_, v___x_3737_);
v___x_3739_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3739_, 0, v_escapedPart_3730_);
lean_ctor_set(v___x_3739_, 1, v_acc_3659_);
v_ss_3661_ = v___x_3738_;
v_acc_3662_ = v___x_3739_;
goto v___jp_3660_;
}
}
}
}
}
else
{
lean_object* v___x_3742_; 
lean_dec(v_acc_3659_);
lean_dec_ref(v_ss_3658_);
v___x_3742_ = lean_box(0);
return v___x_3742_;
}
v___jp_3660_:
{
uint32_t v___x_3663_; uint32_t v___x_3664_; uint8_t v___x_3665_; 
lean_inc_ref(v_ss_3661_);
v___x_3663_ = lean_substring_front(v_ss_3661_);
v___x_3664_ = 46;
v___x_3665_ = lean_uint32_dec_eq(v___x_3663_, v___x_3664_);
if (v___x_3665_ == 0)
{
uint8_t v___x_3666_; 
v___x_3666_ = lean_substring_isempty(v_ss_3661_);
if (v___x_3666_ == 0)
{
lean_object* v___x_3667_; 
lean_dec(v_acc_3662_);
v___x_3667_ = lean_box(0);
return v___x_3667_;
}
else
{
return v_acc_3662_;
}
}
else
{
lean_object* v___x_3668_; lean_object* v___x_3669_; 
v___x_3668_ = lean_unsigned_to_nat(1u);
v___x_3669_ = lean_substring_drop(v_ss_3661_, v___x_3668_);
v_ss_3658_ = v___x_3669_;
v_acc_3659_ = v_acc_3662_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_splitNameLit(lean_object* v_ss_3743_){
_start:
{
lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; 
v___x_3744_ = lean_box(0);
v___x_3745_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(v_ss_3743_, v___x_3744_);
v___x_3746_ = l_List_reverse___redArg(v___x_3745_);
return v___x_3746_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Substring_Raw_toName_spec__0(lean_object* v_msg_3747_){
_start:
{
lean_object* v___x_3748_; lean_object* v___x_3749_; 
v___x_3748_ = lean_box(0);
v___x_3749_ = lean_panic_fn_borrowed(v___x_3748_, v_msg_3747_);
return v___x_3749_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__3(void){
_start:
{
lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; 
v___x_3753_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__2));
v___x_3754_ = lean_unsigned_to_nat(10u);
v___x_3755_ = lean_unsigned_to_nat(1322u);
v___x_3756_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__1));
v___x_3757_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__0));
v___x_3758_ = l_mkPanicMessageWithDecl(v___x_3757_, v___x_3756_, v___x_3755_, v___x_3754_, v___x_3753_);
return v___x_3758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1(lean_object* v_as_3759_, size_t v_i_3760_, size_t v_stop_3761_, lean_object* v_b_3762_){
_start:
{
uint8_t v___x_3763_; 
v___x_3763_ = lean_usize_dec_eq(v_i_3760_, v_stop_3761_);
if (v___x_3763_ == 0)
{
size_t v___x_3764_; size_t v___x_3765_; lean_object* v___x_3766_; lean_object* v_comp_3767_; uint32_t v___x_3768_; uint32_t v___x_3769_; uint8_t v___x_3770_; 
v___x_3764_ = ((size_t)1ULL);
v___x_3765_ = lean_usize_sub(v_i_3760_, v___x_3764_);
v___x_3766_ = lean_array_uget_borrowed(v_as_3759_, v___x_3765_);
lean_inc(v___x_3766_);
v_comp_3767_ = lean_substring_tostring(v___x_3766_);
lean_inc_ref(v_comp_3767_);
v___x_3768_ = lean_string_front(v_comp_3767_);
v___x_3769_ = 171;
v___x_3770_ = lean_uint32_dec_eq(v___x_3768_, v___x_3769_);
if (v___x_3770_ == 0)
{
uint32_t v___x_3771_; uint8_t v___x_3772_; 
v___x_3771_ = 48;
v___x_3772_ = lean_uint32_dec_le(v___x_3771_, v___x_3768_);
if (v___x_3772_ == 0)
{
lean_object* v___x_3773_; 
v___x_3773_ = l_Lean_Name_str___override(v_b_3762_, v_comp_3767_);
v_i_3760_ = v___x_3765_;
v_b_3762_ = v___x_3773_;
goto _start;
}
else
{
uint32_t v___x_3775_; uint8_t v___x_3776_; 
v___x_3775_ = 57;
v___x_3776_ = lean_uint32_dec_le(v___x_3768_, v___x_3775_);
if (v___x_3776_ == 0)
{
lean_object* v___x_3777_; 
v___x_3777_ = l_Lean_Name_str___override(v_b_3762_, v_comp_3767_);
v_i_3760_ = v___x_3765_;
v_b_3762_ = v___x_3777_;
goto _start;
}
else
{
lean_object* v___x_3779_; 
v___x_3779_ = l_Lean_Syntax_decodeNatLitVal_x3f(v_comp_3767_);
if (lean_obj_tag(v___x_3779_) == 0)
{
lean_object* v___x_3780_; lean_object* v___x_3781_; 
lean_dec(v_b_3762_);
v___x_3780_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___closed__3);
v___x_3781_ = l_panic___at___00Substring_Raw_toName_spec__0(v___x_3780_);
v_i_3760_ = v___x_3765_;
v_b_3762_ = v___x_3781_;
goto _start;
}
else
{
lean_object* v_val_3783_; lean_object* v___x_3784_; 
v_val_3783_ = lean_ctor_get(v___x_3779_, 0);
lean_inc(v_val_3783_);
lean_dec_ref_known(v___x_3779_, 1);
v___x_3784_ = l_Lean_Name_num___override(v_b_3762_, v_val_3783_);
v_i_3760_ = v___x_3765_;
v_b_3762_ = v___x_3784_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; 
v___x_3786_ = lean_unsigned_to_nat(1u);
v___x_3787_ = lean_string_drop(v_comp_3767_, v___x_3786_);
v___x_3788_ = lean_string_dropright(v___x_3787_, v___x_3786_);
v___x_3789_ = l_Lean_Name_str___override(v_b_3762_, v___x_3788_);
v_i_3760_ = v___x_3765_;
v_b_3762_ = v___x_3789_;
goto _start;
}
}
else
{
return v_b_3762_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1___boxed(lean_object* v_as_3791_, lean_object* v_i_3792_, lean_object* v_stop_3793_, lean_object* v_b_3794_){
_start:
{
size_t v_i_boxed_3795_; size_t v_stop_boxed_3796_; lean_object* v_res_3797_; 
v_i_boxed_3795_ = lean_unbox_usize(v_i_3792_);
lean_dec(v_i_3792_);
v_stop_boxed_3796_ = lean_unbox_usize(v_stop_3793_);
lean_dec(v_stop_3793_);
v_res_3797_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1(v_as_3791_, v_i_boxed_3795_, v_stop_boxed_3796_, v_b_3794_);
lean_dec_ref(v_as_3791_);
return v_res_3797_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toName(lean_object* v_s_3798_){
_start:
{
lean_object* v___x_3799_; lean_object* v___x_3800_; 
v___x_3799_ = lean_box(0);
v___x_3800_ = l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux(v_s_3798_, v___x_3799_);
if (lean_obj_tag(v___x_3800_) == 0)
{
lean_object* v___x_3801_; 
v___x_3801_ = lean_box(0);
return v___x_3801_;
}
else
{
lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; uint8_t v___x_3806_; 
v___x_3802_ = lean_box(0);
v___x_3803_ = lean_array_mk(v___x_3800_);
v___x_3804_ = lean_array_get_size(v___x_3803_);
v___x_3805_ = lean_unsigned_to_nat(0u);
v___x_3806_ = lean_nat_dec_lt(v___x_3805_, v___x_3804_);
if (v___x_3806_ == 0)
{
lean_dec_ref(v___x_3803_);
return v___x_3802_;
}
else
{
size_t v___x_3807_; size_t v___x_3808_; lean_object* v___x_3809_; 
v___x_3807_ = lean_usize_of_nat(v___x_3804_);
v___x_3808_ = ((size_t)0ULL);
v___x_3809_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Substring_Raw_toName_spec__1(v___x_3803_, v___x_3807_, v___x_3808_, v___x_3802_);
lean_dec_ref(v___x_3803_);
return v___x_3809_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_toName(lean_object* v_s_3810_){
_start:
{
lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; 
v___x_3811_ = lean_unsigned_to_nat(0u);
v___x_3812_ = lean_string_utf8_byte_size(v_s_3810_);
v___x_3813_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3813_, 0, v_s_3810_);
lean_ctor_set(v___x_3813_, 1, v___x_3811_);
lean_ctor_set(v___x_3813_, 2, v___x_3812_);
v___x_3814_ = l_Substring_Raw_toName(v___x_3813_);
return v___x_3814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_decodeNameLit(lean_object* v_s_3815_){
_start:
{
lean_object* v___x_3816_; uint32_t v___x_3817_; uint32_t v___x_3818_; uint8_t v___x_3819_; 
v___x_3816_ = lean_unsigned_to_nat(0u);
v___x_3817_ = lean_string_utf8_get(v_s_3815_, v___x_3816_);
v___x_3818_ = 96;
v___x_3819_ = lean_uint32_dec_eq(v___x_3817_, v___x_3818_);
if (v___x_3819_ == 0)
{
lean_object* v___x_3820_; 
lean_dec_ref(v_s_3815_);
v___x_3820_ = lean_box(0);
return v___x_3820_;
}
else
{
lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; 
v___x_3821_ = lean_string_utf8_byte_size(v_s_3815_);
v___x_3822_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3822_, 0, v_s_3815_);
lean_ctor_set(v___x_3822_, 1, v___x_3816_);
lean_ctor_set(v___x_3822_, 2, v___x_3821_);
v___x_3823_ = lean_unsigned_to_nat(1u);
v___x_3824_ = lean_substring_drop(v___x_3822_, v___x_3823_);
v___x_3825_ = l_Substring_Raw_toName(v___x_3824_);
if (lean_obj_tag(v___x_3825_) == 0)
{
lean_object* v___x_3826_; 
v___x_3826_ = lean_box(0);
return v___x_3826_;
}
else
{
lean_object* v___x_3827_; 
v___x_3827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3827_, 0, v___x_3825_);
return v___x_3827_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f(lean_object* v_stx_3828_){
_start:
{
lean_object* v___x_3829_; lean_object* v___x_3830_; 
v___x_3829_ = ((lean_object*)(l_Lean_Syntax_mkNameLit___closed__1));
v___x_3830_ = l_Lean_Syntax_isLit_x3f(v___x_3829_, v_stx_3828_);
if (lean_obj_tag(v___x_3830_) == 0)
{
lean_object* v___x_3831_; 
v___x_3831_ = lean_box(0);
return v___x_3831_;
}
else
{
lean_object* v_val_3832_; lean_object* v___x_3833_; 
v_val_3832_ = lean_ctor_get(v___x_3830_, 0);
lean_inc(v_val_3832_);
lean_dec_ref_known(v___x_3830_, 1);
v___x_3833_ = l_Lean_Syntax_decodeNameLit(v_val_3832_);
return v___x_3833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNameLit_x3f___boxed(lean_object* v_stx_3834_){
_start:
{
lean_object* v_res_3835_; 
v_res_3835_ = l_Lean_Syntax_isNameLit_x3f(v_stx_3834_);
lean_dec(v_stx_3834_);
return v_res_3835_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasArgs(lean_object* v_x_3836_){
_start:
{
if (lean_obj_tag(v_x_3836_) == 1)
{
lean_object* v_args_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; uint8_t v___x_3840_; 
v_args_3837_ = lean_ctor_get(v_x_3836_, 2);
v___x_3838_ = lean_unsigned_to_nat(0u);
v___x_3839_ = lean_array_get_size(v_args_3837_);
v___x_3840_ = lean_nat_dec_lt(v___x_3838_, v___x_3839_);
return v___x_3840_;
}
else
{
uint8_t v___x_3841_; 
v___x_3841_ = 0;
return v___x_3841_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasArgs___boxed(lean_object* v_x_3842_){
_start:
{
uint8_t v_res_3843_; lean_object* v_r_3844_; 
v_res_3843_ = l_Lean_Syntax_hasArgs(v_x_3842_);
lean_dec(v_x_3842_);
v_r_3844_ = lean_box(v_res_3843_);
return v_r_3844_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAtom(lean_object* v_x_3845_){
_start:
{
if (lean_obj_tag(v_x_3845_) == 2)
{
uint8_t v___x_3846_; 
v___x_3846_ = 1;
return v___x_3846_;
}
else
{
uint8_t v___x_3847_; 
v___x_3847_ = 0;
return v___x_3847_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAtom___boxed(lean_object* v_x_3848_){
_start:
{
uint8_t v_res_3849_; lean_object* v_r_3850_; 
v_res_3849_ = l_Lean_Syntax_isAtom(v_x_3848_);
lean_dec(v_x_3848_);
v_r_3850_ = lean_box(v_res_3849_);
return v_r_3850_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isToken(lean_object* v_token_3851_, lean_object* v_x_3852_){
_start:
{
if (lean_obj_tag(v_x_3852_) == 2)
{
lean_object* v_val_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; uint8_t v___x_3856_; 
v_val_3853_ = lean_ctor_get(v_x_3852_, 1);
lean_inc_ref(v_val_3853_);
lean_dec_ref_known(v_x_3852_, 2);
v___x_3854_ = lean_string_trim(v_val_3853_);
v___x_3855_ = lean_string_trim(v_token_3851_);
v___x_3856_ = lean_string_dec_eq(v___x_3854_, v___x_3855_);
lean_dec_ref(v___x_3855_);
lean_dec_ref(v___x_3854_);
return v___x_3856_;
}
else
{
uint8_t v___x_3857_; 
lean_dec(v_x_3852_);
lean_dec_ref(v_token_3851_);
v___x_3857_ = 0;
return v___x_3857_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isToken___boxed(lean_object* v_token_3858_, lean_object* v_x_3859_){
_start:
{
uint8_t v_res_3860_; lean_object* v_r_3861_; 
v_res_3860_ = l_Lean_Syntax_isToken(v_token_3858_, v_x_3859_);
v_r_3861_ = lean_box(v_res_3860_);
return v_r_3861_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isNone(lean_object* v_stx_3862_){
_start:
{
switch(lean_obj_tag(v_stx_3862_))
{
case 0:
{
uint8_t v___x_3863_; 
v___x_3863_ = 1;
return v___x_3863_;
}
case 1:
{
lean_object* v_kind_3864_; lean_object* v_args_3865_; lean_object* v___x_3866_; uint8_t v___x_3867_; 
v_kind_3864_ = lean_ctor_get(v_stx_3862_, 1);
v_args_3865_ = lean_ctor_get(v_stx_3862_, 2);
v___x_3866_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_3867_ = lean_name_eq(v_kind_3864_, v___x_3866_);
if (v___x_3867_ == 0)
{
return v___x_3867_;
}
else
{
lean_object* v___x_3868_; lean_object* v___x_3869_; uint8_t v___x_3870_; 
v___x_3868_ = lean_array_get_size(v_args_3865_);
v___x_3869_ = lean_unsigned_to_nat(0u);
v___x_3870_ = lean_nat_dec_eq(v___x_3868_, v___x_3869_);
return v___x_3870_;
}
}
default: 
{
uint8_t v___x_3871_; 
v___x_3871_ = 0;
return v___x_3871_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isNone___boxed(lean_object* v_stx_3872_){
_start:
{
uint8_t v_res_3873_; lean_object* v_r_3874_; 
v_res_3873_ = l_Lean_Syntax_isNone(v_stx_3872_);
lean_dec(v_stx_3872_);
v_r_3874_ = lean_box(v_res_3873_);
return v_r_3874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f(lean_object* v_stx_3875_){
_start:
{
lean_object* v___x_3876_; 
v___x_3876_ = l_Lean_Syntax_getOptional_x3f(v_stx_3875_);
if (lean_obj_tag(v___x_3876_) == 0)
{
lean_object* v___x_3877_; 
v___x_3877_ = lean_box(0);
return v___x_3877_;
}
else
{
lean_object* v_val_3878_; lean_object* v___x_3880_; uint8_t v_isShared_3881_; uint8_t v_isSharedCheck_3886_; 
v_val_3878_ = lean_ctor_get(v___x_3876_, 0);
v_isSharedCheck_3886_ = !lean_is_exclusive(v___x_3876_);
if (v_isSharedCheck_3886_ == 0)
{
v___x_3880_ = v___x_3876_;
v_isShared_3881_ = v_isSharedCheck_3886_;
goto v_resetjp_3879_;
}
else
{
lean_inc(v_val_3878_);
lean_dec(v___x_3876_);
v___x_3880_ = lean_box(0);
v_isShared_3881_ = v_isSharedCheck_3886_;
goto v_resetjp_3879_;
}
v_resetjp_3879_:
{
lean_object* v___x_3882_; lean_object* v___x_3884_; 
v___x_3882_ = l_Lean_Syntax_getId(v_val_3878_);
lean_dec(v_val_3878_);
if (v_isShared_3881_ == 0)
{
lean_ctor_set(v___x_3880_, 0, v___x_3882_);
v___x_3884_ = v___x_3880_;
goto v_reusejp_3883_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v___x_3882_);
v___x_3884_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3883_;
}
v_reusejp_3883_:
{
return v___x_3884_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getOptionalIdent_x3f___boxed(lean_object* v_stx_3887_){
_start:
{
lean_object* v_res_3888_; 
v_res_3888_ = l_Lean_Syntax_getOptionalIdent_x3f(v_stx_3887_);
lean_dec(v_stx_3887_);
return v_res_3888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_findAux(lean_object* v_p_3889_, lean_object* v_x_3890_){
_start:
{
if (lean_obj_tag(v_x_3890_) == 1)
{
lean_object* v_args_3891_; lean_object* v___x_3892_; uint8_t v___x_3893_; 
v_args_3891_ = lean_ctor_get(v_x_3890_, 2);
lean_inc_ref(v_p_3889_);
lean_inc_ref(v_x_3890_);
v___x_3892_ = lean_apply_1(v_p_3889_, v_x_3890_);
v___x_3893_ = lean_unbox(v___x_3892_);
if (v___x_3893_ == 0)
{
lean_object* v___x_3894_; lean_object* v___x_3895_; size_t v_sz_3896_; size_t v___x_3897_; lean_object* v___x_3898_; lean_object* v_fst_3899_; 
lean_inc_ref(v_args_3891_);
lean_dec_ref_known(v_x_3890_, 3);
v___x_3894_ = lean_box(0);
v___x_3895_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v_sz_3896_ = lean_array_size(v_args_3891_);
v___x_3897_ = ((size_t)0ULL);
v___x_3898_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(v_p_3889_, v_args_3891_, v_sz_3896_, v___x_3897_, v___x_3895_);
lean_dec_ref(v_args_3891_);
v_fst_3899_ = lean_ctor_get(v___x_3898_, 0);
lean_inc(v_fst_3899_);
lean_dec_ref(v___x_3898_);
if (lean_obj_tag(v_fst_3899_) == 0)
{
return v___x_3894_;
}
else
{
lean_object* v_val_3900_; 
v_val_3900_ = lean_ctor_get(v_fst_3899_, 0);
lean_inc(v_val_3900_);
lean_dec_ref_known(v_fst_3899_, 1);
return v_val_3900_;
}
}
else
{
lean_object* v___x_3901_; 
lean_dec_ref(v_p_3889_);
v___x_3901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3901_, 0, v_x_3890_);
return v___x_3901_;
}
}
else
{
lean_object* v___x_3902_; uint8_t v___x_3903_; 
lean_inc(v_x_3890_);
v___x_3902_ = lean_apply_1(v_p_3889_, v_x_3890_);
v___x_3903_ = lean_unbox(v___x_3902_);
if (v___x_3903_ == 0)
{
lean_object* v___x_3904_; 
lean_dec(v_x_3890_);
v___x_3904_ = lean_box(0);
return v___x_3904_;
}
else
{
lean_object* v___x_3905_; 
v___x_3905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3905_, 0, v_x_3890_);
return v___x_3905_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(lean_object* v_p_3906_, lean_object* v_as_3907_, size_t v_sz_3908_, size_t v_i_3909_, lean_object* v_b_3910_){
_start:
{
uint8_t v___x_3911_; 
v___x_3911_ = lean_usize_dec_lt(v_i_3909_, v_sz_3908_);
if (v___x_3911_ == 0)
{
lean_dec_ref(v_p_3906_);
lean_inc_ref(v_b_3910_);
return v_b_3910_;
}
else
{
lean_object* v___x_3912_; lean_object* v_a_3913_; lean_object* v___x_3914_; 
v___x_3912_ = lean_box(0);
v_a_3913_ = lean_array_uget_borrowed(v_as_3907_, v_i_3909_);
lean_inc(v_a_3913_);
lean_inc_ref(v_p_3906_);
v___x_3914_ = l_Lean_Syntax_findAux(v_p_3906_, v_a_3913_);
if (lean_obj_tag(v___x_3914_) == 0)
{
lean_object* v___x_3915_; size_t v___x_3916_; size_t v___x_3917_; 
v___x_3915_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_getHead_x3f_spec__0___closed__0));
v___x_3916_ = ((size_t)1ULL);
v___x_3917_ = lean_usize_add(v_i_3909_, v___x_3916_);
v_i_3909_ = v___x_3917_;
v_b_3910_ = v___x_3915_;
goto _start;
}
else
{
lean_object* v___x_3919_; lean_object* v___x_3920_; 
lean_dec_ref(v_p_3906_);
v___x_3919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3919_, 0, v___x_3914_);
v___x_3920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3920_, 0, v___x_3919_);
lean_ctor_set(v___x_3920_, 1, v___x_3912_);
return v___x_3920_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0___boxed(lean_object* v_p_3921_, lean_object* v_as_3922_, lean_object* v_sz_3923_, lean_object* v_i_3924_, lean_object* v_b_3925_){
_start:
{
size_t v_sz_boxed_3926_; size_t v_i_boxed_3927_; lean_object* v_res_3928_; 
v_sz_boxed_3926_ = lean_unbox_usize(v_sz_3923_);
lean_dec(v_sz_3923_);
v_i_boxed_3927_ = lean_unbox_usize(v_i_3924_);
lean_dec(v_i_3924_);
v_res_3928_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_findAux_spec__0(v_p_3921_, v_as_3922_, v_sz_boxed_3926_, v_i_boxed_3927_, v_b_3925_);
lean_dec_ref(v_b_3925_);
lean_dec_ref(v_as_3922_);
return v_res_3928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_find_x3f(lean_object* v_stx_3929_, lean_object* v_p_3930_){
_start:
{
lean_object* v___x_3931_; 
v___x_3931_ = l_Lean_Syntax_findAux(v_p_3930_, v_stx_3929_);
return v___x_3931_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat(lean_object* v_s_3932_){
_start:
{
lean_object* v___x_3933_; 
v___x_3933_ = l_Lean_Syntax_isNatLit_x3f(v_s_3932_);
if (lean_obj_tag(v___x_3933_) == 0)
{
lean_object* v___x_3934_; 
v___x_3934_ = lean_unsigned_to_nat(0u);
return v___x_3934_;
}
else
{
lean_object* v_val_3935_; 
v_val_3935_ = lean_ctor_get(v___x_3933_, 0);
lean_inc(v_val_3935_);
lean_dec_ref_known(v___x_3933_, 1);
return v_val_3935_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getNat___boxed(lean_object* v_s_3936_){
_start:
{
lean_object* v_res_3937_; 
v_res_3937_ = l_Lean_TSyntax_getNat(v_s_3936_);
lean_dec(v_s_3936_);
return v_res_3937_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(lean_object* v_stx_3941_){
_start:
{
lean_object* v___x_3942_; lean_object* v___x_3943_; 
v___x_3942_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1));
v___x_3943_ = l_Lean_Syntax_isLit_x3f(v___x_3942_, v_stx_3941_);
if (lean_obj_tag(v___x_3943_) == 0)
{
lean_object* v___x_3944_; 
v___x_3944_ = lean_box(0);
return v___x_3944_;
}
else
{
lean_object* v_val_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; 
v_val_3945_ = lean_ctor_get(v___x_3943_, 0);
lean_inc(v_val_3945_);
lean_dec_ref_known(v___x_3943_, 1);
v___x_3946_ = lean_unsigned_to_nat(0u);
v___x_3947_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeHexLitAux(v_val_3945_, v___x_3946_, v___x_3946_);
lean_dec(v_val_3945_);
return v___x_3947_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___boxed(lean_object* v_stx_3948_){
_start:
{
lean_object* v_res_3949_; 
v_res_3949_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(v_stx_3948_);
lean_dec(v_stx_3948_);
return v_res_3949_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal(lean_object* v_s_3950_){
_start:
{
lean_object* v___x_3951_; 
v___x_3951_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f(v_s_3950_);
if (lean_obj_tag(v___x_3951_) == 0)
{
lean_object* v___x_3952_; 
v___x_3952_ = lean_unsigned_to_nat(0u);
return v___x_3952_;
}
else
{
lean_object* v_val_3953_; 
v_val_3953_ = lean_ctor_get(v___x_3951_, 0);
lean_inc(v_val_3953_);
lean_dec_ref_known(v___x_3951_, 1);
return v_val_3953_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumVal___boxed(lean_object* v_s_3954_){
_start:
{
lean_object* v_res_3955_; 
v_res_3955_ = l_Lean_TSyntax_getHexNumVal(v_s_3954_);
lean_dec(v_s_3954_);
return v_res_3955_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(lean_object* v_s_3956_, lean_object* v_p_3957_, lean_object* v_n_3958_){
_start:
{
uint8_t v___x_3959_; 
v___x_3959_ = lean_string_utf8_at_end(v_s_3956_, v_p_3957_);
if (v___x_3959_ == 0)
{
lean_object* v___x_3960_; uint32_t v___x_3961_; uint32_t v___x_3962_; uint8_t v___x_3963_; 
v___x_3960_ = lean_string_utf8_next(v_s_3956_, v_p_3957_);
v___x_3961_ = lean_string_utf8_get(v_s_3956_, v_p_3957_);
lean_dec(v_p_3957_);
v___x_3962_ = 95;
v___x_3963_ = lean_uint32_dec_eq(v___x_3961_, v___x_3962_);
if (v___x_3963_ == 0)
{
lean_object* v___x_3964_; lean_object* v___x_3965_; 
v___x_3964_ = lean_unsigned_to_nat(1u);
v___x_3965_ = lean_nat_add(v_n_3958_, v___x_3964_);
lean_dec(v_n_3958_);
v_p_3957_ = v___x_3960_;
v_n_3958_ = v___x_3965_;
goto _start;
}
else
{
v_p_3957_ = v___x_3960_;
goto _start;
}
}
else
{
lean_dec(v_p_3957_);
return v_n_3958_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go___boxed(lean_object* v_s_3968_, lean_object* v_p_3969_, lean_object* v_n_3970_){
_start:
{
lean_object* v_res_3971_; 
v_res_3971_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(v_s_3968_, v_p_3969_, v_n_3970_);
lean_dec_ref(v_s_3968_);
return v_res_3971_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize(lean_object* v_s_3972_){
_start:
{
lean_object* v___x_3973_; lean_object* v___x_3974_; 
v___x_3973_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_TSyntax_isHexNum_x3f___closed__1));
v___x_3974_ = l_Lean_Syntax_isLit_x3f(v___x_3973_, v_s_3972_);
if (lean_obj_tag(v___x_3974_) == 0)
{
lean_object* v___x_3975_; 
v___x_3975_ = lean_unsigned_to_nat(0u);
return v___x_3975_;
}
else
{
lean_object* v_val_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; 
v_val_3976_ = lean_ctor_get(v___x_3974_, 0);
lean_inc(v_val_3976_);
lean_dec_ref_known(v___x_3974_, 1);
v___x_3977_ = lean_unsigned_to_nat(0u);
v___x_3978_ = l___private_Init_Meta_Defs_0__Lean_TSyntax_getHexNumSize_go(v_val_3976_, v___x_3977_, v___x_3977_);
lean_dec(v_val_3976_);
return v___x_3978_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHexNumSize___boxed(lean_object* v_s_3979_){
_start:
{
lean_object* v_res_3980_; 
v_res_3980_ = l_Lean_TSyntax_getHexNumSize(v_s_3979_);
lean_dec(v_s_3979_);
return v_res_3980_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId(lean_object* v_s_3981_){
_start:
{
lean_object* v___x_3982_; 
v___x_3982_ = l_Lean_Syntax_getId(v_s_3981_);
return v___x_3982_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getId___boxed(lean_object* v_s_3983_){
_start:
{
lean_object* v_res_3984_; 
v_res_3984_ = l_Lean_TSyntax_getId(v_s_3983_);
lean_dec(v_s_3983_);
return v_res_3984_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific(lean_object* v_s_3992_){
_start:
{
lean_object* v___x_3993_; 
v___x_3993_ = l_Lean_Syntax_isScientificLit_x3f(v_s_3992_);
if (lean_obj_tag(v___x_3993_) == 0)
{
lean_object* v___x_3994_; 
v___x_3994_ = ((lean_object*)(l_Lean_TSyntax_getScientific___closed__1));
return v___x_3994_;
}
else
{
lean_object* v_val_3995_; 
v_val_3995_ = lean_ctor_get(v___x_3993_, 0);
lean_inc(v_val_3995_);
lean_dec_ref_known(v___x_3993_, 1);
return v_val_3995_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getScientific___boxed(lean_object* v_s_3996_){
_start:
{
lean_object* v_res_3997_; 
v_res_3997_ = l_Lean_TSyntax_getScientific(v_s_3996_);
lean_dec(v_s_3996_);
return v_res_3997_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString(lean_object* v_s_3998_){
_start:
{
lean_object* v___x_3999_; 
v___x_3999_ = l_Lean_Syntax_isStrLit_x3f(v_s_3998_);
if (lean_obj_tag(v___x_3999_) == 0)
{
lean_object* v___x_4000_; 
v___x_4000_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_4000_;
}
else
{
lean_object* v_val_4001_; 
v_val_4001_ = lean_ctor_get(v___x_3999_, 0);
lean_inc(v_val_4001_);
lean_dec_ref_known(v___x_3999_, 1);
return v_val_4001_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getString___boxed(lean_object* v_s_4002_){
_start:
{
lean_object* v_res_4003_; 
v_res_4003_ = l_Lean_TSyntax_getString(v_s_4002_);
lean_dec(v_s_4002_);
return v_res_4003_;
}
}
LEAN_EXPORT uint32_t l_Lean_TSyntax_getChar(lean_object* v_s_4004_){
_start:
{
lean_object* v___x_4005_; 
v___x_4005_ = l_Lean_Syntax_isCharLit_x3f(v_s_4004_);
if (lean_obj_tag(v___x_4005_) == 0)
{
uint32_t v___x_4006_; 
v___x_4006_ = 65;
return v___x_4006_;
}
else
{
lean_object* v_val_4007_; uint32_t v___x_4008_; 
v_val_4007_ = lean_ctor_get(v___x_4005_, 0);
lean_inc(v_val_4007_);
lean_dec_ref_known(v___x_4005_, 1);
v___x_4008_ = lean_unbox_uint32(v_val_4007_);
lean_dec(v_val_4007_);
return v___x_4008_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getChar___boxed(lean_object* v_s_4009_){
_start:
{
uint32_t v_res_4010_; lean_object* v_r_4011_; 
v_res_4010_ = l_Lean_TSyntax_getChar(v_s_4009_);
lean_dec(v_s_4009_);
v_r_4011_ = lean_box_uint32(v_res_4010_);
return v_r_4011_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getByteArray(lean_object* v_s_4012_){
_start:
{
lean_object* v___x_4013_; 
v___x_4013_ = l_Lean_Syntax_isByteStrLit_x3f(v_s_4012_);
if (lean_obj_tag(v___x_4013_) == 0)
{
lean_object* v___x_4014_; 
v___x_4014_ = l_ByteArray_empty;
return v___x_4014_;
}
else
{
lean_object* v_val_4015_; 
v_val_4015_ = lean_ctor_get(v___x_4013_, 0);
lean_inc(v_val_4015_);
lean_dec_ref_known(v___x_4013_, 1);
return v_val_4015_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getByteArray___boxed(lean_object* v_s_4016_){
_start:
{
lean_object* v_res_4017_; 
v_res_4017_ = l_Lean_TSyntax_getByteArray(v_s_4016_);
lean_dec(v_s_4016_);
return v_res_4017_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName(lean_object* v_s_4018_){
_start:
{
lean_object* v___x_4019_; 
v___x_4019_ = l_Lean_Syntax_isNameLit_x3f(v_s_4018_);
if (lean_obj_tag(v___x_4019_) == 0)
{
lean_object* v___x_4020_; 
v___x_4020_ = lean_box(0);
return v___x_4020_;
}
else
{
lean_object* v_val_4021_; 
v_val_4021_ = lean_ctor_get(v___x_4019_, 0);
lean_inc(v_val_4021_);
lean_dec_ref_known(v___x_4019_, 1);
return v_val_4021_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getName___boxed(lean_object* v_s_4022_){
_start:
{
lean_object* v_res_4023_; 
v_res_4023_ = l_Lean_TSyntax_getName(v_s_4022_);
lean_dec(v_s_4022_);
return v_res_4023_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo(lean_object* v_s_4024_){
_start:
{
lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; 
v___x_4025_ = lean_unsigned_to_nat(0u);
v___x_4026_ = l_Lean_Syntax_getArg(v_s_4024_, v___x_4025_);
v___x_4027_ = l_Lean_Syntax_getId(v___x_4026_);
lean_dec(v___x_4026_);
return v___x_4027_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getHygieneInfo___boxed(lean_object* v_s_4028_){
_start:
{
lean_object* v_res_4029_; 
v_res_4029_ = l_Lean_TSyntax_getHygieneInfo(v_s_4028_);
lean_dec(v_s_4028_);
return v_res_4029_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(lean_object* v_sep_4030_, lean_object* v_a_4031_){
_start:
{
lean_object* v___x_4032_; 
v___x_4032_ = l_Lean_Syntax_SepArray_ofElems(v_sep_4030_, v_a_4031_);
return v___x_4032_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed(lean_object* v_sep_4033_, lean_object* v_a_4034_){
_start:
{
lean_object* v_res_4035_; 
v_res_4035_ = l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0(v_sep_4033_, v_a_4034_);
lean_dec_ref(v_a_4034_);
return v_res_4035_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg(lean_object* v_sep_4036_){
_start:
{
lean_object* v___f_4037_; 
v___f_4037_ = lean_alloc_closure((void*)(l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4037_, 0, v_sep_4036_);
return v___f_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(lean_object* v_k_4038_, lean_object* v_sep_4039_){
_start:
{
lean_object* v___f_4040_; 
v___f_4040_ = lean_alloc_closure((void*)(l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4040_, 0, v_sep_4039_);
return v___f_4040_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray___boxed(lean_object* v_k_4041_, lean_object* v_sep_4042_){
_start:
{
lean_object* v_res_4043_; 
v_res_4043_ = l_Lean_TSyntax_Compat_instCoeTailArraySyntaxTSepArray(v_k_4041_, v_sep_4042_);
lean_dec(v_k_4041_);
return v_res_4043_;
}
}
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent(lean_object* v_s_4044_, lean_object* v_val_4045_, uint8_t v_canonical_4046_){
_start:
{
lean_object* v___x_4047_; lean_object* v_src_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v_imported_4051_; lean_object* v_ctx_4052_; lean_object* v_scopes_4053_; lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4069_; 
v___x_4047_ = lean_unsigned_to_nat(0u);
v_src_4048_ = l_Lean_Syntax_getArg(v_s_4044_, v___x_4047_);
v___x_4049_ = l_Lean_Syntax_getId(v_src_4048_);
v___x_4050_ = l_Lean_extractMacroScopes(v___x_4049_);
v_imported_4051_ = lean_ctor_get(v___x_4050_, 1);
v_ctx_4052_ = lean_ctor_get(v___x_4050_, 2);
v_scopes_4053_ = lean_ctor_get(v___x_4050_, 3);
v_isSharedCheck_4069_ = !lean_is_exclusive(v___x_4050_);
if (v_isSharedCheck_4069_ == 0)
{
lean_object* v_unused_4070_; 
v_unused_4070_ = lean_ctor_get(v___x_4050_, 0);
lean_dec(v_unused_4070_);
v___x_4055_ = v___x_4050_;
v_isShared_4056_ = v_isSharedCheck_4069_;
goto v_resetjp_4054_;
}
else
{
lean_inc(v_scopes_4053_);
lean_inc(v_ctx_4052_);
lean_inc(v_imported_4051_);
lean_dec(v___x_4050_);
v___x_4055_ = lean_box(0);
v_isShared_4056_ = v_isSharedCheck_4069_;
goto v_resetjp_4054_;
}
v_resetjp_4054_:
{
lean_object* v___x_4057_; lean_object* v___x_4059_; 
v___x_4057_ = l_Lean_Name_eraseMacroScopes(v_val_4045_);
if (v_isShared_4056_ == 0)
{
lean_ctor_set(v___x_4055_, 0, v___x_4057_);
v___x_4059_ = v___x_4055_;
goto v_reusejp_4058_;
}
else
{
lean_object* v_reuseFailAlloc_4068_; 
v_reuseFailAlloc_4068_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4068_, 0, v___x_4057_);
lean_ctor_set(v_reuseFailAlloc_4068_, 1, v_imported_4051_);
lean_ctor_set(v_reuseFailAlloc_4068_, 2, v_ctx_4052_);
lean_ctor_set(v_reuseFailAlloc_4068_, 3, v_scopes_4053_);
v___x_4059_ = v_reuseFailAlloc_4068_;
goto v_reusejp_4058_;
}
v_reusejp_4058_:
{
lean_object* v_id_4060_; lean_object* v___x_4061_; uint8_t v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; 
v_id_4060_ = l_Lean_MacroScopesView_review(v___x_4059_);
v___x_4061_ = l_Lean_SourceInfo_fromRef(v_src_4048_, v_canonical_4046_);
lean_dec(v_src_4048_);
v___x_4062_ = 1;
v___x_4063_ = l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithToken___at___00__private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toString_spec__0(v_val_4045_, v___x_4062_);
v___x_4064_ = lean_string_utf8_byte_size(v___x_4063_);
v___x_4065_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4065_, 0, v___x_4063_);
lean_ctor_set(v___x_4065_, 1, v___x_4047_);
lean_ctor_set(v___x_4065_, 2, v___x_4064_);
v___x_4066_ = lean_box(0);
v___x_4067_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4061_);
lean_ctor_set(v___x_4067_, 1, v___x_4065_);
lean_ctor_set(v___x_4067_, 2, v_id_4060_);
lean_ctor_set(v___x_4067_, 3, v___x_4066_);
return v___x_4067_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_HygieneInfo_mkIdent___boxed(lean_object* v_s_4071_, lean_object* v_val_4072_, lean_object* v_canonical_4073_){
_start:
{
uint8_t v_canonical_boxed_4074_; lean_object* v_res_4075_; 
v_canonical_boxed_4074_ = lean_unbox(v_canonical_4073_);
v_res_4075_ = l_Lean_HygieneInfo_mkIdent(v_s_4071_, v_val_4072_, v_canonical_boxed_4074_);
lean_dec(v_s_4071_);
return v_res_4075_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0(lean_object* v_inst_4076_, lean_object* v_inst_4077_, lean_object* v_a_4078_){
_start:
{
lean_object* v___x_4079_; lean_object* v___x_4080_; 
v___x_4079_ = lean_apply_1(v_inst_4076_, v_a_4078_);
v___x_4080_ = lean_apply_1(v_inst_4077_, v___x_4079_);
return v___x_4080_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg(lean_object* v_inst_4081_, lean_object* v_inst_4082_){
_start:
{
lean_object* v___f_4083_; 
v___f_4083_ = lean_alloc_closure((void*)(l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4083_, 0, v_inst_4081_);
lean_closure_set(v___f_4083_, 1, v_inst_4082_);
return v___f_4083_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(lean_object* v_00_u03b1_4084_, lean_object* v_k_4085_, lean_object* v_k_x27_4086_, lean_object* v_inst_4087_, lean_object* v_inst_4088_){
_start:
{
lean_object* v___f_4089_; 
v___f_4089_ = lean_alloc_closure((void*)(l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4089_, 0, v_inst_4087_);
lean_closure_set(v___f_4089_, 1, v_inst_4088_);
return v___f_4089_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil___boxed(lean_object* v_00_u03b1_4090_, lean_object* v_k_4091_, lean_object* v_k_x27_4092_, lean_object* v_inst_4093_, lean_object* v_inst_4094_){
_start:
{
lean_object* v_res_4095_; 
v_res_4095_ = l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil(v_00_u03b1_4090_, v_k_4091_, v_k_x27_4092_, v_inst_4093_, v_inst_4094_);
lean_dec(v_k_x27_4092_);
lean_dec(v_k_4091_);
return v_res_4095_;
}
}
static lean_object* _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4103_ = ((lean_object*)(l_Lean_instQuoteBoolMkStr1___lam__0___closed__2));
v___x_4104_ = l_Lean_mkCIdent(v___x_4103_);
return v___x_4104_;
}
}
static lean_object* _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__6(void){
_start:
{
lean_object* v___x_4109_; lean_object* v___x_4110_; 
v___x_4109_ = ((lean_object*)(l_Lean_instQuoteBoolMkStr1___lam__0___closed__5));
v___x_4110_ = l_Lean_mkCIdent(v___x_4109_);
return v___x_4110_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0(uint8_t v_x_4111_){
_start:
{
if (v_x_4111_ == 0)
{
lean_object* v___x_4112_; 
v___x_4112_ = lean_obj_once(&l_Lean_instQuoteBoolMkStr1___lam__0___closed__3, &l_Lean_instQuoteBoolMkStr1___lam__0___closed__3_once, _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__3);
return v___x_4112_;
}
else
{
lean_object* v___x_4113_; 
v___x_4113_ = lean_obj_once(&l_Lean_instQuoteBoolMkStr1___lam__0___closed__6, &l_Lean_instQuoteBoolMkStr1___lam__0___closed__6_once, _init_l_Lean_instQuoteBoolMkStr1___lam__0___closed__6);
return v___x_4113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteBoolMkStr1___lam__0___boxed(lean_object* v_x_4114_){
_start:
{
uint8_t v_x_85__boxed_4115_; lean_object* v_res_4116_; 
v_x_85__boxed_4115_ = lean_unbox(v_x_4114_);
v_res_4116_ = l_Lean_instQuoteBoolMkStr1___lam__0(v_x_85__boxed_4115_);
return v_res_4116_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0(uint32_t v_val_4119_){
_start:
{
lean_object* v___x_4120_; lean_object* v___x_4121_; 
v___x_4120_ = lean_box(2);
v___x_4121_ = l_Lean_Syntax_mkCharLit(v_val_4119_, v___x_4120_);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteCharCharLitKind___lam__0___boxed(lean_object* v_val_4122_){
_start:
{
uint32_t v_val_boxed_4123_; lean_object* v_res_4124_; 
v_val_boxed_4123_ = lean_unbox_uint32(v_val_4122_);
lean_dec(v_val_4122_);
v_res_4124_ = l_Lean_instQuoteCharCharLitKind___lam__0(v_val_boxed_4123_);
return v_res_4124_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteStringStrLitKind___lam__0(lean_object* v_val_4127_){
_start:
{
lean_object* v___x_4128_; lean_object* v___x_4129_; 
v___x_4128_ = lean_box(2);
v___x_4129_ = l_Lean_Syntax_mkStrLit(v_val_4127_, v___x_4128_);
return v___x_4129_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0(lean_object* v_n_4132_){
_start:
{
lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; 
v___x_4133_ = l_Nat_reprFast(v_n_4132_);
v___x_4134_ = lean_box(2);
v___x_4135_ = l_Lean_Syntax_mkNumLit(v___x_4133_, v___x_4134_);
return v___x_4135_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNatNumLitKind___lam__0___boxed(lean_object* v_n_4136_){
_start:
{
lean_object* v_res_4137_; 
v_res_4137_ = l_Lean_instQuoteNatNumLitKind___lam__0(v_n_4136_);
lean_dec(v_n_4136_);
return v_res_4137_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteRawMkStr1___lam__0(lean_object* v_s_4145_){
_start:
{
lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; 
v___x_4146_ = ((lean_object*)(l_Lean_instQuoteRawMkStr1___lam__0___closed__2));
v___x_4147_ = lean_substring_tostring(v_s_4145_);
v___x_4148_ = lean_box(2);
v___x_4149_ = l_Lean_Syntax_mkStrLit(v___x_4147_, v___x_4148_);
v___x_4150_ = lean_unsigned_to_nat(1u);
v___x_4151_ = lean_mk_empty_array_with_capacity(v___x_4150_);
v___x_4152_ = lean_array_push(v___x_4151_, v___x_4149_);
v___x_4153_ = l_Lean_Syntax_mkCApp(v___x_4146_, v___x_4152_);
return v___x_4153_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_object* v_acc_4156_, lean_object* v_x_4157_){
_start:
{
switch(lean_obj_tag(v_x_4157_))
{
case 0:
{
uint8_t v___x_4158_; 
v___x_4158_ = l_List_isEmpty___redArg(v_acc_4156_);
if (v___x_4158_ == 0)
{
lean_object* v___x_4159_; 
v___x_4159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4159_, 0, v_acc_4156_);
return v___x_4159_;
}
else
{
lean_object* v___x_4160_; 
lean_dec(v_acc_4156_);
v___x_4160_ = lean_box(0);
return v___x_4160_;
}
}
case 1:
{
lean_object* v_pre_4161_; lean_object* v_str_4162_; lean_object* v_val_4164_; lean_object* v___x_4167_; lean_object* v___x_4168_; uint8_t v___x_4169_; 
v_pre_4161_ = lean_ctor_get(v_x_4157_, 0);
lean_inc(v_pre_4161_);
v_str_4162_ = lean_ctor_get(v_x_4157_, 1);
lean_inc_ref(v_str_4162_);
lean_dec_ref_known(v_x_4157_, 2);
v___x_4167_ = lean_unsigned_to_nat(0u);
v___x_4168_ = lean_string_utf8_byte_size(v_str_4162_);
v___x_4169_ = lean_nat_dec_lt(v___x_4167_, v___x_4168_);
if (v___x_4169_ == 0)
{
lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; 
v___x_4170_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_4171_ = lean_string_append(v___x_4170_, v_str_4162_);
lean_dec_ref(v_str_4162_);
v___x_4172_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_4173_ = lean_string_append(v___x_4171_, v___x_4172_);
v_val_4164_ = v___x_4173_;
goto v___jp_4163_;
}
else
{
lean_object* v___f_4174_; lean_object* v___f_4182_; uint32_t v___y_4189_; uint32_t v___y_4194_; uint8_t v_c_4208_; uint8_t v___x_4217_; uint8_t v___x_4218_; 
v___f_4174_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__0));
v___f_4182_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_Internal_Meta_toStringWithSep_maybeEscape___closed__1));
v_c_4208_ = lean_string_get_byte_fast(v_str_4162_, v___x_4167_);
v___x_4217_ = 97;
v___x_4218_ = lean_uint8_dec_le(v___x_4217_, v_c_4208_);
if (v___x_4218_ == 0)
{
goto v___jp_4212_;
}
else
{
uint8_t v___x_4219_; uint8_t v___x_4220_; 
v___x_4219_ = 122;
v___x_4220_ = lean_uint8_dec_le(v_c_4208_, v___x_4219_);
if (v___x_4220_ == 0)
{
goto v___jp_4212_;
}
else
{
goto v___jp_4205_;
}
}
v___jp_4175_:
{
uint8_t v___x_4176_; 
lean_inc_ref(v_str_4162_);
v___x_4176_ = lean_string_any(v_str_4162_, v___f_4174_);
if (v___x_4176_ == 0)
{
lean_object* v___x_4177_; lean_object* v___x_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; 
v___x_4177_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__0));
v___x_4178_ = lean_string_append(v___x_4177_, v_str_4162_);
lean_dec_ref(v_str_4162_);
v___x_4179_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_Name_escape___closed__1));
v___x_4180_ = lean_string_append(v___x_4178_, v___x_4179_);
v_val_4164_ = v___x_4180_;
goto v___jp_4163_;
}
else
{
lean_object* v___x_4181_; 
lean_dec_ref(v_str_4162_);
lean_dec(v_pre_4161_);
lean_dec(v_acc_4156_);
v___x_4181_ = lean_box(0);
return v___x_4181_;
}
}
v___jp_4183_:
{
lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; uint8_t v___x_4187_; 
lean_inc_ref(v_str_4162_);
v___x_4184_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4184_, 0, v_str_4162_);
lean_ctor_set(v___x_4184_, 1, v___x_4167_);
lean_ctor_set(v___x_4184_, 2, v___x_4168_);
v___x_4185_ = lean_unsigned_to_nat(1u);
v___x_4186_ = lean_substring_drop(v___x_4184_, v___x_4185_);
v___x_4187_ = lean_substring_all(v___x_4186_, v___f_4182_);
if (v___x_4187_ == 0)
{
goto v___jp_4175_;
}
else
{
v_val_4164_ = v_str_4162_;
goto v___jp_4163_;
}
}
v___jp_4188_:
{
uint32_t v___x_4190_; uint8_t v___x_4191_; 
v___x_4190_ = 95;
v___x_4191_ = lean_uint32_dec_eq(v___y_4189_, v___x_4190_);
if (v___x_4191_ == 0)
{
uint8_t v___x_4192_; 
v___x_4192_ = l_Lean_isLetterLike(v___y_4189_);
if (v___x_4192_ == 0)
{
goto v___jp_4175_;
}
else
{
goto v___jp_4183_;
}
}
else
{
goto v___jp_4183_;
}
}
v___jp_4193_:
{
uint32_t v___x_4195_; uint8_t v___x_4196_; 
v___x_4195_ = 97;
v___x_4196_ = lean_uint32_dec_le(v___x_4195_, v___y_4194_);
if (v___x_4196_ == 0)
{
v___y_4189_ = v___y_4194_;
goto v___jp_4188_;
}
else
{
uint32_t v___x_4197_; uint8_t v___x_4198_; 
v___x_4197_ = 122;
v___x_4198_ = lean_uint32_dec_le(v___y_4194_, v___x_4197_);
if (v___x_4198_ == 0)
{
v___y_4189_ = v___y_4194_;
goto v___jp_4188_;
}
else
{
goto v___jp_4183_;
}
}
}
v___jp_4199_:
{
uint32_t v___x_4200_; uint32_t v___x_4201_; uint8_t v___x_4202_; 
v___x_4200_ = lean_string_utf8_get(v_str_4162_, v___x_4167_);
v___x_4201_ = 65;
v___x_4202_ = lean_uint32_dec_le(v___x_4201_, v___x_4200_);
if (v___x_4202_ == 0)
{
v___y_4194_ = v___x_4200_;
goto v___jp_4193_;
}
else
{
uint32_t v___x_4203_; uint8_t v___x_4204_; 
v___x_4203_ = 90;
v___x_4204_ = lean_uint32_dec_le(v___x_4200_, v___x_4203_);
if (v___x_4204_ == 0)
{
v___y_4194_ = v___x_4200_;
goto v___jp_4193_;
}
else
{
goto v___jp_4183_;
}
}
}
v___jp_4205_:
{
lean_object* v___x_4206_; uint8_t v___x_4207_; 
v___x_4206_ = lean_unsigned_to_nat(1u);
v___x_4207_ = l___private_Init_Meta_Defs_0__Lean_Name_needsNoEscapeAsciiRest(v_str_4162_, v___x_4206_);
if (v___x_4207_ == 0)
{
goto v___jp_4199_;
}
else
{
v_val_4164_ = v_str_4162_;
goto v___jp_4163_;
}
}
v___jp_4209_:
{
uint8_t v___x_4210_; uint8_t v___x_4211_; 
v___x_4210_ = 95;
v___x_4211_ = lean_uint8_dec_eq(v_c_4208_, v___x_4210_);
if (v___x_4211_ == 0)
{
goto v___jp_4199_;
}
else
{
goto v___jp_4205_;
}
}
v___jp_4212_:
{
uint8_t v___x_4213_; uint8_t v___x_4214_; 
v___x_4213_ = 65;
v___x_4214_ = lean_uint8_dec_le(v___x_4213_, v_c_4208_);
if (v___x_4214_ == 0)
{
goto v___jp_4209_;
}
else
{
uint8_t v___x_4215_; uint8_t v___x_4216_; 
v___x_4215_ = 90;
v___x_4216_ = lean_uint8_dec_le(v_c_4208_, v___x_4215_);
if (v___x_4216_ == 0)
{
goto v___jp_4209_;
}
else
{
goto v___jp_4205_;
}
}
}
}
v___jp_4163_:
{
lean_object* v___x_4165_; 
v___x_4165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4165_, 0, v_val_4164_);
lean_ctor_set(v___x_4165_, 1, v_acc_4156_);
v_acc_4156_ = v___x_4165_;
v_x_4157_ = v_pre_4161_;
goto _start;
}
}
default: 
{
lean_object* v___x_4221_; 
lean_dec_ref_known(v_x_4157_, 2);
lean_dec(v_acc_4156_);
v___x_4221_ = lean_box(0);
return v___x_4221_;
}
}
}
}
static lean_object* _init_l_Lean_quoteNameMk___closed__3(void){
_start:
{
lean_object* v___x_4228_; lean_object* v___x_4229_; 
v___x_4228_ = ((lean_object*)(l_Lean_quoteNameMk___closed__2));
v___x_4229_ = l_Lean_mkCIdent(v___x_4228_);
return v___x_4229_;
}
}
LEAN_EXPORT lean_object* l_Lean_quoteNameMk(lean_object* v_x_4240_){
_start:
{
switch(lean_obj_tag(v_x_4240_))
{
case 0:
{
lean_object* v___x_4241_; 
v___x_4241_ = lean_obj_once(&l_Lean_quoteNameMk___closed__3, &l_Lean_quoteNameMk___closed__3_once, _init_l_Lean_quoteNameMk___closed__3);
return v___x_4241_;
}
case 1:
{
lean_object* v_pre_4242_; lean_object* v_str_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; 
v_pre_4242_ = lean_ctor_get(v_x_4240_, 0);
lean_inc(v_pre_4242_);
v_str_4243_ = lean_ctor_get(v_x_4240_, 1);
lean_inc_ref(v_str_4243_);
lean_dec_ref_known(v_x_4240_, 2);
v___x_4244_ = ((lean_object*)(l_Lean_quoteNameMk___closed__5));
v___x_4245_ = l_Lean_quoteNameMk(v_pre_4242_);
v___x_4246_ = lean_box(2);
v___x_4247_ = l_Lean_Syntax_mkStrLit(v_str_4243_, v___x_4246_);
v___x_4248_ = lean_unsigned_to_nat(2u);
v___x_4249_ = lean_mk_empty_array_with_capacity(v___x_4248_);
v___x_4250_ = lean_array_push(v___x_4249_, v___x_4245_);
v___x_4251_ = lean_array_push(v___x_4250_, v___x_4247_);
v___x_4252_ = l_Lean_Syntax_mkCApp(v___x_4244_, v___x_4251_);
return v___x_4252_;
}
default: 
{
lean_object* v_pre_4253_; lean_object* v_i_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; 
v_pre_4253_ = lean_ctor_get(v_x_4240_, 0);
lean_inc(v_pre_4253_);
v_i_4254_ = lean_ctor_get(v_x_4240_, 1);
lean_inc(v_i_4254_);
lean_dec_ref_known(v_x_4240_, 2);
v___x_4255_ = ((lean_object*)(l_Lean_quoteNameMk___closed__7));
v___x_4256_ = l_Lean_quoteNameMk(v_pre_4253_);
v___x_4257_ = l_Nat_reprFast(v_i_4254_);
lean_dec(v_i_4254_);
v___x_4258_ = lean_box(2);
v___x_4259_ = l_Lean_Syntax_mkNumLit(v___x_4257_, v___x_4258_);
v___x_4260_ = lean_unsigned_to_nat(2u);
v___x_4261_ = lean_mk_empty_array_with_capacity(v___x_4260_);
v___x_4262_ = lean_array_push(v___x_4261_, v___x_4256_);
v___x_4263_ = lean_array_push(v___x_4262_, v___x_4259_);
v___x_4264_ = l_Lean_Syntax_mkCApp(v___x_4255_, v___x_4263_);
return v___x_4264_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___private__1(lean_object* v_n_4271_){
_start:
{
lean_object* v___x_4272_; lean_object* v___x_4273_; 
v___x_4272_ = lean_box(0);
lean_inc(v_n_4271_);
v___x_4273_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_4272_, v_n_4271_);
if (lean_obj_tag(v___x_4273_) == 0)
{
lean_object* v___x_4274_; 
v___x_4274_ = l_Lean_quoteNameMk(v_n_4271_);
return v___x_4274_;
}
else
{
lean_object* v_val_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; 
lean_dec(v_n_4271_);
v_val_4275_ = lean_ctor_get(v___x_4273_, 0);
lean_inc(v_val_4275_);
lean_dec_ref_known(v___x_4273_, 1);
v___x_4276_ = ((lean_object*)(l_Lean_instQuoteNameMkStr1___private__1___closed__1));
v___x_4277_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__2));
v___x_4278_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_4279_ = lean_string_intercalate(v___x_4278_, v_val_4275_);
v___x_4280_ = lean_string_append(v___x_4277_, v___x_4279_);
lean_dec_ref(v___x_4279_);
v___x_4281_ = lean_box(2);
v___x_4282_ = l_Lean_Syntax_mkNameLit(v___x_4280_, v___x_4281_);
v___x_4283_ = lean_unsigned_to_nat(1u);
v___x_4284_ = lean_mk_empty_array_with_capacity(v___x_4283_);
v___x_4285_ = lean_array_push(v___x_4284_, v___x_4282_);
v___x_4286_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4286_, 0, v___x_4281_);
lean_ctor_set(v___x_4286_, 1, v___x_4276_);
lean_ctor_set(v___x_4286_, 2, v___x_4285_);
return v___x_4286_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteNameMkStr1___lam__0(lean_object* v_n_4287_){
_start:
{
lean_object* v___x_4288_; lean_object* v___x_4289_; 
v___x_4288_ = lean_box(0);
lean_inc(v_n_4287_);
v___x_4289_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_4288_, v_n_4287_);
if (lean_obj_tag(v___x_4289_) == 0)
{
lean_object* v___x_4290_; 
v___x_4290_ = l_Lean_quoteNameMk(v_n_4287_);
return v___x_4290_;
}
else
{
lean_object* v_val_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; 
lean_dec(v_n_4287_);
v_val_4291_ = lean_ctor_get(v___x_4289_, 0);
lean_inc(v_val_4291_);
lean_dec_ref_known(v___x_4289_, 1);
v___x_4292_ = ((lean_object*)(l_Lean_instQuoteNameMkStr1___private__1___closed__1));
v___x_4293_ = ((lean_object*)(l_Lean_Name_reprPrec___closed__2));
v___x_4294_ = ((lean_object*)(l_Lean_versionStringCore___closed__1));
v___x_4295_ = lean_string_intercalate(v___x_4294_, v_val_4291_);
v___x_4296_ = lean_string_append(v___x_4293_, v___x_4295_);
lean_dec_ref(v___x_4295_);
v___x_4297_ = lean_box(2);
v___x_4298_ = l_Lean_Syntax_mkNameLit(v___x_4296_, v___x_4297_);
v___x_4299_ = lean_unsigned_to_nat(1u);
v___x_4300_ = lean_mk_empty_array_with_capacity(v___x_4299_);
v___x_4301_ = lean_array_push(v___x_4300_, v___x_4298_);
v___x_4302_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4297_);
lean_ctor_set(v___x_4302_, 1, v___x_4292_);
lean_ctor_set(v___x_4302_, 2, v___x_4301_);
return v___x_4302_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg___lam__0(lean_object* v_inst_4310_, lean_object* v_inst_4311_, lean_object* v_x_4312_){
_start:
{
lean_object* v_fst_4313_; lean_object* v_snd_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; 
v_fst_4313_ = lean_ctor_get(v_x_4312_, 0);
lean_inc(v_fst_4313_);
v_snd_4314_ = lean_ctor_get(v_x_4312_, 1);
lean_inc(v_snd_4314_);
lean_dec_ref(v_x_4312_);
v___x_4315_ = ((lean_object*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0___closed__2));
v___x_4316_ = lean_apply_1(v_inst_4310_, v_fst_4313_);
v___x_4317_ = lean_apply_1(v_inst_4311_, v_snd_4314_);
v___x_4318_ = lean_unsigned_to_nat(2u);
v___x_4319_ = lean_mk_empty_array_with_capacity(v___x_4318_);
v___x_4320_ = lean_array_push(v___x_4319_, v___x_4316_);
v___x_4321_ = lean_array_push(v___x_4320_, v___x_4317_);
v___x_4322_ = l_Lean_Syntax_mkCApp(v___x_4315_, v___x_4321_);
return v___x_4322_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1___redArg(lean_object* v_inst_4323_, lean_object* v_inst_4324_){
_start:
{
lean_object* v___f_4325_; 
v___f_4325_ = lean_alloc_closure((void*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4325_, 0, v_inst_4323_);
lean_closure_set(v___f_4325_, 1, v_inst_4324_);
return v___f_4325_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteProdMkStr1(lean_object* v_00_u03b1_4326_, lean_object* v_00_u03b2_4327_, lean_object* v_inst_4328_, lean_object* v_inst_4329_){
_start:
{
lean_object* v___f_4330_; 
v___f_4330_ = lean_alloc_closure((void*)(l_Lean_instQuoteProdMkStr1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4330_, 0, v_inst_4328_);
lean_closure_set(v___f_4330_, 1, v_inst_4329_);
return v___f_4330_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3(void){
_start:
{
lean_object* v___x_4336_; lean_object* v___x_4337_; 
v___x_4336_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__2));
v___x_4337_ = l_Lean_mkCIdent(v___x_4336_);
return v___x_4337_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(lean_object* v_inst_4342_, lean_object* v_x_4343_){
_start:
{
if (lean_obj_tag(v_x_4343_) == 0)
{
lean_object* v___x_4344_; 
lean_dec_ref(v_inst_4342_);
v___x_4344_ = lean_obj_once(&l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3, &l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3_once, _init_l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__3);
return v___x_4344_;
}
else
{
lean_object* v_head_4345_; lean_object* v_tail_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; 
v_head_4345_ = lean_ctor_get(v_x_4343_, 0);
lean_inc(v_head_4345_);
v_tail_4346_ = lean_ctor_get(v_x_4343_, 1);
lean_inc(v_tail_4346_);
lean_dec_ref_known(v_x_4343_, 2);
v___x_4347_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteList___redArg___closed__5));
lean_inc_ref(v_inst_4342_);
v___x_4348_ = lean_apply_1(v_inst_4342_, v_head_4345_);
v___x_4349_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4342_, v_tail_4346_);
v___x_4350_ = lean_unsigned_to_nat(2u);
v___x_4351_ = lean_mk_empty_array_with_capacity(v___x_4350_);
v___x_4352_ = lean_array_push(v___x_4351_, v___x_4348_);
v___x_4353_ = lean_array_push(v___x_4352_, v___x_4349_);
v___x_4354_ = l_Lean_Syntax_mkCApp(v___x_4347_, v___x_4353_);
return v___x_4354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteList(lean_object* v_00_u03b1_4355_, lean_object* v_inst_4356_, lean_object* v_x_4357_){
_start:
{
lean_object* v___x_4358_; 
v___x_4358_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4356_, v_x_4357_);
return v___x_4358_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1___redArg(lean_object* v_inst_4359_, lean_object* v_a_4360_){
_start:
{
lean_object* v___x_4361_; 
v___x_4361_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4359_, v_a_4360_);
return v___x_4361_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___private__1(lean_object* v_00_u03b1_4362_, lean_object* v_inst_4363_, lean_object* v_a_4364_){
_start:
{
lean_object* v___x_4365_; 
v___x_4365_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4363_, v_a_4364_);
return v___x_4365_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1___redArg(lean_object* v_inst_4366_){
_start:
{
lean_object* v___x_4367_; 
v___x_4367_ = lean_alloc_closure((void*)(l_Lean_instQuoteListMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4367_, 0, lean_box(0));
lean_closure_set(v___x_4367_, 1, v_inst_4366_);
return v___x_4367_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteListMkStr1(lean_object* v_00_u03b1_4368_, lean_object* v_inst_4369_){
_start:
{
lean_object* v___x_4370_; 
v___x_4370_ = lean_alloc_closure((void*)(l_Lean_instQuoteListMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4370_, 0, lean_box(0));
lean_closure_set(v___x_4370_, 1, v_inst_4369_);
return v___x_4370_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(lean_object* v_inst_4373_, lean_object* v_xs_4374_, lean_object* v_i_4375_, lean_object* v_args_4376_){
_start:
{
lean_object* v___x_4377_; uint8_t v___x_4378_; 
v___x_4377_ = lean_array_get_size(v_xs_4374_);
v___x_4378_ = lean_nat_dec_lt(v_i_4375_, v___x_4377_);
if (v___x_4378_ == 0)
{
lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; 
lean_dec(v_i_4375_);
lean_dec_ref(v_inst_4373_);
v___x_4379_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__0));
v___x_4380_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___closed__1));
v___x_4381_ = l_Nat_reprFast(v___x_4377_);
v___x_4382_ = lean_string_append(v___x_4380_, v___x_4381_);
lean_dec_ref(v___x_4381_);
v___x_4383_ = l_Lean_Name_mkStr2(v___x_4379_, v___x_4382_);
v___x_4384_ = l_Lean_Syntax_mkCApp(v___x_4383_, v_args_4376_);
return v___x_4384_;
}
else
{
lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; 
v___x_4385_ = lean_unsigned_to_nat(1u);
v___x_4386_ = lean_nat_add(v_i_4375_, v___x_4385_);
v___x_4387_ = lean_array_fget_borrowed(v_xs_4374_, v_i_4375_);
lean_dec(v_i_4375_);
lean_inc_ref(v_inst_4373_);
lean_inc(v___x_4387_);
v___x_4388_ = lean_apply_1(v_inst_4373_, v___x_4387_);
v___x_4389_ = lean_array_push(v_args_4376_, v___x_4388_);
v_i_4375_ = v___x_4386_;
v_args_4376_ = v___x_4389_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg___boxed(lean_object* v_inst_4391_, lean_object* v_xs_4392_, lean_object* v_i_4393_, lean_object* v_args_4394_){
_start:
{
lean_object* v_res_4395_; 
v_res_4395_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4391_, v_xs_4392_, v_i_4393_, v_args_4394_);
lean_dec_ref(v_xs_4392_);
return v_res_4395_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go(lean_object* v_00_u03b1_4396_, lean_object* v_inst_4397_, lean_object* v_xs_4398_, lean_object* v_i_4399_, lean_object* v_args_4400_){
_start:
{
lean_object* v___x_4401_; 
v___x_4401_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4397_, v_xs_4398_, v_i_4399_, v_args_4400_);
return v___x_4401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray_go___boxed(lean_object* v_00_u03b1_4402_, lean_object* v_inst_4403_, lean_object* v_xs_4404_, lean_object* v_i_4405_, lean_object* v_args_4406_){
_start:
{
lean_object* v_res_4407_; 
v_res_4407_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go(v_00_u03b1_4402_, v_inst_4403_, v_xs_4404_, v_i_4405_, v_args_4406_);
lean_dec_ref(v_xs_4404_);
return v_res_4407_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(lean_object* v_inst_4412_, lean_object* v_xs_4413_){
_start:
{
lean_object* v___x_4414_; lean_object* v___x_4415_; uint8_t v___x_4416_; 
v___x_4414_ = lean_array_get_size(v_xs_4413_);
v___x_4415_ = lean_unsigned_to_nat(8u);
v___x_4416_ = lean_nat_dec_le(v___x_4414_, v___x_4415_);
if (v___x_4416_ == 0)
{
lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; 
v___x_4417_ = ((lean_object*)(l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg___closed__1));
v___x_4418_ = lean_array_to_list(v_xs_4413_);
v___x_4419_ = l___private_Init_Meta_Defs_0__Lean_quoteList___redArg(v_inst_4412_, v___x_4418_);
v___x_4420_ = lean_unsigned_to_nat(1u);
v___x_4421_ = lean_mk_empty_array_with_capacity(v___x_4420_);
v___x_4422_ = lean_array_push(v___x_4421_, v___x_4419_);
v___x_4423_ = l_Lean_Syntax_mkCApp(v___x_4417_, v___x_4422_);
return v___x_4423_;
}
else
{
lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; 
v___x_4424_ = lean_unsigned_to_nat(0u);
v___x_4425_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4426_ = l___private_Init_Meta_Defs_0__Lean_quoteArray_go___redArg(v_inst_4412_, v_xs_4413_, v___x_4424_, v___x_4425_);
lean_dec_ref(v_xs_4413_);
return v___x_4426_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_quoteArray(lean_object* v_00_u03b1_4427_, lean_object* v_inst_4428_, lean_object* v_xs_4429_){
_start:
{
lean_object* v___x_4430_; 
v___x_4430_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4428_, v_xs_4429_);
return v___x_4430_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1___redArg(lean_object* v_inst_4431_, lean_object* v_xs_4432_){
_start:
{
lean_object* v___x_4433_; 
v___x_4433_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4431_, v_xs_4432_);
return v___x_4433_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___private__1(lean_object* v_00_u03b1_4434_, lean_object* v_inst_4435_, lean_object* v_xs_4436_){
_start:
{
lean_object* v___x_4437_; 
v___x_4437_ = l___private_Init_Meta_Defs_0__Lean_quoteArray___redArg(v_inst_4435_, v_xs_4436_);
return v___x_4437_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1___redArg(lean_object* v_inst_4438_){
_start:
{
lean_object* v___x_4439_; 
v___x_4439_ = lean_alloc_closure((void*)(l_Lean_instQuoteArrayMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4439_, 0, lean_box(0));
lean_closure_set(v___x_4439_, 1, v_inst_4438_);
return v___x_4439_;
}
}
LEAN_EXPORT lean_object* l_Lean_instQuoteArrayMkStr1(lean_object* v_00_u03b1_4440_, lean_object* v_inst_4441_){
_start:
{
lean_object* v___x_4442_; 
v___x_4442_ = lean_alloc_closure((void*)(l_Lean_instQuoteArrayMkStr1___private__1), 3, 2);
lean_closure_set(v___x_4442_, 0, lean_box(0));
lean_closure_set(v___x_4442_, 1, v_inst_4441_);
return v___x_4442_;
}
}
static lean_object* _init_l_Lean_Option_hasQuote___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4448_; lean_object* v___x_4449_; 
v___x_4448_ = ((lean_object*)(l_Lean_Option_hasQuote___redArg___lam__0___closed__2));
v___x_4449_ = l_Lean_mkIdent(v___x_4448_);
return v___x_4449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg___lam__0(lean_object* v_inst_4454_, lean_object* v_x_4455_){
_start:
{
if (lean_obj_tag(v_x_4455_) == 0)
{
lean_object* v___x_4456_; 
lean_dec_ref(v_inst_4454_);
v___x_4456_ = lean_obj_once(&l_Lean_Option_hasQuote___redArg___lam__0___closed__3, &l_Lean_Option_hasQuote___redArg___lam__0___closed__3_once, _init_l_Lean_Option_hasQuote___redArg___lam__0___closed__3);
return v___x_4456_;
}
else
{
lean_object* v_val_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; 
v_val_4457_ = lean_ctor_get(v_x_4455_, 0);
lean_inc(v_val_4457_);
lean_dec_ref_known(v_x_4455_, 1);
v___x_4458_ = ((lean_object*)(l_Lean_Option_hasQuote___redArg___lam__0___closed__5));
v___x_4459_ = lean_apply_1(v_inst_4454_, v_val_4457_);
v___x_4460_ = lean_unsigned_to_nat(1u);
v___x_4461_ = lean_mk_empty_array_with_capacity(v___x_4460_);
v___x_4462_ = lean_array_push(v___x_4461_, v___x_4459_);
v___x_4463_ = l_Lean_Syntax_mkCApp(v___x_4458_, v___x_4462_);
return v___x_4463_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote___redArg(lean_object* v_inst_4464_){
_start:
{
lean_object* v___f_4465_; 
v___f_4465_ = lean_alloc_closure((void*)(l_Lean_Option_hasQuote___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4465_, 0, v_inst_4464_);
return v___f_4465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_hasQuote(lean_object* v_00_u03b1_4466_, lean_object* v_inst_4467_){
_start:
{
lean_object* v___f_4468_; 
v___f_4468_ = lean_alloc_closure((void*)(l_Lean_Option_hasQuote___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4468_, 0, v_inst_4467_);
return v___f_4468_;
}
}
LEAN_EXPORT uint8_t l_Lean_evalPrec___lam__0(lean_object* v_k_4469_){
_start:
{
lean_object* v___x_4470_; uint8_t v___x_4471_; 
v___x_4470_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__4));
v___x_4471_ = lean_name_eq(v_k_4469_, v___x_4470_);
if (v___x_4471_ == 0)
{
uint8_t v___x_4472_; 
v___x_4472_ = 1;
return v___x_4472_;
}
else
{
uint8_t v___x_4473_; 
v___x_4473_ = 0;
return v___x_4473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec___lam__0___boxed(lean_object* v_k_4474_){
_start:
{
uint8_t v_res_4475_; lean_object* v_r_4476_; 
v_res_4475_ = l_Lean_evalPrec___lam__0(v_k_4474_);
lean_dec(v_k_4474_);
v_r_4476_ = lean_box(v_res_4475_);
return v_r_4476_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec(lean_object* v_stx_4479_, lean_object* v_a_4480_, lean_object* v_a_4481_){
_start:
{
lean_object* v_methods_4482_; lean_object* v_quotContext_4483_; lean_object* v_currMacroScope_4484_; lean_object* v_currRecDepth_4485_; lean_object* v_maxRecDepth_4486_; lean_object* v_ref_4487_; lean_object* v___f_4488_; lean_object* v_methods_4490_; lean_object* v_quotContext_4491_; lean_object* v_currMacroScope_4492_; lean_object* v_currRecDepth_4493_; lean_object* v_maxRecDepth_4494_; lean_object* v_ref_4495_; lean_object* v___y_4496_; lean_object* v___x_4524_; uint8_t v___x_4525_; 
v_methods_4482_ = lean_ctor_get(v_a_4480_, 0);
v_quotContext_4483_ = lean_ctor_get(v_a_4480_, 1);
v_currMacroScope_4484_ = lean_ctor_get(v_a_4480_, 2);
v_currRecDepth_4485_ = lean_ctor_get(v_a_4480_, 3);
v_maxRecDepth_4486_ = lean_ctor_get(v_a_4480_, 4);
v_ref_4487_ = lean_ctor_get(v_a_4480_, 5);
v___f_4488_ = ((lean_object*)(l_Lean_evalPrec___closed__0));
v___x_4524_ = lean_unsigned_to_nat(0u);
v___x_4525_ = lean_nat_dec_eq(v_maxRecDepth_4486_, v___x_4524_);
if (v___x_4525_ == 0)
{
uint8_t v___x_4526_; 
v___x_4526_ = lean_nat_dec_eq(v_currRecDepth_4485_, v_maxRecDepth_4486_);
if (v___x_4526_ == 0)
{
v_methods_4490_ = v_methods_4482_;
v_quotContext_4491_ = v_quotContext_4483_;
v_currMacroScope_4492_ = v_currMacroScope_4484_;
v_currRecDepth_4493_ = v_currRecDepth_4485_;
v_maxRecDepth_4494_ = v_maxRecDepth_4486_;
v_ref_4495_ = v_ref_4487_;
v___y_4496_ = v_a_4481_;
goto v___jp_4489_;
}
else
{
lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; 
v___x_4527_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_4528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4528_, 0, v_stx_4479_);
lean_ctor_set(v___x_4528_, 1, v___x_4527_);
v___x_4529_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4529_, 0, v___x_4528_);
lean_ctor_set(v___x_4529_, 1, v_a_4481_);
return v___x_4529_;
}
}
else
{
v_methods_4490_ = v_methods_4482_;
v_quotContext_4491_ = v_quotContext_4483_;
v_currMacroScope_4492_ = v_currMacroScope_4484_;
v_currRecDepth_4493_ = v_currRecDepth_4485_;
v_maxRecDepth_4494_ = v_maxRecDepth_4486_;
v_ref_4495_ = v_ref_4487_;
v___y_4496_ = v_a_4481_;
goto v___jp_4489_;
}
v___jp_4489_:
{
lean_object* v___x_4497_; lean_object* v___x_4498_; lean_object* v___x_4499_; lean_object* v___x_4500_; 
v___x_4497_ = lean_unsigned_to_nat(1u);
v___x_4498_ = lean_nat_add(v_currRecDepth_4493_, v___x_4497_);
lean_inc(v_ref_4495_);
lean_inc(v_maxRecDepth_4494_);
lean_inc(v_currMacroScope_4492_);
lean_inc(v_quotContext_4491_);
lean_inc(v_methods_4490_);
v___x_4499_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4499_, 0, v_methods_4490_);
lean_ctor_set(v___x_4499_, 1, v_quotContext_4491_);
lean_ctor_set(v___x_4499_, 2, v_currMacroScope_4492_);
lean_ctor_set(v___x_4499_, 3, v___x_4498_);
lean_ctor_set(v___x_4499_, 4, v_maxRecDepth_4494_);
lean_ctor_set(v___x_4499_, 5, v_ref_4495_);
lean_inc_ref(v___x_4499_);
v___x_4500_ = l_Lean_expandMacros(v_stx_4479_, v___f_4488_, v___x_4499_, v___y_4496_);
if (lean_obj_tag(v___x_4500_) == 0)
{
lean_object* v_a_4501_; lean_object* v_a_4502_; lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4514_; 
v_a_4501_ = lean_ctor_get(v___x_4500_, 0);
v_a_4502_ = lean_ctor_get(v___x_4500_, 1);
v_isSharedCheck_4514_ = !lean_is_exclusive(v___x_4500_);
if (v_isSharedCheck_4514_ == 0)
{
v___x_4504_ = v___x_4500_;
v_isShared_4505_ = v_isSharedCheck_4514_;
goto v_resetjp_4503_;
}
else
{
lean_inc(v_a_4502_);
lean_inc(v_a_4501_);
lean_dec(v___x_4500_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4514_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
lean_object* v___x_4506_; uint8_t v___x_4507_; 
v___x_4506_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
lean_inc(v_a_4501_);
v___x_4507_ = l_Lean_Syntax_isOfKind(v_a_4501_, v___x_4506_);
if (v___x_4507_ == 0)
{
lean_object* v___x_4508_; lean_object* v___x_4509_; 
lean_del_object(v___x_4504_);
v___x_4508_ = ((lean_object*)(l_Lean_evalPrec___closed__1));
v___x_4509_ = l_Lean_Macro_throwErrorAt___redArg(v_a_4501_, v___x_4508_, v___x_4499_, v_a_4502_);
lean_dec_ref_known(v___x_4499_, 6);
lean_dec(v_a_4501_);
return v___x_4509_;
}
else
{
lean_object* v___x_4510_; lean_object* v___x_4512_; 
lean_dec_ref_known(v___x_4499_, 6);
v___x_4510_ = l_Lean_TSyntax_getNat(v_a_4501_);
lean_dec(v_a_4501_);
if (v_isShared_4505_ == 0)
{
lean_ctor_set(v___x_4504_, 0, v___x_4510_);
v___x_4512_ = v___x_4504_;
goto v_reusejp_4511_;
}
else
{
lean_object* v_reuseFailAlloc_4513_; 
v_reuseFailAlloc_4513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4513_, 0, v___x_4510_);
lean_ctor_set(v_reuseFailAlloc_4513_, 1, v_a_4502_);
v___x_4512_ = v_reuseFailAlloc_4513_;
goto v_reusejp_4511_;
}
v_reusejp_4511_:
{
return v___x_4512_;
}
}
}
}
else
{
lean_object* v_a_4515_; lean_object* v_a_4516_; lean_object* v___x_4518_; uint8_t v_isShared_4519_; uint8_t v_isSharedCheck_4523_; 
lean_dec_ref_known(v___x_4499_, 6);
v_a_4515_ = lean_ctor_get(v___x_4500_, 0);
v_a_4516_ = lean_ctor_get(v___x_4500_, 1);
v_isSharedCheck_4523_ = !lean_is_exclusive(v___x_4500_);
if (v_isSharedCheck_4523_ == 0)
{
v___x_4518_ = v___x_4500_;
v_isShared_4519_ = v_isSharedCheck_4523_;
goto v_resetjp_4517_;
}
else
{
lean_inc(v_a_4516_);
lean_inc(v_a_4515_);
lean_dec(v___x_4500_);
v___x_4518_ = lean_box(0);
v_isShared_4519_ = v_isSharedCheck_4523_;
goto v_resetjp_4517_;
}
v_resetjp_4517_:
{
lean_object* v___x_4521_; 
if (v_isShared_4519_ == 0)
{
v___x_4521_ = v___x_4518_;
goto v_reusejp_4520_;
}
else
{
lean_object* v_reuseFailAlloc_4522_; 
v_reuseFailAlloc_4522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4522_, 0, v_a_4515_);
lean_ctor_set(v_reuseFailAlloc_4522_, 1, v_a_4516_);
v___x_4521_ = v_reuseFailAlloc_4522_;
goto v_reusejp_4520_;
}
v_reusejp_4520_:
{
return v___x_4521_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrec___boxed(lean_object* v_stx_4530_, lean_object* v_a_4531_, lean_object* v_a_4532_){
_start:
{
lean_object* v_res_4533_; 
v_res_4533_ = l_Lean_evalPrec(v_stx_4530_, v_a_4531_, v_a_4532_);
lean_dec_ref(v_a_4531_);
return v_res_4533_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrio(lean_object* v_stx_4535_, lean_object* v_a_4536_, lean_object* v_a_4537_){
_start:
{
lean_object* v_methods_4538_; lean_object* v_quotContext_4539_; lean_object* v_currMacroScope_4540_; lean_object* v_currRecDepth_4541_; lean_object* v_maxRecDepth_4542_; lean_object* v_ref_4543_; lean_object* v___f_4544_; lean_object* v_methods_4546_; lean_object* v_quotContext_4547_; lean_object* v_currMacroScope_4548_; lean_object* v_currRecDepth_4549_; lean_object* v_maxRecDepth_4550_; lean_object* v_ref_4551_; lean_object* v___y_4552_; lean_object* v___x_4580_; uint8_t v___x_4581_; 
v_methods_4538_ = lean_ctor_get(v_a_4536_, 0);
v_quotContext_4539_ = lean_ctor_get(v_a_4536_, 1);
v_currMacroScope_4540_ = lean_ctor_get(v_a_4536_, 2);
v_currRecDepth_4541_ = lean_ctor_get(v_a_4536_, 3);
v_maxRecDepth_4542_ = lean_ctor_get(v_a_4536_, 4);
v_ref_4543_ = lean_ctor_get(v_a_4536_, 5);
v___f_4544_ = ((lean_object*)(l_Lean_evalPrec___closed__0));
v___x_4580_ = lean_unsigned_to_nat(0u);
v___x_4581_ = lean_nat_dec_eq(v_maxRecDepth_4542_, v___x_4580_);
if (v___x_4581_ == 0)
{
uint8_t v___x_4582_; 
v___x_4582_ = lean_nat_dec_eq(v_currRecDepth_4541_, v_maxRecDepth_4542_);
if (v___x_4582_ == 0)
{
v_methods_4546_ = v_methods_4538_;
v_quotContext_4547_ = v_quotContext_4539_;
v_currMacroScope_4548_ = v_currMacroScope_4540_;
v_currRecDepth_4549_ = v_currRecDepth_4541_;
v_maxRecDepth_4550_ = v_maxRecDepth_4542_;
v_ref_4551_ = v_ref_4543_;
v___y_4552_ = v_a_4537_;
goto v___jp_4545_;
}
else
{
lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; 
v___x_4583_ = ((lean_object*)(l_Lean_expandMacros___closed__0));
v___x_4584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4584_, 0, v_stx_4535_);
lean_ctor_set(v___x_4584_, 1, v___x_4583_);
v___x_4585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4585_, 0, v___x_4584_);
lean_ctor_set(v___x_4585_, 1, v_a_4537_);
return v___x_4585_;
}
}
else
{
v_methods_4546_ = v_methods_4538_;
v_quotContext_4547_ = v_quotContext_4539_;
v_currMacroScope_4548_ = v_currMacroScope_4540_;
v_currRecDepth_4549_ = v_currRecDepth_4541_;
v_maxRecDepth_4550_ = v_maxRecDepth_4542_;
v_ref_4551_ = v_ref_4543_;
v___y_4552_ = v_a_4537_;
goto v___jp_4545_;
}
v___jp_4545_:
{
lean_object* v___x_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; 
v___x_4553_ = lean_unsigned_to_nat(1u);
v___x_4554_ = lean_nat_add(v_currRecDepth_4549_, v___x_4553_);
lean_inc(v_ref_4551_);
lean_inc(v_maxRecDepth_4550_);
lean_inc(v_currMacroScope_4548_);
lean_inc(v_quotContext_4547_);
lean_inc(v_methods_4546_);
v___x_4555_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4555_, 0, v_methods_4546_);
lean_ctor_set(v___x_4555_, 1, v_quotContext_4547_);
lean_ctor_set(v___x_4555_, 2, v_currMacroScope_4548_);
lean_ctor_set(v___x_4555_, 3, v___x_4554_);
lean_ctor_set(v___x_4555_, 4, v_maxRecDepth_4550_);
lean_ctor_set(v___x_4555_, 5, v_ref_4551_);
lean_inc_ref(v___x_4555_);
v___x_4556_ = l_Lean_expandMacros(v_stx_4535_, v___f_4544_, v___x_4555_, v___y_4552_);
if (lean_obj_tag(v___x_4556_) == 0)
{
lean_object* v_a_4557_; lean_object* v_a_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4570_; 
v_a_4557_ = lean_ctor_get(v___x_4556_, 0);
v_a_4558_ = lean_ctor_get(v___x_4556_, 1);
v_isSharedCheck_4570_ = !lean_is_exclusive(v___x_4556_);
if (v_isSharedCheck_4570_ == 0)
{
v___x_4560_ = v___x_4556_;
v_isShared_4561_ = v_isSharedCheck_4570_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_a_4558_);
lean_inc(v_a_4557_);
lean_dec(v___x_4556_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4570_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
lean_object* v___x_4562_; uint8_t v___x_4563_; 
v___x_4562_ = ((lean_object*)(l_Lean_Syntax_mkNumLit___closed__1));
lean_inc(v_a_4557_);
v___x_4563_ = l_Lean_Syntax_isOfKind(v_a_4557_, v___x_4562_);
if (v___x_4563_ == 0)
{
lean_object* v___x_4564_; lean_object* v___x_4565_; 
lean_del_object(v___x_4560_);
v___x_4564_ = ((lean_object*)(l_Lean_evalPrio___closed__0));
v___x_4565_ = l_Lean_Macro_throwErrorAt___redArg(v_a_4557_, v___x_4564_, v___x_4555_, v_a_4558_);
lean_dec_ref_known(v___x_4555_, 6);
lean_dec(v_a_4557_);
return v___x_4565_;
}
else
{
lean_object* v___x_4566_; lean_object* v___x_4568_; 
lean_dec_ref_known(v___x_4555_, 6);
v___x_4566_ = l_Lean_TSyntax_getNat(v_a_4557_);
lean_dec(v_a_4557_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 0, v___x_4566_);
v___x_4568_ = v___x_4560_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v___x_4566_);
lean_ctor_set(v_reuseFailAlloc_4569_, 1, v_a_4558_);
v___x_4568_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
return v___x_4568_;
}
}
}
}
else
{
lean_object* v_a_4571_; lean_object* v_a_4572_; lean_object* v___x_4574_; uint8_t v_isShared_4575_; uint8_t v_isSharedCheck_4579_; 
lean_dec_ref_known(v___x_4555_, 6);
v_a_4571_ = lean_ctor_get(v___x_4556_, 0);
v_a_4572_ = lean_ctor_get(v___x_4556_, 1);
v_isSharedCheck_4579_ = !lean_is_exclusive(v___x_4556_);
if (v_isSharedCheck_4579_ == 0)
{
v___x_4574_ = v___x_4556_;
v_isShared_4575_ = v_isSharedCheck_4579_;
goto v_resetjp_4573_;
}
else
{
lean_inc(v_a_4572_);
lean_inc(v_a_4571_);
lean_dec(v___x_4556_);
v___x_4574_ = lean_box(0);
v_isShared_4575_ = v_isSharedCheck_4579_;
goto v_resetjp_4573_;
}
v_resetjp_4573_:
{
lean_object* v___x_4577_; 
if (v_isShared_4575_ == 0)
{
v___x_4577_ = v___x_4574_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4578_; 
v_reuseFailAlloc_4578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4578_, 0, v_a_4571_);
lean_ctor_set(v_reuseFailAlloc_4578_, 1, v_a_4572_);
v___x_4577_ = v_reuseFailAlloc_4578_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
return v___x_4577_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalPrio___boxed(lean_object* v_stx_4586_, lean_object* v_a_4587_, lean_object* v_a_4588_){
_start:
{
lean_object* v_res_4589_; 
v_res_4589_ = l_Lean_evalPrio(v_stx_4586_, v_a_4587_, v_a_4588_);
lean_dec_ref(v_a_4587_);
return v_res_4589_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalOptPrio(lean_object* v_x_4590_, lean_object* v_a_4591_, lean_object* v_a_4592_){
_start:
{
if (lean_obj_tag(v_x_4590_) == 0)
{
lean_object* v___x_4593_; lean_object* v___x_4594_; 
v___x_4593_ = lean_unsigned_to_nat(1000u);
v___x_4594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4594_, 0, v___x_4593_);
lean_ctor_set(v___x_4594_, 1, v_a_4592_);
return v___x_4594_;
}
else
{
lean_object* v_val_4595_; lean_object* v___x_4596_; 
v_val_4595_ = lean_ctor_get(v_x_4590_, 0);
lean_inc(v_val_4595_);
lean_dec_ref_known(v_x_4590_, 1);
v___x_4596_ = l_Lean_evalPrio(v_val_4595_, v_a_4591_, v_a_4592_);
return v___x_4596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalOptPrio___boxed(lean_object* v_x_4597_, lean_object* v_a_4598_, lean_object* v_a_4599_){
_start:
{
lean_object* v_res_4600_; 
v_res_4600_ = l_Lean_evalOptPrio(v_x_4597_, v_a_4598_, v_a_4599_);
lean_dec_ref(v_a_4598_);
return v_res_4600_;
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0(uint8_t v___x_4601_, lean_object* v_x1_4602_, lean_object* v_x2_4603_){
_start:
{
lean_object* v_fst_4604_; uint8_t v___x_4605_; 
v_fst_4604_ = lean_ctor_get(v_x1_4602_, 0);
v___x_4605_ = lean_unbox(v_fst_4604_);
if (v___x_4605_ == 0)
{
lean_object* v_snd_4606_; lean_object* v___x_4608_; uint8_t v_isShared_4609_; uint8_t v_isSharedCheck_4614_; 
lean_dec(v_x2_4603_);
v_snd_4606_ = lean_ctor_get(v_x1_4602_, 1);
v_isSharedCheck_4614_ = !lean_is_exclusive(v_x1_4602_);
if (v_isSharedCheck_4614_ == 0)
{
lean_object* v_unused_4615_; 
v_unused_4615_ = lean_ctor_get(v_x1_4602_, 0);
lean_dec(v_unused_4615_);
v___x_4608_ = v_x1_4602_;
v_isShared_4609_ = v_isSharedCheck_4614_;
goto v_resetjp_4607_;
}
else
{
lean_inc(v_snd_4606_);
lean_dec(v_x1_4602_);
v___x_4608_ = lean_box(0);
v_isShared_4609_ = v_isSharedCheck_4614_;
goto v_resetjp_4607_;
}
v_resetjp_4607_:
{
lean_object* v___x_4610_; lean_object* v___x_4612_; 
v___x_4610_ = lean_box(v___x_4601_);
if (v_isShared_4609_ == 0)
{
lean_ctor_set(v___x_4608_, 0, v___x_4610_);
v___x_4612_ = v___x_4608_;
goto v_reusejp_4611_;
}
else
{
lean_object* v_reuseFailAlloc_4613_; 
v_reuseFailAlloc_4613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4613_, 0, v___x_4610_);
lean_ctor_set(v_reuseFailAlloc_4613_, 1, v_snd_4606_);
v___x_4612_ = v_reuseFailAlloc_4613_;
goto v_reusejp_4611_;
}
v_reusejp_4611_:
{
return v___x_4612_;
}
}
}
else
{
lean_object* v_snd_4616_; lean_object* v___x_4618_; uint8_t v_isShared_4619_; uint8_t v_isSharedCheck_4626_; 
v_snd_4616_ = lean_ctor_get(v_x1_4602_, 1);
v_isSharedCheck_4626_ = !lean_is_exclusive(v_x1_4602_);
if (v_isSharedCheck_4626_ == 0)
{
lean_object* v_unused_4627_; 
v_unused_4627_ = lean_ctor_get(v_x1_4602_, 0);
lean_dec(v_unused_4627_);
v___x_4618_ = v_x1_4602_;
v_isShared_4619_ = v_isSharedCheck_4626_;
goto v_resetjp_4617_;
}
else
{
lean_inc(v_snd_4616_);
lean_dec(v_x1_4602_);
v___x_4618_ = lean_box(0);
v_isShared_4619_ = v_isSharedCheck_4626_;
goto v_resetjp_4617_;
}
v_resetjp_4617_:
{
uint8_t v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4624_; 
v___x_4620_ = 0;
v___x_4621_ = lean_array_push(v_snd_4616_, v_x2_4603_);
v___x_4622_ = lean_box(v___x_4620_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 1, v___x_4621_);
lean_ctor_set(v___x_4618_, 0, v___x_4622_);
v___x_4624_ = v___x_4618_;
goto v_reusejp_4623_;
}
else
{
lean_object* v_reuseFailAlloc_4625_; 
v_reuseFailAlloc_4625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4625_, 0, v___x_4622_);
lean_ctor_set(v_reuseFailAlloc_4625_, 1, v___x_4621_);
v___x_4624_ = v_reuseFailAlloc_4625_;
goto v_reusejp_4623_;
}
v_reusejp_4623_:
{
return v___x_4624_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg___lam__0___boxed(lean_object* v___x_4628_, lean_object* v_x1_4629_, lean_object* v_x2_4630_){
_start:
{
uint8_t v___x_87__boxed_4631_; lean_object* v_res_4632_; 
v___x_87__boxed_4631_ = lean_unbox(v___x_4628_);
v_res_4632_ = l_Array_getSepElems___redArg___lam__0(v___x_87__boxed_4631_, v_x1_4629_, v_x2_4630_);
return v_res_4632_;
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems___redArg(lean_object* v_as_4654_){
_start:
{
lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; uint8_t v___x_4659_; 
v___x_4655_ = lean_unsigned_to_nat(0u);
v___x_4656_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__0));
v___x_4657_ = lean_array_get_size(v_as_4654_);
v___x_4658_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v___x_4659_ = lean_nat_dec_lt(v___x_4655_, v___x_4657_);
if (v___x_4659_ == 0)
{
lean_dec_ref(v_as_4654_);
return v___x_4656_;
}
else
{
lean_object* v___x_4660_; lean_object* v___f_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; size_t v___x_4664_; size_t v___x_4665_; lean_object* v___x_4666_; lean_object* v_snd_4667_; 
v___x_4660_ = lean_box(v___x_4659_);
v___f_4661_ = lean_alloc_closure((void*)(l_Array_getSepElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4661_, 0, v___x_4660_);
v___x_4662_ = lean_box(v___x_4659_);
v___x_4663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4663_, 0, v___x_4662_);
lean_ctor_set(v___x_4663_, 1, v___x_4656_);
v___x_4664_ = ((size_t)0ULL);
v___x_4665_ = lean_usize_of_nat(v___x_4657_);
v___x_4666_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4658_, v___f_4661_, v_as_4654_, v___x_4664_, v___x_4665_, v___x_4663_);
v_snd_4667_ = lean_ctor_get(v___x_4666_, 1);
lean_inc(v_snd_4667_);
lean_dec(v___x_4666_);
return v_snd_4667_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getSepElems(lean_object* v_00_u03b1_4668_, lean_object* v_as_4669_){
_start:
{
lean_object* v___x_4670_; lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; uint8_t v___x_4674_; 
v___x_4670_ = lean_unsigned_to_nat(0u);
v___x_4671_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__0));
v___x_4672_ = lean_array_get_size(v_as_4669_);
v___x_4673_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v___x_4674_ = lean_nat_dec_lt(v___x_4670_, v___x_4672_);
if (v___x_4674_ == 0)
{
lean_dec_ref(v_as_4669_);
return v___x_4671_;
}
else
{
lean_object* v___x_4675_; lean_object* v___f_4676_; lean_object* v___x_4677_; lean_object* v___x_4678_; size_t v___x_4679_; size_t v___x_4680_; lean_object* v___x_4681_; lean_object* v_snd_4682_; 
v___x_4675_ = lean_box(v___x_4674_);
v___f_4676_ = lean_alloc_closure((void*)(l_Array_getSepElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4676_, 0, v___x_4675_);
v___x_4677_ = lean_box(v___x_4674_);
v___x_4678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4678_, 0, v___x_4677_);
lean_ctor_set(v___x_4678_, 1, v___x_4671_);
v___x_4679_ = ((size_t)0ULL);
v___x_4680_ = lean_usize_of_nat(v___x_4672_);
v___x_4681_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4673_, v___f_4676_, v_as_4669_, v___x_4679_, v___x_4680_, v___x_4678_);
v_snd_4682_ = lean_ctor_get(v___x_4681_, 1);
lean_inc(v_snd_4682_);
lean_dec(v___x_4681_);
return v_snd_4682_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(lean_object* v_i_4683_, lean_object* v_inst_4684_, lean_object* v_a_4685_, lean_object* v_p_4686_, lean_object* v_acc_4687_, lean_object* v_stx_4688_, uint8_t v_____do__lift_4689_){
_start:
{
if (v_____do__lift_4689_ == 0)
{
lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; 
lean_dec(v_stx_4688_);
v___x_4690_ = lean_unsigned_to_nat(2u);
v___x_4691_ = lean_nat_add(v_i_4683_, v___x_4690_);
v___x_4692_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4684_, v_a_4685_, v_p_4686_, v___x_4691_, v_acc_4687_);
return v___x_4692_;
}
else
{
lean_object* v___x_4693_; lean_object* v___x_4694_; uint8_t v___x_4695_; 
v___x_4693_ = lean_array_get_size(v_acc_4687_);
v___x_4694_ = lean_unsigned_to_nat(0u);
v___x_4695_ = lean_nat_dec_eq(v___x_4693_, v___x_4694_);
if (v___x_4695_ == 0)
{
uint8_t v___x_4696_; 
v___x_4696_ = lean_nat_dec_eq(v_i_4683_, v___x_4694_);
if (v___x_4696_ == 0)
{
lean_object* v___x_4697_; lean_object* v_sepStx_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; 
v___x_4697_ = lean_nat_pred(v_i_4683_);
v_sepStx_4698_ = lean_array_fget_borrowed(v_a_4685_, v___x_4697_);
lean_dec(v___x_4697_);
v___x_4699_ = lean_unsigned_to_nat(2u);
v___x_4700_ = lean_nat_add(v_i_4683_, v___x_4699_);
lean_inc(v_sepStx_4698_);
v___x_4701_ = lean_array_push(v_acc_4687_, v_sepStx_4698_);
v___x_4702_ = lean_array_push(v___x_4701_, v_stx_4688_);
v___x_4703_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4684_, v_a_4685_, v_p_4686_, v___x_4700_, v___x_4702_);
return v___x_4703_;
}
else
{
lean_object* v___x_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; 
v___x_4704_ = lean_unsigned_to_nat(2u);
v___x_4705_ = lean_nat_add(v_i_4683_, v___x_4704_);
v___x_4706_ = lean_array_push(v_acc_4687_, v_stx_4688_);
v___x_4707_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4684_, v_a_4685_, v_p_4686_, v___x_4705_, v___x_4706_);
return v___x_4707_;
}
}
else
{
lean_object* v___x_4708_; lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___x_4711_; 
v___x_4708_ = lean_unsigned_to_nat(2u);
v___x_4709_ = lean_nat_add(v_i_4683_, v___x_4708_);
v___x_4710_ = lean_array_push(v_acc_4687_, v_stx_4688_);
v___x_4711_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4684_, v_a_4685_, v_p_4686_, v___x_4709_, v___x_4710_);
return v___x_4711_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed(lean_object* v_i_4712_, lean_object* v_inst_4713_, lean_object* v_a_4714_, lean_object* v_p_4715_, lean_object* v_acc_4716_, lean_object* v_stx_4717_, lean_object* v_____do__lift_4718_){
_start:
{
uint8_t v_____do__lift_218__boxed_4719_; lean_object* v_res_4720_; 
v_____do__lift_218__boxed_4719_ = lean_unbox(v_____do__lift_4718_);
v_res_4720_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0(v_i_4712_, v_inst_4713_, v_a_4714_, v_p_4715_, v_acc_4716_, v_stx_4717_, v_____do__lift_218__boxed_4719_);
lean_dec(v_i_4712_);
return v_res_4720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(lean_object* v_inst_4721_, lean_object* v_a_4722_, lean_object* v_p_4723_, lean_object* v_i_4724_, lean_object* v_acc_4725_){
_start:
{
lean_object* v_toApplicative_4726_; lean_object* v_toBind_4727_; lean_object* v_toPure_4728_; lean_object* v___x_4729_; uint8_t v___x_4730_; 
v_toApplicative_4726_ = lean_ctor_get(v_inst_4721_, 0);
v_toBind_4727_ = lean_ctor_get(v_inst_4721_, 1);
lean_inc(v_toBind_4727_);
v_toPure_4728_ = lean_ctor_get(v_toApplicative_4726_, 1);
v___x_4729_ = lean_array_get_size(v_a_4722_);
v___x_4730_ = lean_nat_dec_lt(v_i_4724_, v___x_4729_);
if (v___x_4730_ == 0)
{
lean_object* v___x_4731_; 
lean_inc(v_toPure_4728_);
lean_dec(v_toBind_4727_);
lean_dec(v_i_4724_);
lean_dec(v_p_4723_);
lean_dec_ref(v_a_4722_);
lean_dec_ref(v_inst_4721_);
v___x_4731_ = lean_apply_2(v_toPure_4728_, lean_box(0), v_acc_4725_);
return v___x_4731_;
}
else
{
lean_object* v_stx_4732_; lean_object* v___f_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; 
v_stx_4732_ = lean_array_fget(v_a_4722_, v_i_4724_);
lean_inc(v_stx_4732_);
lean_inc(v_p_4723_);
v___f_4733_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4733_, 0, v_i_4724_);
lean_closure_set(v___f_4733_, 1, v_inst_4721_);
lean_closure_set(v___f_4733_, 2, v_a_4722_);
lean_closure_set(v___f_4733_, 3, v_p_4723_);
lean_closure_set(v___f_4733_, 4, v_acc_4725_);
lean_closure_set(v___f_4733_, 5, v_stx_4732_);
v___x_4734_ = lean_apply_1(v_p_4723_, v_stx_4732_);
v___x_4735_ = lean_apply_4(v_toBind_4727_, lean_box(0), lean_box(0), v___x_4734_, v___f_4733_);
return v___x_4735_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux(lean_object* v_m_4736_, lean_object* v_inst_4737_, lean_object* v_a_4738_, lean_object* v_p_4739_, lean_object* v_i_4740_, lean_object* v_acc_4741_){
_start:
{
lean_object* v___x_4742_; 
v___x_4742_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4737_, v_a_4738_, v_p_4739_, v_i_4740_, v_acc_4741_);
return v___x_4742_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___redArg(lean_object* v_inst_4743_, lean_object* v_a_4744_, lean_object* v_p_4745_){
_start:
{
lean_object* v___x_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; 
v___x_4746_ = lean_unsigned_to_nat(0u);
v___x_4747_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4748_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___redArg(v_inst_4743_, v_a_4744_, v_p_4745_, v___x_4746_, v___x_4747_);
return v___x_4748_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM(lean_object* v_m_4749_, lean_object* v_inst_4750_, lean_object* v_a_4751_, lean_object* v_p_4752_){
_start:
{
lean_object* v___x_4753_; 
v___x_4753_ = l_Array_filterSepElemsM___redArg(v_inst_4750_, v_a_4751_, v_p_4752_);
return v___x_4753_;
}
}
LEAN_EXPORT uint8_t l_Array_filterSepElems___lam__0(lean_object* v_p_4754_, lean_object* v_x_4755_){
_start:
{
lean_object* v___x_4756_; uint8_t v___x_4757_; 
v___x_4756_ = lean_apply_1(v_p_4754_, v_x_4755_);
v___x_4757_ = lean_unbox(v___x_4756_);
return v___x_4757_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems___lam__0___boxed(lean_object* v_p_4758_, lean_object* v_x_4759_){
_start:
{
uint8_t v_res_4760_; lean_object* v_r_4761_; 
v_res_4760_ = l_Array_filterSepElems___lam__0(v_p_4758_, v_x_4759_);
v_r_4761_ = lean_box(v_res_4760_);
return v_r_4761_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(lean_object* v_a_4762_, lean_object* v_p_4763_, lean_object* v_i_4764_, lean_object* v_acc_4765_){
_start:
{
lean_object* v___x_4766_; uint8_t v___x_4767_; 
v___x_4766_ = lean_array_get_size(v_a_4762_);
v___x_4767_ = lean_nat_dec_lt(v_i_4764_, v___x_4766_);
if (v___x_4767_ == 0)
{
lean_dec(v_i_4764_);
lean_dec_ref(v_p_4763_);
return v_acc_4765_;
}
else
{
lean_object* v_stx_4768_; lean_object* v___x_4769_; uint8_t v___x_4770_; 
v_stx_4768_ = lean_array_fget_borrowed(v_a_4762_, v_i_4764_);
lean_inc_ref(v_p_4763_);
lean_inc(v_stx_4768_);
v___x_4769_ = lean_apply_1(v_p_4763_, v_stx_4768_);
v___x_4770_ = lean_unbox(v___x_4769_);
if (v___x_4770_ == 0)
{
lean_object* v___x_4771_; lean_object* v___x_4772_; 
v___x_4771_ = lean_unsigned_to_nat(2u);
v___x_4772_ = lean_nat_add(v_i_4764_, v___x_4771_);
lean_dec(v_i_4764_);
v_i_4764_ = v___x_4772_;
goto _start;
}
else
{
lean_object* v___x_4774_; lean_object* v___x_4775_; uint8_t v___x_4776_; 
v___x_4774_ = lean_array_get_size(v_acc_4765_);
v___x_4775_ = lean_unsigned_to_nat(0u);
v___x_4776_ = lean_nat_dec_eq(v___x_4774_, v___x_4775_);
if (v___x_4776_ == 0)
{
uint8_t v___x_4777_; 
v___x_4777_ = lean_nat_dec_eq(v_i_4764_, v___x_4775_);
if (v___x_4777_ == 0)
{
lean_object* v___x_4778_; lean_object* v_sepStx_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; 
v___x_4778_ = lean_nat_pred(v_i_4764_);
v_sepStx_4779_ = lean_array_fget_borrowed(v_a_4762_, v___x_4778_);
lean_dec(v___x_4778_);
v___x_4780_ = lean_unsigned_to_nat(2u);
v___x_4781_ = lean_nat_add(v_i_4764_, v___x_4780_);
lean_dec(v_i_4764_);
lean_inc(v_sepStx_4779_);
v___x_4782_ = lean_array_push(v_acc_4765_, v_sepStx_4779_);
lean_inc(v_stx_4768_);
v___x_4783_ = lean_array_push(v___x_4782_, v_stx_4768_);
v_i_4764_ = v___x_4781_;
v_acc_4765_ = v___x_4783_;
goto _start;
}
else
{
lean_object* v___x_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; 
v___x_4785_ = lean_unsigned_to_nat(2u);
v___x_4786_ = lean_nat_add(v_i_4764_, v___x_4785_);
lean_dec(v_i_4764_);
lean_inc(v_stx_4768_);
v___x_4787_ = lean_array_push(v_acc_4765_, v_stx_4768_);
v_i_4764_ = v___x_4786_;
v_acc_4765_ = v___x_4787_;
goto _start;
}
}
else
{
lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; 
v___x_4789_ = lean_unsigned_to_nat(2u);
v___x_4790_ = lean_nat_add(v_i_4764_, v___x_4789_);
lean_dec(v_i_4764_);
lean_inc(v_stx_4768_);
v___x_4791_ = lean_array_push(v_acc_4765_, v_stx_4768_);
v_i_4764_ = v___x_4790_;
v_acc_4765_ = v___x_4791_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0___boxed(lean_object* v_a_4793_, lean_object* v_p_4794_, lean_object* v_i_4795_, lean_object* v_acc_4796_){
_start:
{
lean_object* v_res_4797_; 
v_res_4797_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(v_a_4793_, v_p_4794_, v_i_4795_, v_acc_4796_);
lean_dec_ref(v_a_4793_);
return v_res_4797_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(lean_object* v_a_4798_, lean_object* v_p_4799_){
_start:
{
lean_object* v___x_4800_; lean_object* v___x_4801_; lean_object* v___x_4802_; 
v___x_4800_ = lean_unsigned_to_nat(0u);
v___x_4801_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4802_ = l___private_Init_Meta_Defs_0__Array_filterSepElemsMAux___at___00Array_filterSepElemsM___at___00Array_filterSepElems_spec__0_spec__0(v_a_4798_, v_p_4799_, v___x_4800_, v___x_4801_);
return v___x_4802_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0___boxed(lean_object* v_a_4803_, lean_object* v_p_4804_){
_start:
{
lean_object* v_res_4805_; 
v_res_4805_ = l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(v_a_4803_, v_p_4804_);
lean_dec_ref(v_a_4803_);
return v_res_4805_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems(lean_object* v_a_4806_, lean_object* v_p_4807_){
_start:
{
lean_object* v___f_4808_; lean_object* v___x_4809_; 
v___f_4808_ = lean_alloc_closure((void*)(l_Array_filterSepElems___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4808_, 0, v_p_4807_);
v___x_4809_ = l_Array_filterSepElemsM___at___00Array_filterSepElems_spec__0(v_a_4806_, v___f_4808_);
return v___x_4809_;
}
}
LEAN_EXPORT lean_object* l_Array_filterSepElems___boxed(lean_object* v_a_4810_, lean_object* v_p_4811_){
_start:
{
lean_object* v_res_4812_; 
v_res_4812_ = l_Array_filterSepElems(v_a_4810_, v_p_4811_);
lean_dec_ref(v_a_4810_);
return v_res_4812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed(lean_object* v_i_4813_, lean_object* v_acc_4814_, lean_object* v_inst_4815_, lean_object* v_a_4816_, lean_object* v_f_4817_, lean_object* v_stx_4818_){
_start:
{
lean_object* v_res_4819_; 
v_res_4819_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(v_i_4813_, v_acc_4814_, v_inst_4815_, v_a_4816_, v_f_4817_, v_stx_4818_);
lean_dec(v_i_4813_);
return v_res_4819_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(lean_object* v_inst_4820_, lean_object* v_a_4821_, lean_object* v_f_4822_, lean_object* v_i_4823_, lean_object* v_acc_4824_){
_start:
{
lean_object* v_toApplicative_4825_; lean_object* v_toBind_4826_; lean_object* v_toPure_4827_; lean_object* v___x_4828_; uint8_t v___x_4829_; 
v_toApplicative_4825_ = lean_ctor_get(v_inst_4820_, 0);
v_toBind_4826_ = lean_ctor_get(v_inst_4820_, 1);
v_toPure_4827_ = lean_ctor_get(v_toApplicative_4825_, 1);
v___x_4828_ = lean_array_get_size(v_a_4821_);
v___x_4829_ = lean_nat_dec_lt(v_i_4823_, v___x_4828_);
if (v___x_4829_ == 0)
{
lean_object* v___x_4830_; 
lean_inc(v_toPure_4827_);
lean_dec(v_i_4823_);
lean_dec(v_f_4822_);
lean_dec_ref(v_a_4821_);
lean_dec_ref(v_inst_4820_);
v___x_4830_ = lean_apply_2(v_toPure_4827_, lean_box(0), v_acc_4824_);
return v___x_4830_;
}
else
{
lean_object* v_stx_4831_; lean_object* v___x_4832_; lean_object* v___x_4833_; lean_object* v___x_4834_; uint8_t v___x_4835_; 
v_stx_4831_ = lean_array_fget_borrowed(v_a_4821_, v_i_4823_);
v___x_4832_ = lean_unsigned_to_nat(2u);
v___x_4833_ = lean_nat_mod(v_i_4823_, v___x_4832_);
v___x_4834_ = lean_unsigned_to_nat(0u);
v___x_4835_ = lean_nat_dec_eq(v___x_4833_, v___x_4834_);
lean_dec(v___x_4833_);
if (v___x_4835_ == 0)
{
lean_object* v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; 
v___x_4836_ = lean_unsigned_to_nat(1u);
v___x_4837_ = lean_nat_add(v_i_4823_, v___x_4836_);
lean_dec(v_i_4823_);
lean_inc(v_stx_4831_);
v___x_4838_ = lean_array_push(v_acc_4824_, v_stx_4831_);
v_i_4823_ = v___x_4837_;
v_acc_4824_ = v___x_4838_;
goto _start;
}
else
{
lean_object* v___f_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; 
lean_inc(v_stx_4831_);
lean_inc(v_toBind_4826_);
lean_inc(v_f_4822_);
v___f_4840_ = lean_alloc_closure((void*)(l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_4840_, 0, v_i_4823_);
lean_closure_set(v___f_4840_, 1, v_acc_4824_);
lean_closure_set(v___f_4840_, 2, v_inst_4820_);
lean_closure_set(v___f_4840_, 3, v_a_4821_);
lean_closure_set(v___f_4840_, 4, v_f_4822_);
v___x_4841_ = lean_apply_1(v_f_4822_, v_stx_4831_);
v___x_4842_ = lean_apply_4(v_toBind_4826_, lean_box(0), lean_box(0), v___x_4841_, v___f_4840_);
return v___x_4842_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg___lam__0(lean_object* v_i_4843_, lean_object* v_acc_4844_, lean_object* v_inst_4845_, lean_object* v_a_4846_, lean_object* v_f_4847_, lean_object* v_stx_4848_){
_start:
{
lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; 
v___x_4849_ = lean_unsigned_to_nat(1u);
v___x_4850_ = lean_nat_add(v_i_4843_, v___x_4849_);
v___x_4851_ = lean_array_push(v_acc_4844_, v_stx_4848_);
v___x_4852_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4845_, v_a_4846_, v_f_4847_, v___x_4850_, v___x_4851_);
return v___x_4852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux(lean_object* v_m_4853_, lean_object* v_inst_4854_, lean_object* v_a_4855_, lean_object* v_f_4856_, lean_object* v_i_4857_, lean_object* v_acc_4858_){
_start:
{
lean_object* v___x_4859_; 
v___x_4859_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4854_, v_a_4855_, v_f_4856_, v_i_4857_, v_acc_4858_);
return v___x_4859_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___redArg(lean_object* v_inst_4860_, lean_object* v_a_4861_, lean_object* v_f_4862_){
_start:
{
lean_object* v___x_4863_; lean_object* v___x_4864_; lean_object* v___x_4865_; 
v___x_4863_ = lean_unsigned_to_nat(0u);
v___x_4864_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4865_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___redArg(v_inst_4860_, v_a_4861_, v_f_4862_, v___x_4863_, v___x_4864_);
return v___x_4865_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM(lean_object* v_m_4866_, lean_object* v_inst_4867_, lean_object* v_a_4868_, lean_object* v_f_4869_){
_start:
{
lean_object* v___x_4870_; 
v___x_4870_ = l_Array_mapSepElemsM___redArg(v_inst_4867_, v_a_4868_, v_f_4869_);
return v___x_4870_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems___lam__0(lean_object* v_f_4871_, lean_object* v_x_4872_){
_start:
{
lean_object* v___x_4873_; 
v___x_4873_ = lean_apply_1(v_f_4871_, v_x_4872_);
return v___x_4873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(lean_object* v_a_4874_, lean_object* v_f_4875_, lean_object* v_i_4876_, lean_object* v_acc_4877_){
_start:
{
lean_object* v___x_4878_; uint8_t v___x_4879_; 
v___x_4878_ = lean_array_get_size(v_a_4874_);
v___x_4879_ = lean_nat_dec_lt(v_i_4876_, v___x_4878_);
if (v___x_4879_ == 0)
{
lean_dec(v_i_4876_);
lean_dec_ref(v_f_4875_);
return v_acc_4877_;
}
else
{
lean_object* v_stx_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; uint8_t v___x_4884_; 
v_stx_4880_ = lean_array_fget_borrowed(v_a_4874_, v_i_4876_);
v___x_4881_ = lean_unsigned_to_nat(2u);
v___x_4882_ = lean_nat_mod(v_i_4876_, v___x_4881_);
v___x_4883_ = lean_unsigned_to_nat(0u);
v___x_4884_ = lean_nat_dec_eq(v___x_4882_, v___x_4883_);
lean_dec(v___x_4882_);
if (v___x_4884_ == 0)
{
lean_object* v___x_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; 
v___x_4885_ = lean_unsigned_to_nat(1u);
v___x_4886_ = lean_nat_add(v_i_4876_, v___x_4885_);
lean_dec(v_i_4876_);
lean_inc(v_stx_4880_);
v___x_4887_ = lean_array_push(v_acc_4877_, v_stx_4880_);
v_i_4876_ = v___x_4886_;
v_acc_4877_ = v___x_4887_;
goto _start;
}
else
{
lean_object* v___x_4889_; lean_object* v___x_4890_; lean_object* v___x_4891_; lean_object* v___x_4892_; 
lean_inc_ref(v_f_4875_);
lean_inc(v_stx_4880_);
v___x_4889_ = lean_apply_1(v_f_4875_, v_stx_4880_);
v___x_4890_ = lean_unsigned_to_nat(1u);
v___x_4891_ = lean_nat_add(v_i_4876_, v___x_4890_);
lean_dec(v_i_4876_);
v___x_4892_ = lean_array_push(v_acc_4877_, v___x_4889_);
v_i_4876_ = v___x_4891_;
v_acc_4877_ = v___x_4892_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0___boxed(lean_object* v_a_4894_, lean_object* v_f_4895_, lean_object* v_i_4896_, lean_object* v_acc_4897_){
_start:
{
lean_object* v_res_4898_; 
v_res_4898_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(v_a_4894_, v_f_4895_, v_i_4896_, v_acc_4897_);
lean_dec_ref(v_a_4894_);
return v_res_4898_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(lean_object* v_a_4899_, lean_object* v_f_4900_){
_start:
{
lean_object* v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; 
v___x_4901_ = lean_unsigned_to_nat(0u);
v___x_4902_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
v___x_4903_ = l___private_Init_Meta_Defs_0__Array_mapSepElemsMAux___at___00Array_mapSepElemsM___at___00Array_mapSepElems_spec__0_spec__0(v_a_4899_, v_f_4900_, v___x_4901_, v___x_4902_);
return v___x_4903_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0___boxed(lean_object* v_a_4904_, lean_object* v_f_4905_){
_start:
{
lean_object* v_res_4906_; 
v_res_4906_ = l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(v_a_4904_, v_f_4905_);
lean_dec_ref(v_a_4904_);
return v_res_4906_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems(lean_object* v_a_4907_, lean_object* v_f_4908_){
_start:
{
lean_object* v___f_4909_; lean_object* v___x_4910_; 
v___f_4909_ = lean_alloc_closure((void*)(l_Array_mapSepElems___lam__0), 2, 1);
lean_closure_set(v___f_4909_, 0, v_f_4908_);
v___x_4910_ = l_Array_mapSepElemsM___at___00Array_mapSepElems_spec__0(v_a_4907_, v___f_4909_);
return v___x_4910_;
}
}
LEAN_EXPORT lean_object* l_Array_mapSepElems___boxed(lean_object* v_a_4911_, lean_object* v_f_4912_){
_start:
{
lean_object* v_res_4913_; 
v_res_4913_ = l_Array_mapSepElems(v_a_4911_, v_f_4912_);
lean_dec_ref(v_a_4911_);
return v_res_4913_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(lean_object* v_as_4914_, size_t v_i_4915_, size_t v_stop_4916_, lean_object* v_b_4917_){
_start:
{
lean_object* v___y_4919_; uint8_t v___x_4923_; 
v___x_4923_ = lean_usize_dec_eq(v_i_4915_, v_stop_4916_);
if (v___x_4923_ == 0)
{
lean_object* v_fst_4924_; uint8_t v___x_4925_; 
v_fst_4924_ = lean_ctor_get(v_b_4917_, 0);
v___x_4925_ = lean_unbox(v_fst_4924_);
if (v___x_4925_ == 0)
{
lean_object* v_snd_4926_; lean_object* v___x_4928_; uint8_t v_isShared_4929_; uint8_t v_isSharedCheck_4935_; 
v_snd_4926_ = lean_ctor_get(v_b_4917_, 1);
v_isSharedCheck_4935_ = !lean_is_exclusive(v_b_4917_);
if (v_isSharedCheck_4935_ == 0)
{
lean_object* v_unused_4936_; 
v_unused_4936_ = lean_ctor_get(v_b_4917_, 0);
lean_dec(v_unused_4936_);
v___x_4928_ = v_b_4917_;
v_isShared_4929_ = v_isSharedCheck_4935_;
goto v_resetjp_4927_;
}
else
{
lean_inc(v_snd_4926_);
lean_dec(v_b_4917_);
v___x_4928_ = lean_box(0);
v_isShared_4929_ = v_isSharedCheck_4935_;
goto v_resetjp_4927_;
}
v_resetjp_4927_:
{
uint8_t v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4933_; 
v___x_4930_ = 1;
v___x_4931_ = lean_box(v___x_4930_);
if (v_isShared_4929_ == 0)
{
lean_ctor_set(v___x_4928_, 0, v___x_4931_);
v___x_4933_ = v___x_4928_;
goto v_reusejp_4932_;
}
else
{
lean_object* v_reuseFailAlloc_4934_; 
v_reuseFailAlloc_4934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4934_, 0, v___x_4931_);
lean_ctor_set(v_reuseFailAlloc_4934_, 1, v_snd_4926_);
v___x_4933_ = v_reuseFailAlloc_4934_;
goto v_reusejp_4932_;
}
v_reusejp_4932_:
{
v___y_4919_ = v___x_4933_;
goto v___jp_4918_;
}
}
}
else
{
lean_object* v_snd_4937_; lean_object* v___x_4939_; uint8_t v_isShared_4940_; uint8_t v_isSharedCheck_4947_; 
v_snd_4937_ = lean_ctor_get(v_b_4917_, 1);
v_isSharedCheck_4947_ = !lean_is_exclusive(v_b_4917_);
if (v_isSharedCheck_4947_ == 0)
{
lean_object* v_unused_4948_; 
v_unused_4948_ = lean_ctor_get(v_b_4917_, 0);
lean_dec(v_unused_4948_);
v___x_4939_ = v_b_4917_;
v_isShared_4940_ = v_isSharedCheck_4947_;
goto v_resetjp_4938_;
}
else
{
lean_inc(v_snd_4937_);
lean_dec(v_b_4917_);
v___x_4939_ = lean_box(0);
v_isShared_4940_ = v_isSharedCheck_4947_;
goto v_resetjp_4938_;
}
v_resetjp_4938_:
{
lean_object* v___x_4941_; lean_object* v___x_4942_; lean_object* v___x_4943_; lean_object* v___x_4945_; 
v___x_4941_ = lean_array_uget_borrowed(v_as_4914_, v_i_4915_);
lean_inc(v___x_4941_);
v___x_4942_ = lean_array_push(v_snd_4937_, v___x_4941_);
v___x_4943_ = lean_box(v___x_4923_);
if (v_isShared_4940_ == 0)
{
lean_ctor_set(v___x_4939_, 1, v___x_4942_);
lean_ctor_set(v___x_4939_, 0, v___x_4943_);
v___x_4945_ = v___x_4939_;
goto v_reusejp_4944_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v___x_4943_);
lean_ctor_set(v_reuseFailAlloc_4946_, 1, v___x_4942_);
v___x_4945_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4944_;
}
v_reusejp_4944_:
{
v___y_4919_ = v___x_4945_;
goto v___jp_4918_;
}
}
}
}
else
{
return v_b_4917_;
}
v___jp_4918_:
{
size_t v___x_4920_; size_t v___x_4921_; 
v___x_4920_ = ((size_t)1ULL);
v___x_4921_ = lean_usize_add(v_i_4915_, v___x_4920_);
v_i_4915_ = v___x_4921_;
v_b_4917_ = v___y_4919_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0___boxed(lean_object* v_as_4949_, lean_object* v_i_4950_, lean_object* v_stop_4951_, lean_object* v_b_4952_){
_start:
{
size_t v_i_boxed_4953_; size_t v_stop_boxed_4954_; lean_object* v_res_4955_; 
v_i_boxed_4953_ = lean_unbox_usize(v_i_4950_);
lean_dec(v_i_4950_);
v_stop_boxed_4954_ = lean_unbox_usize(v_stop_4951_);
lean_dec(v_stop_4951_);
v_res_4955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_as_4949_, v_i_boxed_4953_, v_stop_boxed_4954_, v_b_4952_);
lean_dec_ref(v_as_4949_);
return v_res_4955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg(lean_object* v_sa_4956_){
_start:
{
lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; uint8_t v___x_4960_; 
v___x_4957_ = lean_unsigned_to_nat(0u);
v___x_4958_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_4959_ = lean_array_get_size(v_sa_4956_);
v___x_4960_ = lean_nat_dec_lt(v___x_4957_, v___x_4959_);
if (v___x_4960_ == 0)
{
return v___x_4958_;
}
else
{
lean_object* v___x_4961_; lean_object* v___x_4962_; size_t v___x_4963_; size_t v___x_4964_; lean_object* v___x_4965_; lean_object* v_snd_4966_; 
v___x_4961_ = lean_box(v___x_4960_);
v___x_4962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4962_, 0, v___x_4961_);
lean_ctor_set(v___x_4962_, 1, v___x_4958_);
v___x_4963_ = ((size_t)0ULL);
v___x_4964_ = lean_usize_of_nat(v___x_4959_);
v___x_4965_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_sa_4956_, v___x_4963_, v___x_4964_, v___x_4962_);
v_snd_4966_ = lean_ctor_get(v___x_4965_, 1);
lean_inc(v_snd_4966_);
lean_dec_ref(v___x_4965_);
return v_snd_4966_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___redArg___boxed(lean_object* v_sa_4967_){
_start:
{
lean_object* v_res_4968_; 
v_res_4968_ = l_Lean_Syntax_SepArray_getElems___redArg(v_sa_4967_);
lean_dec_ref(v_sa_4967_);
return v_res_4968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems(lean_object* v_sep_4969_, lean_object* v_sa_4970_){
_start:
{
lean_object* v___x_4971_; 
v___x_4971_ = l_Lean_Syntax_SepArray_getElems___redArg(v_sa_4970_);
return v___x_4971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_SepArray_getElems___boxed(lean_object* v_sep_4972_, lean_object* v_sa_4973_){
_start:
{
lean_object* v_res_4974_; 
v_res_4974_ = l_Lean_Syntax_SepArray_getElems(v_sep_4972_, v_sa_4973_);
lean_dec_ref(v_sa_4973_);
lean_dec_ref(v_sep_4972_);
return v_res_4974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object* v_sa_4975_){
_start:
{
lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; uint8_t v___x_4979_; 
v___x_4976_ = lean_unsigned_to_nat(0u);
v___x_4977_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_4978_ = lean_array_get_size(v_sa_4975_);
v___x_4979_ = lean_nat_dec_lt(v___x_4976_, v___x_4978_);
if (v___x_4979_ == 0)
{
return v___x_4977_;
}
else
{
lean_object* v___x_4980_; lean_object* v___x_4981_; size_t v___x_4982_; size_t v___x_4983_; lean_object* v___x_4984_; lean_object* v_snd_4985_; 
v___x_4980_ = lean_box(v___x_4979_);
v___x_4981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4981_, 0, v___x_4980_);
lean_ctor_set(v___x_4981_, 1, v___x_4977_);
v___x_4982_ = ((size_t)0ULL);
v___x_4983_ = lean_usize_of_nat(v___x_4978_);
v___x_4984_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v_sa_4975_, v___x_4982_, v___x_4983_, v___x_4981_);
v_snd_4985_ = lean_ctor_get(v___x_4984_, 1);
lean_inc(v_snd_4985_);
lean_dec_ref(v___x_4984_);
return v_snd_4985_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___redArg___boxed(lean_object* v_sa_4986_){
_start:
{
lean_object* v_res_4987_; 
v_res_4987_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_sa_4986_);
lean_dec_ref(v_sa_4986_);
return v_res_4987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems(lean_object* v_k_4988_, lean_object* v_sep_4989_, lean_object* v_sa_4990_){
_start:
{
lean_object* v___x_4991_; 
v___x_4991_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_sa_4990_);
return v___x_4991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_getElems___boxed(lean_object* v_k_4992_, lean_object* v_sep_4993_, lean_object* v_sa_4994_){
_start:
{
lean_object* v_res_4995_; 
v_res_4995_ = l_Lean_Syntax_TSepArray_getElems(v_k_4992_, v_sep_4993_, v_sa_4994_);
lean_dec_ref(v_sa_4994_);
lean_dec_ref(v_sep_4993_);
lean_dec(v_k_4992_);
return v_res_4995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___redArg(lean_object* v_sep_4996_, lean_object* v_sa_4997_, lean_object* v_e_4998_){
_start:
{
lean_object* v___x_4999_; lean_object* v___x_5000_; uint8_t v___x_5001_; 
v___x_4999_ = lean_array_get_size(v_sa_4997_);
v___x_5000_ = lean_unsigned_to_nat(0u);
v___x_5001_ = lean_nat_dec_eq(v___x_4999_, v___x_5000_);
if (v___x_5001_ == 0)
{
lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; 
v___x_5002_ = l_Lean_mkAtom(v_sep_4996_);
v___x_5003_ = lean_array_push(v_sa_4997_, v___x_5002_);
v___x_5004_ = lean_array_push(v___x_5003_, v_e_4998_);
return v___x_5004_;
}
else
{
lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; 
lean_dec_ref(v_sa_4997_);
lean_dec_ref(v_sep_4996_);
v___x_5005_ = lean_unsigned_to_nat(1u);
v___x_5006_ = lean_mk_empty_array_with_capacity(v___x_5005_);
v___x_5007_ = lean_array_push(v___x_5006_, v_e_4998_);
return v___x_5007_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push(lean_object* v_k_5008_, lean_object* v_sep_5009_, lean_object* v_sa_5010_, lean_object* v_e_5011_){
_start:
{
lean_object* v___x_5012_; 
v___x_5012_ = l_Lean_Syntax_TSepArray_push___redArg(v_sep_5009_, v_sa_5010_, v_e_5011_);
return v___x_5012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_TSepArray_push___boxed(lean_object* v_k_5013_, lean_object* v_sep_5014_, lean_object* v_sa_5015_, lean_object* v_e_5016_){
_start:
{
lean_object* v_res_5017_; 
v_res_5017_ = l_Lean_Syntax_TSepArray_push(v_k_5013_, v_sep_5014_, v_sa_5015_, v_e_5016_);
lean_dec(v_k_5013_);
return v_res_5017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg(){
_start:
{
lean_object* v___x_5019_; 
v___x_5019_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
return v___x_5019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___redArg___boxed(lean_object* v___dummy_5020_){
_start:
{
lean_object* v_res_5021_; 
v_res_5021_ = l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
return v_res_5021_;
}
}
static lean_object* _init_l_Lean_Syntax_instEmptyCollectionSepArray___closed__0(void){
_start:
{
lean_object* v___x_5022_; 
v___x_5022_ = l_Lean_Syntax_instEmptyCollectionSepArray___redArg();
return v___x_5022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray(lean_object* v_sep_5023_){
_start:
{
lean_object* v___x_5024_; 
v___x_5024_ = lean_obj_once(&l_Lean_Syntax_instEmptyCollectionSepArray___closed__0, &l_Lean_Syntax_instEmptyCollectionSepArray___closed__0_once, _init_l_Lean_Syntax_instEmptyCollectionSepArray___closed__0);
return v___x_5024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionSepArray___boxed(lean_object* v_sep_5025_){
_start:
{
lean_object* v_res_5026_; 
v_res_5026_ = l_Lean_Syntax_instEmptyCollectionSepArray(v_sep_5025_);
lean_dec_ref(v_sep_5025_);
return v_res_5026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg(){
_start:
{
lean_object* v___x_5028_; 
v___x_5028_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
return v___x_5028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___redArg___boxed(lean_object* v___dummy_5029_){
_start:
{
lean_object* v_res_5030_; 
v_res_5030_ = l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
return v_res_5030_;
}
}
static lean_object* _init_l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0(void){
_start:
{
lean_object* v___x_5031_; 
v___x_5031_ = l_Lean_Syntax_instEmptyCollectionTSepArray___redArg();
return v___x_5031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray(lean_object* v_sep_5032_, lean_object* v_k_5033_){
_start:
{
lean_object* v___x_5034_; 
v___x_5034_ = lean_obj_once(&l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0, &l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0_once, _init_l_Lean_Syntax_instEmptyCollectionTSepArray___closed__0);
return v___x_5034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instEmptyCollectionTSepArray___boxed(lean_object* v_sep_5035_, lean_object* v_k_5036_){
_start:
{
lean_object* v_res_5037_; 
v_res_5037_ = l_Lean_Syntax_instEmptyCollectionTSepArray(v_sep_5035_, v_k_5036_);
lean_dec_ref(v_k_5036_);
lean_dec(v_sep_5035_);
return v_res_5037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(lean_object* v_v_5038_){
_start:
{
lean_inc_ref(v_v_5038_);
return v_v_5038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0___boxed(lean_object* v_v_5039_){
_start:
{
lean_object* v_res_5040_; 
v_res_5040_ = l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___lam__0(v_v_5039_);
lean_dec_ref(v_v_5039_);
return v_res_5040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg(){
_start:
{
lean_object* v___f_5043_; 
v___f_5043_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0));
return v___f_5043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___boxed(lean_object* v___dummy_5044_){
_start:
{
lean_object* v_res_5045_; 
v_res_5045_ = l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg();
return v_res_5045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray(lean_object* v_k_5046_, lean_object* v_sep_5047_){
_start:
{
lean_object* v___f_5048_; 
v___f_5048_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSepArraySepArray___redArg___closed__0));
return v___f_5048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArraySepArray___boxed(lean_object* v_k_5049_, lean_object* v_sep_5050_){
_start:
{
lean_object* v_res_5051_; 
v_res_5051_ = l_Lean_Syntax_instCoeOutTSepArraySepArray(v_k_5049_, v_sep_5050_);
lean_dec_ref(v_sep_5050_);
lean_dec(v_k_5049_);
return v_res_5051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSepArrayTSyntaxArray(lean_object* v_k_5052_, lean_object* v_sep_5053_){
_start:
{
lean_object* v___x_5054_; 
v___x_5054_ = lean_alloc_closure((void*)(l_Lean_Syntax_TSepArray_getElems___boxed), 3, 2);
lean_closure_set(v___x_5054_, 0, v_k_5052_);
lean_closure_set(v___x_5054_, 1, v_sep_5053_);
return v___x_5054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0(lean_object* v_inst_5055_, lean_object* v_x_5056_){
_start:
{
lean_object* v___x_5057_; 
v___x_5057_ = lean_apply_1(v_inst_5055_, v_x_5056_);
return v___x_5057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1(lean_object* v___f_5058_, lean_object* v_a_5059_){
_start:
{
lean_object* v___x_5060_; size_t v_sz_5061_; size_t v___x_5062_; lean_object* v___x_5063_; 
v___x_5060_ = ((lean_object*)(l_Array_getSepElems___redArg___closed__10));
v_sz_5061_ = lean_array_size(v_a_5059_);
v___x_5062_ = ((size_t)0ULL);
v___x_5063_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5060_, v___f_5058_, v_sz_5061_, v___x_5062_, v_a_5059_);
return v___x_5063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(lean_object* v_inst_5064_){
_start:
{
lean_object* v___f_5065_; lean_object* v___f_5066_; 
v___f_5065_ = lean_alloc_closure((void*)(l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5065_, 0, v_inst_5064_);
v___f_5066_ = lean_alloc_closure((void*)(l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg___lam__1), 2, 1);
lean_closure_set(v___f_5066_, 0, v___f_5065_);
return v___f_5066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(lean_object* v_k_5067_, lean_object* v_k_x27_5068_, lean_object* v_inst_5069_){
_start:
{
lean_object* v___x_5070_; 
v___x_5070_ = l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___redArg(v_inst_5069_);
return v___x_5070_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax___boxed(lean_object* v_k_5071_, lean_object* v_k_x27_5072_, lean_object* v_inst_5073_){
_start:
{
lean_object* v_res_5074_; 
v_res_5074_ = l_Lean_Syntax_instCoeTSyntaxArrayOfTSyntax(v_k_5071_, v_k_x27_5072_, v_inst_5073_);
lean_dec(v_k_x27_5072_);
lean_dec(v_k_5071_);
return v_res_5074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(lean_object* v_a_5075_){
_start:
{
lean_inc_ref(v_a_5075_);
return v_a_5075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0___boxed(lean_object* v_a_5076_){
_start:
{
lean_object* v_res_5077_; 
v_res_5077_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___lam__0(v_a_5076_);
lean_dec_ref(v_a_5076_);
return v_res_5077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg(){
_start:
{
lean_object* v___f_5080_; 
v___f_5080_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0));
return v___f_5080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___boxed(lean_object* v___dummy_5081_){
_start:
{
lean_object* v_res_5082_; 
v_res_5082_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg();
return v_res_5082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray(lean_object* v_k_5083_){
_start:
{
lean_object* v___f_5084_; 
v___f_5084_ = ((lean_object*)(l_Lean_Syntax_instCoeOutTSyntaxArrayArray___redArg___closed__0));
return v___f_5084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeOutTSyntaxArrayArray___boxed(lean_object* v_k_5085_){
_start:
{
lean_object* v_res_5086_; 
v_res_5086_ = l_Lean_Syntax_instCoeOutTSyntaxArrayArray(v_k_5085_);
lean_dec(v_k_5085_);
return v_res_5086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0(lean_object* v_id_5093_){
_start:
{
lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v___x_5096_; lean_object* v___x_5097_; lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; 
v___x_5094_ = ((lean_object*)(l_Lean_Syntax_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil___lam__0___closed__1));
v___x_5095_ = lean_box(2);
v___x_5096_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__2));
v___x_5097_ = lean_unsigned_to_nat(2u);
v___x_5098_ = lean_mk_empty_array_with_capacity(v___x_5097_);
v___x_5099_ = lean_array_push(v___x_5098_, v_id_5093_);
v___x_5100_ = lean_array_push(v___x_5099_, v___x_5096_);
v___x_5101_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5101_, 0, v___x_5095_);
lean_ctor_set(v___x_5101_, 1, v___x_5094_);
lean_ctor_set(v___x_5101_, 2, v___x_5100_);
return v___x_5101_;
}
}
static lean_object* _init_l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1(void){
_start:
{
uint32_t v___x_5105_; lean_object* v___x_5106_; 
v___x_5105_ = 123;
v___x_5106_ = lean_box_uint32(v___x_5105_);
return v___x_5106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(lean_object* v_s_5107_, lean_object* v_i_5108_){
_start:
{
lean_object* v___x_5109_; 
v___x_5109_ = l_Lean_Syntax_decodeQuotedChar(v_s_5107_, v_i_5108_);
if (lean_obj_tag(v___x_5109_) == 0)
{
uint32_t v_c_5110_; uint32_t v___x_5111_; uint8_t v___x_5112_; 
v_c_5110_ = lean_string_utf8_get(v_s_5107_, v_i_5108_);
v___x_5111_ = 123;
v___x_5112_ = lean_uint32_dec_eq(v_c_5110_, v___x_5111_);
if (v___x_5112_ == 0)
{
return v___x_5109_;
}
else
{
lean_object* v_i_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; 
v_i_5113_ = lean_string_utf8_next(v_s_5107_, v_i_5108_);
v___x_5114_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1;
v___x_5115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5115_, 0, v___x_5114_);
lean_ctor_set(v___x_5115_, 1, v_i_5113_);
v___x_5116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5116_, 0, v___x_5115_);
return v___x_5116_;
}
}
else
{
return v___x_5109_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed(lean_object* v_s_5117_, lean_object* v_i_5118_){
_start:
{
lean_object* v_res_5119_; 
v_res_5119_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(v_s_5117_, v_i_5118_);
lean_dec(v_i_5118_);
lean_dec_ref(v_s_5117_);
return v_res_5119_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(lean_object* v_s_5120_, lean_object* v_i_5121_, lean_object* v_acc_5122_){
_start:
{
uint32_t v_c_5123_; uint32_t v___x_5124_; uint8_t v___x_5125_; 
v_c_5123_ = lean_string_utf8_get(v_s_5120_, v_i_5121_);
v___x_5124_ = 34;
v___x_5125_ = lean_uint32_dec_eq(v_c_5123_, v___x_5124_);
if (v___x_5125_ == 0)
{
uint32_t v___x_5126_; uint8_t v___x_5127_; 
v___x_5126_ = 123;
v___x_5127_ = lean_uint32_dec_eq(v_c_5123_, v___x_5126_);
if (v___x_5127_ == 0)
{
lean_object* v_i_5128_; uint8_t v___x_5129_; 
v_i_5128_ = lean_string_utf8_next(v_s_5120_, v_i_5121_);
lean_dec(v_i_5121_);
v___x_5129_ = lean_string_utf8_at_end(v_s_5120_, v_i_5128_);
if (v___x_5129_ == 0)
{
uint32_t v___x_5130_; uint8_t v___x_5131_; 
v___x_5130_ = 92;
v___x_5131_ = lean_uint32_dec_eq(v_c_5123_, v___x_5130_);
if (v___x_5131_ == 0)
{
lean_object* v___x_5132_; 
v___x_5132_ = lean_string_push(v_acc_5122_, v_c_5123_);
v_i_5121_ = v_i_5128_;
v_acc_5122_ = v___x_5132_;
goto _start;
}
else
{
lean_object* v___x_5134_; 
v___x_5134_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar(v_s_5120_, v_i_5128_);
if (lean_obj_tag(v___x_5134_) == 0)
{
lean_object* v___x_5135_; 
lean_inc_ref(v_s_5120_);
v___x_5135_ = l_Lean_Syntax_decodeStringGap(v_s_5120_, v_i_5128_);
lean_dec(v_i_5128_);
if (lean_obj_tag(v___x_5135_) == 0)
{
lean_object* v___x_5136_; 
lean_dec_ref(v_acc_5122_);
lean_dec_ref(v_s_5120_);
v___x_5136_ = lean_box(0);
return v___x_5136_;
}
else
{
lean_object* v_val_5137_; 
v_val_5137_ = lean_ctor_get(v___x_5135_, 0);
lean_inc(v_val_5137_);
lean_dec_ref_known(v___x_5135_, 1);
v_i_5121_ = v_val_5137_;
goto _start;
}
}
else
{
lean_object* v_val_5139_; lean_object* v_fst_5140_; lean_object* v_snd_5141_; uint32_t v___x_5142_; lean_object* v___x_5143_; 
lean_dec(v_i_5128_);
v_val_5139_ = lean_ctor_get(v___x_5134_, 0);
lean_inc(v_val_5139_);
lean_dec_ref_known(v___x_5134_, 1);
v_fst_5140_ = lean_ctor_get(v_val_5139_, 0);
lean_inc(v_fst_5140_);
v_snd_5141_ = lean_ctor_get(v_val_5139_, 1);
lean_inc(v_snd_5141_);
lean_dec(v_val_5139_);
v___x_5142_ = lean_unbox_uint32(v_fst_5140_);
lean_dec(v_fst_5140_);
v___x_5143_ = lean_string_push(v_acc_5122_, v___x_5142_);
v_i_5121_ = v_snd_5141_;
v_acc_5122_ = v___x_5143_;
goto _start;
}
}
}
else
{
lean_object* v___x_5145_; 
lean_dec(v_i_5128_);
lean_dec_ref(v_acc_5122_);
lean_dec_ref(v_s_5120_);
v___x_5145_ = lean_box(0);
return v___x_5145_;
}
}
else
{
lean_object* v___x_5146_; 
lean_dec(v_i_5121_);
lean_dec_ref(v_s_5120_);
v___x_5146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5146_, 0, v_acc_5122_);
return v___x_5146_;
}
}
else
{
lean_object* v___x_5147_; 
lean_dec(v_i_5121_);
lean_dec_ref(v_s_5120_);
v___x_5147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5147_, 0, v_acc_5122_);
return v___x_5147_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(lean_object* v_s_5148_){
_start:
{
lean_object* v___x_5149_; lean_object* v___x_5150_; lean_object* v___x_5151_; 
v___x_5149_ = lean_unsigned_to_nat(1u);
v___x_5150_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_5151_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit_loop(v_s_5148_, v___x_5149_, v___x_5150_);
return v___x_5151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f(lean_object* v_stx_5155_){
_start:
{
lean_object* v___x_5156_; lean_object* v___x_5157_; 
v___x_5156_ = ((lean_object*)(l_Lean_Syntax_isInterpolatedStrLit_x3f___closed__1));
v___x_5157_ = l_Lean_Syntax_isLit_x3f(v___x_5156_, v_stx_5155_);
if (lean_obj_tag(v___x_5157_) == 0)
{
return v___x_5157_;
}
else
{
lean_object* v_val_5158_; lean_object* v___x_5159_; 
v_val_5158_ = lean_ctor_get(v___x_5157_, 0);
lean_inc(v_val_5158_);
lean_dec_ref_known(v___x_5157_, 1);
v___x_5159_ = l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrLit(v_val_5158_);
return v___x_5159_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isInterpolatedStrLit_x3f___boxed(lean_object* v_stx_5160_){
_start:
{
lean_object* v_res_5161_; 
v_res_5161_ = l_Lean_Syntax_isInterpolatedStrLit_x3f(v_stx_5160_);
lean_dec(v_stx_5160_);
return v_res_5161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs(lean_object* v_stx_5162_){
_start:
{
lean_object* v___x_5163_; lean_object* v___x_5164_; lean_object* v___x_5165_; lean_object* v___x_5166_; uint8_t v___x_5167_; 
v___x_5163_ = l_Lean_Syntax_getArgs(v_stx_5162_);
v___x_5164_ = lean_unsigned_to_nat(0u);
v___x_5165_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_5166_ = lean_array_get_size(v___x_5163_);
v___x_5167_ = lean_nat_dec_lt(v___x_5164_, v___x_5166_);
if (v___x_5167_ == 0)
{
lean_dec_ref(v___x_5163_);
return v___x_5165_;
}
else
{
lean_object* v___x_5168_; lean_object* v___x_5169_; size_t v___x_5170_; size_t v___x_5171_; lean_object* v___x_5172_; lean_object* v_snd_5173_; 
v___x_5168_ = lean_box(v___x_5167_);
v___x_5169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5169_, 0, v___x_5168_);
lean_ctor_set(v___x_5169_, 1, v___x_5165_);
v___x_5170_ = ((size_t)0ULL);
v___x_5171_ = lean_usize_of_nat(v___x_5166_);
v___x_5172_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_SepArray_getElems_spec__0(v___x_5163_, v___x_5170_, v___x_5171_, v___x_5169_);
lean_dec_ref(v___x_5163_);
v_snd_5173_ = lean_ctor_get(v___x_5172_, 1);
lean_inc(v_snd_5173_);
lean_dec_ref(v___x_5172_);
return v_snd_5173_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getSepArgs___boxed(lean_object* v_stx_5174_){
_start:
{
lean_object* v_res_5175_; 
v_res_5175_ = l_Lean_Syntax_getSepArgs(v_stx_5174_);
lean_dec(v_stx_5174_);
return v_res_5175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(lean_object* v_mkAppend_5176_, lean_object* v_mkElem_5177_, lean_object* v_mkLit_5178_, lean_object* v_as_5179_, size_t v_sz_5180_, size_t v_i_5181_, lean_object* v_b_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_){
_start:
{
lean_object* v_a_5186_; lean_object* v_a_5187_; lean_object* v_elem_5192_; lean_object* v___y_5193_; lean_object* v___y_5194_; uint8_t v___x_5199_; 
v___x_5199_ = lean_usize_dec_lt(v_i_5181_, v_sz_5180_);
if (v___x_5199_ == 0)
{
lean_object* v___x_5200_; 
lean_dec_ref(v_mkLit_5178_);
lean_dec_ref(v_mkElem_5177_);
lean_dec_ref(v_mkAppend_5176_);
v___x_5200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5200_, 0, v_b_5182_);
lean_ctor_set(v___x_5200_, 1, v___y_5184_);
return v___x_5200_;
}
else
{
lean_object* v_a_5201_; lean_object* v___x_5202_; 
v_a_5201_ = lean_array_uget_borrowed(v_as_5179_, v_i_5181_);
v___x_5202_ = l_Lean_Syntax_isInterpolatedStrLit_x3f(v_a_5201_);
if (lean_obj_tag(v___x_5202_) == 0)
{
lean_object* v_methods_5203_; lean_object* v_quotContext_5204_; lean_object* v_currMacroScope_5205_; lean_object* v_currRecDepth_5206_; lean_object* v_maxRecDepth_5207_; lean_object* v_ref_5208_; lean_object* v_ref_5209_; lean_object* v___x_5210_; lean_object* v___x_5211_; 
v_methods_5203_ = lean_ctor_get(v___y_5183_, 0);
v_quotContext_5204_ = lean_ctor_get(v___y_5183_, 1);
v_currMacroScope_5205_ = lean_ctor_get(v___y_5183_, 2);
v_currRecDepth_5206_ = lean_ctor_get(v___y_5183_, 3);
v_maxRecDepth_5207_ = lean_ctor_get(v___y_5183_, 4);
v_ref_5208_ = lean_ctor_get(v___y_5183_, 5);
v_ref_5209_ = l_Lean_replaceRef(v_a_5201_, v_ref_5208_);
lean_inc(v_maxRecDepth_5207_);
lean_inc(v_currRecDepth_5206_);
lean_inc(v_currMacroScope_5205_);
lean_inc(v_quotContext_5204_);
lean_inc(v_methods_5203_);
v___x_5210_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5210_, 0, v_methods_5203_);
lean_ctor_set(v___x_5210_, 1, v_quotContext_5204_);
lean_ctor_set(v___x_5210_, 2, v_currMacroScope_5205_);
lean_ctor_set(v___x_5210_, 3, v_currRecDepth_5206_);
lean_ctor_set(v___x_5210_, 4, v_maxRecDepth_5207_);
lean_ctor_set(v___x_5210_, 5, v_ref_5209_);
lean_inc_ref(v_mkElem_5177_);
lean_inc(v_a_5201_);
v___x_5211_ = lean_apply_3(v_mkElem_5177_, v_a_5201_, v___x_5210_, v___y_5184_);
if (lean_obj_tag(v___x_5211_) == 0)
{
lean_object* v_a_5212_; lean_object* v_a_5213_; 
v_a_5212_ = lean_ctor_get(v___x_5211_, 0);
lean_inc(v_a_5212_);
v_a_5213_ = lean_ctor_get(v___x_5211_, 1);
lean_inc(v_a_5213_);
lean_dec_ref_known(v___x_5211_, 2);
v_elem_5192_ = v_a_5212_;
v___y_5193_ = v___y_5183_;
v___y_5194_ = v_a_5213_;
goto v___jp_5191_;
}
else
{
lean_dec(v_b_5182_);
lean_dec_ref(v_mkLit_5178_);
lean_dec_ref(v_mkElem_5177_);
lean_dec_ref(v_mkAppend_5176_);
return v___x_5211_;
}
}
else
{
lean_object* v_val_5214_; uint8_t v___x_5215_; 
v_val_5214_ = lean_ctor_get(v___x_5202_, 0);
lean_inc_n(v_val_5214_, 2);
lean_dec_ref_known(v___x_5202_, 1);
v___x_5215_ = lean_string_isempty(v_val_5214_);
if (v___x_5215_ == 0)
{
lean_object* v_methods_5216_; lean_object* v_quotContext_5217_; lean_object* v_currMacroScope_5218_; lean_object* v_currRecDepth_5219_; lean_object* v_maxRecDepth_5220_; lean_object* v_ref_5221_; lean_object* v_ref_5222_; lean_object* v___x_5223_; lean_object* v___x_5224_; 
v_methods_5216_ = lean_ctor_get(v___y_5183_, 0);
v_quotContext_5217_ = lean_ctor_get(v___y_5183_, 1);
v_currMacroScope_5218_ = lean_ctor_get(v___y_5183_, 2);
v_currRecDepth_5219_ = lean_ctor_get(v___y_5183_, 3);
v_maxRecDepth_5220_ = lean_ctor_get(v___y_5183_, 4);
v_ref_5221_ = lean_ctor_get(v___y_5183_, 5);
v_ref_5222_ = l_Lean_replaceRef(v_a_5201_, v_ref_5221_);
lean_inc(v_maxRecDepth_5220_);
lean_inc(v_currRecDepth_5219_);
lean_inc(v_currMacroScope_5218_);
lean_inc(v_quotContext_5217_);
lean_inc(v_methods_5216_);
v___x_5223_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5223_, 0, v_methods_5216_);
lean_ctor_set(v___x_5223_, 1, v_quotContext_5217_);
lean_ctor_set(v___x_5223_, 2, v_currMacroScope_5218_);
lean_ctor_set(v___x_5223_, 3, v_currRecDepth_5219_);
lean_ctor_set(v___x_5223_, 4, v_maxRecDepth_5220_);
lean_ctor_set(v___x_5223_, 5, v_ref_5222_);
lean_inc_ref(v_mkLit_5178_);
v___x_5224_ = lean_apply_3(v_mkLit_5178_, v_val_5214_, v___x_5223_, v___y_5184_);
if (lean_obj_tag(v___x_5224_) == 0)
{
lean_object* v_a_5225_; lean_object* v_a_5226_; 
v_a_5225_ = lean_ctor_get(v___x_5224_, 0);
lean_inc(v_a_5225_);
v_a_5226_ = lean_ctor_get(v___x_5224_, 1);
lean_inc(v_a_5226_);
lean_dec_ref_known(v___x_5224_, 2);
v_elem_5192_ = v_a_5225_;
v___y_5193_ = v___y_5183_;
v___y_5194_ = v_a_5226_;
goto v___jp_5191_;
}
else
{
lean_dec(v_b_5182_);
lean_dec_ref(v_mkLit_5178_);
lean_dec_ref(v_mkElem_5177_);
lean_dec_ref(v_mkAppend_5176_);
return v___x_5224_;
}
}
else
{
lean_dec(v_val_5214_);
v_a_5186_ = v_b_5182_;
v_a_5187_ = v___y_5184_;
goto v___jp_5185_;
}
}
}
v___jp_5185_:
{
size_t v___x_5188_; size_t v___x_5189_; 
v___x_5188_ = ((size_t)1ULL);
v___x_5189_ = lean_usize_add(v_i_5181_, v___x_5188_);
v_i_5181_ = v___x_5189_;
v_b_5182_ = v_a_5186_;
v___y_5184_ = v_a_5187_;
goto _start;
}
v___jp_5191_:
{
uint8_t v___x_5195_; 
v___x_5195_ = l_Lean_Syntax_isMissing(v_b_5182_);
if (v___x_5195_ == 0)
{
lean_object* v___x_5196_; 
lean_inc_ref(v_mkAppend_5176_);
lean_inc_ref(v___y_5193_);
v___x_5196_ = lean_apply_4(v_mkAppend_5176_, v_b_5182_, v_elem_5192_, v___y_5193_, v___y_5194_);
if (lean_obj_tag(v___x_5196_) == 0)
{
lean_object* v_a_5197_; lean_object* v_a_5198_; 
v_a_5197_ = lean_ctor_get(v___x_5196_, 0);
lean_inc(v_a_5197_);
v_a_5198_ = lean_ctor_get(v___x_5196_, 1);
lean_inc(v_a_5198_);
lean_dec_ref_known(v___x_5196_, 2);
v_a_5186_ = v_a_5197_;
v_a_5187_ = v_a_5198_;
goto v___jp_5185_;
}
else
{
lean_dec_ref(v_mkLit_5178_);
lean_dec_ref(v_mkElem_5177_);
lean_dec_ref(v_mkAppend_5176_);
return v___x_5196_;
}
}
else
{
lean_dec(v_b_5182_);
v_a_5186_ = v_elem_5192_;
v_a_5187_ = v___y_5194_;
goto v___jp_5185_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0___boxed(lean_object* v_mkAppend_5227_, lean_object* v_mkElem_5228_, lean_object* v_mkLit_5229_, lean_object* v_as_5230_, lean_object* v_sz_5231_, lean_object* v_i_5232_, lean_object* v_b_5233_, lean_object* v___y_5234_, lean_object* v___y_5235_){
_start:
{
size_t v_sz_boxed_5236_; size_t v_i_boxed_5237_; lean_object* v_res_5238_; 
v_sz_boxed_5236_ = lean_unbox_usize(v_sz_5231_);
lean_dec(v_sz_5231_);
v_i_boxed_5237_ = lean_unbox_usize(v_i_5232_);
lean_dec(v_i_5232_);
v_res_5238_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(v_mkAppend_5227_, v_mkElem_5228_, v_mkLit_5229_, v_as_5230_, v_sz_boxed_5236_, v_i_boxed_5237_, v_b_5233_, v___y_5234_, v___y_5235_);
lean_dec_ref(v___y_5234_);
lean_dec_ref(v_as_5230_);
return v_res_5238_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks(lean_object* v_chunks_5239_, lean_object* v_mkAppend_5240_, lean_object* v_mkElem_5241_, lean_object* v_mkLit_5242_, lean_object* v_a_5243_, lean_object* v_a_5244_){
_start:
{
lean_object* v_result_5245_; size_t v_sz_5246_; size_t v___x_5247_; lean_object* v___x_5248_; 
v_result_5245_ = lean_box(0);
v_sz_5246_ = lean_array_size(v_chunks_5239_);
v___x_5247_ = ((size_t)0ULL);
lean_inc_ref(v_mkLit_5242_);
v___x_5248_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_TSyntax_expandInterpolatedStrChunks_spec__0(v_mkAppend_5240_, v_mkElem_5241_, v_mkLit_5242_, v_chunks_5239_, v_sz_5246_, v___x_5247_, v_result_5245_, v_a_5243_, v_a_5244_);
if (lean_obj_tag(v___x_5248_) == 0)
{
lean_object* v_a_5249_; lean_object* v_a_5250_; uint8_t v___x_5251_; 
v_a_5249_ = lean_ctor_get(v___x_5248_, 0);
v_a_5250_ = lean_ctor_get(v___x_5248_, 1);
v___x_5251_ = l_Lean_Syntax_isMissing(v_a_5249_);
if (v___x_5251_ == 0)
{
lean_dec_ref(v_mkLit_5242_);
return v___x_5248_;
}
else
{
lean_object* v___x_5252_; lean_object* v___x_5253_; 
lean_inc(v_a_5250_);
lean_dec_ref_known(v___x_5248_, 2);
v___x_5252_ = ((lean_object*)(l_Lean_versionString___closed__0));
lean_inc_ref(v_a_5243_);
v___x_5253_ = lean_apply_3(v_mkLit_5242_, v___x_5252_, v_a_5243_, v_a_5250_);
return v___x_5253_;
}
}
else
{
lean_dec_ref(v_mkLit_5242_);
return v___x_5248_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStrChunks___boxed(lean_object* v_chunks_5254_, lean_object* v_mkAppend_5255_, lean_object* v_mkElem_5256_, lean_object* v_mkLit_5257_, lean_object* v_a_5258_, lean_object* v_a_5259_){
_start:
{
lean_object* v_res_5260_; 
v_res_5260_ = l_Lean_TSyntax_expandInterpolatedStrChunks(v_chunks_5254_, v_mkAppend_5255_, v_mkElem_5256_, v_mkLit_5257_, v_a_5258_, v_a_5259_);
lean_dec_ref(v_a_5258_);
lean_dec_ref(v_chunks_5254_);
return v_res_5260_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0(lean_object* v_a_5265_, lean_object* v_b_5266_, lean_object* v___y_5267_, lean_object* v___y_5268_){
_start:
{
lean_object* v_ref_5269_; uint8_t v___x_5270_; lean_object* v___x_5271_; lean_object* v___x_5272_; lean_object* v___x_5273_; lean_object* v___x_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; 
v_ref_5269_ = lean_ctor_get(v___y_5267_, 5);
v___x_5270_ = 0;
v___x_5271_ = l_Lean_SourceInfo_fromRef(v_ref_5269_, v___x_5270_);
v___x_5272_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__1));
v___x_5273_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___lam__0___closed__2));
lean_inc(v___x_5271_);
v___x_5274_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5274_, 0, v___x_5271_);
lean_ctor_set(v___x_5274_, 1, v___x_5273_);
v___x_5275_ = l_Lean_Syntax_node3(v___x_5271_, v___x_5272_, v_a_5265_, v___x_5274_, v_b_5266_);
v___x_5276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5276_, 0, v___x_5275_);
lean_ctor_set(v___x_5276_, 1, v___y_5268_);
return v___x_5276_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__0___boxed(lean_object* v_a_5277_, lean_object* v_b_5278_, lean_object* v___y_5279_, lean_object* v___y_5280_){
_start:
{
lean_object* v_res_5281_; 
v_res_5281_ = l_Lean_TSyntax_expandInterpolatedStr___lam__0(v_a_5277_, v_b_5278_, v___y_5279_, v___y_5280_);
lean_dec_ref(v___y_5279_);
return v_res_5281_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1(lean_object* v_ofInterpFn_5282_, lean_object* v_a_5283_, lean_object* v___y_5284_, lean_object* v___y_5285_){
_start:
{
lean_object* v_ref_5286_; uint8_t v___x_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; lean_object* v___x_5290_; lean_object* v___x_5291_; lean_object* v___x_5292_; lean_object* v___x_5293_; 
v_ref_5286_ = lean_ctor_get(v___y_5284_, 5);
v___x_5287_ = 0;
v___x_5288_ = l_Lean_SourceInfo_fromRef(v_ref_5286_, v___x_5287_);
v___x_5289_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_5290_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
lean_inc(v___x_5288_);
v___x_5291_ = l_Lean_Syntax_node1(v___x_5288_, v___x_5290_, v_a_5283_);
v___x_5292_ = l_Lean_Syntax_node2(v___x_5288_, v___x_5289_, v_ofInterpFn_5282_, v___x_5291_);
v___x_5293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5293_, 0, v___x_5292_);
lean_ctor_set(v___x_5293_, 1, v___y_5285_);
return v___x_5293_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed(lean_object* v_ofInterpFn_5294_, lean_object* v_a_5295_, lean_object* v___y_5296_, lean_object* v___y_5297_){
_start:
{
lean_object* v_res_5298_; 
v_res_5298_ = l_Lean_TSyntax_expandInterpolatedStr___lam__1(v_ofInterpFn_5294_, v_a_5295_, v___y_5296_, v___y_5297_);
lean_dec_ref(v___y_5296_);
return v_res_5298_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2(lean_object* v_ofLitFn_5299_, lean_object* v_s_5300_, lean_object* v___y_5301_, lean_object* v___y_5302_){
_start:
{
lean_object* v_ref_5303_; uint8_t v___x_5304_; lean_object* v___x_5305_; lean_object* v___x_5306_; lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; lean_object* v___x_5310_; lean_object* v___x_5311_; lean_object* v___x_5312_; 
v_ref_5303_ = lean_ctor_get(v___y_5301_, 5);
v___x_5304_ = 0;
v___x_5305_ = l_Lean_SourceInfo_fromRef(v_ref_5303_, v___x_5304_);
v___x_5306_ = ((lean_object*)(l_Lean_Syntax_mkApp___closed__1));
v___x_5307_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_5308_ = lean_box(2);
v___x_5309_ = l_Lean_Syntax_mkStrLit(v_s_5300_, v___x_5308_);
lean_inc(v___x_5305_);
v___x_5310_ = l_Lean_Syntax_node1(v___x_5305_, v___x_5307_, v___x_5309_);
v___x_5311_ = l_Lean_Syntax_node2(v___x_5305_, v___x_5306_, v_ofLitFn_5299_, v___x_5310_);
v___x_5312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5312_, 0, v___x_5311_);
lean_ctor_set(v___x_5312_, 1, v___y_5302_);
return v___x_5312_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed(lean_object* v_ofLitFn_5313_, lean_object* v_s_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_){
_start:
{
lean_object* v_res_5317_; 
v_res_5317_ = l_Lean_TSyntax_expandInterpolatedStr___lam__2(v_ofLitFn_5313_, v_s_5314_, v___y_5315_, v___y_5316_);
lean_dec_ref(v___y_5315_);
return v_res_5317_;
}
}
static lean_object* _init_l_Lean_TSyntax_expandInterpolatedStr___closed__8(void){
_start:
{
lean_object* v___x_5335_; lean_object* v___x_5336_; 
v___x_5335_ = ((lean_object*)(l_Lean_versionString___closed__0));
v___x_5336_ = l_String_toRawSubstring_x27(v___x_5335_);
return v___x_5336_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr(lean_object* v_interpStr_5357_, lean_object* v_type_5358_, lean_object* v_ofInterpFn_5359_, lean_object* v_ofLitFn_5360_, lean_object* v_a_5361_, lean_object* v_a_5362_){
_start:
{
lean_object* v___f_5363_; lean_object* v___f_5364_; lean_object* v___f_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; 
v___f_5363_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__0));
v___f_5364_ = lean_alloc_closure((void*)(l_Lean_TSyntax_expandInterpolatedStr___lam__1___boxed), 4, 1);
lean_closure_set(v___f_5364_, 0, v_ofInterpFn_5359_);
v___f_5365_ = lean_alloc_closure((void*)(l_Lean_TSyntax_expandInterpolatedStr___lam__2___boxed), 4, 1);
lean_closure_set(v___f_5365_, 0, v_ofLitFn_5360_);
v___x_5366_ = l_Lean_Syntax_getArgs(v_interpStr_5357_);
v___x_5367_ = l_Lean_TSyntax_expandInterpolatedStrChunks(v___x_5366_, v___f_5363_, v___f_5364_, v___f_5365_, v_a_5361_, v_a_5362_);
lean_dec_ref(v___x_5366_);
if (lean_obj_tag(v___x_5367_) == 0)
{
lean_object* v_a_5368_; lean_object* v_a_5369_; lean_object* v___x_5371_; uint8_t v_isShared_5372_; uint8_t v_isSharedCheck_5400_; 
v_a_5368_ = lean_ctor_get(v___x_5367_, 0);
v_a_5369_ = lean_ctor_get(v___x_5367_, 1);
v_isSharedCheck_5400_ = !lean_is_exclusive(v___x_5367_);
if (v_isSharedCheck_5400_ == 0)
{
v___x_5371_ = v___x_5367_;
v_isShared_5372_ = v_isSharedCheck_5400_;
goto v_resetjp_5370_;
}
else
{
lean_inc(v_a_5369_);
lean_inc(v_a_5368_);
lean_dec(v___x_5367_);
v___x_5371_ = lean_box(0);
v_isShared_5372_ = v_isSharedCheck_5400_;
goto v_resetjp_5370_;
}
v_resetjp_5370_:
{
lean_object* v_quotContext_5373_; lean_object* v_currMacroScope_5374_; lean_object* v_ref_5375_; uint8_t v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5395_; lean_object* v___x_5396_; lean_object* v___x_5398_; 
v_quotContext_5373_ = lean_ctor_get(v_a_5361_, 1);
v_currMacroScope_5374_ = lean_ctor_get(v_a_5361_, 2);
v_ref_5375_ = lean_ctor_get(v_a_5361_, 5);
v___x_5376_ = 0;
v___x_5377_ = l_Lean_SourceInfo_fromRef(v_ref_5375_, v___x_5376_);
v___x_5378_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__2));
v___x_5379_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__4));
v___x_5380_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__5));
lean_inc_n(v___x_5377_, 7);
v___x_5381_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5381_, 0, v___x_5377_);
lean_ctor_set(v___x_5381_, 1, v___x_5380_);
v___x_5382_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__7));
v___x_5383_ = lean_obj_once(&l_Lean_TSyntax_expandInterpolatedStr___closed__8, &l_Lean_TSyntax_expandInterpolatedStr___closed__8_once, _init_l_Lean_TSyntax_expandInterpolatedStr___closed__8);
v___x_5384_ = lean_box(0);
lean_inc(v_currMacroScope_5374_);
lean_inc(v_quotContext_5373_);
v___x_5385_ = l_Lean_addMacroScope(v_quotContext_5373_, v___x_5384_, v_currMacroScope_5374_);
v___x_5386_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__16));
v___x_5387_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5387_, 0, v___x_5377_);
lean_ctor_set(v___x_5387_, 1, v___x_5383_);
lean_ctor_set(v___x_5387_, 2, v___x_5385_);
lean_ctor_set(v___x_5387_, 3, v___x_5386_);
v___x_5388_ = l_Lean_Syntax_node1(v___x_5377_, v___x_5382_, v___x_5387_);
v___x_5389_ = l_Lean_Syntax_node2(v___x_5377_, v___x_5379_, v___x_5381_, v___x_5388_);
v___x_5390_ = ((lean_object*)(l_Lean_toolchain___closed__0));
v___x_5391_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5391_, 0, v___x_5377_);
lean_ctor_set(v___x_5391_, 1, v___x_5390_);
v___x_5392_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_5393_ = l_Lean_Syntax_node1(v___x_5377_, v___x_5392_, v_type_5358_);
v___x_5394_ = ((lean_object*)(l_Lean_TSyntax_expandInterpolatedStr___closed__17));
v___x_5395_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5395_, 0, v___x_5377_);
lean_ctor_set(v___x_5395_, 1, v___x_5394_);
v___x_5396_ = l_Lean_Syntax_node5(v___x_5377_, v___x_5378_, v___x_5389_, v_a_5368_, v___x_5391_, v___x_5393_, v___x_5395_);
if (v_isShared_5372_ == 0)
{
lean_ctor_set(v___x_5371_, 0, v___x_5396_);
v___x_5398_ = v___x_5371_;
goto v_reusejp_5397_;
}
else
{
lean_object* v_reuseFailAlloc_5399_; 
v_reuseFailAlloc_5399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5399_, 0, v___x_5396_);
lean_ctor_set(v_reuseFailAlloc_5399_, 1, v_a_5369_);
v___x_5398_ = v_reuseFailAlloc_5399_;
goto v_reusejp_5397_;
}
v_reusejp_5397_:
{
return v___x_5398_;
}
}
}
else
{
lean_object* v_a_5401_; lean_object* v_a_5402_; lean_object* v___x_5404_; uint8_t v_isShared_5405_; uint8_t v_isSharedCheck_5409_; 
lean_dec(v_type_5358_);
v_a_5401_ = lean_ctor_get(v___x_5367_, 0);
v_a_5402_ = lean_ctor_get(v___x_5367_, 1);
v_isSharedCheck_5409_ = !lean_is_exclusive(v___x_5367_);
if (v_isSharedCheck_5409_ == 0)
{
v___x_5404_ = v___x_5367_;
v_isShared_5405_ = v_isSharedCheck_5409_;
goto v_resetjp_5403_;
}
else
{
lean_inc(v_a_5402_);
lean_inc(v_a_5401_);
lean_dec(v___x_5367_);
v___x_5404_ = lean_box(0);
v_isShared_5405_ = v_isSharedCheck_5409_;
goto v_resetjp_5403_;
}
v_resetjp_5403_:
{
lean_object* v___x_5407_; 
if (v_isShared_5405_ == 0)
{
v___x_5407_ = v___x_5404_;
goto v_reusejp_5406_;
}
else
{
lean_object* v_reuseFailAlloc_5408_; 
v_reuseFailAlloc_5408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5408_, 0, v_a_5401_);
lean_ctor_set(v_reuseFailAlloc_5408_, 1, v_a_5402_);
v___x_5407_ = v_reuseFailAlloc_5408_;
goto v_reusejp_5406_;
}
v_reusejp_5406_:
{
return v___x_5407_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_expandInterpolatedStr___boxed(lean_object* v_interpStr_5410_, lean_object* v_type_5411_, lean_object* v_ofInterpFn_5412_, lean_object* v_ofLitFn_5413_, lean_object* v_a_5414_, lean_object* v_a_5415_){
_start:
{
lean_object* v_res_5416_; 
v_res_5416_ = l_Lean_TSyntax_expandInterpolatedStr(v_interpStr_5410_, v_type_5411_, v_ofInterpFn_5412_, v_ofLitFn_5413_, v_a_5414_, v_a_5415_);
lean_dec_ref(v_a_5414_);
lean_dec(v_interpStr_5410_);
return v_res_5416_;
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString(lean_object* v_stx_5417_){
_start:
{
lean_object* v___x_5418_; lean_object* v___x_5419_; 
v___x_5418_ = lean_unsigned_to_nat(1u);
v___x_5419_ = l_Lean_Syntax_getArg(v_stx_5417_, v___x_5418_);
if (lean_obj_tag(v___x_5419_) == 1)
{
lean_object* v_kind_5420_; 
v_kind_5420_ = lean_ctor_get(v___x_5419_, 1);
lean_inc(v_kind_5420_);
if (lean_obj_tag(v_kind_5420_) == 1)
{
lean_object* v_pre_5421_; 
v_pre_5421_ = lean_ctor_get(v_kind_5420_, 0);
lean_inc(v_pre_5421_);
if (lean_obj_tag(v_pre_5421_) == 1)
{
lean_object* v_pre_5422_; 
v_pre_5422_ = lean_ctor_get(v_pre_5421_, 0);
lean_inc(v_pre_5422_);
if (lean_obj_tag(v_pre_5422_) == 1)
{
lean_object* v_pre_5423_; 
v_pre_5423_ = lean_ctor_get(v_pre_5422_, 0);
lean_inc(v_pre_5423_);
if (lean_obj_tag(v_pre_5423_) == 1)
{
lean_object* v_pre_5424_; 
v_pre_5424_ = lean_ctor_get(v_pre_5423_, 0);
if (lean_obj_tag(v_pre_5424_) == 0)
{
lean_object* v_args_5425_; lean_object* v_str_5426_; lean_object* v_str_5427_; lean_object* v_str_5428_; lean_object* v_str_5429_; lean_object* v___x_5430_; uint8_t v___x_5431_; 
v_args_5425_ = lean_ctor_get(v___x_5419_, 2);
lean_inc_ref(v_args_5425_);
lean_dec_ref_known(v___x_5419_, 3);
v_str_5426_ = lean_ctor_get(v_kind_5420_, 1);
lean_inc_ref(v_str_5426_);
lean_dec_ref_known(v_kind_5420_, 2);
v_str_5427_ = lean_ctor_get(v_pre_5421_, 1);
lean_inc_ref(v_str_5427_);
lean_dec_ref_known(v_pre_5421_, 2);
v_str_5428_ = lean_ctor_get(v_pre_5422_, 1);
lean_inc_ref(v_str_5428_);
lean_dec_ref_known(v_pre_5422_, 2);
v_str_5429_ = lean_ctor_get(v_pre_5423_, 1);
lean_inc_ref(v_str_5429_);
lean_dec_ref_known(v_pre_5423_, 2);
v___x_5430_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__0));
v___x_5431_ = lean_string_dec_eq(v_str_5429_, v___x_5430_);
lean_dec_ref(v_str_5429_);
if (v___x_5431_ == 0)
{
lean_object* v___x_5432_; 
lean_dec_ref(v_str_5428_);
lean_dec_ref(v_str_5427_);
lean_dec_ref(v_str_5426_);
lean_dec_ref(v_args_5425_);
v___x_5432_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5432_;
}
else
{
lean_object* v___x_5433_; uint8_t v___x_5434_; 
v___x_5433_ = ((lean_object*)(l_Lean_expandMacros___lam__0___closed__1));
v___x_5434_ = lean_string_dec_eq(v_str_5428_, v___x_5433_);
lean_dec_ref(v_str_5428_);
if (v___x_5434_ == 0)
{
lean_object* v___x_5435_; 
lean_dec_ref(v_str_5427_);
lean_dec_ref(v_str_5426_);
lean_dec_ref(v_args_5425_);
v___x_5435_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5435_;
}
else
{
lean_object* v___x_5436_; uint8_t v___x_5437_; 
v___x_5436_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__0));
v___x_5437_ = lean_string_dec_eq(v_str_5427_, v___x_5436_);
lean_dec_ref(v_str_5427_);
if (v___x_5437_ == 0)
{
lean_object* v___x_5438_; 
lean_dec_ref(v_str_5426_);
lean_dec_ref(v_args_5425_);
v___x_5438_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5438_;
}
else
{
lean_object* v___x_5439_; uint8_t v___x_5440_; 
v___x_5439_ = ((lean_object*)(l_Lean_mkMarkdownDocCommentFrom___closed__1));
v___x_5440_ = lean_string_dec_eq(v_str_5426_, v___x_5439_);
lean_dec_ref(v_str_5426_);
if (v___x_5440_ == 0)
{
lean_object* v___x_5441_; 
lean_dec_ref(v_args_5425_);
v___x_5441_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5441_;
}
else
{
lean_object* v___x_5442_; lean_object* v___x_5443_; uint8_t v___x_5444_; 
v___x_5442_ = lean_array_get_size(v_args_5425_);
v___x_5443_ = lean_unsigned_to_nat(2u);
v___x_5444_ = lean_nat_dec_eq(v___x_5442_, v___x_5443_);
if (v___x_5444_ == 0)
{
lean_object* v___x_5445_; 
lean_dec_ref(v_args_5425_);
v___x_5445_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5445_;
}
else
{
lean_object* v___x_5446_; lean_object* v___x_5447_; 
v___x_5446_ = lean_unsigned_to_nat(0u);
v___x_5447_ = lean_array_fget(v_args_5425_, v___x_5446_);
lean_dec_ref(v_args_5425_);
if (lean_obj_tag(v___x_5447_) == 2)
{
lean_object* v_val_5448_; 
v_val_5448_ = lean_ctor_get(v___x_5447_, 1);
lean_inc_ref(v_val_5448_);
lean_dec_ref_known(v___x_5447_, 2);
return v_val_5448_;
}
else
{
lean_object* v___x_5449_; 
lean_dec(v___x_5447_);
v___x_5449_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5449_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_5450_; 
lean_dec_ref_known(v_pre_5423_, 2);
lean_dec_ref_known(v_pre_5422_, 2);
lean_dec_ref_known(v_pre_5421_, 2);
lean_dec_ref_known(v_kind_5420_, 2);
lean_dec_ref_known(v___x_5419_, 3);
v___x_5450_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5450_;
}
}
else
{
lean_object* v___x_5451_; 
lean_dec(v_pre_5423_);
lean_dec_ref_known(v_pre_5422_, 2);
lean_dec_ref_known(v_pre_5421_, 2);
lean_dec_ref_known(v_kind_5420_, 2);
lean_dec_ref_known(v___x_5419_, 3);
v___x_5451_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5451_;
}
}
else
{
lean_object* v___x_5452_; 
lean_dec_ref_known(v_pre_5421_, 2);
lean_dec(v_pre_5422_);
lean_dec_ref_known(v_kind_5420_, 2);
lean_dec_ref_known(v___x_5419_, 3);
v___x_5452_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5452_;
}
}
else
{
lean_object* v___x_5453_; 
lean_dec(v_pre_5421_);
lean_dec_ref_known(v_kind_5420_, 2);
lean_dec_ref_known(v___x_5419_, 3);
v___x_5453_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5453_;
}
}
else
{
lean_object* v___x_5454_; 
lean_dec_ref_known(v___x_5419_, 3);
lean_dec(v_kind_5420_);
v___x_5454_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5454_;
}
}
else
{
lean_object* v___x_5455_; 
lean_dec(v___x_5419_);
v___x_5455_ = ((lean_object*)(l_Lean_versionString___closed__0));
return v___x_5455_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TSyntax_getDocString___boxed(lean_object* v_stx_5456_){
_start:
{
lean_object* v_res_5457_; 
v_res_5457_ = l_Lean_TSyntax_getDocString(v_stx_5456_);
lean_dec(v_stx_5456_);
return v_res_5457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr(uint8_t v_x_5476_, lean_object* v_prec_5477_){
_start:
{
lean_object* v___y_5479_; lean_object* v___y_5486_; lean_object* v___y_5493_; lean_object* v___y_5500_; lean_object* v___y_5507_; lean_object* v___y_5514_; 
switch(v_x_5476_)
{
case 0:
{
lean_object* v___x_5520_; uint8_t v___x_5521_; 
v___x_5520_ = lean_unsigned_to_nat(1024u);
v___x_5521_ = lean_nat_dec_le(v___x_5520_, v_prec_5477_);
if (v___x_5521_ == 0)
{
lean_object* v___x_5522_; 
v___x_5522_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5479_ = v___x_5522_;
goto v___jp_5478_;
}
else
{
lean_object* v___x_5523_; 
v___x_5523_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5479_ = v___x_5523_;
goto v___jp_5478_;
}
}
case 1:
{
lean_object* v___x_5524_; uint8_t v___x_5525_; 
v___x_5524_ = lean_unsigned_to_nat(1024u);
v___x_5525_ = lean_nat_dec_le(v___x_5524_, v_prec_5477_);
if (v___x_5525_ == 0)
{
lean_object* v___x_5526_; 
v___x_5526_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5486_ = v___x_5526_;
goto v___jp_5485_;
}
else
{
lean_object* v___x_5527_; 
v___x_5527_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5486_ = v___x_5527_;
goto v___jp_5485_;
}
}
case 2:
{
lean_object* v___x_5528_; uint8_t v___x_5529_; 
v___x_5528_ = lean_unsigned_to_nat(1024u);
v___x_5529_ = lean_nat_dec_le(v___x_5528_, v_prec_5477_);
if (v___x_5529_ == 0)
{
lean_object* v___x_5530_; 
v___x_5530_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5493_ = v___x_5530_;
goto v___jp_5492_;
}
else
{
lean_object* v___x_5531_; 
v___x_5531_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5493_ = v___x_5531_;
goto v___jp_5492_;
}
}
case 3:
{
lean_object* v___x_5532_; uint8_t v___x_5533_; 
v___x_5532_ = lean_unsigned_to_nat(1024u);
v___x_5533_ = lean_nat_dec_le(v___x_5532_, v_prec_5477_);
if (v___x_5533_ == 0)
{
lean_object* v___x_5534_; 
v___x_5534_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5500_ = v___x_5534_;
goto v___jp_5499_;
}
else
{
lean_object* v___x_5535_; 
v___x_5535_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5500_ = v___x_5535_;
goto v___jp_5499_;
}
}
case 4:
{
lean_object* v___x_5536_; uint8_t v___x_5537_; 
v___x_5536_ = lean_unsigned_to_nat(1024u);
v___x_5537_ = lean_nat_dec_le(v___x_5536_, v_prec_5477_);
if (v___x_5537_ == 0)
{
lean_object* v___x_5538_; 
v___x_5538_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5507_ = v___x_5538_;
goto v___jp_5506_;
}
else
{
lean_object* v___x_5539_; 
v___x_5539_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5507_ = v___x_5539_;
goto v___jp_5506_;
}
}
default: 
{
lean_object* v___x_5540_; uint8_t v___x_5541_; 
v___x_5540_ = lean_unsigned_to_nat(1024u);
v___x_5541_ = lean_nat_dec_le(v___x_5540_, v_prec_5477_);
if (v___x_5541_ == 0)
{
lean_object* v___x_5542_; 
v___x_5542_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5514_ = v___x_5542_;
goto v___jp_5513_;
}
else
{
lean_object* v___x_5543_; 
v___x_5543_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5514_ = v___x_5543_;
goto v___jp_5513_;
}
}
}
v___jp_5478_:
{
lean_object* v___x_5480_; lean_object* v___x_5481_; uint8_t v___x_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; 
v___x_5480_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__1));
lean_inc(v___y_5479_);
v___x_5481_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5481_, 0, v___y_5479_);
lean_ctor_set(v___x_5481_, 1, v___x_5480_);
v___x_5482_ = 0;
v___x_5483_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5483_, 0, v___x_5481_);
lean_ctor_set_uint8(v___x_5483_, sizeof(void*)*1, v___x_5482_);
v___x_5484_ = l_Repr_addAppParen(v___x_5483_, v_prec_5477_);
return v___x_5484_;
}
v___jp_5485_:
{
lean_object* v___x_5487_; lean_object* v___x_5488_; uint8_t v___x_5489_; lean_object* v___x_5490_; lean_object* v___x_5491_; 
v___x_5487_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__3));
lean_inc(v___y_5486_);
v___x_5488_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5488_, 0, v___y_5486_);
lean_ctor_set(v___x_5488_, 1, v___x_5487_);
v___x_5489_ = 0;
v___x_5490_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5490_, 0, v___x_5488_);
lean_ctor_set_uint8(v___x_5490_, sizeof(void*)*1, v___x_5489_);
v___x_5491_ = l_Repr_addAppParen(v___x_5490_, v_prec_5477_);
return v___x_5491_;
}
v___jp_5492_:
{
lean_object* v___x_5494_; lean_object* v___x_5495_; uint8_t v___x_5496_; lean_object* v___x_5497_; lean_object* v___x_5498_; 
v___x_5494_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__5));
lean_inc(v___y_5493_);
v___x_5495_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5495_, 0, v___y_5493_);
lean_ctor_set(v___x_5495_, 1, v___x_5494_);
v___x_5496_ = 0;
v___x_5497_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5497_, 0, v___x_5495_);
lean_ctor_set_uint8(v___x_5497_, sizeof(void*)*1, v___x_5496_);
v___x_5498_ = l_Repr_addAppParen(v___x_5497_, v_prec_5477_);
return v___x_5498_;
}
v___jp_5499_:
{
lean_object* v___x_5501_; lean_object* v___x_5502_; uint8_t v___x_5503_; lean_object* v___x_5504_; lean_object* v___x_5505_; 
v___x_5501_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__7));
lean_inc(v___y_5500_);
v___x_5502_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5502_, 0, v___y_5500_);
lean_ctor_set(v___x_5502_, 1, v___x_5501_);
v___x_5503_ = 0;
v___x_5504_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5504_, 0, v___x_5502_);
lean_ctor_set_uint8(v___x_5504_, sizeof(void*)*1, v___x_5503_);
v___x_5505_ = l_Repr_addAppParen(v___x_5504_, v_prec_5477_);
return v___x_5505_;
}
v___jp_5506_:
{
lean_object* v___x_5508_; lean_object* v___x_5509_; uint8_t v___x_5510_; lean_object* v___x_5511_; lean_object* v___x_5512_; 
v___x_5508_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__9));
lean_inc(v___y_5507_);
v___x_5509_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5509_, 0, v___y_5507_);
lean_ctor_set(v___x_5509_, 1, v___x_5508_);
v___x_5510_ = 0;
v___x_5511_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5511_, 0, v___x_5509_);
lean_ctor_set_uint8(v___x_5511_, sizeof(void*)*1, v___x_5510_);
v___x_5512_ = l_Repr_addAppParen(v___x_5511_, v_prec_5477_);
return v___x_5512_;
}
v___jp_5513_:
{
lean_object* v___x_5515_; lean_object* v___x_5516_; uint8_t v___x_5517_; lean_object* v___x_5518_; lean_object* v___x_5519_; 
v___x_5515_ = ((lean_object*)(l_Lean_Meta_instReprTransparencyMode_repr___closed__11));
lean_inc(v___y_5514_);
v___x_5516_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5516_, 0, v___y_5514_);
lean_ctor_set(v___x_5516_, 1, v___x_5515_);
v___x_5517_ = 0;
v___x_5518_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5518_, 0, v___x_5516_);
lean_ctor_set_uint8(v___x_5518_, sizeof(void*)*1, v___x_5517_);
v___x_5519_ = l_Repr_addAppParen(v___x_5518_, v_prec_5477_);
return v___x_5519_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprTransparencyMode_repr___boxed(lean_object* v_x_5544_, lean_object* v_prec_5545_){
_start:
{
uint8_t v_x_329__boxed_5546_; lean_object* v_res_5547_; 
v_x_329__boxed_5546_ = lean_unbox(v_x_5544_);
v_res_5547_ = l_Lean_Meta_instReprTransparencyMode_repr(v_x_329__boxed_5546_, v_prec_5545_);
lean_dec(v_prec_5545_);
return v_res_5547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr(uint8_t v_x_5559_, lean_object* v_prec_5560_){
_start:
{
lean_object* v___y_5562_; lean_object* v___y_5569_; lean_object* v___y_5576_; 
switch(v_x_5559_)
{
case 0:
{
lean_object* v___x_5582_; uint8_t v___x_5583_; 
v___x_5582_ = lean_unsigned_to_nat(1024u);
v___x_5583_ = lean_nat_dec_le(v___x_5582_, v_prec_5560_);
if (v___x_5583_ == 0)
{
lean_object* v___x_5584_; 
v___x_5584_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5562_ = v___x_5584_;
goto v___jp_5561_;
}
else
{
lean_object* v___x_5585_; 
v___x_5585_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5562_ = v___x_5585_;
goto v___jp_5561_;
}
}
case 1:
{
lean_object* v___x_5586_; uint8_t v___x_5587_; 
v___x_5586_ = lean_unsigned_to_nat(1024u);
v___x_5587_ = lean_nat_dec_le(v___x_5586_, v_prec_5560_);
if (v___x_5587_ == 0)
{
lean_object* v___x_5588_; 
v___x_5588_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5569_ = v___x_5588_;
goto v___jp_5568_;
}
else
{
lean_object* v___x_5589_; 
v___x_5589_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5569_ = v___x_5589_;
goto v___jp_5568_;
}
}
default: 
{
lean_object* v___x_5590_; uint8_t v___x_5591_; 
v___x_5590_ = lean_unsigned_to_nat(1024u);
v___x_5591_ = lean_nat_dec_le(v___x_5590_, v_prec_5560_);
if (v___x_5591_ == 0)
{
lean_object* v___x_5592_; 
v___x_5592_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__3, &l_Lean_Syntax_instReprPreresolved_repr___closed__3_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__3);
v___y_5576_ = v___x_5592_;
goto v___jp_5575_;
}
else
{
lean_object* v___x_5593_; 
v___x_5593_ = lean_obj_once(&l_Lean_Syntax_instReprPreresolved_repr___closed__4, &l_Lean_Syntax_instReprPreresolved_repr___closed__4_once, _init_l_Lean_Syntax_instReprPreresolved_repr___closed__4);
v___y_5576_ = v___x_5593_;
goto v___jp_5575_;
}
}
}
v___jp_5561_:
{
lean_object* v___x_5563_; lean_object* v___x_5564_; uint8_t v___x_5565_; lean_object* v___x_5566_; lean_object* v___x_5567_; 
v___x_5563_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__1));
lean_inc(v___y_5562_);
v___x_5564_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5564_, 0, v___y_5562_);
lean_ctor_set(v___x_5564_, 1, v___x_5563_);
v___x_5565_ = 0;
v___x_5566_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5566_, 0, v___x_5564_);
lean_ctor_set_uint8(v___x_5566_, sizeof(void*)*1, v___x_5565_);
v___x_5567_ = l_Repr_addAppParen(v___x_5566_, v_prec_5560_);
return v___x_5567_;
}
v___jp_5568_:
{
lean_object* v___x_5570_; lean_object* v___x_5571_; uint8_t v___x_5572_; lean_object* v___x_5573_; lean_object* v___x_5574_; 
v___x_5570_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__3));
lean_inc(v___y_5569_);
v___x_5571_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5571_, 0, v___y_5569_);
lean_ctor_set(v___x_5571_, 1, v___x_5570_);
v___x_5572_ = 0;
v___x_5573_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5573_, 0, v___x_5571_);
lean_ctor_set_uint8(v___x_5573_, sizeof(void*)*1, v___x_5572_);
v___x_5574_ = l_Repr_addAppParen(v___x_5573_, v_prec_5560_);
return v___x_5574_;
}
v___jp_5575_:
{
lean_object* v___x_5577_; lean_object* v___x_5578_; uint8_t v___x_5579_; lean_object* v___x_5580_; lean_object* v___x_5581_; 
v___x_5577_ = ((lean_object*)(l_Lean_Meta_instReprEtaStructMode_repr___closed__5));
lean_inc(v___y_5576_);
v___x_5578_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5578_, 0, v___y_5576_);
lean_ctor_set(v___x_5578_, 1, v___x_5577_);
v___x_5579_ = 0;
v___x_5580_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5580_, 0, v___x_5578_);
lean_ctor_set_uint8(v___x_5580_, sizeof(void*)*1, v___x_5579_);
v___x_5581_ = l_Repr_addAppParen(v___x_5580_, v_prec_5560_);
return v___x_5581_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprEtaStructMode_repr___boxed(lean_object* v_x_5594_, lean_object* v_prec_5595_){
_start:
{
uint8_t v_x_167__boxed_5596_; lean_object* v_res_5597_; 
v_x_167__boxed_5596_ = lean_unbox(v_x_5594_);
v_res_5597_ = l_Lean_Meta_instReprEtaStructMode_repr(v_x_167__boxed_5596_, v_prec_5595_);
lean_dec(v_prec_5595_);
return v_res_5597_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_5609_; lean_object* v___x_5610_; 
v___x_5609_ = lean_unsigned_to_nat(8u);
v___x_5610_ = lean_nat_to_int(v___x_5609_);
return v___x_5610_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_5620_; lean_object* v___x_5621_; 
v___x_5620_ = lean_unsigned_to_nat(13u);
v___x_5621_ = lean_nat_to_int(v___x_5620_);
return v___x_5621_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_5631_; lean_object* v___x_5632_; 
v___x_5631_ = lean_unsigned_to_nat(10u);
v___x_5632_ = lean_nat_to_int(v___x_5631_);
return v___x_5632_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21(void){
_start:
{
lean_object* v___x_5636_; lean_object* v___x_5637_; 
v___x_5636_ = lean_unsigned_to_nat(14u);
v___x_5637_ = lean_nat_to_int(v___x_5636_);
return v___x_5637_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24(void){
_start:
{
lean_object* v___x_5641_; lean_object* v___x_5642_; 
v___x_5641_ = lean_unsigned_to_nat(19u);
v___x_5642_ = lean_nat_to_int(v___x_5641_);
return v___x_5642_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27(void){
_start:
{
lean_object* v___x_5646_; lean_object* v___x_5647_; 
v___x_5646_ = lean_unsigned_to_nat(20u);
v___x_5647_ = lean_nat_to_int(v___x_5646_);
return v___x_5647_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32(void){
_start:
{
lean_object* v___x_5654_; lean_object* v___x_5655_; 
v___x_5654_ = lean_unsigned_to_nat(9u);
v___x_5655_ = lean_nat_to_int(v___x_5654_);
return v___x_5655_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37(void){
_start:
{
lean_object* v___x_5662_; lean_object* v___x_5663_; 
v___x_5662_ = lean_unsigned_to_nat(12u);
v___x_5663_ = lean_nat_to_int(v___x_5662_);
return v___x_5663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg(lean_object* v_x_5670_){
_start:
{
uint8_t v_zeta_5671_; uint8_t v_beta_5672_; uint8_t v_eta_5673_; uint8_t v_etaStruct_5674_; uint8_t v_iota_5675_; uint8_t v_proj_5676_; uint8_t v_decide_5677_; uint8_t v_autoUnfold_5678_; uint8_t v_failIfUnchanged_5679_; uint8_t v_unfoldPartialApp_5680_; uint8_t v_zetaDelta_5681_; uint8_t v_index_5682_; uint8_t v_zetaUnused_5683_; uint8_t v_zetaHave_5684_; uint8_t v_locals_5685_; uint8_t v_instances_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; lean_object* v___x_5690_; lean_object* v___x_5691_; lean_object* v___x_5692_; uint8_t v___x_5693_; lean_object* v___x_5694_; lean_object* v___x_5695_; lean_object* v___x_5696_; lean_object* v___x_5697_; lean_object* v___x_5698_; lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; lean_object* v___x_5718_; lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5721_; lean_object* v___x_5722_; lean_object* v___x_5723_; lean_object* v___x_5724_; lean_object* v___x_5725_; lean_object* v___x_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; lean_object* v___x_5731_; lean_object* v___x_5732_; lean_object* v___x_5733_; lean_object* v___x_5734_; lean_object* v___x_5735_; lean_object* v___x_5736_; lean_object* v___x_5737_; lean_object* v___x_5738_; lean_object* v___x_5739_; lean_object* v___x_5740_; lean_object* v___x_5741_; lean_object* v___x_5742_; lean_object* v___x_5743_; lean_object* v___x_5744_; lean_object* v___x_5745_; lean_object* v___x_5746_; lean_object* v___x_5747_; lean_object* v___x_5748_; lean_object* v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5760_; lean_object* v___x_5761_; lean_object* v___x_5762_; lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; lean_object* v___x_5768_; lean_object* v___x_5769_; lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; lean_object* v___x_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; lean_object* v___x_5807_; lean_object* v___x_5808_; lean_object* v___x_5809_; lean_object* v___x_5810_; lean_object* v___x_5811_; lean_object* v___x_5812_; lean_object* v___x_5813_; lean_object* v___x_5814_; lean_object* v___x_5815_; lean_object* v___x_5816_; lean_object* v___x_5817_; lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5822_; lean_object* v___x_5823_; lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; lean_object* v___x_5830_; lean_object* v___x_5831_; lean_object* v___x_5832_; lean_object* v___x_5833_; lean_object* v___x_5834_; lean_object* v___x_5835_; lean_object* v___x_5836_; lean_object* v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5839_; lean_object* v___x_5840_; lean_object* v___x_5841_; lean_object* v___x_5842_; lean_object* v___x_5843_; lean_object* v___x_5844_; lean_object* v___x_5845_; lean_object* v___x_5846_; lean_object* v___x_5847_; 
v_zeta_5671_ = lean_ctor_get_uint8(v_x_5670_, 0);
v_beta_5672_ = lean_ctor_get_uint8(v_x_5670_, 1);
v_eta_5673_ = lean_ctor_get_uint8(v_x_5670_, 2);
v_etaStruct_5674_ = lean_ctor_get_uint8(v_x_5670_, 3);
v_iota_5675_ = lean_ctor_get_uint8(v_x_5670_, 4);
v_proj_5676_ = lean_ctor_get_uint8(v_x_5670_, 5);
v_decide_5677_ = lean_ctor_get_uint8(v_x_5670_, 6);
v_autoUnfold_5678_ = lean_ctor_get_uint8(v_x_5670_, 7);
v_failIfUnchanged_5679_ = lean_ctor_get_uint8(v_x_5670_, 8);
v_unfoldPartialApp_5680_ = lean_ctor_get_uint8(v_x_5670_, 9);
v_zetaDelta_5681_ = lean_ctor_get_uint8(v_x_5670_, 10);
v_index_5682_ = lean_ctor_get_uint8(v_x_5670_, 11);
v_zetaUnused_5683_ = lean_ctor_get_uint8(v_x_5670_, 12);
v_zetaHave_5684_ = lean_ctor_get_uint8(v_x_5670_, 13);
v_locals_5685_ = lean_ctor_get_uint8(v_x_5670_, 14);
v_instances_5686_ = lean_ctor_get_uint8(v_x_5670_, 15);
v___x_5687_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5));
v___x_5688_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__3));
v___x_5689_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__4, &l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4);
v___x_5690_ = lean_unsigned_to_nat(0u);
v___x_5691_ = l_Bool_repr___redArg(v_zeta_5671_);
v___x_5692_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5692_, 0, v___x_5689_);
lean_ctor_set(v___x_5692_, 1, v___x_5691_);
v___x_5693_ = 0;
v___x_5694_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5694_, 0, v___x_5692_);
lean_ctor_set_uint8(v___x_5694_, sizeof(void*)*1, v___x_5693_);
v___x_5695_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5695_, 0, v___x_5688_);
lean_ctor_set(v___x_5695_, 1, v___x_5694_);
v___x_5696_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4));
v___x_5697_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5697_, 0, v___x_5695_);
lean_ctor_set(v___x_5697_, 1, v___x_5696_);
v___x_5698_ = lean_box(1);
v___x_5699_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5699_, 0, v___x_5697_);
lean_ctor_set(v___x_5699_, 1, v___x_5698_);
v___x_5700_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__6));
v___x_5701_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5701_, 0, v___x_5699_);
lean_ctor_set(v___x_5701_, 1, v___x_5700_);
v___x_5702_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5702_, 0, v___x_5701_);
lean_ctor_set(v___x_5702_, 1, v___x_5687_);
v___x_5703_ = l_Bool_repr___redArg(v_beta_5672_);
v___x_5704_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5704_, 0, v___x_5689_);
lean_ctor_set(v___x_5704_, 1, v___x_5703_);
v___x_5705_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5705_, 0, v___x_5704_);
lean_ctor_set_uint8(v___x_5705_, sizeof(void*)*1, v___x_5693_);
v___x_5706_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5706_, 0, v___x_5702_);
lean_ctor_set(v___x_5706_, 1, v___x_5705_);
v___x_5707_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5707_, 0, v___x_5706_);
lean_ctor_set(v___x_5707_, 1, v___x_5696_);
v___x_5708_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5708_, 0, v___x_5707_);
lean_ctor_set(v___x_5708_, 1, v___x_5698_);
v___x_5709_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__8));
v___x_5710_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5710_, 0, v___x_5708_);
lean_ctor_set(v___x_5710_, 1, v___x_5709_);
v___x_5711_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5711_, 0, v___x_5710_);
lean_ctor_set(v___x_5711_, 1, v___x_5687_);
v___x_5712_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_5713_ = l_Bool_repr___redArg(v_eta_5673_);
v___x_5714_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5714_, 0, v___x_5712_);
lean_ctor_set(v___x_5714_, 1, v___x_5713_);
v___x_5715_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5715_, 0, v___x_5714_);
lean_ctor_set_uint8(v___x_5715_, sizeof(void*)*1, v___x_5693_);
v___x_5716_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5716_, 0, v___x_5711_);
lean_ctor_set(v___x_5716_, 1, v___x_5715_);
v___x_5717_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5717_, 0, v___x_5716_);
lean_ctor_set(v___x_5717_, 1, v___x_5696_);
v___x_5718_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5718_, 0, v___x_5717_);
lean_ctor_set(v___x_5718_, 1, v___x_5698_);
v___x_5719_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__10));
v___x_5720_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5720_, 0, v___x_5718_);
lean_ctor_set(v___x_5720_, 1, v___x_5719_);
v___x_5721_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5721_, 0, v___x_5720_);
lean_ctor_set(v___x_5721_, 1, v___x_5687_);
v___x_5722_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11);
v___x_5723_ = l_Lean_Meta_instReprEtaStructMode_repr(v_etaStruct_5674_, v___x_5690_);
v___x_5724_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5724_, 0, v___x_5722_);
lean_ctor_set(v___x_5724_, 1, v___x_5723_);
v___x_5725_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5725_, 0, v___x_5724_);
lean_ctor_set_uint8(v___x_5725_, sizeof(void*)*1, v___x_5693_);
v___x_5726_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5726_, 0, v___x_5721_);
lean_ctor_set(v___x_5726_, 1, v___x_5725_);
v___x_5727_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5727_, 0, v___x_5726_);
lean_ctor_set(v___x_5727_, 1, v___x_5696_);
v___x_5728_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5728_, 0, v___x_5727_);
lean_ctor_set(v___x_5728_, 1, v___x_5698_);
v___x_5729_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__13));
v___x_5730_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5730_, 0, v___x_5728_);
lean_ctor_set(v___x_5730_, 1, v___x_5729_);
v___x_5731_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5731_, 0, v___x_5730_);
lean_ctor_set(v___x_5731_, 1, v___x_5687_);
v___x_5732_ = l_Bool_repr___redArg(v_iota_5675_);
v___x_5733_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5733_, 0, v___x_5689_);
lean_ctor_set(v___x_5733_, 1, v___x_5732_);
v___x_5734_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5734_, 0, v___x_5733_);
lean_ctor_set_uint8(v___x_5734_, sizeof(void*)*1, v___x_5693_);
v___x_5735_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5735_, 0, v___x_5731_);
lean_ctor_set(v___x_5735_, 1, v___x_5734_);
v___x_5736_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5736_, 0, v___x_5735_);
lean_ctor_set(v___x_5736_, 1, v___x_5696_);
v___x_5737_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5737_, 0, v___x_5736_);
lean_ctor_set(v___x_5737_, 1, v___x_5698_);
v___x_5738_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__15));
v___x_5739_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5739_, 0, v___x_5737_);
lean_ctor_set(v___x_5739_, 1, v___x_5738_);
v___x_5740_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5740_, 0, v___x_5739_);
lean_ctor_set(v___x_5740_, 1, v___x_5687_);
v___x_5741_ = l_Bool_repr___redArg(v_proj_5676_);
v___x_5742_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5742_, 0, v___x_5689_);
lean_ctor_set(v___x_5742_, 1, v___x_5741_);
v___x_5743_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5743_, 0, v___x_5742_);
lean_ctor_set_uint8(v___x_5743_, sizeof(void*)*1, v___x_5693_);
v___x_5744_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5744_, 0, v___x_5740_);
lean_ctor_set(v___x_5744_, 1, v___x_5743_);
v___x_5745_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5745_, 0, v___x_5744_);
lean_ctor_set(v___x_5745_, 1, v___x_5696_);
v___x_5746_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5746_, 0, v___x_5745_);
lean_ctor_set(v___x_5746_, 1, v___x_5698_);
v___x_5747_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__17));
v___x_5748_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5748_, 0, v___x_5746_);
lean_ctor_set(v___x_5748_, 1, v___x_5747_);
v___x_5749_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5749_, 0, v___x_5748_);
lean_ctor_set(v___x_5749_, 1, v___x_5687_);
v___x_5750_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__18, &l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18);
v___x_5751_ = l_Bool_repr___redArg(v_decide_5677_);
v___x_5752_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5752_, 0, v___x_5750_);
lean_ctor_set(v___x_5752_, 1, v___x_5751_);
v___x_5753_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5753_, 0, v___x_5752_);
lean_ctor_set_uint8(v___x_5753_, sizeof(void*)*1, v___x_5693_);
v___x_5754_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5754_, 0, v___x_5749_);
lean_ctor_set(v___x_5754_, 1, v___x_5753_);
v___x_5755_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5755_, 0, v___x_5754_);
lean_ctor_set(v___x_5755_, 1, v___x_5696_);
v___x_5756_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5756_, 0, v___x_5755_);
lean_ctor_set(v___x_5756_, 1, v___x_5698_);
v___x_5757_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__20));
v___x_5758_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5758_, 0, v___x_5756_);
lean_ctor_set(v___x_5758_, 1, v___x_5757_);
v___x_5759_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5759_, 0, v___x_5758_);
lean_ctor_set(v___x_5759_, 1, v___x_5687_);
v___x_5760_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__21, &l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21);
v___x_5761_ = l_Bool_repr___redArg(v_autoUnfold_5678_);
v___x_5762_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5762_, 0, v___x_5760_);
lean_ctor_set(v___x_5762_, 1, v___x_5761_);
v___x_5763_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5763_, 0, v___x_5762_);
lean_ctor_set_uint8(v___x_5763_, sizeof(void*)*1, v___x_5693_);
v___x_5764_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5764_, 0, v___x_5759_);
lean_ctor_set(v___x_5764_, 1, v___x_5763_);
v___x_5765_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5765_, 0, v___x_5764_);
lean_ctor_set(v___x_5765_, 1, v___x_5696_);
v___x_5766_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5766_, 0, v___x_5765_);
lean_ctor_set(v___x_5766_, 1, v___x_5698_);
v___x_5767_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__23));
v___x_5768_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5768_, 0, v___x_5766_);
lean_ctor_set(v___x_5768_, 1, v___x_5767_);
v___x_5769_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5769_, 0, v___x_5768_);
lean_ctor_set(v___x_5769_, 1, v___x_5687_);
v___x_5770_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__24, &l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24);
v___x_5771_ = l_Bool_repr___redArg(v_failIfUnchanged_5679_);
v___x_5772_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5772_, 0, v___x_5770_);
lean_ctor_set(v___x_5772_, 1, v___x_5771_);
v___x_5773_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5773_, 0, v___x_5772_);
lean_ctor_set_uint8(v___x_5773_, sizeof(void*)*1, v___x_5693_);
v___x_5774_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5774_, 0, v___x_5769_);
lean_ctor_set(v___x_5774_, 1, v___x_5773_);
v___x_5775_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5775_, 0, v___x_5774_);
lean_ctor_set(v___x_5775_, 1, v___x_5696_);
v___x_5776_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5776_, 0, v___x_5775_);
lean_ctor_set(v___x_5776_, 1, v___x_5698_);
v___x_5777_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__26));
v___x_5778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5778_, 0, v___x_5776_);
lean_ctor_set(v___x_5778_, 1, v___x_5777_);
v___x_5779_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5779_, 0, v___x_5778_);
lean_ctor_set(v___x_5779_, 1, v___x_5687_);
v___x_5780_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__27, &l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27);
v___x_5781_ = l_Bool_repr___redArg(v_unfoldPartialApp_5680_);
v___x_5782_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5782_, 0, v___x_5780_);
lean_ctor_set(v___x_5782_, 1, v___x_5781_);
v___x_5783_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5783_, 0, v___x_5782_);
lean_ctor_set_uint8(v___x_5783_, sizeof(void*)*1, v___x_5693_);
v___x_5784_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5784_, 0, v___x_5779_);
lean_ctor_set(v___x_5784_, 1, v___x_5783_);
v___x_5785_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5785_, 0, v___x_5784_);
lean_ctor_set(v___x_5785_, 1, v___x_5696_);
v___x_5786_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5786_, 0, v___x_5785_);
lean_ctor_set(v___x_5786_, 1, v___x_5698_);
v___x_5787_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__29));
v___x_5788_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5788_, 0, v___x_5786_);
lean_ctor_set(v___x_5788_, 1, v___x_5787_);
v___x_5789_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5789_, 0, v___x_5788_);
lean_ctor_set(v___x_5789_, 1, v___x_5687_);
v___x_5790_ = l_Bool_repr___redArg(v_zetaDelta_5681_);
v___x_5791_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5791_, 0, v___x_5722_);
lean_ctor_set(v___x_5791_, 1, v___x_5790_);
v___x_5792_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5792_, 0, v___x_5791_);
lean_ctor_set_uint8(v___x_5792_, sizeof(void*)*1, v___x_5693_);
v___x_5793_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5793_, 0, v___x_5789_);
lean_ctor_set(v___x_5793_, 1, v___x_5792_);
v___x_5794_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5794_, 0, v___x_5793_);
lean_ctor_set(v___x_5794_, 1, v___x_5696_);
v___x_5795_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5795_, 0, v___x_5794_);
lean_ctor_set(v___x_5795_, 1, v___x_5698_);
v___x_5796_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__31));
v___x_5797_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5797_, 0, v___x_5795_);
lean_ctor_set(v___x_5797_, 1, v___x_5796_);
v___x_5798_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5798_, 0, v___x_5797_);
lean_ctor_set(v___x_5798_, 1, v___x_5687_);
v___x_5799_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__32, &l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32);
v___x_5800_ = l_Bool_repr___redArg(v_index_5682_);
v___x_5801_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5801_, 0, v___x_5799_);
lean_ctor_set(v___x_5801_, 1, v___x_5800_);
v___x_5802_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5802_, 0, v___x_5801_);
lean_ctor_set_uint8(v___x_5802_, sizeof(void*)*1, v___x_5693_);
v___x_5803_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5803_, 0, v___x_5798_);
lean_ctor_set(v___x_5803_, 1, v___x_5802_);
v___x_5804_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5804_, 0, v___x_5803_);
lean_ctor_set(v___x_5804_, 1, v___x_5696_);
v___x_5805_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5805_, 0, v___x_5804_);
lean_ctor_set(v___x_5805_, 1, v___x_5698_);
v___x_5806_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__34));
v___x_5807_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5807_, 0, v___x_5805_);
lean_ctor_set(v___x_5807_, 1, v___x_5806_);
v___x_5808_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5808_, 0, v___x_5807_);
lean_ctor_set(v___x_5808_, 1, v___x_5687_);
v___x_5809_ = l_Bool_repr___redArg(v_zetaUnused_5683_);
v___x_5810_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5810_, 0, v___x_5760_);
lean_ctor_set(v___x_5810_, 1, v___x_5809_);
v___x_5811_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5811_, 0, v___x_5810_);
lean_ctor_set_uint8(v___x_5811_, sizeof(void*)*1, v___x_5693_);
v___x_5812_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5812_, 0, v___x_5808_);
lean_ctor_set(v___x_5812_, 1, v___x_5811_);
v___x_5813_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5813_, 0, v___x_5812_);
lean_ctor_set(v___x_5813_, 1, v___x_5696_);
v___x_5814_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5814_, 0, v___x_5813_);
lean_ctor_set(v___x_5814_, 1, v___x_5698_);
v___x_5815_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__36));
v___x_5816_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5816_, 0, v___x_5814_);
lean_ctor_set(v___x_5816_, 1, v___x_5815_);
v___x_5817_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5817_, 0, v___x_5816_);
lean_ctor_set(v___x_5817_, 1, v___x_5687_);
v___x_5818_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__37, &l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37);
v___x_5819_ = l_Bool_repr___redArg(v_zetaHave_5684_);
v___x_5820_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5820_, 0, v___x_5818_);
lean_ctor_set(v___x_5820_, 1, v___x_5819_);
v___x_5821_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5821_, 0, v___x_5820_);
lean_ctor_set_uint8(v___x_5821_, sizeof(void*)*1, v___x_5693_);
v___x_5822_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5822_, 0, v___x_5817_);
lean_ctor_set(v___x_5822_, 1, v___x_5821_);
v___x_5823_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5823_, 0, v___x_5822_);
lean_ctor_set(v___x_5823_, 1, v___x_5696_);
v___x_5824_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5824_, 0, v___x_5823_);
lean_ctor_set(v___x_5824_, 1, v___x_5698_);
v___x_5825_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__39));
v___x_5826_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5826_, 0, v___x_5824_);
lean_ctor_set(v___x_5826_, 1, v___x_5825_);
v___x_5827_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5827_, 0, v___x_5826_);
lean_ctor_set(v___x_5827_, 1, v___x_5687_);
v___x_5828_ = l_Bool_repr___redArg(v_locals_5685_);
v___x_5829_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5829_, 0, v___x_5750_);
lean_ctor_set(v___x_5829_, 1, v___x_5828_);
v___x_5830_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5830_, 0, v___x_5829_);
lean_ctor_set_uint8(v___x_5830_, sizeof(void*)*1, v___x_5693_);
v___x_5831_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5831_, 0, v___x_5827_);
lean_ctor_set(v___x_5831_, 1, v___x_5830_);
v___x_5832_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5832_, 0, v___x_5831_);
lean_ctor_set(v___x_5832_, 1, v___x_5696_);
v___x_5833_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5833_, 0, v___x_5832_);
lean_ctor_set(v___x_5833_, 1, v___x_5698_);
v___x_5834_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__41));
v___x_5835_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5835_, 0, v___x_5833_);
lean_ctor_set(v___x_5835_, 1, v___x_5834_);
v___x_5836_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5836_, 0, v___x_5835_);
lean_ctor_set(v___x_5836_, 1, v___x_5687_);
v___x_5837_ = l_Bool_repr___redArg(v_instances_5686_);
v___x_5838_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5838_, 0, v___x_5722_);
lean_ctor_set(v___x_5838_, 1, v___x_5837_);
v___x_5839_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5839_, 0, v___x_5838_);
lean_ctor_set_uint8(v___x_5839_, sizeof(void*)*1, v___x_5693_);
v___x_5840_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5840_, 0, v___x_5836_);
lean_ctor_set(v___x_5840_, 1, v___x_5839_);
v___x_5841_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_5842_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_5843_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5843_, 0, v___x_5842_);
lean_ctor_set(v___x_5843_, 1, v___x_5840_);
v___x_5844_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_5845_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5845_, 0, v___x_5843_);
lean_ctor_set(v___x_5845_, 1, v___x_5844_);
v___x_5846_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5846_, 0, v___x_5841_);
lean_ctor_set(v___x_5846_, 1, v___x_5845_);
v___x_5847_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5847_, 0, v___x_5846_);
lean_ctor_set_uint8(v___x_5847_, sizeof(void*)*1, v___x_5693_);
return v___x_5847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___redArg___boxed(lean_object* v_x_5848_){
_start:
{
lean_object* v_res_5849_; 
v_res_5849_ = l_Lean_Meta_instReprConfig_repr___redArg(v_x_5848_);
lean_dec_ref(v_x_5848_);
return v_res_5849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr(lean_object* v_x_5850_, lean_object* v_prec_5851_){
_start:
{
lean_object* v___x_5852_; 
v___x_5852_ = l_Lean_Meta_instReprConfig_repr___redArg(v_x_5850_);
return v___x_5852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig_repr___boxed(lean_object* v_x_5853_, lean_object* v_prec_5854_){
_start:
{
lean_object* v_res_5855_; 
v_res_5855_ = l_Lean_Meta_instReprConfig_repr(v_x_5853_, v_prec_5854_);
lean_dec(v_prec_5854_);
lean_dec_ref(v_x_5853_);
return v_res_5855_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(lean_object* v_x_5863_, lean_object* v_x_5864_){
_start:
{
if (lean_obj_tag(v_x_5863_) == 0)
{
lean_object* v___x_5865_; 
v___x_5865_ = ((lean_object*)(l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__0));
return v___x_5865_;
}
else
{
lean_object* v_val_5866_; lean_object* v___x_5868_; uint8_t v_isShared_5869_; uint8_t v_isSharedCheck_5877_; 
v_val_5866_ = lean_ctor_get(v_x_5863_, 0);
v_isSharedCheck_5877_ = !lean_is_exclusive(v_x_5863_);
if (v_isSharedCheck_5877_ == 0)
{
v___x_5868_ = v_x_5863_;
v_isShared_5869_ = v_isSharedCheck_5877_;
goto v_resetjp_5867_;
}
else
{
lean_inc(v_val_5866_);
lean_dec(v_x_5863_);
v___x_5868_ = lean_box(0);
v_isShared_5869_ = v_isSharedCheck_5877_;
goto v_resetjp_5867_;
}
v_resetjp_5867_:
{
lean_object* v___x_5870_; lean_object* v___x_5871_; lean_object* v___x_5873_; 
v___x_5870_ = ((lean_object*)(l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___closed__2));
v___x_5871_ = l_Nat_reprFast(v_val_5866_);
lean_dec(v_val_5866_);
if (v_isShared_5869_ == 0)
{
lean_ctor_set_tag(v___x_5868_, 3);
lean_ctor_set(v___x_5868_, 0, v___x_5871_);
v___x_5873_ = v___x_5868_;
goto v_reusejp_5872_;
}
else
{
lean_object* v_reuseFailAlloc_5876_; 
v_reuseFailAlloc_5876_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5876_, 0, v___x_5871_);
v___x_5873_ = v_reuseFailAlloc_5876_;
goto v_reusejp_5872_;
}
v_reusejp_5872_:
{
lean_object* v___x_5874_; lean_object* v___x_5875_; 
v___x_5874_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5874_, 0, v___x_5870_);
lean_ctor_set(v___x_5874_, 1, v___x_5873_);
v___x_5875_ = l_Repr_addAppParen(v___x_5874_, v_x_5864_);
return v___x_5875_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0___boxed(lean_object* v_x_5878_, lean_object* v_x_5879_){
_start:
{
lean_object* v_res_5880_; 
v_res_5880_ = l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(v_x_5878_, v_x_5879_);
lean_dec(v_x_5879_);
return v_res_5880_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6(void){
_start:
{
lean_object* v___x_5893_; lean_object* v___x_5894_; 
v___x_5893_ = lean_unsigned_to_nat(21u);
v___x_5894_ = lean_nat_to_int(v___x_5893_);
return v___x_5894_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_5901_; lean_object* v___x_5902_; 
v___x_5901_ = lean_unsigned_to_nat(11u);
v___x_5902_ = lean_nat_to_int(v___x_5901_);
return v___x_5902_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22(void){
_start:
{
lean_object* v___x_5918_; lean_object* v___x_5919_; 
v___x_5918_ = lean_unsigned_to_nat(23u);
v___x_5919_ = lean_nat_to_int(v___x_5918_);
return v___x_5919_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25(void){
_start:
{
lean_object* v___x_5923_; lean_object* v___x_5924_; 
v___x_5923_ = lean_unsigned_to_nat(16u);
v___x_5924_ = lean_nat_to_int(v___x_5923_);
return v___x_5924_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30(void){
_start:
{
lean_object* v___x_5931_; lean_object* v___x_5932_; 
v___x_5931_ = lean_unsigned_to_nat(15u);
v___x_5932_ = lean_nat_to_int(v___x_5931_);
return v___x_5932_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35(void){
_start:
{
lean_object* v___x_5939_; lean_object* v___x_5940_; 
v___x_5939_ = lean_unsigned_to_nat(17u);
v___x_5940_ = lean_nat_to_int(v___x_5939_);
return v___x_5940_;
}
}
static lean_object* _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40(void){
_start:
{
lean_object* v___x_5947_; lean_object* v___x_5948_; 
v___x_5947_ = lean_unsigned_to_nat(18u);
v___x_5948_ = lean_nat_to_int(v___x_5947_);
return v___x_5948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___redArg(lean_object* v_x_5949_){
_start:
{
lean_object* v_maxSteps_5950_; lean_object* v_maxDischargeDepth_5951_; uint8_t v_contextual_5952_; uint8_t v_memoize_5953_; uint8_t v_singlePass_5954_; uint8_t v_zeta_5955_; uint8_t v_beta_5956_; uint8_t v_eta_5957_; uint8_t v_etaStruct_5958_; uint8_t v_iota_5959_; uint8_t v_proj_5960_; uint8_t v_decide_5961_; uint8_t v_arith_5962_; uint8_t v_autoUnfold_5963_; uint8_t v_dsimp_5964_; uint8_t v_failIfUnchanged_5965_; uint8_t v_ground_5966_; uint8_t v_unfoldPartialApp_5967_; uint8_t v_zetaDelta_5968_; uint8_t v_index_5969_; uint8_t v_implicitDefEqProofs_5970_; uint8_t v_zetaUnused_5971_; uint8_t v_catchRuntime_5972_; uint8_t v_zetaHave_5973_; uint8_t v_letToHave_5974_; uint8_t v_congrConsts_5975_; uint8_t v_bitVecOfNat_5976_; uint8_t v_warnExponents_5977_; uint8_t v_suggestions_5978_; lean_object* v_maxSuggestions_5979_; uint8_t v_locals_5980_; uint8_t v_instances_5981_; lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; uint8_t v___x_5988_; lean_object* v___x_5989_; lean_object* v___x_5990_; lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; lean_object* v___x_5999_; lean_object* v___x_6000_; lean_object* v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; lean_object* v___x_6008_; lean_object* v___x_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; lean_object* v___x_6015_; lean_object* v___x_6016_; lean_object* v___x_6017_; lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6020_; lean_object* v___x_6021_; lean_object* v___x_6022_; lean_object* v___x_6023_; lean_object* v___x_6024_; lean_object* v___x_6025_; lean_object* v___x_6026_; lean_object* v___x_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; lean_object* v___x_6033_; lean_object* v___x_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; lean_object* v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6060_; lean_object* v___x_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v___x_6064_; lean_object* v___x_6065_; lean_object* v___x_6066_; lean_object* v___x_6067_; lean_object* v___x_6068_; lean_object* v___x_6069_; lean_object* v___x_6070_; lean_object* v___x_6071_; lean_object* v___x_6072_; lean_object* v___x_6073_; lean_object* v___x_6074_; lean_object* v___x_6075_; lean_object* v___x_6076_; lean_object* v___x_6077_; lean_object* v___x_6078_; lean_object* v___x_6079_; lean_object* v___x_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; lean_object* v___x_6083_; lean_object* v___x_6084_; lean_object* v___x_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; lean_object* v___x_6090_; lean_object* v___x_6091_; lean_object* v___x_6092_; lean_object* v___x_6093_; lean_object* v___x_6094_; lean_object* v___x_6095_; lean_object* v___x_6096_; lean_object* v___x_6097_; lean_object* v___x_6098_; lean_object* v___x_6099_; lean_object* v___x_6100_; lean_object* v___x_6101_; lean_object* v___x_6102_; lean_object* v___x_6103_; lean_object* v___x_6104_; lean_object* v___x_6105_; lean_object* v___x_6106_; lean_object* v___x_6107_; lean_object* v___x_6108_; lean_object* v___x_6109_; lean_object* v___x_6110_; lean_object* v___x_6111_; lean_object* v___x_6112_; lean_object* v___x_6113_; lean_object* v___x_6114_; lean_object* v___x_6115_; lean_object* v___x_6116_; lean_object* v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; lean_object* v___x_6120_; lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6123_; lean_object* v___x_6124_; lean_object* v___x_6125_; lean_object* v___x_6126_; lean_object* v___x_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6130_; lean_object* v___x_6131_; lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; lean_object* v___x_6135_; lean_object* v___x_6136_; lean_object* v___x_6137_; lean_object* v___x_6138_; lean_object* v___x_6139_; lean_object* v___x_6140_; lean_object* v___x_6141_; lean_object* v___x_6142_; lean_object* v___x_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; lean_object* v___x_6149_; lean_object* v___x_6150_; lean_object* v___x_6151_; lean_object* v___x_6152_; lean_object* v___x_6153_; lean_object* v___x_6154_; lean_object* v___x_6155_; lean_object* v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6158_; lean_object* v___x_6159_; lean_object* v___x_6160_; lean_object* v___x_6161_; lean_object* v___x_6162_; lean_object* v___x_6163_; lean_object* v___x_6164_; lean_object* v___x_6165_; lean_object* v___x_6166_; lean_object* v___x_6167_; lean_object* v___x_6168_; lean_object* v___x_6169_; lean_object* v___x_6170_; lean_object* v___x_6171_; lean_object* v___x_6172_; lean_object* v___x_6173_; lean_object* v___x_6174_; lean_object* v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; lean_object* v___x_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; lean_object* v___x_6181_; lean_object* v___x_6182_; lean_object* v___x_6183_; lean_object* v___x_6184_; lean_object* v___x_6185_; lean_object* v___x_6186_; lean_object* v___x_6187_; lean_object* v___x_6188_; lean_object* v___x_6189_; lean_object* v___x_6190_; lean_object* v___x_6191_; lean_object* v___x_6192_; lean_object* v___x_6193_; lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6196_; lean_object* v___x_6197_; lean_object* v___x_6198_; lean_object* v___x_6199_; lean_object* v___x_6200_; lean_object* v___x_6201_; lean_object* v___x_6202_; lean_object* v___x_6203_; lean_object* v___x_6204_; lean_object* v___x_6205_; lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; lean_object* v___x_6216_; lean_object* v___x_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; lean_object* v___x_6220_; lean_object* v___x_6221_; lean_object* v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; lean_object* v___x_6234_; lean_object* v___x_6235_; lean_object* v___x_6236_; lean_object* v___x_6237_; lean_object* v___x_6238_; lean_object* v___x_6239_; lean_object* v___x_6240_; lean_object* v___x_6241_; lean_object* v___x_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; lean_object* v___x_6245_; lean_object* v___x_6246_; lean_object* v___x_6247_; lean_object* v___x_6248_; lean_object* v___x_6249_; lean_object* v___x_6250_; lean_object* v___x_6251_; lean_object* v___x_6252_; lean_object* v___x_6253_; lean_object* v___x_6254_; lean_object* v___x_6255_; lean_object* v___x_6256_; lean_object* v___x_6257_; lean_object* v___x_6258_; lean_object* v___x_6259_; lean_object* v___x_6260_; lean_object* v___x_6261_; lean_object* v___x_6262_; lean_object* v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6265_; lean_object* v___x_6266_; lean_object* v___x_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; lean_object* v___x_6270_; lean_object* v___x_6271_; lean_object* v___x_6272_; lean_object* v___x_6273_; lean_object* v___x_6274_; lean_object* v___x_6275_; lean_object* v___x_6276_; lean_object* v___x_6277_; lean_object* v___x_6278_; lean_object* v___x_6279_; lean_object* v___x_6280_; lean_object* v___x_6281_; lean_object* v___x_6282_; lean_object* v___x_6283_; lean_object* v___x_6284_; lean_object* v___x_6285_; lean_object* v___x_6286_; lean_object* v___x_6287_; lean_object* v___x_6288_; lean_object* v___x_6289_; lean_object* v___x_6290_; lean_object* v___x_6291_; lean_object* v___x_6292_; lean_object* v___x_6293_; lean_object* v___x_6294_; lean_object* v___x_6295_; 
v_maxSteps_5950_ = lean_ctor_get(v_x_5949_, 0);
lean_inc(v_maxSteps_5950_);
v_maxDischargeDepth_5951_ = lean_ctor_get(v_x_5949_, 1);
lean_inc(v_maxDischargeDepth_5951_);
v_contextual_5952_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3);
v_memoize_5953_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 1);
v_singlePass_5954_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 2);
v_zeta_5955_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 3);
v_beta_5956_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 4);
v_eta_5957_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 5);
v_etaStruct_5958_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 6);
v_iota_5959_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 7);
v_proj_5960_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 8);
v_decide_5961_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 9);
v_arith_5962_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 10);
v_autoUnfold_5963_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 11);
v_dsimp_5964_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 12);
v_failIfUnchanged_5965_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 13);
v_ground_5966_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 14);
v_unfoldPartialApp_5967_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 15);
v_zetaDelta_5968_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 16);
v_index_5969_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 17);
v_implicitDefEqProofs_5970_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 18);
v_zetaUnused_5971_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 19);
v_catchRuntime_5972_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 20);
v_zetaHave_5973_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 21);
v_letToHave_5974_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 22);
v_congrConsts_5975_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 23);
v_bitVecOfNat_5976_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 24);
v_warnExponents_5977_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 25);
v_suggestions_5978_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 26);
v_maxSuggestions_5979_ = lean_ctor_get(v_x_5949_, 2);
lean_inc(v_maxSuggestions_5979_);
v_locals_5980_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 27);
v_instances_5981_ = lean_ctor_get_uint8(v_x_5949_, sizeof(void*)*3 + 28);
lean_dec_ref(v_x_5949_);
v___x_5982_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__5));
v___x_5983_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__3));
v___x_5984_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__37, &l_Lean_Meta_instReprConfig_repr___redArg___closed__37_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__37);
v___x_5985_ = l_Nat_reprFast(v_maxSteps_5950_);
lean_dec(v_maxSteps_5950_);
v___x_5986_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5986_, 0, v___x_5985_);
v___x_5987_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5987_, 0, v___x_5984_);
lean_ctor_set(v___x_5987_, 1, v___x_5986_);
v___x_5988_ = 0;
v___x_5989_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5989_, 0, v___x_5987_);
lean_ctor_set_uint8(v___x_5989_, sizeof(void*)*1, v___x_5988_);
v___x_5990_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5990_, 0, v___x_5983_);
lean_ctor_set(v___x_5990_, 1, v___x_5989_);
v___x_5991_ = ((lean_object*)(l_List_repr_x27___at___00Lean_Syntax_instReprPreresolved_repr_spec__0___redArg___closed__4));
v___x_5992_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5992_, 0, v___x_5990_);
lean_ctor_set(v___x_5992_, 1, v___x_5991_);
v___x_5993_ = lean_box(1);
v___x_5994_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5994_, 0, v___x_5992_);
lean_ctor_set(v___x_5994_, 1, v___x_5993_);
v___x_5995_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__5));
v___x_5996_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5996_, 0, v___x_5994_);
lean_ctor_set(v___x_5996_, 1, v___x_5995_);
v___x_5997_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5997_, 0, v___x_5996_);
lean_ctor_set(v___x_5997_, 1, v___x_5982_);
v___x_5998_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__6);
v___x_5999_ = l_Nat_reprFast(v_maxDischargeDepth_5951_);
lean_dec(v_maxDischargeDepth_5951_);
v___x_6000_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_6000_, 0, v___x_5999_);
v___x_6001_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6001_, 0, v___x_5998_);
lean_ctor_set(v___x_6001_, 1, v___x_6000_);
v___x_6002_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6002_, 0, v___x_6001_);
lean_ctor_set_uint8(v___x_6002_, sizeof(void*)*1, v___x_5988_);
v___x_6003_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6003_, 0, v___x_5997_);
lean_ctor_set(v___x_6003_, 1, v___x_6002_);
v___x_6004_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6004_, 0, v___x_6003_);
lean_ctor_set(v___x_6004_, 1, v___x_5991_);
v___x_6005_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6005_, 0, v___x_6004_);
lean_ctor_set(v___x_6005_, 1, v___x_5993_);
v___x_6006_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__8));
v___x_6007_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6007_, 0, v___x_6005_);
lean_ctor_set(v___x_6007_, 1, v___x_6006_);
v___x_6008_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6008_, 0, v___x_6007_);
lean_ctor_set(v___x_6008_, 1, v___x_5982_);
v___x_6009_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__21, &l_Lean_Meta_instReprConfig_repr___redArg___closed__21_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__21);
v___x_6010_ = lean_unsigned_to_nat(0u);
v___x_6011_ = l_Bool_repr___redArg(v_contextual_5952_);
v___x_6012_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6012_, 0, v___x_6009_);
lean_ctor_set(v___x_6012_, 1, v___x_6011_);
v___x_6013_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6013_, 0, v___x_6012_);
lean_ctor_set_uint8(v___x_6013_, sizeof(void*)*1, v___x_5988_);
v___x_6014_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6014_, 0, v___x_6008_);
lean_ctor_set(v___x_6014_, 1, v___x_6013_);
v___x_6015_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6015_, 0, v___x_6014_);
lean_ctor_set(v___x_6015_, 1, v___x_5991_);
v___x_6016_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6016_, 0, v___x_6015_);
lean_ctor_set(v___x_6016_, 1, v___x_5993_);
v___x_6017_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__10));
v___x_6018_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6018_, 0, v___x_6016_);
lean_ctor_set(v___x_6018_, 1, v___x_6017_);
v___x_6019_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6019_, 0, v___x_6018_);
lean_ctor_set(v___x_6019_, 1, v___x_5982_);
v___x_6020_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__11);
v___x_6021_ = l_Bool_repr___redArg(v_memoize_5953_);
v___x_6022_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6022_, 0, v___x_6020_);
lean_ctor_set(v___x_6022_, 1, v___x_6021_);
v___x_6023_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6023_, 0, v___x_6022_);
lean_ctor_set_uint8(v___x_6023_, sizeof(void*)*1, v___x_5988_);
v___x_6024_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6024_, 0, v___x_6019_);
lean_ctor_set(v___x_6024_, 1, v___x_6023_);
v___x_6025_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6025_, 0, v___x_6024_);
lean_ctor_set(v___x_6025_, 1, v___x_5991_);
v___x_6026_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6026_, 0, v___x_6025_);
lean_ctor_set(v___x_6026_, 1, v___x_5993_);
v___x_6027_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__13));
v___x_6028_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6028_, 0, v___x_6026_);
lean_ctor_set(v___x_6028_, 1, v___x_6027_);
v___x_6029_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6029_, 0, v___x_6028_);
lean_ctor_set(v___x_6029_, 1, v___x_5982_);
v___x_6030_ = l_Bool_repr___redArg(v_singlePass_5954_);
v___x_6031_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6031_, 0, v___x_6009_);
lean_ctor_set(v___x_6031_, 1, v___x_6030_);
v___x_6032_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6032_, 0, v___x_6031_);
lean_ctor_set_uint8(v___x_6032_, sizeof(void*)*1, v___x_5988_);
v___x_6033_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6033_, 0, v___x_6029_);
lean_ctor_set(v___x_6033_, 1, v___x_6032_);
v___x_6034_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6034_, 0, v___x_6033_);
lean_ctor_set(v___x_6034_, 1, v___x_5991_);
v___x_6035_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6035_, 0, v___x_6034_);
lean_ctor_set(v___x_6035_, 1, v___x_5993_);
v___x_6036_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__1));
v___x_6037_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6037_, 0, v___x_6035_);
lean_ctor_set(v___x_6037_, 1, v___x_6036_);
v___x_6038_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6038_, 0, v___x_6037_);
lean_ctor_set(v___x_6038_, 1, v___x_5982_);
v___x_6039_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__4, &l_Lean_Meta_instReprConfig_repr___redArg___closed__4_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__4);
v___x_6040_ = l_Bool_repr___redArg(v_zeta_5955_);
v___x_6041_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6041_, 0, v___x_6039_);
lean_ctor_set(v___x_6041_, 1, v___x_6040_);
v___x_6042_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6042_, 0, v___x_6041_);
lean_ctor_set_uint8(v___x_6042_, sizeof(void*)*1, v___x_5988_);
v___x_6043_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6043_, 0, v___x_6038_);
lean_ctor_set(v___x_6043_, 1, v___x_6042_);
v___x_6044_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6044_, 0, v___x_6043_);
lean_ctor_set(v___x_6044_, 1, v___x_5991_);
v___x_6045_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6045_, 0, v___x_6044_);
lean_ctor_set(v___x_6045_, 1, v___x_5993_);
v___x_6046_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__6));
v___x_6047_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6047_, 0, v___x_6045_);
lean_ctor_set(v___x_6047_, 1, v___x_6046_);
v___x_6048_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6048_, 0, v___x_6047_);
lean_ctor_set(v___x_6048_, 1, v___x_5982_);
v___x_6049_ = l_Bool_repr___redArg(v_beta_5956_);
v___x_6050_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6050_, 0, v___x_6039_);
lean_ctor_set(v___x_6050_, 1, v___x_6049_);
v___x_6051_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6051_, 0, v___x_6050_);
lean_ctor_set_uint8(v___x_6051_, sizeof(void*)*1, v___x_5988_);
v___x_6052_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6052_, 0, v___x_6048_);
lean_ctor_set(v___x_6052_, 1, v___x_6051_);
v___x_6053_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6053_, 0, v___x_6052_);
lean_ctor_set(v___x_6053_, 1, v___x_5991_);
v___x_6054_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6054_, 0, v___x_6053_);
lean_ctor_set(v___x_6054_, 1, v___x_5993_);
v___x_6055_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__8));
v___x_6056_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6056_, 0, v___x_6054_);
lean_ctor_set(v___x_6056_, 1, v___x_6055_);
v___x_6057_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6057_, 0, v___x_6056_);
lean_ctor_set(v___x_6057_, 1, v___x_5982_);
v___x_6058_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__7);
v___x_6059_ = l_Bool_repr___redArg(v_eta_5957_);
v___x_6060_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6060_, 0, v___x_6058_);
lean_ctor_set(v___x_6060_, 1, v___x_6059_);
v___x_6061_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6061_, 0, v___x_6060_);
lean_ctor_set_uint8(v___x_6061_, sizeof(void*)*1, v___x_5988_);
v___x_6062_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6062_, 0, v___x_6057_);
lean_ctor_set(v___x_6062_, 1, v___x_6061_);
v___x_6063_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6063_, 0, v___x_6062_);
lean_ctor_set(v___x_6063_, 1, v___x_5991_);
v___x_6064_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6064_, 0, v___x_6063_);
lean_ctor_set(v___x_6064_, 1, v___x_5993_);
v___x_6065_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__10));
v___x_6066_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6066_, 0, v___x_6064_);
lean_ctor_set(v___x_6066_, 1, v___x_6065_);
v___x_6067_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6067_, 0, v___x_6066_);
lean_ctor_set(v___x_6067_, 1, v___x_5982_);
v___x_6068_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__11, &l_Lean_Meta_instReprConfig_repr___redArg___closed__11_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__11);
v___x_6069_ = l_Lean_Meta_instReprEtaStructMode_repr(v_etaStruct_5958_, v___x_6010_);
v___x_6070_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6070_, 0, v___x_6068_);
lean_ctor_set(v___x_6070_, 1, v___x_6069_);
v___x_6071_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6071_, 0, v___x_6070_);
lean_ctor_set_uint8(v___x_6071_, sizeof(void*)*1, v___x_5988_);
v___x_6072_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6072_, 0, v___x_6067_);
lean_ctor_set(v___x_6072_, 1, v___x_6071_);
v___x_6073_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6073_, 0, v___x_6072_);
lean_ctor_set(v___x_6073_, 1, v___x_5991_);
v___x_6074_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6074_, 0, v___x_6073_);
lean_ctor_set(v___x_6074_, 1, v___x_5993_);
v___x_6075_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__13));
v___x_6076_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6076_, 0, v___x_6074_);
lean_ctor_set(v___x_6076_, 1, v___x_6075_);
v___x_6077_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6077_, 0, v___x_6076_);
lean_ctor_set(v___x_6077_, 1, v___x_5982_);
v___x_6078_ = l_Bool_repr___redArg(v_iota_5959_);
v___x_6079_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6079_, 0, v___x_6039_);
lean_ctor_set(v___x_6079_, 1, v___x_6078_);
v___x_6080_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6080_, 0, v___x_6079_);
lean_ctor_set_uint8(v___x_6080_, sizeof(void*)*1, v___x_5988_);
v___x_6081_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6081_, 0, v___x_6077_);
lean_ctor_set(v___x_6081_, 1, v___x_6080_);
v___x_6082_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6082_, 0, v___x_6081_);
lean_ctor_set(v___x_6082_, 1, v___x_5991_);
v___x_6083_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6083_, 0, v___x_6082_);
lean_ctor_set(v___x_6083_, 1, v___x_5993_);
v___x_6084_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__15));
v___x_6085_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6085_, 0, v___x_6083_);
lean_ctor_set(v___x_6085_, 1, v___x_6084_);
v___x_6086_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6086_, 0, v___x_6085_);
lean_ctor_set(v___x_6086_, 1, v___x_5982_);
v___x_6087_ = l_Bool_repr___redArg(v_proj_5960_);
v___x_6088_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6088_, 0, v___x_6039_);
lean_ctor_set(v___x_6088_, 1, v___x_6087_);
v___x_6089_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6089_, 0, v___x_6088_);
lean_ctor_set_uint8(v___x_6089_, sizeof(void*)*1, v___x_5988_);
v___x_6090_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6090_, 0, v___x_6086_);
lean_ctor_set(v___x_6090_, 1, v___x_6089_);
v___x_6091_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6091_, 0, v___x_6090_);
lean_ctor_set(v___x_6091_, 1, v___x_5991_);
v___x_6092_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6092_, 0, v___x_6091_);
lean_ctor_set(v___x_6092_, 1, v___x_5993_);
v___x_6093_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__17));
v___x_6094_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6094_, 0, v___x_6092_);
lean_ctor_set(v___x_6094_, 1, v___x_6093_);
v___x_6095_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6095_, 0, v___x_6094_);
lean_ctor_set(v___x_6095_, 1, v___x_5982_);
v___x_6096_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__18, &l_Lean_Meta_instReprConfig_repr___redArg___closed__18_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__18);
v___x_6097_ = l_Bool_repr___redArg(v_decide_5961_);
v___x_6098_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6098_, 0, v___x_6096_);
lean_ctor_set(v___x_6098_, 1, v___x_6097_);
v___x_6099_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6099_, 0, v___x_6098_);
lean_ctor_set_uint8(v___x_6099_, sizeof(void*)*1, v___x_5988_);
v___x_6100_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6100_, 0, v___x_6095_);
lean_ctor_set(v___x_6100_, 1, v___x_6099_);
v___x_6101_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6101_, 0, v___x_6100_);
lean_ctor_set(v___x_6101_, 1, v___x_5991_);
v___x_6102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6102_, 0, v___x_6101_);
lean_ctor_set(v___x_6102_, 1, v___x_5993_);
v___x_6103_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__15));
v___x_6104_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6104_, 0, v___x_6102_);
lean_ctor_set(v___x_6104_, 1, v___x_6103_);
v___x_6105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6105_, 0, v___x_6104_);
lean_ctor_set(v___x_6105_, 1, v___x_5982_);
v___x_6106_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__32, &l_Lean_Meta_instReprConfig_repr___redArg___closed__32_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__32);
v___x_6107_ = l_Bool_repr___redArg(v_arith_5962_);
v___x_6108_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6108_, 0, v___x_6106_);
lean_ctor_set(v___x_6108_, 1, v___x_6107_);
v___x_6109_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6109_, 0, v___x_6108_);
lean_ctor_set_uint8(v___x_6109_, sizeof(void*)*1, v___x_5988_);
v___x_6110_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6110_, 0, v___x_6105_);
lean_ctor_set(v___x_6110_, 1, v___x_6109_);
v___x_6111_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6111_, 0, v___x_6110_);
lean_ctor_set(v___x_6111_, 1, v___x_5991_);
v___x_6112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6112_, 0, v___x_6111_);
lean_ctor_set(v___x_6112_, 1, v___x_5993_);
v___x_6113_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__20));
v___x_6114_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6114_, 0, v___x_6112_);
lean_ctor_set(v___x_6114_, 1, v___x_6113_);
v___x_6115_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6115_, 0, v___x_6114_);
lean_ctor_set(v___x_6115_, 1, v___x_5982_);
v___x_6116_ = l_Bool_repr___redArg(v_autoUnfold_5963_);
v___x_6117_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6117_, 0, v___x_6009_);
lean_ctor_set(v___x_6117_, 1, v___x_6116_);
v___x_6118_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6118_, 0, v___x_6117_);
lean_ctor_set_uint8(v___x_6118_, sizeof(void*)*1, v___x_5988_);
v___x_6119_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6119_, 0, v___x_6115_);
lean_ctor_set(v___x_6119_, 1, v___x_6118_);
v___x_6120_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6120_, 0, v___x_6119_);
lean_ctor_set(v___x_6120_, 1, v___x_5991_);
v___x_6121_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6121_, 0, v___x_6120_);
lean_ctor_set(v___x_6121_, 1, v___x_5993_);
v___x_6122_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__17));
v___x_6123_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6123_, 0, v___x_6121_);
lean_ctor_set(v___x_6123_, 1, v___x_6122_);
v___x_6124_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6124_, 0, v___x_6123_);
lean_ctor_set(v___x_6124_, 1, v___x_5982_);
v___x_6125_ = l_Bool_repr___redArg(v_dsimp_5964_);
v___x_6126_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6126_, 0, v___x_6106_);
lean_ctor_set(v___x_6126_, 1, v___x_6125_);
v___x_6127_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6127_, 0, v___x_6126_);
lean_ctor_set_uint8(v___x_6127_, sizeof(void*)*1, v___x_5988_);
v___x_6128_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6128_, 0, v___x_6124_);
lean_ctor_set(v___x_6128_, 1, v___x_6127_);
v___x_6129_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6129_, 0, v___x_6128_);
lean_ctor_set(v___x_6129_, 1, v___x_5991_);
v___x_6130_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6130_, 0, v___x_6129_);
lean_ctor_set(v___x_6130_, 1, v___x_5993_);
v___x_6131_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__23));
v___x_6132_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6132_, 0, v___x_6130_);
lean_ctor_set(v___x_6132_, 1, v___x_6131_);
v___x_6133_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6133_, 0, v___x_6132_);
lean_ctor_set(v___x_6133_, 1, v___x_5982_);
v___x_6134_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__24, &l_Lean_Meta_instReprConfig_repr___redArg___closed__24_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__24);
v___x_6135_ = l_Bool_repr___redArg(v_failIfUnchanged_5965_);
v___x_6136_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6136_, 0, v___x_6134_);
lean_ctor_set(v___x_6136_, 1, v___x_6135_);
v___x_6137_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6137_, 0, v___x_6136_);
lean_ctor_set_uint8(v___x_6137_, sizeof(void*)*1, v___x_5988_);
v___x_6138_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6138_, 0, v___x_6133_);
lean_ctor_set(v___x_6138_, 1, v___x_6137_);
v___x_6139_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6139_, 0, v___x_6138_);
lean_ctor_set(v___x_6139_, 1, v___x_5991_);
v___x_6140_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6140_, 0, v___x_6139_);
lean_ctor_set(v___x_6140_, 1, v___x_5993_);
v___x_6141_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__19));
v___x_6142_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6142_, 0, v___x_6140_);
lean_ctor_set(v___x_6142_, 1, v___x_6141_);
v___x_6143_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6143_, 0, v___x_6142_);
lean_ctor_set(v___x_6143_, 1, v___x_5982_);
v___x_6144_ = l_Bool_repr___redArg(v_ground_5966_);
v___x_6145_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6145_, 0, v___x_6096_);
lean_ctor_set(v___x_6145_, 1, v___x_6144_);
v___x_6146_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6146_, 0, v___x_6145_);
lean_ctor_set_uint8(v___x_6146_, sizeof(void*)*1, v___x_5988_);
v___x_6147_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6147_, 0, v___x_6143_);
lean_ctor_set(v___x_6147_, 1, v___x_6146_);
v___x_6148_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6148_, 0, v___x_6147_);
lean_ctor_set(v___x_6148_, 1, v___x_5991_);
v___x_6149_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6149_, 0, v___x_6148_);
lean_ctor_set(v___x_6149_, 1, v___x_5993_);
v___x_6150_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__26));
v___x_6151_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6151_, 0, v___x_6149_);
lean_ctor_set(v___x_6151_, 1, v___x_6150_);
v___x_6152_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6152_, 0, v___x_6151_);
lean_ctor_set(v___x_6152_, 1, v___x_5982_);
v___x_6153_ = lean_obj_once(&l_Lean_Meta_instReprConfig_repr___redArg___closed__27, &l_Lean_Meta_instReprConfig_repr___redArg___closed__27_once, _init_l_Lean_Meta_instReprConfig_repr___redArg___closed__27);
v___x_6154_ = l_Bool_repr___redArg(v_unfoldPartialApp_5967_);
v___x_6155_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6155_, 0, v___x_6153_);
lean_ctor_set(v___x_6155_, 1, v___x_6154_);
v___x_6156_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6156_, 0, v___x_6155_);
lean_ctor_set_uint8(v___x_6156_, sizeof(void*)*1, v___x_5988_);
v___x_6157_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6157_, 0, v___x_6152_);
lean_ctor_set(v___x_6157_, 1, v___x_6156_);
v___x_6158_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6158_, 0, v___x_6157_);
lean_ctor_set(v___x_6158_, 1, v___x_5991_);
v___x_6159_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6159_, 0, v___x_6158_);
lean_ctor_set(v___x_6159_, 1, v___x_5993_);
v___x_6160_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__29));
v___x_6161_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6161_, 0, v___x_6159_);
lean_ctor_set(v___x_6161_, 1, v___x_6160_);
v___x_6162_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6162_, 0, v___x_6161_);
lean_ctor_set(v___x_6162_, 1, v___x_5982_);
v___x_6163_ = l_Bool_repr___redArg(v_zetaDelta_5968_);
v___x_6164_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6164_, 0, v___x_6068_);
lean_ctor_set(v___x_6164_, 1, v___x_6163_);
v___x_6165_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6165_, 0, v___x_6164_);
lean_ctor_set_uint8(v___x_6165_, sizeof(void*)*1, v___x_5988_);
v___x_6166_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6166_, 0, v___x_6162_);
lean_ctor_set(v___x_6166_, 1, v___x_6165_);
v___x_6167_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6167_, 0, v___x_6166_);
lean_ctor_set(v___x_6167_, 1, v___x_5991_);
v___x_6168_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6168_, 0, v___x_6167_);
lean_ctor_set(v___x_6168_, 1, v___x_5993_);
v___x_6169_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__31));
v___x_6170_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6170_, 0, v___x_6168_);
lean_ctor_set(v___x_6170_, 1, v___x_6169_);
v___x_6171_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6171_, 0, v___x_6170_);
lean_ctor_set(v___x_6171_, 1, v___x_5982_);
v___x_6172_ = l_Bool_repr___redArg(v_index_5969_);
v___x_6173_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6173_, 0, v___x_6106_);
lean_ctor_set(v___x_6173_, 1, v___x_6172_);
v___x_6174_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6174_, 0, v___x_6173_);
lean_ctor_set_uint8(v___x_6174_, sizeof(void*)*1, v___x_5988_);
v___x_6175_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6175_, 0, v___x_6171_);
lean_ctor_set(v___x_6175_, 1, v___x_6174_);
v___x_6176_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6176_, 0, v___x_6175_);
lean_ctor_set(v___x_6176_, 1, v___x_5991_);
v___x_6177_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6177_, 0, v___x_6176_);
lean_ctor_set(v___x_6177_, 1, v___x_5993_);
v___x_6178_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__21));
v___x_6179_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6179_, 0, v___x_6177_);
lean_ctor_set(v___x_6179_, 1, v___x_6178_);
v___x_6180_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6180_, 0, v___x_6179_);
lean_ctor_set(v___x_6180_, 1, v___x_5982_);
v___x_6181_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__22);
v___x_6182_ = l_Bool_repr___redArg(v_implicitDefEqProofs_5970_);
v___x_6183_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6183_, 0, v___x_6181_);
lean_ctor_set(v___x_6183_, 1, v___x_6182_);
v___x_6184_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6184_, 0, v___x_6183_);
lean_ctor_set_uint8(v___x_6184_, sizeof(void*)*1, v___x_5988_);
v___x_6185_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6185_, 0, v___x_6180_);
lean_ctor_set(v___x_6185_, 1, v___x_6184_);
v___x_6186_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6186_, 0, v___x_6185_);
lean_ctor_set(v___x_6186_, 1, v___x_5991_);
v___x_6187_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6187_, 0, v___x_6186_);
lean_ctor_set(v___x_6187_, 1, v___x_5993_);
v___x_6188_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__34));
v___x_6189_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6189_, 0, v___x_6187_);
lean_ctor_set(v___x_6189_, 1, v___x_6188_);
v___x_6190_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6190_, 0, v___x_6189_);
lean_ctor_set(v___x_6190_, 1, v___x_5982_);
v___x_6191_ = l_Bool_repr___redArg(v_zetaUnused_5971_);
v___x_6192_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6192_, 0, v___x_6009_);
lean_ctor_set(v___x_6192_, 1, v___x_6191_);
v___x_6193_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6193_, 0, v___x_6192_);
lean_ctor_set_uint8(v___x_6193_, sizeof(void*)*1, v___x_5988_);
v___x_6194_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6194_, 0, v___x_6190_);
lean_ctor_set(v___x_6194_, 1, v___x_6193_);
v___x_6195_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6195_, 0, v___x_6194_);
lean_ctor_set(v___x_6195_, 1, v___x_5991_);
v___x_6196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6196_, 0, v___x_6195_);
lean_ctor_set(v___x_6196_, 1, v___x_5993_);
v___x_6197_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__24));
v___x_6198_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6198_, 0, v___x_6196_);
lean_ctor_set(v___x_6198_, 1, v___x_6197_);
v___x_6199_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6199_, 0, v___x_6198_);
lean_ctor_set(v___x_6199_, 1, v___x_5982_);
v___x_6200_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__25);
v___x_6201_ = l_Bool_repr___redArg(v_catchRuntime_5972_);
v___x_6202_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6202_, 0, v___x_6200_);
lean_ctor_set(v___x_6202_, 1, v___x_6201_);
v___x_6203_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6203_, 0, v___x_6202_);
lean_ctor_set_uint8(v___x_6203_, sizeof(void*)*1, v___x_5988_);
v___x_6204_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6204_, 0, v___x_6199_);
lean_ctor_set(v___x_6204_, 1, v___x_6203_);
v___x_6205_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6205_, 0, v___x_6204_);
lean_ctor_set(v___x_6205_, 1, v___x_5991_);
v___x_6206_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6206_, 0, v___x_6205_);
lean_ctor_set(v___x_6206_, 1, v___x_5993_);
v___x_6207_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__36));
v___x_6208_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6208_, 0, v___x_6206_);
lean_ctor_set(v___x_6208_, 1, v___x_6207_);
v___x_6209_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6209_, 0, v___x_6208_);
lean_ctor_set(v___x_6209_, 1, v___x_5982_);
v___x_6210_ = l_Bool_repr___redArg(v_zetaHave_5973_);
v___x_6211_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6211_, 0, v___x_5984_);
lean_ctor_set(v___x_6211_, 1, v___x_6210_);
v___x_6212_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6212_, 0, v___x_6211_);
lean_ctor_set_uint8(v___x_6212_, sizeof(void*)*1, v___x_5988_);
v___x_6213_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6213_, 0, v___x_6209_);
lean_ctor_set(v___x_6213_, 1, v___x_6212_);
v___x_6214_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6214_, 0, v___x_6213_);
lean_ctor_set(v___x_6214_, 1, v___x_5991_);
v___x_6215_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6215_, 0, v___x_6214_);
lean_ctor_set(v___x_6215_, 1, v___x_5993_);
v___x_6216_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__27));
v___x_6217_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6217_, 0, v___x_6215_);
lean_ctor_set(v___x_6217_, 1, v___x_6216_);
v___x_6218_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6218_, 0, v___x_6217_);
lean_ctor_set(v___x_6218_, 1, v___x_5982_);
v___x_6219_ = l_Bool_repr___redArg(v_letToHave_5974_);
v___x_6220_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6220_, 0, v___x_6068_);
lean_ctor_set(v___x_6220_, 1, v___x_6219_);
v___x_6221_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6221_, 0, v___x_6220_);
lean_ctor_set_uint8(v___x_6221_, sizeof(void*)*1, v___x_5988_);
v___x_6222_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6222_, 0, v___x_6218_);
lean_ctor_set(v___x_6222_, 1, v___x_6221_);
v___x_6223_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6223_, 0, v___x_6222_);
lean_ctor_set(v___x_6223_, 1, v___x_5991_);
v___x_6224_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6224_, 0, v___x_6223_);
lean_ctor_set(v___x_6224_, 1, v___x_5993_);
v___x_6225_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__29));
v___x_6226_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6226_, 0, v___x_6224_);
lean_ctor_set(v___x_6226_, 1, v___x_6225_);
v___x_6227_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6227_, 0, v___x_6226_);
lean_ctor_set(v___x_6227_, 1, v___x_5982_);
v___x_6228_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__30);
v___x_6229_ = l_Bool_repr___redArg(v_congrConsts_5975_);
v___x_6230_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6230_, 0, v___x_6228_);
lean_ctor_set(v___x_6230_, 1, v___x_6229_);
v___x_6231_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6231_, 0, v___x_6230_);
lean_ctor_set_uint8(v___x_6231_, sizeof(void*)*1, v___x_5988_);
v___x_6232_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6232_, 0, v___x_6227_);
lean_ctor_set(v___x_6232_, 1, v___x_6231_);
v___x_6233_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6233_, 0, v___x_6232_);
lean_ctor_set(v___x_6233_, 1, v___x_5991_);
v___x_6234_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6234_, 0, v___x_6233_);
lean_ctor_set(v___x_6234_, 1, v___x_5993_);
v___x_6235_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__32));
v___x_6236_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6236_, 0, v___x_6234_);
lean_ctor_set(v___x_6236_, 1, v___x_6235_);
v___x_6237_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6237_, 0, v___x_6236_);
lean_ctor_set(v___x_6237_, 1, v___x_5982_);
v___x_6238_ = l_Bool_repr___redArg(v_bitVecOfNat_5976_);
v___x_6239_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6239_, 0, v___x_6228_);
lean_ctor_set(v___x_6239_, 1, v___x_6238_);
v___x_6240_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6240_, 0, v___x_6239_);
lean_ctor_set_uint8(v___x_6240_, sizeof(void*)*1, v___x_5988_);
v___x_6241_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6241_, 0, v___x_6237_);
lean_ctor_set(v___x_6241_, 1, v___x_6240_);
v___x_6242_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6242_, 0, v___x_6241_);
lean_ctor_set(v___x_6242_, 1, v___x_5991_);
v___x_6243_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6243_, 0, v___x_6242_);
lean_ctor_set(v___x_6243_, 1, v___x_5993_);
v___x_6244_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__34));
v___x_6245_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6245_, 0, v___x_6243_);
lean_ctor_set(v___x_6245_, 1, v___x_6244_);
v___x_6246_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6246_, 0, v___x_6245_);
lean_ctor_set(v___x_6246_, 1, v___x_5982_);
v___x_6247_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__35);
v___x_6248_ = l_Bool_repr___redArg(v_warnExponents_5977_);
v___x_6249_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6249_, 0, v___x_6247_);
lean_ctor_set(v___x_6249_, 1, v___x_6248_);
v___x_6250_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6250_, 0, v___x_6249_);
lean_ctor_set_uint8(v___x_6250_, sizeof(void*)*1, v___x_5988_);
v___x_6251_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6251_, 0, v___x_6246_);
lean_ctor_set(v___x_6251_, 1, v___x_6250_);
v___x_6252_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6252_, 0, v___x_6251_);
lean_ctor_set(v___x_6252_, 1, v___x_5991_);
v___x_6253_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6253_, 0, v___x_6252_);
lean_ctor_set(v___x_6253_, 1, v___x_5993_);
v___x_6254_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__37));
v___x_6255_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6255_, 0, v___x_6253_);
lean_ctor_set(v___x_6255_, 1, v___x_6254_);
v___x_6256_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6256_, 0, v___x_6255_);
lean_ctor_set(v___x_6256_, 1, v___x_5982_);
v___x_6257_ = l_Bool_repr___redArg(v_suggestions_5978_);
v___x_6258_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6258_, 0, v___x_6228_);
lean_ctor_set(v___x_6258_, 1, v___x_6257_);
v___x_6259_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6259_, 0, v___x_6258_);
lean_ctor_set_uint8(v___x_6259_, sizeof(void*)*1, v___x_5988_);
v___x_6260_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6260_, 0, v___x_6256_);
lean_ctor_set(v___x_6260_, 1, v___x_6259_);
v___x_6261_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6261_, 0, v___x_6260_);
lean_ctor_set(v___x_6261_, 1, v___x_5991_);
v___x_6262_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6262_, 0, v___x_6261_);
lean_ctor_set(v___x_6262_, 1, v___x_5993_);
v___x_6263_ = ((lean_object*)(l_Lean_Meta_instReprConfig__1_repr___redArg___closed__39));
v___x_6264_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6264_, 0, v___x_6262_);
lean_ctor_set(v___x_6264_, 1, v___x_6263_);
v___x_6265_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6265_, 0, v___x_6264_);
lean_ctor_set(v___x_6265_, 1, v___x_5982_);
v___x_6266_ = lean_obj_once(&l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40, &l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40_once, _init_l_Lean_Meta_instReprConfig__1_repr___redArg___closed__40);
v___x_6267_ = l_Option_repr___at___00Lean_Meta_instReprConfig__1_repr_spec__0(v_maxSuggestions_5979_, v___x_6010_);
v___x_6268_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6268_, 0, v___x_6266_);
lean_ctor_set(v___x_6268_, 1, v___x_6267_);
v___x_6269_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6269_, 0, v___x_6268_);
lean_ctor_set_uint8(v___x_6269_, sizeof(void*)*1, v___x_5988_);
v___x_6270_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6270_, 0, v___x_6265_);
lean_ctor_set(v___x_6270_, 1, v___x_6269_);
v___x_6271_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6271_, 0, v___x_6270_);
lean_ctor_set(v___x_6271_, 1, v___x_5991_);
v___x_6272_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6272_, 0, v___x_6271_);
lean_ctor_set(v___x_6272_, 1, v___x_5993_);
v___x_6273_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__39));
v___x_6274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6274_, 0, v___x_6272_);
lean_ctor_set(v___x_6274_, 1, v___x_6273_);
v___x_6275_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6275_, 0, v___x_6274_);
lean_ctor_set(v___x_6275_, 1, v___x_5982_);
v___x_6276_ = l_Bool_repr___redArg(v_locals_5980_);
v___x_6277_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6277_, 0, v___x_6096_);
lean_ctor_set(v___x_6277_, 1, v___x_6276_);
v___x_6278_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6278_, 0, v___x_6277_);
lean_ctor_set_uint8(v___x_6278_, sizeof(void*)*1, v___x_5988_);
v___x_6279_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6279_, 0, v___x_6275_);
lean_ctor_set(v___x_6279_, 1, v___x_6278_);
v___x_6280_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6280_, 0, v___x_6279_);
lean_ctor_set(v___x_6280_, 1, v___x_5991_);
v___x_6281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6281_, 0, v___x_6280_);
lean_ctor_set(v___x_6281_, 1, v___x_5993_);
v___x_6282_ = ((lean_object*)(l_Lean_Meta_instReprConfig_repr___redArg___closed__41));
v___x_6283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6283_, 0, v___x_6281_);
lean_ctor_set(v___x_6283_, 1, v___x_6282_);
v___x_6284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6284_, 0, v___x_6283_);
lean_ctor_set(v___x_6284_, 1, v___x_5982_);
v___x_6285_ = l_Bool_repr___redArg(v_instances_5981_);
v___x_6286_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6286_, 0, v___x_6068_);
lean_ctor_set(v___x_6286_, 1, v___x_6285_);
v___x_6287_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6287_, 0, v___x_6286_);
lean_ctor_set_uint8(v___x_6287_, sizeof(void*)*1, v___x_5988_);
v___x_6288_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6288_, 0, v___x_6284_);
lean_ctor_set(v___x_6288_, 1, v___x_6287_);
v___x_6289_ = lean_obj_once(&l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10, &l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10_once, _init_l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__10);
v___x_6290_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__11));
v___x_6291_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6291_, 0, v___x_6290_);
lean_ctor_set(v___x_6291_, 1, v___x_6288_);
v___x_6292_ = ((lean_object*)(l_Lean_Syntax_instReprTSyntax_repr___redArg___closed__12));
v___x_6293_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6293_, 0, v___x_6291_);
lean_ctor_set(v___x_6293_, 1, v___x_6292_);
v___x_6294_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6294_, 0, v___x_6289_);
lean_ctor_set(v___x_6294_, 1, v___x_6293_);
v___x_6295_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_6295_, 0, v___x_6294_);
lean_ctor_set_uint8(v___x_6295_, sizeof(void*)*1, v___x_5988_);
return v___x_6295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr(lean_object* v_x_6296_, lean_object* v_prec_6297_){
_start:
{
lean_object* v___x_6298_; 
v___x_6298_ = l_Lean_Meta_instReprConfig__1_repr___redArg(v_x_6296_);
return v___x_6298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprConfig__1_repr___boxed(lean_object* v_x_6299_, lean_object* v_prec_6300_){
_start:
{
lean_object* v_res_6301_; 
v_res_6301_ = l_Lean_Meta_instReprConfig__1_repr(v_x_6299_, v_prec_6300_);
lean_dec(v_prec_6300_);
return v_res_6301_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(lean_object* v_a_6304_, lean_object* v_x_6305_){
_start:
{
if (lean_obj_tag(v_x_6305_) == 0)
{
uint8_t v___x_6306_; 
v___x_6306_ = 0;
return v___x_6306_;
}
else
{
lean_object* v_head_6307_; lean_object* v_tail_6308_; uint8_t v___x_6309_; 
v_head_6307_ = lean_ctor_get(v_x_6305_, 0);
v_tail_6308_ = lean_ctor_get(v_x_6305_, 1);
v___x_6309_ = lean_nat_dec_eq(v_a_6304_, v_head_6307_);
if (v___x_6309_ == 0)
{
v_x_6305_ = v_tail_6308_;
goto _start;
}
else
{
return v___x_6309_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0___boxed(lean_object* v_a_6311_, lean_object* v_x_6312_){
_start:
{
uint8_t v_res_6313_; lean_object* v_r_6314_; 
v_res_6313_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_a_6311_, v_x_6312_);
lean_dec(v_x_6312_);
lean_dec(v_a_6311_);
v_r_6314_ = lean_box(v_res_6313_);
return v_r_6314_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_contains(lean_object* v_x_6315_, lean_object* v_x_6316_){
_start:
{
switch(lean_obj_tag(v_x_6315_))
{
case 0:
{
uint8_t v___x_6317_; 
v___x_6317_ = 1;
return v___x_6317_;
}
case 1:
{
lean_object* v_idxs_6318_; uint8_t v___x_6319_; 
v_idxs_6318_ = lean_ctor_get(v_x_6315_, 0);
v___x_6319_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_x_6316_, v_idxs_6318_);
return v___x_6319_;
}
default: 
{
lean_object* v_idxs_6320_; uint8_t v___x_6321_; 
v_idxs_6320_ = lean_ctor_get(v_x_6315_, 0);
v___x_6321_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_x_6316_, v_idxs_6320_);
if (v___x_6321_ == 0)
{
uint8_t v___x_6322_; 
v___x_6322_ = 1;
return v___x_6322_;
}
else
{
uint8_t v___x_6323_; 
v___x_6323_ = 0;
return v___x_6323_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_contains___boxed(lean_object* v_x_6324_, lean_object* v_x_6325_){
_start:
{
uint8_t v_res_6326_; lean_object* v_r_6327_; 
v_res_6326_ = l_Lean_Meta_Occurrences_contains(v_x_6324_, v_x_6325_);
lean_dec(v_x_6325_);
lean_dec(v_x_6324_);
v_r_6327_ = lean_box(v_res_6326_);
return v_r_6327_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Occurrences_isAll(lean_object* v_x_6328_){
_start:
{
if (lean_obj_tag(v_x_6328_) == 0)
{
uint8_t v___x_6329_; 
v___x_6329_ = 1;
return v___x_6329_;
}
else
{
uint8_t v___x_6330_; 
v___x_6330_ = 0;
return v___x_6330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Occurrences_isAll___boxed(lean_object* v_x_6331_){
_start:
{
uint8_t v_res_6332_; lean_object* v_r_6333_; 
v_res_6332_ = l_Lean_Meta_Occurrences_isAll(v_x_6331_);
lean_dec(v_x_6331_);
v_r_6333_ = lean_box(v_res_6332_);
return v_r_6333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(uint8_t v_x_6334_){
_start:
{
lean_object* v___x_6335_; lean_object* v___x_6336_; 
v___x_6335_ = lean_box(v_x_6334_);
v___x_6336_ = lean_obj_tag_nat(v___x_6335_);
lean_dec(v___x_6335_);
return v___x_6336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorIdx___impl___boxed(lean_object* v_x_6337_){
_start:
{
uint8_t v_x_4__boxed_6338_; lean_object* v_res_6339_; 
v_x_4__boxed_6338_ = lean_unbox(v_x_6337_);
v_res_6339_ = l_Lean_Meta_ApplyNewGoals_ctorIdx___impl(v_x_4__boxed_6338_);
return v_res_6339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(lean_object* v_k_6340_){
_start:
{
lean_inc(v_k_6340_);
return v_k_6340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___redArg___boxed(lean_object* v_k_6341_){
_start:
{
lean_object* v_res_6342_; 
v_res_6342_ = l_Lean_Meta_ApplyNewGoals_ctorElim___redArg(v_k_6341_);
lean_dec(v_k_6341_);
return v_res_6342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim(lean_object* v_motive_6343_, lean_object* v_ctorIdx_6344_, uint8_t v_t_6345_, lean_object* v_h_6346_, lean_object* v_k_6347_){
_start:
{
lean_inc(v_k_6347_);
return v_k_6347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_ctorElim___boxed(lean_object* v_motive_6348_, lean_object* v_ctorIdx_6349_, lean_object* v_t_6350_, lean_object* v_h_6351_, lean_object* v_k_6352_){
_start:
{
uint8_t v_t_boxed_6353_; lean_object* v_res_6354_; 
v_t_boxed_6353_ = lean_unbox(v_t_6350_);
v_res_6354_ = l_Lean_Meta_ApplyNewGoals_ctorElim(v_motive_6348_, v_ctorIdx_6349_, v_t_boxed_6353_, v_h_6351_, v_k_6352_);
lean_dec(v_k_6352_);
lean_dec(v_ctorIdx_6349_);
return v_res_6354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(lean_object* v_nonDependentFirst_6355_){
_start:
{
lean_inc(v_nonDependentFirst_6355_);
return v_nonDependentFirst_6355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg___boxed(lean_object* v_nonDependentFirst_6356_){
_start:
{
lean_object* v_res_6357_; 
v_res_6357_ = l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___redArg(v_nonDependentFirst_6356_);
lean_dec(v_nonDependentFirst_6356_);
return v_res_6357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(lean_object* v_motive_6358_, uint8_t v_t_6359_, lean_object* v_h_6360_, lean_object* v_nonDependentFirst_6361_){
_start:
{
lean_inc(v_nonDependentFirst_6361_);
return v_nonDependentFirst_6361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim___boxed(lean_object* v_motive_6362_, lean_object* v_t_6363_, lean_object* v_h_6364_, lean_object* v_nonDependentFirst_6365_){
_start:
{
uint8_t v_t_boxed_6366_; lean_object* v_res_6367_; 
v_t_boxed_6366_ = lean_unbox(v_t_6363_);
v_res_6367_ = l_Lean_Meta_ApplyNewGoals_nonDependentFirst_elim(v_motive_6362_, v_t_boxed_6366_, v_h_6364_, v_nonDependentFirst_6365_);
lean_dec(v_nonDependentFirst_6365_);
return v_res_6367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(lean_object* v_nonDependentOnly_6368_){
_start:
{
lean_inc(v_nonDependentOnly_6368_);
return v_nonDependentOnly_6368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg___boxed(lean_object* v_nonDependentOnly_6369_){
_start:
{
lean_object* v_res_6370_; 
v_res_6370_ = l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___redArg(v_nonDependentOnly_6369_);
lean_dec(v_nonDependentOnly_6369_);
return v_res_6370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(lean_object* v_motive_6371_, uint8_t v_t_6372_, lean_object* v_h_6373_, lean_object* v_nonDependentOnly_6374_){
_start:
{
lean_inc(v_nonDependentOnly_6374_);
return v_nonDependentOnly_6374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim___boxed(lean_object* v_motive_6375_, lean_object* v_t_6376_, lean_object* v_h_6377_, lean_object* v_nonDependentOnly_6378_){
_start:
{
uint8_t v_t_boxed_6379_; lean_object* v_res_6380_; 
v_t_boxed_6379_ = lean_unbox(v_t_6376_);
v_res_6380_ = l_Lean_Meta_ApplyNewGoals_nonDependentOnly_elim(v_motive_6375_, v_t_boxed_6379_, v_h_6377_, v_nonDependentOnly_6378_);
lean_dec(v_nonDependentOnly_6378_);
return v_res_6380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg(lean_object* v_all_6381_){
_start:
{
lean_inc(v_all_6381_);
return v_all_6381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___redArg___boxed(lean_object* v_all_6382_){
_start:
{
lean_object* v_res_6383_; 
v_res_6383_ = l_Lean_Meta_ApplyNewGoals_all_elim___redArg(v_all_6382_);
lean_dec(v_all_6382_);
return v_res_6383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim(lean_object* v_motive_6384_, uint8_t v_t_6385_, lean_object* v_h_6386_, lean_object* v_all_6387_){
_start:
{
lean_inc(v_all_6387_);
return v_all_6387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ApplyNewGoals_all_elim___boxed(lean_object* v_motive_6388_, lean_object* v_t_6389_, lean_object* v_h_6390_, lean_object* v_all_6391_){
_start:
{
uint8_t v_t_boxed_6392_; lean_object* v_res_6393_; 
v_t_boxed_6392_ = lean_unbox(v_t_6389_);
v_res_6393_ = l_Lean_Meta_ApplyNewGoals_all_elim(v_motive_6388_, v_t_boxed_6392_, v_h_6390_, v_all_6391_);
lean_dec(v_all_6391_);
return v_res_6393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_getConfigItems(lean_object* v_c_6407_){
_start:
{
lean_object* v___x_6408_; uint8_t v___x_6409_; 
v___x_6408_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
lean_inc(v_c_6407_);
v___x_6409_ = l_Lean_Syntax_isOfKind(v_c_6407_, v___x_6408_);
if (v___x_6409_ == 0)
{
lean_object* v___x_6410_; uint8_t v___x_6411_; 
v___x_6410_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__2));
lean_inc(v_c_6407_);
v___x_6411_ = l_Lean_Syntax_isOfKind(v_c_6407_, v___x_6410_);
if (v___x_6411_ == 0)
{
lean_object* v___x_6412_; uint8_t v___x_6413_; 
v___x_6412_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__4));
lean_inc(v_c_6407_);
v___x_6413_ = l_Lean_Syntax_isOfKind(v_c_6407_, v___x_6412_);
if (v___x_6413_ == 0)
{
lean_object* v___x_6414_; 
lean_dec(v_c_6407_);
v___x_6414_ = ((lean_object*)(l_Lean_mkSepArray___closed__0));
return v___x_6414_;
}
else
{
lean_object* v___x_6415_; lean_object* v___x_6416_; lean_object* v___x_6417_; 
v___x_6415_ = lean_unsigned_to_nat(1u);
v___x_6416_ = lean_mk_empty_array_with_capacity(v___x_6415_);
v___x_6417_ = lean_array_push(v___x_6416_, v_c_6407_);
return v___x_6417_;
}
}
else
{
lean_object* v___x_6418_; lean_object* v___x_6419_; lean_object* v___x_6420_; 
v___x_6418_ = lean_unsigned_to_nat(0u);
v___x_6419_ = l_Lean_Syntax_getArg(v_c_6407_, v___x_6418_);
lean_dec(v_c_6407_);
v___x_6420_ = l_Lean_Syntax_getArgs(v___x_6419_);
lean_dec(v___x_6419_);
return v___x_6420_;
}
}
else
{
lean_object* v___x_6421_; lean_object* v___x_6422_; lean_object* v___x_6423_; lean_object* v___x_6424_; uint8_t v___x_6425_; 
v___x_6421_ = l_Lean_Syntax_getArgs(v_c_6407_);
lean_dec(v_c_6407_);
v___x_6422_ = lean_unsigned_to_nat(0u);
v___x_6423_ = ((lean_object*)(l_Lean_Syntax_SepArray_ofElems___closed__0));
v___x_6424_ = lean_array_get_size(v___x_6421_);
v___x_6425_ = lean_nat_dec_lt(v___x_6422_, v___x_6424_);
if (v___x_6425_ == 0)
{
lean_dec_ref(v___x_6421_);
return v___x_6423_;
}
else
{
size_t v___x_6426_; size_t v___x_6427_; lean_object* v___x_6428_; 
v___x_6426_ = ((size_t)0ULL);
v___x_6427_ = lean_usize_of_nat(v___x_6424_);
v___x_6428_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(v___x_6421_, v___x_6426_, v___x_6427_, v___x_6423_);
lean_dec_ref(v___x_6421_);
return v___x_6428_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(lean_object* v_as_6429_, size_t v_i_6430_, size_t v_stop_6431_, lean_object* v_b_6432_){
_start:
{
uint8_t v___x_6433_; 
v___x_6433_ = lean_usize_dec_eq(v_i_6430_, v_stop_6431_);
if (v___x_6433_ == 0)
{
lean_object* v___x_6434_; lean_object* v___x_6435_; lean_object* v___x_6436_; size_t v___x_6437_; size_t v___x_6438_; 
v___x_6434_ = lean_array_uget_borrowed(v_as_6429_, v_i_6430_);
lean_inc(v___x_6434_);
v___x_6435_ = l_Lean_Parser_Tactic_getConfigItems(v___x_6434_);
v___x_6436_ = l_Array_append___redArg(v_b_6432_, v___x_6435_);
lean_dec_ref(v___x_6435_);
v___x_6437_ = ((size_t)1ULL);
v___x_6438_ = lean_usize_add(v_i_6430_, v___x_6437_);
v_i_6430_ = v___x_6438_;
v_b_6432_ = v___x_6436_;
goto _start;
}
else
{
return v_b_6432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0___boxed(lean_object* v_as_6440_, lean_object* v_i_6441_, lean_object* v_stop_6442_, lean_object* v_b_6443_){
_start:
{
size_t v_i_boxed_6444_; size_t v_stop_boxed_6445_; lean_object* v_res_6446_; 
v_i_boxed_6444_ = lean_unbox_usize(v_i_6441_);
lean_dec(v_i_6441_);
v_stop_boxed_6445_ = lean_unbox_usize(v_stop_6442_);
lean_dec(v_stop_6442_);
v_res_6446_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Parser_Tactic_getConfigItems_spec__0(v_as_6440_, v_i_boxed_6444_, v_stop_boxed_6445_, v_b_6443_);
lean_dec_ref(v_as_6440_);
return v_res_6446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_mkOptConfig(lean_object* v_items_6447_){
_start:
{
lean_object* v___x_6448_; lean_object* v___x_6449_; lean_object* v___x_6450_; lean_object* v___x_6451_; lean_object* v___x_6452_; 
v___x_6448_ = ((lean_object*)(l_Lean_Parser_Tactic_getConfigItems___closed__2));
v___x_6449_ = lean_box(2);
v___x_6450_ = ((lean_object*)(l_Lean_mkOptionalNode___closed__1));
v___x_6451_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6451_, 0, v___x_6449_);
lean_ctor_set(v___x_6451_, 1, v___x_6450_);
lean_ctor_set(v___x_6451_, 2, v_items_6447_);
v___x_6452_ = l_Lean_Syntax_node1(v___x_6449_, v___x_6448_, v___x_6451_);
return v___x_6452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Tactic_appendConfig(lean_object* v_cfg_6453_, lean_object* v_cfg_x27_6454_){
_start:
{
lean_object* v___x_6455_; lean_object* v___x_6456_; lean_object* v___x_6457_; lean_object* v___x_6458_; 
v___x_6455_ = l_Lean_Parser_Tactic_getConfigItems(v_cfg_6453_);
v___x_6456_ = l_Lean_Parser_Tactic_getConfigItems(v_cfg_x27_6454_);
v___x_6457_ = l_Array_append___redArg(v___x_6455_, v___x_6456_);
lean_dec_ref(v___x_6456_);
v___x_6458_ = l_Lean_Parser_Tactic_mkOptConfig(v___x_6457_);
return v___x_6458_;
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
