// Lean compiler output
// Module: Lean.Elab.DeclModifiers
// Imports: public import Lean.DocString.Add public import Lean.Linter.Init meta import Lean.Parser.Command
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Elab_pushInfoLeaf___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConstWithLevelParams___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName(lean_object*);
uint8_t lean_is_reserved_name(lean_object*, lean_object*);
lean_object* l_Lean_withEnv___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_addProtected(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
lean_object* l_Lean_Elab_elabDeclAttrs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAtomic(lean_object*);
uint8_t l_Lean_isStructure(lean_object*, lean_object*);
lean_object* l_Lean_getStructureFieldsFlattened(lean_object*, lean_object*, uint8_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Std_instToFormatFormat___lam__0___boxed(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Format_joinSep___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Function_comp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Linter_logLintIf___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Attribute_marksDeprecated___boxed(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__0_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__0_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__0_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__1_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "redundantVisibility"};
static const lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__1_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__1_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__2_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__0_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__2_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__2_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__1_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(202, 183, 142, 94, 198, 206, 172, 100)}};
static const lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__2_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__2_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__3_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "warn on redundant `private`/`public` visibility modifiers"};
static const lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__3_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__3_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__4_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__3_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__4_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__4_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__6_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__6_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__6_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__0_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(219, 182, 224, 198, 198, 122, 225, 30)}};
static const lean_ctor_object l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__6_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__6_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__1_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(255, 159, 36, 111, 164, 106, 106, 218)}};
static const lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__6_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__6_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_linter_redundantVisibility;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__1;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__2;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4;
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "a non-private declaration `"};
static const lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1;
static const lean_string_object l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` has already been declared"};
static const lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__2_value;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__5(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "a private declaration `"};
static const lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__0 = (const lean_object*)&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__0 = (const lean_object*)&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1;
static const lean_string_object l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "` is a reserved name"};
static const lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__2 = (const lean_object*)&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__2_value;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "private declaration `"};
static const lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__0 = (const lean_object*)&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_regular_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_regular_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_regular_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_regular_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_private_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_private_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_private_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_private_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_public_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_public_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_public_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_public_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_instInhabitedVisibility_default;
LEAN_EXPORT uint8_t l_Lean_Elab_instInhabitedVisibility;
static const lean_string_object l_Lean_Elab_instToStringVisibility___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l_Lean_Elab_instToStringVisibility___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_instToStringVisibility___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_instToStringVisibility___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l_Lean_Elab_instToStringVisibility___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_instToStringVisibility___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_instToStringVisibility___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l_Lean_Elab_instToStringVisibility___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_instToStringVisibility___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_instToStringVisibility___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_instToStringVisibility___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Elab_instToStringVisibility___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_instToStringVisibility___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instToStringVisibility___closed__0 = (const lean_object*)&l_Lean_Elab_instToStringVisibility___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instToStringVisibility = (const lean_object*)&l_Lean_Elab_instToStringVisibility___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Visibility_isPrivate(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_isPrivate___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Visibility_isPublic(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_isPublic___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Visibility_isInferredPublic(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_isInferredPublic___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___lam__2(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "; the modifier has no effect"};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__0_value;
static lean_once_cell_t l_Lean_Elab_elabVisibility___redArg___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__1;
static const lean_string_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "`public` is the default visibility"};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__2_value;
static lean_once_cell_t l_Lean_Elab_elabVisibility___redArg___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__3;
static const lean_string_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__4 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__4_value;
static const lean_string_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = " inside a `public section`"};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__5 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__5_value;
static const lean_string_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__6 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__6_value;
static const lean_string_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__7 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__7_value;
static const lean_ctor_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__6_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__7_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_instToStringVisibility___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(213, 248, 16, 228, 25, 227, 72, 143)}};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8_value;
static const lean_ctor_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__6_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9_value_aux_1),((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__7_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9_value_aux_2),((lean_object*)&l_Lean_Elab_instToStringVisibility___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(99, 134, 241, 204, 211, 206, 124, 144)}};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9_value;
static const lean_string_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "unexpected visibility modifier"};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__10 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__10_value;
static lean_once_cell_t l_Lean_Elab_elabVisibility___redArg___lam__3___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__11;
static const lean_string_object l_Lean_Elab_elabVisibility___redArg___lam__3___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 115, .m_capacity = 115, .m_length = 114, .m_data = "`private` has no effect in a `module` file outside `public section`; declarations are already `private` by default"};
static const lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__12 = (const lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__12_value;
static lean_once_cell_t l_Lean_Elab_elabVisibility___redArg___lam__3___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___closed__13;
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_partial_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_partial_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_partial_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_partial_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_nonrec_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_nonrec_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_nonrec_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_nonrec_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_default_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_default_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_default_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_default_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_instInhabitedRecKind_default;
LEAN_EXPORT uint8_t l_Lean_Elab_instInhabitedRecKind;
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_regular_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_regular_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_regular_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_regular_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_meta_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_meta_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_meta_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_meta_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_noncomputable_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_noncomputable_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_noncomputable_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_noncomputable_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_instInhabitedComputeKind_default;
LEAN_EXPORT uint8_t l_Lean_Elab_instInhabitedComputeKind;
LEAN_EXPORT uint8_t l_Lean_Elab_instBEqComputeKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_instBEqComputeKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_instBEqComputeKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_instBEqComputeKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instBEqComputeKind___closed__0 = (const lean_object*)&l_Lean_Elab_instBEqComputeKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instBEqComputeKind = (const lean_object*)&l_Lean_Elab_instBEqComputeKind___closed__0_value;
static const lean_string_object l_Lean_Elab_instReprComputeKind_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Elab.ComputeKind.regular"};
static const lean_object* l_Lean_Elab_instReprComputeKind_repr___closed__0 = (const lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__0_value;
static const lean_ctor_object l_Lean_Elab_instReprComputeKind_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__0_value)}};
static const lean_object* l_Lean_Elab_instReprComputeKind_repr___closed__1 = (const lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__1_value;
static const lean_string_object l_Lean_Elab_instReprComputeKind_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Elab.ComputeKind.meta"};
static const lean_object* l_Lean_Elab_instReprComputeKind_repr___closed__2 = (const lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__2_value;
static const lean_ctor_object l_Lean_Elab_instReprComputeKind_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__2_value)}};
static const lean_object* l_Lean_Elab_instReprComputeKind_repr___closed__3 = (const lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__3_value;
static const lean_string_object l_Lean_Elab_instReprComputeKind_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Elab.ComputeKind.noncomputable"};
static const lean_object* l_Lean_Elab_instReprComputeKind_repr___closed__4 = (const lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__4_value;
static const lean_ctor_object l_Lean_Elab_instReprComputeKind_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__4_value)}};
static const lean_object* l_Lean_Elab_instReprComputeKind_repr___closed__5 = (const lean_object*)&l_Lean_Elab_instReprComputeKind_repr___closed__5_value;
static lean_once_cell_t l_Lean_Elab_instReprComputeKind_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instReprComputeKind_repr___closed__6;
static lean_once_cell_t l_Lean_Elab_instReprComputeKind_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instReprComputeKind_repr___closed__7;
LEAN_EXPORT lean_object* l_Lean_Elab_instReprComputeKind_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_instReprComputeKind_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_instReprComputeKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_instReprComputeKind_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instReprComputeKind___closed__0 = (const lean_object*)&l_Lean_Elab_instReprComputeKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instReprComputeKind = (const lean_object*)&l_Lean_Elab_instReprComputeKind___closed__0_value;
static const lean_array_object l_Lean_Elab_instInhabitedModifiers_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_instInhabitedModifiers_default___closed__0 = (const lean_object*)&l_Lean_Elab_instInhabitedModifiers_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_instInhabitedModifiers_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_instInhabitedModifiers_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 2, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_instInhabitedModifiers_default___closed__1 = (const lean_object*)&l_Lean_Elab_instInhabitedModifiers_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedModifiers_default = (const lean_object*)&l_Lean_Elab_instInhabitedModifiers_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedModifiers = (const lean_object*)&l_Lean_Elab_instInhabitedModifiers_default___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isPrivate(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isPrivate___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isPublic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isPublic___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isInferredPublic(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isInferredPublic___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isPartial(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isPartial___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isNonrec(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isNonrec___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isMeta(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isMeta___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isNoncomputable(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isNoncomputable___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_addAttr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_addFirstAttr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Modifiers_filterAttrs_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Modifiers_filterAttrs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_filterAttrs(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Modifiers_anyAttr_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Modifiers_anyAttr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_anyAttr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_anyAttr___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@["};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Elab_instToFormatModifiers___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instToFormatModifiers___lam__0___closed__2;
static lean_once_cell_t l_Lean_Elab_instToFormatModifiers___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instToFormatModifiers___lam__0___closed__3;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__0___closed__5_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "local "};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__0___closed__6 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__0___closed__6_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "scoped "};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__0___closed__7 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__0___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Elab_instToFormatModifiers___lam__0(lean_object*);
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__0_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__3_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_Elab_instToFormatModifiers___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__5;
static lean_once_cell_t l_Lean_Elab_instToFormatModifiers___lam__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__6;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__4_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__8 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__8_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unsafe"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__9 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__9_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__9_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__10 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__10_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__11 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__11_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "partial"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__12 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__12_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__12_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__13 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__13_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__13_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__14 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__14_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "nonrec"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__15 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__15_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__15_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__16 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__16_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__16_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__17 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__17_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__18 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__18_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__18_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__19 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__19_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__19_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__20 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__20_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "noncomputable"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__21 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__21_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__21_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__22 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__22_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__22_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__23 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__23_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "protected"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__24 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__24_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__24_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__25 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__25_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__25_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__26 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__26_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToStringVisibility___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__27 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__27_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__27_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__28 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__28_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToStringVisibility___lam__0___closed__2_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__29 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__29_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__29_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__30 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__30_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "/--"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__31 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__31_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__31_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__32 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__32_value;
static const lean_string_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-/"};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__33 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__33_value;
static const lean_ctor_object l_Lean_Elab_instToFormatModifiers___lam__1___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__33_value)}};
static const lean_object* l_Lean_Elab_instToFormatModifiers___lam__1___closed__34 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__34_value;
LEAN_EXPORT lean_object* l_Lean_Elab_instToFormatModifiers___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_instToFormatModifiers___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_instToFormatModifiers___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instToFormatModifiers___closed__0 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___closed__0_value;
static const lean_closure_object l_Lean_Elab_instToFormatModifiers___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_instToFormatFormat___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instToFormatModifiers___closed__1 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___closed__1_value;
static const lean_closure_object l_Lean_Elab_instToFormatModifiers___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_instToFormatModifiers___lam__1, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Elab_instToFormatModifiers___closed__0_value),((lean_object*)&l_Lean_Elab_instToFormatModifiers___closed__1_value)} };
static const lean_object* l_Lean_Elab_instToFormatModifiers___closed__2 = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instToFormatModifiers = (const lean_object*)&l_Lean_Elab_instToFormatModifiers___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_instToStringModifiers___lam__0(lean_object*);
static const lean_closure_object l_Lean_Elab_instToStringModifiers___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_instToStringModifiers___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instToStringModifiers___closed__0 = (const lean_object*)&l_Lean_Elab_instToStringModifiers___closed__0_value;
static const lean_closure_object l_Lean_Elab_instToStringModifiers___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_comp, .m_arity = 6, .m_num_fixed = 5, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_instToStringModifiers___closed__0_value),((lean_object*)&l_Lean_Elab_instToFormatModifiers___closed__2_value)} };
static const lean_object* l_Lean_Elab_instToStringModifiers___closed__1 = (const lean_object*)&l_Lean_Elab_instToStringModifiers___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instToStringModifiers = (const lean_object*)&l_Lean_Elab_instToStringModifiers___closed__1_value;
static const lean_string_object l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unexpected doc string"};
static const lean_object* l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__1;
static const lean_string_object l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "commentBody"};
static const lean_object* l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDocComment_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDocComment_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDocComment_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDocComment_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__3(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__3___boxed(lean_object**);
static const lean_ctor_object l_Lean_Elab_elabModifiers___redArg___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabModifiers___redArg___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabModifiers___redArg___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__6_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabModifiers___redArg___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabModifiers___redArg___closed__0_value_aux_1),((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__7_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_elabModifiers___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabModifiers___redArg___closed__0_value_aux_2),((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(103, 175, 198, 167, 172, 79, 14, 207)}};
static const lean_object* l_Lean_Elab_elabModifiers___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_elabModifiers___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_elabModifiers___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabModifiers___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabModifiers___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__6_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabModifiers___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabModifiers___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__7_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_elabModifiers___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabModifiers___redArg___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_instToFormatModifiers___lam__1___closed__18_value),LEAN_SCALAR_PTR_LITERAL(124, 247, 59, 43, 44, 177, 111, 66)}};
static const lean_object* l_Lean_Elab_elabModifiers___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_elabModifiers___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "invalid declaration name `"};
static const lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1;
static const lean_string_object l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "`, structure `"};
static const lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3;
static const lean_string_object l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "` has field `"};
static const lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__4 = (const lean_object*)&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__4_value;
static lean_once_cell_t l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5;
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_mkDeclName___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "protected declarations must be in a namespace"};
static const lean_object* l_Lean_Elab_mkDeclName___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_mkDeclName___redArg___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__5___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_mkDeclName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_root_"};
static const lean_object* l_Lean_Elab_mkDeclName___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_mkDeclName___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_mkDeclName___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_mkDeclName___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(184, 175, 53, 50, 212, 152, 178, 8)}};
static const lean_object* l_Lean_Elab_mkDeclName___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_mkDeclName___redArg___closed__1_value;
static const lean_string_object l_Lean_Elab_mkDeclName___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 94, .m_capacity = 94, .m_length = 93, .m_data = "invalid declaration name `_root_`, `_root_` is a prefix used to refer to the 'root' namespace"};
static const lean_object* l_Lean_Elab_mkDeclName___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_mkDeclName___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Elab_mkDeclName___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_mkDeclName___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_expandDeclIdCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_expandDeclIdCore___closed__0 = (const lean_object*)&l_Lean_Elab_expandDeclIdCore___closed__0_value;
static const lean_string_object l_Lean_Elab_expandDeclIdCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_expandDeclIdCore___closed__1 = (const lean_object*)&l_Lean_Elab_expandDeclIdCore___closed__1_value;
static const lean_ctor_object l_Lean_Elab_expandDeclIdCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_expandDeclIdCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_expandDeclIdCore___closed__2 = (const lean_object*)&l_Lean_Elab_expandDeclIdCore___closed__2_value;
static const lean_ctor_object l_Lean_Elab_expandDeclIdCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Elab_expandDeclIdCore___closed__2_value),((lean_object*)&l_Lean_Elab_expandDeclIdCore___closed__0_value)}};
static const lean_object* l_Lean_Elab_expandDeclIdCore___closed__3 = (const lean_object*)&l_Lean_Elab_expandDeclIdCore___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclIdCore(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclIdCore___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__0;
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__16(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__2;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__3 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__3_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__24;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__3;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__4;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__6;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__5(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__0___boxed, .m_arity = 9, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___closed__0 = (const lean_object*)&l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__4(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Elab_expandDeclId_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Elab_expandDeclId_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "a universe level named `"};
static const lean_object* l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_expandDeclId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__0_value;
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__1_value;
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__2_value;
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__3_value;
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__4_value;
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__5_value;
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__0_value),((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__7_value),((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__2_value),((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__3_value),((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__4_value),((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__5_value)}};
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__8_value),((lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__6_value)}};
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__9_value;
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Attribute_marksDeprecated___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__10 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__10_value;
static const lean_closure_object l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_38_ = ((lean_object*)(l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__2_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_));
v___x_39_ = ((lean_object*)(l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__4_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_));
v___x_40_ = ((lean_object*)(l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__6_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4__spec__0(v___x_38_, v___x_39_, v___x_40_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4____boxed(lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_();
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
return v_res_44_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_45_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_46_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0);
v___x_47_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_47_, 0, v___x_46_);
return v___x_47_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = lean_unsigned_to_nat(32u);
v___x_49_ = lean_mk_empty_array_with_capacity(v___x_48_);
v___x_50_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_50_, 0, v___x_49_);
return v___x_50_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3(void){
_start:
{
size_t v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_51_ = ((size_t)5ULL);
v___x_52_ = lean_unsigned_to_nat(0u);
v___x_53_ = lean_unsigned_to_nat(32u);
v___x_54_ = lean_mk_empty_array_with_capacity(v___x_53_);
v___x_55_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__2, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__2_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__2);
v___x_56_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v___x_54_);
lean_ctor_set(v___x_56_, 2, v___x_52_);
lean_ctor_set(v___x_56_, 3, v___x_52_);
lean_ctor_set_usize(v___x_56_, 4, v___x_51_);
return v___x_56_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_57_ = lean_box(1);
v___x_58_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3);
v___x_59_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__1);
v___x_60_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_60_, 0, v___x_59_);
lean_ctor_set(v___x_60_, 1, v___x_58_);
lean_ctor_set(v___x_60_, 2, v___x_57_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0(lean_object* v_____do__lift_61_, uint8_t v___x_62_, lean_object* v_inst_63_, lean_object* v_inst_64_, lean_object* v_____do__lift_65_){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_66_ = lean_box(0);
v___x_67_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v_____do__lift_61_);
v___x_68_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4);
v___x_69_ = lean_box(0);
v___x_70_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_70_, 0, v___x_67_);
lean_ctor_set(v___x_70_, 1, v___x_68_);
lean_ctor_set(v___x_70_, 2, v___x_69_);
lean_ctor_set(v___x_70_, 3, v_____do__lift_65_);
lean_ctor_set_uint8(v___x_70_, sizeof(void*)*4, v___x_62_);
lean_ctor_set_uint8(v___x_70_, sizeof(void*)*4 + 1, v___x_62_);
v___x_71_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_71_, 0, v___x_70_);
v___x_72_ = l_Lean_Elab_pushInfoLeaf___redArg(v_inst_63_, v_inst_64_, v___x_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___boxed(lean_object* v_____do__lift_73_, lean_object* v___x_74_, lean_object* v_inst_75_, lean_object* v_inst_76_, lean_object* v_____do__lift_77_){
_start:
{
uint8_t v___x_705__boxed_78_; lean_object* v_res_79_; 
v___x_705__boxed_78_ = lean_unbox(v___x_74_);
v_res_79_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0(v_____do__lift_73_, v___x_705__boxed_78_, v_inst_75_, v_inst_76_, v_____do__lift_77_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__1(uint8_t v___x_80_, lean_object* v_inst_81_, lean_object* v_inst_82_, lean_object* v_inst_83_, lean_object* v_inst_84_, lean_object* v_declName_85_, lean_object* v_toBind_86_, lean_object* v_____do__lift_87_){
_start:
{
lean_object* v___x_88_; lean_object* v___f_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_88_ = lean_box(v___x_80_);
lean_inc_ref(v_inst_81_);
v___f_89_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_89_, 0, v_____do__lift_87_);
lean_closure_set(v___f_89_, 1, v___x_88_);
lean_closure_set(v___f_89_, 2, v_inst_81_);
lean_closure_set(v___f_89_, 3, v_inst_82_);
v___x_90_ = l_Lean_mkConstWithLevelParams___redArg(v_inst_81_, v_inst_83_, v_inst_84_, v_declName_85_);
v___x_91_ = lean_apply_4(v_toBind_86_, lean_box(0), lean_box(0), v___x_90_, v___f_89_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__1___boxed(lean_object* v___x_92_, lean_object* v_inst_93_, lean_object* v_inst_94_, lean_object* v_inst_95_, lean_object* v_inst_96_, lean_object* v_declName_97_, lean_object* v_toBind_98_, lean_object* v_____do__lift_99_){
_start:
{
uint8_t v___x_749__boxed_100_; lean_object* v_res_101_; 
v___x_749__boxed_100_ = lean_unbox(v___x_92_);
v_res_101_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__1(v___x_749__boxed_100_, v_inst_93_, v_inst_94_, v_inst_95_, v_inst_96_, v_declName_97_, v_toBind_98_, v_____do__lift_99_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__2(lean_object* v_toMonadRef_102_, uint8_t v___x_103_, lean_object* v_inst_104_, lean_object* v_inst_105_, lean_object* v_inst_106_, lean_object* v_inst_107_, lean_object* v_toBind_108_, lean_object* v_declName_109_){
_start:
{
lean_object* v_getRef_110_; lean_object* v___x_111_; lean_object* v___f_112_; lean_object* v___x_113_; 
v_getRef_110_ = lean_ctor_get(v_toMonadRef_102_, 0);
lean_inc(v_getRef_110_);
lean_dec_ref(v_toMonadRef_102_);
v___x_111_ = lean_box(v___x_103_);
lean_inc(v_toBind_108_);
v___f_112_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_112_, 0, v___x_111_);
lean_closure_set(v___f_112_, 1, v_inst_104_);
lean_closure_set(v___f_112_, 2, v_inst_105_);
lean_closure_set(v___f_112_, 3, v_inst_106_);
lean_closure_set(v___f_112_, 4, v_inst_107_);
lean_closure_set(v___f_112_, 5, v_declName_109_);
lean_closure_set(v___f_112_, 6, v_toBind_108_);
v___x_113_ = lean_apply_4(v_toBind_108_, lean_box(0), lean_box(0), v_getRef_110_, v___f_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__2___boxed(lean_object* v_toMonadRef_114_, lean_object* v___x_115_, lean_object* v_inst_116_, lean_object* v_inst_117_, lean_object* v_inst_118_, lean_object* v_inst_119_, lean_object* v_toBind_120_, lean_object* v_declName_121_){
_start:
{
uint8_t v___x_775__boxed_122_; lean_object* v_res_123_; 
v___x_775__boxed_122_ = lean_unbox(v___x_115_);
v_res_123_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__2(v_toMonadRef_114_, v___x_775__boxed_122_, v_inst_116_, v_inst_117_, v_inst_118_, v_inst_119_, v_toBind_120_, v_declName_121_);
return v_res_123_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = ((lean_object*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__0));
v___x_126_ = l_Lean_stringToMessageData(v___x_125_);
return v___x_126_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = ((lean_object*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__2));
v___x_129_ = l_Lean_stringToMessageData(v___x_128_);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3(lean_object* v_val_130_, uint8_t v___x_131_, lean_object* v_inst_132_, lean_object* v_inst_133_, lean_object* v_____r_134_){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_135_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1);
v___x_136_ = l_Lean_MessageData_ofConstName(v_val_130_, v___x_131_);
v___x_137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_135_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
v___x_138_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_139_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_139_, 0, v___x_137_);
lean_ctor_set(v___x_139_, 1, v___x_138_);
v___x_140_ = l_Lean_throwError___redArg(v_inst_132_, v_inst_133_, v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___boxed(lean_object* v_val_141_, lean_object* v___x_142_, lean_object* v_inst_143_, lean_object* v_inst_144_, lean_object* v_____r_145_){
_start:
{
uint8_t v___x_809__boxed_146_; lean_object* v_res_147_; 
v___x_809__boxed_146_ = lean_unbox(v___x_142_);
v_res_147_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3(v_val_141_, v___x_809__boxed_146_, v_inst_143_, v_inst_144_, v_____r_145_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__4(lean_object* v_declName_148_, lean_object* v_toPure_149_, lean_object* v_env_150_, lean_object* v_inst_151_, lean_object* v_inst_152_, lean_object* v_addInfo_153_, lean_object* v_toBind_154_, lean_object* v_____r_155_){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = l_Lean_privateToUserName_x3f(v_declName_148_);
if (!lean_is_scalar(v___x_156_))
{
lean_object* v_val_159_; uint8_t v___x_160_; uint8_t v___x_161_; 
v_val_159_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_val_159_);
lean_dec_ref_known(v___x_156_, 1);
v___x_160_ = 1;
v___x_161_ = l_Lean_Environment_contains(v_env_150_, v_val_159_, v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; 
lean_dec(v_val_159_);
lean_dec(v_toBind_154_);
lean_dec(v_addInfo_153_);
lean_dec_ref(v_inst_152_);
lean_dec_ref(v_inst_151_);
v___x_162_ = lean_box(0);
v___x_163_ = lean_apply_2(v_toPure_149_, lean_box(0), v___x_162_);
return v___x_163_;
}
else
{
lean_object* v___x_164_; lean_object* v___f_165_; lean_object* v___x_166_; lean_object* v___x_167_; 
lean_dec(v_toPure_149_);
v___x_164_ = lean_box(v___x_160_);
lean_inc(v_val_159_);
v___f_165_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___boxed), 5, 4);
lean_closure_set(v___f_165_, 0, v_val_159_);
lean_closure_set(v___f_165_, 1, v___x_164_);
lean_closure_set(v___f_165_, 2, v_inst_151_);
lean_closure_set(v___f_165_, 3, v_inst_152_);
v___x_166_ = lean_apply_1(v_addInfo_153_, v_val_159_);
v___x_167_ = lean_apply_4(v_toBind_154_, lean_box(0), lean_box(0), v___x_166_, v___f_165_);
return v___x_167_;
}
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; 
lean_dec(v_toBind_154_);
lean_dec(v_addInfo_153_);
lean_dec_ref(v_inst_152_);
lean_dec_ref(v_inst_151_);
v___x_157_ = lean_box(0);
v___x_158_ = lean_apply_2(v_toPure_149_, lean_box(0), v___x_157_);
return v___x_158_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__4___boxed(lean_object* v_declName_168_, lean_object* v_toPure_169_, lean_object* v_env_170_, lean_object* v_inst_171_, lean_object* v_inst_172_, lean_object* v_addInfo_173_, lean_object* v_toBind_174_, lean_object* v_____r_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__4(v_declName_168_, v_toPure_169_, v_env_170_, v_inst_171_, v_inst_172_, v_addInfo_173_, v_toBind_174_, v_____r_175_);
lean_dec_ref(v_env_170_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__5(lean_object* v___f_177_, lean_object* v_____r_178_){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = lean_apply_1(v___f_177_, v_____r_178_);
return v___x_179_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1(void){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_181_ = ((lean_object*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__0));
v___x_182_ = l_Lean_stringToMessageData(v___x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6(lean_object* v_declName_183_, uint8_t v___x_184_, lean_object* v_inst_185_, lean_object* v_inst_186_, lean_object* v_toBind_187_, lean_object* v___f_188_, lean_object* v_____r_189_){
_start:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_190_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1);
v___x_191_ = l_Lean_MessageData_ofConstName(v_declName_183_, v___x_184_);
v___x_192_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_192_, 0, v___x_190_);
lean_ctor_set(v___x_192_, 1, v___x_191_);
v___x_193_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_194_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_192_);
lean_ctor_set(v___x_194_, 1, v___x_193_);
v___x_195_ = l_Lean_throwError___redArg(v_inst_185_, v_inst_186_, v___x_194_);
v___x_196_ = lean_apply_4(v_toBind_187_, lean_box(0), lean_box(0), v___x_195_, v___f_188_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___boxed(lean_object* v_declName_197_, lean_object* v___x_198_, lean_object* v_inst_199_, lean_object* v_inst_200_, lean_object* v_toBind_201_, lean_object* v___f_202_, lean_object* v_____r_203_){
_start:
{
uint8_t v___x_889__boxed_204_; lean_object* v_res_205_; 
v___x_889__boxed_204_ = lean_unbox(v___x_198_);
v_res_205_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6(v_declName_197_, v___x_889__boxed_204_, v_inst_199_, v_inst_200_, v_toBind_201_, v___f_202_, v_____r_203_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__7(lean_object* v_env_206_, lean_object* v_declName_207_, lean_object* v___f_208_, lean_object* v_inst_209_, lean_object* v_inst_210_, lean_object* v_toBind_211_, lean_object* v___f_212_, lean_object* v_addInfo_213_, lean_object* v_____r_214_){
_start:
{
lean_object* v___x_215_; uint8_t v___x_216_; uint8_t v___x_217_; 
lean_inc(v_declName_207_);
v___x_215_ = l_Lean_mkPrivateName(v_env_206_, v_declName_207_);
v___x_216_ = 1;
v___x_217_ = l_Lean_Environment_contains(v_env_206_, v___x_215_, v___x_216_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; lean_object* v___x_219_; 
lean_dec(v___x_215_);
lean_dec(v_addInfo_213_);
lean_dec(v___f_212_);
lean_dec(v_toBind_211_);
lean_dec_ref(v_inst_210_);
lean_dec_ref(v_inst_209_);
lean_dec(v_declName_207_);
v___x_218_ = lean_box(0);
v___x_219_ = lean_apply_1(v___f_208_, v___x_218_);
return v___x_219_;
}
else
{
lean_object* v___x_220_; lean_object* v___f_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
lean_dec(v___f_208_);
v___x_220_ = lean_box(v___x_216_);
lean_inc(v_toBind_211_);
v___f_221_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___boxed), 7, 6);
lean_closure_set(v___f_221_, 0, v_declName_207_);
lean_closure_set(v___f_221_, 1, v___x_220_);
lean_closure_set(v___f_221_, 2, v_inst_209_);
lean_closure_set(v___f_221_, 3, v_inst_210_);
lean_closure_set(v___f_221_, 4, v_toBind_211_);
lean_closure_set(v___f_221_, 5, v___f_212_);
v___x_222_ = lean_apply_1(v_addInfo_213_, v___x_215_);
v___x_223_ = lean_apply_4(v_toBind_211_, lean_box(0), lean_box(0), v___x_222_, v___f_221_);
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__7___boxed(lean_object* v_env_224_, lean_object* v_declName_225_, lean_object* v___f_226_, lean_object* v_inst_227_, lean_object* v_inst_228_, lean_object* v_toBind_229_, lean_object* v___f_230_, lean_object* v_addInfo_231_, lean_object* v_____r_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__7(v_env_224_, v_declName_225_, v___f_226_, v_inst_227_, v_inst_228_, v_toBind_229_, v___f_230_, v_addInfo_231_, v_____r_232_);
lean_dec_ref(v_env_224_);
return v_res_233_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_235_ = ((lean_object*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__0));
v___x_236_ = l_Lean_stringToMessageData(v___x_235_);
return v___x_236_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = ((lean_object*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__2));
v___x_239_ = l_Lean_stringToMessageData(v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9(lean_object* v_declName_240_, uint8_t v___x_241_, lean_object* v_inst_242_, lean_object* v_inst_243_, lean_object* v_toBind_244_, lean_object* v___f_245_, lean_object* v_env_246_, lean_object* v___f_247_, lean_object* v_____do__lift_248_){
_start:
{
lean_object* v___x_257_; uint8_t v___x_258_; 
lean_inc(v_declName_240_);
v___x_257_ = l_Lean_privateToUserName(v_declName_240_);
v___x_258_ = lean_is_reserved_name(v_env_246_, v___x_257_);
lean_dec(v___x_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; uint8_t v___x_260_; 
lean_inc(v_declName_240_);
v___x_259_ = l_Lean_mkPrivateName(v_____do__lift_248_, v_declName_240_);
v___x_260_ = lean_is_reserved_name(v_env_246_, v___x_259_);
lean_dec(v___x_259_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; lean_object* v___x_262_; 
lean_dec(v___f_245_);
lean_dec(v_toBind_244_);
lean_dec_ref(v_inst_243_);
lean_dec_ref(v_inst_242_);
lean_dec(v_declName_240_);
v___x_261_ = lean_box(0);
v___x_262_ = lean_apply_1(v___f_247_, v___x_261_);
return v___x_262_;
}
else
{
lean_dec(v___f_247_);
goto v___jp_249_;
}
}
else
{
lean_dec(v___f_247_);
goto v___jp_249_;
}
v___jp_249_:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_250_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_251_ = l_Lean_MessageData_ofConstName(v_declName_240_, v___x_241_);
v___x_252_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_250_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
v___x_253_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3);
v___x_254_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_252_);
lean_ctor_set(v___x_254_, 1, v___x_253_);
v___x_255_ = l_Lean_throwError___redArg(v_inst_242_, v_inst_243_, v___x_254_);
v___x_256_ = lean_apply_4(v_toBind_244_, lean_box(0), lean_box(0), v___x_255_, v___f_245_);
return v___x_256_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___boxed(lean_object* v_declName_263_, lean_object* v___x_264_, lean_object* v_inst_265_, lean_object* v_inst_266_, lean_object* v_toBind_267_, lean_object* v___f_268_, lean_object* v_env_269_, lean_object* v___f_270_, lean_object* v_____do__lift_271_){
_start:
{
uint8_t v___x_966__boxed_272_; lean_object* v_res_273_; 
v___x_966__boxed_272_ = lean_unbox(v___x_264_);
v_res_273_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9(v_declName_263_, v___x_966__boxed_272_, v_inst_265_, v_inst_266_, v_toBind_267_, v___f_268_, v_env_269_, v___f_270_, v_____do__lift_271_);
lean_dec_ref(v_____do__lift_271_);
lean_dec_ref(v_env_269_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__8(lean_object* v_toBind_274_, lean_object* v_getEnv_275_, lean_object* v___f_276_, lean_object* v_____r_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = lean_apply_4(v_toBind_274_, lean_box(0), lean_box(0), v_getEnv_275_, v___f_276_);
return v___x_278_;
}
}
static lean_object* _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = ((lean_object*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__0));
v___x_281_ = l_Lean_stringToMessageData(v___x_280_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11(lean_object* v_declName_282_, uint8_t v___x_283_, lean_object* v_inst_284_, lean_object* v_inst_285_, lean_object* v_toBind_286_, lean_object* v___f_287_, lean_object* v___f_288_, lean_object* v_____r_289_){
_start:
{
lean_object* v___x_290_; 
lean_inc(v_declName_282_);
v___x_290_ = l_Lean_privateToUserName_x3f(v_declName_282_);
if (!lean_is_scalar(v___x_290_))
{
lean_object* v_val_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
lean_dec(v___f_287_);
lean_dec(v_declName_282_);
v_val_298_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_val_298_);
lean_dec_ref_known(v___x_290_, 1);
v___x_299_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1);
v___x_300_ = l_Lean_MessageData_ofConstName(v_val_298_, v___x_283_);
v___x_301_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_301_, 0, v___x_299_);
lean_ctor_set(v___x_301_, 1, v___x_300_);
v___x_302_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_303_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_303_, 0, v___x_301_);
lean_ctor_set(v___x_303_, 1, v___x_302_);
v___x_304_ = l_Lean_throwError___redArg(v_inst_284_, v_inst_285_, v___x_303_);
v___x_305_ = lean_apply_4(v_toBind_286_, lean_box(0), lean_box(0), v___x_304_, v___f_288_);
return v___x_305_;
}
else
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
lean_dec(v___f_288_);
v___x_291_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_292_ = l_Lean_MessageData_ofConstName(v_declName_282_, v___x_283_);
v___x_293_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_293_, 0, v___x_291_);
lean_ctor_set(v___x_293_, 1, v___x_292_);
v___x_294_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_295_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_293_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
v___x_296_ = l_Lean_throwError___redArg(v_inst_284_, v_inst_285_, v___x_295_);
v___x_297_ = lean_apply_4(v_toBind_286_, lean_box(0), lean_box(0), v___x_296_, v___f_287_);
return v___x_297_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___boxed(lean_object* v_declName_306_, lean_object* v___x_307_, lean_object* v_inst_308_, lean_object* v_inst_309_, lean_object* v_toBind_310_, lean_object* v___f_311_, lean_object* v___f_312_, lean_object* v_____r_313_){
_start:
{
uint8_t v___x_1039__boxed_314_; lean_object* v_res_315_; 
v___x_1039__boxed_314_ = lean_unbox(v___x_307_);
v_res_315_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11(v_declName_306_, v___x_1039__boxed_314_, v_inst_308_, v_inst_309_, v_toBind_310_, v___f_311_, v___f_312_, v_____r_313_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__10(lean_object* v_toMonadRef_316_, lean_object* v_inst_317_, lean_object* v_inst_318_, lean_object* v_inst_319_, lean_object* v_inst_320_, lean_object* v_toBind_321_, lean_object* v_declName_322_, lean_object* v_toPure_323_, lean_object* v_getEnv_324_, lean_object* v_inst_325_, lean_object* v_env_326_){
_start:
{
uint8_t v___x_327_; lean_object* v___x_328_; lean_object* v_addInfo_329_; lean_object* v_env_330_; lean_object* v___f_331_; lean_object* v___f_332_; lean_object* v___f_333_; lean_object* v___f_334_; lean_object* v___x_335_; lean_object* v___f_336_; uint8_t v___x_337_; uint8_t v___x_338_; 
v___x_327_ = 0;
v___x_328_ = lean_box(v___x_327_);
lean_inc_n(v_toBind_321_, 4);
lean_inc_ref_n(v_inst_320_, 4);
lean_inc_ref(v_inst_319_);
lean_inc_ref(v_inst_318_);
lean_inc_ref_n(v_inst_317_, 4);
lean_inc_ref(v_toMonadRef_316_);
v_addInfo_329_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v_addInfo_329_, 0, v_toMonadRef_316_);
lean_closure_set(v_addInfo_329_, 1, v___x_328_);
lean_closure_set(v_addInfo_329_, 2, v_inst_317_);
lean_closure_set(v_addInfo_329_, 3, v_inst_318_);
lean_closure_set(v_addInfo_329_, 4, v_inst_319_);
lean_closure_set(v_addInfo_329_, 5, v_inst_320_);
lean_closure_set(v_addInfo_329_, 6, v_toBind_321_);
v_env_330_ = l_Lean_Environment_setExporting(v_env_326_, v___x_327_);
lean_inc_ref(v_addInfo_329_);
lean_inc_ref_n(v_env_330_, 3);
lean_inc_n(v_declName_322_, 3);
v___f_331_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__4___boxed), 8, 7);
lean_closure_set(v___f_331_, 0, v_declName_322_);
lean_closure_set(v___f_331_, 1, v_toPure_323_);
lean_closure_set(v___f_331_, 2, v_env_330_);
lean_closure_set(v___f_331_, 3, v_inst_317_);
lean_closure_set(v___f_331_, 4, v_inst_320_);
lean_closure_set(v___f_331_, 5, v_addInfo_329_);
lean_closure_set(v___f_331_, 6, v_toBind_321_);
lean_inc_ref(v___f_331_);
v___f_332_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__5), 2, 1);
lean_closure_set(v___f_332_, 0, v___f_331_);
v___f_333_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__7___boxed), 9, 8);
lean_closure_set(v___f_333_, 0, v_env_330_);
lean_closure_set(v___f_333_, 1, v_declName_322_);
lean_closure_set(v___f_333_, 2, v___f_331_);
lean_closure_set(v___f_333_, 3, v_inst_317_);
lean_closure_set(v___f_333_, 4, v_inst_320_);
lean_closure_set(v___f_333_, 5, v_toBind_321_);
lean_closure_set(v___f_333_, 6, v___f_332_);
lean_closure_set(v___f_333_, 7, v_addInfo_329_);
lean_inc_ref(v___f_333_);
v___f_334_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__5), 2, 1);
lean_closure_set(v___f_334_, 0, v___f_333_);
v___x_335_ = lean_box(v___x_327_);
v___f_336_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___boxed), 9, 8);
lean_closure_set(v___f_336_, 0, v_declName_322_);
lean_closure_set(v___f_336_, 1, v___x_335_);
lean_closure_set(v___f_336_, 2, v_inst_317_);
lean_closure_set(v___f_336_, 3, v_inst_320_);
lean_closure_set(v___f_336_, 4, v_toBind_321_);
lean_closure_set(v___f_336_, 5, v___f_334_);
lean_closure_set(v___f_336_, 6, v_env_330_);
lean_closure_set(v___f_336_, 7, v___f_333_);
v___x_337_ = 1;
v___x_338_ = l_Lean_Environment_contains(v_env_330_, v_declName_322_, v___x_337_);
if (v___x_338_ == 0)
{
lean_object* v___x_339_; lean_object* v___x_340_; 
lean_dec(v_declName_322_);
lean_dec_ref(v_inst_320_);
lean_dec_ref(v_inst_318_);
lean_dec_ref(v_toMonadRef_316_);
v___x_339_ = lean_apply_4(v_toBind_321_, lean_box(0), lean_box(0), v_getEnv_324_, v___f_336_);
v___x_340_ = l_Lean_withEnv___redArg(v_inst_317_, v_inst_325_, v_inst_319_, v_env_330_, v___x_339_);
return v___x_340_;
}
else
{
lean_object* v___f_341_; lean_object* v___x_342_; lean_object* v___f_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
lean_inc_n(v_toBind_321_, 3);
v___f_341_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__8), 4, 3);
lean_closure_set(v___f_341_, 0, v_toBind_321_);
lean_closure_set(v___f_341_, 1, v_getEnv_324_);
lean_closure_set(v___f_341_, 2, v___f_336_);
v___x_342_ = lean_box(v___x_337_);
lean_inc_ref(v___f_341_);
lean_inc_ref(v_inst_320_);
lean_inc_ref_n(v_inst_317_, 2);
lean_inc(v_declName_322_);
v___f_343_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___boxed), 8, 7);
lean_closure_set(v___f_343_, 0, v_declName_322_);
lean_closure_set(v___f_343_, 1, v___x_342_);
lean_closure_set(v___f_343_, 2, v_inst_317_);
lean_closure_set(v___f_343_, 3, v_inst_320_);
lean_closure_set(v___f_343_, 4, v_toBind_321_);
lean_closure_set(v___f_343_, 5, v___f_341_);
lean_closure_set(v___f_343_, 6, v___f_341_);
lean_inc_ref(v_inst_319_);
v___x_344_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__2(v_toMonadRef_316_, v___x_327_, v_inst_317_, v_inst_318_, v_inst_319_, v_inst_320_, v_toBind_321_, v_declName_322_);
v___x_345_ = lean_apply_4(v_toBind_321_, lean_box(0), lean_box(0), v___x_344_, v___f_343_);
v___x_346_ = l_Lean_withEnv___redArg(v_inst_317_, v_inst_325_, v_inst_319_, v_env_330_, v___x_345_);
return v___x_346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___redArg(lean_object* v_inst_347_, lean_object* v_inst_348_, lean_object* v_inst_349_, lean_object* v_inst_350_, lean_object* v_inst_351_, lean_object* v_declName_352_){
_start:
{
lean_object* v_toApplicative_353_; lean_object* v_toBind_354_; lean_object* v_getEnv_355_; lean_object* v_toMonadRef_356_; lean_object* v_toPure_357_; lean_object* v___f_358_; lean_object* v___x_359_; 
v_toApplicative_353_ = lean_ctor_get(v_inst_347_, 0);
v_toBind_354_ = lean_ctor_get(v_inst_347_, 1);
lean_inc_n(v_toBind_354_, 2);
v_getEnv_355_ = lean_ctor_get(v_inst_348_, 0);
lean_inc_n(v_getEnv_355_, 2);
v_toMonadRef_356_ = lean_ctor_get(v_inst_349_, 1);
lean_inc_ref(v_toMonadRef_356_);
v_toPure_357_ = lean_ctor_get(v_toApplicative_353_, 1);
lean_inc(v_toPure_357_);
v___f_358_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__10), 11, 10);
lean_closure_set(v___f_358_, 0, v_toMonadRef_356_);
lean_closure_set(v___f_358_, 1, v_inst_347_);
lean_closure_set(v___f_358_, 2, v_inst_351_);
lean_closure_set(v___f_358_, 3, v_inst_348_);
lean_closure_set(v___f_358_, 4, v_inst_349_);
lean_closure_set(v___f_358_, 5, v_toBind_354_);
lean_closure_set(v___f_358_, 6, v_declName_352_);
lean_closure_set(v___f_358_, 7, v_toPure_357_);
lean_closure_set(v___f_358_, 8, v_getEnv_355_);
lean_closure_set(v___f_358_, 9, v_inst_350_);
v___x_359_ = lean_apply_4(v_toBind_354_, lean_box(0), lean_box(0), v_getEnv_355_, v___f_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared(lean_object* v_m_360_, lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_inst_364_, lean_object* v_inst_365_, lean_object* v_declName_366_){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg(v_inst_361_, v_inst_362_, v_inst_363_, v_inst_364_, v_inst_365_, v_declName_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorIdx___impl(uint8_t v_x_368_){
_start:
{
lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_369_ = lean_box(v_x_368_);
v___x_370_ = lean_obj_tag_nat(v___x_369_);
lean_dec(v___x_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorIdx___impl___boxed(lean_object* v_x_371_){
_start:
{
uint8_t v_x_4__boxed_372_; lean_object* v_res_373_; 
v_x_4__boxed_372_ = lean_unbox(v_x_371_);
v_res_373_ = l_Lean_Elab_Visibility_ctorIdx___impl(v_x_4__boxed_372_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorElim___redArg(lean_object* v_k_374_){
_start:
{
lean_inc(v_k_374_);
return v_k_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorElim___redArg___boxed(lean_object* v_k_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l_Lean_Elab_Visibility_ctorElim___redArg(v_k_375_);
lean_dec(v_k_375_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorElim(lean_object* v_motive_377_, lean_object* v_ctorIdx_378_, uint8_t v_t_379_, lean_object* v_h_380_, lean_object* v_k_381_){
_start:
{
lean_inc(v_k_381_);
return v_k_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_ctorElim___boxed(lean_object* v_motive_382_, lean_object* v_ctorIdx_383_, lean_object* v_t_384_, lean_object* v_h_385_, lean_object* v_k_386_){
_start:
{
uint8_t v_t_boxed_387_; lean_object* v_res_388_; 
v_t_boxed_387_ = lean_unbox(v_t_384_);
v_res_388_ = l_Lean_Elab_Visibility_ctorElim(v_motive_382_, v_ctorIdx_383_, v_t_boxed_387_, v_h_385_, v_k_386_);
lean_dec(v_k_386_);
lean_dec(v_ctorIdx_383_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_regular_elim___redArg(lean_object* v_regular_389_){
_start:
{
lean_inc(v_regular_389_);
return v_regular_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_regular_elim___redArg___boxed(lean_object* v_regular_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Lean_Elab_Visibility_regular_elim___redArg(v_regular_390_);
lean_dec(v_regular_390_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_regular_elim(lean_object* v_motive_392_, uint8_t v_t_393_, lean_object* v_h_394_, lean_object* v_regular_395_){
_start:
{
lean_inc(v_regular_395_);
return v_regular_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_regular_elim___boxed(lean_object* v_motive_396_, lean_object* v_t_397_, lean_object* v_h_398_, lean_object* v_regular_399_){
_start:
{
uint8_t v_t_boxed_400_; lean_object* v_res_401_; 
v_t_boxed_400_ = lean_unbox(v_t_397_);
v_res_401_ = l_Lean_Elab_Visibility_regular_elim(v_motive_396_, v_t_boxed_400_, v_h_398_, v_regular_399_);
lean_dec(v_regular_399_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_private_elim___redArg(lean_object* v_private_402_){
_start:
{
lean_inc(v_private_402_);
return v_private_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_private_elim___redArg___boxed(lean_object* v_private_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l_Lean_Elab_Visibility_private_elim___redArg(v_private_403_);
lean_dec(v_private_403_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_private_elim(lean_object* v_motive_405_, uint8_t v_t_406_, lean_object* v_h_407_, lean_object* v_private_408_){
_start:
{
lean_inc(v_private_408_);
return v_private_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_private_elim___boxed(lean_object* v_motive_409_, lean_object* v_t_410_, lean_object* v_h_411_, lean_object* v_private_412_){
_start:
{
uint8_t v_t_boxed_413_; lean_object* v_res_414_; 
v_t_boxed_413_ = lean_unbox(v_t_410_);
v_res_414_ = l_Lean_Elab_Visibility_private_elim(v_motive_409_, v_t_boxed_413_, v_h_411_, v_private_412_);
lean_dec(v_private_412_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_public_elim___redArg(lean_object* v_public_415_){
_start:
{
lean_inc(v_public_415_);
return v_public_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_public_elim___redArg___boxed(lean_object* v_public_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l_Lean_Elab_Visibility_public_elim___redArg(v_public_416_);
lean_dec(v_public_416_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_public_elim(lean_object* v_motive_418_, uint8_t v_t_419_, lean_object* v_h_420_, lean_object* v_public_421_){
_start:
{
lean_inc(v_public_421_);
return v_public_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_public_elim___boxed(lean_object* v_motive_422_, lean_object* v_t_423_, lean_object* v_h_424_, lean_object* v_public_425_){
_start:
{
uint8_t v_t_boxed_426_; lean_object* v_res_427_; 
v_t_boxed_426_ = lean_unbox(v_t_423_);
v_res_427_ = l_Lean_Elab_Visibility_public_elim(v_motive_422_, v_t_boxed_426_, v_h_424_, v_public_425_);
lean_dec(v_public_425_);
return v_res_427_;
}
}
static uint8_t _init_l_Lean_Elab_instInhabitedVisibility_default(void){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = 0;
return v___x_428_;
}
}
static uint8_t _init_l_Lean_Elab_instInhabitedVisibility(void){
_start:
{
uint8_t v___x_429_; 
v___x_429_ = 0;
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instToStringVisibility___lam__0(uint8_t v_x_433_){
_start:
{
switch(v_x_433_)
{
case 0:
{
lean_object* v___x_434_; 
v___x_434_ = ((lean_object*)(l_Lean_Elab_instToStringVisibility___lam__0___closed__0));
return v___x_434_;
}
case 1:
{
lean_object* v___x_435_; 
v___x_435_ = ((lean_object*)(l_Lean_Elab_instToStringVisibility___lam__0___closed__1));
return v___x_435_;
}
case 2:
{
lean_object* v___x_436_; 
v___x_436_ = ((lean_object*)(l_Lean_Elab_instToStringVisibility___lam__0___closed__2));
return v___x_436_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instToStringVisibility___lam__0___boxed(lean_object* v_x_437_){
_start:
{
uint8_t v_x_36__boxed_438_; lean_object* v_res_439_; 
v_x_36__boxed_438_ = lean_unbox(v_x_437_);
v_res_439_ = l_Lean_Elab_instToStringVisibility___lam__0(v_x_36__boxed_438_);
return v_res_439_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Visibility_isPrivate(uint8_t v_x_442_){
_start:
{
if (v_x_442_ == 1)
{
uint8_t v___x_443_; 
v___x_443_ = 1;
return v___x_443_;
}
else
{
uint8_t v___x_444_; 
v___x_444_ = 0;
return v___x_444_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_isPrivate___boxed(lean_object* v_x_445_){
_start:
{
uint8_t v_x_17__boxed_446_; uint8_t v_res_447_; lean_object* v_r_448_; 
v_x_17__boxed_446_ = lean_unbox(v_x_445_);
v_res_447_ = l_Lean_Elab_Visibility_isPrivate(v_x_17__boxed_446_);
v_r_448_ = lean_box(v_res_447_);
return v_r_448_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Visibility_isPublic(uint8_t v_x_449_){
_start:
{
if (v_x_449_ == 2)
{
uint8_t v___x_450_; 
v___x_450_ = 1;
return v___x_450_;
}
else
{
uint8_t v___x_451_; 
v___x_451_ = 0;
return v___x_451_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_isPublic___boxed(lean_object* v_x_452_){
_start:
{
uint8_t v_x_17__boxed_453_; uint8_t v_res_454_; lean_object* v_r_455_; 
v_x_17__boxed_453_ = lean_unbox(v_x_452_);
v_res_454_ = l_Lean_Elab_Visibility_isPublic(v_x_17__boxed_453_);
v_r_455_ = lean_box(v_res_454_);
return v_r_455_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Visibility_isInferredPublic(lean_object* v_env_456_, uint8_t v_v_457_){
_start:
{
uint8_t v___y_459_; uint8_t v_isExporting_462_; 
v_isExporting_462_ = lean_ctor_get_uint8(v_env_456_, sizeof(void*)*13);
if (v_isExporting_462_ == 0)
{
lean_object* v___x_463_; uint8_t v_isModule_464_; 
v___x_463_ = l_Lean_Environment_header(v_env_456_);
v_isModule_464_ = lean_ctor_get_uint8(v___x_463_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_463_);
if (v_isModule_464_ == 0)
{
uint8_t v___x_465_; 
v___x_465_ = 1;
v___y_459_ = v___x_465_;
goto v___jp_458_;
}
else
{
uint8_t v___x_466_; 
v___x_466_ = l_Lean_Elab_Visibility_isPublic(v_v_457_);
return v___x_466_;
}
}
else
{
v___y_459_ = v_isExporting_462_;
goto v___jp_458_;
}
v___jp_458_:
{
uint8_t v___x_460_; 
v___x_460_ = l_Lean_Elab_Visibility_isPrivate(v_v_457_);
if (v___x_460_ == 0)
{
return v___y_459_;
}
else
{
uint8_t v___x_461_; 
v___x_461_ = 0;
return v___x_461_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Visibility_isInferredPublic___boxed(lean_object* v_env_467_, lean_object* v_v_468_){
_start:
{
uint8_t v_v_boxed_469_; uint8_t v_res_470_; lean_object* v_r_471_; 
v_v_boxed_469_ = lean_unbox(v_v_468_);
v_res_470_ = l_Lean_Elab_Visibility_isInferredPublic(v_env_467_, v_v_boxed_469_);
lean_dec_ref(v_env_467_);
v_r_471_ = lean_box(v_res_470_);
return v_r_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___lam__0(lean_object* v_toPure_472_, lean_object* v_____r_473_){
_start:
{
uint8_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_474_ = 2;
v___x_475_ = lean_box(v___x_474_);
v___x_476_ = lean_apply_2(v_toPure_472_, lean_box(0), v___x_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___lam__2(lean_object* v_toPure_477_, lean_object* v_____r_478_){
_start:
{
uint8_t v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_479_ = 1;
v___x_480_ = lean_box(v___x_479_);
v___x_481_ = lean_apply_2(v_toPure_477_, lean_box(0), v___x_480_);
return v___x_481_;
}
}
static lean_object* _init_l_Lean_Elab_elabVisibility___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_483_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__0));
v___x_484_ = l_Lean_stringToMessageData(v___x_483_);
return v___x_484_;
}
}
static lean_object* _init_l_Lean_Elab_elabVisibility___redArg___lam__3___closed__3(void){
_start:
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__2));
v___x_487_ = l_Lean_stringToMessageData(v___x_486_);
return v___x_487_;
}
}
static lean_object* _init_l_Lean_Elab_elabVisibility___redArg___lam__3___closed__11(void){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_503_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__10));
v___x_504_ = l_Lean_stringToMessageData(v___x_503_);
return v___x_504_;
}
}
static lean_object* _init_l_Lean_Elab_elabVisibility___redArg___lam__3___closed__13(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__12));
v___x_507_ = l_Lean_stringToMessageData(v___x_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3(lean_object* v_vis_x3f_508_, lean_object* v_toPure_509_, lean_object* v_inst_510_, lean_object* v_inst_511_, lean_object* v_inst_512_, lean_object* v_inst_513_, lean_object* v_inst_514_, lean_object* v_inst_515_, lean_object* v_toBind_516_, lean_object* v___f_517_, lean_object* v___f_518_, uint8_t v_isExample_519_, lean_object* v___f_520_, lean_object* v___f_521_, lean_object* v_env_522_){
_start:
{
if (!lean_is_scalar(v_vis_x3f_508_))
{
lean_object* v_val_529_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___x_552_; uint8_t v___x_553_; 
lean_dec(v_toPure_509_);
v_val_529_ = lean_ctor_get(v_vis_x3f_508_, 0);
lean_inc_n(v_val_529_, 2);
lean_dec_ref_known(v_vis_x3f_508_, 1);
v___x_552_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__8));
v___x_553_ = l_Lean_Syntax_isOfKind(v_val_529_, v___x_552_);
if (v___x_553_ == 0)
{
lean_object* v___x_554_; uint8_t v___x_555_; 
lean_dec(v___f_521_);
lean_dec(v___f_520_);
v___x_554_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__9));
lean_inc(v_val_529_);
v___x_555_ = l_Lean_Syntax_isOfKind(v_val_529_, v___x_554_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; lean_object* v___x_557_; 
lean_dec(v___f_518_);
lean_dec(v___f_517_);
lean_dec(v_toBind_516_);
lean_dec_ref(v_inst_515_);
lean_dec_ref(v_inst_514_);
lean_dec(v_inst_513_);
lean_dec_ref(v_inst_512_);
v___x_556_ = lean_obj_once(&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__11, &l_Lean_Elab_elabVisibility___redArg___lam__3___closed__11_once, _init_l_Lean_Elab_elabVisibility___redArg___lam__3___closed__11);
v___x_557_ = l_Lean_throwErrorAt___redArg(v_inst_510_, v_inst_511_, v_val_529_, v___x_556_);
return v___x_557_;
}
else
{
lean_object* v___x_558_; 
lean_dec_ref(v_inst_511_);
v___x_558_ = l_Lean_Syntax_getHeadInfo(v_val_529_);
if (lean_obj_tag(v___x_558_) == 0)
{
uint8_t v_isExporting_559_; 
lean_dec_ref_known(v___x_558_, 4);
v_isExporting_559_ = lean_ctor_get_uint8(v_env_522_, sizeof(void*)*13);
if (v_isExporting_559_ == 0)
{
goto v___jp_547_;
}
else
{
if (v_isExample_519_ == 0)
{
lean_dec(v___f_518_);
goto v___jp_540_;
}
else
{
goto v___jp_547_;
}
}
}
else
{
lean_object* v___x_560_; lean_object* v___x_561_; 
lean_dec(v___x_558_);
lean_dec(v_val_529_);
lean_dec(v___f_517_);
lean_dec(v_toBind_516_);
lean_dec_ref(v_inst_515_);
lean_dec_ref(v_inst_514_);
lean_dec(v_inst_513_);
lean_dec_ref(v_inst_512_);
lean_dec_ref(v_inst_510_);
v___x_560_ = lean_box(0);
v___x_561_ = lean_apply_1(v___f_518_, v___x_560_);
return v___x_561_;
}
}
}
else
{
lean_object* v___x_562_; 
lean_dec(v___f_518_);
lean_dec(v___f_517_);
lean_dec_ref(v_inst_511_);
v___x_562_ = l_Lean_Syntax_getHeadInfo(v_val_529_);
if (lean_obj_tag(v___x_562_) == 0)
{
lean_object* v___x_563_; uint8_t v_isModule_564_; 
lean_dec_ref_known(v___x_562_, 4);
v___x_563_ = l_Lean_Environment_header(v_env_522_);
v_isModule_564_ = lean_ctor_get_uint8(v___x_563_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_563_);
if (v_isModule_564_ == 0)
{
lean_dec(v_val_529_);
lean_dec(v___f_521_);
lean_dec(v_toBind_516_);
lean_dec_ref(v_inst_515_);
lean_dec_ref(v_inst_514_);
lean_dec(v_inst_513_);
lean_dec_ref(v_inst_512_);
lean_dec_ref(v_inst_510_);
goto v___jp_523_;
}
else
{
uint8_t v_isExporting_565_; 
v_isExporting_565_ = lean_ctor_get_uint8(v_env_522_, sizeof(void*)*13);
if (v_isExporting_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
lean_dec(v___f_520_);
v___x_566_ = l_Lean_linter_redundantVisibility;
v___x_567_ = lean_obj_once(&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__13, &l_Lean_Elab_elabVisibility___redArg___lam__3___closed__13_once, _init_l_Lean_Elab_elabVisibility___redArg___lam__3___closed__13);
v___x_568_ = l_Lean_Linter_logLintIf___redArg(v_inst_510_, v_inst_512_, v_inst_513_, v_inst_514_, v_inst_515_, v___x_566_, v_val_529_, v___x_567_);
v___x_569_ = lean_apply_4(v_toBind_516_, lean_box(0), lean_box(0), v___x_568_, v___f_521_);
return v___x_569_;
}
else
{
lean_dec(v_val_529_);
lean_dec(v___f_521_);
lean_dec(v_toBind_516_);
lean_dec_ref(v_inst_515_);
lean_dec_ref(v_inst_514_);
lean_dec(v_inst_513_);
lean_dec_ref(v_inst_512_);
lean_dec_ref(v_inst_510_);
goto v___jp_523_;
}
}
}
else
{
lean_object* v___x_570_; lean_object* v___x_571_; 
lean_dec(v___x_562_);
lean_dec(v_val_529_);
lean_dec(v___f_521_);
lean_dec(v_toBind_516_);
lean_dec_ref(v_inst_515_);
lean_dec_ref(v_inst_514_);
lean_dec(v_inst_513_);
lean_dec_ref(v_inst_512_);
lean_dec_ref(v_inst_510_);
v___x_570_ = lean_box(0);
v___x_571_ = lean_apply_1(v___f_520_, v___x_570_);
return v___x_571_;
}
}
v___jp_530_:
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
lean_inc_ref(v___y_533_);
v___x_534_ = l_Lean_stringToMessageData(v___y_533_);
lean_inc_ref(v___y_532_);
v___x_535_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_535_, 0, v___y_532_);
lean_ctor_set(v___x_535_, 1, v___x_534_);
v___x_536_ = lean_obj_once(&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__1, &l_Lean_Elab_elabVisibility___redArg___lam__3___closed__1_once, _init_l_Lean_Elab_elabVisibility___redArg___lam__3___closed__1);
v___x_537_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_537_, 0, v___x_535_);
lean_ctor_set(v___x_537_, 1, v___x_536_);
lean_inc_ref(v___y_531_);
v___x_538_ = l_Lean_Linter_logLintIf___redArg(v_inst_510_, v_inst_512_, v_inst_513_, v_inst_514_, v_inst_515_, v___y_531_, v_val_529_, v___x_537_);
v___x_539_ = lean_apply_4(v_toBind_516_, lean_box(0), lean_box(0), v___x_538_, v___f_517_);
return v___x_539_;
}
v___jp_540_:
{
lean_object* v___x_541_; uint8_t v_isModule_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_541_ = l_Lean_Environment_header(v_env_522_);
v_isModule_542_ = lean_ctor_get_uint8(v___x_541_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_541_);
v___x_543_ = l_Lean_linter_redundantVisibility;
v___x_544_ = lean_obj_once(&l_Lean_Elab_elabVisibility___redArg___lam__3___closed__3, &l_Lean_Elab_elabVisibility___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_elabVisibility___redArg___lam__3___closed__3);
if (v_isModule_542_ == 0)
{
lean_object* v___x_545_; 
v___x_545_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__4));
v___y_531_ = v___x_543_;
v___y_532_ = v___x_544_;
v___y_533_ = v___x_545_;
goto v___jp_530_;
}
else
{
lean_object* v___x_546_; 
v___x_546_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__5));
v___y_531_ = v___x_543_;
v___y_532_ = v___x_544_;
v___y_533_ = v___x_546_;
goto v___jp_530_;
}
}
v___jp_547_:
{
lean_object* v___x_548_; uint8_t v_isModule_549_; 
v___x_548_ = l_Lean_Environment_header(v_env_522_);
v_isModule_549_ = lean_ctor_get_uint8(v___x_548_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_548_);
if (v_isModule_549_ == 0)
{
lean_dec(v___f_518_);
goto v___jp_540_;
}
else
{
lean_object* v___x_550_; lean_object* v___x_551_; 
lean_dec(v_val_529_);
lean_dec(v___f_517_);
lean_dec(v_toBind_516_);
lean_dec_ref(v_inst_515_);
lean_dec_ref(v_inst_514_);
lean_dec(v_inst_513_);
lean_dec_ref(v_inst_512_);
lean_dec_ref(v_inst_510_);
v___x_550_ = lean_box(0);
v___x_551_ = lean_apply_1(v___f_518_, v___x_550_);
return v___x_551_;
}
}
}
else
{
uint8_t v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
lean_dec(v___f_521_);
lean_dec(v___f_520_);
lean_dec(v___f_518_);
lean_dec(v___f_517_);
lean_dec(v_toBind_516_);
lean_dec_ref(v_inst_515_);
lean_dec_ref(v_inst_514_);
lean_dec(v_inst_513_);
lean_dec_ref(v_inst_512_);
lean_dec_ref(v_inst_511_);
lean_dec_ref(v_inst_510_);
v___x_526_ = 0;
v___x_527_ = lean_box(v___x_526_);
v___x_528_ = lean_apply_2(v_toPure_509_, lean_box(0), v___x_527_);
return v___x_528_;
}
v___jp_523_:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_box(0);
v___x_525_ = lean_apply_1(v___f_520_, v___x_524_);
return v___x_525_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___lam__3___boxed(lean_object* v_vis_x3f_572_, lean_object* v_toPure_573_, lean_object* v_inst_574_, lean_object* v_inst_575_, lean_object* v_inst_576_, lean_object* v_inst_577_, lean_object* v_inst_578_, lean_object* v_inst_579_, lean_object* v_toBind_580_, lean_object* v___f_581_, lean_object* v___f_582_, lean_object* v_isExample_583_, lean_object* v___f_584_, lean_object* v___f_585_, lean_object* v_env_586_){
_start:
{
uint8_t v_isExample_boxed_587_; lean_object* v_res_588_; 
v_isExample_boxed_587_ = lean_unbox(v_isExample_583_);
v_res_588_ = l_Lean_Elab_elabVisibility___redArg___lam__3(v_vis_x3f_572_, v_toPure_573_, v_inst_574_, v_inst_575_, v_inst_576_, v_inst_577_, v_inst_578_, v_inst_579_, v_toBind_580_, v___f_581_, v___f_582_, v_isExample_boxed_587_, v___f_584_, v___f_585_, v_env_586_);
lean_dec_ref(v_env_586_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg(lean_object* v_inst_589_, lean_object* v_inst_590_, lean_object* v_inst_591_, lean_object* v_inst_592_, lean_object* v_inst_593_, lean_object* v_inst_594_, lean_object* v_vis_x3f_595_, uint8_t v_isExample_596_){
_start:
{
lean_object* v_toApplicative_597_; lean_object* v_toBind_598_; lean_object* v_getEnv_599_; lean_object* v_toPure_600_; lean_object* v___f_601_; lean_object* v___f_602_; lean_object* v___f_603_; lean_object* v___f_604_; lean_object* v___x_605_; lean_object* v___f_606_; lean_object* v___x_607_; 
v_toApplicative_597_ = lean_ctor_get(v_inst_589_, 0);
v_toBind_598_ = lean_ctor_get(v_inst_589_, 1);
lean_inc_n(v_toBind_598_, 2);
v_getEnv_599_ = lean_ctor_get(v_inst_591_, 0);
lean_inc(v_getEnv_599_);
v_toPure_600_ = lean_ctor_get(v_toApplicative_597_, 1);
lean_inc_n(v_toPure_600_, 3);
v___f_601_ = lean_alloc_closure((void*)(l_Lean_Elab_elabVisibility___redArg___lam__0), 2, 1);
lean_closure_set(v___f_601_, 0, v_toPure_600_);
lean_inc_ref(v___f_601_);
v___f_602_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__5), 2, 1);
lean_closure_set(v___f_602_, 0, v___f_601_);
v___f_603_ = lean_alloc_closure((void*)(l_Lean_Elab_elabVisibility___redArg___lam__2), 2, 1);
lean_closure_set(v___f_603_, 0, v_toPure_600_);
lean_inc_ref(v___f_603_);
v___f_604_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__5), 2, 1);
lean_closure_set(v___f_604_, 0, v___f_603_);
v___x_605_ = lean_box(v_isExample_596_);
v___f_606_ = lean_alloc_closure((void*)(l_Lean_Elab_elabVisibility___redArg___lam__3___boxed), 15, 14);
lean_closure_set(v___f_606_, 0, v_vis_x3f_595_);
lean_closure_set(v___f_606_, 1, v_toPure_600_);
lean_closure_set(v___f_606_, 2, v_inst_589_);
lean_closure_set(v___f_606_, 3, v_inst_590_);
lean_closure_set(v___f_606_, 4, v_inst_593_);
lean_closure_set(v___f_606_, 5, v_inst_594_);
lean_closure_set(v___f_606_, 6, v_inst_592_);
lean_closure_set(v___f_606_, 7, v_inst_591_);
lean_closure_set(v___f_606_, 8, v_toBind_598_);
lean_closure_set(v___f_606_, 9, v___f_602_);
lean_closure_set(v___f_606_, 10, v___f_601_);
lean_closure_set(v___f_606_, 11, v___x_605_);
lean_closure_set(v___f_606_, 12, v___f_603_);
lean_closure_set(v___f_606_, 13, v___f_604_);
v___x_607_ = lean_apply_4(v_toBind_598_, lean_box(0), lean_box(0), v_getEnv_599_, v___f_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___redArg___boxed(lean_object* v_inst_608_, lean_object* v_inst_609_, lean_object* v_inst_610_, lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_inst_613_, lean_object* v_vis_x3f_614_, lean_object* v_isExample_615_){
_start:
{
uint8_t v_isExample_boxed_616_; lean_object* v_res_617_; 
v_isExample_boxed_616_ = lean_unbox(v_isExample_615_);
v_res_617_ = l_Lean_Elab_elabVisibility___redArg(v_inst_608_, v_inst_609_, v_inst_610_, v_inst_611_, v_inst_612_, v_inst_613_, v_vis_x3f_614_, v_isExample_boxed_616_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility(lean_object* v_m_618_, lean_object* v_inst_619_, lean_object* v_inst_620_, lean_object* v_inst_621_, lean_object* v_inst_622_, lean_object* v_inst_623_, lean_object* v_inst_624_, lean_object* v_vis_x3f_625_, uint8_t v_isExample_626_){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Lean_Elab_elabVisibility___redArg(v_inst_619_, v_inst_620_, v_inst_621_, v_inst_622_, v_inst_623_, v_inst_624_, v_vis_x3f_625_, v_isExample_626_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabVisibility___boxed(lean_object* v_m_628_, lean_object* v_inst_629_, lean_object* v_inst_630_, lean_object* v_inst_631_, lean_object* v_inst_632_, lean_object* v_inst_633_, lean_object* v_inst_634_, lean_object* v_vis_x3f_635_, lean_object* v_isExample_636_){
_start:
{
uint8_t v_isExample_boxed_637_; lean_object* v_res_638_; 
v_isExample_boxed_637_ = lean_unbox(v_isExample_636_);
v_res_638_ = l_Lean_Elab_elabVisibility(v_m_628_, v_inst_629_, v_inst_630_, v_inst_631_, v_inst_632_, v_inst_633_, v_inst_634_, v_vis_x3f_635_, v_isExample_boxed_637_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorIdx___impl(uint8_t v_x_639_){
_start:
{
lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_640_ = lean_box(v_x_639_);
v___x_641_ = lean_obj_tag_nat(v___x_640_);
lean_dec(v___x_640_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorIdx___impl___boxed(lean_object* v_x_642_){
_start:
{
uint8_t v_x_4__boxed_643_; lean_object* v_res_644_; 
v_x_4__boxed_643_ = lean_unbox(v_x_642_);
v_res_644_ = l_Lean_Elab_RecKind_ctorIdx___impl(v_x_4__boxed_643_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorElim___redArg(lean_object* v_k_645_){
_start:
{
lean_inc(v_k_645_);
return v_k_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorElim___redArg___boxed(lean_object* v_k_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l_Lean_Elab_RecKind_ctorElim___redArg(v_k_646_);
lean_dec(v_k_646_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorElim(lean_object* v_motive_648_, lean_object* v_ctorIdx_649_, uint8_t v_t_650_, lean_object* v_h_651_, lean_object* v_k_652_){
_start:
{
lean_inc(v_k_652_);
return v_k_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_ctorElim___boxed(lean_object* v_motive_653_, lean_object* v_ctorIdx_654_, lean_object* v_t_655_, lean_object* v_h_656_, lean_object* v_k_657_){
_start:
{
uint8_t v_t_boxed_658_; lean_object* v_res_659_; 
v_t_boxed_658_ = lean_unbox(v_t_655_);
v_res_659_ = l_Lean_Elab_RecKind_ctorElim(v_motive_653_, v_ctorIdx_654_, v_t_boxed_658_, v_h_656_, v_k_657_);
lean_dec(v_k_657_);
lean_dec(v_ctorIdx_654_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_partial_elim___redArg(lean_object* v_partial_660_){
_start:
{
lean_inc(v_partial_660_);
return v_partial_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_partial_elim___redArg___boxed(lean_object* v_partial_661_){
_start:
{
lean_object* v_res_662_; 
v_res_662_ = l_Lean_Elab_RecKind_partial_elim___redArg(v_partial_661_);
lean_dec(v_partial_661_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_partial_elim(lean_object* v_motive_663_, uint8_t v_t_664_, lean_object* v_h_665_, lean_object* v_partial_666_){
_start:
{
lean_inc(v_partial_666_);
return v_partial_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_partial_elim___boxed(lean_object* v_motive_667_, lean_object* v_t_668_, lean_object* v_h_669_, lean_object* v_partial_670_){
_start:
{
uint8_t v_t_boxed_671_; lean_object* v_res_672_; 
v_t_boxed_671_ = lean_unbox(v_t_668_);
v_res_672_ = l_Lean_Elab_RecKind_partial_elim(v_motive_667_, v_t_boxed_671_, v_h_669_, v_partial_670_);
lean_dec(v_partial_670_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_nonrec_elim___redArg(lean_object* v_nonrec_673_){
_start:
{
lean_inc(v_nonrec_673_);
return v_nonrec_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_nonrec_elim___redArg___boxed(lean_object* v_nonrec_674_){
_start:
{
lean_object* v_res_675_; 
v_res_675_ = l_Lean_Elab_RecKind_nonrec_elim___redArg(v_nonrec_674_);
lean_dec(v_nonrec_674_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_nonrec_elim(lean_object* v_motive_676_, uint8_t v_t_677_, lean_object* v_h_678_, lean_object* v_nonrec_679_){
_start:
{
lean_inc(v_nonrec_679_);
return v_nonrec_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_nonrec_elim___boxed(lean_object* v_motive_680_, lean_object* v_t_681_, lean_object* v_h_682_, lean_object* v_nonrec_683_){
_start:
{
uint8_t v_t_boxed_684_; lean_object* v_res_685_; 
v_t_boxed_684_ = lean_unbox(v_t_681_);
v_res_685_ = l_Lean_Elab_RecKind_nonrec_elim(v_motive_680_, v_t_boxed_684_, v_h_682_, v_nonrec_683_);
lean_dec(v_nonrec_683_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_default_elim___redArg(lean_object* v_default_686_){
_start:
{
lean_inc(v_default_686_);
return v_default_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_default_elim___redArg___boxed(lean_object* v_default_687_){
_start:
{
lean_object* v_res_688_; 
v_res_688_ = l_Lean_Elab_RecKind_default_elim___redArg(v_default_687_);
lean_dec(v_default_687_);
return v_res_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_default_elim(lean_object* v_motive_689_, uint8_t v_t_690_, lean_object* v_h_691_, lean_object* v_default_692_){
_start:
{
lean_inc(v_default_692_);
return v_default_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RecKind_default_elim___boxed(lean_object* v_motive_693_, lean_object* v_t_694_, lean_object* v_h_695_, lean_object* v_default_696_){
_start:
{
uint8_t v_t_boxed_697_; lean_object* v_res_698_; 
v_t_boxed_697_ = lean_unbox(v_t_694_);
v_res_698_ = l_Lean_Elab_RecKind_default_elim(v_motive_693_, v_t_boxed_697_, v_h_695_, v_default_696_);
lean_dec(v_default_696_);
return v_res_698_;
}
}
static uint8_t _init_l_Lean_Elab_instInhabitedRecKind_default(void){
_start:
{
uint8_t v___x_699_; 
v___x_699_ = 0;
return v___x_699_;
}
}
static uint8_t _init_l_Lean_Elab_instInhabitedRecKind(void){
_start:
{
uint8_t v___x_700_; 
v___x_700_ = 0;
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorIdx___impl(uint8_t v_x_701_){
_start:
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = lean_box(v_x_701_);
v___x_703_ = lean_obj_tag_nat(v___x_702_);
lean_dec(v___x_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorIdx___impl___boxed(lean_object* v_x_704_){
_start:
{
uint8_t v_x_4__boxed_705_; lean_object* v_res_706_; 
v_x_4__boxed_705_ = lean_unbox(v_x_704_);
v_res_706_ = l_Lean_Elab_ComputeKind_ctorIdx___impl(v_x_4__boxed_705_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorElim___redArg(lean_object* v_k_707_){
_start:
{
lean_inc(v_k_707_);
return v_k_707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorElim___redArg___boxed(lean_object* v_k_708_){
_start:
{
lean_object* v_res_709_; 
v_res_709_ = l_Lean_Elab_ComputeKind_ctorElim___redArg(v_k_708_);
lean_dec(v_k_708_);
return v_res_709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorElim(lean_object* v_motive_710_, lean_object* v_ctorIdx_711_, uint8_t v_t_712_, lean_object* v_h_713_, lean_object* v_k_714_){
_start:
{
lean_inc(v_k_714_);
return v_k_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_ctorElim___boxed(lean_object* v_motive_715_, lean_object* v_ctorIdx_716_, lean_object* v_t_717_, lean_object* v_h_718_, lean_object* v_k_719_){
_start:
{
uint8_t v_t_boxed_720_; lean_object* v_res_721_; 
v_t_boxed_720_ = lean_unbox(v_t_717_);
v_res_721_ = l_Lean_Elab_ComputeKind_ctorElim(v_motive_715_, v_ctorIdx_716_, v_t_boxed_720_, v_h_718_, v_k_719_);
lean_dec(v_k_719_);
lean_dec(v_ctorIdx_716_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_regular_elim___redArg(lean_object* v_regular_722_){
_start:
{
lean_inc(v_regular_722_);
return v_regular_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_regular_elim___redArg___boxed(lean_object* v_regular_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l_Lean_Elab_ComputeKind_regular_elim___redArg(v_regular_723_);
lean_dec(v_regular_723_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_regular_elim(lean_object* v_motive_725_, uint8_t v_t_726_, lean_object* v_h_727_, lean_object* v_regular_728_){
_start:
{
lean_inc(v_regular_728_);
return v_regular_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_regular_elim___boxed(lean_object* v_motive_729_, lean_object* v_t_730_, lean_object* v_h_731_, lean_object* v_regular_732_){
_start:
{
uint8_t v_t_boxed_733_; lean_object* v_res_734_; 
v_t_boxed_733_ = lean_unbox(v_t_730_);
v_res_734_ = l_Lean_Elab_ComputeKind_regular_elim(v_motive_729_, v_t_boxed_733_, v_h_731_, v_regular_732_);
lean_dec(v_regular_732_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_meta_elim___redArg(lean_object* v_meta_735_){
_start:
{
lean_inc(v_meta_735_);
return v_meta_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_meta_elim___redArg___boxed(lean_object* v_meta_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Lean_Elab_ComputeKind_meta_elim___redArg(v_meta_736_);
lean_dec(v_meta_736_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_meta_elim(lean_object* v_motive_738_, uint8_t v_t_739_, lean_object* v_h_740_, lean_object* v_meta_741_){
_start:
{
lean_inc(v_meta_741_);
return v_meta_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_meta_elim___boxed(lean_object* v_motive_742_, lean_object* v_t_743_, lean_object* v_h_744_, lean_object* v_meta_745_){
_start:
{
uint8_t v_t_boxed_746_; lean_object* v_res_747_; 
v_t_boxed_746_ = lean_unbox(v_t_743_);
v_res_747_ = l_Lean_Elab_ComputeKind_meta_elim(v_motive_742_, v_t_boxed_746_, v_h_744_, v_meta_745_);
lean_dec(v_meta_745_);
return v_res_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_noncomputable_elim___redArg(lean_object* v_noncomputable_748_){
_start:
{
lean_inc(v_noncomputable_748_);
return v_noncomputable_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_noncomputable_elim___redArg___boxed(lean_object* v_noncomputable_749_){
_start:
{
lean_object* v_res_750_; 
v_res_750_ = l_Lean_Elab_ComputeKind_noncomputable_elim___redArg(v_noncomputable_749_);
lean_dec(v_noncomputable_749_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_noncomputable_elim(lean_object* v_motive_751_, uint8_t v_t_752_, lean_object* v_h_753_, lean_object* v_noncomputable_754_){
_start:
{
lean_inc(v_noncomputable_754_);
return v_noncomputable_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ComputeKind_noncomputable_elim___boxed(lean_object* v_motive_755_, lean_object* v_t_756_, lean_object* v_h_757_, lean_object* v_noncomputable_758_){
_start:
{
uint8_t v_t_boxed_759_; lean_object* v_res_760_; 
v_t_boxed_759_ = lean_unbox(v_t_756_);
v_res_760_ = l_Lean_Elab_ComputeKind_noncomputable_elim(v_motive_755_, v_t_boxed_759_, v_h_757_, v_noncomputable_758_);
lean_dec(v_noncomputable_758_);
return v_res_760_;
}
}
static uint8_t _init_l_Lean_Elab_instInhabitedComputeKind_default(void){
_start:
{
uint8_t v___x_761_; 
v___x_761_ = 0;
return v___x_761_;
}
}
static uint8_t _init_l_Lean_Elab_instInhabitedComputeKind(void){
_start:
{
uint8_t v___x_762_; 
v___x_762_ = 0;
return v___x_762_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_instBEqComputeKind_beq(uint8_t v_x_763_, uint8_t v_y_764_){
_start:
{
lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; uint8_t v___x_769_; 
v___x_765_ = lean_box(v_x_763_);
v___x_766_ = lean_obj_tag_nat(v___x_765_);
lean_dec(v___x_765_);
v___x_767_ = lean_box(v_y_764_);
v___x_768_ = lean_obj_tag_nat(v___x_767_);
lean_dec(v___x_767_);
v___x_769_ = lean_nat_dec_eq(v___x_766_, v___x_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instBEqComputeKind_beq___boxed(lean_object* v_x_770_, lean_object* v_y_771_){
_start:
{
uint8_t v_x_24__boxed_772_; uint8_t v_y_25__boxed_773_; uint8_t v_res_774_; lean_object* v_r_775_; 
v_x_24__boxed_772_ = lean_unbox(v_x_770_);
v_y_25__boxed_773_ = lean_unbox(v_y_771_);
v_res_774_ = l_Lean_Elab_instBEqComputeKind_beq(v_x_24__boxed_772_, v_y_25__boxed_773_);
v_r_775_ = lean_box(v_res_774_);
return v_r_775_;
}
}
static lean_object* _init_l_Lean_Elab_instReprComputeKind_repr___closed__6(void){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_787_ = lean_unsigned_to_nat(2u);
v___x_788_ = lean_nat_to_int(v___x_787_);
return v___x_788_;
}
}
static lean_object* _init_l_Lean_Elab_instReprComputeKind_repr___closed__7(void){
_start:
{
lean_object* v___x_789_; lean_object* v___x_790_; 
v___x_789_ = lean_unsigned_to_nat(1u);
v___x_790_ = lean_nat_to_int(v___x_789_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprComputeKind_repr(uint8_t v_x_791_, lean_object* v_prec_792_){
_start:
{
lean_object* v___y_794_; lean_object* v___y_801_; lean_object* v___y_808_; 
switch(v_x_791_)
{
case 0:
{
lean_object* v___x_814_; uint8_t v___x_815_; 
v___x_814_ = lean_unsigned_to_nat(1024u);
v___x_815_ = lean_nat_dec_le(v___x_814_, v_prec_792_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; 
v___x_816_ = lean_obj_once(&l_Lean_Elab_instReprComputeKind_repr___closed__6, &l_Lean_Elab_instReprComputeKind_repr___closed__6_once, _init_l_Lean_Elab_instReprComputeKind_repr___closed__6);
v___y_794_ = v___x_816_;
goto v___jp_793_;
}
else
{
lean_object* v___x_817_; 
v___x_817_ = lean_obj_once(&l_Lean_Elab_instReprComputeKind_repr___closed__7, &l_Lean_Elab_instReprComputeKind_repr___closed__7_once, _init_l_Lean_Elab_instReprComputeKind_repr___closed__7);
v___y_794_ = v___x_817_;
goto v___jp_793_;
}
}
case 1:
{
lean_object* v___x_818_; uint8_t v___x_819_; 
v___x_818_ = lean_unsigned_to_nat(1024u);
v___x_819_ = lean_nat_dec_le(v___x_818_, v_prec_792_);
if (v___x_819_ == 0)
{
lean_object* v___x_820_; 
v___x_820_ = lean_obj_once(&l_Lean_Elab_instReprComputeKind_repr___closed__6, &l_Lean_Elab_instReprComputeKind_repr___closed__6_once, _init_l_Lean_Elab_instReprComputeKind_repr___closed__6);
v___y_801_ = v___x_820_;
goto v___jp_800_;
}
else
{
lean_object* v___x_821_; 
v___x_821_ = lean_obj_once(&l_Lean_Elab_instReprComputeKind_repr___closed__7, &l_Lean_Elab_instReprComputeKind_repr___closed__7_once, _init_l_Lean_Elab_instReprComputeKind_repr___closed__7);
v___y_801_ = v___x_821_;
goto v___jp_800_;
}
}
case 2:
{
lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_822_ = lean_unsigned_to_nat(1024u);
v___x_823_ = lean_nat_dec_le(v___x_822_, v_prec_792_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; 
v___x_824_ = lean_obj_once(&l_Lean_Elab_instReprComputeKind_repr___closed__6, &l_Lean_Elab_instReprComputeKind_repr___closed__6_once, _init_l_Lean_Elab_instReprComputeKind_repr___closed__6);
v___y_808_ = v___x_824_;
goto v___jp_807_;
}
else
{
lean_object* v___x_825_; 
v___x_825_ = lean_obj_once(&l_Lean_Elab_instReprComputeKind_repr___closed__7, &l_Lean_Elab_instReprComputeKind_repr___closed__7_once, _init_l_Lean_Elab_instReprComputeKind_repr___closed__7);
v___y_808_ = v___x_825_;
goto v___jp_807_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_793_:
{
lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_795_ = ((lean_object*)(l_Lean_Elab_instReprComputeKind_repr___closed__1));
lean_inc(v___y_794_);
v___x_796_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_796_, 0, v___y_794_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
v___x_797_ = 0;
v___x_798_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_798_, 0, v___x_796_);
lean_ctor_set_uint8(v___x_798_, sizeof(void*)*1, v___x_797_);
v___x_799_ = l_Repr_addAppParen(v___x_798_, v_prec_792_);
return v___x_799_;
}
v___jp_800_:
{
lean_object* v___x_802_; lean_object* v___x_803_; uint8_t v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_802_ = ((lean_object*)(l_Lean_Elab_instReprComputeKind_repr___closed__3));
lean_inc(v___y_801_);
v___x_803_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_803_, 0, v___y_801_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
v___x_804_ = 0;
v___x_805_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_805_, 0, v___x_803_);
lean_ctor_set_uint8(v___x_805_, sizeof(void*)*1, v___x_804_);
v___x_806_ = l_Repr_addAppParen(v___x_805_, v_prec_792_);
return v___x_806_;
}
v___jp_807_:
{
lean_object* v___x_809_; lean_object* v___x_810_; uint8_t v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_809_ = ((lean_object*)(l_Lean_Elab_instReprComputeKind_repr___closed__5));
lean_inc(v___y_808_);
v___x_810_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_810_, 0, v___y_808_);
lean_ctor_set(v___x_810_, 1, v___x_809_);
v___x_811_ = 0;
v___x_812_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_812_, 0, v___x_810_);
lean_ctor_set_uint8(v___x_812_, sizeof(void*)*1, v___x_811_);
v___x_813_ = l_Repr_addAppParen(v___x_812_, v_prec_792_);
return v___x_813_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprComputeKind_repr___boxed(lean_object* v_x_826_, lean_object* v_prec_827_){
_start:
{
uint8_t v_x_171__boxed_828_; lean_object* v_res_829_; 
v_x_171__boxed_828_ = lean_unbox(v_x_826_);
v_res_829_ = l_Lean_Elab_instReprComputeKind_repr(v_x_171__boxed_828_, v_prec_827_);
lean_dec(v_prec_827_);
return v_res_829_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isPrivate(lean_object* v_m_844_){
_start:
{
uint8_t v_visibility_845_; uint8_t v___x_846_; 
v_visibility_845_ = lean_ctor_get_uint8(v_m_844_, sizeof(void*)*3);
v___x_846_ = l_Lean_Elab_Visibility_isPrivate(v_visibility_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isPrivate___boxed(lean_object* v_m_847_){
_start:
{
uint8_t v_res_848_; lean_object* v_r_849_; 
v_res_848_ = l_Lean_Elab_Modifiers_isPrivate(v_m_847_);
lean_dec_ref(v_m_847_);
v_r_849_ = lean_box(v_res_848_);
return v_r_849_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isPublic(lean_object* v_m_850_){
_start:
{
uint8_t v_visibility_851_; uint8_t v___x_852_; 
v_visibility_851_ = lean_ctor_get_uint8(v_m_850_, sizeof(void*)*3);
v___x_852_ = l_Lean_Elab_Visibility_isPublic(v_visibility_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isPublic___boxed(lean_object* v_m_853_){
_start:
{
uint8_t v_res_854_; lean_object* v_r_855_; 
v_res_854_ = l_Lean_Elab_Modifiers_isPublic(v_m_853_);
lean_dec_ref(v_m_853_);
v_r_855_ = lean_box(v_res_854_);
return v_r_855_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isInferredPublic(lean_object* v_env_856_, lean_object* v_m_857_){
_start:
{
uint8_t v_visibility_858_; uint8_t v___x_859_; 
v_visibility_858_ = lean_ctor_get_uint8(v_m_857_, sizeof(void*)*3);
v___x_859_ = l_Lean_Elab_Visibility_isInferredPublic(v_env_856_, v_visibility_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isInferredPublic___boxed(lean_object* v_env_860_, lean_object* v_m_861_){
_start:
{
uint8_t v_res_862_; lean_object* v_r_863_; 
v_res_862_ = l_Lean_Elab_Modifiers_isInferredPublic(v_env_860_, v_m_861_);
lean_dec_ref(v_m_861_);
lean_dec_ref(v_env_860_);
v_r_863_ = lean_box(v_res_862_);
return v_r_863_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isPartial(lean_object* v_x_864_){
_start:
{
uint8_t v_recKind_865_; 
v_recKind_865_ = lean_ctor_get_uint8(v_x_864_, sizeof(void*)*3 + 3);
if (v_recKind_865_ == 0)
{
uint8_t v___x_866_; 
v___x_866_ = 1;
return v___x_866_;
}
else
{
uint8_t v___x_867_; 
v___x_867_ = 0;
return v___x_867_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isPartial___boxed(lean_object* v_x_868_){
_start:
{
uint8_t v_res_869_; lean_object* v_r_870_; 
v_res_869_ = l_Lean_Elab_Modifiers_isPartial(v_x_868_);
lean_dec_ref(v_x_868_);
v_r_870_ = lean_box(v_res_869_);
return v_r_870_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isNonrec(lean_object* v_x_871_){
_start:
{
uint8_t v_recKind_872_; 
v_recKind_872_ = lean_ctor_get_uint8(v_x_871_, sizeof(void*)*3 + 3);
if (v_recKind_872_ == 1)
{
uint8_t v___x_873_; 
v___x_873_ = 1;
return v___x_873_;
}
else
{
uint8_t v___x_874_; 
v___x_874_ = 0;
return v___x_874_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isNonrec___boxed(lean_object* v_x_875_){
_start:
{
uint8_t v_res_876_; lean_object* v_r_877_; 
v_res_876_ = l_Lean_Elab_Modifiers_isNonrec(v_x_875_);
lean_dec_ref(v_x_875_);
v_r_877_ = lean_box(v_res_876_);
return v_r_877_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isMeta(lean_object* v_m_878_){
_start:
{
uint8_t v_computeKind_879_; 
v_computeKind_879_ = lean_ctor_get_uint8(v_m_878_, sizeof(void*)*3 + 2);
if (v_computeKind_879_ == 1)
{
uint8_t v___x_880_; 
v___x_880_ = 1;
return v___x_880_;
}
else
{
uint8_t v___x_881_; 
v___x_881_ = 0;
return v___x_881_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isMeta___boxed(lean_object* v_m_882_){
_start:
{
uint8_t v_res_883_; lean_object* v_r_884_; 
v_res_883_ = l_Lean_Elab_Modifiers_isMeta(v_m_882_);
lean_dec_ref(v_m_882_);
v_r_884_ = lean_box(v_res_883_);
return v_r_884_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_isNoncomputable(lean_object* v_m_885_){
_start:
{
uint8_t v_computeKind_886_; 
v_computeKind_886_ = lean_ctor_get_uint8(v_m_885_, sizeof(void*)*3 + 2);
if (v_computeKind_886_ == 2)
{
uint8_t v___x_887_; 
v___x_887_ = 1;
return v___x_887_;
}
else
{
uint8_t v___x_888_; 
v___x_888_ = 0;
return v___x_888_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_isNoncomputable___boxed(lean_object* v_m_889_){
_start:
{
uint8_t v_res_890_; lean_object* v_r_891_; 
v_res_890_ = l_Lean_Elab_Modifiers_isNoncomputable(v_m_889_);
lean_dec_ref(v_m_889_);
v_r_891_ = lean_box(v_res_890_);
return v_r_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_addAttr(lean_object* v_modifiers_892_, lean_object* v_attr_893_){
_start:
{
lean_object* v_stx_894_; lean_object* v_docString_x3f_895_; uint8_t v_visibility_896_; uint8_t v_isProtected_897_; uint8_t v_computeKind_898_; uint8_t v_recKind_899_; uint8_t v_isUnsafe_900_; lean_object* v_attrs_901_; lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_909_; 
v_stx_894_ = lean_ctor_get(v_modifiers_892_, 0);
v_docString_x3f_895_ = lean_ctor_get(v_modifiers_892_, 1);
v_visibility_896_ = lean_ctor_get_uint8(v_modifiers_892_, sizeof(void*)*3);
v_isProtected_897_ = lean_ctor_get_uint8(v_modifiers_892_, sizeof(void*)*3 + 1);
v_computeKind_898_ = lean_ctor_get_uint8(v_modifiers_892_, sizeof(void*)*3 + 2);
v_recKind_899_ = lean_ctor_get_uint8(v_modifiers_892_, sizeof(void*)*3 + 3);
v_isUnsafe_900_ = lean_ctor_get_uint8(v_modifiers_892_, sizeof(void*)*3 + 4);
v_attrs_901_ = lean_ctor_get(v_modifiers_892_, 2);
v_isSharedCheck_909_ = !lean_is_exclusive(v_modifiers_892_);
if (v_isSharedCheck_909_ == 0)
{
v___x_903_ = v_modifiers_892_;
v_isShared_904_ = v_isSharedCheck_909_;
goto v_resetjp_902_;
}
else
{
lean_inc(v_attrs_901_);
lean_inc(v_docString_x3f_895_);
lean_inc(v_stx_894_);
lean_dec(v_modifiers_892_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_909_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
lean_object* v___x_905_; lean_object* v___x_907_; 
v___x_905_ = lean_array_push(v_attrs_901_, v_attr_893_);
if (v_isShared_904_ == 0)
{
lean_ctor_set(v___x_903_, 2, v___x_905_);
v___x_907_ = v___x_903_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_stx_894_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_docString_x3f_895_);
lean_ctor_set(v_reuseFailAlloc_908_, 2, v___x_905_);
lean_ctor_set_uint8(v_reuseFailAlloc_908_, sizeof(void*)*3, v_visibility_896_);
lean_ctor_set_uint8(v_reuseFailAlloc_908_, sizeof(void*)*3 + 1, v_isProtected_897_);
lean_ctor_set_uint8(v_reuseFailAlloc_908_, sizeof(void*)*3 + 2, v_computeKind_898_);
lean_ctor_set_uint8(v_reuseFailAlloc_908_, sizeof(void*)*3 + 3, v_recKind_899_);
lean_ctor_set_uint8(v_reuseFailAlloc_908_, sizeof(void*)*3 + 4, v_isUnsafe_900_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
return v___x_907_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_addFirstAttr(lean_object* v_modifiers_910_, lean_object* v_attr_911_){
_start:
{
lean_object* v_stx_912_; lean_object* v_docString_x3f_913_; uint8_t v_visibility_914_; uint8_t v_isProtected_915_; uint8_t v_computeKind_916_; uint8_t v_recKind_917_; uint8_t v_isUnsafe_918_; lean_object* v_attrs_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_930_; 
v_stx_912_ = lean_ctor_get(v_modifiers_910_, 0);
v_docString_x3f_913_ = lean_ctor_get(v_modifiers_910_, 1);
v_visibility_914_ = lean_ctor_get_uint8(v_modifiers_910_, sizeof(void*)*3);
v_isProtected_915_ = lean_ctor_get_uint8(v_modifiers_910_, sizeof(void*)*3 + 1);
v_computeKind_916_ = lean_ctor_get_uint8(v_modifiers_910_, sizeof(void*)*3 + 2);
v_recKind_917_ = lean_ctor_get_uint8(v_modifiers_910_, sizeof(void*)*3 + 3);
v_isUnsafe_918_ = lean_ctor_get_uint8(v_modifiers_910_, sizeof(void*)*3 + 4);
v_attrs_919_ = lean_ctor_get(v_modifiers_910_, 2);
v_isSharedCheck_930_ = !lean_is_exclusive(v_modifiers_910_);
if (v_isSharedCheck_930_ == 0)
{
v___x_921_ = v_modifiers_910_;
v_isShared_922_ = v_isSharedCheck_930_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_attrs_919_);
lean_inc(v_docString_x3f_913_);
lean_inc(v_stx_912_);
lean_dec(v_modifiers_910_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_930_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_923_ = lean_unsigned_to_nat(1u);
v___x_924_ = lean_mk_empty_array_with_capacity(v___x_923_);
v___x_925_ = lean_array_push(v___x_924_, v_attr_911_);
v___x_926_ = l_Array_append___redArg(v___x_925_, v_attrs_919_);
lean_dec_ref(v_attrs_919_);
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 2, v___x_926_);
v___x_928_ = v___x_921_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_stx_912_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v_docString_x3f_913_);
lean_ctor_set(v_reuseFailAlloc_929_, 2, v___x_926_);
lean_ctor_set_uint8(v_reuseFailAlloc_929_, sizeof(void*)*3, v_visibility_914_);
lean_ctor_set_uint8(v_reuseFailAlloc_929_, sizeof(void*)*3 + 1, v_isProtected_915_);
lean_ctor_set_uint8(v_reuseFailAlloc_929_, sizeof(void*)*3 + 2, v_computeKind_916_);
lean_ctor_set_uint8(v_reuseFailAlloc_929_, sizeof(void*)*3 + 3, v_recKind_917_);
lean_ctor_set_uint8(v_reuseFailAlloc_929_, sizeof(void*)*3 + 4, v_isUnsafe_918_);
v___x_928_ = v_reuseFailAlloc_929_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
return v___x_928_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Modifiers_filterAttrs_spec__0(lean_object* v_p_931_, lean_object* v_as_932_, size_t v_i_933_, size_t v_stop_934_, lean_object* v_b_935_){
_start:
{
lean_object* v___y_937_; uint8_t v___x_941_; 
v___x_941_ = lean_usize_dec_eq(v_i_933_, v_stop_934_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; lean_object* v___x_943_; uint8_t v___x_944_; 
v___x_942_ = lean_array_uget_borrowed(v_as_932_, v_i_933_);
lean_inc_ref(v_p_931_);
lean_inc(v___x_942_);
v___x_943_ = lean_apply_1(v_p_931_, v___x_942_);
v___x_944_ = lean_unbox(v___x_943_);
if (v___x_944_ == 0)
{
v___y_937_ = v_b_935_;
goto v___jp_936_;
}
else
{
lean_object* v___x_945_; 
lean_inc(v___x_942_);
v___x_945_ = lean_array_push(v_b_935_, v___x_942_);
v___y_937_ = v___x_945_;
goto v___jp_936_;
}
}
else
{
lean_dec_ref(v_p_931_);
return v_b_935_;
}
v___jp_936_:
{
size_t v___x_938_; size_t v___x_939_; 
v___x_938_ = ((size_t)1ULL);
v___x_939_ = lean_usize_add(v_i_933_, v___x_938_);
v_i_933_ = v___x_939_;
v_b_935_ = v___y_937_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Modifiers_filterAttrs_spec__0___boxed(lean_object* v_p_946_, lean_object* v_as_947_, lean_object* v_i_948_, lean_object* v_stop_949_, lean_object* v_b_950_){
_start:
{
size_t v_i_boxed_951_; size_t v_stop_boxed_952_; lean_object* v_res_953_; 
v_i_boxed_951_ = lean_unbox_usize(v_i_948_);
lean_dec(v_i_948_);
v_stop_boxed_952_ = lean_unbox_usize(v_stop_949_);
lean_dec(v_stop_949_);
v_res_953_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Modifiers_filterAttrs_spec__0(v_p_946_, v_as_947_, v_i_boxed_951_, v_stop_boxed_952_, v_b_950_);
lean_dec_ref(v_as_947_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_filterAttrs(lean_object* v_modifiers_954_, lean_object* v_p_955_){
_start:
{
lean_object* v_stx_956_; lean_object* v_docString_x3f_957_; uint8_t v_visibility_958_; uint8_t v_isProtected_959_; uint8_t v_computeKind_960_; uint8_t v_recKind_961_; uint8_t v_isUnsafe_962_; lean_object* v_attrs_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_980_; 
v_stx_956_ = lean_ctor_get(v_modifiers_954_, 0);
v_docString_x3f_957_ = lean_ctor_get(v_modifiers_954_, 1);
v_visibility_958_ = lean_ctor_get_uint8(v_modifiers_954_, sizeof(void*)*3);
v_isProtected_959_ = lean_ctor_get_uint8(v_modifiers_954_, sizeof(void*)*3 + 1);
v_computeKind_960_ = lean_ctor_get_uint8(v_modifiers_954_, sizeof(void*)*3 + 2);
v_recKind_961_ = lean_ctor_get_uint8(v_modifiers_954_, sizeof(void*)*3 + 3);
v_isUnsafe_962_ = lean_ctor_get_uint8(v_modifiers_954_, sizeof(void*)*3 + 4);
v_attrs_963_ = lean_ctor_get(v_modifiers_954_, 2);
v_isSharedCheck_980_ = !lean_is_exclusive(v_modifiers_954_);
if (v_isSharedCheck_980_ == 0)
{
v___x_965_ = v_modifiers_954_;
v_isShared_966_ = v_isSharedCheck_980_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_attrs_963_);
lean_inc(v_docString_x3f_957_);
lean_inc(v_stx_956_);
lean_dec(v_modifiers_954_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_980_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; uint8_t v___x_970_; 
v___x_967_ = lean_unsigned_to_nat(0u);
v___x_968_ = lean_array_get_size(v_attrs_963_);
v___x_969_ = ((lean_object*)(l_Lean_Elab_instInhabitedModifiers_default___closed__0));
v___x_970_ = lean_nat_dec_lt(v___x_967_, v___x_968_);
if (v___x_970_ == 0)
{
lean_object* v___x_972_; 
lean_dec_ref(v_attrs_963_);
lean_dec_ref(v_p_955_);
if (v_isShared_966_ == 0)
{
lean_ctor_set(v___x_965_, 2, v___x_969_);
v___x_972_ = v___x_965_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_stx_956_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v_docString_x3f_957_);
lean_ctor_set(v_reuseFailAlloc_973_, 2, v___x_969_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*3, v_visibility_958_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*3 + 1, v_isProtected_959_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*3 + 2, v_computeKind_960_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*3 + 3, v_recKind_961_);
lean_ctor_set_uint8(v_reuseFailAlloc_973_, sizeof(void*)*3 + 4, v_isUnsafe_962_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
else
{
size_t v___x_974_; size_t v___x_975_; lean_object* v___x_976_; lean_object* v___x_978_; 
v___x_974_ = ((size_t)0ULL);
v___x_975_ = lean_usize_of_nat(v___x_968_);
v___x_976_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Modifiers_filterAttrs_spec__0(v_p_955_, v_attrs_963_, v___x_974_, v___x_975_, v___x_969_);
lean_dec_ref(v_attrs_963_);
if (v_isShared_966_ == 0)
{
lean_ctor_set(v___x_965_, 2, v___x_976_);
v___x_978_ = v___x_965_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v_stx_956_);
lean_ctor_set(v_reuseFailAlloc_979_, 1, v_docString_x3f_957_);
lean_ctor_set(v_reuseFailAlloc_979_, 2, v___x_976_);
lean_ctor_set_uint8(v_reuseFailAlloc_979_, sizeof(void*)*3, v_visibility_958_);
lean_ctor_set_uint8(v_reuseFailAlloc_979_, sizeof(void*)*3 + 1, v_isProtected_959_);
lean_ctor_set_uint8(v_reuseFailAlloc_979_, sizeof(void*)*3 + 2, v_computeKind_960_);
lean_ctor_set_uint8(v_reuseFailAlloc_979_, sizeof(void*)*3 + 3, v_recKind_961_);
lean_ctor_set_uint8(v_reuseFailAlloc_979_, sizeof(void*)*3 + 4, v_isUnsafe_962_);
v___x_978_ = v_reuseFailAlloc_979_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
return v___x_978_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Modifiers_anyAttr_spec__0(lean_object* v_p_981_, lean_object* v_as_982_, size_t v_i_983_, size_t v_stop_984_){
_start:
{
uint8_t v___x_985_; 
v___x_985_ = lean_usize_dec_eq(v_i_983_, v_stop_984_);
if (v___x_985_ == 0)
{
lean_object* v___x_986_; lean_object* v___x_987_; uint8_t v___x_988_; 
v___x_986_ = lean_array_uget_borrowed(v_as_982_, v_i_983_);
lean_inc_ref(v_p_981_);
lean_inc(v___x_986_);
v___x_987_ = lean_apply_1(v_p_981_, v___x_986_);
v___x_988_ = lean_unbox(v___x_987_);
if (v___x_988_ == 0)
{
size_t v___x_989_; size_t v___x_990_; 
v___x_989_ = ((size_t)1ULL);
v___x_990_ = lean_usize_add(v_i_983_, v___x_989_);
v_i_983_ = v___x_990_;
goto _start;
}
else
{
uint8_t v___x_992_; 
lean_dec_ref(v_p_981_);
v___x_992_ = lean_unbox(v___x_987_);
return v___x_992_;
}
}
else
{
uint8_t v___x_993_; 
lean_dec_ref(v_p_981_);
v___x_993_ = 0;
return v___x_993_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Modifiers_anyAttr_spec__0___boxed(lean_object* v_p_994_, lean_object* v_as_995_, lean_object* v_i_996_, lean_object* v_stop_997_){
_start:
{
size_t v_i_boxed_998_; size_t v_stop_boxed_999_; uint8_t v_res_1000_; lean_object* v_r_1001_; 
v_i_boxed_998_ = lean_unbox_usize(v_i_996_);
lean_dec(v_i_996_);
v_stop_boxed_999_ = lean_unbox_usize(v_stop_997_);
lean_dec(v_stop_997_);
v_res_1000_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Modifiers_anyAttr_spec__0(v_p_994_, v_as_995_, v_i_boxed_998_, v_stop_boxed_999_);
lean_dec_ref(v_as_995_);
v_r_1001_ = lean_box(v_res_1000_);
return v_r_1001_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Modifiers_anyAttr(lean_object* v_modifiers_1002_, lean_object* v_p_1003_){
_start:
{
lean_object* v_attrs_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
v_attrs_1004_ = lean_ctor_get(v_modifiers_1002_, 2);
v___x_1005_ = lean_unsigned_to_nat(0u);
v___x_1006_ = lean_array_get_size(v_attrs_1004_);
v___x_1007_ = lean_nat_dec_lt(v___x_1005_, v___x_1006_);
if (v___x_1007_ == 0)
{
lean_dec_ref(v_p_1003_);
return v___x_1007_;
}
else
{
if (v___x_1007_ == 0)
{
lean_dec_ref(v_p_1003_);
return v___x_1007_;
}
else
{
size_t v___x_1008_; size_t v___x_1009_; uint8_t v___x_1010_; 
v___x_1008_ = ((size_t)0ULL);
v___x_1009_ = lean_usize_of_nat(v___x_1006_);
v___x_1010_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Modifiers_anyAttr_spec__0(v_p_1003_, v_attrs_1004_, v___x_1008_, v___x_1009_);
return v___x_1010_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Modifiers_anyAttr___boxed(lean_object* v_modifiers_1011_, lean_object* v_p_1012_){
_start:
{
uint8_t v_res_1013_; lean_object* v_r_1014_; 
v_res_1013_ = l_Lean_Elab_Modifiers_anyAttr(v_modifiers_1011_, v_p_1012_);
lean_dec_ref(v_modifiers_1011_);
v_r_1014_ = lean_box(v_res_1013_);
return v_r_1014_;
}
}
static lean_object* _init_l_Lean_Elab_instToFormatModifiers___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1017_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__0___closed__0));
v___x_1018_ = lean_string_length(v___x_1017_);
return v___x_1018_;
}
}
static lean_object* _init_l_Lean_Elab_instToFormatModifiers___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1019_ = lean_obj_once(&l_Lean_Elab_instToFormatModifiers___lam__0___closed__2, &l_Lean_Elab_instToFormatModifiers___lam__0___closed__2_once, _init_l_Lean_Elab_instToFormatModifiers___lam__0___closed__2);
v___x_1020_ = lean_nat_to_int(v___x_1019_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instToFormatModifiers___lam__0(lean_object* v_attr_1027_){
_start:
{
uint8_t v_kind_1028_; lean_object* v_name_1029_; lean_object* v_stx_1030_; lean_object* v___y_1032_; 
v_kind_1028_ = lean_ctor_get_uint8(v_attr_1027_, sizeof(void*)*4);
v_name_1029_ = lean_ctor_get(v_attr_1027_, 0);
lean_inc(v_name_1029_);
v_stx_1030_ = lean_ctor_get(v_attr_1027_, 1);
lean_inc(v_stx_1030_);
lean_dec_ref(v_attr_1027_);
switch(v_kind_1028_)
{
case 0:
{
lean_object* v___x_1054_; 
v___x_1054_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__4));
v___y_1032_ = v___x_1054_;
goto v___jp_1031_;
}
case 1:
{
lean_object* v___x_1055_; 
v___x_1055_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__0___closed__6));
v___y_1032_ = v___x_1055_;
goto v___jp_1031_;
}
case 2:
{
lean_object* v___x_1056_; 
v___x_1056_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__0___closed__7));
v___y_1032_ = v___x_1056_;
goto v___jp_1031_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1031_:
{
lean_object* v___x_1033_; uint8_t v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; uint8_t v___x_1052_; lean_object* v___x_1053_; 
lean_inc_ref(v___y_1032_);
v___x_1033_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1033_, 0, v___y_1032_);
v___x_1034_ = 1;
v___x_1035_ = l_Lean_Name_toString(v_name_1029_, v___x_1034_);
v___x_1036_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1035_);
v___x_1037_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1033_);
lean_ctor_set(v___x_1037_, 1, v___x_1036_);
v___x_1038_ = lean_box(0);
v___x_1039_ = 0;
v___x_1040_ = l_Lean_Syntax_formatStx(v_stx_1030_, v___x_1038_, v___x_1039_);
v___x_1041_ = l_Std_Format_defWidth;
v___x_1042_ = lean_unsigned_to_nat(0u);
v___x_1043_ = l_Std_Format_pretty(v___x_1040_, v___x_1041_, v___x_1042_, v___x_1042_);
v___x_1044_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1044_, 0, v___x_1043_);
v___x_1045_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1037_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v___x_1046_ = lean_obj_once(&l_Lean_Elab_instToFormatModifiers___lam__0___closed__3, &l_Lean_Elab_instToFormatModifiers___lam__0___closed__3_once, _init_l_Lean_Elab_instToFormatModifiers___lam__0___closed__3);
v___x_1047_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__0___closed__4));
v___x_1048_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
lean_ctor_set(v___x_1048_, 1, v___x_1045_);
v___x_1049_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__0___closed__5));
v___x_1050_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1050_, 0, v___x_1048_);
lean_ctor_set(v___x_1050_, 1, v___x_1049_);
v___x_1051_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1051_, 0, v___x_1046_);
lean_ctor_set(v___x_1051_, 1, v___x_1050_);
v___x_1052_ = 0;
v___x_1053_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1053_, 0, v___x_1051_);
lean_ctor_set_uint8(v___x_1053_, sizeof(void*)*1, v___x_1052_);
return v___x_1053_;
}
}
}
static lean_object* _init_l_Lean_Elab_instToFormatModifiers___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__0));
v___x_1066_ = lean_string_length(v___x_1065_);
return v___x_1066_;
}
}
static lean_object* _init_l_Lean_Elab_instToFormatModifiers___lam__1___closed__6(void){
_start:
{
lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1067_ = lean_obj_once(&l_Lean_Elab_instToFormatModifiers___lam__1___closed__5, &l_Lean_Elab_instToFormatModifiers___lam__1___closed__5_once, _init_l_Lean_Elab_instToFormatModifiers___lam__1___closed__5);
v___x_1068_ = lean_nat_to_int(v___x_1067_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instToFormatModifiers___lam__1(lean_object* v___f_1125_, lean_object* v___f_1126_, lean_object* v_m_1127_){
_start:
{
lean_object* v_docString_x3f_1128_; uint8_t v_visibility_1129_; uint8_t v_isProtected_1130_; uint8_t v_computeKind_1131_; uint8_t v_recKind_1132_; uint8_t v_isUnsafe_1133_; lean_object* v_attrs_1134_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v___y_1160_; lean_object* v___y_1161_; lean_object* v___y_1167_; lean_object* v___y_1168_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v___y_1180_; 
v_docString_x3f_1128_ = lean_ctor_get(v_m_1127_, 1);
lean_inc(v_docString_x3f_1128_);
v_visibility_1129_ = lean_ctor_get_uint8(v_m_1127_, sizeof(void*)*3);
v_isProtected_1130_ = lean_ctor_get_uint8(v_m_1127_, sizeof(void*)*3 + 1);
v_computeKind_1131_ = lean_ctor_get_uint8(v_m_1127_, sizeof(void*)*3 + 2);
v_recKind_1132_ = lean_ctor_get_uint8(v_m_1127_, sizeof(void*)*3 + 3);
v_isUnsafe_1133_ = lean_ctor_get_uint8(v_m_1127_, sizeof(void*)*3 + 4);
v_attrs_1134_ = lean_ctor_get(v_m_1127_, 2);
lean_inc_ref(v_attrs_1134_);
lean_dec_ref(v_m_1127_);
if (!lean_is_scalar(v_docString_x3f_1128_))
{
lean_object* v_val_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; 
v_val_1185_ = lean_ctor_get(v_docString_x3f_1128_, 0);
lean_inc(v_val_1185_);
lean_dec_ref_known(v_docString_x3f_1128_, 1);
v___x_1186_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__32));
v___x_1187_ = lean_box(0);
v___x_1188_ = 0;
v___x_1189_ = l_Lean_Syntax_formatStx(v_val_1185_, v___x_1187_, v___x_1188_);
v___x_1190_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1186_);
lean_ctor_set(v___x_1190_, 1, v___x_1189_);
v___x_1191_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__34));
v___x_1192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1190_);
lean_ctor_set(v___x_1192_, 1, v___x_1191_);
v___x_1193_ = lean_box(0);
v___x_1194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1192_);
lean_ctor_set(v___x_1194_, 1, v___x_1193_);
v___y_1180_ = v___x_1194_;
goto v___jp_1179_;
}
else
{
lean_object* v___x_1184_; 
v___x_1184_ = lean_box(0);
v___y_1180_ = v___x_1184_;
goto v___jp_1179_;
}
v___jp_1135_:
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v_components_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; lean_object* v___x_1152_; 
lean_inc(v___y_1137_);
v___x_1138_ = l_List_appendTR___redArg(v___y_1136_, v___y_1137_);
v___x_1139_ = lean_array_to_list(v_attrs_1134_);
v___x_1140_ = lean_box(0);
v___x_1141_ = l_List_mapTR_loop___redArg(v___f_1125_, v___x_1139_, v___x_1140_);
v_components_1142_ = l_List_appendTR___redArg(v___x_1138_, v___x_1141_);
v___x_1143_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__3));
v___x_1144_ = l_Std_Format_joinSep___redArg(v___f_1126_, v_components_1142_, v___x_1143_);
v___x_1145_ = lean_obj_once(&l_Lean_Elab_instToFormatModifiers___lam__1___closed__6, &l_Lean_Elab_instToFormatModifiers___lam__1___closed__6_once, _init_l_Lean_Elab_instToFormatModifiers___lam__1___closed__6);
v___x_1146_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__7));
v___x_1147_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1146_);
lean_ctor_set(v___x_1147_, 1, v___x_1144_);
v___x_1148_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__8));
v___x_1149_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1147_);
lean_ctor_set(v___x_1149_, 1, v___x_1148_);
v___x_1150_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1145_);
lean_ctor_set(v___x_1150_, 1, v___x_1149_);
v___x_1151_ = 0;
v___x_1152_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1152_, 0, v___x_1150_);
lean_ctor_set_uint8(v___x_1152_, sizeof(void*)*1, v___x_1151_);
return v___x_1152_;
}
v___jp_1153_:
{
lean_object* v___x_1156_; 
lean_inc(v___y_1155_);
v___x_1156_ = l_List_appendTR___redArg(v___y_1154_, v___y_1155_);
if (v_isUnsafe_1133_ == 0)
{
lean_object* v___x_1157_; 
v___x_1157_ = lean_box(0);
v___y_1136_ = v___x_1156_;
v___y_1137_ = v___x_1157_;
goto v___jp_1135_;
}
else
{
lean_object* v___x_1158_; 
v___x_1158_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__11));
v___y_1136_ = v___x_1156_;
v___y_1137_ = v___x_1158_;
goto v___jp_1135_;
}
}
v___jp_1159_:
{
lean_object* v___x_1162_; 
lean_inc(v___y_1161_);
v___x_1162_ = l_List_appendTR___redArg(v___y_1160_, v___y_1161_);
switch(v_recKind_1132_)
{
case 0:
{
lean_object* v___x_1163_; 
v___x_1163_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__14));
v___y_1154_ = v___x_1162_;
v___y_1155_ = v___x_1163_;
goto v___jp_1153_;
}
case 1:
{
lean_object* v___x_1164_; 
v___x_1164_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__17));
v___y_1154_ = v___x_1162_;
v___y_1155_ = v___x_1164_;
goto v___jp_1153_;
}
default: 
{
lean_object* v___x_1165_; 
v___x_1165_ = lean_box(0);
v___y_1154_ = v___x_1162_;
v___y_1155_ = v___x_1165_;
goto v___jp_1153_;
}
}
}
v___jp_1166_:
{
lean_object* v___x_1169_; 
lean_inc(v___y_1168_);
v___x_1169_ = l_List_appendTR___redArg(v___y_1167_, v___y_1168_);
switch(v_computeKind_1131_)
{
case 0:
{
lean_object* v___x_1170_; 
v___x_1170_ = lean_box(0);
v___y_1160_ = v___x_1169_;
v___y_1161_ = v___x_1170_;
goto v___jp_1159_;
}
case 1:
{
lean_object* v___x_1171_; 
v___x_1171_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__20));
v___y_1160_ = v___x_1169_;
v___y_1161_ = v___x_1171_;
goto v___jp_1159_;
}
case 2:
{
lean_object* v___x_1172_; 
v___x_1172_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__23));
v___y_1160_ = v___x_1169_;
v___y_1161_ = v___x_1172_;
goto v___jp_1159_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1173_:
{
lean_object* v___x_1176_; 
lean_inc(v___y_1175_);
v___x_1176_ = l_List_appendTR___redArg(v___y_1174_, v___y_1175_);
if (v_isProtected_1130_ == 0)
{
lean_object* v___x_1177_; 
v___x_1177_ = lean_box(0);
v___y_1167_ = v___x_1176_;
v___y_1168_ = v___x_1177_;
goto v___jp_1166_;
}
else
{
lean_object* v___x_1178_; 
v___x_1178_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__26));
v___y_1167_ = v___x_1176_;
v___y_1168_ = v___x_1178_;
goto v___jp_1166_;
}
}
v___jp_1179_:
{
switch(v_visibility_1129_)
{
case 0:
{
lean_object* v___x_1181_; 
v___x_1181_ = lean_box(0);
v___y_1174_ = v___y_1180_;
v___y_1175_ = v___x_1181_;
goto v___jp_1173_;
}
case 1:
{
lean_object* v___x_1182_; 
v___x_1182_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__28));
v___y_1174_ = v___y_1180_;
v___y_1175_ = v___x_1182_;
goto v___jp_1173_;
}
case 2:
{
lean_object* v___x_1183_; 
v___x_1183_ = ((lean_object*)(l_Lean_Elab_instToFormatModifiers___lam__1___closed__30));
v___y_1174_ = v___y_1180_;
v___y_1175_ = v___x_1183_;
goto v___jp_1173_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instToStringModifiers___lam__0(lean_object* v_f_1201_){
_start:
{
lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1202_ = l_Std_Format_defWidth;
v___x_1203_ = lean_unsigned_to_nat(0u);
v___x_1204_ = l_Std_Format_pretty(v_f_1201_, v___x_1202_, v___x_1203_, v___x_1203_);
return v___x_1204_;
}
}
static lean_object* _init_l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__1(void){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = ((lean_object*)(l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__0));
v___x_1212_ = l_Lean_stringToMessageData(v___x_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDocComment_x3f___redArg(lean_object* v_inst_1214_, lean_object* v_inst_1215_, lean_object* v_optDocComment_1216_){
_start:
{
lean_object* v_toApplicative_1217_; lean_object* v_toPure_1218_; lean_object* v___x_1219_; 
v_toApplicative_1217_ = lean_ctor_get(v_inst_1214_, 0);
v_toPure_1218_ = lean_ctor_get(v_toApplicative_1217_, 1);
v___x_1219_ = l_Lean_Syntax_getOptional_x3f(v_optDocComment_1216_);
if (!lean_is_scalar(v___x_1219_))
{
lean_object* v_val_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1264_; 
v_val_1222_ = lean_ctor_get(v___x_1219_, 0);
v_isSharedCheck_1264_ = !lean_is_exclusive(v___x_1219_);
if (v_isSharedCheck_1264_ == 0)
{
v___x_1224_ = v___x_1219_;
v_isShared_1225_ = v_isSharedCheck_1264_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_val_1222_);
lean_dec(v___x_1219_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1264_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1234_ = lean_unsigned_to_nat(1u);
v___x_1235_ = l_Lean_Syntax_getArg(v_val_1222_, v___x_1234_);
if (lean_obj_tag(v___x_1235_) == 1)
{
lean_object* v_kind_1236_; 
v_kind_1236_ = lean_ctor_get(v___x_1235_, 1);
lean_inc(v_kind_1236_);
if (lean_obj_tag(v_kind_1236_) == 1)
{
lean_object* v_pre_1237_; 
v_pre_1237_ = lean_ctor_get(v_kind_1236_, 0);
lean_inc(v_pre_1237_);
if (lean_obj_tag(v_pre_1237_) == 1)
{
lean_object* v_pre_1238_; 
v_pre_1238_ = lean_ctor_get(v_pre_1237_, 0);
lean_inc(v_pre_1238_);
if (lean_obj_tag(v_pre_1238_) == 1)
{
lean_object* v_pre_1239_; 
v_pre_1239_ = lean_ctor_get(v_pre_1238_, 0);
lean_inc(v_pre_1239_);
if (lean_obj_tag(v_pre_1239_) == 1)
{
lean_object* v_pre_1240_; 
v_pre_1240_ = lean_ctor_get(v_pre_1239_, 0);
if (lean_obj_tag(v_pre_1240_) == 0)
{
lean_object* v_args_1241_; lean_object* v_str_1242_; lean_object* v_str_1243_; lean_object* v_str_1244_; lean_object* v_str_1245_; lean_object* v___x_1246_; uint8_t v___x_1247_; 
v_args_1241_ = lean_ctor_get(v___x_1235_, 2);
lean_inc_ref(v_args_1241_);
lean_dec_ref_known(v___x_1235_, 3);
v_str_1242_ = lean_ctor_get(v_kind_1236_, 1);
lean_inc_ref(v_str_1242_);
lean_dec_ref_known(v_kind_1236_, 2);
v_str_1243_ = lean_ctor_get(v_pre_1237_, 1);
lean_inc_ref(v_str_1243_);
lean_dec_ref_known(v_pre_1237_, 2);
v_str_1244_ = lean_ctor_get(v_pre_1238_, 1);
lean_inc_ref(v_str_1244_);
lean_dec_ref_known(v_pre_1238_, 2);
v_str_1245_ = lean_ctor_get(v_pre_1239_, 1);
lean_inc_ref(v_str_1245_);
lean_dec_ref_known(v_pre_1239_, 2);
v___x_1246_ = ((lean_object*)(l___private_Lean_Elab_DeclModifiers_0__Lean_initFn___closed__5_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4_));
v___x_1247_ = lean_string_dec_eq(v_str_1245_, v___x_1246_);
lean_dec_ref(v_str_1245_);
if (v___x_1247_ == 0)
{
lean_dec_ref(v_str_1244_);
lean_dec_ref(v_str_1243_);
lean_dec_ref(v_str_1242_);
lean_dec_ref(v_args_1241_);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
else
{
lean_object* v___x_1248_; uint8_t v___x_1249_; 
v___x_1248_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__6));
v___x_1249_ = lean_string_dec_eq(v_str_1244_, v___x_1248_);
lean_dec_ref(v_str_1244_);
if (v___x_1249_ == 0)
{
lean_dec_ref(v_str_1243_);
lean_dec_ref(v_str_1242_);
lean_dec_ref(v_args_1241_);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
else
{
lean_object* v___x_1250_; uint8_t v___x_1251_; 
v___x_1250_ = ((lean_object*)(l_Lean_Elab_elabVisibility___redArg___lam__3___closed__7));
v___x_1251_ = lean_string_dec_eq(v_str_1243_, v___x_1250_);
lean_dec_ref(v_str_1243_);
if (v___x_1251_ == 0)
{
lean_dec_ref(v_str_1242_);
lean_dec_ref(v_args_1241_);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
else
{
lean_object* v___x_1252_; uint8_t v___x_1253_; 
v___x_1252_ = ((lean_object*)(l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__2));
v___x_1253_ = lean_string_dec_eq(v_str_1242_, v___x_1252_);
lean_dec_ref(v_str_1242_);
if (v___x_1253_ == 0)
{
lean_dec_ref(v_args_1241_);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
else
{
lean_object* v___x_1254_; lean_object* v___x_1255_; uint8_t v___x_1256_; 
v___x_1254_ = lean_array_get_size(v_args_1241_);
v___x_1255_ = lean_unsigned_to_nat(2u);
v___x_1256_ = lean_nat_dec_eq(v___x_1254_, v___x_1255_);
if (v___x_1256_ == 0)
{
lean_dec_ref(v_args_1241_);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
else
{
lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1257_ = lean_unsigned_to_nat(0u);
v___x_1258_ = lean_array_fget(v_args_1241_, v___x_1257_);
lean_dec_ref(v_args_1241_);
if (lean_obj_tag(v___x_1258_) == 2)
{
lean_object* v_val_1259_; lean_object* v___x_1261_; 
lean_inc(v_toPure_1218_);
lean_dec(v_val_1222_);
lean_dec_ref(v_inst_1215_);
lean_dec_ref(v_inst_1214_);
v_val_1259_ = lean_ctor_get(v___x_1258_, 1);
lean_inc_ref(v_val_1259_);
lean_dec_ref_known(v___x_1258_, 2);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v_val_1259_);
v___x_1261_ = v___x_1224_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_val_1259_);
v___x_1261_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
lean_object* v___x_1262_; 
v___x_1262_ = lean_apply_2(v_toPure_1218_, lean_box(0), v___x_1261_);
return v___x_1262_;
}
}
else
{
lean_dec(v___x_1258_);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1239_, 2);
lean_dec_ref_known(v_pre_1238_, 2);
lean_dec_ref_known(v_pre_1237_, 2);
lean_dec_ref_known(v_kind_1236_, 2);
lean_dec_ref_known(v___x_1235_, 3);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
}
else
{
lean_dec_ref_known(v_pre_1238_, 2);
lean_dec(v_pre_1239_);
lean_dec_ref_known(v_pre_1237_, 2);
lean_dec_ref_known(v_kind_1236_, 2);
lean_dec_ref_known(v___x_1235_, 3);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
}
else
{
lean_dec(v_pre_1238_);
lean_dec_ref_known(v_pre_1237_, 2);
lean_dec_ref_known(v_kind_1236_, 2);
lean_dec_ref_known(v___x_1235_, 3);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
}
else
{
lean_dec_ref_known(v_kind_1236_, 2);
lean_dec(v_pre_1237_);
lean_dec_ref_known(v___x_1235_, 3);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
}
else
{
lean_dec_ref_known(v___x_1235_, 3);
lean_dec(v_kind_1236_);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
}
else
{
lean_dec(v___x_1235_);
lean_del_object(v___x_1224_);
goto v___jp_1226_;
}
v___jp_1226_:
{
lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1227_ = lean_obj_once(&l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__1, &l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__1_once, _init_l_Lean_Elab_expandOptDocComment_x3f___redArg___closed__1);
v___x_1228_ = lean_unsigned_to_nat(1u);
v___x_1229_ = l_Lean_Syntax_getArg(v_val_1222_, v___x_1228_);
v___x_1230_ = l_Lean_MessageData_ofSyntax(v___x_1229_);
v___x_1231_ = l_Lean_indentD(v___x_1230_);
v___x_1232_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1227_);
lean_ctor_set(v___x_1232_, 1, v___x_1231_);
v___x_1233_ = l_Lean_throwErrorAt___redArg(v_inst_1214_, v_inst_1215_, v_val_1222_, v___x_1232_);
return v___x_1233_;
}
}
}
else
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
lean_inc(v_toPure_1218_);
lean_dec_ref(v_inst_1215_);
lean_dec_ref(v_inst_1214_);
v___x_1220_ = lean_box(0);
v___x_1221_ = lean_apply_2(v_toPure_1218_, lean_box(0), v___x_1220_);
return v___x_1221_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDocComment_x3f___redArg___boxed(lean_object* v_inst_1265_, lean_object* v_inst_1266_, lean_object* v_optDocComment_1267_){
_start:
{
lean_object* v_res_1268_; 
v_res_1268_ = l_Lean_Elab_expandOptDocComment_x3f___redArg(v_inst_1265_, v_inst_1266_, v_optDocComment_1267_);
lean_dec(v_optDocComment_1267_);
return v_res_1268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDocComment_x3f(lean_object* v_m_1269_, lean_object* v_inst_1270_, lean_object* v_inst_1271_, lean_object* v_optDocComment_1272_){
_start:
{
lean_object* v___x_1273_; 
v___x_1273_ = l_Lean_Elab_expandOptDocComment_x3f___redArg(v_inst_1270_, v_inst_1271_, v_optDocComment_1272_);
return v___x_1273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandOptDocComment_x3f___boxed(lean_object* v_m_1274_, lean_object* v_inst_1275_, lean_object* v_inst_1276_, lean_object* v_optDocComment_1277_){
_start:
{
lean_object* v_res_1278_; 
v_res_1278_ = l_Lean_Elab_expandOptDocComment_x3f(v_m_1274_, v_inst_1275_, v_inst_1276_, v_optDocComment_1277_);
lean_dec(v_optDocComment_1277_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__0(lean_object* v_stx_1279_, lean_object* v___y_1280_, uint8_t v_visibility_1281_, uint8_t v___y_1282_, uint8_t v___y_1283_, uint8_t v___y_1284_, lean_object* v_toPure_1285_, lean_object* v_unsafeStx_1286_, lean_object* v_attrs_1287_){
_start:
{
uint8_t v___y_1289_; uint8_t v___x_1292_; 
v___x_1292_ = l_Lean_Syntax_isNone(v_unsafeStx_1286_);
if (v___x_1292_ == 0)
{
uint8_t v___x_1293_; 
v___x_1293_ = 1;
v___y_1289_ = v___x_1293_;
goto v___jp_1288_;
}
else
{
uint8_t v___x_1294_; 
v___x_1294_ = 0;
v___y_1289_ = v___x_1294_;
goto v___jp_1288_;
}
v___jp_1288_:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1290_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1290_, 0, v_stx_1279_);
lean_ctor_set(v___x_1290_, 1, v___y_1280_);
lean_ctor_set(v___x_1290_, 2, v_attrs_1287_);
lean_ctor_set_uint8(v___x_1290_, sizeof(void*)*3, v_visibility_1281_);
lean_ctor_set_uint8(v___x_1290_, sizeof(void*)*3 + 1, v___y_1282_);
lean_ctor_set_uint8(v___x_1290_, sizeof(void*)*3 + 2, v___y_1283_);
lean_ctor_set_uint8(v___x_1290_, sizeof(void*)*3 + 3, v___y_1284_);
lean_ctor_set_uint8(v___x_1290_, sizeof(void*)*3 + 4, v___y_1289_);
v___x_1291_ = lean_apply_2(v_toPure_1285_, lean_box(0), v___x_1290_);
return v___x_1291_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__0___boxed(lean_object* v_stx_1295_, lean_object* v___y_1296_, lean_object* v_visibility_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v_toPure_1301_, lean_object* v_unsafeStx_1302_, lean_object* v_attrs_1303_){
_start:
{
uint8_t v_visibility_boxed_1304_; uint8_t v___y_305__boxed_1305_; uint8_t v___y_306__boxed_1306_; uint8_t v___y_307__boxed_1307_; lean_object* v_res_1308_; 
v_visibility_boxed_1304_ = lean_unbox(v_visibility_1297_);
v___y_305__boxed_1305_ = lean_unbox(v___y_1298_);
v___y_306__boxed_1306_ = lean_unbox(v___y_1299_);
v___y_307__boxed_1307_ = lean_unbox(v___y_1300_);
v_res_1308_ = l_Lean_Elab_elabModifiers___redArg___lam__0(v_stx_1295_, v___y_1296_, v_visibility_boxed_1304_, v___y_305__boxed_1305_, v___y_306__boxed_1306_, v___y_307__boxed_1307_, v_toPure_1301_, v_unsafeStx_1302_, v_attrs_1303_);
lean_dec(v_unsafeStx_1302_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__1(lean_object* v___f_1309_, lean_object* v_attrs_1310_){
_start:
{
lean_object* v___x_1311_; 
v___x_1311_ = lean_apply_1(v___f_1309_, v_attrs_1310_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__3(lean_object* v_stx_1312_, lean_object* v___y_1313_, uint8_t v___y_1314_, uint8_t v___y_1315_, lean_object* v_toPure_1316_, lean_object* v_unsafeStx_1317_, lean_object* v_attrsStx_1318_, lean_object* v___x_1319_, lean_object* v_toBind_1320_, lean_object* v_inst_1321_, lean_object* v_inst_1322_, lean_object* v_inst_1323_, lean_object* v_inst_1324_, lean_object* v_inst_1325_, lean_object* v_inst_1326_, lean_object* v_inst_1327_, lean_object* v_inst_1328_, lean_object* v_inst_1329_, lean_object* v_inst_1330_, lean_object* v_inst_1331_, lean_object* v_inst_1332_, lean_object* v_protectedStx_1333_, uint8_t v_visibility_1334_){
_start:
{
uint8_t v___y_1336_; uint8_t v___x_1351_; 
v___x_1351_ = l_Lean_Syntax_isNone(v_protectedStx_1333_);
if (v___x_1351_ == 0)
{
uint8_t v___x_1352_; 
v___x_1352_ = 1;
v___y_1336_ = v___x_1352_;
goto v___jp_1335_;
}
else
{
uint8_t v___x_1353_; 
v___x_1353_ = 0;
v___y_1336_ = v___x_1353_;
goto v___jp_1335_;
}
v___jp_1335_:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___f_1341_; lean_object* v___x_1342_; 
v___x_1337_ = lean_box(v_visibility_1334_);
v___x_1338_ = lean_box(v___y_1336_);
v___x_1339_ = lean_box(v___y_1314_);
v___x_1340_ = lean_box(v___y_1315_);
lean_inc(v_toPure_1316_);
v___f_1341_ = lean_alloc_closure((void*)(l_Lean_Elab_elabModifiers___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_1341_, 0, v_stx_1312_);
lean_closure_set(v___f_1341_, 1, v___y_1313_);
lean_closure_set(v___f_1341_, 2, v___x_1337_);
lean_closure_set(v___f_1341_, 3, v___x_1338_);
lean_closure_set(v___f_1341_, 4, v___x_1339_);
lean_closure_set(v___f_1341_, 5, v___x_1340_);
lean_closure_set(v___f_1341_, 6, v_toPure_1316_);
lean_closure_set(v___f_1341_, 7, v_unsafeStx_1317_);
v___x_1342_ = l_Lean_Syntax_getOptional_x3f(v_attrsStx_1318_);
if (!lean_is_scalar(v___x_1342_))
{
lean_object* v_val_1347_; lean_object* v___f_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
lean_dec(v_toPure_1316_);
v_val_1347_ = lean_ctor_get(v___x_1342_, 0);
lean_inc(v_val_1347_);
lean_dec_ref_known(v___x_1342_, 1);
v___f_1348_ = lean_alloc_closure((void*)(l_Lean_Elab_elabModifiers___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1348_, 0, v___f_1341_);
v___x_1349_ = l_Lean_Elab_elabDeclAttrs___redArg(v_inst_1321_, v_inst_1322_, v_inst_1323_, v_inst_1324_, v_inst_1325_, v_inst_1326_, v_inst_1327_, v_inst_1328_, v_inst_1329_, v_inst_1330_, v_inst_1331_, v_inst_1332_, v_val_1347_);
v___x_1350_ = lean_apply_4(v_toBind_1320_, lean_box(0), lean_box(0), v___x_1349_, v___f_1348_);
return v___x_1350_;
}
else
{
lean_object* v___f_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
lean_dec(v_inst_1332_);
lean_dec(v_inst_1331_);
lean_dec_ref(v_inst_1330_);
lean_dec(v_inst_1329_);
lean_dec_ref(v_inst_1328_);
lean_dec_ref(v_inst_1327_);
lean_dec_ref(v_inst_1326_);
lean_dec_ref(v_inst_1325_);
lean_dec_ref(v_inst_1324_);
lean_dec_ref(v_inst_1323_);
lean_dec_ref(v_inst_1322_);
lean_dec_ref(v_inst_1321_);
v___f_1343_ = lean_alloc_closure((void*)(l_Lean_Elab_elabModifiers___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1343_, 0, v___f_1341_);
v___x_1344_ = lean_mk_empty_array_with_capacity(v___x_1319_);
v___x_1345_ = lean_apply_2(v_toPure_1316_, lean_box(0), v___x_1344_);
v___x_1346_ = lean_apply_4(v_toBind_1320_, lean_box(0), lean_box(0), v___x_1345_, v___f_1343_);
return v___x_1346_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_stx_1354_ = _args[0];
lean_object* v___y_1355_ = _args[1];
lean_object* v___y_1356_ = _args[2];
lean_object* v___y_1357_ = _args[3];
lean_object* v_toPure_1358_ = _args[4];
lean_object* v_unsafeStx_1359_ = _args[5];
lean_object* v_attrsStx_1360_ = _args[6];
lean_object* v___x_1361_ = _args[7];
lean_object* v_toBind_1362_ = _args[8];
lean_object* v_inst_1363_ = _args[9];
lean_object* v_inst_1364_ = _args[10];
lean_object* v_inst_1365_ = _args[11];
lean_object* v_inst_1366_ = _args[12];
lean_object* v_inst_1367_ = _args[13];
lean_object* v_inst_1368_ = _args[14];
lean_object* v_inst_1369_ = _args[15];
lean_object* v_inst_1370_ = _args[16];
lean_object* v_inst_1371_ = _args[17];
lean_object* v_inst_1372_ = _args[18];
lean_object* v_inst_1373_ = _args[19];
lean_object* v_inst_1374_ = _args[20];
lean_object* v_protectedStx_1375_ = _args[21];
lean_object* v_visibility_1376_ = _args[22];
_start:
{
uint8_t v___y_335__boxed_1377_; uint8_t v___y_336__boxed_1378_; uint8_t v_visibility_boxed_1379_; lean_object* v_res_1380_; 
v___y_335__boxed_1377_ = lean_unbox(v___y_1356_);
v___y_336__boxed_1378_ = lean_unbox(v___y_1357_);
v_visibility_boxed_1379_ = lean_unbox(v_visibility_1376_);
v_res_1380_ = l_Lean_Elab_elabModifiers___redArg___lam__3(v_stx_1354_, v___y_1355_, v___y_335__boxed_1377_, v___y_336__boxed_1378_, v_toPure_1358_, v_unsafeStx_1359_, v_attrsStx_1360_, v___x_1361_, v_toBind_1362_, v_inst_1363_, v_inst_1364_, v_inst_1365_, v_inst_1366_, v_inst_1367_, v_inst_1368_, v_inst_1369_, v_inst_1370_, v_inst_1371_, v_inst_1372_, v_inst_1373_, v_inst_1374_, v_protectedStx_1375_, v_visibility_boxed_1379_);
lean_dec(v_protectedStx_1375_);
lean_dec(v___x_1361_);
lean_dec(v_attrsStx_1360_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg(lean_object* v_inst_1391_, lean_object* v_inst_1392_, lean_object* v_inst_1393_, lean_object* v_inst_1394_, lean_object* v_inst_1395_, lean_object* v_inst_1396_, lean_object* v_inst_1397_, lean_object* v_inst_1398_, lean_object* v_inst_1399_, lean_object* v_inst_1400_, lean_object* v_inst_1401_, lean_object* v_inst_1402_, lean_object* v_stx_1403_, uint8_t v_isExample_1404_){
_start:
{
lean_object* v_toApplicative_1405_; lean_object* v_toBind_1406_; lean_object* v___y_1408_; lean_object* v___y_1409_; lean_object* v_toPure_1412_; lean_object* v___x_1413_; lean_object* v_docCommentStx_1414_; lean_object* v___x_1415_; lean_object* v_attrsStx_1416_; lean_object* v___x_1417_; lean_object* v_visibilityStx_1418_; lean_object* v___x_1419_; lean_object* v_protectedStx_1420_; uint8_t v___y_1422_; uint8_t v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; uint8_t v___y_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; uint8_t v___y_1454_; lean_object* v___x_1467_; lean_object* v___x_1468_; uint8_t v___x_1469_; 
v_toApplicative_1405_ = lean_ctor_get(v_inst_1391_, 0);
v_toBind_1406_ = lean_ctor_get(v_inst_1391_, 1);
lean_inc(v_toBind_1406_);
v_toPure_1412_ = lean_ctor_get(v_toApplicative_1405_, 1);
v___x_1413_ = lean_unsigned_to_nat(0u);
v_docCommentStx_1414_ = l_Lean_Syntax_getArg(v_stx_1403_, v___x_1413_);
v___x_1415_ = lean_unsigned_to_nat(1u);
v_attrsStx_1416_ = l_Lean_Syntax_getArg(v_stx_1403_, v___x_1415_);
v___x_1417_ = lean_unsigned_to_nat(2u);
v_visibilityStx_1418_ = l_Lean_Syntax_getArg(v_stx_1403_, v___x_1417_);
v___x_1419_ = lean_unsigned_to_nat(3u);
v_protectedStx_1420_ = l_Lean_Syntax_getArg(v_stx_1403_, v___x_1419_);
v___x_1467_ = lean_unsigned_to_nat(4u);
v___x_1468_ = l_Lean_Syntax_getArg(v_stx_1403_, v___x_1467_);
v___x_1469_ = l_Lean_Syntax_isNone(v___x_1468_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
v___x_1470_ = l_Lean_Syntax_getArg(v___x_1468_, v___x_1413_);
lean_dec(v___x_1468_);
v___x_1471_ = l_Lean_Syntax_getKind(v___x_1470_);
v___x_1472_ = ((lean_object*)(l_Lean_Elab_elabModifiers___redArg___closed__1));
v___x_1473_ = lean_name_eq(v___x_1471_, v___x_1472_);
lean_dec(v___x_1471_);
if (v___x_1473_ == 0)
{
uint8_t v___x_1474_; 
v___x_1474_ = 2;
v___y_1454_ = v___x_1474_;
goto v___jp_1453_;
}
else
{
uint8_t v___x_1475_; 
v___x_1475_ = 1;
v___y_1454_ = v___x_1475_;
goto v___jp_1453_;
}
}
else
{
uint8_t v___x_1476_; 
lean_dec(v___x_1468_);
v___x_1476_ = 0;
v___y_1454_ = v___x_1476_;
goto v___jp_1453_;
}
v___jp_1407_:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1410_ = l_Lean_Elab_elabVisibility___redArg(v_inst_1391_, v_inst_1394_, v_inst_1392_, v_inst_1399_, v_inst_1401_, v_inst_1400_, v___y_1409_, v_isExample_1404_);
v___x_1411_ = lean_apply_4(v_toBind_1406_, lean_box(0), lean_box(0), v___x_1410_, v___y_1408_);
return v___x_1411_;
}
v___jp_1421_:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___f_1428_; lean_object* v___x_1429_; 
v___x_1426_ = lean_box(v___y_1423_);
v___x_1427_ = lean_box(v___y_1422_);
lean_inc_ref(v_inst_1401_);
lean_inc(v_inst_1400_);
lean_inc_ref(v_inst_1399_);
lean_inc_ref(v_inst_1394_);
lean_inc_ref(v_inst_1392_);
lean_inc_ref(v_inst_1391_);
lean_inc(v_toBind_1406_);
lean_inc(v_toPure_1412_);
v___f_1428_ = lean_alloc_closure((void*)(l_Lean_Elab_elabModifiers___redArg___lam__3___boxed), 23, 22);
lean_closure_set(v___f_1428_, 0, v_stx_1403_);
lean_closure_set(v___f_1428_, 1, v___y_1425_);
lean_closure_set(v___f_1428_, 2, v___x_1426_);
lean_closure_set(v___f_1428_, 3, v___x_1427_);
lean_closure_set(v___f_1428_, 4, v_toPure_1412_);
lean_closure_set(v___f_1428_, 5, v___y_1424_);
lean_closure_set(v___f_1428_, 6, v_attrsStx_1416_);
lean_closure_set(v___f_1428_, 7, v___x_1413_);
lean_closure_set(v___f_1428_, 8, v_toBind_1406_);
lean_closure_set(v___f_1428_, 9, v_inst_1391_);
lean_closure_set(v___f_1428_, 10, v_inst_1392_);
lean_closure_set(v___f_1428_, 11, v_inst_1393_);
lean_closure_set(v___f_1428_, 12, v_inst_1394_);
lean_closure_set(v___f_1428_, 13, v_inst_1396_);
lean_closure_set(v___f_1428_, 14, v_inst_1397_);
lean_closure_set(v___f_1428_, 15, v_inst_1398_);
lean_closure_set(v___f_1428_, 16, v_inst_1399_);
lean_closure_set(v___f_1428_, 17, v_inst_1400_);
lean_closure_set(v___f_1428_, 18, v_inst_1401_);
lean_closure_set(v___f_1428_, 19, v_inst_1402_);
lean_closure_set(v___f_1428_, 20, v_inst_1395_);
lean_closure_set(v___f_1428_, 21, v_protectedStx_1420_);
v___x_1429_ = l_Lean_Syntax_getOptional_x3f(v_visibilityStx_1418_);
lean_dec(v_visibilityStx_1418_);
if (!lean_is_scalar(v___x_1429_))
{
lean_object* v_val_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1438_; 
v_val_1431_ = lean_ctor_get(v___x_1429_, 0);
v_isSharedCheck_1438_ = !lean_is_exclusive(v___x_1429_);
if (v_isSharedCheck_1438_ == 0)
{
v___x_1433_ = v___x_1429_;
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_val_1431_);
lean_dec(v___x_1429_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1436_; 
if (v_isShared_1434_ == 0)
{
v___x_1436_ = v___x_1433_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v_val_1431_);
v___x_1436_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
v___y_1408_ = v___f_1428_;
v___y_1409_ = v___x_1436_;
goto v___jp_1407_;
}
}
}
else
{
lean_object* v___x_1430_; 
v___x_1430_ = lean_box(0);
v___y_1408_ = v___f_1428_;
v___y_1409_ = v___x_1430_;
goto v___jp_1407_;
}
}
v___jp_1439_:
{
lean_object* v___x_1443_; 
v___x_1443_ = l_Lean_Syntax_getOptional_x3f(v_docCommentStx_1414_);
lean_dec(v_docCommentStx_1414_);
if (!lean_is_scalar(v___x_1443_))
{
lean_object* v_val_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1452_; 
v_val_1445_ = lean_ctor_get(v___x_1443_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___x_1443_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1447_ = v___x_1443_;
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_val_1445_);
lean_dec(v___x_1443_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_val_1445_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
v___y_1422_ = v___y_1442_;
v___y_1423_ = v___y_1440_;
v___y_1424_ = v___y_1441_;
v___y_1425_ = v___x_1450_;
goto v___jp_1421_;
}
}
}
else
{
lean_object* v___x_1444_; 
v___x_1444_ = lean_box(0);
v___y_1422_ = v___y_1442_;
v___y_1423_ = v___y_1440_;
v___y_1424_ = v___y_1441_;
v___y_1425_ = v___x_1444_;
goto v___jp_1421_;
}
}
v___jp_1453_:
{
lean_object* v___x_1455_; lean_object* v_unsafeStx_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; 
v___x_1455_ = lean_unsigned_to_nat(5u);
v_unsafeStx_1456_ = l_Lean_Syntax_getArg(v_stx_1403_, v___x_1455_);
v___x_1457_ = lean_unsigned_to_nat(6u);
v___x_1458_ = l_Lean_Syntax_getArg(v_stx_1403_, v___x_1457_);
v___x_1459_ = l_Lean_Syntax_isNone(v___x_1458_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; uint8_t v___x_1463_; 
v___x_1460_ = l_Lean_Syntax_getArg(v___x_1458_, v___x_1413_);
lean_dec(v___x_1458_);
v___x_1461_ = l_Lean_Syntax_getKind(v___x_1460_);
v___x_1462_ = ((lean_object*)(l_Lean_Elab_elabModifiers___redArg___closed__0));
v___x_1463_ = lean_name_eq(v___x_1461_, v___x_1462_);
lean_dec(v___x_1461_);
if (v___x_1463_ == 0)
{
uint8_t v___x_1464_; 
v___x_1464_ = 1;
v___y_1440_ = v___y_1454_;
v___y_1441_ = v_unsafeStx_1456_;
v___y_1442_ = v___x_1464_;
goto v___jp_1439_;
}
else
{
uint8_t v___x_1465_; 
v___x_1465_ = 0;
v___y_1440_ = v___y_1454_;
v___y_1441_ = v_unsafeStx_1456_;
v___y_1442_ = v___x_1465_;
goto v___jp_1439_;
}
}
else
{
uint8_t v___x_1466_; 
lean_dec(v___x_1458_);
v___x_1466_ = 2;
v___y_1440_ = v___y_1454_;
v___y_1441_ = v_unsafeStx_1456_;
v___y_1442_ = v___x_1466_;
goto v___jp_1439_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___redArg___boxed(lean_object* v_inst_1477_, lean_object* v_inst_1478_, lean_object* v_inst_1479_, lean_object* v_inst_1480_, lean_object* v_inst_1481_, lean_object* v_inst_1482_, lean_object* v_inst_1483_, lean_object* v_inst_1484_, lean_object* v_inst_1485_, lean_object* v_inst_1486_, lean_object* v_inst_1487_, lean_object* v_inst_1488_, lean_object* v_stx_1489_, lean_object* v_isExample_1490_){
_start:
{
uint8_t v_isExample_boxed_1491_; lean_object* v_res_1492_; 
v_isExample_boxed_1491_ = lean_unbox(v_isExample_1490_);
v_res_1492_ = l_Lean_Elab_elabModifiers___redArg(v_inst_1477_, v_inst_1478_, v_inst_1479_, v_inst_1480_, v_inst_1481_, v_inst_1482_, v_inst_1483_, v_inst_1484_, v_inst_1485_, v_inst_1486_, v_inst_1487_, v_inst_1488_, v_stx_1489_, v_isExample_boxed_1491_);
return v_res_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers(lean_object* v_m_1493_, lean_object* v_inst_1494_, lean_object* v_inst_1495_, lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_inst_1498_, lean_object* v_inst_1499_, lean_object* v_inst_1500_, lean_object* v_inst_1501_, lean_object* v_inst_1502_, lean_object* v_inst_1503_, lean_object* v_inst_1504_, lean_object* v_inst_1505_, lean_object* v_stx_1506_, uint8_t v_isExample_1507_){
_start:
{
lean_object* v___x_1508_; 
v___x_1508_ = l_Lean_Elab_elabModifiers___redArg(v_inst_1494_, v_inst_1495_, v_inst_1496_, v_inst_1497_, v_inst_1498_, v_inst_1499_, v_inst_1500_, v_inst_1501_, v_inst_1502_, v_inst_1503_, v_inst_1504_, v_inst_1505_, v_stx_1506_, v_isExample_1507_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabModifiers___boxed(lean_object* v_m_1509_, lean_object* v_inst_1510_, lean_object* v_inst_1511_, lean_object* v_inst_1512_, lean_object* v_inst_1513_, lean_object* v_inst_1514_, lean_object* v_inst_1515_, lean_object* v_inst_1516_, lean_object* v_inst_1517_, lean_object* v_inst_1518_, lean_object* v_inst_1519_, lean_object* v_inst_1520_, lean_object* v_inst_1521_, lean_object* v_stx_1522_, lean_object* v_isExample_1523_){
_start:
{
uint8_t v_isExample_boxed_1524_; lean_object* v_res_1525_; 
v_isExample_boxed_1524_ = lean_unbox(v_isExample_1523_);
v_res_1525_ = l_Lean_Elab_elabModifiers(v_m_1509_, v_inst_1510_, v_inst_1511_, v_inst_1512_, v_inst_1513_, v_inst_1514_, v_inst_1515_, v_inst_1516_, v_inst_1517_, v_inst_1518_, v_inst_1519_, v_inst_1520_, v_inst_1521_, v_stx_1522_, v_isExample_boxed_1524_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__0(lean_object* v_toPure_1526_, lean_object* v_declName_1527_, lean_object* v_____r_1528_){
_start:
{
lean_object* v___x_1529_; 
v___x_1529_ = lean_apply_2(v_toPure_1526_, lean_box(0), v_declName_1527_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__1(lean_object* v_declName_1530_, lean_object* v_env_1531_){
_start:
{
lean_object* v___x_1532_; 
v___x_1532_ = l_Lean_addProtected(v_env_1531_, v_declName_1530_);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__2(lean_object* v_modifiers_1533_, lean_object* v_toPure_1534_, lean_object* v_declName_1535_, lean_object* v_modifyEnv_1536_, lean_object* v___f_1537_, lean_object* v_toBind_1538_, lean_object* v___f_1539_, lean_object* v_____r_1540_){
_start:
{
uint8_t v_isProtected_1541_; 
v_isProtected_1541_ = lean_ctor_get_uint8(v_modifiers_1533_, sizeof(void*)*3 + 1);
if (v_isProtected_1541_ == 0)
{
lean_object* v___x_1542_; 
lean_dec(v___f_1539_);
lean_dec(v_toBind_1538_);
lean_dec_ref(v___f_1537_);
lean_dec(v_modifyEnv_1536_);
v___x_1542_ = lean_apply_2(v_toPure_1534_, lean_box(0), v_declName_1535_);
return v___x_1542_;
}
else
{
lean_object* v___x_1543_; lean_object* v___x_1544_; 
lean_dec(v_declName_1535_);
lean_dec(v_toPure_1534_);
v___x_1543_ = lean_apply_1(v_modifyEnv_1536_, v___f_1537_);
v___x_1544_ = lean_apply_4(v_toBind_1538_, lean_box(0), lean_box(0), v___x_1543_, v___f_1539_);
return v___x_1544_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__2___boxed(lean_object* v_modifiers_1545_, lean_object* v_toPure_1546_, lean_object* v_declName_1547_, lean_object* v_modifyEnv_1548_, lean_object* v___f_1549_, lean_object* v_toBind_1550_, lean_object* v___f_1551_, lean_object* v_____r_1552_){
_start:
{
lean_object* v_res_1553_; 
v_res_1553_ = l_Lean_Elab_applyVisibility___redArg___lam__2(v_modifiers_1545_, v_toPure_1546_, v_declName_1547_, v_modifyEnv_1548_, v___f_1549_, v_toBind_1550_, v___f_1551_, v_____r_1552_);
lean_dec_ref(v_modifiers_1545_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__3(lean_object* v_toPure_1554_, lean_object* v_modifiers_1555_, lean_object* v_modifyEnv_1556_, lean_object* v_toBind_1557_, lean_object* v_inst_1558_, lean_object* v_inst_1559_, lean_object* v_inst_1560_, lean_object* v_inst_1561_, lean_object* v_inst_1562_, lean_object* v_____r_1563_, lean_object* v_declName_1564_){
_start:
{
lean_object* v___f_1565_; lean_object* v___f_1566_; lean_object* v___f_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
lean_inc_n(v_declName_1564_, 3);
lean_inc(v_toPure_1554_);
v___f_1565_ = lean_alloc_closure((void*)(l_Lean_Elab_applyVisibility___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1565_, 0, v_toPure_1554_);
lean_closure_set(v___f_1565_, 1, v_declName_1564_);
v___f_1566_ = lean_alloc_closure((void*)(l_Lean_Elab_applyVisibility___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1566_, 0, v_declName_1564_);
lean_inc(v_toBind_1557_);
v___f_1567_ = lean_alloc_closure((void*)(l_Lean_Elab_applyVisibility___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_1567_, 0, v_modifiers_1555_);
lean_closure_set(v___f_1567_, 1, v_toPure_1554_);
lean_closure_set(v___f_1567_, 2, v_declName_1564_);
lean_closure_set(v___f_1567_, 3, v_modifyEnv_1556_);
lean_closure_set(v___f_1567_, 4, v___f_1566_);
lean_closure_set(v___f_1567_, 5, v_toBind_1557_);
lean_closure_set(v___f_1567_, 6, v___f_1565_);
v___x_1568_ = l_Lean_Elab_checkNotAlreadyDeclared___redArg(v_inst_1558_, v_inst_1559_, v_inst_1560_, v_inst_1561_, v_inst_1562_, v_declName_1564_);
v___x_1569_ = lean_apply_4(v_toBind_1557_, lean_box(0), lean_box(0), v___x_1568_, v___f_1567_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__4(lean_object* v_declName_1570_, lean_object* v___f_1571_, lean_object* v_____do__lift_1572_){
_start:
{
lean_object* v_declName_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v_declName_1573_ = l_Lean_mkPrivateName(v_____do__lift_1572_, v_declName_1570_);
v___x_1574_ = lean_box(0);
v___x_1575_ = lean_apply_2(v___f_1571_, v___x_1574_, v_declName_1573_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__4___boxed(lean_object* v_declName_1576_, lean_object* v___f_1577_, lean_object* v_____do__lift_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l_Lean_Elab_applyVisibility___redArg___lam__4(v_declName_1576_, v___f_1577_, v_____do__lift_1578_);
lean_dec_ref(v_____do__lift_1578_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__5(lean_object* v_modifiers_1580_, lean_object* v_toBind_1581_, lean_object* v_getEnv_1582_, lean_object* v___f_1583_, lean_object* v___f_1584_, lean_object* v_declName_1585_, lean_object* v_____do__lift_1586_){
_start:
{
uint8_t v_visibility_1587_; uint8_t v___x_1588_; 
v_visibility_1587_ = lean_ctor_get_uint8(v_modifiers_1580_, sizeof(void*)*3);
v___x_1588_ = l_Lean_Elab_Visibility_isInferredPublic(v_____do__lift_1586_, v_visibility_1587_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; 
lean_dec(v_declName_1585_);
lean_dec(v___f_1584_);
v___x_1589_ = lean_apply_4(v_toBind_1581_, lean_box(0), lean_box(0), v_getEnv_1582_, v___f_1583_);
return v___x_1589_;
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
lean_dec(v___f_1583_);
lean_dec(v_getEnv_1582_);
lean_dec(v_toBind_1581_);
v___x_1590_ = lean_box(0);
v___x_1591_ = lean_apply_2(v___f_1584_, v___x_1590_, v_declName_1585_);
return v___x_1591_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg___lam__5___boxed(lean_object* v_modifiers_1592_, lean_object* v_toBind_1593_, lean_object* v_getEnv_1594_, lean_object* v___f_1595_, lean_object* v___f_1596_, lean_object* v_declName_1597_, lean_object* v_____do__lift_1598_){
_start:
{
lean_object* v_res_1599_; 
v_res_1599_ = l_Lean_Elab_applyVisibility___redArg___lam__5(v_modifiers_1592_, v_toBind_1593_, v_getEnv_1594_, v___f_1595_, v___f_1596_, v_declName_1597_, v_____do__lift_1598_);
lean_dec_ref(v_____do__lift_1598_);
lean_dec_ref(v_modifiers_1592_);
return v_res_1599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___redArg(lean_object* v_inst_1600_, lean_object* v_inst_1601_, lean_object* v_inst_1602_, lean_object* v_inst_1603_, lean_object* v_inst_1604_, lean_object* v_modifiers_1605_, lean_object* v_declName_1606_){
_start:
{
lean_object* v_toApplicative_1607_; lean_object* v_toBind_1608_; lean_object* v_getEnv_1609_; lean_object* v_modifyEnv_1610_; lean_object* v_toPure_1611_; lean_object* v___f_1612_; lean_object* v___f_1613_; lean_object* v___f_1614_; lean_object* v___x_1615_; 
v_toApplicative_1607_ = lean_ctor_get(v_inst_1600_, 0);
v_toBind_1608_ = lean_ctor_get(v_inst_1600_, 1);
lean_inc_n(v_toBind_1608_, 3);
v_getEnv_1609_ = lean_ctor_get(v_inst_1601_, 0);
lean_inc_n(v_getEnv_1609_, 2);
v_modifyEnv_1610_ = lean_ctor_get(v_inst_1601_, 1);
lean_inc(v_modifyEnv_1610_);
v_toPure_1611_ = lean_ctor_get(v_toApplicative_1607_, 1);
lean_inc(v_toPure_1611_);
lean_inc_ref(v_modifiers_1605_);
v___f_1612_ = lean_alloc_closure((void*)(l_Lean_Elab_applyVisibility___redArg___lam__3), 11, 9);
lean_closure_set(v___f_1612_, 0, v_toPure_1611_);
lean_closure_set(v___f_1612_, 1, v_modifiers_1605_);
lean_closure_set(v___f_1612_, 2, v_modifyEnv_1610_);
lean_closure_set(v___f_1612_, 3, v_toBind_1608_);
lean_closure_set(v___f_1612_, 4, v_inst_1600_);
lean_closure_set(v___f_1612_, 5, v_inst_1601_);
lean_closure_set(v___f_1612_, 6, v_inst_1602_);
lean_closure_set(v___f_1612_, 7, v_inst_1603_);
lean_closure_set(v___f_1612_, 8, v_inst_1604_);
lean_inc_ref(v___f_1612_);
lean_inc(v_declName_1606_);
v___f_1613_ = lean_alloc_closure((void*)(l_Lean_Elab_applyVisibility___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_1613_, 0, v_declName_1606_);
lean_closure_set(v___f_1613_, 1, v___f_1612_);
v___f_1614_ = lean_alloc_closure((void*)(l_Lean_Elab_applyVisibility___redArg___lam__5___boxed), 7, 6);
lean_closure_set(v___f_1614_, 0, v_modifiers_1605_);
lean_closure_set(v___f_1614_, 1, v_toBind_1608_);
lean_closure_set(v___f_1614_, 2, v_getEnv_1609_);
lean_closure_set(v___f_1614_, 3, v___f_1613_);
lean_closure_set(v___f_1614_, 4, v___f_1612_);
lean_closure_set(v___f_1614_, 5, v_declName_1606_);
v___x_1615_ = lean_apply_4(v_toBind_1608_, lean_box(0), lean_box(0), v_getEnv_1609_, v___f_1614_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility(lean_object* v_m_1616_, lean_object* v_inst_1617_, lean_object* v_inst_1618_, lean_object* v_inst_1619_, lean_object* v_inst_1620_, lean_object* v_inst_1621_, lean_object* v_modifiers_1622_, lean_object* v_declName_1623_){
_start:
{
lean_object* v___x_1624_; 
v___x_1624_ = l_Lean_Elab_applyVisibility___redArg(v_inst_1617_, v_inst_1618_, v_inst_1619_, v_inst_1620_, v_inst_1621_, v_modifiers_1622_, v_declName_1623_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__0(lean_object* v_toPure_1625_, lean_object* v_____s_1626_){
_start:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = lean_box(0);
v___x_1628_ = lean_apply_2(v_toPure_1625_, lean_box(0), v___x_1627_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__1(lean_object* v___x_1629_, lean_object* v_toPure_1630_, lean_object* v_r_1631_){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1632_, 0, v___x_1629_);
v___x_1633_ = lean_apply_2(v_toPure_1630_, lean_box(0), v___x_1632_);
return v___x_1633_;
}
}
static lean_object* _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; 
v___x_1635_ = ((lean_object*)(l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__0));
v___x_1636_ = l_Lean_stringToMessageData(v___x_1635_);
return v___x_1636_;
}
}
static lean_object* _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3(void){
_start:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; 
v___x_1638_ = ((lean_object*)(l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__2));
v___x_1639_ = l_Lean_stringToMessageData(v___x_1638_);
return v___x_1639_;
}
}
static lean_object* _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5(void){
_start:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1641_ = ((lean_object*)(l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__4));
v___x_1642_ = l_Lean_stringToMessageData(v___x_1641_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2(lean_object* v_pre_1643_, lean_object* v_declName_1644_, lean_object* v___x_1645_, lean_object* v_toPure_1646_, lean_object* v_inst_1647_, lean_object* v_inst_1648_, lean_object* v_toBind_1649_, lean_object* v___f_1650_, lean_object* v_a_1651_, lean_object* v_x_1652_, lean_object* v___y_1653_){
_start:
{
lean_object* v___x_1654_; uint8_t v___x_1655_; 
lean_inc(v_a_1651_);
lean_inc(v_pre_1643_);
v___x_1654_ = l_Lean_Name_append(v_pre_1643_, v_a_1651_);
v___x_1655_ = lean_name_eq(v___x_1654_, v_declName_1644_);
lean_dec(v___x_1654_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___x_1657_; 
lean_dec(v_a_1651_);
lean_dec(v___f_1650_);
lean_dec(v_toBind_1649_);
lean_dec_ref(v_inst_1648_);
lean_dec_ref(v_inst_1647_);
lean_dec(v_declName_1644_);
lean_dec(v_pre_1643_);
v___x_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1645_);
v___x_1657_ = lean_apply_2(v_toPure_1646_, lean_box(0), v___x_1656_);
return v___x_1657_;
}
else
{
lean_object* v___x_1658_; uint8_t v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; 
lean_dec(v_toPure_1646_);
v___x_1658_ = lean_obj_once(&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1, &l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1_once, _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1);
v___x_1659_ = 0;
v___x_1660_ = l_Lean_MessageData_ofConstName(v_declName_1644_, v___x_1659_);
v___x_1661_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1658_);
lean_ctor_set(v___x_1661_, 1, v___x_1660_);
v___x_1662_ = lean_obj_once(&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3, &l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3_once, _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3);
v___x_1663_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1661_);
lean_ctor_set(v___x_1663_, 1, v___x_1662_);
v___x_1664_ = l_Lean_MessageData_ofName(v_pre_1643_);
v___x_1665_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1663_);
lean_ctor_set(v___x_1665_, 1, v___x_1664_);
v___x_1666_ = lean_obj_once(&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5, &l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5_once, _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5);
v___x_1667_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1665_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = l_Lean_MessageData_ofName(v_a_1651_);
v___x_1669_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1667_);
lean_ctor_set(v___x_1669_, 1, v___x_1668_);
v___x_1670_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_1671_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1669_);
lean_ctor_set(v___x_1671_, 1, v___x_1670_);
v___x_1672_ = l_Lean_throwError___redArg(v_inst_1647_, v_inst_1648_, v___x_1671_);
v___x_1673_ = lean_apply_4(v_toBind_1649_, lean_box(0), lean_box(0), v___x_1672_, v___f_1650_);
return v___x_1673_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__3(lean_object* v_pre_1674_, uint8_t v___x_1675_, lean_object* v_toPure_1676_, lean_object* v_declName_1677_, lean_object* v_inst_1678_, lean_object* v_inst_1679_, lean_object* v_toBind_1680_, lean_object* v___f_1681_, lean_object* v_____do__lift_1682_){
_start:
{
lean_object* v_fieldNames_1683_; lean_object* v___x_1684_; lean_object* v___f_1685_; lean_object* v___f_1686_; size_t v_sz_1687_; size_t v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
lean_inc(v_pre_1674_);
v_fieldNames_1683_ = l_Lean_getStructureFieldsFlattened(v_____do__lift_1682_, v_pre_1674_, v___x_1675_);
v___x_1684_ = lean_box(0);
lean_inc(v_toPure_1676_);
v___f_1685_ = lean_alloc_closure((void*)(l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1685_, 0, v___x_1684_);
lean_closure_set(v___f_1685_, 1, v_toPure_1676_);
lean_inc(v_toBind_1680_);
lean_inc_ref(v_inst_1678_);
v___f_1686_ = lean_alloc_closure((void*)(l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2), 11, 8);
lean_closure_set(v___f_1686_, 0, v_pre_1674_);
lean_closure_set(v___f_1686_, 1, v_declName_1677_);
lean_closure_set(v___f_1686_, 2, v___x_1684_);
lean_closure_set(v___f_1686_, 3, v_toPure_1676_);
lean_closure_set(v___f_1686_, 4, v_inst_1678_);
lean_closure_set(v___f_1686_, 5, v_inst_1679_);
lean_closure_set(v___f_1686_, 6, v_toBind_1680_);
lean_closure_set(v___f_1686_, 7, v___f_1685_);
v_sz_1687_ = lean_array_size(v_fieldNames_1683_);
v___x_1688_ = ((size_t)0ULL);
v___x_1689_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1678_, v_fieldNames_1683_, v___f_1686_, v_sz_1687_, v___x_1688_, v___x_1684_);
v___x_1690_ = lean_apply_4(v_toBind_1680_, lean_box(0), lean_box(0), v___x_1689_, v___f_1681_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__3___boxed(lean_object* v_pre_1691_, lean_object* v___x_1692_, lean_object* v_toPure_1693_, lean_object* v_declName_1694_, lean_object* v_inst_1695_, lean_object* v_inst_1696_, lean_object* v_toBind_1697_, lean_object* v___f_1698_, lean_object* v_____do__lift_1699_){
_start:
{
uint8_t v___x_468__boxed_1700_; lean_object* v_res_1701_; 
v___x_468__boxed_1700_ = lean_unbox(v___x_1692_);
v_res_1701_ = l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__3(v_pre_1691_, v___x_468__boxed_1700_, v_toPure_1693_, v_declName_1694_, v_inst_1695_, v_inst_1696_, v_toBind_1697_, v___f_1698_, v_____do__lift_1699_);
lean_dec_ref(v_____do__lift_1699_);
return v_res_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__4(lean_object* v_pre_1702_, lean_object* v_toPure_1703_, lean_object* v_declName_1704_, lean_object* v_inst_1705_, lean_object* v_inst_1706_, lean_object* v_toBind_1707_, lean_object* v___f_1708_, lean_object* v_getEnv_1709_, lean_object* v_____do__lift_1710_){
_start:
{
uint8_t v___x_1711_; 
lean_inc(v_pre_1702_);
v___x_1711_ = l_Lean_isStructure(v_____do__lift_1710_, v_pre_1702_);
if (v___x_1711_ == 0)
{
lean_object* v___x_1712_; lean_object* v___x_1713_; 
lean_dec(v_getEnv_1709_);
lean_dec(v___f_1708_);
lean_dec(v_toBind_1707_);
lean_dec_ref(v_inst_1706_);
lean_dec_ref(v_inst_1705_);
lean_dec(v_declName_1704_);
lean_dec(v_pre_1702_);
v___x_1712_ = lean_box(0);
v___x_1713_ = lean_apply_2(v_toPure_1703_, lean_box(0), v___x_1712_);
return v___x_1713_;
}
else
{
lean_object* v___x_1714_; lean_object* v___f_1715_; lean_object* v___x_1716_; 
v___x_1714_ = lean_box(v___x_1711_);
lean_inc(v_toBind_1707_);
v___f_1715_ = lean_alloc_closure((void*)(l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_1715_, 0, v_pre_1702_);
lean_closure_set(v___f_1715_, 1, v___x_1714_);
lean_closure_set(v___f_1715_, 2, v_toPure_1703_);
lean_closure_set(v___f_1715_, 3, v_declName_1704_);
lean_closure_set(v___f_1715_, 4, v_inst_1705_);
lean_closure_set(v___f_1715_, 5, v_inst_1706_);
lean_closure_set(v___f_1715_, 6, v_toBind_1707_);
lean_closure_set(v___f_1715_, 7, v___f_1708_);
v___x_1716_ = lean_apply_4(v_toBind_1707_, lean_box(0), lean_box(0), v_getEnv_1709_, v___f_1715_);
return v___x_1716_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__4___boxed(lean_object* v_pre_1717_, lean_object* v_toPure_1718_, lean_object* v_declName_1719_, lean_object* v_inst_1720_, lean_object* v_inst_1721_, lean_object* v_toBind_1722_, lean_object* v___f_1723_, lean_object* v_getEnv_1724_, lean_object* v_____do__lift_1725_){
_start:
{
lean_object* v_res_1726_; 
v_res_1726_ = l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__4(v_pre_1717_, v_toPure_1718_, v_declName_1719_, v_inst_1720_, v_inst_1721_, v_toBind_1722_, v___f_1723_, v_getEnv_1724_, v_____do__lift_1725_);
lean_dec_ref(v_____do__lift_1725_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___redArg(lean_object* v_inst_1727_, lean_object* v_inst_1728_, lean_object* v_inst_1729_, lean_object* v_declName_1730_){
_start:
{
if (lean_obj_tag(v_declName_1730_) == 1)
{
lean_object* v_toApplicative_1731_; lean_object* v_toBind_1732_; lean_object* v_toPure_1733_; lean_object* v_pre_1734_; lean_object* v_getEnv_1735_; lean_object* v___f_1736_; lean_object* v___f_1737_; lean_object* v___x_1738_; 
v_toApplicative_1731_ = lean_ctor_get(v_inst_1727_, 0);
v_toBind_1732_ = lean_ctor_get(v_inst_1727_, 1);
lean_inc_n(v_toBind_1732_, 2);
v_toPure_1733_ = lean_ctor_get(v_toApplicative_1731_, 1);
lean_inc_n(v_toPure_1733_, 2);
v_pre_1734_ = lean_ctor_get(v_declName_1730_, 0);
lean_inc(v_pre_1734_);
v_getEnv_1735_ = lean_ctor_get(v_inst_1728_, 0);
lean_inc_n(v_getEnv_1735_, 2);
lean_dec_ref(v_inst_1728_);
v___f_1736_ = lean_alloc_closure((void*)(l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1736_, 0, v_toPure_1733_);
v___f_1737_ = lean_alloc_closure((void*)(l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_1737_, 0, v_pre_1734_);
lean_closure_set(v___f_1737_, 1, v_toPure_1733_);
lean_closure_set(v___f_1737_, 2, v_declName_1730_);
lean_closure_set(v___f_1737_, 3, v_inst_1727_);
lean_closure_set(v___f_1737_, 4, v_inst_1729_);
lean_closure_set(v___f_1737_, 5, v_toBind_1732_);
lean_closure_set(v___f_1737_, 6, v___f_1736_);
lean_closure_set(v___f_1737_, 7, v_getEnv_1735_);
v___x_1738_ = lean_apply_4(v_toBind_1732_, lean_box(0), lean_box(0), v_getEnv_1735_, v___f_1737_);
return v___x_1738_;
}
else
{
lean_object* v_toApplicative_1739_; lean_object* v_toPure_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v_toApplicative_1739_ = lean_ctor_get(v_inst_1727_, 0);
lean_inc_ref(v_toApplicative_1739_);
lean_dec(v_declName_1730_);
lean_dec_ref(v_inst_1729_);
lean_dec_ref(v_inst_1728_);
lean_dec_ref(v_inst_1727_);
v_toPure_1740_ = lean_ctor_get(v_toApplicative_1739_, 1);
lean_inc(v_toPure_1740_);
lean_dec_ref(v_toApplicative_1739_);
v___x_1741_ = lean_box(0);
v___x_1742_ = lean_apply_2(v_toPure_1740_, lean_box(0), v___x_1741_);
return v___x_1742_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField(lean_object* v_m_1743_, lean_object* v_inst_1744_, lean_object* v_inst_1745_, lean_object* v_inst_1746_, lean_object* v_declName_1747_){
_start:
{
lean_object* v___x_1748_; 
v___x_1748_ = l_Lean_Elab_checkIfShadowingStructureField___redArg(v_inst_1744_, v_inst_1745_, v_inst_1746_, v_declName_1747_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__0(lean_object* v_declName_1749_, lean_object* v_shortName_1750_, lean_object* v_toPure_1751_, lean_object* v_____r_1752_){
_start:
{
lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1753_, 0, v_declName_1749_);
lean_ctor_set(v___x_1753_, 1, v_shortName_1750_);
v___x_1754_ = lean_apply_2(v_toPure_1751_, lean_box(0), v___x_1753_);
return v___x_1754_;
}
}
static lean_object* _init_l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1756_ = ((lean_object*)(l_Lean_Elab_mkDeclName___redArg___lam__2___closed__0));
v___x_1757_ = l_Lean_stringToMessageData(v___x_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__2(lean_object* v_modifiers_1758_, lean_object* v_shortName_1759_, lean_object* v_toPure_1760_, lean_object* v_currNamespace_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_toBind_1764_, lean_object* v_declName_1765_){
_start:
{
uint8_t v_isProtected_1766_; 
v_isProtected_1766_ = lean_ctor_get_uint8(v_modifiers_1758_, sizeof(void*)*3 + 1);
if (v_isProtected_1766_ == 0)
{
lean_object* v___x_1767_; lean_object* v___x_1768_; 
lean_dec(v_toBind_1764_);
lean_dec_ref(v_inst_1763_);
lean_dec_ref(v_inst_1762_);
lean_dec(v_currNamespace_1761_);
v___x_1767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1767_, 0, v_declName_1765_);
lean_ctor_set(v___x_1767_, 1, v_shortName_1759_);
v___x_1768_ = lean_apply_2(v_toPure_1760_, lean_box(0), v___x_1767_);
return v___x_1768_;
}
else
{
if (lean_obj_tag(v_currNamespace_1761_) == 1)
{
lean_object* v_str_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
lean_dec(v_toBind_1764_);
lean_dec_ref(v_inst_1763_);
lean_dec_ref(v_inst_1762_);
v_str_1769_ = lean_ctor_get(v_currNamespace_1761_, 1);
lean_inc_ref(v_str_1769_);
lean_dec_ref_known(v_currNamespace_1761_, 2);
v___x_1770_ = lean_box(0);
v___x_1771_ = l_Lean_Name_str___override(v___x_1770_, v_str_1769_);
v___x_1772_ = l_Lean_Name_append(v___x_1771_, v_shortName_1759_);
v___x_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1773_, 0, v_declName_1765_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
v___x_1774_ = lean_apply_2(v_toPure_1760_, lean_box(0), v___x_1773_);
return v___x_1774_;
}
else
{
lean_object* v___f_1775_; uint8_t v___x_1776_; 
lean_dec(v_currNamespace_1761_);
lean_inc(v_toPure_1760_);
lean_inc(v_shortName_1759_);
lean_inc(v_declName_1765_);
v___f_1775_ = lean_alloc_closure((void*)(l_Lean_Elab_mkDeclName___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1775_, 0, v_declName_1765_);
lean_closure_set(v___f_1775_, 1, v_shortName_1759_);
lean_closure_set(v___f_1775_, 2, v_toPure_1760_);
v___x_1776_ = l_Lean_Name_isAtomic(v_shortName_1759_);
if (v___x_1776_ == 0)
{
lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_dec_ref(v___f_1775_);
lean_dec(v_toBind_1764_);
lean_dec_ref(v_inst_1763_);
lean_dec_ref(v_inst_1762_);
v___x_1777_ = lean_box(0);
v___x_1778_ = l_Lean_Elab_mkDeclName___redArg___lam__0(v_declName_1765_, v_shortName_1759_, v_toPure_1760_, v___x_1777_);
return v___x_1778_;
}
else
{
lean_object* v___f_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
lean_dec(v_declName_1765_);
lean_dec(v_toPure_1760_);
lean_dec(v_shortName_1759_);
v___f_1779_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1779_, 0, v___f_1775_);
v___x_1780_ = lean_obj_once(&l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1, &l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1_once, _init_l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1);
v___x_1781_ = l_Lean_throwError___redArg(v_inst_1762_, v_inst_1763_, v___x_1780_);
v___x_1782_ = lean_apply_4(v_toBind_1764_, lean_box(0), lean_box(0), v___x_1781_, v___f_1779_);
return v___x_1782_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__2___boxed(lean_object* v_modifiers_1783_, lean_object* v_shortName_1784_, lean_object* v_toPure_1785_, lean_object* v_currNamespace_1786_, lean_object* v_inst_1787_, lean_object* v_inst_1788_, lean_object* v_toBind_1789_, lean_object* v_declName_1790_){
_start:
{
lean_object* v_res_1791_; 
v_res_1791_ = l_Lean_Elab_mkDeclName___redArg___lam__2(v_modifiers_1783_, v_shortName_1784_, v_toPure_1785_, v_currNamespace_1786_, v_inst_1787_, v_inst_1788_, v_toBind_1789_, v_declName_1790_);
lean_dec_ref(v_modifiers_1783_);
return v_res_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__1(lean_object* v_inst_1792_, lean_object* v_inst_1793_, lean_object* v_inst_1794_, lean_object* v_inst_1795_, lean_object* v_inst_1796_, lean_object* v_modifiers_1797_, lean_object* v___y_1798_, lean_object* v_toBind_1799_, lean_object* v___f_1800_, lean_object* v_____r_1801_){
_start:
{
lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1802_ = l_Lean_Elab_applyVisibility___redArg(v_inst_1792_, v_inst_1793_, v_inst_1794_, v_inst_1795_, v_inst_1796_, v_modifiers_1797_, v___y_1798_);
v___x_1803_ = lean_apply_4(v_toBind_1799_, lean_box(0), lean_box(0), v___x_1802_, v___f_1800_);
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__3(lean_object* v_modifiers_1804_, lean_object* v_toPure_1805_, lean_object* v_inst_1806_, lean_object* v_inst_1807_, lean_object* v_toBind_1808_, lean_object* v_inst_1809_, lean_object* v_inst_1810_, lean_object* v_inst_1811_, lean_object* v___y_1812_, lean_object* v_____r_1813_, lean_object* v_shortName_1814_, lean_object* v_currNamespace_1815_){
_start:
{
lean_object* v___f_1816_; lean_object* v___f_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; 
lean_inc_n(v_toBind_1808_, 2);
lean_inc_ref_n(v_inst_1807_, 2);
lean_inc_ref_n(v_inst_1806_, 2);
lean_inc_ref(v_modifiers_1804_);
v___f_1816_ = lean_alloc_closure((void*)(l_Lean_Elab_mkDeclName___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_1816_, 0, v_modifiers_1804_);
lean_closure_set(v___f_1816_, 1, v_shortName_1814_);
lean_closure_set(v___f_1816_, 2, v_toPure_1805_);
lean_closure_set(v___f_1816_, 3, v_currNamespace_1815_);
lean_closure_set(v___f_1816_, 4, v_inst_1806_);
lean_closure_set(v___f_1816_, 5, v_inst_1807_);
lean_closure_set(v___f_1816_, 6, v_toBind_1808_);
lean_inc(v___y_1812_);
lean_inc_ref(v_inst_1809_);
v___f_1817_ = lean_alloc_closure((void*)(l_Lean_Elab_mkDeclName___redArg___lam__1), 10, 9);
lean_closure_set(v___f_1817_, 0, v_inst_1806_);
lean_closure_set(v___f_1817_, 1, v_inst_1809_);
lean_closure_set(v___f_1817_, 2, v_inst_1807_);
lean_closure_set(v___f_1817_, 3, v_inst_1810_);
lean_closure_set(v___f_1817_, 4, v_inst_1811_);
lean_closure_set(v___f_1817_, 5, v_modifiers_1804_);
lean_closure_set(v___f_1817_, 6, v___y_1812_);
lean_closure_set(v___f_1817_, 7, v_toBind_1808_);
lean_closure_set(v___f_1817_, 8, v___f_1816_);
v___x_1818_ = l_Lean_Elab_checkIfShadowingStructureField___redArg(v_inst_1806_, v_inst_1809_, v_inst_1807_, v___y_1812_);
v___x_1819_ = lean_apply_4(v_toBind_1808_, lean_box(0), lean_box(0), v___x_1818_, v___f_1817_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__4(lean_object* v___f_1820_, lean_object* v_shortName_1821_, lean_object* v_currNamespace_1822_, lean_object* v_____r_1823_){
_start:
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_apply_3(v___f_1820_, v_____r_1823_, v_shortName_1821_, v_currNamespace_1822_);
return v___x_1824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__5(lean_object* v_modifiers_1825_, lean_object* v_toPure_1826_, lean_object* v_inst_1827_, lean_object* v_inst_1828_, lean_object* v_toBind_1829_, lean_object* v_inst_1830_, lean_object* v_inst_1831_, lean_object* v_inst_1832_, uint8_t v_isRootName_1833_, lean_object* v_shortName_1834_, lean_object* v_currNamespace_1835_, lean_object* v_name_1836_, lean_object* v___x_1837_, lean_object* v_imported_1838_, lean_object* v_ctx_1839_, lean_object* v_scopes_1840_, lean_object* v_____r_1841_){
_start:
{
lean_object* v___y_1843_; 
if (v_isRootName_1833_ == 0)
{
lean_object* v___x_1862_; 
lean_dec(v_scopes_1840_);
lean_dec(v_ctx_1839_);
lean_dec(v_imported_1838_);
lean_inc(v_shortName_1834_);
lean_inc(v_currNamespace_1835_);
v___x_1862_ = l_Lean_Name_append(v_currNamespace_1835_, v_shortName_1834_);
v___y_1843_ = v___x_1862_;
goto v___jp_1842_;
}
else
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1863_ = lean_box(0);
lean_inc(v_name_1836_);
v___x_1864_ = l_Lean_Name_replacePrefix(v_name_1836_, v___x_1837_, v___x_1863_);
v___x_1865_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1864_);
lean_ctor_set(v___x_1865_, 1, v_imported_1838_);
lean_ctor_set(v___x_1865_, 2, v_ctx_1839_);
lean_ctor_set(v___x_1865_, 3, v_scopes_1840_);
v___x_1866_ = l_Lean_MacroScopesView_review(v___x_1865_);
v___y_1843_ = v___x_1866_;
goto v___jp_1842_;
}
v___jp_1842_:
{
lean_object* v___f_1844_; 
lean_inc(v___y_1843_);
lean_inc_ref(v_inst_1832_);
lean_inc(v_inst_1831_);
lean_inc_ref(v_inst_1830_);
lean_inc(v_toBind_1829_);
lean_inc_ref(v_inst_1828_);
lean_inc_ref(v_inst_1827_);
lean_inc(v_toPure_1826_);
lean_inc_ref(v_modifiers_1825_);
v___f_1844_ = lean_alloc_closure((void*)(l_Lean_Elab_mkDeclName___redArg___lam__3), 12, 9);
lean_closure_set(v___f_1844_, 0, v_modifiers_1825_);
lean_closure_set(v___f_1844_, 1, v_toPure_1826_);
lean_closure_set(v___f_1844_, 2, v_inst_1827_);
lean_closure_set(v___f_1844_, 3, v_inst_1828_);
lean_closure_set(v___f_1844_, 4, v_toBind_1829_);
lean_closure_set(v___f_1844_, 5, v_inst_1830_);
lean_closure_set(v___f_1844_, 6, v_inst_1831_);
lean_closure_set(v___f_1844_, 7, v_inst_1832_);
lean_closure_set(v___f_1844_, 8, v___y_1843_);
if (v_isRootName_1833_ == 0)
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
lean_dec_ref(v___f_1844_);
lean_dec(v_name_1836_);
v___x_1845_ = lean_box(0);
v___x_1846_ = l_Lean_Elab_mkDeclName___redArg___lam__3(v_modifiers_1825_, v_toPure_1826_, v_inst_1827_, v_inst_1828_, v_toBind_1829_, v_inst_1830_, v_inst_1831_, v_inst_1832_, v___y_1843_, v___x_1845_, v_shortName_1834_, v_currNamespace_1835_);
return v___x_1846_;
}
else
{
if (lean_obj_tag(v_name_1836_) == 1)
{
lean_object* v_pre_1847_; lean_object* v_str_1848_; lean_object* v___x_1849_; lean_object* v_shortName_1850_; lean_object* v_currNamespace_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; 
lean_dec_ref(v___f_1844_);
lean_dec(v_currNamespace_1835_);
lean_dec(v_shortName_1834_);
v_pre_1847_ = lean_ctor_get(v_name_1836_, 0);
lean_inc(v_pre_1847_);
v_str_1848_ = lean_ctor_get(v_name_1836_, 1);
lean_inc_ref(v_str_1848_);
lean_dec_ref_known(v_name_1836_, 2);
v___x_1849_ = lean_box(0);
v_shortName_1850_ = l_Lean_Name_str___override(v___x_1849_, v_str_1848_);
v_currNamespace_1851_ = l_Lean_Name_replacePrefix(v_pre_1847_, v___x_1837_, v___x_1849_);
v___x_1852_ = lean_box(0);
v___x_1853_ = l_Lean_Elab_mkDeclName___redArg___lam__3(v_modifiers_1825_, v_toPure_1826_, v_inst_1827_, v_inst_1828_, v_toBind_1829_, v_inst_1830_, v_inst_1831_, v_inst_1832_, v___y_1843_, v___x_1852_, v_shortName_1850_, v_currNamespace_1851_);
return v___x_1853_;
}
else
{
lean_object* v___f_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
lean_dec(v___y_1843_);
lean_dec_ref(v_inst_1832_);
lean_dec(v_inst_1831_);
lean_dec_ref(v_inst_1830_);
lean_dec(v_toPure_1826_);
lean_dec_ref(v_modifiers_1825_);
v___f_1854_ = lean_alloc_closure((void*)(l_Lean_Elab_mkDeclName___redArg___lam__4), 4, 3);
lean_closure_set(v___f_1854_, 0, v___f_1844_);
lean_closure_set(v___f_1854_, 1, v_shortName_1834_);
lean_closure_set(v___f_1854_, 2, v_currNamespace_1835_);
v___x_1855_ = lean_obj_once(&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1, &l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1_once, _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1);
v___x_1856_ = l_Lean_MessageData_ofName(v_name_1836_);
v___x_1857_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1855_);
lean_ctor_set(v___x_1857_, 1, v___x_1856_);
v___x_1858_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_1859_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1857_);
lean_ctor_set(v___x_1859_, 1, v___x_1858_);
v___x_1860_ = l_Lean_throwError___redArg(v_inst_1827_, v_inst_1828_, v___x_1859_);
v___x_1861_ = lean_apply_4(v_toBind_1829_, lean_box(0), lean_box(0), v___x_1860_, v___f_1854_);
return v___x_1861_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg___lam__5___boxed(lean_object** _args){
lean_object* v_modifiers_1867_ = _args[0];
lean_object* v_toPure_1868_ = _args[1];
lean_object* v_inst_1869_ = _args[2];
lean_object* v_inst_1870_ = _args[3];
lean_object* v_toBind_1871_ = _args[4];
lean_object* v_inst_1872_ = _args[5];
lean_object* v_inst_1873_ = _args[6];
lean_object* v_inst_1874_ = _args[7];
lean_object* v_isRootName_1875_ = _args[8];
lean_object* v_shortName_1876_ = _args[9];
lean_object* v_currNamespace_1877_ = _args[10];
lean_object* v_name_1878_ = _args[11];
lean_object* v___x_1879_ = _args[12];
lean_object* v_imported_1880_ = _args[13];
lean_object* v_ctx_1881_ = _args[14];
lean_object* v_scopes_1882_ = _args[15];
lean_object* v_____r_1883_ = _args[16];
_start:
{
uint8_t v_isRootName_boxed_1884_; lean_object* v_res_1885_; 
v_isRootName_boxed_1884_ = lean_unbox(v_isRootName_1875_);
v_res_1885_ = l_Lean_Elab_mkDeclName___redArg___lam__5(v_modifiers_1867_, v_toPure_1868_, v_inst_1869_, v_inst_1870_, v_toBind_1871_, v_inst_1872_, v_inst_1873_, v_inst_1874_, v_isRootName_boxed_1884_, v_shortName_1876_, v_currNamespace_1877_, v_name_1878_, v___x_1879_, v_imported_1880_, v_ctx_1881_, v_scopes_1882_, v_____r_1883_);
lean_dec(v___x_1879_);
return v_res_1885_;
}
}
static lean_object* _init_l_Lean_Elab_mkDeclName___redArg___closed__3(void){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1890_ = ((lean_object*)(l_Lean_Elab_mkDeclName___redArg___closed__2));
v___x_1891_ = l_Lean_stringToMessageData(v___x_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___redArg(lean_object* v_inst_1892_, lean_object* v_inst_1893_, lean_object* v_inst_1894_, lean_object* v_inst_1895_, lean_object* v_inst_1896_, lean_object* v_currNamespace_1897_, lean_object* v_modifiers_1898_, lean_object* v_shortName_1899_){
_start:
{
lean_object* v_view_1900_; lean_object* v_toApplicative_1901_; lean_object* v_name_1902_; lean_object* v_imported_1903_; lean_object* v_ctx_1904_; lean_object* v_scopes_1905_; lean_object* v_toBind_1906_; lean_object* v_toPure_1907_; lean_object* v___x_1908_; uint8_t v_isRootName_1909_; lean_object* v___x_1910_; lean_object* v___f_1911_; uint8_t v___x_1912_; 
lean_inc_n(v_shortName_1899_, 2);
v_view_1900_ = l_Lean_extractMacroScopes(v_shortName_1899_);
v_toApplicative_1901_ = lean_ctor_get(v_inst_1892_, 0);
v_name_1902_ = lean_ctor_get(v_view_1900_, 0);
lean_inc_n(v_name_1902_, 2);
v_imported_1903_ = lean_ctor_get(v_view_1900_, 1);
lean_inc_n(v_imported_1903_, 2);
v_ctx_1904_ = lean_ctor_get(v_view_1900_, 2);
lean_inc_n(v_ctx_1904_, 2);
v_scopes_1905_ = lean_ctor_get(v_view_1900_, 3);
lean_inc_n(v_scopes_1905_, 2);
lean_dec_ref(v_view_1900_);
v_toBind_1906_ = lean_ctor_get(v_inst_1892_, 1);
lean_inc_n(v_toBind_1906_, 2);
v_toPure_1907_ = lean_ctor_get(v_toApplicative_1901_, 1);
v___x_1908_ = ((lean_object*)(l_Lean_Elab_mkDeclName___redArg___closed__1));
v_isRootName_1909_ = l_Lean_Name_isPrefixOf(v___x_1908_, v_name_1902_);
v___x_1910_ = lean_box(v_isRootName_1909_);
lean_inc(v_currNamespace_1897_);
lean_inc_ref(v_inst_1896_);
lean_inc(v_inst_1895_);
lean_inc_ref(v_inst_1893_);
lean_inc_ref(v_inst_1894_);
lean_inc_ref(v_inst_1892_);
lean_inc(v_toPure_1907_);
lean_inc_ref(v_modifiers_1898_);
v___f_1911_ = lean_alloc_closure((void*)(l_Lean_Elab_mkDeclName___redArg___lam__5___boxed), 17, 16);
lean_closure_set(v___f_1911_, 0, v_modifiers_1898_);
lean_closure_set(v___f_1911_, 1, v_toPure_1907_);
lean_closure_set(v___f_1911_, 2, v_inst_1892_);
lean_closure_set(v___f_1911_, 3, v_inst_1894_);
lean_closure_set(v___f_1911_, 4, v_toBind_1906_);
lean_closure_set(v___f_1911_, 5, v_inst_1893_);
lean_closure_set(v___f_1911_, 6, v_inst_1895_);
lean_closure_set(v___f_1911_, 7, v_inst_1896_);
lean_closure_set(v___f_1911_, 8, v___x_1910_);
lean_closure_set(v___f_1911_, 9, v_shortName_1899_);
lean_closure_set(v___f_1911_, 10, v_currNamespace_1897_);
lean_closure_set(v___f_1911_, 11, v_name_1902_);
lean_closure_set(v___f_1911_, 12, v___x_1908_);
lean_closure_set(v___f_1911_, 13, v_imported_1903_);
lean_closure_set(v___f_1911_, 14, v_ctx_1904_);
lean_closure_set(v___f_1911_, 15, v_scopes_1905_);
v___x_1912_ = lean_name_eq(v_name_1902_, v___x_1908_);
if (v___x_1912_ == 0)
{
lean_object* v___x_1913_; lean_object* v___x_1914_; 
lean_inc(v_toPure_1907_);
lean_dec_ref(v___f_1911_);
v___x_1913_ = lean_box(0);
v___x_1914_ = l_Lean_Elab_mkDeclName___redArg___lam__5(v_modifiers_1898_, v_toPure_1907_, v_inst_1892_, v_inst_1894_, v_toBind_1906_, v_inst_1893_, v_inst_1895_, v_inst_1896_, v_isRootName_1909_, v_shortName_1899_, v_currNamespace_1897_, v_name_1902_, v___x_1908_, v_imported_1903_, v_ctx_1904_, v_scopes_1905_, v___x_1913_);
return v___x_1914_;
}
else
{
lean_object* v___f_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; 
lean_dec(v_scopes_1905_);
lean_dec(v_ctx_1904_);
lean_dec(v_imported_1903_);
lean_dec(v_name_1902_);
lean_dec(v_shortName_1899_);
lean_dec_ref(v_modifiers_1898_);
lean_dec(v_currNamespace_1897_);
lean_dec_ref(v_inst_1896_);
lean_dec(v_inst_1895_);
lean_dec_ref(v_inst_1893_);
v___f_1915_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1915_, 0, v___f_1911_);
v___x_1916_ = lean_obj_once(&l_Lean_Elab_mkDeclName___redArg___closed__3, &l_Lean_Elab_mkDeclName___redArg___closed__3_once, _init_l_Lean_Elab_mkDeclName___redArg___closed__3);
v___x_1917_ = l_Lean_throwError___redArg(v_inst_1892_, v_inst_1894_, v___x_1916_);
v___x_1918_ = lean_apply_4(v_toBind_1906_, lean_box(0), lean_box(0), v___x_1917_, v___f_1915_);
return v___x_1918_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName(lean_object* v_m_1919_, lean_object* v_inst_1920_, lean_object* v_inst_1921_, lean_object* v_inst_1922_, lean_object* v_inst_1923_, lean_object* v_inst_1924_, lean_object* v_currNamespace_1925_, lean_object* v_modifiers_1926_, lean_object* v_shortName_1927_){
_start:
{
lean_object* v___x_1928_; 
v___x_1928_ = l_Lean_Elab_mkDeclName___redArg(v_inst_1920_, v_inst_1921_, v_inst_1922_, v_inst_1923_, v_inst_1924_, v_currNamespace_1925_, v_modifiers_1926_, v_shortName_1927_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclIdCore(lean_object* v_declId_1938_){
_start:
{
uint8_t v___x_1939_; 
v___x_1939_ = l_Lean_Syntax_isIdent(v_declId_1938_);
if (v___x_1939_ == 0)
{
lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v_id_1942_; lean_object* v___x_1943_; lean_object* v_optUnivDeclStx_1944_; lean_object* v___x_1945_; 
v___x_1940_ = lean_unsigned_to_nat(0u);
v___x_1941_ = l_Lean_Syntax_getArg(v_declId_1938_, v___x_1940_);
v_id_1942_ = l_Lean_Syntax_getId(v___x_1941_);
lean_dec(v___x_1941_);
v___x_1943_ = lean_unsigned_to_nat(1u);
v_optUnivDeclStx_1944_ = l_Lean_Syntax_getArg(v_declId_1938_, v___x_1943_);
v___x_1945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1945_, 0, v_id_1942_);
lean_ctor_set(v___x_1945_, 1, v_optUnivDeclStx_1944_);
return v___x_1945_;
}
else
{
lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
v___x_1946_ = l_Lean_Syntax_getId(v_declId_1938_);
v___x_1947_ = ((lean_object*)(l_Lean_Elab_expandDeclIdCore___closed__3));
v___x_1948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1946_);
lean_ctor_set(v___x_1948_, 1, v___x_1947_);
return v___x_1948_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclIdCore___boxed(lean_object* v_declId_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l_Lean_Elab_expandDeclIdCore(v_declId_1949_);
lean_dec(v_declId_1949_);
return v_res_1950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__2(lean_object* v_msgData_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v___x_1957_; lean_object* v_env_1958_; uint8_t v___x_1959_; lean_object* v_env_1960_; lean_object* v___x_1961_; lean_object* v_toCold_1962_; lean_object* v_mctx_1963_; lean_object* v_lctx_1964_; lean_object* v_options_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; uint8_t v_tag_1968_; 
v___x_1957_ = lean_st_ref_get(v___y_1955_);
v_env_1958_ = lean_ctor_get(v___x_1957_, 0);
lean_inc_ref(v_env_1958_);
lean_dec(v___x_1957_);
v___x_1959_ = 0;
v_env_1960_ = l_Lean_Environment_setRecordingDeps(v_env_1958_, v___x_1959_);
v___x_1961_ = lean_st_ref_get(v___y_1953_);
v_toCold_1962_ = lean_ctor_get(v___y_1954_, 0);
v_mctx_1963_ = lean_ctor_get(v___x_1961_, 0);
lean_inc_ref(v_mctx_1963_);
lean_dec(v___x_1961_);
v_lctx_1964_ = lean_ctor_get(v___y_1952_, 2);
v_options_1965_ = lean_ctor_get(v_toCold_1962_, 2);
lean_inc_ref(v_options_1965_);
lean_inc_ref(v_lctx_1964_);
v___x_1966_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1966_, 0, v_env_1960_);
lean_ctor_set(v___x_1966_, 1, v_mctx_1963_);
lean_ctor_set(v___x_1966_, 2, v_lctx_1964_);
lean_ctor_set(v___x_1966_, 3, v_options_1965_);
v___x_1967_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1966_);
lean_ctor_set(v___x_1967_, 1, v_msgData_1951_);
v_tag_1968_ = 0;
struct lean_results_1 _res = {v___x_1967_, v_tag_1968_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__2___boxed(lean_object* v_msgData_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_){
_start:
{
lean_object* v_res_1975_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__2(v_msgData_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_);
v_res_1975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1975_, 0, _res.v0);
}
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
return v_res_1975_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__7(lean_object* v_opts_1976_, lean_object* v_opt_1977_){
_start:
{
lean_object* v_name_1978_; lean_object* v_defValue_1979_; lean_object* v_map_1980_; lean_object* v___x_1981_; 
v_name_1978_ = lean_ctor_get(v_opt_1977_, 0);
v_defValue_1979_ = lean_ctor_get(v_opt_1977_, 1);
v_map_1980_ = lean_ctor_get(v_opts_1976_, 0);
v___x_1981_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1980_, v_name_1978_);
if (!lean_is_scalar(v___x_1981_))
{
lean_object* v_val_1983_; 
v_val_1983_ = lean_ctor_get(v___x_1981_, 0);
lean_inc(v_val_1983_);
lean_dec_ref_known(v___x_1981_, 1);
if (lean_obj_tag(v_val_1983_) == 1)
{
uint8_t v_v_1984_; 
v_v_1984_ = lean_ctor_get_uint8(v_val_1983_, 0);
lean_dec_ref_known(v_val_1983_, 0);
return v_v_1984_;
}
else
{
uint8_t v___x_1985_; 
lean_dec(v_val_1983_);
v___x_1985_ = lean_unbox(v_defValue_1979_);
return v___x_1985_;
}
}
else
{
uint8_t v___x_1982_; 
v___x_1982_ = lean_unbox(v_defValue_1979_);
return v___x_1982_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__7___boxed(lean_object* v_opts_1986_, lean_object* v_opt_1987_){
_start:
{
uint8_t v_res_1988_; lean_object* v_r_1989_; 
v_res_1988_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__7(v_opts_1986_, v_opt_1987_);
lean_dec_ref(v_opt_1987_);
lean_dec_ref(v_opts_1986_);
v_r_1989_ = lean_box(v_res_1988_);
return v_r_1989_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8(lean_object* v_x_1997_, lean_object* v_x_1998_){
_start:
{
if (!lean_is_scalar(v_x_1998_))
{
lean_object* v_head_1999_; lean_object* v_tail_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2022_; 
v_head_1999_ = lean_ctor_get(v_x_1998_, 0);
v_tail_2000_ = lean_ctor_get(v_x_1998_, 1);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_x_1998_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_2002_ = v_x_1998_;
v_isShared_2003_ = v_isSharedCheck_2022_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_tail_2000_);
lean_inc(v_head_1999_);
lean_dec(v_x_1998_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2022_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v_before_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2020_; 
v_before_2004_ = lean_ctor_get(v_head_1999_, 0);
v_isSharedCheck_2020_ = !lean_is_exclusive(v_head_1999_);
if (v_isSharedCheck_2020_ == 0)
{
lean_object* v_unused_2021_; 
v_unused_2021_ = lean_ctor_get(v_head_1999_, 1);
lean_dec(v_unused_2021_);
v___x_2006_ = v_head_1999_;
v_isShared_2007_ = v_isSharedCheck_2020_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_before_2004_);
lean_dec(v_head_1999_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2020_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2008_; lean_object* v___x_2010_; 
v___x_2008_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__0));
if (v_isShared_2007_ == 0)
{
lean_ctor_set_tag(v___x_2006_, 8);
lean_ctor_set(v___x_2006_, 1, v___x_2008_);
lean_ctor_set(v___x_2006_, 0, v_x_1997_);
v___x_2010_ = v___x_2006_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2019_; 
v_reuseFailAlloc_2019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2019_, 0, v_x_1997_);
lean_ctor_set(v_reuseFailAlloc_2019_, 1, v___x_2008_);
v___x_2010_ = v_reuseFailAlloc_2019_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
lean_object* v___x_2011_; lean_object* v___x_2013_; 
v___x_2011_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__3));
if (v_isShared_2003_ == 0)
{
lean_ctor_set_tag(v___x_2002_, 8);
lean_ctor_set(v___x_2002_, 1, v___x_2011_);
lean_ctor_set(v___x_2002_, 0, v___x_2010_);
v___x_2013_ = v___x_2002_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v___x_2010_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v___x_2011_);
v___x_2013_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; 
v___x_2014_ = l_Lean_MessageData_ofSyntax(v_before_2004_);
v___x_2015_ = l_Lean_indentD(v___x_2014_);
v___x_2016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2016_, 0, v___x_2013_);
lean_ctor_set(v___x_2016_, 1, v___x_2015_);
v_x_1997_ = v___x_2016_;
v_x_1998_ = v_tail_2000_;
goto _start;
}
}
}
}
}
else
{
return v_x_1997_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg(lean_object* v_msgData_2028_, lean_object* v_macroStack_2029_, lean_object* v___y_2030_){
_start:
{
lean_object* v___x_2032_; lean_object* v___x_2033_; uint8_t v___x_2034_; 
v___x_2032_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2030_);
v___x_2033_ = l_Lean_Elab_pp_macroStack;
v___x_2034_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__7(v___x_2032_, v___x_2033_);
lean_dec_ref(v___x_2032_);
if (v___x_2034_ == 0)
{
uint8_t v_tag_2035_; 
lean_dec(v_macroStack_2029_);
v_tag_2035_ = 0;
struct lean_results_1 _res = {v_msgData_2028_, v_tag_2035_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_2029_))
{
lean_object* v_head_2037_; lean_object* v_after_2038_; lean_object* v___x_2040_; uint8_t v_isShared_2041_; uint8_t v_isSharedCheck_2053_; 
v_head_2037_ = lean_ctor_get(v_macroStack_2029_, 0);
lean_inc(v_head_2037_);
v_after_2038_ = lean_ctor_get(v_head_2037_, 1);
v_isSharedCheck_2053_ = !lean_is_exclusive(v_head_2037_);
if (v_isSharedCheck_2053_ == 0)
{
lean_object* v_unused_2054_; 
v_unused_2054_ = lean_ctor_get(v_head_2037_, 0);
lean_dec(v_unused_2054_);
v___x_2040_ = v_head_2037_;
v_isShared_2041_ = v_isSharedCheck_2053_;
goto v_resetjp_2039_;
}
else
{
lean_inc(v_after_2038_);
lean_dec(v_head_2037_);
v___x_2040_ = lean_box(0);
v_isShared_2041_ = v_isSharedCheck_2053_;
goto v_resetjp_2039_;
}
v_resetjp_2039_:
{
lean_object* v___x_2042_; lean_object* v___x_2044_; 
v___x_2042_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8___closed__0));
if (v_isShared_2041_ == 0)
{
lean_ctor_set_tag(v___x_2040_, 8);
lean_ctor_set(v___x_2040_, 1, v___x_2042_);
lean_ctor_set(v___x_2040_, 0, v_msgData_2028_);
v___x_2044_ = v___x_2040_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v_msgData_2028_);
lean_ctor_set(v_reuseFailAlloc_2052_, 1, v___x_2042_);
v___x_2044_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v_msgData_2049_; lean_object* v___x_2050_; uint8_t v_tag_2051_; 
v___x_2045_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___closed__2));
v___x_2046_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2046_, 0, v___x_2044_);
lean_ctor_set(v___x_2046_, 1, v___x_2045_);
v___x_2047_ = l_Lean_MessageData_ofSyntax(v_after_2038_);
v___x_2048_ = l_Lean_indentD(v___x_2047_);
v_msgData_2049_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_2049_, 0, v___x_2046_);
lean_ctor_set(v_msgData_2049_, 1, v___x_2048_);
v___x_2050_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3_spec__8(v_msgData_2049_, v_macroStack_2029_);
v_tag_2051_ = 0;
struct lean_results_1 _res = {v___x_2050_, v_tag_2051_};
return _res;
}
}
}
else
{
uint8_t v_tag_2036_; 
v_tag_2036_ = 0;
struct lean_results_1 _res = {v_msgData_2028_, v_tag_2036_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_msgData_2055_, lean_object* v_macroStack_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_){
_start:
{
lean_object* v_res_2059_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg(v_msgData_2055_, v_macroStack_2056_, v___y_2057_);
v_res_2059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2059_, 0, _res.v0);
}
lean_dec_ref(v___y_2057_);
return v_res_2059_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(lean_object* v_msg_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
lean_object* v_ref_2068_; lean_object* v_macroStack_2069_; lean_object* v___x_2070_; lean_object* v___y_2071_; uint8_t v___y_2072_; lean_object* v___y_2073_; uint8_t v___y_2074_; lean_object* v___x_2075_; uint8_t v_tag_2076_; 
v_ref_2068_ = lean_ctor_get(v___y_2065_, 2);
v_macroStack_2069_ = lean_ctor_get(v___y_2061_, 1);
v___x_2070_ = l_Lean_Elab_getBetterRef(v_ref_2068_, v_macroStack_2069_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__2(v_msg_2060_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_);
v___y_2071_ = _res.v0;
v___y_2072_ = _res.v1;
}
lean_inc(v_macroStack_2069_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg(v___y_2071_, v_macroStack_2069_, v___y_2065_);
v___y_2073_ = _res.v0;
v___y_2074_ = _res.v1;
}
v___x_2075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2070_);
lean_ctor_set(v___x_2075_, 1, v___y_2073_);
v_tag_2076_ = 1;
struct lean_results_1 _res = {v___x_2075_, v_tag_2076_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg___boxed(lean_object* v_msg_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_){
_start:
{
lean_object* v_res_2085_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v_msg_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_);
v_res_2085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2085_, 0, _res.v0);
}
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
lean_dec(v___y_2081_);
lean_dec_ref(v___y_2080_);
lean_dec(v___y_2079_);
lean_dec_ref(v___y_2078_);
return v_res_2085_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg___closed__0(void){
_start:
{
lean_object* v___x_2086_; lean_object* v___x_2087_; 
v___x_2086_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0);
v___x_2087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2086_);
return v___x_2087_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg(){
_start:
{
lean_object* v___x_2089_; 
v___x_2089_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg___closed__0);
return v___x_2089_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg___boxed(lean_object* v___dummy_2090_){
_start:
{
lean_object* v_res_2091_; 
v_res_2091_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg();
return v_res_2091_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__2(lean_object* v_env_2092_, lean_object* v_declName_2093_, lean_object* v___f_2094_, lean_object* v_addInfo_2095_, lean_object* v_____r_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v___x_2104_; uint8_t v___x_2105_; uint8_t v___x_2106_; 
lean_inc(v_declName_2093_);
v___x_2104_ = l_Lean_mkPrivateName(v_env_2092_, v_declName_2093_);
v___x_2105_ = 1;
v___x_2106_ = l_Lean_Environment_contains(v_env_2092_, v___x_2104_, v___x_2105_);
if (v___x_2106_ == 0)
{
lean_object* v___x_2107_; lean_object* v___x_2108_; 
lean_dec(v___x_2104_);
lean_dec_ref(v_addInfo_2095_);
lean_dec(v_declName_2093_);
v___x_2107_ = lean_box(0);
lean_inc(v___y_2102_);
lean_inc_ref(v___y_2101_);
lean_inc(v___y_2100_);
lean_inc_ref(v___y_2099_);
lean_inc(v___y_2098_);
lean_inc_ref(v___y_2097_);
v___x_2108_ = lean_apply_8(v___f_2094_, v___x_2107_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2108_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2108_);
lean_dec_ref(v___x_2108_);
return _res;
}
else
{
lean_object* v___x_2109_; 
lean_dec_ref(v___f_2094_);
lean_inc(v___y_2102_);
lean_inc_ref(v___y_2101_);
lean_inc(v___y_2100_);
lean_inc_ref(v___y_2099_);
lean_inc(v___y_2098_);
lean_inc_ref(v___y_2097_);
v___x_2109_ = lean_apply_8(v_addInfo_2095_, v___x_2104_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, lean_box(0));
if (lean_ptr_tag(v___x_2109_) == 0)
{
lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; 
lean_dec_ref_known(v___x_2109_, 1);
v___x_2110_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__6___closed__1);
v___x_2111_ = l_Lean_MessageData_ofConstName(v_declName_2093_, v___x_2105_);
v___x_2112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2112_, 0, v___x_2110_);
lean_ctor_set(v___x_2112_, 1, v___x_2111_);
v___x_2113_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_2114_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2112_);
lean_ctor_set(v___x_2114_, 1, v___x_2113_);
return l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_2114_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
}
else
{
lean_dec(v_declName_2093_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2109_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2109_);
lean_dec_ref(v___x_2109_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__2___boxed(lean_object* v_env_2117_, lean_object* v_declName_2118_, lean_object* v___f_2119_, lean_object* v_addInfo_2120_, lean_object* v_____r_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
lean_object* v_res_2129_; 
{
struct lean_results_1 _res = l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__2(v_env_2117_, v_declName_2118_, v___f_2119_, v_addInfo_2120_, v_____r_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v_res_2129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2129_, 0, _res.v0);
}
lean_dec(v___y_2127_);
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2125_);
lean_dec_ref(v___y_2124_);
lean_dec(v___y_2123_);
lean_dec_ref(v___y_2122_);
lean_dec_ref(v_env_2117_);
return v_res_2129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__3(lean_object* v_declName_2130_, uint8_t v___x_2131_, lean_object* v___f_2132_, lean_object* v_env_2133_, lean_object* v_____do__lift_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_){
_start:
{
lean_object* v___x_2150_; uint8_t v___x_2151_; 
lean_inc(v_declName_2130_);
v___x_2150_ = l_Lean_privateToUserName(v_declName_2130_);
v___x_2151_ = lean_is_reserved_name(v_env_2133_, v___x_2150_);
lean_dec(v___x_2150_);
if (v___x_2151_ == 0)
{
lean_object* v___x_2152_; uint8_t v___x_2153_; 
lean_inc(v_declName_2130_);
v___x_2152_ = l_Lean_mkPrivateName(v_____do__lift_2134_, v_declName_2130_);
v___x_2153_ = lean_is_reserved_name(v_env_2133_, v___x_2152_);
lean_dec(v___x_2152_);
if (v___x_2153_ == 0)
{
lean_object* v___x_2154_; lean_object* v___x_2155_; 
lean_dec(v_declName_2130_);
v___x_2154_ = lean_box(0);
lean_inc(v___y_2140_);
lean_inc_ref(v___y_2139_);
lean_inc(v___y_2138_);
lean_inc_ref(v___y_2137_);
lean_inc(v___y_2136_);
lean_inc_ref(v___y_2135_);
v___x_2155_ = lean_apply_8(v___f_2132_, v___x_2154_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2155_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2155_);
lean_dec_ref(v___x_2155_);
return _res;
}
else
{
lean_dec_ref(v___f_2132_);
goto v___jp_2142_;
}
}
else
{
lean_dec_ref(v___f_2132_);
goto v___jp_2142_;
}
v___jp_2142_:
{
lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; 
v___x_2143_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_2144_ = l_Lean_MessageData_ofConstName(v_declName_2130_, v___x_2131_);
v___x_2145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2143_);
lean_ctor_set(v___x_2145_, 1, v___x_2144_);
v___x_2146_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__3);
v___x_2147_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2147_, 0, v___x_2145_);
lean_ctor_set(v___x_2147_, 1, v___x_2146_);
return l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_2147_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__3___boxed(lean_object* v_declName_2156_, lean_object* v___x_2157_, lean_object* v___f_2158_, lean_object* v_env_2159_, lean_object* v_____do__lift_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_){
_start:
{
uint8_t v___x_13213__boxed_2168_; lean_object* v_res_2169_; 
v___x_13213__boxed_2168_ = lean_unbox(v___x_2157_);
{
struct lean_results_1 _res = l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__3(v_declName_2156_, v___x_13213__boxed_2168_, v___f_2158_, v_env_2159_, v_____do__lift_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_);
v_res_2169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2169_, 0, _res.v0);
}
lean_dec(v___y_2166_);
lean_dec_ref(v___y_2165_);
lean_dec(v___y_2164_);
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2162_);
lean_dec_ref(v___y_2161_);
lean_dec_ref(v_____do__lift_2160_);
lean_dec_ref(v_env_2159_);
return v_res_2169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___redArg(lean_object* v_t_2170_, lean_object* v___y_2171_){
_start:
{
lean_object* v___x_2173_; lean_object* v_infoState_2174_; uint8_t v_enabled_2175_; 
v___x_2173_ = lean_st_ref_get(v___y_2171_);
v_infoState_2174_ = lean_ctor_get(v___x_2173_, 8);
lean_inc_ref(v_infoState_2174_);
lean_dec(v___x_2173_);
v_enabled_2175_ = lean_ctor_get_uint8(v_infoState_2174_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2174_);
if (v_enabled_2175_ == 0)
{
lean_object* v___x_2176_; uint8_t v_tag_2177_; 
lean_dec_ref(v_t_2170_);
v___x_2176_ = lean_box(0);
v_tag_2177_ = 0;
struct lean_results_1 _res = {v___x_2176_, v_tag_2177_};
return _res;
}
else
{
lean_object* v___x_2178_; lean_object* v_infoState_2179_; lean_object* v_env_2180_; lean_object* v_nextMacroScope_2181_; lean_object* v_ngen_2182_; lean_object* v_auxDeclNGen_2183_; lean_object* v_traceState_2184_; lean_object* v_cache_2185_; lean_object* v_recordedDeps_2186_; lean_object* v_messages_2187_; lean_object* v_snapshotTasks_2188_; lean_object* v___x_2190_; uint8_t v_isShared_2191_; uint8_t v_isSharedCheck_2210_; 
v___x_2178_ = lean_st_ref_take(v___y_2171_);
v_infoState_2179_ = lean_ctor_get(v___x_2178_, 8);
v_env_2180_ = lean_ctor_get(v___x_2178_, 0);
v_nextMacroScope_2181_ = lean_ctor_get(v___x_2178_, 1);
v_ngen_2182_ = lean_ctor_get(v___x_2178_, 2);
v_auxDeclNGen_2183_ = lean_ctor_get(v___x_2178_, 3);
v_traceState_2184_ = lean_ctor_get(v___x_2178_, 4);
v_cache_2185_ = lean_ctor_get(v___x_2178_, 5);
v_recordedDeps_2186_ = lean_ctor_get(v___x_2178_, 6);
v_messages_2187_ = lean_ctor_get(v___x_2178_, 7);
v_snapshotTasks_2188_ = lean_ctor_get(v___x_2178_, 9);
v_isSharedCheck_2210_ = !lean_is_exclusive(v___x_2178_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2190_ = v___x_2178_;
v_isShared_2191_ = v_isSharedCheck_2210_;
goto v_resetjp_2189_;
}
else
{
lean_inc(v_snapshotTasks_2188_);
lean_inc(v_infoState_2179_);
lean_inc(v_messages_2187_);
lean_inc(v_recordedDeps_2186_);
lean_inc(v_cache_2185_);
lean_inc(v_traceState_2184_);
lean_inc(v_auxDeclNGen_2183_);
lean_inc(v_ngen_2182_);
lean_inc(v_nextMacroScope_2181_);
lean_inc(v_env_2180_);
lean_dec(v___x_2178_);
v___x_2190_ = lean_box(0);
v_isShared_2191_ = v_isSharedCheck_2210_;
goto v_resetjp_2189_;
}
v_resetjp_2189_:
{
uint8_t v_enabled_2192_; lean_object* v_assignment_2193_; lean_object* v_lazyAssignment_2194_; lean_object* v_trees_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2209_; 
v_enabled_2192_ = lean_ctor_get_uint8(v_infoState_2179_, sizeof(void*)*3);
v_assignment_2193_ = lean_ctor_get(v_infoState_2179_, 0);
v_lazyAssignment_2194_ = lean_ctor_get(v_infoState_2179_, 1);
v_trees_2195_ = lean_ctor_get(v_infoState_2179_, 2);
v_isSharedCheck_2209_ = !lean_is_exclusive(v_infoState_2179_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2197_ = v_infoState_2179_;
v_isShared_2198_ = v_isSharedCheck_2209_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_trees_2195_);
lean_inc(v_lazyAssignment_2194_);
lean_inc(v_assignment_2193_);
lean_dec(v_infoState_2179_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2209_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2202_; 
v___x_2199_ = lean_box(0);
v___x_2200_ = l_Lean_PersistentArray_push___redArg(v_trees_2195_, v_t_2170_);
if (v_isShared_2198_ == 0)
{
lean_ctor_set(v___x_2197_, 2, v___x_2200_);
v___x_2202_ = v___x_2197_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v_assignment_2193_);
lean_ctor_set(v_reuseFailAlloc_2208_, 1, v_lazyAssignment_2194_);
lean_ctor_set(v_reuseFailAlloc_2208_, 2, v___x_2200_);
lean_ctor_set_uint8(v_reuseFailAlloc_2208_, sizeof(void*)*3, v_enabled_2192_);
v___x_2202_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
lean_object* v___x_2204_; 
if (v_isShared_2191_ == 0)
{
lean_ctor_set(v___x_2190_, 8, v___x_2202_);
v___x_2204_ = v___x_2190_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2207_; 
v_reuseFailAlloc_2207_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2207_, 0, v_env_2180_);
lean_ctor_set(v_reuseFailAlloc_2207_, 1, v_nextMacroScope_2181_);
lean_ctor_set(v_reuseFailAlloc_2207_, 2, v_ngen_2182_);
lean_ctor_set(v_reuseFailAlloc_2207_, 3, v_auxDeclNGen_2183_);
lean_ctor_set(v_reuseFailAlloc_2207_, 4, v_traceState_2184_);
lean_ctor_set(v_reuseFailAlloc_2207_, 5, v_cache_2185_);
lean_ctor_set(v_reuseFailAlloc_2207_, 6, v_recordedDeps_2186_);
lean_ctor_set(v_reuseFailAlloc_2207_, 7, v_messages_2187_);
lean_ctor_set(v_reuseFailAlloc_2207_, 8, v___x_2202_);
lean_ctor_set(v_reuseFailAlloc_2207_, 9, v_snapshotTasks_2188_);
v___x_2204_ = v_reuseFailAlloc_2207_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
lean_object* v___x_2205_; uint8_t v_tag_2206_; 
v___x_2205_ = lean_st_ref_put(v___y_2171_, v___x_2204_);
v_tag_2206_ = 0;
struct lean_results_1 _res = {v___x_2199_, v_tag_2206_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___redArg___boxed(lean_object* v_t_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_){
_start:
{
lean_object* v_res_2214_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___redArg(v_t_2211_, v___y_2212_);
v_res_2214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2214_, 0, _res.v0);
}
lean_dec(v___y_2212_);
return v_res_2214_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__0(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2215_ = lean_unsigned_to_nat(32u);
v___x_2216_ = lean_mk_empty_array_with_capacity(v___x_2215_);
v___x_2217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
return v___x_2217_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__1(void){
_start:
{
size_t v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v___x_2218_ = ((size_t)5ULL);
v___x_2219_ = lean_unsigned_to_nat(0u);
v___x_2220_ = lean_unsigned_to_nat(32u);
v___x_2221_ = lean_mk_empty_array_with_capacity(v___x_2220_);
v___x_2222_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__0, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__0_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__0);
v___x_2223_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2223_, 0, v___x_2222_);
lean_ctor_set(v___x_2223_, 1, v___x_2221_);
lean_ctor_set(v___x_2223_, 2, v___x_2219_);
lean_ctor_set(v___x_2223_, 3, v___x_2219_);
lean_ctor_set_usize(v___x_2223_, 4, v___x_2218_);
return v___x_2223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14(lean_object* v_t_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_){
_start:
{
lean_object* v___x_2232_; lean_object* v_infoState_2233_; uint8_t v_enabled_2234_; 
v___x_2232_ = lean_st_ref_get(v___y_2230_);
v_infoState_2233_ = lean_ctor_get(v___x_2232_, 8);
lean_inc_ref(v_infoState_2233_);
lean_dec(v___x_2232_);
v_enabled_2234_ = lean_ctor_get_uint8(v_infoState_2233_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2233_);
if (v_enabled_2234_ == 0)
{
lean_object* v___x_2235_; uint8_t v_tag_2236_; 
lean_dec_ref(v_t_2224_);
v___x_2235_ = lean_box(0);
v_tag_2236_ = 0;
struct lean_results_1 _res = {v___x_2235_, v_tag_2236_};
return _res;
}
else
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2237_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___closed__1);
v___x_2238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2238_, 0, v_t_2224_);
lean_ctor_set(v___x_2238_, 1, v___x_2237_);
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___redArg(v___x_2238_, v___y_2230_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14___boxed(lean_object* v_t_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_){
_start:
{
lean_object* v_res_2249_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14(v_t_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
v_res_2249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2249_, 0, _res.v0);
}
lean_dec(v___y_2247_);
lean_dec_ref(v___y_2246_);
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
lean_dec(v___y_2243_);
lean_dec_ref(v___y_2242_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__16(lean_object* v_a_2250_, lean_object* v_a_2251_){
_start:
{
if (!lean_is_scalar(v_a_2250_))
{
lean_object* v_head_2253_; lean_object* v_tail_2254_; lean_object* v___x_2256_; uint8_t v_isShared_2257_; uint8_t v_isSharedCheck_2263_; 
v_head_2253_ = lean_ctor_get(v_a_2250_, 0);
v_tail_2254_ = lean_ctor_get(v_a_2250_, 1);
v_isSharedCheck_2263_ = !lean_is_exclusive(v_a_2250_);
if (v_isSharedCheck_2263_ == 0)
{
v___x_2256_ = v_a_2250_;
v_isShared_2257_ = v_isSharedCheck_2263_;
goto v_resetjp_2255_;
}
else
{
lean_inc(v_tail_2254_);
lean_inc(v_head_2253_);
lean_dec(v_a_2250_);
v___x_2256_ = lean_box(0);
v_isShared_2257_ = v_isSharedCheck_2263_;
goto v_resetjp_2255_;
}
v_resetjp_2255_:
{
lean_object* v___x_2258_; lean_object* v___x_2260_; 
v___x_2258_ = l_Lean_mkLevelParam(v_head_2253_);
if (v_isShared_2257_ == 0)
{
lean_ctor_set(v___x_2256_, 1, v_a_2251_);
lean_ctor_set(v___x_2256_, 0, v___x_2258_);
v___x_2260_ = v___x_2256_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2262_; 
v_reuseFailAlloc_2262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2262_, 0, v___x_2258_);
lean_ctor_set(v_reuseFailAlloc_2262_, 1, v_a_2251_);
v___x_2260_ = v_reuseFailAlloc_2262_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
v_a_2250_ = v_tail_2254_;
v_a_2251_ = v___x_2260_;
goto _start;
}
}
}
else
{
lean_object* v___x_2252_; 
v___x_2252_ = l_List_reverse___redArg(v_a_2251_);
return v___x_2252_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___redArg(lean_object* v_ref_2264_, lean_object* v_msg_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_){
_start:
{
lean_object* v_toCold_2273_; lean_object* v_currRecDepth_2274_; lean_object* v_ref_2275_; uint16_t v_optionFlags_2276_; uint8_t v_suppressElabErrors_2277_; uint8_t v_checkDeprecated_2278_; uint8_t v_isRecordingDeps_2279_; lean_object* v_ref_2280_; lean_object* v___x_2281_; lean_object* v___y_2282_; uint8_t v___y_2283_; 
v_toCold_2273_ = lean_ctor_get(v___y_2270_, 0);
v_currRecDepth_2274_ = lean_ctor_get(v___y_2270_, 1);
v_ref_2275_ = lean_ctor_get(v___y_2270_, 2);
v_optionFlags_2276_ = lean_ctor_get_uint16(v___y_2270_, sizeof(void*)*3);
v_suppressElabErrors_2277_ = lean_ctor_get_uint8(v___y_2270_, sizeof(void*)*3 + 2);
v_checkDeprecated_2278_ = lean_ctor_get_uint8(v___y_2270_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2279_ = lean_ctor_get_uint8(v___y_2270_, sizeof(void*)*3 + 4);
v_ref_2280_ = l_Lean_replaceRef(v_ref_2264_, v_ref_2275_);
lean_inc(v_currRecDepth_2274_);
lean_inc_ref(v_toCold_2273_);
v___x_2281_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2281_, 0, v_toCold_2273_);
lean_ctor_set(v___x_2281_, 1, v_currRecDepth_2274_);
lean_ctor_set(v___x_2281_, 2, v_ref_2280_);
lean_ctor_set_uint16(v___x_2281_, sizeof(void*)*3, v_optionFlags_2276_);
lean_ctor_set_uint8(v___x_2281_, sizeof(void*)*3 + 2, v_suppressElabErrors_2277_);
lean_ctor_set_uint8(v___x_2281_, sizeof(void*)*3 + 3, v_checkDeprecated_2278_);
lean_ctor_set_uint8(v___x_2281_, sizeof(void*)*3 + 4, v_isRecordingDeps_2279_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v_msg_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_, v___x_2281_, v___y_2271_);
v___y_2282_ = _res.v0;
v___y_2283_ = _res.v1;
}
lean_dec_ref_known(v___x_2281_, 3);
struct lean_results_1 _res = {v___y_2282_, v___y_2283_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___redArg___boxed(lean_object* v_ref_2284_, lean_object* v_msg_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_){
_start:
{
lean_object* v_res_2293_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___redArg(v_ref_2284_, v_msg_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_);
v_res_2293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2293_, 0, _res.v0);
}
lean_dec(v___y_2291_);
lean_dec_ref(v___y_2290_);
lean_dec(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2286_);
lean_dec(v_ref_2284_);
return v_res_2293_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0(void){
_start:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; 
v___x_2294_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0);
v___x_2295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2295_, 0, v___x_2294_);
return v___x_2295_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__1(void){
_start:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; 
v___x_2296_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0);
v___x_2297_ = lean_unsigned_to_nat(0u);
v___x_2298_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2298_, 0, v___x_2297_);
lean_ctor_set(v___x_2298_, 1, v___x_2297_);
lean_ctor_set(v___x_2298_, 2, v___x_2297_);
lean_ctor_set(v___x_2298_, 3, v___x_2297_);
lean_ctor_set(v___x_2298_, 4, v___x_2296_);
lean_ctor_set(v___x_2298_, 5, v___x_2296_);
lean_ctor_set(v___x_2298_, 6, v___x_2296_);
lean_ctor_set(v___x_2298_, 7, v___x_2296_);
lean_ctor_set(v___x_2298_, 8, v___x_2296_);
lean_ctor_set(v___x_2298_, 9, v___x_2296_);
lean_ctor_set(v___x_2298_, 10, v___x_2296_);
return v___x_2298_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__2(void){
_start:
{
lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2299_ = lean_box(1);
v___x_2300_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__3);
v___x_2301_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__0);
v___x_2302_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2302_, 0, v___x_2301_);
lean_ctor_set(v___x_2302_, 1, v___x_2300_);
lean_ctor_set(v___x_2302_, 2, v___x_2299_);
return v___x_2302_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4(void){
_start:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; 
v___x_2304_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__3));
v___x_2305_ = l_Lean_stringToMessageData(v___x_2304_);
return v___x_2305_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__6(void){
_start:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; 
v___x_2307_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__5));
v___x_2308_ = l_Lean_stringToMessageData(v___x_2307_);
return v___x_2308_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__8(void){
_start:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2310_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__7));
v___x_2311_ = l_Lean_stringToMessageData(v___x_2310_);
return v___x_2311_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__10(void){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__9));
v___x_2314_ = l_Lean_stringToMessageData(v___x_2313_);
return v___x_2314_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__12(void){
_start:
{
lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2316_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__11));
v___x_2317_ = l_Lean_stringToMessageData(v___x_2316_);
return v___x_2317_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__14(void){
_start:
{
lean_object* v___x_2319_; lean_object* v___x_2320_; 
v___x_2319_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__13));
v___x_2320_ = l_Lean_stringToMessageData(v___x_2319_);
return v___x_2320_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__16(void){
_start:
{
lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2322_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__15));
v___x_2323_ = l_Lean_stringToMessageData(v___x_2322_);
return v___x_2323_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__18(void){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; 
v___x_2325_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__17));
v___x_2326_ = l_Lean_stringToMessageData(v___x_2325_);
return v___x_2326_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__20(void){
_start:
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2328_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__19));
v___x_2329_ = l_Lean_stringToMessageData(v___x_2328_);
return v___x_2329_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__22(void){
_start:
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2331_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__21));
v___x_2332_ = l_Lean_stringToMessageData(v___x_2331_);
return v___x_2332_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__24(void){
_start:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; 
v___x_2334_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__23));
v___x_2335_ = l_Lean_stringToMessageData(v___x_2334_);
return v___x_2335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg(lean_object* v_msg_2336_, lean_object* v_declHint_2337_, lean_object* v___y_2338_){
_start:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v_env_2342_; uint8_t v___x_2343_; 
v___x_2340_ = lean_box(0);
v___x_2341_ = lean_st_ref_get(v___y_2338_);
v_env_2342_ = lean_ctor_get(v___x_2341_, 0);
lean_inc_ref(v_env_2342_);
lean_dec(v___x_2341_);
v___x_2343_ = l_Lean_Name_isAnonymous(v_declHint_2337_);
if (v___x_2343_ == 0)
{
uint8_t v_isExporting_2344_; 
v_isExporting_2344_ = lean_ctor_get_uint8(v_env_2342_, sizeof(void*)*13);
if (v_isExporting_2344_ == 0)
{
uint8_t v_tag_2345_; 
lean_dec_ref(v_env_2342_);
lean_dec(v_declHint_2337_);
v_tag_2345_ = 0;
struct lean_results_1 _res = {v_msg_2336_, v_tag_2345_};
return _res;
}
else
{
lean_object* v___x_2346_; uint8_t v___x_2347_; 
lean_inc_ref(v_env_2342_);
v___x_2346_ = l_Lean_Environment_setExporting(v_env_2342_, v___x_2343_);
v___x_2347_ = l_Lean_Environment_contains(v___x_2346_, v_declHint_2337_, v_isExporting_2344_);
if (v___x_2347_ == 0)
{
uint8_t v_tag_2348_; 
lean_dec_ref(v___x_2346_);
lean_dec_ref(v_env_2342_);
lean_dec(v_declHint_2337_);
v_tag_2348_ = 0;
struct lean_results_1 _res = {v_msg_2336_, v_tag_2348_};
return _res;
}
else
{
lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v_c_2354_; lean_object* v___x_2355_; 
v___x_2349_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__1);
v___x_2350_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__2);
v___x_2351_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2346_);
v___x_2352_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2352_, 0, v___x_2346_);
lean_ctor_set(v___x_2352_, 1, v___x_2349_);
lean_ctor_set(v___x_2352_, 2, v___x_2350_);
lean_ctor_set(v___x_2352_, 3, v___x_2351_);
lean_inc(v_declHint_2337_);
v___x_2353_ = l_Lean_MessageData_ofConstName(v_declHint_2337_, v___x_2343_);
v_c_2354_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2354_, 0, v___x_2352_);
lean_ctor_set(v_c_2354_, 1, v___x_2353_);
v___x_2355_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2346_, v_declHint_2337_);
lean_dec_ref(v___x_2346_);
if (!lean_is_scalar(v___x_2355_))
{
lean_object* v_val_2363_; lean_object* v___x_2364_; lean_object* v_modules_2365_; lean_object* v_moduleNames_2366_; lean_object* v_mod_2367_; uint8_t v___x_2380_; 
v_val_2363_ = lean_ctor_get(v___x_2355_, 0);
lean_inc(v_val_2363_);
lean_dec_ref_known(v___x_2355_, 1);
v___x_2364_ = l_Lean_Environment_header(v_env_2342_);
lean_dec_ref(v_env_2342_);
v_modules_2365_ = lean_ctor_get(v___x_2364_, 3);
lean_inc_ref(v_modules_2365_);
v_moduleNames_2366_ = lean_ctor_get(v___x_2364_, 4);
lean_inc_ref(v_moduleNames_2366_);
lean_dec_ref(v___x_2364_);
v_mod_2367_ = lean_array_get(v___x_2340_, v_moduleNames_2366_, v_val_2363_);
lean_dec_ref(v_moduleNames_2366_);
v___x_2380_ = l_Lean_isPrivateName(v_declHint_2337_);
lean_dec(v_declHint_2337_);
if (v___x_2380_ == 0)
{
lean_object* v___x_2381_; uint8_t v___x_2382_; 
v___x_2381_ = lean_array_get_size(v_modules_2365_);
v___x_2382_ = lean_nat_dec_lt(v_val_2363_, v___x_2381_);
if (v___x_2382_ == 0)
{
lean_dec_ref(v_modules_2365_);
lean_dec(v_val_2363_);
goto v___jp_2368_;
}
else
{
lean_object* v___x_2383_; lean_object* v_toImport_2384_; uint8_t v_isExported_2385_; 
v___x_2383_ = lean_array_fget(v_modules_2365_, v_val_2363_);
lean_dec(v_val_2363_);
lean_dec_ref(v_modules_2365_);
v_toImport_2384_ = lean_ctor_get(v___x_2383_, 0);
lean_inc_ref(v_toImport_2384_);
lean_dec(v___x_2383_);
v_isExported_2385_ = lean_ctor_get_uint8(v_toImport_2384_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2384_);
if (v_isExported_2385_ == 0)
{
goto v___jp_2368_;
}
else
{
lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; uint8_t v_tag_2399_; 
v___x_2386_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__14);
v___x_2387_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2386_);
lean_ctor_set(v___x_2387_, 1, v_c_2354_);
v___x_2388_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__16);
v___x_2389_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2389_, 0, v___x_2387_);
lean_ctor_set(v___x_2389_, 1, v___x_2388_);
v___x_2390_ = l_Lean_MessageData_ofName(v_mod_2367_);
lean_inc_ref(v___x_2390_);
v___x_2391_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2389_);
lean_ctor_set(v___x_2391_, 1, v___x_2390_);
v___x_2392_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__18);
v___x_2393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2393_, 0, v___x_2391_);
lean_ctor_set(v___x_2393_, 1, v___x_2392_);
v___x_2394_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2394_, 0, v___x_2393_);
lean_ctor_set(v___x_2394_, 1, v___x_2390_);
v___x_2395_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__20);
v___x_2396_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2394_);
lean_ctor_set(v___x_2396_, 1, v___x_2395_);
v___x_2397_ = l_Lean_MessageData_note(v___x_2396_);
v___x_2398_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2398_, 0, v_msg_2336_);
lean_ctor_set(v___x_2398_, 1, v___x_2397_);
v_tag_2399_ = 0;
struct lean_results_1 _res = {v___x_2398_, v_tag_2399_};
return _res;
}
}
}
else
{
lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; uint8_t v_tag_2410_; 
lean_dec_ref(v_modules_2365_);
lean_dec(v_val_2363_);
v___x_2400_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4);
v___x_2401_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2400_);
lean_ctor_set(v___x_2401_, 1, v_c_2354_);
v___x_2402_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__22);
v___x_2403_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2401_);
lean_ctor_set(v___x_2403_, 1, v___x_2402_);
v___x_2404_ = l_Lean_MessageData_ofName(v_mod_2367_);
v___x_2405_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2403_);
lean_ctor_set(v___x_2405_, 1, v___x_2404_);
v___x_2406_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__24);
v___x_2407_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2405_);
lean_ctor_set(v___x_2407_, 1, v___x_2406_);
v___x_2408_ = l_Lean_MessageData_note(v___x_2407_);
v___x_2409_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2409_, 0, v_msg_2336_);
lean_ctor_set(v___x_2409_, 1, v___x_2408_);
v_tag_2410_ = 0;
struct lean_results_1 _res = {v___x_2409_, v_tag_2410_};
return _res;
}
v___jp_2368_:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; uint8_t v_tag_2379_; 
v___x_2369_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__8);
v___x_2370_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2369_);
lean_ctor_set(v___x_2370_, 1, v_c_2354_);
v___x_2371_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__10);
v___x_2372_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2372_, 0, v___x_2370_);
lean_ctor_set(v___x_2372_, 1, v___x_2371_);
v___x_2373_ = l_Lean_MessageData_ofName(v_mod_2367_);
v___x_2374_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2374_, 0, v___x_2372_);
lean_ctor_set(v___x_2374_, 1, v___x_2373_);
v___x_2375_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__12);
v___x_2376_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2376_, 0, v___x_2374_);
lean_ctor_set(v___x_2376_, 1, v___x_2375_);
v___x_2377_ = l_Lean_MessageData_note(v___x_2376_);
v___x_2378_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2378_, 0, v_msg_2336_);
lean_ctor_set(v___x_2378_, 1, v___x_2377_);
v_tag_2379_ = 0;
struct lean_results_1 _res = {v___x_2378_, v_tag_2379_};
return _res;
}
}
else
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; uint8_t v_tag_2362_; 
lean_dec_ref(v_env_2342_);
lean_dec(v_declHint_2337_);
v___x_2356_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__4);
v___x_2357_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2357_, 0, v___x_2356_);
lean_ctor_set(v___x_2357_, 1, v_c_2354_);
v___x_2358_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___closed__6);
v___x_2359_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2359_, 0, v___x_2357_);
lean_ctor_set(v___x_2359_, 1, v___x_2358_);
v___x_2360_ = l_Lean_MessageData_note(v___x_2359_);
v___x_2361_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2361_, 0, v_msg_2336_);
lean_ctor_set(v___x_2361_, 1, v___x_2360_);
v_tag_2362_ = 0;
struct lean_results_1 _res = {v___x_2361_, v_tag_2362_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2411_; 
lean_dec_ref(v_env_2342_);
lean_dec(v_declHint_2337_);
v_tag_2411_ = 0;
struct lean_results_1 _res = {v_msg_2336_, v_tag_2411_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg___boxed(lean_object* v_msg_2412_, lean_object* v_declHint_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
lean_object* v_res_2416_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg(v_msg_2412_, v_declHint_2413_, v___y_2414_);
v_res_2416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2416_, 0, _res.v0);
}
lean_dec(v___y_2414_);
return v_res_2416_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26(lean_object* v_msg_2417_, lean_object* v_declHint_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_){
_start:
{
lean_object* v___y_2426_; uint8_t v___y_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; uint8_t v_tag_2430_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg(v_msg_2417_, v_declHint_2418_, v___y_2424_);
v___y_2426_ = _res.v0;
v___y_2427_ = _res.v1;
}
v___x_2428_ = l_Lean_unknownIdentifierMessageTag;
v___x_2429_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2428_);
lean_ctor_set(v___x_2429_, 1, v___y_2426_);
v_tag_2430_ = 0;
struct lean_results_1 _res = {v___x_2429_, v_tag_2430_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26___boxed(lean_object* v_msg_2431_, lean_object* v_declHint_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_){
_start:
{
lean_object* v_res_2440_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26(v_msg_2431_, v_declHint_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_, v___y_2438_);
v_res_2440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2440_, 0, _res.v0);
}
lean_dec(v___y_2438_);
lean_dec_ref(v___y_2437_);
lean_dec(v___y_2436_);
lean_dec_ref(v___y_2435_);
lean_dec(v___y_2434_);
lean_dec_ref(v___y_2433_);
return v_res_2440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___redArg(lean_object* v_ref_2441_, lean_object* v_msg_2442_, lean_object* v_declHint_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_){
_start:
{
lean_object* v___y_2451_; uint8_t v___y_2452_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26(v_msg_2442_, v_declHint_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_);
v___y_2451_ = _res.v0;
v___y_2452_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___redArg(v_ref_2441_, v___y_2451_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___redArg___boxed(lean_object* v_ref_2455_, lean_object* v_msg_2456_, lean_object* v_declHint_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_){
_start:
{
lean_object* v_res_2465_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___redArg(v_ref_2455_, v_msg_2456_, v_declHint_2457_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_);
v_res_2465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2465_, 0, _res.v0);
}
lean_dec(v___y_2463_);
lean_dec_ref(v___y_2462_);
lean_dec(v___y_2461_);
lean_dec_ref(v___y_2460_);
lean_dec(v___y_2459_);
lean_dec_ref(v___y_2458_);
lean_dec(v_ref_2455_);
return v_res_2465_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__1(void){
_start:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2467_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__0));
v___x_2468_ = l_Lean_stringToMessageData(v___x_2467_);
return v___x_2468_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg(lean_object* v_ref_2469_, lean_object* v_constName_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_){
_start:
{
lean_object* v___x_2478_; uint8_t v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2478_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___closed__1);
v___x_2479_ = 0;
lean_inc(v_constName_2470_);
v___x_2480_ = l_Lean_MessageData_ofConstName(v_constName_2470_, v___x_2479_);
v___x_2481_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2481_, 0, v___x_2478_);
lean_ctor_set(v___x_2481_, 1, v___x_2480_);
v___x_2482_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_2483_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2483_, 0, v___x_2481_);
lean_ctor_set(v___x_2483_, 1, v___x_2482_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___redArg(v_ref_2469_, v___x_2483_, v_constName_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg___boxed(lean_object* v_ref_2486_, lean_object* v_constName_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_){
_start:
{
lean_object* v_res_2495_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg(v_ref_2486_, v_constName_2487_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_);
v_res_2495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2495_, 0, _res.v0);
}
lean_dec(v___y_2493_);
lean_dec_ref(v___y_2492_);
lean_dec(v___y_2491_);
lean_dec_ref(v___y_2490_);
lean_dec(v___y_2489_);
lean_dec_ref(v___y_2488_);
lean_dec(v_ref_2486_);
return v_res_2495_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___redArg(lean_object* v_constName_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
lean_object* v_ref_2504_; 
v_ref_2504_ = lean_ctor_get(v___y_2501_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg(v_ref_2504_, v_constName_2496_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___redArg___boxed(lean_object* v_constName_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_){
_start:
{
lean_object* v_res_2515_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___redArg(v_constName_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v_res_2515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2515_, 0, _res.v0);
}
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec(v___y_2511_);
lean_dec_ref(v___y_2510_);
lean_dec(v___y_2509_);
lean_dec_ref(v___y_2508_);
return v_res_2515_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15(lean_object* v_constName_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_){
_start:
{
lean_object* v___x_2524_; lean_object* v_env_2525_; uint8_t v___x_2526_; lean_object* v___x_2527_; 
v___x_2524_ = lean_st_ref_get(v___y_2522_);
v_env_2525_ = lean_ctor_get(v___x_2524_, 0);
lean_inc_ref(v_env_2525_);
lean_dec(v___x_2524_);
v___x_2526_ = 0;
v___x_2527_ = l_Lean_Environment_findConstVal_x3f(v_env_2525_, v_constName_2516_, v___x_2526_);
lean_dec_ref(v_env_2525_);
if (!lean_is_scalar(v___x_2527_))
{
lean_object* v_val_2530_; uint8_t v_tag_2531_; 
lean_dec(v_constName_2516_);
v_val_2530_ = lean_ctor_get(v___x_2527_, 0);
lean_inc(v_val_2530_);
lean_dec_ref_known(v___x_2527_, 1);
v_tag_2531_ = 0;
struct lean_results_1 _res = {v_val_2530_, v_tag_2531_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___redArg(v_constName_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_, v___y_2521_, v___y_2522_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15___boxed(lean_object* v_constName_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_){
_start:
{
lean_object* v_res_2540_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15(v_constName_2532_, v___y_2533_, v___y_2534_, v___y_2535_, v___y_2536_, v___y_2537_, v___y_2538_);
v_res_2540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2540_, 0, _res.v0);
}
lean_dec(v___y_2538_);
lean_dec_ref(v___y_2537_);
lean_dec(v___y_2536_);
lean_dec_ref(v___y_2535_);
lean_dec(v___y_2534_);
lean_dec_ref(v___y_2533_);
return v_res_2540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13(lean_object* v_constName_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
lean_object* v___y_2549_; uint8_t v___y_2550_; 
lean_inc(v_constName_2541_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15(v_constName_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_);
v___y_2549_ = _res.v0;
v___y_2550_ = _res.v1;
}
if (v___y_2550_ == 0)
{
lean_object* v_levelParams_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; uint8_t v_tag_2555_; 
v_levelParams_2551_ = lean_ctor_get(v___y_2549_, 1);
lean_inc(v_levelParams_2551_);
lean_dec(v___y_2549_);
v___x_2552_ = lean_box(0);
v___x_2553_ = l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__16(v_levelParams_2551_, v___x_2552_);
v___x_2554_ = l_Lean_mkConst(v_constName_2541_, v___x_2553_);
v_tag_2555_ = 0;
struct lean_results_1 _res = {v___x_2554_, v_tag_2555_};
return _res;
}
else
{
uint8_t v_tag_2556_; 
lean_dec(v_constName_2541_);
v_tag_2556_ = 1;
struct lean_results_1 _res = {v___y_2549_, v_tag_2556_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13___boxed(lean_object* v_constName_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_){
_start:
{
lean_object* v_res_2565_; 
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13(v_constName_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_, v___y_2562_, v___y_2563_);
v_res_2565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2565_, 0, _res.v0);
}
lean_dec(v___y_2563_);
lean_dec_ref(v___y_2562_);
lean_dec(v___y_2561_);
lean_dec_ref(v___y_2560_);
lean_dec(v___y_2559_);
lean_dec_ref(v___y_2558_);
return v_res_2565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__0(uint8_t v___x_2566_, lean_object* v_declName_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_){
_start:
{
lean_object* v_ref_2575_; lean_object* v___y_2576_; uint8_t v___y_2577_; 
v_ref_2575_ = lean_ctor_get(v___y_2572_, 2);
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13(v_declName_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_);
v___y_2576_ = _res.v0;
v___y_2577_ = _res.v1;
}
if (v___y_2577_ == 0)
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; 
v___x_2578_ = lean_box(0);
lean_inc(v_ref_2575_);
v___x_2579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2579_, 0, v___x_2578_);
lean_ctor_set(v___x_2579_, 1, v_ref_2575_);
v___x_2580_ = lean_unsigned_to_nat(32u);
v___x_2581_ = lean_mk_empty_array_with_capacity(v___x_2580_);
lean_dec_ref(v___x_2581_);
v___x_2582_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__4);
v___x_2583_ = lean_box(0);
v___x_2584_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2584_, 0, v___x_2579_);
lean_ctor_set(v___x_2584_, 1, v___x_2582_);
lean_ctor_set(v___x_2584_, 2, v___x_2583_);
lean_ctor_set(v___x_2584_, 3, v___y_2576_);
lean_ctor_set_uint8(v___x_2584_, sizeof(void*)*4, v___x_2566_);
lean_ctor_set_uint8(v___x_2584_, sizeof(void*)*4 + 1, v___x_2566_);
v___x_2585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2584_);
return l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14(v___x_2585_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_);
}
else
{
uint8_t v_tag_2588_; 
v_tag_2588_ = 1;
struct lean_results_1 _res = {v___y_2576_, v_tag_2588_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__0___boxed(lean_object* v___x_2589_, lean_object* v_declName_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_){
_start:
{
uint8_t v___x_13992__boxed_2598_; lean_object* v_res_2599_; 
v___x_13992__boxed_2598_ = lean_unbox(v___x_2589_);
{
struct lean_results_1 _res = l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__0(v___x_13992__boxed_2598_, v_declName_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_);
v_res_2599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2599_, 0, _res.v0);
}
lean_dec(v___y_2596_);
lean_dec_ref(v___y_2595_);
lean_dec(v___y_2594_);
lean_dec_ref(v___y_2593_);
lean_dec(v___y_2592_);
lean_dec_ref(v___y_2591_);
return v_res_2599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__4(lean_object* v___f_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_){
_start:
{
lean_object* v___x_2608_; lean_object* v_env_2609_; lean_object* v___x_2610_; 
v___x_2608_ = lean_st_ref_get(v___y_2606_);
v_env_2609_ = lean_ctor_get(v___x_2608_, 0);
lean_inc_ref(v_env_2609_);
lean_dec(v___x_2608_);
v___x_2610_ = lean_apply_8(v___f_2600_, v_env_2609_, v___y_2601_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2610_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2610_);
lean_dec_ref(v___x_2610_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__4___boxed(lean_object* v___f_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_){
_start:
{
lean_object* v_res_2619_; 
{
struct lean_results_1 _res = l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__4(v___f_2611_, v___y_2612_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_);
v_res_2619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2619_, 0, _res.v0);
}
return v_res_2619_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2620_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0);
v___x_2621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2621_, 0, v___x_2620_);
return v___x_2621_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg(){
_start:
{
lean_object* v___x_2623_; 
v___x_2623_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg___closed__0);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg___boxed(lean_object* v___dummy_2624_){
_start:
{
lean_object* v_res_2625_; 
v_res_2625_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg();
return v_res_2625_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0(void){
_start:
{
lean_object* v___x_2626_; lean_object* v___x_2627_; 
v___x_2626_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__0___closed__0);
v___x_2627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2627_, 0, v___x_2626_);
return v___x_2627_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1(void){
_start:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; 
v___x_2628_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0);
v___x_2629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2628_);
lean_ctor_set(v___x_2629_, 1, v___x_2628_);
return v___x_2629_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2(void){
_start:
{
lean_object* v___x_2630_; 
v___x_2630_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17___redArg();
return v___x_2630_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__3(void){
_start:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___x_2631_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0);
v___x_2632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2631_);
lean_ctor_set(v___x_2632_, 1, v___x_2631_);
return v___x_2632_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__4(void){
_start:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
v___x_2633_ = lean_unsigned_to_nat(0u);
v___x_2634_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0);
v___x_2635_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2635_, 0, v___x_2634_);
lean_ctor_set(v___x_2635_, 1, v___x_2634_);
lean_ctor_set(v___x_2635_, 2, v___x_2633_);
return v___x_2635_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5(void){
_start:
{
lean_object* v___x_2636_; 
v___x_2636_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10___redArg();
return v___x_2636_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__6(void){
_start:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; 
v___x_2637_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5);
v___x_2638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2637_);
lean_ctor_set(v___x_2638_, 1, v___x_2637_);
return v___x_2638_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7(void){
_start:
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v___x_2639_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5);
v___x_2640_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__6, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__6);
v___x_2641_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__4, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__4);
v___x_2642_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__3, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__3);
v___x_2643_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__0);
v___x_2644_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2);
v___x_2645_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2645_, 0, v___x_2644_);
lean_ctor_set(v___x_2645_, 1, v___x_2643_);
lean_ctor_set(v___x_2645_, 2, v___x_2642_);
lean_ctor_set(v___x_2645_, 3, v___x_2643_);
lean_ctor_set(v___x_2645_, 4, v___x_2643_);
lean_ctor_set(v___x_2645_, 5, v___x_2643_);
lean_ctor_set(v___x_2645_, 6, v___x_2641_);
lean_ctor_set(v___x_2645_, 7, v___x_2640_);
lean_ctor_set(v___x_2645_, 8, v___x_2639_);
return v___x_2645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg(lean_object* v_env_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_){
_start:
{
lean_object* v___x_2650_; lean_object* v_nextMacroScope_2651_; lean_object* v_ngen_2652_; lean_object* v_auxDeclNGen_2653_; lean_object* v_traceState_2654_; lean_object* v_recordedDeps_2655_; lean_object* v_messages_2656_; lean_object* v_infoState_2657_; lean_object* v_snapshotTasks_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_2684_; 
v___x_2650_ = lean_st_ref_take(v___y_2648_);
v_nextMacroScope_2651_ = lean_ctor_get(v___x_2650_, 1);
v_ngen_2652_ = lean_ctor_get(v___x_2650_, 2);
v_auxDeclNGen_2653_ = lean_ctor_get(v___x_2650_, 3);
v_traceState_2654_ = lean_ctor_get(v___x_2650_, 4);
v_recordedDeps_2655_ = lean_ctor_get(v___x_2650_, 6);
v_messages_2656_ = lean_ctor_get(v___x_2650_, 7);
v_infoState_2657_ = lean_ctor_get(v___x_2650_, 8);
v_snapshotTasks_2658_ = lean_ctor_get(v___x_2650_, 9);
v_isSharedCheck_2684_ = !lean_is_exclusive(v___x_2650_);
if (v_isSharedCheck_2684_ == 0)
{
lean_object* v_unused_2685_; lean_object* v_unused_2686_; 
v_unused_2685_ = lean_ctor_get(v___x_2650_, 5);
lean_dec(v_unused_2685_);
v_unused_2686_ = lean_ctor_get(v___x_2650_, 0);
lean_dec(v_unused_2686_);
v___x_2660_ = v___x_2650_;
v_isShared_2661_ = v_isSharedCheck_2684_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_snapshotTasks_2658_);
lean_inc(v_infoState_2657_);
lean_inc(v_messages_2656_);
lean_inc(v_recordedDeps_2655_);
lean_inc(v_traceState_2654_);
lean_inc(v_auxDeclNGen_2653_);
lean_inc(v_ngen_2652_);
lean_inc(v_nextMacroScope_2651_);
lean_dec(v___x_2650_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_2684_;
goto v_resetjp_2659_;
}
v_resetjp_2659_:
{
lean_object* v___x_2662_; lean_object* v___x_2664_; 
v___x_2662_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1);
if (v_isShared_2661_ == 0)
{
lean_ctor_set(v___x_2660_, 5, v___x_2662_);
lean_ctor_set(v___x_2660_, 0, v_env_2646_);
v___x_2664_ = v___x_2660_;
goto v_reusejp_2663_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v_env_2646_);
lean_ctor_set(v_reuseFailAlloc_2683_, 1, v_nextMacroScope_2651_);
lean_ctor_set(v_reuseFailAlloc_2683_, 2, v_ngen_2652_);
lean_ctor_set(v_reuseFailAlloc_2683_, 3, v_auxDeclNGen_2653_);
lean_ctor_set(v_reuseFailAlloc_2683_, 4, v_traceState_2654_);
lean_ctor_set(v_reuseFailAlloc_2683_, 5, v___x_2662_);
lean_ctor_set(v_reuseFailAlloc_2683_, 6, v_recordedDeps_2655_);
lean_ctor_set(v_reuseFailAlloc_2683_, 7, v_messages_2656_);
lean_ctor_set(v_reuseFailAlloc_2683_, 8, v_infoState_2657_);
lean_ctor_set(v_reuseFailAlloc_2683_, 9, v_snapshotTasks_2658_);
v___x_2664_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2663_;
}
v_reusejp_2663_:
{
lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v_mctx_2667_; lean_object* v_zetaDeltaFVarIds_2668_; lean_object* v_postponed_2669_; lean_object* v_diag_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2681_; 
v___x_2665_ = lean_st_ref_put(v___y_2648_, v___x_2664_);
v___x_2666_ = lean_st_ref_take(v___y_2647_);
v_mctx_2667_ = lean_ctor_get(v___x_2666_, 0);
v_zetaDeltaFVarIds_2668_ = lean_ctor_get(v___x_2666_, 2);
v_postponed_2669_ = lean_ctor_get(v___x_2666_, 3);
v_diag_2670_ = lean_ctor_get(v___x_2666_, 4);
v_isSharedCheck_2681_ = !lean_is_exclusive(v___x_2666_);
if (v_isSharedCheck_2681_ == 0)
{
lean_object* v_unused_2682_; 
v_unused_2682_ = lean_ctor_get(v___x_2666_, 1);
lean_dec(v_unused_2682_);
v___x_2672_ = v___x_2666_;
v_isShared_2673_ = v_isSharedCheck_2681_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_diag_2670_);
lean_inc(v_postponed_2669_);
lean_inc(v_zetaDeltaFVarIds_2668_);
lean_inc(v_mctx_2667_);
lean_dec(v___x_2666_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2681_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2677_; 
v___x_2674_ = lean_box(0);
v___x_2675_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7);
if (v_isShared_2673_ == 0)
{
lean_ctor_set(v___x_2672_, 1, v___x_2675_);
v___x_2677_ = v___x_2672_;
goto v_reusejp_2676_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v_mctx_2667_);
lean_ctor_set(v_reuseFailAlloc_2680_, 1, v___x_2675_);
lean_ctor_set(v_reuseFailAlloc_2680_, 2, v_zetaDeltaFVarIds_2668_);
lean_ctor_set(v_reuseFailAlloc_2680_, 3, v_postponed_2669_);
lean_ctor_set(v_reuseFailAlloc_2680_, 4, v_diag_2670_);
v___x_2677_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2676_;
}
v_reusejp_2676_:
{
lean_object* v___x_2678_; uint8_t v_tag_2679_; 
v___x_2678_ = lean_st_ref_put(v___y_2647_, v___x_2677_);
v_tag_2679_ = 0;
struct lean_results_1 _res = {v___x_2674_, v_tag_2679_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___boxed(lean_object* v_env_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_){
_start:
{
lean_object* v_res_2691_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg(v_env_2687_, v___y_2688_, v___y_2689_);
v_res_2691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2691_, 0, _res.v0);
}
lean_dec(v___y_2689_);
lean_dec(v___y_2688_);
return v_res_2691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___redArg(lean_object* v_env_2692_, lean_object* v_x_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
lean_object* v___x_2701_; lean_object* v_env_2702_; lean_object* v_a_2704_; lean_object* v___y_2708_; uint8_t v___y_2709_; lean_object* v___x_2710_; 
v___x_2701_ = lean_st_ref_get(v___y_2699_);
v_env_2702_ = lean_ctor_get(v___x_2701_, 0);
lean_inc_ref(v_env_2702_);
lean_dec(v___x_2701_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg(v_env_2692_, v___y_2697_, v___y_2699_);
v___y_2708_ = _res.v0;
v___y_2709_ = _res.v1;
}
lean_dec(v___y_2708_);
lean_inc(v___y_2699_);
lean_inc_ref(v___y_2698_);
lean_inc(v___y_2697_);
lean_inc_ref(v___y_2696_);
lean_inc(v___y_2695_);
lean_inc_ref(v___y_2694_);
v___x_2710_ = lean_apply_7(v_x_2693_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, lean_box(0));
if (lean_ptr_tag(v___x_2710_) == 0)
{
lean_object* v_a_2711_; lean_object* v___y_2712_; uint8_t v___y_2713_; uint8_t v_tag_2714_; 
v_a_2711_ = lean_ctor_get(v___x_2710_, 0);
lean_inc(v_a_2711_);
lean_dec_ref_known(v___x_2710_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg(v_env_2702_, v___y_2697_, v___y_2699_);
v___y_2712_ = _res.v0;
v___y_2713_ = _res.v1;
}
lean_dec(v___y_2712_);
v_tag_2714_ = 0;
struct lean_results_1 _res = {v_a_2711_, v_tag_2714_};
return _res;
}
else
{
lean_object* v_a_2715_; 
v_a_2715_ = lean_ctor_get(v___x_2710_, 0);
lean_inc(v_a_2715_);
lean_dec_ref_known(v___x_2710_, 1);
v_a_2704_ = v_a_2715_;
goto v___jp_2703_;
}
v___jp_2703_:
{
lean_object* v___y_2705_; uint8_t v___y_2706_; uint8_t v_tag_2707_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg(v_env_2702_, v___y_2697_, v___y_2699_);
v___y_2705_ = _res.v0;
v___y_2706_ = _res.v1;
}
lean_dec(v___y_2705_);
v_tag_2707_ = 1;
struct lean_results_1 _res = {v_a_2704_, v_tag_2707_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___redArg___boxed(lean_object* v_env_2716_, lean_object* v_x_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
lean_object* v_res_2725_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___redArg(v_env_2716_, v_x_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v_res_2725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2725_, 0, _res.v0);
}
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
lean_dec(v___y_2721_);
lean_dec_ref(v___y_2720_);
lean_dec(v___y_2719_);
lean_dec_ref(v___y_2718_);
return v_res_2725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__1(lean_object* v_declName_2726_, lean_object* v_env_2727_, lean_object* v_addInfo_2728_, lean_object* v_____r_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_){
_start:
{
lean_object* v___x_2737_; 
v___x_2737_ = l_Lean_privateToUserName_x3f(v_declName_2726_);
if (!lean_is_scalar(v___x_2737_))
{
lean_object* v_val_2740_; uint8_t v___x_2741_; uint8_t v___x_2742_; 
v_val_2740_ = lean_ctor_get(v___x_2737_, 0);
lean_inc(v_val_2740_);
lean_dec_ref_known(v___x_2737_, 1);
v___x_2741_ = 1;
v___x_2742_ = l_Lean_Environment_contains(v_env_2727_, v_val_2740_, v___x_2741_);
if (v___x_2742_ == 0)
{
lean_object* v___x_2743_; uint8_t v_tag_2744_; 
lean_dec(v_val_2740_);
lean_dec_ref(v_addInfo_2728_);
v___x_2743_ = lean_box(0);
v_tag_2744_ = 0;
struct lean_results_1 _res = {v___x_2743_, v_tag_2744_};
return _res;
}
else
{
lean_object* v___x_2745_; 
lean_inc(v___y_2735_);
lean_inc_ref(v___y_2734_);
lean_inc(v___y_2733_);
lean_inc_ref(v___y_2732_);
lean_inc(v___y_2731_);
lean_inc_ref(v___y_2730_);
lean_inc(v_val_2740_);
v___x_2745_ = lean_apply_8(v_addInfo_2728_, v_val_2740_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, lean_box(0));
if (lean_ptr_tag(v___x_2745_) == 0)
{
lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; 
lean_dec_ref_known(v___x_2745_, 1);
v___x_2746_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__1);
v___x_2747_ = l_Lean_MessageData_ofConstName(v_val_2740_, v___x_2741_);
v___x_2748_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2748_, 0, v___x_2746_);
lean_ctor_set(v___x_2748_, 1, v___x_2747_);
v___x_2749_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_2750_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2750_, 0, v___x_2748_);
lean_ctor_set(v___x_2750_, 1, v___x_2749_);
return l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_2750_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_);
}
else
{
lean_dec(v_val_2740_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2745_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2745_);
lean_dec_ref(v___x_2745_);
return _res;
}
}
}
else
{
lean_object* v___x_2738_; uint8_t v_tag_2739_; 
lean_dec_ref(v_addInfo_2728_);
v___x_2738_ = lean_box(0);
v_tag_2739_ = 0;
struct lean_results_1 _res = {v___x_2738_, v_tag_2739_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__1___boxed(lean_object* v_declName_2753_, lean_object* v_env_2754_, lean_object* v_addInfo_2755_, lean_object* v_____r_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_){
_start:
{
lean_object* v_res_2764_; 
{
struct lean_results_1 _res = l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__1(v_declName_2753_, v_env_2754_, v_addInfo_2755_, v_____r_2756_, v___y_2757_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_);
v_res_2764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2764_, 0, _res.v0);
}
lean_dec(v___y_2762_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2760_);
lean_dec_ref(v___y_2759_);
lean_dec(v___y_2758_);
lean_dec_ref(v___y_2757_);
lean_dec_ref(v_env_2754_);
return v_res_2764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__5(lean_object* v_addInfo_2765_, lean_object* v_declName_2766_, uint8_t v___x_2767_, uint8_t v___x_2768_, lean_object* v___f_2769_, lean_object* v_env_2770_, lean_object* v___f_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_){
_start:
{
lean_object* v___x_2779_; 
lean_inc(v___y_2777_);
lean_inc_ref(v___y_2776_);
lean_inc(v___y_2775_);
lean_inc_ref(v___y_2774_);
lean_inc(v___y_2773_);
lean_inc_ref(v___y_2772_);
lean_inc(v_declName_2766_);
v___x_2779_ = lean_apply_8(v_addInfo_2765_, v_declName_2766_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_, lean_box(0));
if (lean_ptr_tag(v___x_2779_) == 0)
{
lean_object* v___x_2780_; 
lean_dec_ref_known(v___x_2779_, 1);
lean_inc(v_declName_2766_);
v___x_2780_ = l_Lean_privateToUserName_x3f(v_declName_2766_);
if (!lean_is_scalar(v___x_2780_))
{
lean_object* v_val_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___y_2794_; uint8_t v___y_2795_; 
lean_dec(v_declName_2766_);
v_val_2788_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_val_2788_);
lean_dec_ref_known(v___x_2780_, 1);
v___x_2789_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__11___closed__1);
v___x_2790_ = l_Lean_MessageData_ofConstName(v_val_2788_, v___x_2767_);
v___x_2791_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2791_, 0, v___x_2789_);
lean_ctor_set(v___x_2791_, 1, v___x_2790_);
v___x_2792_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_2793_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___x_2791_);
lean_ctor_set(v___x_2793_, 1, v___x_2792_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_2793_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_);
v___y_2794_ = _res.v0;
v___y_2795_ = _res.v1;
}
lean_dec(v___y_2777_);
lean_dec_ref(v___y_2776_);
lean_dec(v___y_2775_);
lean_dec_ref(v___y_2774_);
lean_dec(v___y_2773_);
lean_dec_ref(v___y_2772_);
struct lean_results_1 _res = {v___y_2794_, v___y_2795_};
return _res;
}
else
{
lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___y_2786_; uint8_t v___y_2787_; 
v___x_2781_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_2782_ = l_Lean_MessageData_ofConstName(v_declName_2766_, v___x_2767_);
v___x_2783_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2781_);
lean_ctor_set(v___x_2783_, 1, v___x_2782_);
v___x_2784_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_2785_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2783_);
lean_ctor_set(v___x_2785_, 1, v___x_2784_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_2785_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_);
v___y_2786_ = _res.v0;
v___y_2787_ = _res.v1;
}
lean_dec(v___y_2777_);
lean_dec_ref(v___y_2776_);
lean_dec(v___y_2775_);
lean_dec_ref(v___y_2774_);
lean_dec(v___y_2773_);
lean_dec_ref(v___y_2772_);
struct lean_results_1 _res = {v___y_2786_, v___y_2787_};
return _res;
}
}
else
{
lean_dec(v___y_2777_);
lean_dec_ref(v___y_2776_);
lean_dec(v___y_2775_);
lean_dec_ref(v___y_2774_);
lean_dec(v___y_2773_);
lean_dec_ref(v___y_2772_);
lean_dec(v_declName_2766_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2779_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2779_);
lean_dec_ref(v___x_2779_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__5___boxed(lean_object* v_addInfo_2796_, lean_object* v_declName_2797_, lean_object* v___x_2798_, lean_object* v___x_2799_, lean_object* v___f_2800_, lean_object* v_env_2801_, lean_object* v___f_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_){
_start:
{
uint8_t v___x_14364__boxed_2810_; uint8_t v___x_14365__boxed_2811_; lean_object* v_res_2812_; 
v___x_14364__boxed_2810_ = lean_unbox(v___x_2798_);
v___x_14365__boxed_2811_ = lean_unbox(v___x_2799_);
{
struct lean_results_1 _res = l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__5(v_addInfo_2796_, v_declName_2797_, v___x_14364__boxed_2810_, v___x_14365__boxed_2811_, v___f_2800_, v_env_2801_, v___f_2802_, v___y_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_);
v_res_2812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2812_, 0, _res.v0);
}
lean_dec_ref(v___f_2802_);
lean_dec_ref(v_env_2801_);
lean_dec_ref(v___f_2800_);
return v_res_2812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8(lean_object* v_declName_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_){
_start:
{
lean_object* v___x_2824_; lean_object* v_env_2825_; uint8_t v___x_2826_; lean_object* v_addInfo_2827_; lean_object* v_env_2828_; lean_object* v___f_2829_; lean_object* v___f_2830_; lean_object* v___x_2831_; lean_object* v___f_2832_; uint8_t v___x_2833_; uint8_t v___x_2834_; 
v___x_2824_ = lean_st_ref_get(v___y_2822_);
v_env_2825_ = lean_ctor_get(v___x_2824_, 0);
lean_inc_ref(v_env_2825_);
lean_dec(v___x_2824_);
v___x_2826_ = 0;
v_addInfo_2827_ = ((lean_object*)(l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___closed__0));
v_env_2828_ = l_Lean_Environment_setExporting(v_env_2825_, v___x_2826_);
lean_inc_ref_n(v_env_2828_, 3);
lean_inc_n(v_declName_2816_, 3);
v___f_2829_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__1___boxed), 11, 3);
lean_closure_set(v___f_2829_, 0, v_declName_2816_);
lean_closure_set(v___f_2829_, 1, v_env_2828_);
lean_closure_set(v___f_2829_, 2, v_addInfo_2827_);
v___f_2830_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__2___boxed), 12, 4);
lean_closure_set(v___f_2830_, 0, v_env_2828_);
lean_closure_set(v___f_2830_, 1, v_declName_2816_);
lean_closure_set(v___f_2830_, 2, v___f_2829_);
lean_closure_set(v___f_2830_, 3, v_addInfo_2827_);
v___x_2831_ = lean_box(v___x_2826_);
lean_inc_ref(v___f_2830_);
v___f_2832_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__3___boxed), 12, 4);
lean_closure_set(v___f_2832_, 0, v_declName_2816_);
lean_closure_set(v___f_2832_, 1, v___x_2831_);
lean_closure_set(v___f_2832_, 2, v___f_2830_);
lean_closure_set(v___f_2832_, 3, v_env_2828_);
v___x_2833_ = 1;
v___x_2834_ = l_Lean_Environment_contains(v_env_2828_, v_declName_2816_, v___x_2833_);
if (v___x_2834_ == 0)
{
lean_object* v___f_2835_; 
lean_dec_ref(v___f_2830_);
lean_dec(v_declName_2816_);
v___f_2835_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__4___boxed), 8, 1);
lean_closure_set(v___f_2835_, 0, v___f_2832_);
return l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___redArg(v_env_2828_, v___f_2835_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_);
}
else
{
lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___f_2840_; 
v___x_2838_ = lean_box(v___x_2833_);
v___x_2839_ = lean_box(v___x_2826_);
lean_inc_ref(v_env_2828_);
v___f_2840_ = lean_alloc_closure((void*)(l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___lam__5___boxed), 14, 7);
lean_closure_set(v___f_2840_, 0, v_addInfo_2827_);
lean_closure_set(v___f_2840_, 1, v_declName_2816_);
lean_closure_set(v___f_2840_, 2, v___x_2838_);
lean_closure_set(v___f_2840_, 3, v___x_2839_);
lean_closure_set(v___f_2840_, 4, v___f_2830_);
lean_closure_set(v___f_2840_, 5, v_env_2828_);
lean_closure_set(v___f_2840_, 6, v___f_2832_);
return l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___redArg(v_env_2828_, v___f_2840_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8___boxed(lean_object* v_declName_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_){
_start:
{
lean_object* v_res_2851_; 
{
struct lean_results_1 _res = l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8(v_declName_2843_, v___y_2844_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_, v___y_2849_);
v_res_2851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2851_, 0, _res.v0);
}
lean_dec(v___y_2849_);
lean_dec_ref(v___y_2848_);
lean_dec(v___y_2847_);
lean_dec_ref(v___y_2846_);
lean_dec(v___y_2845_);
lean_dec_ref(v___y_2844_);
return v_res_2851_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4(lean_object* v_modifiers_2852_, lean_object* v_declName_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_){
_start:
{
lean_object* v_declName_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___x_2911_; lean_object* v_env_2912_; uint8_t v_visibility_2913_; uint8_t v___x_2914_; 
v___x_2911_ = lean_st_ref_get(v___y_2859_);
v_env_2912_ = lean_ctor_get(v___x_2911_, 0);
lean_inc_ref(v_env_2912_);
lean_dec(v___x_2911_);
v_visibility_2913_ = lean_ctor_get_uint8(v_modifiers_2852_, sizeof(void*)*3);
v___x_2914_ = l_Lean_Elab_Visibility_isInferredPublic(v_env_2912_, v_visibility_2913_);
lean_dec_ref(v_env_2912_);
if (v___x_2914_ == 0)
{
lean_object* v___x_2915_; lean_object* v_env_2916_; lean_object* v_declName_2917_; 
v___x_2915_ = lean_st_ref_get(v___y_2859_);
v_env_2916_ = lean_ctor_get(v___x_2915_, 0);
lean_inc_ref(v_env_2916_);
lean_dec(v___x_2915_);
v_declName_2917_ = l_Lean_mkPrivateName(v_env_2916_, v_declName_2853_);
lean_dec_ref(v_env_2916_);
v_declName_2862_ = v_declName_2917_;
v___y_2863_ = v___y_2854_;
v___y_2864_ = v___y_2855_;
v___y_2865_ = v___y_2856_;
v___y_2866_ = v___y_2857_;
v___y_2867_ = v___y_2858_;
v___y_2868_ = v___y_2859_;
goto v___jp_2861_;
}
else
{
v_declName_2862_ = v_declName_2853_;
v___y_2863_ = v___y_2854_;
v___y_2864_ = v___y_2855_;
v___y_2865_ = v___y_2856_;
v___y_2866_ = v___y_2857_;
v___y_2867_ = v___y_2858_;
v___y_2868_ = v___y_2859_;
goto v___jp_2861_;
}
v___jp_2861_:
{
lean_object* v___y_2869_; uint8_t v___y_2870_; 
lean_inc(v_declName_2862_);
{
struct lean_results_1 _res = l_Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8(v_declName_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_, v___y_2868_);
v___y_2869_ = _res.v0;
v___y_2870_ = _res.v1;
}
if (v___y_2870_ == 0)
{
uint8_t v_isProtected_2871_; 
lean_dec(v___y_2869_);
v_isProtected_2871_ = lean_ctor_get_uint8(v_modifiers_2852_, sizeof(void*)*3 + 1);
if (v_isProtected_2871_ == 0)
{
uint8_t v_tag_2872_; 
v_tag_2872_ = 0;
struct lean_results_1 _res = {v_declName_2862_, v_tag_2872_};
return _res;
}
else
{
lean_object* v___x_2873_; lean_object* v_env_2874_; lean_object* v_nextMacroScope_2875_; lean_object* v_ngen_2876_; lean_object* v_auxDeclNGen_2877_; lean_object* v_traceState_2878_; lean_object* v_recordedDeps_2879_; lean_object* v_messages_2880_; lean_object* v_infoState_2881_; lean_object* v_snapshotTasks_2882_; lean_object* v___x_2884_; uint8_t v_isShared_2885_; uint8_t v_isSharedCheck_2908_; 
v___x_2873_ = lean_st_ref_take(v___y_2868_);
v_env_2874_ = lean_ctor_get(v___x_2873_, 0);
v_nextMacroScope_2875_ = lean_ctor_get(v___x_2873_, 1);
v_ngen_2876_ = lean_ctor_get(v___x_2873_, 2);
v_auxDeclNGen_2877_ = lean_ctor_get(v___x_2873_, 3);
v_traceState_2878_ = lean_ctor_get(v___x_2873_, 4);
v_recordedDeps_2879_ = lean_ctor_get(v___x_2873_, 6);
v_messages_2880_ = lean_ctor_get(v___x_2873_, 7);
v_infoState_2881_ = lean_ctor_get(v___x_2873_, 8);
v_snapshotTasks_2882_ = lean_ctor_get(v___x_2873_, 9);
v_isSharedCheck_2908_ = !lean_is_exclusive(v___x_2873_);
if (v_isSharedCheck_2908_ == 0)
{
lean_object* v_unused_2909_; 
v_unused_2909_ = lean_ctor_get(v___x_2873_, 5);
lean_dec(v_unused_2909_);
v___x_2884_ = v___x_2873_;
v_isShared_2885_ = v_isSharedCheck_2908_;
goto v_resetjp_2883_;
}
else
{
lean_inc(v_snapshotTasks_2882_);
lean_inc(v_infoState_2881_);
lean_inc(v_messages_2880_);
lean_inc(v_recordedDeps_2879_);
lean_inc(v_traceState_2878_);
lean_inc(v_auxDeclNGen_2877_);
lean_inc(v_ngen_2876_);
lean_inc(v_nextMacroScope_2875_);
lean_inc(v_env_2874_);
lean_dec(v___x_2873_);
v___x_2884_ = lean_box(0);
v_isShared_2885_ = v_isSharedCheck_2908_;
goto v_resetjp_2883_;
}
v_resetjp_2883_:
{
lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2889_; 
lean_inc(v_declName_2862_);
v___x_2886_ = l_Lean_addProtected(v_env_2874_, v_declName_2862_);
v___x_2887_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__1);
if (v_isShared_2885_ == 0)
{
lean_ctor_set(v___x_2884_, 5, v___x_2887_);
lean_ctor_set(v___x_2884_, 0, v___x_2886_);
v___x_2889_ = v___x_2884_;
goto v_reusejp_2888_;
}
else
{
lean_object* v_reuseFailAlloc_2907_; 
v_reuseFailAlloc_2907_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2907_, 0, v___x_2886_);
lean_ctor_set(v_reuseFailAlloc_2907_, 1, v_nextMacroScope_2875_);
lean_ctor_set(v_reuseFailAlloc_2907_, 2, v_ngen_2876_);
lean_ctor_set(v_reuseFailAlloc_2907_, 3, v_auxDeclNGen_2877_);
lean_ctor_set(v_reuseFailAlloc_2907_, 4, v_traceState_2878_);
lean_ctor_set(v_reuseFailAlloc_2907_, 5, v___x_2887_);
lean_ctor_set(v_reuseFailAlloc_2907_, 6, v_recordedDeps_2879_);
lean_ctor_set(v_reuseFailAlloc_2907_, 7, v_messages_2880_);
lean_ctor_set(v_reuseFailAlloc_2907_, 8, v_infoState_2881_);
lean_ctor_set(v_reuseFailAlloc_2907_, 9, v_snapshotTasks_2882_);
v___x_2889_ = v_reuseFailAlloc_2907_;
goto v_reusejp_2888_;
}
v_reusejp_2888_:
{
lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v_mctx_2892_; lean_object* v_zetaDeltaFVarIds_2893_; lean_object* v_postponed_2894_; lean_object* v_diag_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2905_; 
v___x_2890_ = lean_st_ref_put(v___y_2868_, v___x_2889_);
v___x_2891_ = lean_st_ref_take(v___y_2866_);
v_mctx_2892_ = lean_ctor_get(v___x_2891_, 0);
v_zetaDeltaFVarIds_2893_ = lean_ctor_get(v___x_2891_, 2);
v_postponed_2894_ = lean_ctor_get(v___x_2891_, 3);
v_diag_2895_ = lean_ctor_get(v___x_2891_, 4);
v_isSharedCheck_2905_ = !lean_is_exclusive(v___x_2891_);
if (v_isSharedCheck_2905_ == 0)
{
lean_object* v_unused_2906_; 
v_unused_2906_ = lean_ctor_get(v___x_2891_, 1);
lean_dec(v_unused_2906_);
v___x_2897_ = v___x_2891_;
v_isShared_2898_ = v_isSharedCheck_2905_;
goto v_resetjp_2896_;
}
else
{
lean_inc(v_diag_2895_);
lean_inc(v_postponed_2894_);
lean_inc(v_zetaDeltaFVarIds_2893_);
lean_inc(v_mctx_2892_);
lean_dec(v___x_2891_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2905_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v___x_2899_; lean_object* v___x_2901_; 
v___x_2899_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__7);
if (v_isShared_2898_ == 0)
{
lean_ctor_set(v___x_2897_, 1, v___x_2899_);
v___x_2901_ = v___x_2897_;
goto v_reusejp_2900_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v_mctx_2892_);
lean_ctor_set(v_reuseFailAlloc_2904_, 1, v___x_2899_);
lean_ctor_set(v_reuseFailAlloc_2904_, 2, v_zetaDeltaFVarIds_2893_);
lean_ctor_set(v_reuseFailAlloc_2904_, 3, v_postponed_2894_);
lean_ctor_set(v_reuseFailAlloc_2904_, 4, v_diag_2895_);
v___x_2901_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2900_;
}
v_reusejp_2900_:
{
lean_object* v___x_2902_; uint8_t v_tag_2903_; 
v___x_2902_ = lean_st_ref_put(v___y_2866_, v___x_2901_);
v_tag_2903_ = 0;
struct lean_results_1 _res = {v_declName_2862_, v_tag_2903_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2910_; 
lean_dec(v_declName_2862_);
v_tag_2910_ = 1;
struct lean_results_1 _res = {v___y_2869_, v_tag_2910_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4___boxed(lean_object* v_modifiers_2918_, lean_object* v_declName_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_){
_start:
{
lean_object* v_res_2927_; 
{
struct lean_results_1 _res = l_Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4(v_modifiers_2918_, v_declName_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_);
v_res_2927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2927_, 0, _res.v0);
}
lean_dec(v___y_2925_);
lean_dec_ref(v___y_2924_);
lean_dec(v___y_2923_);
lean_dec_ref(v___y_2922_);
lean_dec(v___y_2921_);
lean_dec_ref(v___y_2920_);
lean_dec_ref(v_modifiers_2918_);
return v_res_2927_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3_spec__6(lean_object* v_pre_2928_, lean_object* v_declName_2929_, lean_object* v_as_2930_, size_t v_sz_2931_, size_t v_i_2932_, lean_object* v_b_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
lean_object* v_a_2942_; uint8_t v___x_2947_; 
v___x_2947_ = lean_usize_dec_lt(v_i_2932_, v_sz_2931_);
if (v___x_2947_ == 0)
{
uint8_t v_tag_2948_; 
lean_dec(v_declName_2929_);
lean_dec(v_pre_2928_);
v_tag_2948_ = 0;
struct lean_results_1 _res = {v_b_2933_, v_tag_2948_};
return _res;
}
else
{
lean_object* v___x_2949_; lean_object* v_a_2950_; lean_object* v___x_2951_; uint8_t v___x_2952_; 
v___x_2949_ = lean_box(0);
v_a_2950_ = lean_array_uget_borrowed(v_as_2930_, v_i_2932_);
lean_inc(v_a_2950_);
lean_inc(v_pre_2928_);
v___x_2951_ = l_Lean_Name_append(v_pre_2928_, v_a_2950_);
v___x_2952_ = lean_name_eq(v___x_2951_, v_declName_2929_);
lean_dec(v___x_2951_);
if (v___x_2952_ == 0)
{
v_a_2942_ = v___x_2949_;
goto v___jp_2941_;
}
else
{
lean_object* v___x_2953_; uint8_t v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___y_2967_; uint8_t v___y_2968_; 
v___x_2953_ = lean_obj_once(&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1, &l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1_once, _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1);
v___x_2954_ = 0;
lean_inc(v_declName_2929_);
v___x_2955_ = l_Lean_MessageData_ofConstName(v_declName_2929_, v___x_2954_);
v___x_2956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2956_, 0, v___x_2953_);
lean_ctor_set(v___x_2956_, 1, v___x_2955_);
v___x_2957_ = lean_obj_once(&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3, &l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3_once, _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__3);
v___x_2958_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2956_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
lean_inc(v_pre_2928_);
v___x_2959_ = l_Lean_MessageData_ofName(v_pre_2928_);
v___x_2960_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set(v___x_2960_, 1, v___x_2959_);
v___x_2961_ = lean_obj_once(&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5, &l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5_once, _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__5);
v___x_2962_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2960_);
lean_ctor_set(v___x_2962_, 1, v___x_2961_);
lean_inc(v_a_2950_);
v___x_2963_ = l_Lean_MessageData_ofName(v_a_2950_);
v___x_2964_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2964_, 0, v___x_2962_);
lean_ctor_set(v___x_2964_, 1, v___x_2963_);
v___x_2965_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_2966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2964_);
lean_ctor_set(v___x_2966_, 1, v___x_2965_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_2966_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
v___y_2967_ = _res.v0;
v___y_2968_ = _res.v1;
}
if (v___y_2968_ == 0)
{
lean_dec(v___y_2967_);
v_a_2942_ = v___x_2949_;
goto v___jp_2941_;
}
else
{
lean_dec(v_declName_2929_);
lean_dec(v_pre_2928_);
struct lean_results_1 _res = {v___y_2967_, v___y_2968_};
return _res;
}
}
}
v___jp_2941_:
{
size_t v___x_2943_; size_t v___x_2944_; 
v___x_2943_ = ((size_t)1ULL);
v___x_2944_ = lean_usize_add(v_i_2932_, v___x_2943_);
v_i_2932_ = v___x_2944_;
v_b_2933_ = v_a_2942_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3_spec__6___boxed(lean_object* v_pre_2969_, lean_object* v_declName_2970_, lean_object* v_as_2971_, lean_object* v_sz_2972_, lean_object* v_i_2973_, lean_object* v_b_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_){
_start:
{
size_t v_sz_boxed_2982_; size_t v_i_boxed_2983_; lean_object* v_res_2984_; 
v_sz_boxed_2982_ = lean_unbox_usize(v_sz_2972_);
lean_dec(v_sz_2972_);
v_i_boxed_2983_ = lean_unbox_usize(v_i_2973_);
lean_dec(v_i_2973_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3_spec__6(v_pre_2969_, v_declName_2970_, v_as_2971_, v_sz_boxed_2982_, v_i_boxed_2983_, v_b_2974_, v___y_2975_, v___y_2976_, v___y_2977_, v___y_2978_, v___y_2979_, v___y_2980_);
v_res_2984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2984_, 0, _res.v0);
}
lean_dec(v___y_2980_);
lean_dec_ref(v___y_2979_);
lean_dec(v___y_2978_);
lean_dec_ref(v___y_2977_);
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec_ref(v_as_2971_);
return v_res_2984_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3(lean_object* v_declName_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
if (lean_obj_tag(v_declName_2985_) == 1)
{
lean_object* v_pre_2993_; lean_object* v___x_2994_; lean_object* v_env_2995_; uint8_t v___x_2996_; 
v_pre_2993_ = lean_ctor_get(v_declName_2985_, 0);
lean_inc_n(v_pre_2993_, 2);
v___x_2994_ = lean_st_ref_get(v___y_2991_);
v_env_2995_ = lean_ctor_get(v___x_2994_, 0);
lean_inc_ref(v_env_2995_);
lean_dec(v___x_2994_);
v___x_2996_ = l_Lean_isStructure(v_env_2995_, v_pre_2993_);
lean_dec_ref(v_env_2995_);
if (v___x_2996_ == 0)
{
lean_object* v___x_2997_; uint8_t v_tag_2998_; 
lean_dec_ref_known(v_declName_2985_, 2);
lean_dec(v_pre_2993_);
v___x_2997_ = lean_box(0);
v_tag_2998_ = 0;
struct lean_results_1 _res = {v___x_2997_, v_tag_2998_};
return _res;
}
else
{
lean_object* v___x_2999_; lean_object* v_env_3000_; lean_object* v_fieldNames_3001_; lean_object* v___x_3002_; size_t v_sz_3003_; size_t v___x_3004_; lean_object* v___y_3005_; uint8_t v___y_3006_; 
v___x_2999_ = lean_st_ref_get(v___y_2991_);
v_env_3000_ = lean_ctor_get(v___x_2999_, 0);
lean_inc_ref(v_env_3000_);
lean_dec(v___x_2999_);
lean_inc(v_pre_2993_);
v_fieldNames_3001_ = l_Lean_getStructureFieldsFlattened(v_env_3000_, v_pre_2993_, v___x_2996_);
lean_dec_ref(v_env_3000_);
v___x_3002_ = lean_box(0);
v_sz_3003_ = lean_array_size(v_fieldNames_3001_);
v___x_3004_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3_spec__6(v_pre_2993_, v_declName_2985_, v_fieldNames_3001_, v_sz_3003_, v___x_3004_, v___x_3002_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
v___y_3005_ = _res.v0;
v___y_3006_ = _res.v1;
}
lean_dec_ref(v_fieldNames_3001_);
if (v___y_3006_ == 0)
{
uint8_t v_tag_3007_; 
lean_dec(v___y_3005_);
v_tag_3007_ = 0;
struct lean_results_1 _res = {v___x_3002_, v_tag_3007_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3005_, v___y_3006_};
return _res;
}
}
}
else
{
lean_object* v___x_3008_; uint8_t v_tag_3009_; 
lean_dec(v_declName_2985_);
v___x_3008_ = lean_box(0);
v_tag_3009_ = 0;
struct lean_results_1 _res = {v___x_3008_, v_tag_3009_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3___boxed(lean_object* v_declName_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_){
_start:
{
lean_object* v_res_3018_; 
{
struct lean_results_1 _res = l_Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3(v_declName_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_);
v_res_3018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3018_, 0, _res.v0);
}
lean_dec(v___y_3016_);
lean_dec_ref(v___y_3015_);
lean_dec(v___y_3014_);
lean_dec_ref(v___y_3013_);
lean_dec(v___y_3012_);
lean_dec_ref(v___y_3011_);
return v_res_3018_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2(lean_object* v_currNamespace_3019_, lean_object* v_modifiers_3020_, lean_object* v_shortName_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_){
_start:
{
lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3035_; lean_object* v_shortName_3036_; lean_object* v_currNamespace_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v_view_3064_; lean_object* v_name_3065_; lean_object* v_imported_3066_; lean_object* v_ctx_3067_; lean_object* v_scopes_3068_; lean_object* v___x_3070_; uint8_t v_isShared_3071_; uint8_t v_isSharedCheck_3114_; 
lean_inc(v_shortName_3021_);
v_view_3064_ = l_Lean_extractMacroScopes(v_shortName_3021_);
v_name_3065_ = lean_ctor_get(v_view_3064_, 0);
v_imported_3066_ = lean_ctor_get(v_view_3064_, 1);
v_ctx_3067_ = lean_ctor_get(v_view_3064_, 2);
v_scopes_3068_ = lean_ctor_get(v_view_3064_, 3);
v_isSharedCheck_3114_ = !lean_is_exclusive(v_view_3064_);
if (v_isSharedCheck_3114_ == 0)
{
v___x_3070_ = v_view_3064_;
v_isShared_3071_ = v_isSharedCheck_3114_;
goto v_resetjp_3069_;
}
else
{
lean_inc(v_scopes_3068_);
lean_inc(v_ctx_3067_);
lean_inc(v_imported_3066_);
lean_inc(v_name_3065_);
lean_dec(v_view_3064_);
v___x_3070_ = lean_box(0);
v_isShared_3071_ = v_isSharedCheck_3114_;
goto v_resetjp_3069_;
}
v___jp_3029_:
{
lean_object* v___x_3032_; uint8_t v_tag_3033_; 
v___x_3032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3032_, 0, v___y_3031_);
lean_ctor_set(v___x_3032_, 1, v___y_3030_);
v_tag_3033_ = 0;
struct lean_results_1 _res = {v___x_3032_, v_tag_3033_};
return _res;
}
v___jp_3034_:
{
lean_object* v___y_3044_; uint8_t v___y_3045_; 
lean_inc(v___y_3035_);
{
struct lean_results_1 _res = l_Lean_Elab_checkIfShadowingStructureField___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__3(v___y_3035_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_);
v___y_3044_ = _res.v0;
v___y_3045_ = _res.v1;
}
if (v___y_3045_ == 0)
{
lean_object* v___y_3046_; uint8_t v___y_3047_; 
lean_dec(v___y_3044_);
{
struct lean_results_1 _res = l_Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4(v_modifiers_3020_, v___y_3035_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_);
v___y_3046_ = _res.v0;
v___y_3047_ = _res.v1;
}
if (v___y_3047_ == 0)
{
uint8_t v_isProtected_3048_; 
v_isProtected_3048_ = lean_ctor_get_uint8(v_modifiers_3020_, sizeof(void*)*3 + 1);
if (v_isProtected_3048_ == 0)
{
lean_object* v___x_3049_; uint8_t v_tag_3050_; 
lean_dec(v_currNamespace_3037_);
v___x_3049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3049_, 0, v___y_3046_);
lean_ctor_set(v___x_3049_, 1, v_shortName_3036_);
v_tag_3050_ = 0;
struct lean_results_1 _res = {v___x_3049_, v_tag_3050_};
return _res;
}
else
{
if (lean_obj_tag(v_currNamespace_3037_) == 1)
{
lean_object* v_str_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; uint8_t v_tag_3056_; 
v_str_3051_ = lean_ctor_get(v_currNamespace_3037_, 1);
lean_inc_ref(v_str_3051_);
lean_dec_ref_known(v_currNamespace_3037_, 2);
v___x_3052_ = lean_box(0);
v___x_3053_ = l_Lean_Name_str___override(v___x_3052_, v_str_3051_);
v___x_3054_ = l_Lean_Name_append(v___x_3053_, v_shortName_3036_);
v___x_3055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3055_, 0, v___y_3046_);
lean_ctor_set(v___x_3055_, 1, v___x_3054_);
v_tag_3056_ = 0;
struct lean_results_1 _res = {v___x_3055_, v_tag_3056_};
return _res;
}
else
{
uint8_t v___x_3057_; 
lean_dec(v_currNamespace_3037_);
v___x_3057_ = l_Lean_Name_isAtomic(v_shortName_3036_);
if (v___x_3057_ == 0)
{
v___y_3030_ = v_shortName_3036_;
v___y_3031_ = v___y_3046_;
goto v___jp_3029_;
}
else
{
lean_object* v___x_3058_; lean_object* v___y_3059_; uint8_t v___y_3060_; uint8_t v_tag_3061_; 
lean_dec(v___y_3046_);
lean_dec(v_shortName_3036_);
v___x_3058_ = lean_obj_once(&l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1, &l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1_once, _init_l_Lean_Elab_mkDeclName___redArg___lam__2___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_3058_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_);
v___y_3059_ = _res.v0;
v___y_3060_ = _res.v1;
}
v_tag_3061_ = 1;
struct lean_results_1 _res = {v___y_3059_, v_tag_3061_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3062_; 
lean_dec(v_currNamespace_3037_);
lean_dec(v_shortName_3036_);
v_tag_3062_ = 1;
struct lean_results_1 _res = {v___y_3046_, v_tag_3062_};
return _res;
}
}
else
{
uint8_t v_tag_3063_; 
lean_dec(v_currNamespace_3037_);
lean_dec(v_shortName_3036_);
lean_dec(v___y_3035_);
v_tag_3063_ = 1;
struct lean_results_1 _res = {v___y_3044_, v_tag_3063_};
return _res;
}
}
v_resetjp_3069_:
{
lean_object* v___x_3072_; uint8_t v_isRootName_3073_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3096_; lean_object* v___y_3097_; lean_object* v___y_3098_; lean_object* v___y_3099_; lean_object* v___y_3100_; lean_object* v___y_3101_; uint8_t v___x_3109_; 
v___x_3072_ = ((lean_object*)(l_Lean_Elab_mkDeclName___redArg___closed__1));
v_isRootName_3073_ = l_Lean_Name_isPrefixOf(v___x_3072_, v_name_3065_);
v___x_3109_ = lean_name_eq(v_name_3065_, v___x_3072_);
if (v___x_3109_ == 0)
{
v___y_3096_ = v___y_3022_;
v___y_3097_ = v___y_3023_;
v___y_3098_ = v___y_3024_;
v___y_3099_ = v___y_3025_;
v___y_3100_ = v___y_3026_;
v___y_3101_ = v___y_3027_;
goto v___jp_3095_;
}
else
{
lean_object* v___x_3110_; lean_object* v___y_3111_; uint8_t v___y_3112_; uint8_t v_tag_3113_; 
lean_del_object(v___x_3070_);
lean_dec(v_scopes_3068_);
lean_dec(v_ctx_3067_);
lean_dec(v_imported_3066_);
lean_dec(v_name_3065_);
lean_dec(v_shortName_3021_);
lean_dec(v_currNamespace_3019_);
v___x_3110_ = lean_obj_once(&l_Lean_Elab_mkDeclName___redArg___closed__3, &l_Lean_Elab_mkDeclName___redArg___closed__3_once, _init_l_Lean_Elab_mkDeclName___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_3110_, v___y_3022_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_);
v___y_3111_ = _res.v0;
v___y_3112_ = _res.v1;
}
v_tag_3113_ = 1;
struct lean_results_1 _res = {v___y_3111_, v_tag_3113_};
return _res;
}
v___jp_3074_:
{
if (v_isRootName_3073_ == 0)
{
lean_dec(v_name_3065_);
v___y_3035_ = v___y_3081_;
v_shortName_3036_ = v_shortName_3021_;
v_currNamespace_3037_ = v_currNamespace_3019_;
v___y_3038_ = v___y_3079_;
v___y_3039_ = v___y_3078_;
v___y_3040_ = v___y_3077_;
v___y_3041_ = v___y_3075_;
v___y_3042_ = v___y_3080_;
v___y_3043_ = v___y_3076_;
goto v___jp_3034_;
}
else
{
lean_dec(v_shortName_3021_);
lean_dec(v_currNamespace_3019_);
if (lean_obj_tag(v_name_3065_) == 1)
{
lean_object* v_pre_3082_; lean_object* v_str_3083_; lean_object* v___x_3084_; lean_object* v_shortName_3085_; lean_object* v_currNamespace_3086_; 
v_pre_3082_ = lean_ctor_get(v_name_3065_, 0);
lean_inc(v_pre_3082_);
v_str_3083_ = lean_ctor_get(v_name_3065_, 1);
lean_inc_ref(v_str_3083_);
lean_dec_ref_known(v_name_3065_, 2);
v___x_3084_ = lean_box(0);
v_shortName_3085_ = l_Lean_Name_str___override(v___x_3084_, v_str_3083_);
v_currNamespace_3086_ = l_Lean_Name_replacePrefix(v_pre_3082_, v___x_3072_, v___x_3084_);
v___y_3035_ = v___y_3081_;
v_shortName_3036_ = v_shortName_3085_;
v_currNamespace_3037_ = v_currNamespace_3086_;
v___y_3038_ = v___y_3079_;
v___y_3039_ = v___y_3078_;
v___y_3040_ = v___y_3077_;
v___y_3041_ = v___y_3075_;
v___y_3042_ = v___y_3080_;
v___y_3043_ = v___y_3076_;
goto v___jp_3034_;
}
else
{
lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___y_3092_; uint8_t v___y_3093_; uint8_t v_tag_3094_; 
lean_dec(v___y_3081_);
v___x_3087_ = lean_obj_once(&l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1, &l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1_once, _init_l_Lean_Elab_checkIfShadowingStructureField___redArg___lam__2___closed__1);
v___x_3088_ = l_Lean_MessageData_ofName(v_name_3065_);
v___x_3089_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3089_, 0, v___x_3087_);
lean_ctor_set(v___x_3089_, 1, v___x_3088_);
v___x_3090_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__9___closed__1);
v___x_3091_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3091_, 0, v___x_3089_);
lean_ctor_set(v___x_3091_, 1, v___x_3090_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_3091_, v___y_3079_, v___y_3078_, v___y_3077_, v___y_3075_, v___y_3080_, v___y_3076_);
v___y_3092_ = _res.v0;
v___y_3093_ = _res.v1;
}
v_tag_3094_ = 1;
struct lean_results_1 _res = {v___y_3092_, v_tag_3094_};
return _res;
}
}
}
v___jp_3095_:
{
if (v_isRootName_3073_ == 0)
{
lean_object* v___x_3102_; 
lean_del_object(v___x_3070_);
lean_dec(v_scopes_3068_);
lean_dec(v_ctx_3067_);
lean_dec(v_imported_3066_);
lean_inc(v_shortName_3021_);
lean_inc(v_currNamespace_3019_);
v___x_3102_ = l_Lean_Name_append(v_currNamespace_3019_, v_shortName_3021_);
v___y_3075_ = v___y_3099_;
v___y_3076_ = v___y_3101_;
v___y_3077_ = v___y_3098_;
v___y_3078_ = v___y_3097_;
v___y_3079_ = v___y_3096_;
v___y_3080_ = v___y_3100_;
v___y_3081_ = v___x_3102_;
goto v___jp_3074_;
}
else
{
lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3106_; 
v___x_3103_ = lean_box(0);
lean_inc(v_name_3065_);
v___x_3104_ = l_Lean_Name_replacePrefix(v_name_3065_, v___x_3072_, v___x_3103_);
if (v_isShared_3071_ == 0)
{
lean_ctor_set(v___x_3070_, 0, v___x_3104_);
v___x_3106_ = v___x_3070_;
goto v_reusejp_3105_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v___x_3104_);
lean_ctor_set(v_reuseFailAlloc_3108_, 1, v_imported_3066_);
lean_ctor_set(v_reuseFailAlloc_3108_, 2, v_ctx_3067_);
lean_ctor_set(v_reuseFailAlloc_3108_, 3, v_scopes_3068_);
v___x_3106_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3105_;
}
v_reusejp_3105_:
{
lean_object* v___x_3107_; 
v___x_3107_ = l_Lean_MacroScopesView_review(v___x_3106_);
v___y_3075_ = v___y_3099_;
v___y_3076_ = v___y_3101_;
v___y_3077_ = v___y_3098_;
v___y_3078_ = v___y_3097_;
v___y_3079_ = v___y_3096_;
v___y_3080_ = v___y_3100_;
v___y_3081_ = v___x_3107_;
goto v___jp_3074_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2___boxed(lean_object* v_currNamespace_3115_, lean_object* v_modifiers_3116_, lean_object* v_shortName_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_){
_start:
{
lean_object* v_res_3125_; 
{
struct lean_results_1 _res = l_Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2(v_currNamespace_3115_, v_modifiers_3116_, v_shortName_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
v_res_3125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3125_, 0, _res.v0);
}
lean_dec(v___y_3123_);
lean_dec_ref(v___y_3122_);
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
lean_dec(v___y_3119_);
lean_dec_ref(v___y_3118_);
lean_dec_ref(v_modifiers_3116_);
return v_res_3125_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__4(uint8_t v___x_3126_, lean_object* v_as_3127_, size_t v_i_3128_, size_t v_stop_3129_, lean_object* v_b_3130_){
_start:
{
lean_object* v___y_3132_; uint8_t v___x_3136_; 
v___x_3136_ = lean_usize_dec_eq(v_i_3128_, v_stop_3129_);
if (v___x_3136_ == 0)
{
lean_object* v_fst_3137_; uint8_t v___x_3138_; 
v_fst_3137_ = lean_ctor_get(v_b_3130_, 0);
v___x_3138_ = lean_unbox(v_fst_3137_);
if (v___x_3138_ == 0)
{
lean_object* v_snd_3139_; lean_object* v___x_3141_; uint8_t v_isShared_3142_; uint8_t v_isSharedCheck_3148_; 
v_snd_3139_ = lean_ctor_get(v_b_3130_, 1);
v_isSharedCheck_3148_ = !lean_is_exclusive(v_b_3130_);
if (v_isSharedCheck_3148_ == 0)
{
lean_object* v_unused_3149_; 
v_unused_3149_ = lean_ctor_get(v_b_3130_, 0);
lean_dec(v_unused_3149_);
v___x_3141_ = v_b_3130_;
v_isShared_3142_ = v_isSharedCheck_3148_;
goto v_resetjp_3140_;
}
else
{
lean_inc(v_snd_3139_);
lean_dec(v_b_3130_);
v___x_3141_ = lean_box(0);
v_isShared_3142_ = v_isSharedCheck_3148_;
goto v_resetjp_3140_;
}
v_resetjp_3140_:
{
uint8_t v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3146_; 
v___x_3143_ = 1;
v___x_3144_ = lean_box(v___x_3143_);
if (v_isShared_3142_ == 0)
{
lean_ctor_set(v___x_3141_, 0, v___x_3144_);
v___x_3146_ = v___x_3141_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v___x_3144_);
lean_ctor_set(v_reuseFailAlloc_3147_, 1, v_snd_3139_);
v___x_3146_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
v___y_3132_ = v___x_3146_;
goto v___jp_3131_;
}
}
}
else
{
lean_object* v_snd_3150_; lean_object* v___x_3152_; uint8_t v_isShared_3153_; uint8_t v_isSharedCheck_3160_; 
v_snd_3150_ = lean_ctor_get(v_b_3130_, 1);
v_isSharedCheck_3160_ = !lean_is_exclusive(v_b_3130_);
if (v_isSharedCheck_3160_ == 0)
{
lean_object* v_unused_3161_; 
v_unused_3161_ = lean_ctor_get(v_b_3130_, 0);
lean_dec(v_unused_3161_);
v___x_3152_ = v_b_3130_;
v_isShared_3153_ = v_isSharedCheck_3160_;
goto v_resetjp_3151_;
}
else
{
lean_inc(v_snd_3150_);
lean_dec(v_b_3130_);
v___x_3152_ = lean_box(0);
v_isShared_3153_ = v_isSharedCheck_3160_;
goto v_resetjp_3151_;
}
v_resetjp_3151_:
{
lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3158_; 
v___x_3154_ = lean_array_uget_borrowed(v_as_3127_, v_i_3128_);
lean_inc(v___x_3154_);
v___x_3155_ = lean_array_push(v_snd_3150_, v___x_3154_);
v___x_3156_ = lean_box(v___x_3126_);
if (v_isShared_3153_ == 0)
{
lean_ctor_set(v___x_3152_, 1, v___x_3155_);
lean_ctor_set(v___x_3152_, 0, v___x_3156_);
v___x_3158_ = v___x_3152_;
goto v_reusejp_3157_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v___x_3156_);
lean_ctor_set(v_reuseFailAlloc_3159_, 1, v___x_3155_);
v___x_3158_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3157_;
}
v_reusejp_3157_:
{
v___y_3132_ = v___x_3158_;
goto v___jp_3131_;
}
}
}
}
else
{
return v_b_3130_;
}
v___jp_3131_:
{
size_t v___x_3133_; size_t v___x_3134_; 
v___x_3133_ = ((size_t)1ULL);
v___x_3134_ = lean_usize_add(v_i_3128_, v___x_3133_);
v_i_3128_ = v___x_3134_;
v_b_3130_ = v___y_3132_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__4___boxed(lean_object* v___x_3162_, lean_object* v_as_3163_, lean_object* v_i_3164_, lean_object* v_stop_3165_, lean_object* v_b_3166_){
_start:
{
uint8_t v___x_14999__boxed_3167_; size_t v_i_boxed_3168_; size_t v_stop_boxed_3169_; lean_object* v_res_3170_; 
v___x_14999__boxed_3167_ = lean_unbox(v___x_3162_);
v_i_boxed_3168_ = lean_unbox_usize(v_i_3164_);
lean_dec(v_i_3164_);
v_stop_boxed_3169_ = lean_unbox_usize(v_stop_3165_);
lean_dec(v_stop_3165_);
v_res_3170_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__4(v___x_14999__boxed_3167_, v_as_3163_, v_i_boxed_3168_, v_stop_boxed_3169_, v_b_3166_);
lean_dec_ref(v_as_3163_);
return v_res_3170_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Elab_expandDeclId_spec__0(lean_object* v_a_3171_, lean_object* v_x_3172_){
_start:
{
if (!lean_is_scalar(v_x_3172_))
{
lean_object* v_head_3174_; lean_object* v_tail_3175_; uint8_t v___x_3176_; 
v_head_3174_ = lean_ctor_get(v_x_3172_, 0);
v_tail_3175_ = lean_ctor_get(v_x_3172_, 1);
v___x_3176_ = lean_name_eq(v_a_3171_, v_head_3174_);
if (v___x_3176_ == 0)
{
v_x_3172_ = v_tail_3175_;
goto _start;
}
else
{
return v___x_3176_;
}
}
else
{
uint8_t v___x_3173_; 
v___x_3173_ = 0;
return v___x_3173_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Elab_expandDeclId_spec__0___boxed(lean_object* v_a_3178_, lean_object* v_x_3179_){
_start:
{
uint8_t v_res_3180_; lean_object* v_r_3181_; 
v_res_3180_ = l_List_elem___at___00Lean_Elab_expandDeclId_spec__0(v_a_3178_, v_x_3179_);
lean_dec(v_x_3179_);
lean_dec(v_a_3178_);
v_r_3181_ = lean_box(v_res_3180_);
return v_r_3181_;
}
}
static lean_object* _init_l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; 
v___x_3183_ = ((lean_object*)(l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__0));
v___x_3184_ = l_Lean_stringToMessageData(v___x_3183_);
return v___x_3184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg(lean_object* v_u_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; 
v___x_3193_ = lean_obj_once(&l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__1, &l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__1_once, _init_l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___closed__1);
v___x_3194_ = l_Lean_MessageData_ofName(v_u_3185_);
v___x_3195_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3193_);
lean_ctor_set(v___x_3195_, 1, v___x_3194_);
v___x_3196_ = lean_obj_once(&l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3, &l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3_once, _init_l_Lean_Elab_checkNotAlreadyDeclared___redArg___lam__3___closed__3);
v___x_3197_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3197_, 0, v___x_3195_);
lean_ctor_set(v___x_3197_, 1, v___x_3196_);
return l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v___x_3197_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg___boxed(lean_object* v_u_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_){
_start:
{
lean_object* v_res_3208_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg(v_u_3200_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_, v___y_3206_);
v_res_3208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3208_, 0, _res.v0);
}
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
lean_dec(v___y_3204_);
lean_dec_ref(v___y_3203_);
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
return v_res_3208_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__3(lean_object* v_as_3209_, size_t v_i_3210_, size_t v_stop_3211_, lean_object* v_b_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_){
_start:
{
lean_object* v_a_3221_; uint8_t v___x_3226_; 
v___x_3226_ = lean_usize_dec_eq(v_i_3210_, v_stop_3211_);
if (v___x_3226_ == 0)
{
lean_object* v___x_3227_; lean_object* v_id_3228_; uint8_t v___x_3229_; 
v___x_3227_ = lean_array_uget_borrowed(v_as_3209_, v_i_3210_);
v_id_3228_ = l_Lean_Syntax_getId(v___x_3227_);
v___x_3229_ = l_List_elem___at___00Lean_Elab_expandDeclId_spec__0(v_id_3228_, v_b_3212_);
if (v___x_3229_ == 0)
{
lean_object* v___x_3230_; 
v___x_3230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3230_, 0, v_id_3228_);
lean_ctor_set(v___x_3230_, 1, v_b_3212_);
v_a_3221_ = v___x_3230_;
goto v___jp_3220_;
}
else
{
lean_object* v_toCold_3231_; lean_object* v_currRecDepth_3232_; lean_object* v_ref_3233_; uint16_t v_optionFlags_3234_; uint8_t v_suppressElabErrors_3235_; uint8_t v_checkDeprecated_3236_; uint8_t v_isRecordingDeps_3237_; lean_object* v_ref_3238_; lean_object* v___x_3239_; lean_object* v___y_3240_; uint8_t v___y_3241_; 
lean_dec(v_b_3212_);
v_toCold_3231_ = lean_ctor_get(v___y_3217_, 0);
v_currRecDepth_3232_ = lean_ctor_get(v___y_3217_, 1);
v_ref_3233_ = lean_ctor_get(v___y_3217_, 2);
v_optionFlags_3234_ = lean_ctor_get_uint16(v___y_3217_, sizeof(void*)*3);
v_suppressElabErrors_3235_ = lean_ctor_get_uint8(v___y_3217_, sizeof(void*)*3 + 2);
v_checkDeprecated_3236_ = lean_ctor_get_uint8(v___y_3217_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3237_ = lean_ctor_get_uint8(v___y_3217_, sizeof(void*)*3 + 4);
v_ref_3238_ = l_Lean_replaceRef(v___x_3227_, v_ref_3233_);
lean_inc(v_currRecDepth_3232_);
lean_inc_ref(v_toCold_3231_);
v___x_3239_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3239_, 0, v_toCold_3231_);
lean_ctor_set(v___x_3239_, 1, v_currRecDepth_3232_);
lean_ctor_set(v___x_3239_, 2, v_ref_3238_);
lean_ctor_set_uint16(v___x_3239_, sizeof(void*)*3, v_optionFlags_3234_);
lean_ctor_set_uint8(v___x_3239_, sizeof(void*)*3 + 2, v_suppressElabErrors_3235_);
lean_ctor_set_uint8(v___x_3239_, sizeof(void*)*3 + 3, v_checkDeprecated_3236_);
lean_ctor_set_uint8(v___x_3239_, sizeof(void*)*3 + 4, v_isRecordingDeps_3237_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg(v_id_3228_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___x_3239_, v___y_3218_);
v___y_3240_ = _res.v0;
v___y_3241_ = _res.v1;
}
lean_dec_ref_known(v___x_3239_, 3);
if (v___y_3241_ == 0)
{
v_a_3221_ = v___y_3240_;
goto v___jp_3220_;
}
else
{
struct lean_results_1 _res = {v___y_3240_, v___y_3241_};
return _res;
}
}
}
else
{
uint8_t v_tag_3242_; 
v_tag_3242_ = 0;
struct lean_results_1 _res = {v_b_3212_, v_tag_3242_};
return _res;
}
v___jp_3220_:
{
size_t v___x_3222_; size_t v___x_3223_; 
v___x_3222_ = ((size_t)1ULL);
v___x_3223_ = lean_usize_add(v_i_3210_, v___x_3222_);
v_i_3210_ = v___x_3223_;
v_b_3212_ = v_a_3221_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__3___boxed(lean_object* v_as_3243_, lean_object* v_i_3244_, lean_object* v_stop_3245_, lean_object* v_b_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_){
_start:
{
size_t v_i_boxed_3254_; size_t v_stop_boxed_3255_; lean_object* v_res_3256_; 
v_i_boxed_3254_ = lean_unbox_usize(v_i_3244_);
lean_dec(v_i_3244_);
v_stop_boxed_3255_ = lean_unbox_usize(v_stop_3245_);
lean_dec(v_stop_3245_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__3(v_as_3243_, v_i_boxed_3254_, v_stop_boxed_3255_, v_b_3246_, v___y_3247_, v___y_3248_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_);
v_res_3256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3256_, 0, _res.v0);
}
lean_dec(v___y_3252_);
lean_dec_ref(v___y_3251_);
lean_dec(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec(v___y_3248_);
lean_dec_ref(v___y_3247_);
lean_dec_ref(v_as_3243_);
return v_res_3256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_expandDeclId(lean_object* v_currNamespace_3257_, lean_object* v_currLevelNames_3258_, lean_object* v_declId_3259_, lean_object* v_modifiers_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_){
_start:
{
lean_object* v___x_3268_; lean_object* v_fst_3269_; lean_object* v_snd_3270_; lean_object* v___x_3272_; uint8_t v_isShared_3273_; uint8_t v_isSharedCheck_3325_; 
v___x_3268_ = l_Lean_Elab_expandDeclIdCore(v_declId_3259_);
v_fst_3269_ = lean_ctor_get(v___x_3268_, 0);
v_snd_3270_ = lean_ctor_get(v___x_3268_, 1);
v_isSharedCheck_3325_ = !lean_is_exclusive(v___x_3268_);
if (v_isSharedCheck_3325_ == 0)
{
v___x_3272_ = v___x_3268_;
v_isShared_3273_ = v_isSharedCheck_3325_;
goto v_resetjp_3271_;
}
else
{
lean_inc(v_snd_3270_);
lean_inc(v_fst_3269_);
lean_dec(v___x_3268_);
v___x_3272_ = lean_box(0);
v_isShared_3273_ = v_isSharedCheck_3325_;
goto v_resetjp_3271_;
}
v_resetjp_3271_:
{
lean_object* v_levelNames_3275_; lean_object* v___y_3276_; lean_object* v___y_3277_; lean_object* v___y_3278_; lean_object* v___y_3279_; lean_object* v___y_3280_; lean_object* v___y_3281_; lean_object* v___y_3300_; uint8_t v___x_3309_; 
v___x_3309_ = l_Lean_Syntax_isNone(v_snd_3270_);
if (v___x_3309_ == 0)
{
lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; uint8_t v___x_3316_; 
v___x_3310_ = lean_unsigned_to_nat(1u);
v___x_3311_ = l_Lean_Syntax_getArg(v_snd_3270_, v___x_3310_);
lean_dec(v_snd_3270_);
v___x_3312_ = l_Lean_Syntax_getArgs(v___x_3311_);
lean_dec(v___x_3311_);
v___x_3313_ = lean_unsigned_to_nat(0u);
v___x_3314_ = ((lean_object*)(l_Lean_Elab_expandDeclIdCore___closed__0));
v___x_3315_ = lean_array_get_size(v___x_3312_);
v___x_3316_ = lean_nat_dec_lt(v___x_3313_, v___x_3315_);
if (v___x_3316_ == 0)
{
lean_dec_ref(v___x_3312_);
lean_del_object(v___x_3272_);
v___y_3300_ = v___x_3314_;
goto v___jp_3299_;
}
else
{
lean_object* v___x_3317_; lean_object* v___x_3319_; 
v___x_3317_ = lean_box(v___x_3316_);
if (v_isShared_3273_ == 0)
{
lean_ctor_set(v___x_3272_, 1, v___x_3314_);
lean_ctor_set(v___x_3272_, 0, v___x_3317_);
v___x_3319_ = v___x_3272_;
goto v_reusejp_3318_;
}
else
{
lean_object* v_reuseFailAlloc_3324_; 
v_reuseFailAlloc_3324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3324_, 0, v___x_3317_);
lean_ctor_set(v_reuseFailAlloc_3324_, 1, v___x_3314_);
v___x_3319_ = v_reuseFailAlloc_3324_;
goto v_reusejp_3318_;
}
v_reusejp_3318_:
{
size_t v___x_3320_; size_t v___x_3321_; lean_object* v___x_3322_; lean_object* v_snd_3323_; 
v___x_3320_ = ((size_t)0ULL);
v___x_3321_ = lean_usize_of_nat(v___x_3315_);
v___x_3322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__4(v___x_3309_, v___x_3312_, v___x_3320_, v___x_3321_, v___x_3319_);
lean_dec_ref(v___x_3312_);
v_snd_3323_ = lean_ctor_get(v___x_3322_, 1);
lean_inc(v_snd_3323_);
lean_dec_ref(v___x_3322_);
v___y_3300_ = v_snd_3323_;
goto v___jp_3299_;
}
}
}
else
{
lean_del_object(v___x_3272_);
lean_dec(v_snd_3270_);
v_levelNames_3275_ = v_currLevelNames_3258_;
v___y_3276_ = v_a_3261_;
v___y_3277_ = v_a_3262_;
v___y_3278_ = v_a_3263_;
v___y_3279_ = v_a_3264_;
v___y_3280_ = v_a_3265_;
v___y_3281_ = v_a_3266_;
goto v___jp_3274_;
}
v___jp_3274_:
{
lean_object* v_toCold_3282_; lean_object* v_currRecDepth_3283_; lean_object* v_ref_3284_; uint16_t v_optionFlags_3285_; uint8_t v_suppressElabErrors_3286_; uint8_t v_checkDeprecated_3287_; uint8_t v_isRecordingDeps_3288_; lean_object* v_ref_3289_; lean_object* v___x_3290_; lean_object* v___y_3291_; uint8_t v___y_3292_; 
v_toCold_3282_ = lean_ctor_get(v___y_3280_, 0);
v_currRecDepth_3283_ = lean_ctor_get(v___y_3280_, 1);
v_ref_3284_ = lean_ctor_get(v___y_3280_, 2);
v_optionFlags_3285_ = lean_ctor_get_uint16(v___y_3280_, sizeof(void*)*3);
v_suppressElabErrors_3286_ = lean_ctor_get_uint8(v___y_3280_, sizeof(void*)*3 + 2);
v_checkDeprecated_3287_ = lean_ctor_get_uint8(v___y_3280_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3288_ = lean_ctor_get_uint8(v___y_3280_, sizeof(void*)*3 + 4);
v_ref_3289_ = l_Lean_replaceRef(v_declId_3259_, v_ref_3284_);
lean_inc(v_currRecDepth_3283_);
lean_inc_ref(v_toCold_3282_);
v___x_3290_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3290_, 0, v_toCold_3282_);
lean_ctor_set(v___x_3290_, 1, v_currRecDepth_3283_);
lean_ctor_set(v___x_3290_, 2, v_ref_3289_);
lean_ctor_set_uint16(v___x_3290_, sizeof(void*)*3, v_optionFlags_3285_);
lean_ctor_set_uint8(v___x_3290_, sizeof(void*)*3 + 2, v_suppressElabErrors_3286_);
lean_ctor_set_uint8(v___x_3290_, sizeof(void*)*3 + 3, v_checkDeprecated_3287_);
lean_ctor_set_uint8(v___x_3290_, sizeof(void*)*3 + 4, v_isRecordingDeps_3288_);
{
struct lean_results_1 _res = l_Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2(v_currNamespace_3257_, v_modifiers_3260_, v_fst_3269_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___x_3290_, v___y_3281_);
v___y_3291_ = _res.v0;
v___y_3292_ = _res.v1;
}
lean_dec_ref_known(v___x_3290_, 3);
if (v___y_3292_ == 0)
{
lean_object* v_fst_3293_; lean_object* v_snd_3294_; lean_object* v_docString_x3f_3295_; lean_object* v___x_3296_; uint8_t v_tag_3297_; 
v_fst_3293_ = lean_ctor_get(v___y_3291_, 0);
lean_inc(v_fst_3293_);
v_snd_3294_ = lean_ctor_get(v___y_3291_, 1);
lean_inc(v_snd_3294_);
lean_dec(v___y_3291_);
v_docString_x3f_3295_ = lean_ctor_get(v_modifiers_3260_, 1);
lean_inc(v_docString_x3f_3295_);
v___x_3296_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3296_, 0, v_snd_3294_);
lean_ctor_set(v___x_3296_, 1, v_fst_3293_);
lean_ctor_set(v___x_3296_, 2, v_levelNames_3275_);
lean_ctor_set(v___x_3296_, 3, v_docString_x3f_3295_);
v_tag_3297_ = 0;
struct lean_results_1 _res = {v___x_3296_, v_tag_3297_};
return _res;
}
else
{
uint8_t v_tag_3298_; 
lean_dec(v_levelNames_3275_);
v_tag_3298_ = 1;
struct lean_results_1 _res = {v___y_3291_, v_tag_3298_};
return _res;
}
}
v___jp_3299_:
{
lean_object* v___x_3301_; lean_object* v___x_3302_; uint8_t v___x_3303_; 
v___x_3301_ = lean_unsigned_to_nat(0u);
v___x_3302_ = lean_array_get_size(v___y_3300_);
v___x_3303_ = lean_nat_dec_lt(v___x_3301_, v___x_3302_);
if (v___x_3303_ == 0)
{
lean_dec_ref(v___y_3300_);
v_levelNames_3275_ = v_currLevelNames_3258_;
v___y_3276_ = v_a_3261_;
v___y_3277_ = v_a_3262_;
v___y_3278_ = v_a_3263_;
v___y_3279_ = v_a_3264_;
v___y_3280_ = v_a_3265_;
v___y_3281_ = v_a_3266_;
goto v___jp_3274_;
}
else
{
size_t v___x_3304_; size_t v___x_3305_; lean_object* v___y_3306_; uint8_t v___y_3307_; 
v___x_3304_ = ((size_t)0ULL);
v___x_3305_ = lean_usize_of_nat(v___x_3302_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_expandDeclId_spec__3(v___y_3300_, v___x_3304_, v___x_3305_, v_currLevelNames_3258_, v_a_3261_, v_a_3262_, v_a_3263_, v_a_3264_, v_a_3265_, v_a_3266_);
v___y_3306_ = _res.v0;
v___y_3307_ = _res.v1;
}
lean_dec_ref(v___y_3300_);
if (v___y_3307_ == 0)
{
v_levelNames_3275_ = v___y_3306_;
v___y_3276_ = v_a_3261_;
v___y_3277_ = v_a_3262_;
v___y_3278_ = v_a_3263_;
v___y_3279_ = v_a_3264_;
v___y_3280_ = v_a_3265_;
v___y_3281_ = v_a_3266_;
goto v___jp_3274_;
}
else
{
uint8_t v_tag_3308_; 
lean_dec(v_fst_3269_);
lean_dec(v_currNamespace_3257_);
v_tag_3308_ = 1;
struct lean_results_1 _res = {v___y_3306_, v_tag_3308_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_expandDeclId___boxed(lean_object* v_currNamespace_3326_, lean_object* v_currLevelNames_3327_, lean_object* v_declId_3328_, lean_object* v_modifiers_3329_, lean_object* v_a_3330_, lean_object* v_a_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_, lean_object* v_a_3334_, lean_object* v_a_3335_, lean_object* v_a_3336_){
_start:
{
lean_object* v_res_3337_; 
{
struct lean_results_1 _res = l_Lean_Elab_expandDeclId(v_currNamespace_3326_, v_currLevelNames_3327_, v_declId_3328_, v_modifiers_3329_, v_a_3330_, v_a_3331_, v_a_3332_, v_a_3333_, v_a_3334_, v_a_3335_);
v_res_3337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3337_, 0, _res.v0);
}
lean_dec(v_a_3335_);
lean_dec_ref(v_a_3334_);
lean_dec(v_a_3333_);
lean_dec_ref(v_a_3332_);
lean_dec(v_a_3331_);
lean_dec_ref(v_a_3330_);
lean_dec_ref(v_modifiers_3329_);
lean_dec(v_declId_3328_);
return v_res_3337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1(lean_object* v_00_u03b1_3338_, lean_object* v_u_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_){
_start:
{
return l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___redArg(v_u_3339_, v___y_3340_, v___y_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1___boxed(lean_object* v_00_u03b1_3349_, lean_object* v_u_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_){
_start:
{
lean_object* v_res_3358_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1(v_00_u03b1_3349_, v_u_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_);
v_res_3358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3358_, 0, _res.v0);
}
lean_dec(v___y_3356_);
lean_dec_ref(v___y_3355_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
return v_res_3358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1(lean_object* v_00_u03b1_3359_, lean_object* v_msg_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___redArg(v_msg_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1___boxed(lean_object* v_00_u03b1_3370_, lean_object* v_msg_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_){
_start:
{
lean_object* v_res_3379_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1(v_00_u03b1_3370_, v_msg_3371_, v___y_3372_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_);
v_res_3379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3379_, 0, _res.v0);
}
lean_dec(v___y_3377_);
lean_dec_ref(v___y_3376_);
lean_dec(v___y_3375_);
lean_dec_ref(v___y_3374_);
lean_dec(v___y_3373_);
lean_dec_ref(v___y_3372_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__10(lean_object* v_00_u03b2_3380_){
_start:
{
lean_object* v___x_3381_; 
v___x_3381_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__5);
return v___x_3381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3(lean_object* v_msgData_3382_, lean_object* v_macroStack_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___redArg(v_msgData_3382_, v_macroStack_3383_, v___y_3388_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3___boxed(lean_object* v_msgData_3393_, lean_object* v_macroStack_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_){
_start:
{
lean_object* v_res_3402_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_throwAlreadyDeclaredUniverseLevel___at___00Lean_Elab_expandDeclId_spec__1_spec__1_spec__3(v_msgData_3393_, v_macroStack_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_);
v_res_3402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3402_, 0, _res.v0);
}
lean_dec(v___y_3400_);
lean_dec_ref(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
lean_dec(v___y_3396_);
lean_dec_ref(v___y_3395_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9_spec__17(lean_object* v_00_u03b2_3403_){
_start:
{
lean_object* v___x_3404_; 
v___x_3404_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9___redArg(){
_start:
{
lean_object* v___x_3406_; 
v___x_3406_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2);
return v___x_3406_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9___redArg___boxed(lean_object* v___dummy_3407_){
_start:
{
lean_object* v_res_3408_; 
v_res_3408_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9___redArg();
return v_res_3408_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__9(lean_object* v_00_u03b2_3409_){
_start:
{
lean_object* v___x_3410_; 
v___x_3410_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg___closed__2);
return v___x_3410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18(lean_object* v_t_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___redArg(v_t_3411_, v___y_3417_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18___boxed(lean_object* v_t_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_){
_start:
{
lean_object* v_res_3429_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__14_spec__18(v_t_3421_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_);
v_res_3429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3429_, 0, _res.v0);
}
lean_dec(v___y_3427_);
lean_dec_ref(v___y_3426_);
lean_dec(v___y_3425_);
lean_dec_ref(v___y_3424_);
lean_dec(v___y_3423_);
lean_dec_ref(v___y_3422_);
return v_res_3429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15(lean_object* v_00_u03b1_3430_, lean_object* v_env_3431_, lean_object* v_x_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_){
_start:
{
return l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___redArg(v_env_3431_, v_x_3432_, v___y_3433_, v___y_3434_, v___y_3435_, v___y_3436_, v___y_3437_, v___y_3438_);
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15___boxed(lean_object* v_00_u03b1_3442_, lean_object* v_env_3443_, lean_object* v_x_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_){
_start:
{
lean_object* v_res_3452_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15(v_00_u03b1_3442_, v_env_3443_, v_x_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_);
v_res_3452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3452_, 0, _res.v0);
}
lean_dec(v___y_3450_);
lean_dec_ref(v___y_3449_);
lean_dec(v___y_3448_);
lean_dec_ref(v___y_3447_);
lean_dec(v___y_3446_);
lean_dec_ref(v___y_3445_);
return v_res_3452_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20(lean_object* v_env_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_){
_start:
{
return l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___redArg(v_env_3453_, v___y_3457_, v___y_3459_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20___boxed(lean_object* v_env_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_){
_start:
{
lean_object* v_res_3471_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__15_spec__20(v_env_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_);
v_res_3471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3471_, 0, _res.v0);
}
lean_dec(v___y_3469_);
lean_dec_ref(v___y_3468_);
lean_dec(v___y_3467_);
lean_dec_ref(v___y_3466_);
lean_dec(v___y_3465_);
lean_dec_ref(v___y_3464_);
return v_res_3471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18(lean_object* v_00_u03b1_3472_, lean_object* v_constName_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___redArg(v_constName_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18___boxed(lean_object* v_00_u03b1_3483_, lean_object* v_constName_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_){
_start:
{
lean_object* v_res_3492_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18(v_00_u03b1_3483_, v_constName_3484_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_);
v_res_3492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3492_, 0, _res.v0);
}
lean_dec(v___y_3490_);
lean_dec_ref(v___y_3489_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec(v___y_3486_);
lean_dec_ref(v___y_3485_);
return v_res_3492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22(lean_object* v_00_u03b1_3493_, lean_object* v_ref_3494_, lean_object* v_constName_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___redArg(v_ref_3494_, v_constName_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22___boxed(lean_object* v_00_u03b1_3505_, lean_object* v_ref_3506_, lean_object* v_constName_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_){
_start:
{
lean_object* v_res_3515_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22(v_00_u03b1_3505_, v_ref_3506_, v_constName_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_, v___y_3513_);
v_res_3515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3515_, 0, _res.v0);
}
lean_dec(v___y_3513_);
lean_dec_ref(v___y_3512_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec(v___y_3509_);
lean_dec_ref(v___y_3508_);
lean_dec(v_ref_3506_);
return v_res_3515_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25(lean_object* v_00_u03b1_3516_, lean_object* v_ref_3517_, lean_object* v_msg_3518_, lean_object* v_declHint_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___redArg(v_ref_3517_, v_msg_3518_, v_declHint_3519_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25___boxed(lean_object* v_00_u03b1_3529_, lean_object* v_ref_3530_, lean_object* v_msg_3531_, lean_object* v_declHint_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_){
_start:
{
lean_object* v_res_3540_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25(v_00_u03b1_3529_, v_ref_3530_, v_msg_3531_, v_declHint_3532_, v___y_3533_, v___y_3534_, v___y_3535_, v___y_3536_, v___y_3537_, v___y_3538_);
v_res_3540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3540_, 0, _res.v0);
}
lean_dec(v___y_3538_);
lean_dec_ref(v___y_3537_);
lean_dec(v___y_3536_);
lean_dec_ref(v___y_3535_);
lean_dec(v___y_3534_);
lean_dec_ref(v___y_3533_);
lean_dec(v_ref_3530_);
return v_res_3540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27(lean_object* v_msg_3541_, lean_object* v_declHint_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___redArg(v_msg_3541_, v_declHint_3542_, v___y_3548_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27___boxed(lean_object* v_msg_3552_, lean_object* v_declHint_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_){
_start:
{
lean_object* v_res_3561_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__26_spec__27(v_msg_3552_, v_declHint_3553_, v___y_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_, v___y_3559_);
v_res_3561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3561_, 0, _res.v0);
}
lean_dec(v___y_3559_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3557_);
lean_dec_ref(v___y_3556_);
lean_dec(v___y_3555_);
lean_dec_ref(v___y_3554_);
return v_res_3561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27(lean_object* v_00_u03b1_3562_, lean_object* v_ref_3563_, lean_object* v_msg_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___redArg(v_ref_3563_, v_msg_3564_, v___y_3565_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_, v___y_3570_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27___boxed(lean_object* v_00_u03b1_3574_, lean_object* v_ref_3575_, lean_object* v_msg_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_){
_start:
{
lean_object* v_res_3584_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_checkNotAlreadyDeclared___at___00Lean_Elab_applyVisibility___at___00Lean_Elab_mkDeclName___at___00Lean_Elab_expandDeclId_spec__2_spec__4_spec__8_spec__13_spec__15_spec__18_spec__22_spec__25_spec__27(v_00_u03b1_3574_, v_ref_3575_, v_msg_3576_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_);
v_res_3584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3584_, 0, _res.v0);
}
lean_dec(v___y_3582_);
lean_dec_ref(v___y_3581_);
lean_dec(v___y_3580_);
lean_dec_ref(v___y_3579_);
lean_dec(v___y_3578_);
lean_dec_ref(v___y_3577_);
lean_dec(v_ref_3575_);
return v_res_3584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___lam__0(lean_object* v_ctx_3585_){
_start:
{
lean_object* v_toCold_3586_; lean_object* v_currRecDepth_3587_; lean_object* v_ref_3588_; uint16_t v_optionFlags_3589_; uint8_t v_suppressElabErrors_3590_; uint8_t v_isRecordingDeps_3591_; lean_object* v___x_3593_; uint8_t v_isShared_3594_; uint8_t v_isSharedCheck_3599_; 
v_toCold_3586_ = lean_ctor_get(v_ctx_3585_, 0);
v_currRecDepth_3587_ = lean_ctor_get(v_ctx_3585_, 1);
v_ref_3588_ = lean_ctor_get(v_ctx_3585_, 2);
v_optionFlags_3589_ = lean_ctor_get_uint16(v_ctx_3585_, sizeof(void*)*3);
v_suppressElabErrors_3590_ = lean_ctor_get_uint8(v_ctx_3585_, sizeof(void*)*3 + 2);
v_isRecordingDeps_3591_ = lean_ctor_get_uint8(v_ctx_3585_, sizeof(void*)*3 + 4);
v_isSharedCheck_3599_ = !lean_is_exclusive(v_ctx_3585_);
if (v_isSharedCheck_3599_ == 0)
{
v___x_3593_ = v_ctx_3585_;
v_isShared_3594_ = v_isSharedCheck_3599_;
goto v_resetjp_3592_;
}
else
{
lean_inc(v_ref_3588_);
lean_inc(v_currRecDepth_3587_);
lean_inc(v_toCold_3586_);
lean_dec(v_ctx_3585_);
v___x_3593_ = lean_box(0);
v_isShared_3594_ = v_isSharedCheck_3599_;
goto v_resetjp_3592_;
}
v_resetjp_3592_:
{
uint8_t v___x_3595_; lean_object* v___x_3597_; 
v___x_3595_ = 2;
if (v_isShared_3594_ == 0)
{
v___x_3597_ = v___x_3593_;
goto v_reusejp_3596_;
}
else
{
lean_object* v_reuseFailAlloc_3598_; 
v_reuseFailAlloc_3598_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_3598_, 0, v_toCold_3586_);
lean_ctor_set(v_reuseFailAlloc_3598_, 1, v_currRecDepth_3587_);
lean_ctor_set(v_reuseFailAlloc_3598_, 2, v_ref_3588_);
lean_ctor_set_uint16(v_reuseFailAlloc_3598_, sizeof(void*)*3, v_optionFlags_3589_);
lean_ctor_set_uint8(v_reuseFailAlloc_3598_, sizeof(void*)*3 + 2, v_suppressElabErrors_3590_);
lean_ctor_set_uint8(v_reuseFailAlloc_3598_, sizeof(void*)*3 + 4, v_isRecordingDeps_3591_);
v___x_3597_ = v_reuseFailAlloc_3598_;
goto v_reusejp_3596_;
}
v_reusejp_3596_:
{
lean_ctor_set_uint8(v___x_3597_, sizeof(void*)*3 + 3, v___x_3595_);
return v___x_3597_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg(lean_object* v_inst_3621_, lean_object* v_attrs_3622_, lean_object* v_a_3623_){
_start:
{
lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; uint8_t v___x_3627_; 
v___x_3624_ = lean_unsigned_to_nat(0u);
v___x_3625_ = lean_array_get_size(v_attrs_3622_);
v___x_3626_ = ((lean_object*)(l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__9));
v___x_3627_ = lean_nat_dec_lt(v___x_3624_, v___x_3625_);
if (v___x_3627_ == 0)
{
lean_dec_ref(v_attrs_3622_);
lean_dec(v_inst_3621_);
return v_a_3623_;
}
else
{
if (v___x_3627_ == 0)
{
lean_dec_ref(v_attrs_3622_);
lean_dec(v_inst_3621_);
return v_a_3623_;
}
else
{
lean_object* v___f_3628_; size_t v___x_3629_; size_t v___x_3630_; lean_object* v___x_3631_; uint8_t v___x_3632_; 
v___f_3628_ = ((lean_object*)(l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__10));
v___x_3629_ = ((size_t)0ULL);
v___x_3630_ = lean_usize_of_nat(v___x_3625_);
v___x_3631_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_3626_, v___f_3628_, v_attrs_3622_, v___x_3629_, v___x_3630_);
v___x_3632_ = lean_unbox(v___x_3631_);
lean_dec(v___x_3631_);
if (v___x_3632_ == 0)
{
lean_dec(v_inst_3621_);
return v_a_3623_;
}
else
{
lean_object* v___f_3633_; lean_object* v___x_3634_; 
v___f_3633_ = ((lean_object*)(l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__11));
v___x_3634_ = lean_apply_3(v_inst_3621_, lean_box(0), v___f_3633_, v_a_3623_);
return v___x_3634_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withDeprecationContextFromAttrs(lean_object* v_m_3635_, lean_object* v_00_u03b1_3636_, lean_object* v_inst_3637_, lean_object* v_attrs_3638_, lean_object* v_a_3639_){
_start:
{
lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; uint8_t v___x_3643_; 
v___x_3640_ = lean_unsigned_to_nat(0u);
v___x_3641_ = lean_array_get_size(v_attrs_3638_);
v___x_3642_ = ((lean_object*)(l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__9));
v___x_3643_ = lean_nat_dec_lt(v___x_3640_, v___x_3641_);
if (v___x_3643_ == 0)
{
lean_dec_ref(v_attrs_3638_);
lean_dec(v_inst_3637_);
return v_a_3639_;
}
else
{
if (v___x_3643_ == 0)
{
lean_dec_ref(v_attrs_3638_);
lean_dec(v_inst_3637_);
return v_a_3639_;
}
else
{
lean_object* v___f_3644_; size_t v___x_3645_; size_t v___x_3646_; lean_object* v___x_3647_; uint8_t v___x_3648_; 
v___f_3644_ = ((lean_object*)(l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__10));
v___x_3645_ = ((size_t)0ULL);
v___x_3646_ = lean_usize_of_nat(v___x_3641_);
v___x_3647_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_3642_, v___f_3644_, v_attrs_3638_, v___x_3645_, v___x_3646_);
v___x_3648_ = lean_unbox(v___x_3647_);
lean_dec(v___x_3647_);
if (v___x_3648_ == 0)
{
lean_dec(v_inst_3637_);
return v_a_3639_;
}
else
{
lean_object* v___f_3649_; lean_object* v___x_3650_; 
v___f_3649_ = ((lean_object*)(l_Lean_Elab_Term_withDeprecationContextFromAttrs___redArg___closed__11));
v___x_3650_ = lean_apply_3(v_inst_3637_, lean_box(0), v___f_3649_, v_a_3639_);
return v___x_3650_;
}
}
}
}
}
lean_object* runtime_initialize_Lean_DocString_Add(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_DeclModifiers(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_DocString_Add(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_DeclModifiers_0__Lean_initFn_00___x40_Lean_Elab_DeclModifiers_1403674367____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_linter_redundantVisibility = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_linter_redundantVisibility);
lean_dec_ref(res);
l_Lean_Elab_instInhabitedVisibility_default = _init_l_Lean_Elab_instInhabitedVisibility_default();
l_Lean_Elab_instInhabitedVisibility = _init_l_Lean_Elab_instInhabitedVisibility();
l_Lean_Elab_instInhabitedRecKind_default = _init_l_Lean_Elab_instInhabitedRecKind_default();
l_Lean_Elab_instInhabitedRecKind = _init_l_Lean_Elab_instInhabitedRecKind();
l_Lean_Elab_instInhabitedComputeKind_default = _init_l_Lean_Elab_instInhabitedComputeKind_default();
l_Lean_Elab_instInhabitedComputeKind = _init_l_Lean_Elab_instInhabitedComputeKind();
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Command(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_DeclModifiers(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_DocString_Add(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* initialize_Lean_Parser_Command(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_DeclModifiers(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_DocString_Add(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DeclModifiers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_DeclModifiers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_DeclModifiers(builtin);
}
#ifdef __cplusplus
}
#endif
