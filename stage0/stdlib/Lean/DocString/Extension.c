// Lean compiler output
// Module: Lean.DocString.Extension
// Imports: public import Lean.DeclarationRange public import Lean.DocString.Types public import Lean.DocString.DeferredCheck public import Init.Data.String.Extra public import Init.Data.String.TakeDrop public import Init.Data.String.Search public import Init.Data.String.Length import Init.Omega import Lean.PrivateName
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_instReprDeclarationRange_repr___redArg(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* l_Lean_Doc_instReprMathMode_repr(uint8_t, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_typeNameImpl(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_erase___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_String_removeLeadingSpaces(lean_object*);
lean_object* l_Lean_Environment_getModuleIdx_x3f(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArray_default___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedDeclarationRange_default;
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Array_repr___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MapDeclarationExtension_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_custom_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_custom_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_deferred_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_deferred_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprElabInline___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "ElabInline.custom"};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__0 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instReprElabInline___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__1 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_instReprElabInline___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__2 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__2_value;
static const lean_string_object l_Lean_instReprElabInline___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "(.mk "};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__3 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_instReprElabInline___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__3_value)}};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__4 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_instReprElabInline___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__2_value),((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__4_value)}};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__5 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__5_value;
static const lean_string_object l_Lean_instReprElabInline___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " _)"};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__6 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__6_value;
static const lean_ctor_object l_Lean_instReprElabInline___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__6_value)}};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__7 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__7_value;
static const lean_string_object l_Lean_instReprElabInline___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "ElabInline.deferred"};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__8 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__8_value;
static const lean_ctor_object l_Lean_instReprElabInline___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__8_value)}};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__9 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__9_value;
static const lean_ctor_object l_Lean_instReprElabInline___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprElabInline___lam__0___closed__10 = (const lean_object*)&l_Lean_instReprElabInline___lam__0___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_instReprElabInline___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprElabInline___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprElabInline___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprElabInline___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprElabInline___closed__0 = (const lean_object*)&l_Lean_instReprElabInline___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprElabInline = (const lean_object*)&l_Lean_instReprElabInline___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabBlock_custom_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabBlock_custom_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabBlock_deferred_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabBlock_deferred_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprElabBlock___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ElabBlock.custom"};
static const lean_object* l_Lean_instReprElabBlock___lam__0___closed__0 = (const lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instReprElabBlock___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instReprElabBlock___lam__0___closed__1 = (const lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_instReprElabBlock___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprElabBlock___lam__0___closed__2 = (const lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_instReprElabBlock___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__2_value),((lean_object*)&l_Lean_instReprElabInline___lam__0___closed__4_value)}};
static const lean_object* l_Lean_instReprElabBlock___lam__0___closed__3 = (const lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__3_value;
static const lean_string_object l_Lean_instReprElabBlock___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "ElabBlock.deferred"};
static const lean_object* l_Lean_instReprElabBlock___lam__0___closed__4 = (const lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_instReprElabBlock___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__4_value)}};
static const lean_object* l_Lean_instReprElabBlock___lam__0___closed__5 = (const lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_instReprElabBlock___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprElabBlock___lam__0___closed__6 = (const lean_object*)&l_Lean_instReprElabBlock___lam__0___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_instReprElabBlock___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprElabBlock___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprElabBlock___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprElabBlock___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprElabBlock___closed__0 = (const lean_object*)&l_Lean_instReprElabBlock___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprElabBlock = (const lean_object*)&l_Lean_instReprElabBlock___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_Inline_custom___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Inline_custom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Inline_deferred(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Block_custom___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Block_custom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_Block_deferred(lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedVersoDocString_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedVersoDocString_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedVersoDocString_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedVersoDocString_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedVersoDocString_default___closed__0_value),((lean_object*)&l_Lean_instInhabitedVersoDocString_default___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedVersoDocString_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedVersoDocString_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedVersoDocString_default = (const lean_object*)&l_Lean_instInhabitedVersoDocString_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedVersoDocString = (const lean_object*)&l_Lean_instInhabitedVersoDocString_default___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "doc"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "verso"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(146, 8, 133, 236, 68, 139, 240, 234)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(153, 72, 77, 160, 222, 42, 129, 126)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "whether to use Verso syntax in docstrings"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(3, 233, 138, 33, 66, 196, 218, 104)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(52, 198, 182, 78, 108, 58, 220, 60)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_doc_verso;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(146, 8, 133, 236, 68, 139, 240, 234)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(153, 72, 77, 160, 222, 42, 129, 126)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(237, 134, 110, 210, 89, 29, 102, 103)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 88, .m_capacity = 88, .m_length = 87, .m_data = "whether to use Verso syntax in module docstrings (falls back to `doc.verso` if not set)"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(3, 233, 138, 33, 66, 196, 218, 104)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(52, 198, 182, 78, 108, 58, 220, 60)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(228, 159, 139, 71, 221, 243, 206, 45)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_doc_verso_module;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1174734686____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1174734686____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_builtinDocStrings;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value;
static const lean_array_object l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "docStringExt"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(220, 176, 252, 112, 223, 70, 141, 135)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_docStringExt;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_array_object l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "DocString"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(205, 151, 103, 225, 164, 122, 118, 127)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Extension"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(231, 24, 255, 250, 40, 109, 111, 101)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__8_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(90, 73, 37, 46, 133, 14, 26, 13)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__8_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__8_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__9_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__8_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(251, 17, 71, 28, 211, 27, 155, 40)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__9_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__9_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__10_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inheritDocStringExt"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__10_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__10_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__11_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__9_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__10_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(124, 170, 221, 64, 52, 198, 31, 56)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__11_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__11_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__12_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__12_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__12_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_797151674____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_797151674____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_builtinVersoDocStrings;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value;
static const lean_array_object l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "versoDocStringExt"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(75, 29, 13, 95, 132, 33, 43, 178)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_versoDocStringExt;
LEAN_EXPORT struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addBuiltinDocString___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_removeBuiltinDocString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeBuiltinDocString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getBuiltinVersoDocStrings();
LEAN_EXPORT lean_object* l_Lean_getBuiltinVersoDocStrings___boxed(lean_object*);
static const lean_string_object l_Lean_throwIfHasDocString___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "invalid doc string, declaration `"};
static const lean_object* l_Lean_throwIfHasDocString___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_throwIfHasDocString___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_throwIfHasDocString___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwIfHasDocString___redArg___lam__0___closed__1;
static const lean_string_object l_Lean_throwIfHasDocString___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "` already has one"};
static const lean_object* l_Lean_throwIfHasDocString___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_throwIfHasDocString___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_throwIfHasDocString___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwIfHasDocString___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwIfHasDocString___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwIfHasDocString___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwIfHasDocString___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwIfHasDocString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addDocStringCore___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is in an imported module"};
static const lean_object* l_Lean_addDocStringCore___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_addDocStringCore___redArg___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_addDocStringCore___redArg___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addDocStringCore___redArg___lam__2___closed__1;
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_removeDocStringCore___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_removeDocStringCore___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_removeDocStringCore___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg___lam__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_removeDocStringCore___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "invalid doc string removal, declaration `"};
static const lean_object* l_Lean_removeDocStringCore___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_removeDocStringCore___redArg___lam__3___closed__0_value;
static lean_once_cell_t l_Lean_removeDocStringCore___redArg___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_removeDocStringCore___redArg___lam__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDocStringCore_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findInternalDocString_x3f(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_findInternalDocString_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__4(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__5(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__7(lean_object*, lean_object*);
static const lean_string_object l_Lean_addInheritedDocString___redArg___lam__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "invalid `[inherit_doc]` attribute, cycle detected"};
static const lean_object* l_Lean_addInheritedDocString___redArg___lam__8___closed__0 = (const lean_object*)&l_Lean_addInheritedDocString___redArg___lam__8___closed__0_value;
static lean_once_cell_t l_Lean_addInheritedDocString___redArg___lam__8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addInheritedDocString___redArg___lam__8___closed__1;
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addInheritedDocString___redArg___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "invalid `[inherit_doc]` attribute, declaration `"};
static const lean_object* l_Lean_addInheritedDocString___redArg___lam__10___closed__0 = (const lean_object*)&l_Lean_addInheritedDocString___redArg___lam__10___closed__0_value;
static lean_once_cell_t l_Lean_addInheritedDocString___redArg___lam__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addInheritedDocString___redArg___lam__10___closed__1;
static const lean_string_object l_Lean_addInheritedDocString___redArg___lam__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "` already has an `[inherit_doc]` attribute"};
static const lean_object* l_Lean_addInheritedDocString___redArg___lam__10___closed__2 = (const lean_object*)&l_Lean_addInheritedDocString___redArg___lam__10___closed__2_value;
static lean_once_cell_t l_Lean_addInheritedDocString___redArg___lam__10___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addInheritedDocString___redArg___lam__10___closed__3;
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_addInheritedDocString___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addInheritedDocString___redArg___closed__0 = (const lean_object*)&l_Lean_addInheritedDocString___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(lean_object*);
static const lean_array_object l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentArray_push___redArg, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "moduleDocExt"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__9_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(105, 198, 210, 20, 250, 243, 120, 74)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_moduleDocExt;
LEAN_EXPORT lean_object* l_Lean_addMainModuleDoc___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMainModuleDoc(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_getMainModuleDoc___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getMainModuleDoc___closed__0;
static lean_once_cell_t l_Lean_getMainModuleDoc___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getMainModuleDoc___closed__1;
static lean_once_cell_t l_Lean_getMainModuleDoc___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getMainModuleDoc___closed__2;
static lean_once_cell_t l_Lean_getMainModuleDoc___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getMainModuleDoc___closed__3;
LEAN_EXPORT lean_object* l_Lean_getMainModuleDoc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModuleDoc___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getModuleDoc_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getModuleDoc_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_getDocStringText___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unexpected doc string"};
static const lean_object* l_Lean_getDocStringText___redArg___closed__0 = (const lean_object*)&l_Lean_getDocStringText___redArg___closed__0_value;
static lean_once_cell_t l_Lean_getDocStringText___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getDocStringText___redArg___closed__1;
static const lean_string_object l_Lean_getDocStringText___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_getDocStringText___redArg___closed__2 = (const lean_object*)&l_Lean_getDocStringText___redArg___closed__2_value;
static const lean_string_object l_Lean_getDocStringText___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_getDocStringText___redArg___closed__3 = (const lean_object*)&l_Lean_getDocStringText___redArg___closed__3_value;
static const lean_string_object l_Lean_getDocStringText___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "commentBody"};
static const lean_object* l_Lean_getDocStringText___redArg___closed__4 = (const lean_object*)&l_Lean_getDocStringText___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_getDocStringText___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDocStringText(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_isVersoDocComment___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "versoCommentBody"};
static const lean_object* l_Lean_isVersoDocComment___closed__0 = (const lean_object*)&l_Lean_isVersoDocComment___closed__0_value;
static const lean_ctor_object l_Lean_isVersoDocComment___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_isVersoDocComment___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isVersoDocComment___closed__1_value_aux_0),((lean_object*)&l_Lean_getDocStringText___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_isVersoDocComment___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isVersoDocComment___closed__1_value_aux_1),((lean_object*)&l_Lean_getDocStringText___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_isVersoDocComment___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isVersoDocComment___closed__1_value_aux_2),((lean_object*)&l_Lean_isVersoDocComment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 150, 193, 173, 39, 149, 4, 235)}};
static const lean_object* l_Lean_isVersoDocComment___closed__1 = (const lean_object*)&l_Lean_isVersoDocComment___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_isVersoDocComment(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isVersoDocComment___boxed(lean_object*);
static const lean_array_object l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__0 = (const lean_object*)&l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__0_value;
static lean_once_cell_t l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_instInhabitedSnippet_default;
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_instInhabitedSnippet;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__2(lean_object*);
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Doc.Inline.text"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__0 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__0_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__0_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__1 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__1_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__2 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__2_value;
static lean_once_cell_t l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3;
static lean_once_cell_t l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Doc.Inline.emph"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__5 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__5_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__5_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__6 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__6_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__7 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__7_value;
static const lean_string_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__1 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__1_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__1_value)}};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__2 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__2_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5_spec__10_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__0 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__0_value;
static lean_once_cell_t l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__5;
static lean_once_cell_t l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6;
static const lean_ctor_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7_value;
static const lean_string_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__4 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__4_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__4_value)}};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8_value;
static const lean_string_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__9 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__9_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__9_value)}};
static const lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10 = (const lean_object*)&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8(lean_object*);
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Doc.Inline.bold"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__8 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__8_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__8_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__9 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__9_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__10 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__10_value;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Doc.Inline.code"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__11 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__11_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__11_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__12 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__12_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__13 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__13_value;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Doc.Inline.math"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__14 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__14_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__14_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__15 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__15_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__15_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__16 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__16_value;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Doc.Inline.linebreak"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__17 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__17_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__17_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__18 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__18_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__18_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__19 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__19_value;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Doc.Inline.link"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__20 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__20_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__20_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__21 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__21_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__21_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__22 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__22_value;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Doc.Inline.footnote"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__23 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__23_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__23_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__24 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__24_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__24_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__25 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__25_value;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Doc.Inline.image"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__26 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__26_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__26_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__27 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__27_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__27_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__28 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__28_value;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Doc.Inline.concat"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__29 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__29_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__29_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__30 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__30_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__30_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__31 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__31_value;
static const lean_string_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Doc.Inline.other"};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__32 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__32_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__32_value)}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__33 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__33_value;
static const lean_ctor_object l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__33_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__34 = (const lean_object*)&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__34_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2(lean_object*);
static const lean_string_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Doc.Block.para"};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__0_value)}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__1_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__2 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__2_value;
static const lean_string_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Doc.Block.code"};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__3 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__3_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__3_value)}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__4 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__4_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__5 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__5_value;
static const lean_string_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Doc.Block.ul"};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__6 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__6_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__6_value)}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__7 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__7_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__8 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__8_value;
static const lean_string_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__4 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__4_value)}};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5_value;
static const lean_string_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "contents"};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__1 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__1_value)}};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__2_value)}};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__3 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__3_value),((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5_value)}};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__6 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1_spec__7_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__5(lean_object*);
static const lean_string_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__9;
static lean_once_cell_t l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10;
static const lean_ctor_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__0_value)}};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__11 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__11_value;
static const lean_string_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__8 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__8_value)}};
static const lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__12 = (const lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8_spec__14_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3(lean_object*);
static const lean_string_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Doc.Block.ol"};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__9 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__9_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__9_value)}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__10 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__10_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__10_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__11 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__11_value;
static lean_once_cell_t l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__12;
static const lean_string_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Doc.Block.dl"};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__13 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__13_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__13_value)}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__14 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__14_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__14_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__15 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__15_value;
static const lean_string_object l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__0 = (const lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__0_value)}};
static const lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__1 = (const lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__1_value)}};
static const lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__2 = (const lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__2_value),((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5_value)}};
static const lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__3 = (const lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4;
static const lean_string_object l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "desc"};
static const lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__5 = (const lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__5_value)}};
static const lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__6 = (const lean_object*)&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11_spec__18_spec__26(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4(lean_object*);
static const lean_string_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Doc.Block.blockquote"};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__16 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__16_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__16_value)}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__17 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__17_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__17_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__18 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__18_value;
static const lean_string_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Doc.Block.concat"};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__19 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__19_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__19_value)}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__20 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__20_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__20_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__21 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__21_value;
static const lean_string_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Doc.Block.other"};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__22 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__22_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__22_value)}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__23 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__23_value;
static const lean_ctor_object l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__23_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__24 = (const lean_object*)&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__24_value;
LEAN_EXPORT lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0(lean_object*);
static const lean_string_object l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___closed__0 = (const lean_object*)&l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___closed__1 = (const lean_object*)&l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "title"};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__0 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__0_value)}};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__1 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__1_value)}};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__2 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__2_value),((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5_value)}};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__3 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__4;
static const lean_string_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "titleString"};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__5 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__5_value)}};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__6 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__7;
static const lean_string_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "metadata"};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__8 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__8_value)}};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__9 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__9_value;
static const lean_string_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "content"};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__10 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__10_value)}};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__11 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__12;
static const lean_string_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "subParts"};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__13 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__13_value;
static const lean_ctor_object l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__13_value)}};
static const lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__14 = (const lean_object*)&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__14_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31_spec__34(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31_spec__34_spec__35(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__11_spec__20(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__11(lean_object*, lean_object*);
static const lean_string_object l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__0 = (const lean_object*)&l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__0_value;
static const lean_string_object l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__1 = (const lean_object*)&l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__1_value;
static lean_once_cell_t l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__2;
static lean_once_cell_t l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__3;
static const lean_ctor_object l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__0_value)}};
static const lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__4 = (const lean_object*)&l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__4_value;
static const lean_ctor_object l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__1_value)}};
static const lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__5 = (const lean_object*)&l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4_spec__13_spec__23(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4_spec__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1(lean_object*);
static const lean_string_object l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "text"};
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__0 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__1 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__2 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__2_value),((lean_object*)&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5_value)}};
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__3 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "sections"};
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__4 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__5 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__5_value;
static const lean_string_object l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "declarationRange"};
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__6 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__6_value;
static const lean_ctor_object l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__6_value)}};
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__7 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__7_value;
static lean_once_cell_t l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__8;
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_VersoModuleDocs_instReprSnippet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_VersoModuleDocs_instReprSnippet_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_VersoModuleDocs_instReprSnippet___closed__0 = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_VersoModuleDocs_instReprSnippet = (const lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_VersoModuleDocs_Snippet_canNestIn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_canNestIn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_terminalNesting(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_terminalNesting___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_addBlock(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_addPart(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedVersoModuleDocs_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedVersoModuleDocs_default___closed__0;
static lean_once_cell_t l_Lean_instInhabitedVersoModuleDocs_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedVersoModuleDocs_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedVersoModuleDocs_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedVersoModuleDocs;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_terminalNesting(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_terminalNesting___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprVersoModuleDocs___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "snippets := "};
static const lean_object* l_Lean_instReprVersoModuleDocs___lam__0___closed__0 = (const lean_object*)&l_Lean_instReprVersoModuleDocs___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instReprVersoModuleDocs___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprVersoModuleDocs___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instReprVersoModuleDocs___lam__0___closed__1 = (const lean_object*)&l_Lean_instReprVersoModuleDocs___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_instReprVersoModuleDocs___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprVersoModuleDocs___lam__0___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprVersoModuleDocs___lam__0___closed__2 = (const lean_object*)&l_Lean_instReprVersoModuleDocs___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_instReprVersoModuleDocs___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprVersoModuleDocs___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprVersoModuleDocs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprVersoModuleDocs___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_VersoModuleDocs_instReprSnippet___closed__0_value)} };
static const lean_object* l_Lean_instReprVersoModuleDocs___closed__0 = (const lean_object*)&l_Lean_instReprVersoModuleDocs___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprVersoModuleDocs = (const lean_object*)&l_Lean_instReprVersoModuleDocs___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_VersoModuleDocs_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_isEmpty___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_VersoModuleDocs_canAdd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_canAdd___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_VersoModuleDocs_add___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Can't nest this snippet here"};
static const lean_object* l_Lean_VersoModuleDocs_add___closed__0 = (const lean_object*)&l_Lean_VersoModuleDocs_add___closed__0_value;
static const lean_ctor_object l_Lean_VersoModuleDocs_add___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_VersoModuleDocs_add___closed__0_value)}};
static const lean_object* l_Lean_VersoModuleDocs_add___closed__1 = (const lean_object*)&l_Lean_VersoModuleDocs_add___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_VersoModuleDocs_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_add___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_VersoModuleDocs_add_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_VersoModuleDocs_add_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.DocString.Extension"};
static const lean_object* l_Lean_VersoModuleDocs_add_x21___closed__0 = (const lean_object*)&l_Lean_VersoModuleDocs_add_x21___closed__0_value;
static const lean_string_object l_Lean_VersoModuleDocs_add_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.VersoModuleDocs.add!"};
static const lean_object* l_Lean_VersoModuleDocs_add_x21___closed__1 = (const lean_object*)&l_Lean_VersoModuleDocs_add_x21___closed__1_value;
static lean_once_cell_t l_Lean_VersoModuleDocs_add_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_VersoModuleDocs_add_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_add_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_level(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_level___boxed(lean_object*);
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Can't close a section: none are open"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___closed__0 = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___closed__0_value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___closed__0_value)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___closed__1 = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_closeAll(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_closeAll___boxed(lean_object*);
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Invalid nesting: expected at most "};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___closed__0 = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___closed__0_value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " but got "};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___closed__1 = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Can't add content after sub-parts"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___closed__0 = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___closed__0_value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___closed__0_value)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___closed__1 = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_VersoModuleDocs_assemble___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__0_value),((lean_object*)&l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__0_value),((lean_object*)&l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__0_value)}};
static const lean_object* l_Lean_VersoModuleDocs_assemble___closed__0 = (const lean_object*)&l_Lean_VersoModuleDocs_assemble___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_VersoModuleDocs_assemble(lean_object*);
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_assemble___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(lean_object*);
static const lean_array_object l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_VersoModuleDocs_add_x21, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "versoModuleDocExt"};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__9_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(39, 74, 101, 232, 220, 166, 152, 230)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_versoModuleDocExt;
static lean_once_cell_t l_Lean_getMainVersoModuleDocs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getMainVersoModuleDocs___closed__0;
static lean_once_cell_t l_Lean_getMainVersoModuleDocs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getMainVersoModuleDocs___closed__1;
static lean_once_cell_t l_Lean_getMainVersoModuleDocs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getMainVersoModuleDocs___closed__2;
LEAN_EXPORT lean_object* l_Lean_getMainVersoModuleDocs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainVersoModuleDocs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getVersoModuleDocs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getVersoModuleDocs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getVersoModuleDoc_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getVersoModuleDoc_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModuleDocSnippet___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addVersoModuleDocSnippet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Can't add - incorrect nesting "};
static const lean_object* l_Lean_addVersoModuleDocSnippet___closed__0 = (const lean_object*)&l_Lean_addVersoModuleDocSnippet___closed__0_value;
static const lean_string_object l_Lean_addVersoModuleDocSnippet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addVersoModuleDocSnippet___closed__1 = (const lean_object*)&l_Lean_addVersoModuleDocSnippet___closed__1_value;
static const lean_string_object l_Lean_addVersoModuleDocSnippet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "(expected at most "};
static const lean_object* l_Lean_addVersoModuleDocSnippet___closed__2 = (const lean_object*)&l_Lean_addVersoModuleDocSnippet___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoModuleDocSnippet(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addVersoModuleDocSnippet___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_ElabInline_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
lean_object* v_val_7_; lean_object* v___x_8_; 
v_val_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_val_7_);
lean_dec_ref(v_t_5_);
v___x_8_ = lean_apply_1(v_k_6_, v_val_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_ElabInline_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabInline_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_ElabInline_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabInline_custom_elim___redArg(lean_object* v_t_21_, lean_object* v_custom_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lean_ElabInline_ctorElim___redArg(v_t_21_, v_custom_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabInline_custom_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_custom_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_ElabInline_ctorElim___redArg(v_t_25_, v_custom_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabInline_deferred_elim___redArg(lean_object* v_t_29_, lean_object* v_deferred_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_ElabInline_ctorElim___redArg(v_t_29_, v_deferred_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabInline_deferred_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_deferred_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_ElabInline_ctorElim___redArg(v_t_33_, v_deferred_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprElabInline___lam__0(lean_object* v_v_58_, lean_object* v_x_59_){
_start:
{
if (lean_ptr_tag(v_v_58_) == 0)
{
lean_object* v_val_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; lean_object* v___x_69_; 
v_val_60_ = lean_ctor_get(v_v_58_, 0);
lean_inc(v_val_60_);
lean_dec_ref_known(v_v_58_, 1);
v___x_61_ = ((lean_object*)(l_Lean_instReprElabInline___lam__0___closed__5));
v___x_62_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_60_);
lean_dec(v_val_60_);
v___x_63_ = lean_unsigned_to_nat(0u);
v___x_64_ = l_Lean_Name_reprPrec(v___x_62_, v___x_63_);
v___x_65_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_61_);
lean_ctor_set(v___x_65_, 1, v___x_64_);
v___x_66_ = ((lean_object*)(l_Lean_instReprElabInline___lam__0___closed__7));
v___x_67_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_65_);
lean_ctor_set(v___x_67_, 1, v___x_66_);
v___x_68_ = 0;
v___x_69_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_69_, 0, v___x_67_);
lean_ctor_set_uint8(v___x_69_, sizeof(void*)*1, v___x_68_);
return v___x_69_;
}
else
{
lean_object* v_index_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_82_; 
v_index_70_ = lean_ctor_get(v_v_58_, 0);
v_isSharedCheck_82_ = !lean_is_exclusive(v_v_58_);
if (v_isSharedCheck_82_ == 0)
{
v___x_72_ = v_v_58_;
v_isShared_73_ = v_isSharedCheck_82_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_index_70_);
lean_dec(v_v_58_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_82_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_77_; 
v___x_74_ = ((lean_object*)(l_Lean_instReprElabInline___lam__0___closed__10));
v___x_75_ = l_Nat_reprFast(v_index_70_);
lean_dec(v_index_70_);
if (v_isShared_73_ == 0)
{
lean_ctor_set_tag(v___x_72_, 3);
lean_ctor_set(v___x_72_, 0, v___x_75_);
v___x_77_ = v___x_72_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_81_; 
v_reuseFailAlloc_81_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_81_, 0, v___x_75_);
v___x_77_ = v_reuseFailAlloc_81_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
lean_object* v___x_78_; uint8_t v___x_79_; lean_object* v___x_80_; 
v___x_78_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_74_);
lean_ctor_set(v___x_78_, 1, v___x_77_);
v___x_79_ = 0;
v___x_80_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_80_, 0, v___x_78_);
lean_ctor_set_uint8(v___x_80_, sizeof(void*)*1, v___x_79_);
return v___x_80_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprElabInline___lam__0___boxed(lean_object* v_v_83_, lean_object* v_x_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l_Lean_instReprElabInline___lam__0(v_v_83_, v_x_84_);
lean_dec(v_x_84_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorIdx___impl(lean_object* v_x_88_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = lean_obj_tag_nat(v_x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorIdx___impl___boxed(lean_object* v_x_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_ElabBlock_ctorIdx___impl(v_x_90_);
lean_dec_ref(v_x_90_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorElim___redArg(lean_object* v_t_92_, lean_object* v_k_93_){
_start:
{
lean_object* v_val_94_; lean_object* v___x_95_; 
v_val_94_ = lean_ctor_get(v_t_92_, 0);
lean_inc(v_val_94_);
lean_dec_ref(v_t_92_);
v___x_95_ = lean_apply_1(v_k_93_, v_val_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorElim(lean_object* v_motive_96_, lean_object* v_ctorIdx_97_, lean_object* v_t_98_, lean_object* v_h_99_, lean_object* v_k_100_){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = l_Lean_ElabBlock_ctorElim___redArg(v_t_98_, v_k_100_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_ctorElim___boxed(lean_object* v_motive_102_, lean_object* v_ctorIdx_103_, lean_object* v_t_104_, lean_object* v_h_105_, lean_object* v_k_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_Lean_ElabBlock_ctorElim(v_motive_102_, v_ctorIdx_103_, v_t_104_, v_h_105_, v_k_106_);
lean_dec(v_ctorIdx_103_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_custom_elim___redArg(lean_object* v_t_108_, lean_object* v_custom_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = l_Lean_ElabBlock_ctorElim___redArg(v_t_108_, v_custom_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_custom_elim(lean_object* v_motive_111_, lean_object* v_t_112_, lean_object* v_h_113_, lean_object* v_custom_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = l_Lean_ElabBlock_ctorElim___redArg(v_t_112_, v_custom_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_deferred_elim___redArg(lean_object* v_t_116_, lean_object* v_deferred_117_){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = l_Lean_ElabBlock_ctorElim___redArg(v_t_116_, v_deferred_117_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_ElabBlock_deferred_elim(lean_object* v_motive_119_, lean_object* v_t_120_, lean_object* v_h_121_, lean_object* v_deferred_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l_Lean_ElabBlock_ctorElim___redArg(v_t_120_, v_deferred_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprElabBlock___lam__0(lean_object* v_v_139_, lean_object* v_x_140_){
_start:
{
if (lean_ptr_tag(v_v_139_) == 0)
{
lean_object* v_val_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; lean_object* v___x_150_; 
v_val_141_ = lean_ctor_get(v_v_139_, 0);
lean_inc(v_val_141_);
lean_dec_ref_known(v_v_139_, 1);
v___x_142_ = ((lean_object*)(l_Lean_instReprElabBlock___lam__0___closed__3));
v___x_143_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_141_);
lean_dec(v_val_141_);
v___x_144_ = lean_unsigned_to_nat(0u);
v___x_145_ = l_Lean_Name_reprPrec(v___x_143_, v___x_144_);
v___x_146_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_146_, 0, v___x_142_);
lean_ctor_set(v___x_146_, 1, v___x_145_);
v___x_147_ = ((lean_object*)(l_Lean_instReprElabInline___lam__0___closed__7));
v___x_148_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_148_, 0, v___x_146_);
lean_ctor_set(v___x_148_, 1, v___x_147_);
v___x_149_ = 0;
v___x_150_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_150_, 0, v___x_148_);
lean_ctor_set_uint8(v___x_150_, sizeof(void*)*1, v___x_149_);
return v___x_150_;
}
else
{
lean_object* v_index_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_163_; 
v_index_151_ = lean_ctor_get(v_v_139_, 0);
v_isSharedCheck_163_ = !lean_is_exclusive(v_v_139_);
if (v_isSharedCheck_163_ == 0)
{
v___x_153_ = v_v_139_;
v_isShared_154_ = v_isSharedCheck_163_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_index_151_);
lean_dec(v_v_139_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_163_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_155_ = ((lean_object*)(l_Lean_instReprElabBlock___lam__0___closed__6));
v___x_156_ = l_Nat_reprFast(v_index_151_);
lean_dec(v_index_151_);
if (v_isShared_154_ == 0)
{
lean_ctor_set_tag(v___x_153_, 3);
lean_ctor_set(v___x_153_, 0, v___x_156_);
v___x_158_ = v___x_153_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_156_);
v___x_158_ = v_reuseFailAlloc_162_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_159_; uint8_t v___x_160_; lean_object* v___x_161_; 
v___x_159_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_155_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
v___x_160_ = 0;
v___x_161_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_161_, 0, v___x_159_);
lean_ctor_set_uint8(v___x_161_, sizeof(void*)*1, v___x_160_);
return v___x_161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprElabBlock___lam__0___boxed(lean_object* v_v_164_, lean_object* v_x_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l_Lean_instReprElabBlock___lam__0(v_v_164_, v_x_165_);
lean_dec(v_x_165_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Inline_custom___redArg(lean_object* v_inst_169_, lean_object* v_val_170_, lean_object* v_content_171_){
_start:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_172_, 0, v_inst_169_);
lean_ctor_set(v___x_172_, 1, v_val_170_);
v___x_173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
v___x_174_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_173_);
lean_ctor_set(v___x_174_, 1, v_content_171_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Inline_custom(lean_object* v_00_u03b1_175_, lean_object* v_inst_176_, lean_object* v_val_177_, lean_object* v_content_178_){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_179_, 0, v_inst_176_);
lean_ctor_set(v___x_179_, 1, v_val_177_);
v___x_180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
v___x_181_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
lean_ctor_set(v___x_181_, 1, v_content_178_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Inline_deferred(lean_object* v_index_182_, lean_object* v_content_183_){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_184_, 0, v_index_182_);
v___x_185_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
lean_ctor_set(v___x_185_, 1, v_content_183_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Block_custom___redArg(lean_object* v_inst_186_, lean_object* v_val_187_, lean_object* v_content_188_){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_189_, 0, v_inst_186_);
lean_ctor_set(v___x_189_, 1, v_val_187_);
v___x_190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
v___x_191_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
lean_ctor_set(v___x_191_, 1, v_content_188_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Block_custom(lean_object* v_00_u03b1_192_, lean_object* v_inst_193_, lean_object* v_val_194_, lean_object* v_content_195_){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_196_, 0, v_inst_193_);
lean_ctor_set(v___x_196_, 1, v_val_194_);
v___x_197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
v___x_198_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v_content_195_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_Block_deferred(lean_object* v_index_199_, lean_object* v_content_200_){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_201_, 0, v_index_199_);
v___x_202_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
lean_ctor_set(v___x_202_, 1, v_content_200_);
return v___x_202_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__spec__0(lean_object* v_name_209_, lean_object* v_decl_210_, lean_object* v_ref_211_){
_start:
{
lean_object* v_defValue_213_; lean_object* v_descr_214_; lean_object* v_deprecation_x3f_215_; lean_object* v___x_216_; uint8_t v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v_defValue_213_ = lean_ctor_get(v_decl_210_, 0);
v_descr_214_ = lean_ctor_get(v_decl_210_, 1);
v_deprecation_x3f_215_ = lean_ctor_get(v_decl_210_, 2);
v___x_216_ = lean_alloc_ctor(1, 0, 1);
v___x_217_ = lean_unbox(v_defValue_213_);
lean_ctor_set_uint8(v___x_216_, 0, v___x_217_);
lean_inc(v_deprecation_x3f_215_);
lean_inc_ref(v_descr_214_);
lean_inc_n(v_name_209_, 2);
v___x_218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_218_, 0, v_name_209_);
lean_ctor_set(v___x_218_, 1, v_ref_211_);
lean_ctor_set(v___x_218_, 2, v___x_216_);
lean_ctor_set(v___x_218_, 3, v_descr_214_);
lean_ctor_set(v___x_218_, 4, v_deprecation_x3f_215_);
v___x_219_ = lean_register_option(v_name_209_, v___x_218_);
if (lean_ptr_tag(v___x_219_) == 0)
{
lean_object* v___x_220_; uint8_t v_tag_221_; 
lean_dec_ref_known(v___x_219_, 1);
lean_inc(v_defValue_213_);
v___x_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_220_, 0, v_name_209_);
lean_ctor_set(v___x_220_, 1, v_defValue_213_);
v_tag_221_ = 0;
struct lean_results_1 _res = {v___x_220_, v_tag_221_};
return _res;
}
else
{
lean_object* v_a_222_; uint8_t v_tag_223_; 
lean_dec(v_name_209_);
v_a_222_ = lean_ctor_get(v___x_219_, 0);
lean_inc(v_a_222_);
lean_dec_ref_known(v___x_219_, 1);
v_tag_223_ = 1;
struct lean_results_1 _res = {v_a_222_, v_tag_223_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_224_, lean_object* v_decl_225_, lean_object* v_ref_226_, lean_object* v_a_227_){
_start:
{
lean_object* v_res_228_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__spec__0(v_name_224_, v_decl_225_, v_ref_226_);
v_res_228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_228_, 0, _res.v0);
}
lean_dec_ref(v_decl_225_);
return v_res_228_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_246_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_));
v___x_247_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_));
v___x_248_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__6_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__spec__0(v___x_246_, v___x_247_, v___x_248_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4____boxed(lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_();
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
return v_res_252_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_270_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__1_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_));
v___x_271_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_));
v___x_272_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__4_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4__spec__0(v___x_270_, v___x_271_, v___x_272_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4____boxed(lean_object* v_a_275_){
_start:
{
lean_object* v_res_276_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4_();
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
return v_res_276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1174734686____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v_tag_280_; 
v___x_278_ = lean_box(1);
v___x_279_ = lean_st_mk_ref(v___x_278_);
v_tag_280_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_280_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1174734686____hygCtx___hyg_2____boxed(lean_object* v_a_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1174734686____hygCtx___hyg_2_();
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_283_, lean_object* v_x_284_){
_start:
{
if (!lean_is_scalar(v_x_284_))
{
lean_object* v_k_285_; lean_object* v_v_286_; lean_object* v_l_287_; lean_object* v_r_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v_k_285_ = lean_ctor_get(v_x_284_, 1);
v_v_286_ = lean_ctor_get(v_x_284_, 2);
v_l_287_ = lean_ctor_get(v_x_284_, 3);
v_r_288_ = lean_ctor_get(v_x_284_, 4);
v___x_289_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0_spec__0(v_init_283_, v_l_287_);
lean_inc(v_v_286_);
lean_inc(v_k_285_);
v___x_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_290_, 0, v_k_285_);
lean_ctor_set(v___x_290_, 1, v_v_286_);
v___x_291_ = lean_array_push(v___x_289_, v___x_290_);
v_init_283_ = v___x_291_;
v_x_284_ = v_r_288_;
goto _start;
}
else
{
return v_init_283_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_293_, lean_object* v_x_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0_spec__0(v_init_293_, v_x_294_);
lean_dec(v_x_294_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_(lean_object* v_x_300_, lean_object* v_s_301_){
_start:
{
lean_object* v___x_302_; lean_object* v_ents_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_302_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_));
v_ents_303_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0_spec__0(v___x_302_, v_s_301_);
v___x_304_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_));
lean_inc_ref(v_ents_303_);
v___x_305_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
lean_ctor_set(v___x_305_, 1, v_ents_303_);
lean_ctor_set(v___x_305_, 2, v_ents_303_);
return v___x_305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2____boxed(lean_object* v_x_306_, lean_object* v_s_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_(v_x_306_, v_s_307_);
lean_dec(v_s_307_);
lean_dec_ref(v_x_306_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_317_; lean_object* v___x_318_; lean_object* v___x_319_; uint8_t v___x_320_; 
v___f_317_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_));
v___x_318_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_));
v___x_319_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_));
v___x_320_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_318_, v___x_319_, v___x_320_, v___f_317_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2____boxed(lean_object* v_a_323_){
_start:
{
lean_object* v_res_324_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_();
v_res_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_324_, 0, _res.v0);
}
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0(lean_object* v_init_325_, lean_object* v_t_326_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0_spec__0(v_init_325_, v_t_326_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_328_, lean_object* v_t_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2__spec__0(v_init_328_, v_t_329_);
lean_dec(v_t_329_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_331_, lean_object* v_x_332_){
_start:
{
if (!lean_is_scalar(v_x_332_))
{
lean_object* v_k_333_; lean_object* v_v_334_; lean_object* v_l_335_; lean_object* v_r_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v_k_333_ = lean_ctor_get(v_x_332_, 1);
v_v_334_ = lean_ctor_get(v_x_332_, 2);
v_l_335_ = lean_ctor_get(v_x_332_, 3);
v_r_336_ = lean_ctor_get(v_x_332_, 4);
v___x_337_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0_spec__0(v_init_331_, v_l_335_);
lean_inc(v_v_334_);
lean_inc(v_k_333_);
v___x_338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_338_, 0, v_k_333_);
lean_ctor_set(v___x_338_, 1, v_v_334_);
v___x_339_ = lean_array_push(v___x_337_, v___x_338_);
v_init_331_ = v___x_339_;
v_x_332_ = v_r_336_;
goto _start;
}
else
{
return v_init_331_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_341_, lean_object* v_x_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0_spec__0(v_init_341_, v_x_342_);
lean_dec(v_x_342_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_(lean_object* v_x_348_, lean_object* v_s_349_){
_start:
{
lean_object* v___x_350_; lean_object* v_ents_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_350_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_));
v_ents_351_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0_spec__0(v___x_350_, v_s_349_);
v___x_352_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_));
lean_inc_ref(v_ents_351_);
v___x_353_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v_ents_351_);
lean_ctor_set(v___x_353_, 2, v_ents_351_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2____boxed(lean_object* v_x_354_, lean_object* v_s_355_){
_start:
{
lean_object* v_res_356_; 
v_res_356_ = l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_(v_x_354_, v_s_355_);
lean_dec(v_s_355_);
lean_dec_ref(v_x_354_);
return v_res_356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_386_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v___f_386_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_));
v___x_387_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__11_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_));
v___x_388_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__12_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_));
v___x_389_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_387_, v___x_388_, v___x_389_, v___f_386_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2____boxed(lean_object* v_a_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2_();
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0(lean_object* v_init_394_, lean_object* v_t_395_){
_start:
{
lean_object* v___x_396_; 
v___x_396_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0_spec__0(v_init_394_, v_t_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_397_, lean_object* v_t_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2__spec__0(v_init_397_, v_t_398_);
lean_dec(v_t_398_);
return v_res_399_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_797151674____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; uint8_t v_tag_403_; 
v___x_401_ = lean_box(1);
v___x_402_ = lean_st_mk_ref(v___x_401_);
v_tag_403_ = 0;
struct lean_results_1 _res = {v___x_402_, v_tag_403_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_797151674____hygCtx___hyg_2____boxed(lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_797151674____hygCtx___hyg_2_();
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_406_, lean_object* v_x_407_){
_start:
{
if (!lean_is_scalar(v_x_407_))
{
lean_object* v_k_408_; lean_object* v_v_409_; lean_object* v_l_410_; lean_object* v_r_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v_k_408_ = lean_ctor_get(v_x_407_, 1);
v_v_409_ = lean_ctor_get(v_x_407_, 2);
v_l_410_ = lean_ctor_get(v_x_407_, 3);
v_r_411_ = lean_ctor_get(v_x_407_, 4);
v___x_412_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0_spec__0(v_init_406_, v_l_410_);
lean_inc(v_v_409_);
lean_inc(v_k_408_);
v___x_413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_413_, 0, v_k_408_);
lean_ctor_set(v___x_413_, 1, v_v_409_);
v___x_414_ = lean_array_push(v___x_412_, v___x_413_);
v_init_406_ = v___x_414_;
v_x_407_ = v_r_411_;
goto _start;
}
else
{
return v_init_406_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_416_, lean_object* v_x_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0_spec__0(v_init_416_, v_x_417_);
lean_dec(v_x_417_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_(lean_object* v_x_423_, lean_object* v_s_424_){
_start:
{
lean_object* v___x_425_; lean_object* v_ents_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_425_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_));
v_ents_426_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0_spec__0(v___x_425_, v_s_424_);
v___x_427_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_));
lean_inc_ref(v_ents_426_);
v___x_428_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_428_, 0, v___x_427_);
lean_ctor_set(v___x_428_, 1, v_ents_426_);
lean_ctor_set(v___x_428_, 2, v_ents_426_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2____boxed(lean_object* v_x_429_, lean_object* v_s_430_){
_start:
{
lean_object* v_res_431_; 
v_res_431_ = l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_(v_x_429_, v_s_430_);
lean_dec(v_s_430_);
lean_dec_ref(v_x_429_);
return v_res_431_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_438_; lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v___f_438_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__0_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_));
v___x_439_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__2_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_));
v___x_440_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__3_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2_));
v___x_441_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_439_, v___x_440_, v___x_441_, v___f_438_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2____boxed(lean_object* v_a_444_){
_start:
{
lean_object* v_res_445_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2_();
v_res_445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_445_, 0, _res.v0);
}
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0(lean_object* v_init_446_, lean_object* v_t_447_){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0_spec__0(v_init_446_, v_t_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_449_, lean_object* v_t_450_){
_start:
{
lean_object* v_res_451_; 
v_res_451_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2__spec__0(v_init_449_, v_t_450_);
lean_dec(v_t_450_);
return v_res_451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addBuiltinDocString(lean_object* v_declName_452_, lean_object* v_docString_453_){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v_tag_459_; 
v___x_455_ = l___private_Lean_DocString_Extension_0__Lean_builtinDocStrings;
v___x_456_ = lean_st_ref_take(v___x_455_);
v___x_457_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_declName_452_, v_docString_453_, v___x_456_);
v___x_458_ = lean_st_ref_put(v___x_455_, v___x_457_);
v_tag_459_ = 0;
struct lean_results_1 _res = {v___x_458_, v_tag_459_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addBuiltinDocString___boxed(lean_object* v_declName_460_, lean_object* v_docString_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l_Lean_addBuiltinDocString(v_declName_460_, v_docString_461_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg(lean_object* v_k_464_, lean_object* v_t_465_){
_start:
{
if (!lean_is_scalar(v_t_465_))
{
lean_object* v_k_466_; lean_object* v_v_467_; lean_object* v_l_468_; lean_object* v_r_469_; lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_1096_; 
v_k_466_ = lean_ctor_get(v_t_465_, 1);
v_v_467_ = lean_ctor_get(v_t_465_, 2);
v_l_468_ = lean_ctor_get(v_t_465_, 3);
v_r_469_ = lean_ctor_get(v_t_465_, 4);
v_isSharedCheck_1096_ = !lean_is_exclusive(v_t_465_);
if (v_isSharedCheck_1096_ == 0)
{
lean_object* v_unused_1097_; 
v_unused_1097_ = lean_ctor_get(v_t_465_, 0);
lean_dec(v_unused_1097_);
v___x_471_ = v_t_465_;
v_isShared_472_ = v_isSharedCheck_1096_;
goto v_resetjp_470_;
}
else
{
lean_inc(v_r_469_);
lean_inc(v_l_468_);
lean_inc(v_v_467_);
lean_inc(v_k_466_);
lean_dec(v_t_465_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_1096_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
uint8_t v___x_473_; 
v___x_473_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_464_, v_k_466_);
switch(v___x_473_)
{
case 0:
{
lean_object* v_impl_474_; lean_object* v___x_475_; 
v_impl_474_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg(v_k_464_, v_l_468_);
v___x_475_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_474_))
{
if (!lean_is_scalar(v_r_469_))
{
lean_object* v_size_476_; lean_object* v_size_477_; lean_object* v_k_478_; lean_object* v_v_479_; lean_object* v_l_480_; lean_object* v_r_481_; lean_object* v___x_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
v_size_476_ = lean_ctor_get(v_impl_474_, 0);
v_size_477_ = lean_ctor_get(v_r_469_, 0);
v_k_478_ = lean_ctor_get(v_r_469_, 1);
v_v_479_ = lean_ctor_get(v_r_469_, 2);
v_l_480_ = lean_ctor_get(v_r_469_, 3);
lean_inc(v_l_480_);
v_r_481_ = lean_ctor_get(v_r_469_, 4);
v___x_482_ = lean_unsigned_to_nat(3u);
v___x_483_ = lean_nat_mul(v___x_482_, v_size_476_);
v___x_484_ = lean_nat_dec_lt(v___x_483_, v_size_477_);
lean_dec(v___x_483_);
if (v___x_484_ == 0)
{
lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_488_; 
lean_dec(v_l_480_);
v___x_485_ = lean_nat_add(v___x_475_, v_size_476_);
v___x_486_ = lean_nat_add(v___x_485_, v_size_477_);
lean_dec(v___x_485_);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 3, v_impl_474_);
lean_ctor_set(v___x_471_, 0, v___x_486_);
v___x_488_ = v___x_471_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v___x_486_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_impl_474_);
lean_ctor_set(v_reuseFailAlloc_489_, 4, v_r_469_);
v___x_488_ = v_reuseFailAlloc_489_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
return v___x_488_;
}
}
else
{
lean_object* v___x_491_; uint8_t v_isShared_492_; uint8_t v_isSharedCheck_544_; 
lean_inc(v_r_481_);
lean_inc(v_v_479_);
lean_inc(v_k_478_);
lean_inc(v_size_477_);
v_isSharedCheck_544_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_544_ == 0)
{
lean_object* v_unused_545_; lean_object* v_unused_546_; lean_object* v_unused_547_; lean_object* v_unused_548_; lean_object* v_unused_549_; 
v_unused_545_ = lean_ctor_get(v_r_469_, 4);
lean_dec(v_unused_545_);
v_unused_546_ = lean_ctor_get(v_r_469_, 3);
lean_dec(v_unused_546_);
v_unused_547_ = lean_ctor_get(v_r_469_, 2);
lean_dec(v_unused_547_);
v_unused_548_ = lean_ctor_get(v_r_469_, 1);
lean_dec(v_unused_548_);
v_unused_549_ = lean_ctor_get(v_r_469_, 0);
lean_dec(v_unused_549_);
v___x_491_ = v_r_469_;
v_isShared_492_ = v_isSharedCheck_544_;
goto v_resetjp_490_;
}
else
{
lean_dec(v_r_469_);
v___x_491_ = lean_box(0);
v_isShared_492_ = v_isSharedCheck_544_;
goto v_resetjp_490_;
}
v_resetjp_490_:
{
lean_object* v_size_493_; lean_object* v_k_494_; lean_object* v_v_495_; lean_object* v_l_496_; lean_object* v_r_497_; lean_object* v_size_498_; lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v___x_501_; 
v_size_493_ = lean_ctor_get(v_l_480_, 0);
v_k_494_ = lean_ctor_get(v_l_480_, 1);
v_v_495_ = lean_ctor_get(v_l_480_, 2);
v_l_496_ = lean_ctor_get(v_l_480_, 3);
v_r_497_ = lean_ctor_get(v_l_480_, 4);
v_size_498_ = lean_ctor_get(v_r_481_, 0);
v___x_499_ = lean_unsigned_to_nat(2u);
v___x_500_ = lean_nat_mul(v___x_499_, v_size_498_);
v___x_501_ = lean_nat_dec_lt(v_size_493_, v___x_500_);
lean_dec(v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_529_; 
lean_inc(v_r_497_);
lean_inc(v_l_496_);
lean_inc(v_v_495_);
lean_inc(v_k_494_);
v_isSharedCheck_529_ = !lean_is_exclusive(v_l_480_);
if (v_isSharedCheck_529_ == 0)
{
lean_object* v_unused_530_; lean_object* v_unused_531_; lean_object* v_unused_532_; lean_object* v_unused_533_; lean_object* v_unused_534_; 
v_unused_530_ = lean_ctor_get(v_l_480_, 4);
lean_dec(v_unused_530_);
v_unused_531_ = lean_ctor_get(v_l_480_, 3);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_l_480_, 2);
lean_dec(v_unused_532_);
v_unused_533_ = lean_ctor_get(v_l_480_, 1);
lean_dec(v_unused_533_);
v_unused_534_ = lean_ctor_get(v_l_480_, 0);
lean_dec(v_unused_534_);
v___x_503_ = v_l_480_;
v_isShared_504_ = v_isSharedCheck_529_;
goto v_resetjp_502_;
}
else
{
lean_dec(v_l_480_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_529_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___y_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_519_; 
v___x_505_ = lean_nat_add(v___x_475_, v_size_476_);
v___x_506_ = lean_nat_add(v___x_505_, v_size_477_);
lean_dec(v_size_477_);
if (!lean_is_scalar(v_l_496_))
{
lean_object* v_size_527_; 
v_size_527_ = lean_ctor_get(v_l_496_, 0);
lean_inc(v_size_527_);
v___y_519_ = v_size_527_;
goto v___jp_518_;
}
else
{
lean_object* v___x_528_; 
v___x_528_ = lean_unsigned_to_nat(0u);
v___y_519_ = v___x_528_;
goto v___jp_518_;
}
v___jp_507_:
{
lean_object* v___x_511_; lean_object* v___x_513_; 
v___x_511_ = lean_nat_add(v___y_508_, v___y_510_);
lean_dec(v___y_510_);
lean_dec(v___y_508_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 4, v_r_481_);
lean_ctor_set(v___x_503_, 3, v_r_497_);
lean_ctor_set(v___x_503_, 2, v_v_479_);
lean_ctor_set(v___x_503_, 1, v_k_478_);
lean_ctor_set(v___x_503_, 0, v___x_511_);
v___x_513_ = v___x_503_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_511_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_k_478_);
lean_ctor_set(v_reuseFailAlloc_517_, 2, v_v_479_);
lean_ctor_set(v_reuseFailAlloc_517_, 3, v_r_497_);
lean_ctor_set(v_reuseFailAlloc_517_, 4, v_r_481_);
v___x_513_ = v_reuseFailAlloc_517_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
lean_object* v___x_515_; 
if (v_isShared_492_ == 0)
{
lean_ctor_set(v___x_491_, 4, v___x_513_);
lean_ctor_set(v___x_491_, 3, v___y_509_);
lean_ctor_set(v___x_491_, 2, v_v_495_);
lean_ctor_set(v___x_491_, 1, v_k_494_);
lean_ctor_set(v___x_491_, 0, v___x_506_);
v___x_515_ = v___x_491_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_506_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_k_494_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v_v_495_);
lean_ctor_set(v_reuseFailAlloc_516_, 3, v___y_509_);
lean_ctor_set(v_reuseFailAlloc_516_, 4, v___x_513_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
v___jp_518_:
{
lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_520_ = lean_nat_add(v___x_505_, v___y_519_);
lean_dec(v___y_519_);
lean_dec(v___x_505_);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_l_496_);
lean_ctor_set(v___x_471_, 3, v_impl_474_);
lean_ctor_set(v___x_471_, 0, v___x_520_);
v___x_522_ = v___x_471_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___x_520_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v_impl_474_);
lean_ctor_set(v_reuseFailAlloc_526_, 4, v_l_496_);
v___x_522_ = v_reuseFailAlloc_526_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
lean_object* v___x_523_; 
v___x_523_ = lean_nat_add(v___x_475_, v_size_498_);
if (!lean_is_scalar(v_r_497_))
{
lean_object* v_size_524_; 
v_size_524_ = lean_ctor_get(v_r_497_, 0);
lean_inc(v_size_524_);
v___y_508_ = v___x_523_;
v___y_509_ = v___x_522_;
v___y_510_ = v_size_524_;
goto v___jp_507_;
}
else
{
lean_object* v___x_525_; 
v___x_525_ = lean_unsigned_to_nat(0u);
v___y_508_ = v___x_523_;
v___y_509_ = v___x_522_;
v___y_510_ = v___x_525_;
goto v___jp_507_;
}
}
}
}
}
else
{
lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_539_; 
v___x_535_ = lean_nat_add(v___x_475_, v_size_476_);
v___x_536_ = lean_nat_add(v___x_535_, v_size_477_);
lean_dec(v_size_477_);
v___x_537_ = lean_nat_add(v___x_535_, v_size_493_);
lean_dec(v___x_535_);
if (v_isShared_492_ == 0)
{
lean_ctor_set(v___x_491_, 4, v_l_480_);
lean_ctor_set(v___x_491_, 3, v_impl_474_);
lean_ctor_set(v___x_491_, 2, v_v_467_);
lean_ctor_set(v___x_491_, 1, v_k_466_);
lean_ctor_set(v___x_491_, 0, v___x_537_);
v___x_539_ = v___x_491_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_537_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_543_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_543_, 3, v_impl_474_);
lean_ctor_set(v_reuseFailAlloc_543_, 4, v_l_480_);
v___x_539_ = v_reuseFailAlloc_543_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
lean_object* v___x_541_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_r_481_);
lean_ctor_set(v___x_471_, 3, v___x_539_);
lean_ctor_set(v___x_471_, 2, v_v_479_);
lean_ctor_set(v___x_471_, 1, v_k_478_);
lean_ctor_set(v___x_471_, 0, v___x_536_);
v___x_541_ = v___x_471_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_536_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_k_478_);
lean_ctor_set(v_reuseFailAlloc_542_, 2, v_v_479_);
lean_ctor_set(v_reuseFailAlloc_542_, 3, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_542_, 4, v_r_481_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
}
}
else
{
lean_object* v_size_550_; lean_object* v___x_551_; lean_object* v___x_553_; 
v_size_550_ = lean_ctor_get(v_impl_474_, 0);
v___x_551_ = lean_nat_add(v___x_475_, v_size_550_);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 3, v_impl_474_);
lean_ctor_set(v___x_471_, 0, v___x_551_);
v___x_553_ = v___x_471_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_554_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_554_, 3, v_impl_474_);
lean_ctor_set(v_reuseFailAlloc_554_, 4, v_r_469_);
v___x_553_ = v_reuseFailAlloc_554_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
return v___x_553_;
}
}
}
else
{
if (!lean_is_scalar(v_r_469_))
{
lean_object* v_l_555_; 
v_l_555_ = lean_ctor_get(v_r_469_, 3);
lean_inc(v_l_555_);
if (!lean_is_scalar(v_l_555_))
{
lean_object* v_r_556_; 
v_r_556_ = lean_ctor_get(v_r_469_, 4);
lean_inc(v_r_556_);
if (!lean_is_scalar(v_r_556_))
{
lean_object* v_size_557_; lean_object* v_k_558_; lean_object* v_v_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_572_; 
v_size_557_ = lean_ctor_get(v_r_469_, 0);
v_k_558_ = lean_ctor_get(v_r_469_, 1);
v_v_559_ = lean_ctor_get(v_r_469_, 2);
v_isSharedCheck_572_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_572_ == 0)
{
lean_object* v_unused_573_; lean_object* v_unused_574_; 
v_unused_573_ = lean_ctor_get(v_r_469_, 4);
lean_dec(v_unused_573_);
v_unused_574_ = lean_ctor_get(v_r_469_, 3);
lean_dec(v_unused_574_);
v___x_561_ = v_r_469_;
v_isShared_562_ = v_isSharedCheck_572_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_v_559_);
lean_inc(v_k_558_);
lean_inc(v_size_557_);
lean_dec(v_r_469_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_572_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v_size_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_567_; 
v_size_563_ = lean_ctor_get(v_l_555_, 0);
v___x_564_ = lean_nat_add(v___x_475_, v_size_557_);
lean_dec(v_size_557_);
v___x_565_ = lean_nat_add(v___x_475_, v_size_563_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 4, v_l_555_);
lean_ctor_set(v___x_561_, 3, v_impl_474_);
lean_ctor_set(v___x_561_, 2, v_v_467_);
lean_ctor_set(v___x_561_, 1, v_k_466_);
lean_ctor_set(v___x_561_, 0, v___x_565_);
v___x_567_ = v___x_561_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v___x_565_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_571_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_571_, 3, v_impl_474_);
lean_ctor_set(v_reuseFailAlloc_571_, 4, v_l_555_);
v___x_567_ = v_reuseFailAlloc_571_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_569_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_r_556_);
lean_ctor_set(v___x_471_, 3, v___x_567_);
lean_ctor_set(v___x_471_, 2, v_v_559_);
lean_ctor_set(v___x_471_, 1, v_k_558_);
lean_ctor_set(v___x_471_, 0, v___x_564_);
v___x_569_ = v___x_471_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_564_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_k_558_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_v_559_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_570_, 4, v_r_556_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
}
}
else
{
lean_object* v_k_575_; lean_object* v_v_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_599_; 
v_k_575_ = lean_ctor_get(v_r_469_, 1);
v_v_576_ = lean_ctor_get(v_r_469_, 2);
v_isSharedCheck_599_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_599_ == 0)
{
lean_object* v_unused_600_; lean_object* v_unused_601_; lean_object* v_unused_602_; 
v_unused_600_ = lean_ctor_get(v_r_469_, 4);
lean_dec(v_unused_600_);
v_unused_601_ = lean_ctor_get(v_r_469_, 3);
lean_dec(v_unused_601_);
v_unused_602_ = lean_ctor_get(v_r_469_, 0);
lean_dec(v_unused_602_);
v___x_578_ = v_r_469_;
v_isShared_579_ = v_isSharedCheck_599_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_v_576_);
lean_inc(v_k_575_);
lean_dec(v_r_469_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_599_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v_k_580_; lean_object* v_v_581_; lean_object* v___x_583_; uint8_t v_isShared_584_; uint8_t v_isSharedCheck_595_; 
v_k_580_ = lean_ctor_get(v_l_555_, 1);
v_v_581_ = lean_ctor_get(v_l_555_, 2);
v_isSharedCheck_595_ = !lean_is_exclusive(v_l_555_);
if (v_isSharedCheck_595_ == 0)
{
lean_object* v_unused_596_; lean_object* v_unused_597_; lean_object* v_unused_598_; 
v_unused_596_ = lean_ctor_get(v_l_555_, 4);
lean_dec(v_unused_596_);
v_unused_597_ = lean_ctor_get(v_l_555_, 3);
lean_dec(v_unused_597_);
v_unused_598_ = lean_ctor_get(v_l_555_, 0);
lean_dec(v_unused_598_);
v___x_583_ = v_l_555_;
v_isShared_584_ = v_isSharedCheck_595_;
goto v_resetjp_582_;
}
else
{
lean_inc(v_v_581_);
lean_inc(v_k_580_);
lean_dec(v_l_555_);
v___x_583_ = lean_box(0);
v_isShared_584_ = v_isSharedCheck_595_;
goto v_resetjp_582_;
}
v_resetjp_582_:
{
lean_object* v___x_585_; lean_object* v___x_587_; 
v___x_585_ = lean_unsigned_to_nat(3u);
if (v_isShared_584_ == 0)
{
lean_ctor_set(v___x_583_, 4, v_r_556_);
lean_ctor_set(v___x_583_, 3, v_r_556_);
lean_ctor_set(v___x_583_, 2, v_v_467_);
lean_ctor_set(v___x_583_, 1, v_k_466_);
lean_ctor_set(v___x_583_, 0, v___x_475_);
v___x_587_ = v___x_583_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v___x_475_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_594_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_594_, 3, v_r_556_);
lean_ctor_set(v_reuseFailAlloc_594_, 4, v_r_556_);
v___x_587_ = v_reuseFailAlloc_594_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
lean_object* v___x_589_; 
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 3, v_r_556_);
lean_ctor_set(v___x_578_, 0, v___x_475_);
v___x_589_ = v___x_578_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v___x_475_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v_k_575_);
lean_ctor_set(v_reuseFailAlloc_593_, 2, v_v_576_);
lean_ctor_set(v_reuseFailAlloc_593_, 3, v_r_556_);
lean_ctor_set(v_reuseFailAlloc_593_, 4, v_r_556_);
v___x_589_ = v_reuseFailAlloc_593_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_591_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v___x_589_);
lean_ctor_set(v___x_471_, 3, v___x_587_);
lean_ctor_set(v___x_471_, 2, v_v_581_);
lean_ctor_set(v___x_471_, 1, v_k_580_);
lean_ctor_set(v___x_471_, 0, v___x_585_);
v___x_591_ = v___x_471_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v___x_585_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_k_580_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_v_581_);
lean_ctor_set(v_reuseFailAlloc_592_, 3, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_592_, 4, v___x_589_);
v___x_591_ = v_reuseFailAlloc_592_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
return v___x_591_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_603_; 
v_r_603_ = lean_ctor_get(v_r_469_, 4);
lean_inc(v_r_603_);
if (!lean_is_scalar(v_r_603_))
{
lean_object* v_k_604_; lean_object* v_v_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_616_; 
v_k_604_ = lean_ctor_get(v_r_469_, 1);
v_v_605_ = lean_ctor_get(v_r_469_, 2);
v_isSharedCheck_616_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_616_ == 0)
{
lean_object* v_unused_617_; lean_object* v_unused_618_; lean_object* v_unused_619_; 
v_unused_617_ = lean_ctor_get(v_r_469_, 4);
lean_dec(v_unused_617_);
v_unused_618_ = lean_ctor_get(v_r_469_, 3);
lean_dec(v_unused_618_);
v_unused_619_ = lean_ctor_get(v_r_469_, 0);
lean_dec(v_unused_619_);
v___x_607_ = v_r_469_;
v_isShared_608_ = v_isSharedCheck_616_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_v_605_);
lean_inc(v_k_604_);
lean_dec(v_r_469_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_616_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_609_ = lean_unsigned_to_nat(3u);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 4, v_l_555_);
lean_ctor_set(v___x_607_, 2, v_v_467_);
lean_ctor_set(v___x_607_, 1, v_k_466_);
lean_ctor_set(v___x_607_, 0, v___x_475_);
v___x_611_ = v___x_607_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v___x_475_);
lean_ctor_set(v_reuseFailAlloc_615_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_615_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_615_, 3, v_l_555_);
lean_ctor_set(v_reuseFailAlloc_615_, 4, v_l_555_);
v___x_611_ = v_reuseFailAlloc_615_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_613_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_r_603_);
lean_ctor_set(v___x_471_, 3, v___x_611_);
lean_ctor_set(v___x_471_, 2, v_v_605_);
lean_ctor_set(v___x_471_, 1, v_k_604_);
lean_ctor_set(v___x_471_, 0, v___x_609_);
v___x_613_ = v___x_471_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v_k_604_);
lean_ctor_set(v_reuseFailAlloc_614_, 2, v_v_605_);
lean_ctor_set(v_reuseFailAlloc_614_, 3, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_614_, 4, v_r_603_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
return v___x_613_;
}
}
}
}
else
{
lean_object* v_size_620_; lean_object* v_k_621_; lean_object* v_v_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_633_; 
v_size_620_ = lean_ctor_get(v_r_469_, 0);
v_k_621_ = lean_ctor_get(v_r_469_, 1);
v_v_622_ = lean_ctor_get(v_r_469_, 2);
v_isSharedCheck_633_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; lean_object* v_unused_635_; 
v_unused_634_ = lean_ctor_get(v_r_469_, 4);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_r_469_, 3);
lean_dec(v_unused_635_);
v___x_624_ = v_r_469_;
v_isShared_625_ = v_isSharedCheck_633_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_v_622_);
lean_inc(v_k_621_);
lean_inc(v_size_620_);
lean_dec(v_r_469_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_633_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v___x_627_; 
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 3, v_r_603_);
v___x_627_ = v___x_624_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_size_620_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_k_621_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_v_622_);
lean_ctor_set(v_reuseFailAlloc_632_, 3, v_r_603_);
lean_ctor_set(v_reuseFailAlloc_632_, 4, v_r_603_);
v___x_627_ = v_reuseFailAlloc_632_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
lean_object* v___x_628_; lean_object* v___x_630_; 
v___x_628_ = lean_unsigned_to_nat(2u);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v___x_627_);
lean_ctor_set(v___x_471_, 3, v_r_603_);
lean_ctor_set(v___x_471_, 0, v___x_628_);
v___x_630_ = v___x_471_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_628_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_631_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_631_, 3, v_r_603_);
lean_ctor_set(v_reuseFailAlloc_631_, 4, v___x_627_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
}
}
}
}
else
{
lean_object* v___x_637_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 3, v_r_469_);
lean_ctor_set(v___x_471_, 0, v___x_475_);
v___x_637_ = v___x_471_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_475_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_638_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_638_, 3, v_r_469_);
lean_ctor_set(v_reuseFailAlloc_638_, 4, v_r_469_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
case 1:
{
lean_del_object(v___x_471_);
lean_dec(v_v_467_);
lean_dec(v_k_466_);
if (!lean_is_scalar(v_l_468_))
{
if (!lean_is_scalar(v_r_469_))
{
lean_object* v_size_639_; lean_object* v_k_640_; lean_object* v_v_641_; lean_object* v_l_642_; lean_object* v_r_643_; lean_object* v_size_644_; lean_object* v_k_645_; lean_object* v_v_646_; lean_object* v_l_647_; lean_object* v_r_648_; lean_object* v___x_649_; uint8_t v___x_650_; 
v_size_639_ = lean_ctor_get(v_l_468_, 0);
v_k_640_ = lean_ctor_get(v_l_468_, 1);
v_v_641_ = lean_ctor_get(v_l_468_, 2);
v_l_642_ = lean_ctor_get(v_l_468_, 3);
v_r_643_ = lean_ctor_get(v_l_468_, 4);
lean_inc(v_r_643_);
v_size_644_ = lean_ctor_get(v_r_469_, 0);
v_k_645_ = lean_ctor_get(v_r_469_, 1);
v_v_646_ = lean_ctor_get(v_r_469_, 2);
v_l_647_ = lean_ctor_get(v_r_469_, 3);
lean_inc(v_l_647_);
v_r_648_ = lean_ctor_get(v_r_469_, 4);
v___x_649_ = lean_unsigned_to_nat(1u);
v___x_650_ = lean_nat_dec_lt(v_size_639_, v_size_644_);
if (v___x_650_ == 0)
{
lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_786_; 
lean_inc(v_l_642_);
lean_inc(v_v_641_);
lean_inc(v_k_640_);
v_isSharedCheck_786_ = !lean_is_exclusive(v_l_468_);
if (v_isSharedCheck_786_ == 0)
{
lean_object* v_unused_787_; lean_object* v_unused_788_; lean_object* v_unused_789_; lean_object* v_unused_790_; lean_object* v_unused_791_; 
v_unused_787_ = lean_ctor_get(v_l_468_, 4);
lean_dec(v_unused_787_);
v_unused_788_ = lean_ctor_get(v_l_468_, 3);
lean_dec(v_unused_788_);
v_unused_789_ = lean_ctor_get(v_l_468_, 2);
lean_dec(v_unused_789_);
v_unused_790_ = lean_ctor_get(v_l_468_, 1);
lean_dec(v_unused_790_);
v_unused_791_ = lean_ctor_get(v_l_468_, 0);
lean_dec(v_unused_791_);
v___x_652_ = v_l_468_;
v_isShared_653_ = v_isSharedCheck_786_;
goto v_resetjp_651_;
}
else
{
lean_dec(v_l_468_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_786_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_654_; lean_object* v_tree_655_; 
v___x_654_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_640_, v_v_641_, v_l_642_, v_r_643_);
v_tree_655_ = lean_ctor_get(v___x_654_, 2);
if (!lean_is_scalar(v_tree_655_))
{
lean_object* v_k_656_; lean_object* v_v_657_; lean_object* v_size_658_; lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
lean_inc_ref(v_tree_655_);
v_k_656_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_k_656_);
v_v_657_ = lean_ctor_get(v___x_654_, 1);
lean_inc(v_v_657_);
lean_dec_ref(v___x_654_);
v_size_658_ = lean_ctor_get(v_tree_655_, 0);
v___x_659_ = lean_unsigned_to_nat(3u);
v___x_660_ = lean_nat_mul(v___x_659_, v_size_658_);
v___x_661_ = lean_nat_dec_lt(v___x_660_, v_size_644_);
lean_dec(v___x_660_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_665_; 
lean_dec(v_l_647_);
v___x_662_ = lean_nat_add(v___x_649_, v_size_658_);
v___x_663_ = lean_nat_add(v___x_662_, v_size_644_);
lean_dec(v___x_662_);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 4, v_r_469_);
lean_ctor_set(v___x_652_, 3, v_tree_655_);
lean_ctor_set(v___x_652_, 2, v_v_657_);
lean_ctor_set(v___x_652_, 1, v_k_656_);
lean_ctor_set(v___x_652_, 0, v___x_663_);
v___x_665_ = v___x_652_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_663_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v_k_656_);
lean_ctor_set(v_reuseFailAlloc_666_, 2, v_v_657_);
lean_ctor_set(v_reuseFailAlloc_666_, 3, v_tree_655_);
lean_ctor_set(v_reuseFailAlloc_666_, 4, v_r_469_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
else
{
lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_721_; 
lean_inc(v_r_648_);
lean_inc(v_v_646_);
lean_inc(v_k_645_);
lean_inc(v_size_644_);
v_isSharedCheck_721_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_721_ == 0)
{
lean_object* v_unused_722_; lean_object* v_unused_723_; lean_object* v_unused_724_; lean_object* v_unused_725_; lean_object* v_unused_726_; 
v_unused_722_ = lean_ctor_get(v_r_469_, 4);
lean_dec(v_unused_722_);
v_unused_723_ = lean_ctor_get(v_r_469_, 3);
lean_dec(v_unused_723_);
v_unused_724_ = lean_ctor_get(v_r_469_, 2);
lean_dec(v_unused_724_);
v_unused_725_ = lean_ctor_get(v_r_469_, 1);
lean_dec(v_unused_725_);
v_unused_726_ = lean_ctor_get(v_r_469_, 0);
lean_dec(v_unused_726_);
v___x_668_ = v_r_469_;
v_isShared_669_ = v_isSharedCheck_721_;
goto v_resetjp_667_;
}
else
{
lean_dec(v_r_469_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_721_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v_size_670_; lean_object* v_k_671_; lean_object* v_v_672_; lean_object* v_l_673_; lean_object* v_r_674_; lean_object* v_size_675_; lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v_size_670_ = lean_ctor_get(v_l_647_, 0);
v_k_671_ = lean_ctor_get(v_l_647_, 1);
v_v_672_ = lean_ctor_get(v_l_647_, 2);
v_l_673_ = lean_ctor_get(v_l_647_, 3);
v_r_674_ = lean_ctor_get(v_l_647_, 4);
v_size_675_ = lean_ctor_get(v_r_648_, 0);
v___x_676_ = lean_unsigned_to_nat(2u);
v___x_677_ = lean_nat_mul(v___x_676_, v_size_675_);
v___x_678_ = lean_nat_dec_lt(v_size_670_, v___x_677_);
lean_dec(v___x_677_);
if (v___x_678_ == 0)
{
lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_706_; 
lean_inc(v_r_674_);
lean_inc(v_l_673_);
lean_inc(v_v_672_);
lean_inc(v_k_671_);
v_isSharedCheck_706_ = !lean_is_exclusive(v_l_647_);
if (v_isSharedCheck_706_ == 0)
{
lean_object* v_unused_707_; lean_object* v_unused_708_; lean_object* v_unused_709_; lean_object* v_unused_710_; lean_object* v_unused_711_; 
v_unused_707_ = lean_ctor_get(v_l_647_, 4);
lean_dec(v_unused_707_);
v_unused_708_ = lean_ctor_get(v_l_647_, 3);
lean_dec(v_unused_708_);
v_unused_709_ = lean_ctor_get(v_l_647_, 2);
lean_dec(v_unused_709_);
v_unused_710_ = lean_ctor_get(v_l_647_, 1);
lean_dec(v_unused_710_);
v_unused_711_ = lean_ctor_get(v_l_647_, 0);
lean_dec(v_unused_711_);
v___x_680_ = v_l_647_;
v_isShared_681_ = v_isSharedCheck_706_;
goto v_resetjp_679_;
}
else
{
lean_dec(v_l_647_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_706_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; lean_object* v___y_696_; 
v___x_682_ = lean_nat_add(v___x_649_, v_size_658_);
v___x_683_ = lean_nat_add(v___x_682_, v_size_644_);
lean_dec(v_size_644_);
if (!lean_is_scalar(v_l_673_))
{
lean_object* v_size_704_; 
v_size_704_ = lean_ctor_get(v_l_673_, 0);
lean_inc(v_size_704_);
v___y_696_ = v_size_704_;
goto v___jp_695_;
}
else
{
lean_object* v___x_705_; 
v___x_705_ = lean_unsigned_to_nat(0u);
v___y_696_ = v___x_705_;
goto v___jp_695_;
}
v___jp_684_:
{
lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_688_ = lean_nat_add(v___y_685_, v___y_687_);
lean_dec(v___y_687_);
lean_dec(v___y_685_);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 4, v_r_648_);
lean_ctor_set(v___x_680_, 3, v_r_674_);
lean_ctor_set(v___x_680_, 2, v_v_646_);
lean_ctor_set(v___x_680_, 1, v_k_645_);
lean_ctor_set(v___x_680_, 0, v___x_688_);
v___x_690_ = v___x_680_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_694_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_694_, 3, v_r_674_);
lean_ctor_set(v_reuseFailAlloc_694_, 4, v_r_648_);
v___x_690_ = v_reuseFailAlloc_694_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
lean_object* v___x_692_; 
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 4, v___x_690_);
lean_ctor_set(v___x_668_, 3, v___y_686_);
lean_ctor_set(v___x_668_, 2, v_v_672_);
lean_ctor_set(v___x_668_, 1, v_k_671_);
lean_ctor_set(v___x_668_, 0, v___x_683_);
v___x_692_ = v___x_668_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v___x_683_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_k_671_);
lean_ctor_set(v_reuseFailAlloc_693_, 2, v_v_672_);
lean_ctor_set(v_reuseFailAlloc_693_, 3, v___y_686_);
lean_ctor_set(v_reuseFailAlloc_693_, 4, v___x_690_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
v___jp_695_:
{
lean_object* v___x_697_; lean_object* v___x_699_; 
v___x_697_ = lean_nat_add(v___x_682_, v___y_696_);
lean_dec(v___y_696_);
lean_dec(v___x_682_);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 4, v_l_673_);
lean_ctor_set(v___x_652_, 3, v_tree_655_);
lean_ctor_set(v___x_652_, 2, v_v_657_);
lean_ctor_set(v___x_652_, 1, v_k_656_);
lean_ctor_set(v___x_652_, 0, v___x_697_);
v___x_699_ = v___x_652_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v___x_697_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v_k_656_);
lean_ctor_set(v_reuseFailAlloc_703_, 2, v_v_657_);
lean_ctor_set(v_reuseFailAlloc_703_, 3, v_tree_655_);
lean_ctor_set(v_reuseFailAlloc_703_, 4, v_l_673_);
v___x_699_ = v_reuseFailAlloc_703_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
lean_object* v___x_700_; 
v___x_700_ = lean_nat_add(v___x_649_, v_size_675_);
if (!lean_is_scalar(v_r_674_))
{
lean_object* v_size_701_; 
v_size_701_ = lean_ctor_get(v_r_674_, 0);
lean_inc(v_size_701_);
v___y_685_ = v___x_700_;
v___y_686_ = v___x_699_;
v___y_687_ = v_size_701_;
goto v___jp_684_;
}
else
{
lean_object* v___x_702_; 
v___x_702_ = lean_unsigned_to_nat(0u);
v___y_685_ = v___x_700_;
v___y_686_ = v___x_699_;
v___y_687_ = v___x_702_;
goto v___jp_684_;
}
}
}
}
}
else
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_716_; 
v___x_712_ = lean_nat_add(v___x_649_, v_size_658_);
v___x_713_ = lean_nat_add(v___x_712_, v_size_644_);
lean_dec(v_size_644_);
v___x_714_ = lean_nat_add(v___x_712_, v_size_670_);
lean_dec(v___x_712_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 4, v_l_647_);
lean_ctor_set(v___x_668_, 3, v_tree_655_);
lean_ctor_set(v___x_668_, 2, v_v_657_);
lean_ctor_set(v___x_668_, 1, v_k_656_);
lean_ctor_set(v___x_668_, 0, v___x_714_);
v___x_716_ = v___x_668_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_714_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v_k_656_);
lean_ctor_set(v_reuseFailAlloc_720_, 2, v_v_657_);
lean_ctor_set(v_reuseFailAlloc_720_, 3, v_tree_655_);
lean_ctor_set(v_reuseFailAlloc_720_, 4, v_l_647_);
v___x_716_ = v_reuseFailAlloc_720_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_object* v___x_718_; 
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 4, v_r_648_);
lean_ctor_set(v___x_652_, 3, v___x_716_);
lean_ctor_set(v___x_652_, 2, v_v_646_);
lean_ctor_set(v___x_652_, 1, v_k_645_);
lean_ctor_set(v___x_652_, 0, v___x_713_);
v___x_718_ = v___x_652_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_713_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_719_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_719_, 3, v___x_716_);
lean_ctor_set(v_reuseFailAlloc_719_, 4, v_r_648_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
}
}
}
}
}
}
else
{
lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_780_; 
lean_inc(v_r_648_);
lean_inc(v_v_646_);
lean_inc(v_k_645_);
lean_inc(v_size_644_);
v_isSharedCheck_780_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_780_ == 0)
{
lean_object* v_unused_781_; lean_object* v_unused_782_; lean_object* v_unused_783_; lean_object* v_unused_784_; lean_object* v_unused_785_; 
v_unused_781_ = lean_ctor_get(v_r_469_, 4);
lean_dec(v_unused_781_);
v_unused_782_ = lean_ctor_get(v_r_469_, 3);
lean_dec(v_unused_782_);
v_unused_783_ = lean_ctor_get(v_r_469_, 2);
lean_dec(v_unused_783_);
v_unused_784_ = lean_ctor_get(v_r_469_, 1);
lean_dec(v_unused_784_);
v_unused_785_ = lean_ctor_get(v_r_469_, 0);
lean_dec(v_unused_785_);
v___x_728_ = v_r_469_;
v_isShared_729_ = v_isSharedCheck_780_;
goto v_resetjp_727_;
}
else
{
lean_dec(v_r_469_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_780_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
if (!lean_is_scalar(v_l_647_))
{
if (!lean_is_scalar(v_r_648_))
{
lean_object* v_k_730_; lean_object* v_v_731_; lean_object* v_size_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_736_; 
lean_inc(v_tree_655_);
v_k_730_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_k_730_);
v_v_731_ = lean_ctor_get(v___x_654_, 1);
lean_inc(v_v_731_);
lean_dec_ref(v___x_654_);
v_size_732_ = lean_ctor_get(v_l_647_, 0);
v___x_733_ = lean_nat_add(v___x_649_, v_size_644_);
lean_dec(v_size_644_);
v___x_734_ = lean_nat_add(v___x_649_, v_size_732_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 4, v_l_647_);
lean_ctor_set(v___x_728_, 3, v_tree_655_);
lean_ctor_set(v___x_728_, 2, v_v_731_);
lean_ctor_set(v___x_728_, 1, v_k_730_);
lean_ctor_set(v___x_728_, 0, v___x_734_);
v___x_736_ = v___x_728_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_k_730_);
lean_ctor_set(v_reuseFailAlloc_740_, 2, v_v_731_);
lean_ctor_set(v_reuseFailAlloc_740_, 3, v_tree_655_);
lean_ctor_set(v_reuseFailAlloc_740_, 4, v_l_647_);
v___x_736_ = v_reuseFailAlloc_740_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
lean_object* v___x_738_; 
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 4, v_r_648_);
lean_ctor_set(v___x_652_, 3, v___x_736_);
lean_ctor_set(v___x_652_, 2, v_v_646_);
lean_ctor_set(v___x_652_, 1, v_k_645_);
lean_ctor_set(v___x_652_, 0, v___x_733_);
v___x_738_ = v___x_652_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v___x_733_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_739_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_739_, 3, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_739_, 4, v_r_648_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
else
{
lean_object* v_k_741_; lean_object* v_v_742_; lean_object* v_k_743_; lean_object* v_v_744_; lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_758_; 
lean_dec(v_size_644_);
v_k_741_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_k_741_);
v_v_742_ = lean_ctor_get(v___x_654_, 1);
lean_inc(v_v_742_);
lean_dec_ref(v___x_654_);
v_k_743_ = lean_ctor_get(v_l_647_, 1);
v_v_744_ = lean_ctor_get(v_l_647_, 2);
v_isSharedCheck_758_ = !lean_is_exclusive(v_l_647_);
if (v_isSharedCheck_758_ == 0)
{
lean_object* v_unused_759_; lean_object* v_unused_760_; lean_object* v_unused_761_; 
v_unused_759_ = lean_ctor_get(v_l_647_, 4);
lean_dec(v_unused_759_);
v_unused_760_ = lean_ctor_get(v_l_647_, 3);
lean_dec(v_unused_760_);
v_unused_761_ = lean_ctor_get(v_l_647_, 0);
lean_dec(v_unused_761_);
v___x_746_ = v_l_647_;
v_isShared_747_ = v_isSharedCheck_758_;
goto v_resetjp_745_;
}
else
{
lean_inc(v_v_744_);
lean_inc(v_k_743_);
lean_dec(v_l_647_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_758_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_748_ = lean_unsigned_to_nat(3u);
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 4, v_r_648_);
lean_ctor_set(v___x_746_, 3, v_r_648_);
lean_ctor_set(v___x_746_, 2, v_v_742_);
lean_ctor_set(v___x_746_, 1, v_k_741_);
lean_ctor_set(v___x_746_, 0, v___x_649_);
v___x_750_ = v___x_746_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_k_741_);
lean_ctor_set(v_reuseFailAlloc_757_, 2, v_v_742_);
lean_ctor_set(v_reuseFailAlloc_757_, 3, v_r_648_);
lean_ctor_set(v_reuseFailAlloc_757_, 4, v_r_648_);
v___x_750_ = v_reuseFailAlloc_757_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
lean_object* v___x_752_; 
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 3, v_r_648_);
lean_ctor_set(v___x_728_, 0, v___x_649_);
v___x_752_ = v___x_728_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_756_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_756_, 3, v_r_648_);
lean_ctor_set(v_reuseFailAlloc_756_, 4, v_r_648_);
v___x_752_ = v_reuseFailAlloc_756_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
lean_object* v___x_754_; 
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 4, v___x_752_);
lean_ctor_set(v___x_652_, 3, v___x_750_);
lean_ctor_set(v___x_652_, 2, v_v_744_);
lean_ctor_set(v___x_652_, 1, v_k_743_);
lean_ctor_set(v___x_652_, 0, v___x_748_);
v___x_754_ = v___x_652_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v___x_748_);
lean_ctor_set(v_reuseFailAlloc_755_, 1, v_k_743_);
lean_ctor_set(v_reuseFailAlloc_755_, 2, v_v_744_);
lean_ctor_set(v_reuseFailAlloc_755_, 3, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_755_, 4, v___x_752_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
return v___x_754_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_648_))
{
lean_object* v_k_762_; lean_object* v_v_763_; lean_object* v___x_764_; lean_object* v___x_766_; 
lean_dec(v_size_644_);
v_k_762_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_k_762_);
v_v_763_ = lean_ctor_get(v___x_654_, 1);
lean_inc(v_v_763_);
lean_dec_ref(v___x_654_);
v___x_764_ = lean_unsigned_to_nat(3u);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 4, v_l_647_);
lean_ctor_set(v___x_728_, 2, v_v_763_);
lean_ctor_set(v___x_728_, 1, v_k_762_);
lean_ctor_set(v___x_728_, 0, v___x_649_);
v___x_766_ = v___x_728_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v_k_762_);
lean_ctor_set(v_reuseFailAlloc_770_, 2, v_v_763_);
lean_ctor_set(v_reuseFailAlloc_770_, 3, v_l_647_);
lean_ctor_set(v_reuseFailAlloc_770_, 4, v_l_647_);
v___x_766_ = v_reuseFailAlloc_770_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
lean_object* v___x_768_; 
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 4, v_r_648_);
lean_ctor_set(v___x_652_, 3, v___x_766_);
lean_ctor_set(v___x_652_, 2, v_v_646_);
lean_ctor_set(v___x_652_, 1, v_k_645_);
lean_ctor_set(v___x_652_, 0, v___x_764_);
v___x_768_ = v___x_652_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_769_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_769_, 3, v___x_766_);
lean_ctor_set(v_reuseFailAlloc_769_, 4, v_r_648_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
return v___x_768_;
}
}
}
else
{
lean_object* v_k_771_; lean_object* v_v_772_; lean_object* v___x_774_; 
v_k_771_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_k_771_);
v_v_772_ = lean_ctor_get(v___x_654_, 1);
lean_inc(v_v_772_);
lean_dec_ref(v___x_654_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 3, v_r_648_);
v___x_774_ = v___x_728_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v_size_644_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_779_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_779_, 3, v_r_648_);
lean_ctor_set(v_reuseFailAlloc_779_, 4, v_r_648_);
v___x_774_ = v_reuseFailAlloc_779_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
lean_object* v___x_775_; lean_object* v___x_777_; 
v___x_775_ = lean_unsigned_to_nat(2u);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 4, v___x_774_);
lean_ctor_set(v___x_652_, 3, v_r_648_);
lean_ctor_set(v___x_652_, 2, v_v_772_);
lean_ctor_set(v___x_652_, 1, v_k_771_);
lean_ctor_set(v___x_652_, 0, v___x_775_);
v___x_777_ = v___x_652_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_775_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v_k_771_);
lean_ctor_set(v_reuseFailAlloc_778_, 2, v_v_772_);
lean_ctor_set(v_reuseFailAlloc_778_, 3, v_r_648_);
lean_ctor_set(v_reuseFailAlloc_778_, 4, v___x_774_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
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
lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_935_; 
lean_inc(v_r_648_);
lean_inc(v_v_646_);
lean_inc(v_k_645_);
v_isSharedCheck_935_ = !lean_is_exclusive(v_r_469_);
if (v_isSharedCheck_935_ == 0)
{
lean_object* v_unused_936_; lean_object* v_unused_937_; lean_object* v_unused_938_; lean_object* v_unused_939_; lean_object* v_unused_940_; 
v_unused_936_ = lean_ctor_get(v_r_469_, 4);
lean_dec(v_unused_936_);
v_unused_937_ = lean_ctor_get(v_r_469_, 3);
lean_dec(v_unused_937_);
v_unused_938_ = lean_ctor_get(v_r_469_, 2);
lean_dec(v_unused_938_);
v_unused_939_ = lean_ctor_get(v_r_469_, 1);
lean_dec(v_unused_939_);
v_unused_940_ = lean_ctor_get(v_r_469_, 0);
lean_dec(v_unused_940_);
v___x_793_ = v_r_469_;
v_isShared_794_ = v_isSharedCheck_935_;
goto v_resetjp_792_;
}
else
{
lean_dec(v_r_469_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_935_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_795_; lean_object* v_tree_796_; 
v___x_795_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_645_, v_v_646_, v_l_647_, v_r_648_);
v_tree_796_ = lean_ctor_get(v___x_795_, 2);
if (!lean_is_scalar(v_tree_796_))
{
lean_object* v_k_797_; lean_object* v_v_798_; lean_object* v_size_799_; lean_object* v___x_800_; lean_object* v___x_801_; uint8_t v___x_802_; 
lean_inc_ref(v_tree_796_);
v_k_797_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_k_797_);
v_v_798_ = lean_ctor_get(v___x_795_, 1);
lean_inc(v_v_798_);
lean_dec_ref(v___x_795_);
v_size_799_ = lean_ctor_get(v_tree_796_, 0);
v___x_800_ = lean_unsigned_to_nat(3u);
v___x_801_ = lean_nat_mul(v___x_800_, v_size_799_);
v___x_802_ = lean_nat_dec_lt(v___x_801_, v_size_639_);
lean_dec(v___x_801_);
if (v___x_802_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_806_; 
lean_dec(v_r_643_);
v___x_803_ = lean_nat_add(v___x_649_, v_size_639_);
v___x_804_ = lean_nat_add(v___x_803_, v_size_799_);
lean_dec(v___x_803_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 4, v_tree_796_);
lean_ctor_set(v___x_793_, 3, v_l_468_);
lean_ctor_set(v___x_793_, 2, v_v_798_);
lean_ctor_set(v___x_793_, 1, v_k_797_);
lean_ctor_set(v___x_793_, 0, v___x_804_);
v___x_806_ = v___x_793_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v___x_804_);
lean_ctor_set(v_reuseFailAlloc_807_, 1, v_k_797_);
lean_ctor_set(v_reuseFailAlloc_807_, 2, v_v_798_);
lean_ctor_set(v_reuseFailAlloc_807_, 3, v_l_468_);
lean_ctor_set(v_reuseFailAlloc_807_, 4, v_tree_796_);
v___x_806_ = v_reuseFailAlloc_807_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
return v___x_806_;
}
}
else
{
lean_object* v___x_809_; uint8_t v_isShared_810_; uint8_t v_isSharedCheck_864_; 
lean_inc(v_l_642_);
lean_inc(v_v_641_);
lean_inc(v_k_640_);
lean_inc(v_size_639_);
v_isSharedCheck_864_ = !lean_is_exclusive(v_l_468_);
if (v_isSharedCheck_864_ == 0)
{
lean_object* v_unused_865_; lean_object* v_unused_866_; lean_object* v_unused_867_; lean_object* v_unused_868_; lean_object* v_unused_869_; 
v_unused_865_ = lean_ctor_get(v_l_468_, 4);
lean_dec(v_unused_865_);
v_unused_866_ = lean_ctor_get(v_l_468_, 3);
lean_dec(v_unused_866_);
v_unused_867_ = lean_ctor_get(v_l_468_, 2);
lean_dec(v_unused_867_);
v_unused_868_ = lean_ctor_get(v_l_468_, 1);
lean_dec(v_unused_868_);
v_unused_869_ = lean_ctor_get(v_l_468_, 0);
lean_dec(v_unused_869_);
v___x_809_ = v_l_468_;
v_isShared_810_ = v_isSharedCheck_864_;
goto v_resetjp_808_;
}
else
{
lean_dec(v_l_468_);
v___x_809_ = lean_box(0);
v_isShared_810_ = v_isSharedCheck_864_;
goto v_resetjp_808_;
}
v_resetjp_808_:
{
lean_object* v_size_811_; lean_object* v_size_812_; lean_object* v_k_813_; lean_object* v_v_814_; lean_object* v_l_815_; lean_object* v_r_816_; lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v___x_819_; 
v_size_811_ = lean_ctor_get(v_l_642_, 0);
v_size_812_ = lean_ctor_get(v_r_643_, 0);
v_k_813_ = lean_ctor_get(v_r_643_, 1);
v_v_814_ = lean_ctor_get(v_r_643_, 2);
v_l_815_ = lean_ctor_get(v_r_643_, 3);
v_r_816_ = lean_ctor_get(v_r_643_, 4);
v___x_817_ = lean_unsigned_to_nat(2u);
v___x_818_ = lean_nat_mul(v___x_817_, v_size_811_);
v___x_819_ = lean_nat_dec_lt(v_size_812_, v___x_818_);
lean_dec(v___x_818_);
if (v___x_819_ == 0)
{
lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_848_; 
lean_inc(v_r_816_);
lean_inc(v_l_815_);
lean_inc(v_v_814_);
lean_inc(v_k_813_);
v_isSharedCheck_848_ = !lean_is_exclusive(v_r_643_);
if (v_isSharedCheck_848_ == 0)
{
lean_object* v_unused_849_; lean_object* v_unused_850_; lean_object* v_unused_851_; lean_object* v_unused_852_; lean_object* v_unused_853_; 
v_unused_849_ = lean_ctor_get(v_r_643_, 4);
lean_dec(v_unused_849_);
v_unused_850_ = lean_ctor_get(v_r_643_, 3);
lean_dec(v_unused_850_);
v_unused_851_ = lean_ctor_get(v_r_643_, 2);
lean_dec(v_unused_851_);
v_unused_852_ = lean_ctor_get(v_r_643_, 1);
lean_dec(v_unused_852_);
v_unused_853_ = lean_ctor_get(v_r_643_, 0);
lean_dec(v_unused_853_);
v___x_821_ = v_r_643_;
v_isShared_822_ = v_isSharedCheck_848_;
goto v_resetjp_820_;
}
else
{
lean_dec(v_r_643_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_848_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___y_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___x_836_; lean_object* v___y_838_; 
v___x_823_ = lean_nat_add(v___x_649_, v_size_639_);
lean_dec(v_size_639_);
v___x_824_ = lean_nat_add(v___x_823_, v_size_799_);
lean_dec(v___x_823_);
v___x_836_ = lean_nat_add(v___x_649_, v_size_811_);
if (!lean_is_scalar(v_l_815_))
{
lean_object* v_size_846_; 
v_size_846_ = lean_ctor_get(v_l_815_, 0);
lean_inc(v_size_846_);
v___y_838_ = v_size_846_;
goto v___jp_837_;
}
else
{
lean_object* v___x_847_; 
v___x_847_ = lean_unsigned_to_nat(0u);
v___y_838_ = v___x_847_;
goto v___jp_837_;
}
v___jp_825_:
{
lean_object* v___x_829_; lean_object* v___x_831_; 
v___x_829_ = lean_nat_add(v___y_827_, v___y_828_);
lean_dec(v___y_828_);
lean_dec(v___y_827_);
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 4, v_tree_796_);
lean_ctor_set(v___x_821_, 3, v_r_816_);
lean_ctor_set(v___x_821_, 2, v_v_798_);
lean_ctor_set(v___x_821_, 1, v_k_797_);
lean_ctor_set(v___x_821_, 0, v___x_829_);
v___x_831_ = v___x_821_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v___x_829_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_k_797_);
lean_ctor_set(v_reuseFailAlloc_835_, 2, v_v_798_);
lean_ctor_set(v_reuseFailAlloc_835_, 3, v_r_816_);
lean_ctor_set(v_reuseFailAlloc_835_, 4, v_tree_796_);
v___x_831_ = v_reuseFailAlloc_835_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
lean_object* v___x_833_; 
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 4, v___x_831_);
lean_ctor_set(v___x_793_, 3, v___y_826_);
lean_ctor_set(v___x_793_, 2, v_v_814_);
lean_ctor_set(v___x_793_, 1, v_k_813_);
lean_ctor_set(v___x_793_, 0, v___x_824_);
v___x_833_ = v___x_793_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v___x_824_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_k_813_);
lean_ctor_set(v_reuseFailAlloc_834_, 2, v_v_814_);
lean_ctor_set(v_reuseFailAlloc_834_, 3, v___y_826_);
lean_ctor_set(v_reuseFailAlloc_834_, 4, v___x_831_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
}
v___jp_837_:
{
lean_object* v___x_839_; lean_object* v___x_841_; 
v___x_839_ = lean_nat_add(v___x_836_, v___y_838_);
lean_dec(v___y_838_);
lean_dec(v___x_836_);
if (v_isShared_810_ == 0)
{
lean_ctor_set(v___x_809_, 4, v_l_815_);
lean_ctor_set(v___x_809_, 0, v___x_839_);
v___x_841_ = v___x_809_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___x_839_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_k_640_);
lean_ctor_set(v_reuseFailAlloc_845_, 2, v_v_641_);
lean_ctor_set(v_reuseFailAlloc_845_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_845_, 4, v_l_815_);
v___x_841_ = v_reuseFailAlloc_845_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
lean_object* v___x_842_; 
v___x_842_ = lean_nat_add(v___x_649_, v_size_799_);
if (!lean_is_scalar(v_r_816_))
{
lean_object* v_size_843_; 
v_size_843_ = lean_ctor_get(v_r_816_, 0);
lean_inc(v_size_843_);
v___y_826_ = v___x_841_;
v___y_827_ = v___x_842_;
v___y_828_ = v_size_843_;
goto v___jp_825_;
}
else
{
lean_object* v___x_844_; 
v___x_844_ = lean_unsigned_to_nat(0u);
v___y_826_ = v___x_841_;
v___y_827_ = v___x_842_;
v___y_828_ = v___x_844_;
goto v___jp_825_;
}
}
}
}
}
else
{
lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_859_; 
v___x_854_ = lean_nat_add(v___x_649_, v_size_639_);
lean_dec(v_size_639_);
v___x_855_ = lean_nat_add(v___x_854_, v_size_799_);
lean_dec(v___x_854_);
v___x_856_ = lean_nat_add(v___x_649_, v_size_799_);
v___x_857_ = lean_nat_add(v___x_856_, v_size_812_);
lean_dec(v___x_856_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 4, v_tree_796_);
lean_ctor_set(v___x_793_, 3, v_r_643_);
lean_ctor_set(v___x_793_, 2, v_v_798_);
lean_ctor_set(v___x_793_, 1, v_k_797_);
lean_ctor_set(v___x_793_, 0, v___x_857_);
v___x_859_ = v___x_793_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v___x_857_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v_k_797_);
lean_ctor_set(v_reuseFailAlloc_863_, 2, v_v_798_);
lean_ctor_set(v_reuseFailAlloc_863_, 3, v_r_643_);
lean_ctor_set(v_reuseFailAlloc_863_, 4, v_tree_796_);
v___x_859_ = v_reuseFailAlloc_863_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
lean_object* v___x_861_; 
if (v_isShared_810_ == 0)
{
lean_ctor_set(v___x_809_, 4, v___x_859_);
lean_ctor_set(v___x_809_, 0, v___x_855_);
v___x_861_ = v___x_809_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v_k_640_);
lean_ctor_set(v_reuseFailAlloc_862_, 2, v_v_641_);
lean_ctor_set(v_reuseFailAlloc_862_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_862_, 4, v___x_859_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_642_))
{
lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_893_; 
lean_inc_ref(v_l_642_);
lean_inc(v_v_641_);
lean_inc(v_k_640_);
lean_inc(v_size_639_);
v_isSharedCheck_893_ = !lean_is_exclusive(v_l_468_);
if (v_isSharedCheck_893_ == 0)
{
lean_object* v_unused_894_; lean_object* v_unused_895_; lean_object* v_unused_896_; lean_object* v_unused_897_; lean_object* v_unused_898_; 
v_unused_894_ = lean_ctor_get(v_l_468_, 4);
lean_dec(v_unused_894_);
v_unused_895_ = lean_ctor_get(v_l_468_, 3);
lean_dec(v_unused_895_);
v_unused_896_ = lean_ctor_get(v_l_468_, 2);
lean_dec(v_unused_896_);
v_unused_897_ = lean_ctor_get(v_l_468_, 1);
lean_dec(v_unused_897_);
v_unused_898_ = lean_ctor_get(v_l_468_, 0);
lean_dec(v_unused_898_);
v___x_871_ = v_l_468_;
v_isShared_872_ = v_isSharedCheck_893_;
goto v_resetjp_870_;
}
else
{
lean_dec(v_l_468_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_893_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
if (!lean_is_scalar(v_r_643_))
{
lean_object* v_k_873_; lean_object* v_v_874_; lean_object* v_size_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_879_; 
lean_inc(v_tree_796_);
v_k_873_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_k_873_);
v_v_874_ = lean_ctor_get(v___x_795_, 1);
lean_inc(v_v_874_);
lean_dec_ref(v___x_795_);
v_size_875_ = lean_ctor_get(v_r_643_, 0);
v___x_876_ = lean_nat_add(v___x_649_, v_size_639_);
lean_dec(v_size_639_);
v___x_877_ = lean_nat_add(v___x_649_, v_size_875_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 4, v_tree_796_);
lean_ctor_set(v___x_793_, 3, v_r_643_);
lean_ctor_set(v___x_793_, 2, v_v_874_);
lean_ctor_set(v___x_793_, 1, v_k_873_);
lean_ctor_set(v___x_793_, 0, v___x_877_);
v___x_879_ = v___x_793_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v___x_877_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_k_873_);
lean_ctor_set(v_reuseFailAlloc_883_, 2, v_v_874_);
lean_ctor_set(v_reuseFailAlloc_883_, 3, v_r_643_);
lean_ctor_set(v_reuseFailAlloc_883_, 4, v_tree_796_);
v___x_879_ = v_reuseFailAlloc_883_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
lean_object* v___x_881_; 
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 4, v___x_879_);
lean_ctor_set(v___x_871_, 0, v___x_876_);
v___x_881_ = v___x_871_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_876_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v_k_640_);
lean_ctor_set(v_reuseFailAlloc_882_, 2, v_v_641_);
lean_ctor_set(v_reuseFailAlloc_882_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_882_, 4, v___x_879_);
v___x_881_ = v_reuseFailAlloc_882_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
return v___x_881_;
}
}
}
else
{
lean_object* v_k_884_; lean_object* v_v_885_; lean_object* v___x_886_; lean_object* v___x_888_; 
lean_dec(v_size_639_);
v_k_884_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_k_884_);
v_v_885_ = lean_ctor_get(v___x_795_, 1);
lean_inc(v_v_885_);
lean_dec_ref(v___x_795_);
v___x_886_ = lean_unsigned_to_nat(3u);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 4, v_r_643_);
lean_ctor_set(v___x_793_, 3, v_r_643_);
lean_ctor_set(v___x_793_, 2, v_v_885_);
lean_ctor_set(v___x_793_, 1, v_k_884_);
lean_ctor_set(v___x_793_, 0, v___x_649_);
v___x_888_ = v___x_793_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_k_884_);
lean_ctor_set(v_reuseFailAlloc_892_, 2, v_v_885_);
lean_ctor_set(v_reuseFailAlloc_892_, 3, v_r_643_);
lean_ctor_set(v_reuseFailAlloc_892_, 4, v_r_643_);
v___x_888_ = v_reuseFailAlloc_892_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
lean_object* v___x_890_; 
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 4, v___x_888_);
lean_ctor_set(v___x_871_, 0, v___x_886_);
v___x_890_ = v___x_871_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v___x_886_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v_k_640_);
lean_ctor_set(v_reuseFailAlloc_891_, 2, v_v_641_);
lean_ctor_set(v_reuseFailAlloc_891_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_891_, 4, v___x_888_);
v___x_890_ = v_reuseFailAlloc_891_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
return v___x_890_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_643_))
{
lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_923_; 
lean_inc(v_l_642_);
lean_inc(v_v_641_);
lean_inc(v_k_640_);
v_isSharedCheck_923_ = !lean_is_exclusive(v_l_468_);
if (v_isSharedCheck_923_ == 0)
{
lean_object* v_unused_924_; lean_object* v_unused_925_; lean_object* v_unused_926_; lean_object* v_unused_927_; lean_object* v_unused_928_; 
v_unused_924_ = lean_ctor_get(v_l_468_, 4);
lean_dec(v_unused_924_);
v_unused_925_ = lean_ctor_get(v_l_468_, 3);
lean_dec(v_unused_925_);
v_unused_926_ = lean_ctor_get(v_l_468_, 2);
lean_dec(v_unused_926_);
v_unused_927_ = lean_ctor_get(v_l_468_, 1);
lean_dec(v_unused_927_);
v_unused_928_ = lean_ctor_get(v_l_468_, 0);
lean_dec(v_unused_928_);
v___x_900_ = v_l_468_;
v_isShared_901_ = v_isSharedCheck_923_;
goto v_resetjp_899_;
}
else
{
lean_dec(v_l_468_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_923_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v_k_902_; lean_object* v_v_903_; lean_object* v_k_904_; lean_object* v_v_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_919_; 
v_k_902_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_k_902_);
v_v_903_ = lean_ctor_get(v___x_795_, 1);
lean_inc(v_v_903_);
lean_dec_ref(v___x_795_);
v_k_904_ = lean_ctor_get(v_r_643_, 1);
v_v_905_ = lean_ctor_get(v_r_643_, 2);
v_isSharedCheck_919_ = !lean_is_exclusive(v_r_643_);
if (v_isSharedCheck_919_ == 0)
{
lean_object* v_unused_920_; lean_object* v_unused_921_; lean_object* v_unused_922_; 
v_unused_920_ = lean_ctor_get(v_r_643_, 4);
lean_dec(v_unused_920_);
v_unused_921_ = lean_ctor_get(v_r_643_, 3);
lean_dec(v_unused_921_);
v_unused_922_ = lean_ctor_get(v_r_643_, 0);
lean_dec(v_unused_922_);
v___x_907_ = v_r_643_;
v_isShared_908_ = v_isSharedCheck_919_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_v_905_);
lean_inc(v_k_904_);
lean_dec(v_r_643_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_919_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_909_; lean_object* v___x_911_; 
v___x_909_ = lean_unsigned_to_nat(3u);
if (v_isShared_908_ == 0)
{
lean_ctor_set(v___x_907_, 4, v_l_642_);
lean_ctor_set(v___x_907_, 3, v_l_642_);
lean_ctor_set(v___x_907_, 2, v_v_641_);
lean_ctor_set(v___x_907_, 1, v_k_640_);
lean_ctor_set(v___x_907_, 0, v___x_649_);
v___x_911_ = v___x_907_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v_k_640_);
lean_ctor_set(v_reuseFailAlloc_918_, 2, v_v_641_);
lean_ctor_set(v_reuseFailAlloc_918_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_918_, 4, v_l_642_);
v___x_911_ = v_reuseFailAlloc_918_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
lean_object* v___x_913_; 
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 4, v_l_642_);
lean_ctor_set(v___x_793_, 3, v_l_642_);
lean_ctor_set(v___x_793_, 2, v_v_903_);
lean_ctor_set(v___x_793_, 1, v_k_902_);
lean_ctor_set(v___x_793_, 0, v___x_649_);
v___x_913_ = v___x_793_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_k_902_);
lean_ctor_set(v_reuseFailAlloc_917_, 2, v_v_903_);
lean_ctor_set(v_reuseFailAlloc_917_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_917_, 4, v_l_642_);
v___x_913_ = v_reuseFailAlloc_917_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
lean_object* v___x_915_; 
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 4, v___x_913_);
lean_ctor_set(v___x_900_, 3, v___x_911_);
lean_ctor_set(v___x_900_, 2, v_v_905_);
lean_ctor_set(v___x_900_, 1, v_k_904_);
lean_ctor_set(v___x_900_, 0, v___x_909_);
v___x_915_ = v___x_900_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v___x_909_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v_k_904_);
lean_ctor_set(v_reuseFailAlloc_916_, 2, v_v_905_);
lean_ctor_set(v_reuseFailAlloc_916_, 3, v___x_911_);
lean_ctor_set(v_reuseFailAlloc_916_, 4, v___x_913_);
v___x_915_ = v_reuseFailAlloc_916_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
return v___x_915_;
}
}
}
}
}
}
else
{
lean_object* v_k_929_; lean_object* v_v_930_; lean_object* v___x_931_; lean_object* v___x_933_; 
v_k_929_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_k_929_);
v_v_930_ = lean_ctor_get(v___x_795_, 1);
lean_inc(v_v_930_);
lean_dec_ref(v___x_795_);
v___x_931_ = lean_unsigned_to_nat(2u);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 4, v_r_643_);
lean_ctor_set(v___x_793_, 3, v_l_468_);
lean_ctor_set(v___x_793_, 2, v_v_930_);
lean_ctor_set(v___x_793_, 1, v_k_929_);
lean_ctor_set(v___x_793_, 0, v___x_931_);
v___x_933_ = v___x_793_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_931_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_k_929_);
lean_ctor_set(v_reuseFailAlloc_934_, 2, v_v_930_);
lean_ctor_set(v_reuseFailAlloc_934_, 3, v_l_468_);
lean_ctor_set(v_reuseFailAlloc_934_, 4, v_r_643_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
}
}
}
}
else
{
return v_l_468_;
}
}
else
{
return v_r_469_;
}
}
case 2:
{
lean_object* v_impl_941_; lean_object* v___x_942_; 
v_impl_941_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg(v_k_464_, v_r_469_);
v___x_942_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_941_))
{
if (!lean_is_scalar(v_l_468_))
{
lean_object* v_size_943_; lean_object* v_size_944_; lean_object* v_k_945_; lean_object* v_v_946_; lean_object* v_l_947_; lean_object* v_r_948_; lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
v_size_943_ = lean_ctor_get(v_impl_941_, 0);
v_size_944_ = lean_ctor_get(v_l_468_, 0);
v_k_945_ = lean_ctor_get(v_l_468_, 1);
v_v_946_ = lean_ctor_get(v_l_468_, 2);
v_l_947_ = lean_ctor_get(v_l_468_, 3);
v_r_948_ = lean_ctor_get(v_l_468_, 4);
lean_inc(v_r_948_);
v___x_949_ = lean_unsigned_to_nat(3u);
v___x_950_ = lean_nat_mul(v___x_949_, v_size_943_);
v___x_951_ = lean_nat_dec_lt(v___x_950_, v_size_944_);
lean_dec(v___x_950_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_955_; 
lean_dec(v_r_948_);
v___x_952_ = lean_nat_add(v___x_942_, v_size_944_);
v___x_953_ = lean_nat_add(v___x_952_, v_size_943_);
lean_dec(v___x_952_);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_impl_941_);
lean_ctor_set(v___x_471_, 0, v___x_953_);
v___x_955_ = v___x_471_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_953_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_956_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_956_, 3, v_l_468_);
lean_ctor_set(v_reuseFailAlloc_956_, 4, v_impl_941_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
else
{
lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_1013_; 
lean_inc(v_l_947_);
lean_inc(v_v_946_);
lean_inc(v_k_945_);
lean_inc(v_size_944_);
v_isSharedCheck_1013_ = !lean_is_exclusive(v_l_468_);
if (v_isSharedCheck_1013_ == 0)
{
lean_object* v_unused_1014_; lean_object* v_unused_1015_; lean_object* v_unused_1016_; lean_object* v_unused_1017_; lean_object* v_unused_1018_; 
v_unused_1014_ = lean_ctor_get(v_l_468_, 4);
lean_dec(v_unused_1014_);
v_unused_1015_ = lean_ctor_get(v_l_468_, 3);
lean_dec(v_unused_1015_);
v_unused_1016_ = lean_ctor_get(v_l_468_, 2);
lean_dec(v_unused_1016_);
v_unused_1017_ = lean_ctor_get(v_l_468_, 1);
lean_dec(v_unused_1017_);
v_unused_1018_ = lean_ctor_get(v_l_468_, 0);
lean_dec(v_unused_1018_);
v___x_958_ = v_l_468_;
v_isShared_959_ = v_isSharedCheck_1013_;
goto v_resetjp_957_;
}
else
{
lean_dec(v_l_468_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_1013_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v_size_960_; lean_object* v_size_961_; lean_object* v_k_962_; lean_object* v_v_963_; lean_object* v_l_964_; lean_object* v_r_965_; lean_object* v___x_966_; lean_object* v___x_967_; uint8_t v___x_968_; 
v_size_960_ = lean_ctor_get(v_l_947_, 0);
v_size_961_ = lean_ctor_get(v_r_948_, 0);
v_k_962_ = lean_ctor_get(v_r_948_, 1);
v_v_963_ = lean_ctor_get(v_r_948_, 2);
v_l_964_ = lean_ctor_get(v_r_948_, 3);
v_r_965_ = lean_ctor_get(v_r_948_, 4);
v___x_966_ = lean_unsigned_to_nat(2u);
v___x_967_ = lean_nat_mul(v___x_966_, v_size_960_);
v___x_968_ = lean_nat_dec_lt(v_size_961_, v___x_967_);
lean_dec(v___x_967_);
if (v___x_968_ == 0)
{
lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_997_; 
lean_inc(v_r_965_);
lean_inc(v_l_964_);
lean_inc(v_v_963_);
lean_inc(v_k_962_);
v_isSharedCheck_997_ = !lean_is_exclusive(v_r_948_);
if (v_isSharedCheck_997_ == 0)
{
lean_object* v_unused_998_; lean_object* v_unused_999_; lean_object* v_unused_1000_; lean_object* v_unused_1001_; lean_object* v_unused_1002_; 
v_unused_998_ = lean_ctor_get(v_r_948_, 4);
lean_dec(v_unused_998_);
v_unused_999_ = lean_ctor_get(v_r_948_, 3);
lean_dec(v_unused_999_);
v_unused_1000_ = lean_ctor_get(v_r_948_, 2);
lean_dec(v_unused_1000_);
v_unused_1001_ = lean_ctor_get(v_r_948_, 1);
lean_dec(v_unused_1001_);
v_unused_1002_ = lean_ctor_get(v_r_948_, 0);
lean_dec(v_unused_1002_);
v___x_970_ = v_r_948_;
v_isShared_971_ = v_isSharedCheck_997_;
goto v_resetjp_969_;
}
else
{
lean_dec(v_r_948_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_997_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___y_975_; lean_object* v___y_976_; lean_object* v___y_977_; lean_object* v___x_985_; lean_object* v___y_987_; 
v___x_972_ = lean_nat_add(v___x_942_, v_size_944_);
lean_dec(v_size_944_);
v___x_973_ = lean_nat_add(v___x_972_, v_size_943_);
lean_dec(v___x_972_);
v___x_985_ = lean_nat_add(v___x_942_, v_size_960_);
if (!lean_is_scalar(v_l_964_))
{
lean_object* v_size_995_; 
v_size_995_ = lean_ctor_get(v_l_964_, 0);
lean_inc(v_size_995_);
v___y_987_ = v_size_995_;
goto v___jp_986_;
}
else
{
lean_object* v___x_996_; 
v___x_996_ = lean_unsigned_to_nat(0u);
v___y_987_ = v___x_996_;
goto v___jp_986_;
}
v___jp_974_:
{
lean_object* v___x_978_; lean_object* v___x_980_; 
v___x_978_ = lean_nat_add(v___y_976_, v___y_977_);
lean_dec(v___y_977_);
lean_dec(v___y_976_);
if (v_isShared_971_ == 0)
{
lean_ctor_set(v___x_970_, 4, v_impl_941_);
lean_ctor_set(v___x_970_, 3, v_r_965_);
lean_ctor_set(v___x_970_, 2, v_v_467_);
lean_ctor_set(v___x_970_, 1, v_k_466_);
lean_ctor_set(v___x_970_, 0, v___x_978_);
v___x_980_ = v___x_970_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_978_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_984_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_984_, 3, v_r_965_);
lean_ctor_set(v_reuseFailAlloc_984_, 4, v_impl_941_);
v___x_980_ = v_reuseFailAlloc_984_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_982_; 
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 4, v___x_980_);
lean_ctor_set(v___x_958_, 3, v___y_975_);
lean_ctor_set(v___x_958_, 2, v_v_963_);
lean_ctor_set(v___x_958_, 1, v_k_962_);
lean_ctor_set(v___x_958_, 0, v___x_973_);
v___x_982_ = v___x_958_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_983_, 1, v_k_962_);
lean_ctor_set(v_reuseFailAlloc_983_, 2, v_v_963_);
lean_ctor_set(v_reuseFailAlloc_983_, 3, v___y_975_);
lean_ctor_set(v_reuseFailAlloc_983_, 4, v___x_980_);
v___x_982_ = v_reuseFailAlloc_983_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
return v___x_982_;
}
}
}
v___jp_986_:
{
lean_object* v___x_988_; lean_object* v___x_990_; 
v___x_988_ = lean_nat_add(v___x_985_, v___y_987_);
lean_dec(v___y_987_);
lean_dec(v___x_985_);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_l_964_);
lean_ctor_set(v___x_471_, 3, v_l_947_);
lean_ctor_set(v___x_471_, 2, v_v_946_);
lean_ctor_set(v___x_471_, 1, v_k_945_);
lean_ctor_set(v___x_471_, 0, v___x_988_);
v___x_990_ = v___x_471_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v___x_988_);
lean_ctor_set(v_reuseFailAlloc_994_, 1, v_k_945_);
lean_ctor_set(v_reuseFailAlloc_994_, 2, v_v_946_);
lean_ctor_set(v_reuseFailAlloc_994_, 3, v_l_947_);
lean_ctor_set(v_reuseFailAlloc_994_, 4, v_l_964_);
v___x_990_ = v_reuseFailAlloc_994_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
lean_object* v___x_991_; 
v___x_991_ = lean_nat_add(v___x_942_, v_size_943_);
if (!lean_is_scalar(v_r_965_))
{
lean_object* v_size_992_; 
v_size_992_ = lean_ctor_get(v_r_965_, 0);
lean_inc(v_size_992_);
v___y_975_ = v___x_990_;
v___y_976_ = v___x_991_;
v___y_977_ = v_size_992_;
goto v___jp_974_;
}
else
{
lean_object* v___x_993_; 
v___x_993_ = lean_unsigned_to_nat(0u);
v___y_975_ = v___x_990_;
v___y_976_ = v___x_991_;
v___y_977_ = v___x_993_;
goto v___jp_974_;
}
}
}
}
}
else
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_1003_ = lean_nat_add(v___x_942_, v_size_944_);
lean_dec(v_size_944_);
v___x_1004_ = lean_nat_add(v___x_1003_, v_size_943_);
lean_dec(v___x_1003_);
v___x_1005_ = lean_nat_add(v___x_942_, v_size_943_);
v___x_1006_ = lean_nat_add(v___x_1005_, v_size_961_);
lean_dec(v___x_1005_);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 4, v_impl_941_);
lean_ctor_set(v___x_958_, 3, v_r_948_);
lean_ctor_set(v___x_958_, 2, v_v_467_);
lean_ctor_set(v___x_958_, 1, v_k_466_);
lean_ctor_set(v___x_958_, 0, v___x_1006_);
v___x_1008_ = v___x_958_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v___x_1006_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_1012_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_1012_, 3, v_r_948_);
lean_ctor_set(v_reuseFailAlloc_1012_, 4, v_impl_941_);
v___x_1008_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1010_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v___x_1008_);
lean_ctor_set(v___x_471_, 3, v_l_947_);
lean_ctor_set(v___x_471_, 2, v_v_946_);
lean_ctor_set(v___x_471_, 1, v_k_945_);
lean_ctor_set(v___x_471_, 0, v___x_1004_);
v___x_1010_ = v___x_471_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_1004_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_k_945_);
lean_ctor_set(v_reuseFailAlloc_1011_, 2, v_v_946_);
lean_ctor_set(v_reuseFailAlloc_1011_, 3, v_l_947_);
lean_ctor_set(v_reuseFailAlloc_1011_, 4, v___x_1008_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
return v___x_1010_;
}
}
}
}
}
}
else
{
lean_object* v_size_1019_; lean_object* v___x_1020_; lean_object* v___x_1022_; 
v_size_1019_ = lean_ctor_get(v_impl_941_, 0);
v___x_1020_ = lean_nat_add(v___x_942_, v_size_1019_);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_impl_941_);
lean_ctor_set(v___x_471_, 0, v___x_1020_);
v___x_1022_ = v___x_471_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v___x_1020_);
lean_ctor_set(v_reuseFailAlloc_1023_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_1023_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_1023_, 3, v_l_468_);
lean_ctor_set(v_reuseFailAlloc_1023_, 4, v_impl_941_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
}
else
{
if (!lean_is_scalar(v_l_468_))
{
lean_object* v_l_1024_; 
v_l_1024_ = lean_ctor_get(v_l_468_, 3);
if (!lean_is_scalar(v_l_1024_))
{
lean_object* v_r_1025_; 
lean_inc_ref(v_l_1024_);
v_r_1025_ = lean_ctor_get(v_l_468_, 4);
lean_inc(v_r_1025_);
if (!lean_is_scalar(v_r_1025_))
{
lean_object* v_size_1026_; lean_object* v_k_1027_; lean_object* v_v_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1041_; 
v_size_1026_ = lean_ctor_get(v_l_468_, 0);
v_k_1027_ = lean_ctor_get(v_l_468_, 1);
v_v_1028_ = lean_ctor_get(v_l_468_, 2);
v_isSharedCheck_1041_ = !lean_is_exclusive(v_l_468_);
if (v_isSharedCheck_1041_ == 0)
{
lean_object* v_unused_1042_; lean_object* v_unused_1043_; 
v_unused_1042_ = lean_ctor_get(v_l_468_, 4);
lean_dec(v_unused_1042_);
v_unused_1043_ = lean_ctor_get(v_l_468_, 3);
lean_dec(v_unused_1043_);
v___x_1030_ = v_l_468_;
v_isShared_1031_ = v_isSharedCheck_1041_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_v_1028_);
lean_inc(v_k_1027_);
lean_inc(v_size_1026_);
lean_dec(v_l_468_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1041_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v_size_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1036_; 
v_size_1032_ = lean_ctor_get(v_r_1025_, 0);
v___x_1033_ = lean_nat_add(v___x_942_, v_size_1026_);
lean_dec(v_size_1026_);
v___x_1034_ = lean_nat_add(v___x_942_, v_size_1032_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 4, v_impl_941_);
lean_ctor_set(v___x_1030_, 3, v_r_1025_);
lean_ctor_set(v___x_1030_, 2, v_v_467_);
lean_ctor_set(v___x_1030_, 1, v_k_466_);
lean_ctor_set(v___x_1030_, 0, v___x_1034_);
v___x_1036_ = v___x_1030_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_1040_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_1040_, 3, v_r_1025_);
lean_ctor_set(v_reuseFailAlloc_1040_, 4, v_impl_941_);
v___x_1036_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
lean_object* v___x_1038_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v___x_1036_);
lean_ctor_set(v___x_471_, 3, v_l_1024_);
lean_ctor_set(v___x_471_, 2, v_v_1028_);
lean_ctor_set(v___x_471_, 1, v_k_1027_);
lean_ctor_set(v___x_471_, 0, v___x_1033_);
v___x_1038_ = v___x_471_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1033_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v_k_1027_);
lean_ctor_set(v_reuseFailAlloc_1039_, 2, v_v_1028_);
lean_ctor_set(v_reuseFailAlloc_1039_, 3, v_l_1024_);
lean_ctor_set(v_reuseFailAlloc_1039_, 4, v___x_1036_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
else
{
lean_object* v_k_1044_; lean_object* v_v_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1056_; 
v_k_1044_ = lean_ctor_get(v_l_468_, 1);
v_v_1045_ = lean_ctor_get(v_l_468_, 2);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_l_468_);
if (v_isSharedCheck_1056_ == 0)
{
lean_object* v_unused_1057_; lean_object* v_unused_1058_; lean_object* v_unused_1059_; 
v_unused_1057_ = lean_ctor_get(v_l_468_, 4);
lean_dec(v_unused_1057_);
v_unused_1058_ = lean_ctor_get(v_l_468_, 3);
lean_dec(v_unused_1058_);
v_unused_1059_ = lean_ctor_get(v_l_468_, 0);
lean_dec(v_unused_1059_);
v___x_1047_ = v_l_468_;
v_isShared_1048_ = v_isSharedCheck_1056_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_v_1045_);
lean_inc(v_k_1044_);
lean_dec(v_l_468_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1056_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v___x_1049_; lean_object* v___x_1051_; 
v___x_1049_ = lean_unsigned_to_nat(3u);
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 3, v_r_1025_);
lean_ctor_set(v___x_1047_, 2, v_v_467_);
lean_ctor_set(v___x_1047_, 1, v_k_466_);
lean_ctor_set(v___x_1047_, 0, v___x_942_);
v___x_1051_ = v___x_1047_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v___x_942_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_1055_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_1055_, 3, v_r_1025_);
lean_ctor_set(v_reuseFailAlloc_1055_, 4, v_r_1025_);
v___x_1051_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
lean_object* v___x_1053_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v___x_1051_);
lean_ctor_set(v___x_471_, 3, v_l_1024_);
lean_ctor_set(v___x_471_, 2, v_v_1045_);
lean_ctor_set(v___x_471_, 1, v_k_1044_);
lean_ctor_set(v___x_471_, 0, v___x_1049_);
v___x_1053_ = v___x_471_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v___x_1049_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_k_1044_);
lean_ctor_set(v_reuseFailAlloc_1054_, 2, v_v_1045_);
lean_ctor_set(v_reuseFailAlloc_1054_, 3, v_l_1024_);
lean_ctor_set(v_reuseFailAlloc_1054_, 4, v___x_1051_);
v___x_1053_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
return v___x_1053_;
}
}
}
}
}
else
{
lean_object* v_r_1060_; 
v_r_1060_ = lean_ctor_get(v_l_468_, 4);
lean_inc(v_r_1060_);
if (!lean_is_scalar(v_r_1060_))
{
lean_object* v_k_1061_; lean_object* v_v_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1085_; 
lean_inc(v_l_1024_);
v_k_1061_ = lean_ctor_get(v_l_468_, 1);
v_v_1062_ = lean_ctor_get(v_l_468_, 2);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_l_468_);
if (v_isSharedCheck_1085_ == 0)
{
lean_object* v_unused_1086_; lean_object* v_unused_1087_; lean_object* v_unused_1088_; 
v_unused_1086_ = lean_ctor_get(v_l_468_, 4);
lean_dec(v_unused_1086_);
v_unused_1087_ = lean_ctor_get(v_l_468_, 3);
lean_dec(v_unused_1087_);
v_unused_1088_ = lean_ctor_get(v_l_468_, 0);
lean_dec(v_unused_1088_);
v___x_1064_ = v_l_468_;
v_isShared_1065_ = v_isSharedCheck_1085_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_v_1062_);
lean_inc(v_k_1061_);
lean_dec(v_l_468_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1085_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v_k_1066_; lean_object* v_v_1067_; lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1081_; 
v_k_1066_ = lean_ctor_get(v_r_1060_, 1);
v_v_1067_ = lean_ctor_get(v_r_1060_, 2);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_r_1060_);
if (v_isSharedCheck_1081_ == 0)
{
lean_object* v_unused_1082_; lean_object* v_unused_1083_; lean_object* v_unused_1084_; 
v_unused_1082_ = lean_ctor_get(v_r_1060_, 4);
lean_dec(v_unused_1082_);
v_unused_1083_ = lean_ctor_get(v_r_1060_, 3);
lean_dec(v_unused_1083_);
v_unused_1084_ = lean_ctor_get(v_r_1060_, 0);
lean_dec(v_unused_1084_);
v___x_1069_ = v_r_1060_;
v_isShared_1070_ = v_isSharedCheck_1081_;
goto v_resetjp_1068_;
}
else
{
lean_inc(v_v_1067_);
lean_inc(v_k_1066_);
lean_dec(v_r_1060_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1081_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v___x_1071_; lean_object* v___x_1073_; 
v___x_1071_ = lean_unsigned_to_nat(3u);
if (v_isShared_1070_ == 0)
{
lean_ctor_set(v___x_1069_, 4, v_l_1024_);
lean_ctor_set(v___x_1069_, 3, v_l_1024_);
lean_ctor_set(v___x_1069_, 2, v_v_1062_);
lean_ctor_set(v___x_1069_, 1, v_k_1061_);
lean_ctor_set(v___x_1069_, 0, v___x_942_);
v___x_1073_ = v___x_1069_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v___x_942_);
lean_ctor_set(v_reuseFailAlloc_1080_, 1, v_k_1061_);
lean_ctor_set(v_reuseFailAlloc_1080_, 2, v_v_1062_);
lean_ctor_set(v_reuseFailAlloc_1080_, 3, v_l_1024_);
lean_ctor_set(v_reuseFailAlloc_1080_, 4, v_l_1024_);
v___x_1073_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
lean_object* v___x_1075_; 
if (v_isShared_1065_ == 0)
{
lean_ctor_set(v___x_1064_, 4, v_l_1024_);
lean_ctor_set(v___x_1064_, 2, v_v_467_);
lean_ctor_set(v___x_1064_, 1, v_k_466_);
lean_ctor_set(v___x_1064_, 0, v___x_942_);
v___x_1075_ = v___x_1064_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v___x_942_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_1079_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_1079_, 3, v_l_1024_);
lean_ctor_set(v_reuseFailAlloc_1079_, 4, v_l_1024_);
v___x_1075_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1077_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v___x_1075_);
lean_ctor_set(v___x_471_, 3, v___x_1073_);
lean_ctor_set(v___x_471_, 2, v_v_1067_);
lean_ctor_set(v___x_471_, 1, v_k_1066_);
lean_ctor_set(v___x_471_, 0, v___x_1071_);
v___x_1077_ = v___x_471_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v___x_1071_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v_k_1066_);
lean_ctor_set(v_reuseFailAlloc_1078_, 2, v_v_1067_);
lean_ctor_set(v_reuseFailAlloc_1078_, 3, v___x_1073_);
lean_ctor_set(v_reuseFailAlloc_1078_, 4, v___x_1075_);
v___x_1077_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
return v___x_1077_;
}
}
}
}
}
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1091_; 
v___x_1089_ = lean_unsigned_to_nat(2u);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_r_1060_);
lean_ctor_set(v___x_471_, 0, v___x_1089_);
v___x_1091_ = v___x_471_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___x_1089_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_1092_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_1092_, 3, v_l_468_);
lean_ctor_set(v_reuseFailAlloc_1092_, 4, v_r_1060_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
return v___x_1091_;
}
}
}
}
else
{
lean_object* v___x_1094_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_l_468_);
lean_ctor_set(v___x_471_, 0, v___x_942_);
v___x_1094_ = v___x_471_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v___x_942_);
lean_ctor_set(v_reuseFailAlloc_1095_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_1095_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_1095_, 3, v_l_468_);
lean_ctor_set(v_reuseFailAlloc_1095_, 4, v_l_468_);
v___x_1094_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
return v___x_1094_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_465_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg___boxed(lean_object* v_k_1098_, lean_object* v_t_1099_){
_start:
{
lean_object* v_res_1100_; 
v_res_1100_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg(v_k_1098_, v_t_1099_);
lean_dec(v_k_1098_);
return v_res_1100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_removeBuiltinDocString(lean_object* v_declName_1101_){
_start:
{
lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v_tag_1107_; 
v___x_1103_ = l___private_Lean_DocString_Extension_0__Lean_builtinDocStrings;
v___x_1104_ = lean_st_ref_take(v___x_1103_);
v___x_1105_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg(v_declName_1101_, v___x_1104_);
v___x_1106_ = lean_st_ref_put(v___x_1103_, v___x_1105_);
v_tag_1107_ = 0;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_removeBuiltinDocString___boxed(lean_object* v_declName_1108_, lean_object* v_a_1109_){
_start:
{
lean_object* v_res_1110_; 
{
struct lean_results_1 _res = l_Lean_removeBuiltinDocString(v_declName_1108_);
v_res_1110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1110_, 0, _res.v0);
}
lean_dec(v_declName_1108_);
return v_res_1110_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0(lean_object* v_00_u03b2_1111_, lean_object* v_k_1112_, lean_object* v_t_1113_, lean_object* v_h_1114_){
_start:
{
lean_object* v___x_1115_; 
v___x_1115_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___redArg(v_k_1112_, v_t_1113_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0___boxed(lean_object* v_00_u03b2_1116_, lean_object* v_k_1117_, lean_object* v_t_1118_, lean_object* v_h_1119_){
_start:
{
lean_object* v_res_1120_; 
v_res_1120_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_removeBuiltinDocString_spec__0(v_00_u03b2_1116_, v_k_1117_, v_t_1118_, v_h_1119_);
lean_dec(v_k_1117_);
return v_res_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getBuiltinVersoDocStrings(){
_start:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v_tag_1124_; 
v___x_1122_ = l___private_Lean_DocString_Extension_0__Lean_builtinVersoDocStrings;
v___x_1123_ = lean_st_ref_get(v___x_1122_);
v_tag_1124_ = 0;
struct lean_results_1 _res = {v___x_1123_, v_tag_1124_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinVersoDocStrings___boxed(lean_object* v_a_1125_){
_start:
{
lean_object* v_res_1126_; 
{
struct lean_results_1 _res = l_Lean_getBuiltinVersoDocStrings();
v_res_1126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1126_, 0, _res.v0);
}
return v_res_1126_;
}
}
static lean_object* _init_l_Lean_throwIfHasDocString___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = ((lean_object*)(l_Lean_throwIfHasDocString___redArg___lam__0___closed__0));
v___x_1129_ = l_Lean_stringToMessageData(v___x_1128_);
return v___x_1129_;
}
}
static lean_object* _init_l_Lean_throwIfHasDocString___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1131_ = ((lean_object*)(l_Lean_throwIfHasDocString___redArg___lam__0___closed__2));
v___x_1132_ = l_Lean_stringToMessageData(v___x_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwIfHasDocString___redArg___lam__0(lean_object* v_declName_1133_, lean_object* v_inst_1134_, lean_object* v_inst_1135_, lean_object* v_toPure_1136_, lean_object* v_env_1137_){
_start:
{
lean_object* v___x_1146_; lean_object* v___x_1147_; uint8_t v___x_1148_; 
v___x_1146_ = l_Lean_docStringExt;
v___x_1147_ = lean_box(1);
lean_inc(v_declName_1133_);
v___x_1148_ = l_Lean_MapDeclarationExtension_contains___redArg(v___x_1146_, v_env_1137_, v_declName_1133_, v___x_1147_);
if (v___x_1148_ == 0)
{
lean_object* v___x_1149_; uint8_t v___x_1150_; 
v___x_1149_ = l_Lean_versoDocStringExt;
lean_inc(v_declName_1133_);
v___x_1150_ = l_Lean_MapDeclarationExtension_contains___redArg(v___x_1149_, v_env_1137_, v_declName_1133_, v___x_1147_);
if (v___x_1150_ == 0)
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
lean_dec_ref(v_inst_1135_);
lean_dec_ref(v_inst_1134_);
lean_dec(v_declName_1133_);
v___x_1151_ = lean_box(0);
v___x_1152_ = lean_apply_2(v_toPure_1136_, lean_box(0), v___x_1151_);
return v___x_1152_;
}
else
{
lean_dec(v_toPure_1136_);
goto v___jp_1138_;
}
}
else
{
lean_dec(v_toPure_1136_);
goto v___jp_1138_;
}
v___jp_1138_:
{
lean_object* v___x_1139_; uint8_t v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1139_ = lean_obj_once(&l_Lean_throwIfHasDocString___redArg___lam__0___closed__1, &l_Lean_throwIfHasDocString___redArg___lam__0___closed__1_once, _init_l_Lean_throwIfHasDocString___redArg___lam__0___closed__1);
v___x_1140_ = 0;
v___x_1141_ = l_Lean_MessageData_ofConstName(v_declName_1133_, v___x_1140_);
v___x_1142_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1139_);
lean_ctor_set(v___x_1142_, 1, v___x_1141_);
v___x_1143_ = lean_obj_once(&l_Lean_throwIfHasDocString___redArg___lam__0___closed__3, &l_Lean_throwIfHasDocString___redArg___lam__0___closed__3_once, _init_l_Lean_throwIfHasDocString___redArg___lam__0___closed__3);
v___x_1144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1142_);
lean_ctor_set(v___x_1144_, 1, v___x_1143_);
v___x_1145_ = l_Lean_throwError___redArg(v_inst_1134_, v_inst_1135_, v___x_1144_);
return v___x_1145_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwIfHasDocString___redArg___lam__0___boxed(lean_object* v_declName_1153_, lean_object* v_inst_1154_, lean_object* v_inst_1155_, lean_object* v_toPure_1156_, lean_object* v_env_1157_){
_start:
{
lean_object* v_res_1158_; 
v_res_1158_ = l_Lean_throwIfHasDocString___redArg___lam__0(v_declName_1153_, v_inst_1154_, v_inst_1155_, v_toPure_1156_, v_env_1157_);
lean_dec_ref(v_env_1157_);
return v_res_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwIfHasDocString___redArg(lean_object* v_inst_1159_, lean_object* v_inst_1160_, lean_object* v_inst_1161_, lean_object* v_declName_1162_){
_start:
{
lean_object* v_toApplicative_1163_; lean_object* v_toBind_1164_; lean_object* v_getEnv_1165_; lean_object* v_toPure_1166_; lean_object* v___f_1167_; lean_object* v___x_1168_; 
v_toApplicative_1163_ = lean_ctor_get(v_inst_1159_, 0);
v_toBind_1164_ = lean_ctor_get(v_inst_1159_, 1);
lean_inc(v_toBind_1164_);
v_getEnv_1165_ = lean_ctor_get(v_inst_1161_, 0);
lean_inc(v_getEnv_1165_);
lean_dec_ref(v_inst_1161_);
v_toPure_1166_ = lean_ctor_get(v_toApplicative_1163_, 1);
lean_inc(v_toPure_1166_);
v___f_1167_ = lean_alloc_closure((void*)(l_Lean_throwIfHasDocString___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1167_, 0, v_declName_1162_);
lean_closure_set(v___f_1167_, 1, v_inst_1159_);
lean_closure_set(v___f_1167_, 2, v_inst_1160_);
lean_closure_set(v___f_1167_, 3, v_toPure_1166_);
v___x_1168_ = lean_apply_4(v_toBind_1164_, lean_box(0), lean_box(0), v_getEnv_1165_, v___f_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwIfHasDocString(lean_object* v_m_1169_, lean_object* v_inst_1170_, lean_object* v_inst_1171_, lean_object* v_inst_1172_, lean_object* v_declName_1173_){
_start:
{
lean_object* v___x_1174_; 
v___x_1174_ = l_Lean_throwIfHasDocString___redArg(v_inst_1170_, v_inst_1171_, v_inst_1172_, v_declName_1173_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg___lam__0(lean_object* v_docString_1175_, lean_object* v_declName_1176_, lean_object* v_env_1177_){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; uint8_t v___x_1180_; lean_object* v___x_1181_; 
v___x_1178_ = l_Lean_docStringExt;
v___x_1179_ = l_String_removeLeadingSpaces(v_docString_1175_);
v___x_1180_ = 1;
v___x_1181_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_1178_, v_env_1177_, v_declName_1176_, v___x_1179_, v___x_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg___lam__1(lean_object* v_modifyEnv_1182_, lean_object* v___f_1183_, lean_object* v_____r_1184_){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = lean_apply_1(v_modifyEnv_1182_, v___f_1183_);
return v___x_1185_;
}
}
static lean_object* _init_l_Lean_addDocStringCore___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = ((lean_object*)(l_Lean_addDocStringCore___redArg___lam__2___closed__0));
v___x_1188_ = l_Lean_stringToMessageData(v___x_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg___lam__2(lean_object* v_declName_1189_, lean_object* v_modifyEnv_1190_, lean_object* v___f_1191_, lean_object* v_inst_1192_, lean_object* v_inst_1193_, lean_object* v_toBind_1194_, lean_object* v___f_1195_, lean_object* v_____do__lift_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_1196_, v_declName_1189_);
if (!lean_is_scalar(v___x_1197_))
{
uint8_t v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; 
lean_dec_ref_known(v___x_1197_, 1);
lean_dec_ref(v___f_1191_);
lean_dec(v_modifyEnv_1190_);
v___x_1199_ = 0;
v___x_1200_ = lean_obj_once(&l_Lean_throwIfHasDocString___redArg___lam__0___closed__1, &l_Lean_throwIfHasDocString___redArg___lam__0___closed__1_once, _init_l_Lean_throwIfHasDocString___redArg___lam__0___closed__1);
v___x_1201_ = l_Lean_MessageData_ofConstName(v_declName_1189_, v___x_1199_);
v___x_1202_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1200_);
lean_ctor_set(v___x_1202_, 1, v___x_1201_);
v___x_1203_ = lean_obj_once(&l_Lean_addDocStringCore___redArg___lam__2___closed__1, &l_Lean_addDocStringCore___redArg___lam__2___closed__1_once, _init_l_Lean_addDocStringCore___redArg___lam__2___closed__1);
v___x_1204_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = l_Lean_throwError___redArg(v_inst_1192_, v_inst_1193_, v___x_1204_);
v___x_1206_ = lean_apply_4(v_toBind_1194_, lean_box(0), lean_box(0), v___x_1205_, v___f_1195_);
return v___x_1206_;
}
else
{
lean_object* v___x_1198_; 
lean_dec(v___f_1195_);
lean_dec(v_toBind_1194_);
lean_dec_ref(v_inst_1193_);
lean_dec_ref(v_inst_1192_);
lean_dec(v_declName_1189_);
v___x_1198_ = lean_apply_1(v_modifyEnv_1190_, v___f_1191_);
return v___x_1198_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg___lam__2___boxed(lean_object* v_declName_1207_, lean_object* v_modifyEnv_1208_, lean_object* v___f_1209_, lean_object* v_inst_1210_, lean_object* v_inst_1211_, lean_object* v_toBind_1212_, lean_object* v___f_1213_, lean_object* v_____do__lift_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l_Lean_addDocStringCore___redArg___lam__2(v_declName_1207_, v_modifyEnv_1208_, v___f_1209_, v_inst_1210_, v_inst_1211_, v_toBind_1212_, v___f_1213_, v_____do__lift_1214_);
lean_dec_ref(v_____do__lift_1214_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___redArg(lean_object* v_inst_1216_, lean_object* v_inst_1217_, lean_object* v_inst_1218_, lean_object* v_declName_1219_, lean_object* v_docString_1220_){
_start:
{
lean_object* v_toBind_1221_; lean_object* v_getEnv_1222_; lean_object* v_modifyEnv_1223_; lean_object* v___f_1224_; lean_object* v___f_1225_; lean_object* v___f_1226_; lean_object* v___x_1227_; 
v_toBind_1221_ = lean_ctor_get(v_inst_1216_, 1);
lean_inc_n(v_toBind_1221_, 2);
v_getEnv_1222_ = lean_ctor_get(v_inst_1218_, 0);
lean_inc(v_getEnv_1222_);
v_modifyEnv_1223_ = lean_ctor_get(v_inst_1218_, 1);
lean_inc_n(v_modifyEnv_1223_, 2);
lean_dec_ref(v_inst_1218_);
lean_inc(v_declName_1219_);
v___f_1224_ = lean_alloc_closure((void*)(l_Lean_addDocStringCore___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1224_, 0, v_docString_1220_);
lean_closure_set(v___f_1224_, 1, v_declName_1219_);
lean_inc_ref(v___f_1224_);
v___f_1225_ = lean_alloc_closure((void*)(l_Lean_addDocStringCore___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1225_, 0, v_modifyEnv_1223_);
lean_closure_set(v___f_1225_, 1, v___f_1224_);
v___f_1226_ = lean_alloc_closure((void*)(l_Lean_addDocStringCore___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_1226_, 0, v_declName_1219_);
lean_closure_set(v___f_1226_, 1, v_modifyEnv_1223_);
lean_closure_set(v___f_1226_, 2, v___f_1224_);
lean_closure_set(v___f_1226_, 3, v_inst_1216_);
lean_closure_set(v___f_1226_, 4, v_inst_1217_);
lean_closure_set(v___f_1226_, 5, v_toBind_1221_);
lean_closure_set(v___f_1226_, 6, v___f_1225_);
v___x_1227_ = lean_apply_4(v_toBind_1221_, lean_box(0), lean_box(0), v_getEnv_1222_, v___f_1226_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore(lean_object* v_m_1228_, lean_object* v_inst_1229_, lean_object* v_inst_1230_, lean_object* v_inst_1231_, lean_object* v_inst_1232_, lean_object* v_declName_1233_, lean_object* v_docString_1234_){
_start:
{
lean_object* v___x_1235_; 
v___x_1235_ = l_Lean_addDocStringCore___redArg(v_inst_1229_, v_inst_1230_, v_inst_1231_, v_declName_1233_, v_docString_1234_);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore___boxed(lean_object* v_m_1236_, lean_object* v_inst_1237_, lean_object* v_inst_1238_, lean_object* v_inst_1239_, lean_object* v_inst_1240_, lean_object* v_declName_1241_, lean_object* v_docString_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l_Lean_addDocStringCore(v_m_1236_, v_inst_1237_, v_inst_1238_, v_inst_1239_, v_inst_1240_, v_declName_1241_, v_docString_1242_);
lean_dec(v_inst_1240_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg___lam__0(lean_object* v_declName_1245_, lean_object* v_ps_1246_){
_start:
{
lean_object* v_importedEntries_1247_; lean_object* v_state_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1257_; 
v_importedEntries_1247_ = lean_ctor_get(v_ps_1246_, 0);
v_state_1248_ = lean_ctor_get(v_ps_1246_, 1);
v_isSharedCheck_1257_ = !lean_is_exclusive(v_ps_1246_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1250_ = v_ps_1246_;
v_isShared_1251_ = v_isSharedCheck_1257_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_state_1248_);
lean_inc(v_importedEntries_1247_);
lean_dec(v_ps_1246_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1257_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1255_; 
v___x_1252_ = ((lean_object*)(l_Lean_removeDocStringCore___redArg___lam__0___closed__0));
v___x_1253_ = l_Std_DTreeMap_Internal_Impl_erase___redArg(v___x_1252_, v_declName_1245_, v_state_1248_);
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 1, v___x_1253_);
v___x_1255_ = v___x_1250_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v_importedEntries_1247_);
lean_ctor_set(v_reuseFailAlloc_1256_, 1, v___x_1253_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
return v___x_1255_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg___lam__1(lean_object* v___f_1258_, lean_object* v_env_1259_){
_start:
{
lean_object* v___x_1260_; lean_object* v_toEnvExtension_1261_; uint8_t v_logWrites_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v___x_1265_; 
v___x_1260_ = l_Lean_docStringExt;
v_toEnvExtension_1261_ = lean_ctor_get(v___x_1260_, 0);
v_logWrites_1262_ = lean_ctor_get_uint8(v_toEnvExtension_1261_, sizeof(void*)*6);
v___x_1263_ = lean_box(2);
v___x_1264_ = lean_box(0);
v___x_1265_ = 1;
if (v_logWrites_1262_ == 0)
{
lean_object* v___x_1266_; 
lean_inc_ref(v_toEnvExtension_1261_);
v___x_1266_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1261_, v_env_1259_, v___f_1258_, v___x_1263_, v___x_1264_, v___x_1265_);
return v___x_1266_;
}
else
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
lean_inc_ref_n(v_toEnvExtension_1261_, 2);
v___x_1267_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1261_, v_env_1259_);
lean_dec_ref(v_env_1259_);
v___x_1268_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1261_, v___x_1267_, v___f_1258_, v___x_1263_, v___x_1264_, v___x_1265_);
return v___x_1268_;
}
}
}
static lean_object* _init_l_Lean_removeDocStringCore___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1270_ = ((lean_object*)(l_Lean_removeDocStringCore___redArg___lam__3___closed__0));
v___x_1271_ = l_Lean_stringToMessageData(v___x_1270_);
return v___x_1271_;
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg___lam__3(lean_object* v_declName_1272_, lean_object* v_modifyEnv_1273_, lean_object* v___f_1274_, lean_object* v_inst_1275_, lean_object* v_inst_1276_, lean_object* v_toBind_1277_, lean_object* v___f_1278_, lean_object* v_____do__lift_1279_){
_start:
{
lean_object* v___x_1280_; 
v___x_1280_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_1279_, v_declName_1272_);
if (!lean_is_scalar(v___x_1280_))
{
uint8_t v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
lean_dec_ref_known(v___x_1280_, 1);
lean_dec_ref(v___f_1274_);
lean_dec(v_modifyEnv_1273_);
v___x_1282_ = 0;
v___x_1283_ = lean_obj_once(&l_Lean_removeDocStringCore___redArg___lam__3___closed__1, &l_Lean_removeDocStringCore___redArg___lam__3___closed__1_once, _init_l_Lean_removeDocStringCore___redArg___lam__3___closed__1);
v___x_1284_ = l_Lean_MessageData_ofConstName(v_declName_1272_, v___x_1282_);
v___x_1285_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1283_);
lean_ctor_set(v___x_1285_, 1, v___x_1284_);
v___x_1286_ = lean_obj_once(&l_Lean_addDocStringCore___redArg___lam__2___closed__1, &l_Lean_addDocStringCore___redArg___lam__2___closed__1_once, _init_l_Lean_addDocStringCore___redArg___lam__2___closed__1);
v___x_1287_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1285_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
v___x_1288_ = l_Lean_throwError___redArg(v_inst_1275_, v_inst_1276_, v___x_1287_);
v___x_1289_ = lean_apply_4(v_toBind_1277_, lean_box(0), lean_box(0), v___x_1288_, v___f_1278_);
return v___x_1289_;
}
else
{
lean_object* v___x_1281_; 
lean_dec(v___f_1278_);
lean_dec(v_toBind_1277_);
lean_dec_ref(v_inst_1276_);
lean_dec_ref(v_inst_1275_);
lean_dec(v_declName_1272_);
v___x_1281_ = lean_apply_1(v_modifyEnv_1273_, v___f_1274_);
return v___x_1281_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg___lam__3___boxed(lean_object* v_declName_1290_, lean_object* v_modifyEnv_1291_, lean_object* v___f_1292_, lean_object* v_inst_1293_, lean_object* v_inst_1294_, lean_object* v_toBind_1295_, lean_object* v___f_1296_, lean_object* v_____do__lift_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l_Lean_removeDocStringCore___redArg___lam__3(v_declName_1290_, v_modifyEnv_1291_, v___f_1292_, v_inst_1293_, v_inst_1294_, v_toBind_1295_, v___f_1296_, v_____do__lift_1297_);
lean_dec_ref(v_____do__lift_1297_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___redArg(lean_object* v_inst_1299_, lean_object* v_inst_1300_, lean_object* v_inst_1301_, lean_object* v_declName_1302_){
_start:
{
lean_object* v_toBind_1303_; lean_object* v_getEnv_1304_; lean_object* v_modifyEnv_1305_; lean_object* v___f_1306_; lean_object* v___f_1307_; lean_object* v___f_1308_; lean_object* v___f_1309_; lean_object* v___x_1310_; 
v_toBind_1303_ = lean_ctor_get(v_inst_1299_, 1);
lean_inc_n(v_toBind_1303_, 2);
v_getEnv_1304_ = lean_ctor_get(v_inst_1301_, 0);
lean_inc(v_getEnv_1304_);
v_modifyEnv_1305_ = lean_ctor_get(v_inst_1301_, 1);
lean_inc_n(v_modifyEnv_1305_, 2);
lean_dec_ref(v_inst_1301_);
lean_inc(v_declName_1302_);
v___f_1306_ = lean_alloc_closure((void*)(l_Lean_removeDocStringCore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1306_, 0, v_declName_1302_);
v___f_1307_ = lean_alloc_closure((void*)(l_Lean_removeDocStringCore___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1307_, 0, v___f_1306_);
lean_inc_ref(v___f_1307_);
v___f_1308_ = lean_alloc_closure((void*)(l_Lean_addDocStringCore___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1308_, 0, v_modifyEnv_1305_);
lean_closure_set(v___f_1308_, 1, v___f_1307_);
v___f_1309_ = lean_alloc_closure((void*)(l_Lean_removeDocStringCore___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_1309_, 0, v_declName_1302_);
lean_closure_set(v___f_1309_, 1, v_modifyEnv_1305_);
lean_closure_set(v___f_1309_, 2, v___f_1307_);
lean_closure_set(v___f_1309_, 3, v_inst_1299_);
lean_closure_set(v___f_1309_, 4, v_inst_1300_);
lean_closure_set(v___f_1309_, 5, v_toBind_1303_);
lean_closure_set(v___f_1309_, 6, v___f_1308_);
v___x_1310_ = lean_apply_4(v_toBind_1303_, lean_box(0), lean_box(0), v_getEnv_1304_, v___f_1309_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore(lean_object* v_m_1311_, lean_object* v_inst_1312_, lean_object* v_inst_1313_, lean_object* v_inst_1314_, lean_object* v_inst_1315_, lean_object* v_declName_1316_){
_start:
{
lean_object* v___x_1317_; 
v___x_1317_ = l_Lean_removeDocStringCore___redArg(v_inst_1312_, v_inst_1313_, v_inst_1314_, v_declName_1316_);
return v___x_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_removeDocStringCore___boxed(lean_object* v_m_1318_, lean_object* v_inst_1319_, lean_object* v_inst_1320_, lean_object* v_inst_1321_, lean_object* v_inst_1322_, lean_object* v_declName_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_Lean_removeDocStringCore(v_m_1318_, v_inst_1319_, v_inst_1320_, v_inst_1321_, v_inst_1322_, v_declName_1323_);
lean_dec(v_inst_1322_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore_x27___redArg(lean_object* v_inst_1325_, lean_object* v_inst_1326_, lean_object* v_inst_1327_, lean_object* v_declName_1328_, lean_object* v_docString_x3f_1329_){
_start:
{
if (!lean_is_scalar(v_docString_x3f_1329_))
{
lean_object* v_val_1334_; lean_object* v___x_1335_; 
v_val_1334_ = lean_ctor_get(v_docString_x3f_1329_, 0);
lean_inc(v_val_1334_);
lean_dec_ref_known(v_docString_x3f_1329_, 1);
v___x_1335_ = l_Lean_addDocStringCore___redArg(v_inst_1325_, v_inst_1326_, v_inst_1327_, v_declName_1328_, v_val_1334_);
return v___x_1335_;
}
else
{
lean_object* v_toApplicative_1330_; lean_object* v_toPure_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v_toApplicative_1330_ = lean_ctor_get(v_inst_1325_, 0);
lean_inc_ref(v_toApplicative_1330_);
lean_dec(v_declName_1328_);
lean_dec_ref(v_inst_1327_);
lean_dec_ref(v_inst_1326_);
lean_dec_ref(v_inst_1325_);
v_toPure_1331_ = lean_ctor_get(v_toApplicative_1330_, 1);
lean_inc(v_toPure_1331_);
lean_dec_ref(v_toApplicative_1330_);
v___x_1332_ = lean_box(0);
v___x_1333_ = lean_apply_2(v_toPure_1331_, lean_box(0), v___x_1332_);
return v___x_1333_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore_x27(lean_object* v_m_1336_, lean_object* v_inst_1337_, lean_object* v_inst_1338_, lean_object* v_inst_1339_, lean_object* v_inst_1340_, lean_object* v_declName_1341_, lean_object* v_docString_x3f_1342_){
_start:
{
lean_object* v___x_1343_; 
v___x_1343_ = l_Lean_addDocStringCore_x27___redArg(v_inst_1337_, v_inst_1338_, v_inst_1339_, v_declName_1341_, v_docString_x3f_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDocStringCore_x27___boxed(lean_object* v_m_1344_, lean_object* v_inst_1345_, lean_object* v_inst_1346_, lean_object* v_inst_1347_, lean_object* v_inst_1348_, lean_object* v_declName_1349_, lean_object* v_docString_x3f_1350_){
_start:
{
lean_object* v_res_1351_; 
v_res_1351_ = l_Lean_addDocStringCore_x27(v_m_1344_, v_inst_1345_, v_inst_1346_, v_inst_1347_, v_inst_1348_, v_declName_1349_, v_docString_x3f_1350_);
lean_dec(v_inst_1348_);
return v_res_1351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findInternalDocString_x3f(lean_object* v_env_1352_, lean_object* v_declName_1353_, uint8_t v_includeBuiltin_1354_){
_start:
{
lean_object* v_md_1357_; lean_object* v_v_1362_; lean_object* v___x_1369_; lean_object* v_toEnvExtension_1370_; lean_object* v_asyncMode_1371_; uint8_t v___x_1372_; lean_object* v___x_1373_; 
v___x_1369_ = l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt;
v_toEnvExtension_1370_ = lean_ctor_get(v___x_1369_, 0);
v_asyncMode_1371_ = lean_ctor_get(v_toEnvExtension_1370_, 2);
v___x_1372_ = 1;
lean_inc(v_declName_1353_);
v___x_1373_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1369_, v_env_1352_, v_declName_1353_, v_asyncMode_1371_, v___x_1372_);
if (lean_obj_tag(v___x_1373_) == 1)
{
lean_object* v_val_1374_; 
lean_dec(v_declName_1353_);
v_val_1374_ = lean_ctor_get(v___x_1373_, 0);
lean_inc(v_val_1374_);
lean_dec_ref_known(v___x_1373_, 1);
v_declName_1353_ = v_val_1374_;
goto _start;
}
else
{
lean_object* v___x_1377_; lean_object* v_toEnvExtension_1378_; lean_object* v_asyncMode_1379_; lean_object* v___x_1380_; 
lean_dec(v___x_1373_);
v___x_1377_ = l_Lean_docStringExt;
v_toEnvExtension_1378_ = lean_ctor_get(v___x_1377_, 0);
v_asyncMode_1379_ = lean_ctor_get(v_toEnvExtension_1378_, 2);
lean_inc(v_declName_1353_);
v___x_1380_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1377_, v_env_1352_, v_declName_1353_, v_asyncMode_1379_, v___x_1372_);
if (!lean_is_scalar(v___x_1380_))
{
lean_object* v_val_1394_; 
lean_dec(v_declName_1353_);
v_val_1394_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_val_1394_);
lean_dec_ref_known(v___x_1380_, 1);
v_md_1357_ = v_val_1394_;
goto v___jp_1356_;
}
else
{
lean_object* v___x_1381_; lean_object* v_toEnvExtension_1382_; lean_object* v_asyncMode_1383_; lean_object* v___x_1384_; 
v___x_1381_ = l_Lean_versoDocStringExt;
v_toEnvExtension_1382_ = lean_ctor_get(v___x_1381_, 0);
v_asyncMode_1383_ = lean_ctor_get(v_toEnvExtension_1382_, 2);
lean_inc(v_declName_1353_);
v___x_1384_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1381_, v_env_1352_, v_declName_1353_, v_asyncMode_1383_, v___x_1372_);
if (!lean_is_scalar(v___x_1384_))
{
lean_object* v_val_1393_; 
lean_dec(v_declName_1353_);
v_val_1393_ = lean_ctor_get(v___x_1384_, 0);
lean_inc(v_val_1393_);
lean_dec_ref_known(v___x_1384_, 1);
v_v_1362_ = v_val_1393_;
goto v___jp_1361_;
}
else
{
if (v_includeBuiltin_1354_ == 0)
{
lean_dec(v_declName_1353_);
goto v___jp_1366_;
}
else
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1385_ = l___private_Lean_DocString_Extension_0__Lean_builtinDocStrings;
v___x_1386_ = lean_st_ref_get(v___x_1385_);
v___x_1387_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1386_, v_declName_1353_);
lean_dec(v___x_1386_);
if (lean_obj_tag(v___x_1387_) == 1)
{
lean_object* v_val_1388_; 
lean_dec(v_declName_1353_);
v_val_1388_ = lean_ctor_get(v___x_1387_, 0);
lean_inc(v_val_1388_);
lean_dec_ref_known(v___x_1387_, 1);
v_md_1357_ = v_val_1388_;
goto v___jp_1356_;
}
else
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
lean_dec(v___x_1387_);
v___x_1389_ = l___private_Lean_DocString_Extension_0__Lean_builtinVersoDocStrings;
v___x_1390_ = lean_st_ref_get(v___x_1389_);
v___x_1391_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1390_, v_declName_1353_);
lean_dec(v_declName_1353_);
lean_dec(v___x_1390_);
if (lean_obj_tag(v___x_1391_) == 1)
{
lean_object* v_val_1392_; 
v_val_1392_ = lean_ctor_get(v___x_1391_, 0);
lean_inc(v_val_1392_);
lean_dec_ref_known(v___x_1391_, 1);
v_v_1362_ = v_val_1392_;
goto v___jp_1361_;
}
else
{
lean_dec(v___x_1391_);
goto v___jp_1366_;
}
}
}
}
}
}
v___jp_1356_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; uint8_t v_tag_1360_; 
v___x_1358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1358_, 0, v_md_1357_);
v___x_1359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1358_);
v_tag_1360_ = 0;
struct lean_results_1 _res = {v___x_1359_, v_tag_1360_};
return _res;
}
v___jp_1361_:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; uint8_t v_tag_1365_; 
v___x_1363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1363_, 0, v_v_1362_);
v___x_1364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
v_tag_1365_ = 0;
struct lean_results_1 _res = {v___x_1364_, v_tag_1365_};
return _res;
}
v___jp_1366_:
{
lean_object* v___x_1367_; uint8_t v_tag_1368_; 
v___x_1367_ = lean_box(0);
v_tag_1368_ = 0;
struct lean_results_1 _res = {v___x_1367_, v_tag_1368_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findInternalDocString_x3f___boxed(lean_object* v_env_1395_, lean_object* v_declName_1396_, lean_object* v_includeBuiltin_1397_, lean_object* v_a_1398_){
_start:
{
uint8_t v_includeBuiltin_boxed_1399_; lean_object* v_res_1400_; 
v_includeBuiltin_boxed_1399_ = lean_unbox(v_includeBuiltin_1397_);
{
struct lean_results_1 _res = l_Lean_findInternalDocString_x3f(v_env_1395_, v_declName_1396_, v_includeBuiltin_boxed_1399_);
v_res_1400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1400_, 0, _res.v0);
}
lean_dec_ref(v_env_1395_);
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__0(lean_object* v_declName_1401_, lean_object* v_target_1402_, lean_object* v_x_1403_){
_start:
{
lean_object* v___x_1404_; uint8_t v___x_1405_; lean_object* v___x_1406_; 
v___x_1404_ = l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt;
v___x_1405_ = 0;
v___x_1406_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_1404_, v_x_1403_, v_declName_1401_, v_target_1402_, v___x_1405_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__1(lean_object* v_declName_1407_, lean_object* v_val_1408_, lean_object* v_x_1409_){
_start:
{
lean_object* v___x_1410_; uint8_t v___x_1411_; lean_object* v___x_1412_; 
v___x_1410_ = l_Lean_docStringExt;
v___x_1411_ = 0;
v___x_1412_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_1410_, v_x_1409_, v_declName_1407_, v_val_1408_, v___x_1411_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__2(lean_object* v_declName_1413_, lean_object* v_val_1414_, lean_object* v_x_1415_){
_start:
{
lean_object* v___x_1416_; uint8_t v___x_1417_; lean_object* v___x_1418_; 
v___x_1416_ = l_Lean_versoDocStringExt;
v___x_1417_ = 0;
v___x_1418_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_1416_, v_x_1415_, v_declName_1413_, v_val_1414_, v___x_1417_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__3(lean_object* v_modifyEnv_1419_, lean_object* v___f_1420_, lean_object* v_declName_1421_, lean_object* v_____do__lift_1422_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1422_))
{
lean_object* v_val_1424_; 
lean_dec_ref(v___f_1420_);
v_val_1424_ = lean_ctor_get(v_____do__lift_1422_, 0);
lean_inc(v_val_1424_);
lean_dec_ref_known(v_____do__lift_1422_, 1);
if (lean_obj_tag(v_val_1424_) == 0)
{
lean_object* v_val_1425_; lean_object* v___f_1426_; lean_object* v___x_1427_; 
v_val_1425_ = lean_ctor_get(v_val_1424_, 0);
lean_inc(v_val_1425_);
lean_dec_ref_known(v_val_1424_, 1);
v___f_1426_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1426_, 0, v_declName_1421_);
lean_closure_set(v___f_1426_, 1, v_val_1425_);
v___x_1427_ = lean_apply_1(v_modifyEnv_1419_, v___f_1426_);
return v___x_1427_;
}
else
{
lean_object* v_val_1428_; lean_object* v___f_1429_; lean_object* v___x_1430_; 
v_val_1428_ = lean_ctor_get(v_val_1424_, 0);
lean_inc(v_val_1428_);
lean_dec_ref_known(v_val_1424_, 1);
v___f_1429_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1429_, 0, v_declName_1421_);
lean_closure_set(v___f_1429_, 1, v_val_1428_);
v___x_1430_ = lean_apply_1(v_modifyEnv_1419_, v___f_1429_);
return v___x_1430_;
}
}
else
{
lean_object* v___x_1423_; 
lean_dec(v_declName_1421_);
v___x_1423_ = lean_apply_1(v_modifyEnv_1419_, v___f_1420_);
return v___x_1423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__4(lean_object* v_declName_1431_, lean_object* v_target_1432_, uint8_t v___y_1433_, lean_object* v_x_1434_){
_start:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1435_ = l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt;
v___x_1436_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_1435_, v_x_1434_, v_declName_1431_, v_target_1432_, v___y_1433_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__4___boxed(lean_object* v_declName_1437_, lean_object* v_target_1438_, lean_object* v___y_1439_, lean_object* v_x_1440_){
_start:
{
uint8_t v___y_620__boxed_1441_; lean_object* v_res_1442_; 
v___y_620__boxed_1441_ = lean_unbox(v___y_1439_);
v_res_1442_ = l_Lean_addInheritedDocString___redArg___lam__4(v_declName_1437_, v_target_1438_, v___y_620__boxed_1441_, v_x_1440_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__5(lean_object* v_target_1443_, uint8_t v___x_1444_, lean_object* v_inst_1445_, lean_object* v_toBind_1446_, lean_object* v___f_1447_, lean_object* v_____do__lift_1448_){
_start:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1449_ = lean_box(v___x_1444_);
v___x_1450_ = lean_alloc_closure((void*)(l_Lean_findInternalDocString_x3f___boxed), 4, 3);
lean_closure_set(v___x_1450_, 0, v_____do__lift_1448_);
lean_closure_set(v___x_1450_, 1, v_target_1443_);
lean_closure_set(v___x_1450_, 2, v___x_1449_);
v___x_1451_ = lean_apply_2(v_inst_1445_, lean_box(0), v___x_1450_);
v___x_1452_ = lean_apply_4(v_toBind_1446_, lean_box(0), lean_box(0), v___x_1451_, v___f_1447_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__5___boxed(lean_object* v_target_1453_, lean_object* v___x_1454_, lean_object* v_inst_1455_, lean_object* v_toBind_1456_, lean_object* v___f_1457_, lean_object* v_____do__lift_1458_){
_start:
{
uint8_t v___x_630__boxed_1459_; lean_object* v_res_1460_; 
v___x_630__boxed_1459_ = lean_unbox(v___x_1454_);
v_res_1460_ = l_Lean_addInheritedDocString___redArg___lam__5(v_target_1453_, v___x_630__boxed_1459_, v_inst_1455_, v_toBind_1456_, v___f_1457_, v_____do__lift_1458_);
return v_res_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__6(lean_object* v_declName_1461_, lean_object* v_target_1462_, lean_object* v_modifyEnv_1463_, lean_object* v_inst_1464_, lean_object* v_toBind_1465_, lean_object* v___f_1466_, lean_object* v_getEnv_1467_, lean_object* v_____r_1468_){
_start:
{
uint8_t v___y_1470_; uint8_t v___x_1474_; 
v___x_1474_ = l_Lean_isPrivateName(v_declName_1461_);
if (v___x_1474_ == 0)
{
uint8_t v___x_1475_; 
v___x_1475_ = l_Lean_isPrivateName(v_target_1462_);
if (v___x_1475_ == 0)
{
lean_dec(v_getEnv_1467_);
lean_dec(v___f_1466_);
lean_dec(v_toBind_1465_);
lean_dec(v_inst_1464_);
v___y_1470_ = v___x_1475_;
goto v___jp_1469_;
}
else
{
lean_object* v___x_1476_; lean_object* v___f_1477_; lean_object* v___x_1478_; 
lean_dec(v_modifyEnv_1463_);
lean_dec(v_declName_1461_);
v___x_1476_ = lean_box(v___x_1475_);
lean_inc(v_toBind_1465_);
v___f_1477_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__5___boxed), 6, 5);
lean_closure_set(v___f_1477_, 0, v_target_1462_);
lean_closure_set(v___f_1477_, 1, v___x_1476_);
lean_closure_set(v___f_1477_, 2, v_inst_1464_);
lean_closure_set(v___f_1477_, 3, v_toBind_1465_);
lean_closure_set(v___f_1477_, 4, v___f_1466_);
v___x_1478_ = lean_apply_4(v_toBind_1465_, lean_box(0), lean_box(0), v_getEnv_1467_, v___f_1477_);
return v___x_1478_;
}
}
else
{
uint8_t v___x_1479_; 
lean_dec(v_getEnv_1467_);
lean_dec(v___f_1466_);
lean_dec(v_toBind_1465_);
lean_dec(v_inst_1464_);
v___x_1479_ = 0;
v___y_1470_ = v___x_1479_;
goto v___jp_1469_;
}
v___jp_1469_:
{
lean_object* v___x_1471_; lean_object* v___f_1472_; lean_object* v___x_1473_; 
v___x_1471_ = lean_box(v___y_1470_);
v___f_1472_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_1472_, 0, v_declName_1461_);
lean_closure_set(v___f_1472_, 1, v_target_1462_);
lean_closure_set(v___f_1472_, 2, v___x_1471_);
v___x_1473_ = lean_apply_1(v_modifyEnv_1463_, v___f_1472_);
return v___x_1473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__7(lean_object* v___f_1480_, lean_object* v_____r_1481_){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = lean_apply_1(v___f_1480_, v_____r_1481_);
return v___x_1482_;
}
}
static lean_object* _init_l_Lean_addInheritedDocString___redArg___lam__8___closed__1(void){
_start:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; 
v___x_1484_ = ((lean_object*)(l_Lean_addInheritedDocString___redArg___lam__8___closed__0));
v___x_1485_ = l_Lean_stringToMessageData(v___x_1484_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__8(lean_object* v_target_1486_, lean_object* v_declName_1487_, lean_object* v___x_1488_, lean_object* v___f_1489_, lean_object* v_inst_1490_, lean_object* v_inst_1491_, lean_object* v_toBind_1492_, lean_object* v___f_1493_, lean_object* v_____do__lift_1494_){
_start:
{
lean_object* v___x_1495_; lean_object* v_toEnvExtension_1496_; lean_object* v_asyncMode_1497_; uint8_t v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; uint8_t v___x_1501_; 
v___x_1495_ = l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt;
v_toEnvExtension_1496_ = lean_ctor_get(v___x_1495_, 0);
v_asyncMode_1497_ = lean_ctor_get(v_toEnvExtension_1496_, 2);
v___x_1498_ = 1;
v___x_1499_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1495_, v_____do__lift_1494_, v_target_1486_, v_asyncMode_1497_, v___x_1498_);
v___x_1500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1500_, 0, v_declName_1487_);
v___x_1501_ = l_instBEqOption_beq___redArg(v___x_1488_, v___x_1499_, v___x_1500_);
if (v___x_1501_ == 0)
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
lean_dec(v___f_1493_);
lean_dec(v_toBind_1492_);
lean_dec_ref(v_inst_1491_);
lean_dec_ref(v_inst_1490_);
v___x_1502_ = lean_box(0);
v___x_1503_ = lean_apply_1(v___f_1489_, v___x_1502_);
return v___x_1503_;
}
else
{
lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; 
lean_dec(v___f_1489_);
v___x_1504_ = lean_obj_once(&l_Lean_addInheritedDocString___redArg___lam__8___closed__1, &l_Lean_addInheritedDocString___redArg___lam__8___closed__1_once, _init_l_Lean_addInheritedDocString___redArg___lam__8___closed__1);
v___x_1505_ = l_Lean_throwError___redArg(v_inst_1490_, v_inst_1491_, v___x_1504_);
v___x_1506_ = lean_apply_4(v_toBind_1492_, lean_box(0), lean_box(0), v___x_1505_, v___f_1493_);
return v___x_1506_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__8___boxed(lean_object* v_target_1507_, lean_object* v_declName_1508_, lean_object* v___x_1509_, lean_object* v___f_1510_, lean_object* v_inst_1511_, lean_object* v_inst_1512_, lean_object* v_toBind_1513_, lean_object* v___f_1514_, lean_object* v_____do__lift_1515_){
_start:
{
lean_object* v_res_1516_; 
v_res_1516_ = l_Lean_addInheritedDocString___redArg___lam__8(v_target_1507_, v_declName_1508_, v___x_1509_, v___f_1510_, v_inst_1511_, v_inst_1512_, v_toBind_1513_, v___f_1514_, v_____do__lift_1515_);
lean_dec_ref(v_____do__lift_1515_);
return v_res_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__9(lean_object* v_toBind_1517_, lean_object* v_getEnv_1518_, lean_object* v___f_1519_, lean_object* v_____r_1520_){
_start:
{
lean_object* v___x_1521_; 
v___x_1521_ = lean_apply_4(v_toBind_1517_, lean_box(0), lean_box(0), v_getEnv_1518_, v___f_1519_);
return v___x_1521_;
}
}
static lean_object* _init_l_Lean_addInheritedDocString___redArg___lam__10___closed__1(void){
_start:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1523_ = ((lean_object*)(l_Lean_addInheritedDocString___redArg___lam__10___closed__0));
v___x_1524_ = l_Lean_stringToMessageData(v___x_1523_);
return v___x_1524_;
}
}
static lean_object* _init_l_Lean_addInheritedDocString___redArg___lam__10___closed__3(void){
_start:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; 
v___x_1526_ = ((lean_object*)(l_Lean_addInheritedDocString___redArg___lam__10___closed__2));
v___x_1527_ = l_Lean_stringToMessageData(v___x_1526_);
return v___x_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__10(lean_object* v_declName_1528_, lean_object* v_toBind_1529_, lean_object* v_getEnv_1530_, lean_object* v___f_1531_, lean_object* v_inst_1532_, lean_object* v_inst_1533_, lean_object* v___f_1534_, lean_object* v_____do__lift_1535_){
_start:
{
lean_object* v___x_1536_; lean_object* v_toEnvExtension_1537_; lean_object* v_asyncMode_1538_; uint8_t v___x_1539_; lean_object* v___x_1540_; 
v___x_1536_ = l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt;
v_toEnvExtension_1537_ = lean_ctor_get(v___x_1536_, 0);
v_asyncMode_1538_ = lean_ctor_get(v_toEnvExtension_1537_, 2);
v___x_1539_ = 1;
lean_inc(v_declName_1528_);
v___x_1540_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1536_, v_____do__lift_1535_, v_declName_1528_, v_asyncMode_1538_, v___x_1539_);
if (!lean_is_scalar(v___x_1540_))
{
lean_object* v___x_1542_; uint8_t v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
lean_dec_ref_known(v___x_1540_, 1);
lean_dec(v___f_1531_);
lean_dec(v_getEnv_1530_);
v___x_1542_ = lean_obj_once(&l_Lean_addInheritedDocString___redArg___lam__10___closed__1, &l_Lean_addInheritedDocString___redArg___lam__10___closed__1_once, _init_l_Lean_addInheritedDocString___redArg___lam__10___closed__1);
v___x_1543_ = 0;
v___x_1544_ = l_Lean_MessageData_ofConstName(v_declName_1528_, v___x_1543_);
v___x_1545_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1542_);
lean_ctor_set(v___x_1545_, 1, v___x_1544_);
v___x_1546_ = lean_obj_once(&l_Lean_addInheritedDocString___redArg___lam__10___closed__3, &l_Lean_addInheritedDocString___redArg___lam__10___closed__3_once, _init_l_Lean_addInheritedDocString___redArg___lam__10___closed__3);
v___x_1547_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1545_);
lean_ctor_set(v___x_1547_, 1, v___x_1546_);
v___x_1548_ = l_Lean_throwError___redArg(v_inst_1532_, v_inst_1533_, v___x_1547_);
v___x_1549_ = lean_apply_4(v_toBind_1529_, lean_box(0), lean_box(0), v___x_1548_, v___f_1534_);
return v___x_1549_;
}
else
{
lean_object* v___x_1541_; 
lean_dec(v___f_1534_);
lean_dec_ref(v_inst_1533_);
lean_dec_ref(v_inst_1532_);
lean_dec(v_declName_1528_);
v___x_1541_ = lean_apply_4(v_toBind_1529_, lean_box(0), lean_box(0), v_getEnv_1530_, v___f_1531_);
return v___x_1541_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__10___boxed(lean_object* v_declName_1550_, lean_object* v_toBind_1551_, lean_object* v_getEnv_1552_, lean_object* v___f_1553_, lean_object* v_inst_1554_, lean_object* v_inst_1555_, lean_object* v___f_1556_, lean_object* v_____do__lift_1557_){
_start:
{
lean_object* v_res_1558_; 
v_res_1558_ = l_Lean_addInheritedDocString___redArg___lam__10(v_declName_1550_, v_toBind_1551_, v_getEnv_1552_, v___f_1553_, v_inst_1554_, v_inst_1555_, v___f_1556_, v_____do__lift_1557_);
lean_dec_ref(v_____do__lift_1557_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__12(lean_object* v_declName_1559_, lean_object* v_toBind_1560_, lean_object* v_getEnv_1561_, lean_object* v___f_1562_, lean_object* v_inst_1563_, lean_object* v_inst_1564_, lean_object* v___f_1565_, lean_object* v_____do__lift_1566_){
_start:
{
lean_object* v___x_1567_; 
v___x_1567_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_1566_, v_declName_1559_);
if (!lean_is_scalar(v___x_1567_))
{
uint8_t v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; 
lean_dec_ref_known(v___x_1567_, 1);
lean_dec(v___f_1562_);
lean_dec(v_getEnv_1561_);
v___x_1569_ = 0;
v___x_1570_ = lean_obj_once(&l_Lean_addInheritedDocString___redArg___lam__10___closed__1, &l_Lean_addInheritedDocString___redArg___lam__10___closed__1_once, _init_l_Lean_addInheritedDocString___redArg___lam__10___closed__1);
v___x_1571_ = l_Lean_MessageData_ofConstName(v_declName_1559_, v___x_1569_);
v___x_1572_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1570_);
lean_ctor_set(v___x_1572_, 1, v___x_1571_);
v___x_1573_ = lean_obj_once(&l_Lean_addDocStringCore___redArg___lam__2___closed__1, &l_Lean_addDocStringCore___redArg___lam__2___closed__1_once, _init_l_Lean_addDocStringCore___redArg___lam__2___closed__1);
v___x_1574_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1572_);
lean_ctor_set(v___x_1574_, 1, v___x_1573_);
v___x_1575_ = l_Lean_throwError___redArg(v_inst_1563_, v_inst_1564_, v___x_1574_);
v___x_1576_ = lean_apply_4(v_toBind_1560_, lean_box(0), lean_box(0), v___x_1575_, v___f_1565_);
return v___x_1576_;
}
else
{
lean_object* v___x_1568_; 
lean_dec(v___f_1565_);
lean_dec_ref(v_inst_1564_);
lean_dec_ref(v_inst_1563_);
lean_dec(v_declName_1559_);
v___x_1568_ = lean_apply_4(v_toBind_1560_, lean_box(0), lean_box(0), v_getEnv_1561_, v___f_1562_);
return v___x_1568_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg___lam__12___boxed(lean_object* v_declName_1577_, lean_object* v_toBind_1578_, lean_object* v_getEnv_1579_, lean_object* v___f_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v___f_1583_, lean_object* v_____do__lift_1584_){
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = l_Lean_addInheritedDocString___redArg___lam__12(v_declName_1577_, v_toBind_1578_, v_getEnv_1579_, v___f_1580_, v_inst_1581_, v_inst_1582_, v___f_1583_, v_____do__lift_1584_);
lean_dec_ref(v_____do__lift_1584_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString___redArg(lean_object* v_inst_1587_, lean_object* v_inst_1588_, lean_object* v_inst_1589_, lean_object* v_inst_1590_, lean_object* v_declName_1591_, lean_object* v_target_1592_){
_start:
{
lean_object* v_toBind_1593_; lean_object* v_getEnv_1594_; lean_object* v_modifyEnv_1595_; lean_object* v___f_1596_; lean_object* v___f_1597_; lean_object* v___x_1598_; lean_object* v___f_1599_; lean_object* v___f_1600_; lean_object* v___f_1601_; lean_object* v___f_1602_; lean_object* v___f_1603_; lean_object* v___f_1604_; lean_object* v___f_1605_; lean_object* v___x_1606_; 
v_toBind_1593_ = lean_ctor_get(v_inst_1587_, 1);
lean_inc_n(v_toBind_1593_, 7);
v_getEnv_1594_ = lean_ctor_get(v_inst_1589_, 0);
lean_inc_n(v_getEnv_1594_, 6);
v_modifyEnv_1595_ = lean_ctor_get(v_inst_1589_, 1);
lean_inc_n(v_modifyEnv_1595_, 2);
lean_dec_ref(v_inst_1589_);
lean_inc_n(v_target_1592_, 2);
lean_inc_n(v_declName_1591_, 5);
v___f_1596_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1596_, 0, v_declName_1591_);
lean_closure_set(v___f_1596_, 1, v_target_1592_);
v___f_1597_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__3), 4, 3);
lean_closure_set(v___f_1597_, 0, v_modifyEnv_1595_);
lean_closure_set(v___f_1597_, 1, v___f_1596_);
lean_closure_set(v___f_1597_, 2, v_declName_1591_);
v___x_1598_ = ((lean_object*)(l_Lean_addInheritedDocString___redArg___closed__0));
v___f_1599_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__6), 8, 7);
lean_closure_set(v___f_1599_, 0, v_declName_1591_);
lean_closure_set(v___f_1599_, 1, v_target_1592_);
lean_closure_set(v___f_1599_, 2, v_modifyEnv_1595_);
lean_closure_set(v___f_1599_, 3, v_inst_1590_);
lean_closure_set(v___f_1599_, 4, v_toBind_1593_);
lean_closure_set(v___f_1599_, 5, v___f_1597_);
lean_closure_set(v___f_1599_, 6, v_getEnv_1594_);
lean_inc_ref(v___f_1599_);
v___f_1600_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__7), 2, 1);
lean_closure_set(v___f_1600_, 0, v___f_1599_);
lean_inc_ref_n(v_inst_1588_, 2);
lean_inc_ref_n(v_inst_1587_, 2);
v___f_1601_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__8___boxed), 9, 8);
lean_closure_set(v___f_1601_, 0, v_target_1592_);
lean_closure_set(v___f_1601_, 1, v_declName_1591_);
lean_closure_set(v___f_1601_, 2, v___x_1598_);
lean_closure_set(v___f_1601_, 3, v___f_1599_);
lean_closure_set(v___f_1601_, 4, v_inst_1587_);
lean_closure_set(v___f_1601_, 5, v_inst_1588_);
lean_closure_set(v___f_1601_, 6, v_toBind_1593_);
lean_closure_set(v___f_1601_, 7, v___f_1600_);
lean_inc_ref(v___f_1601_);
v___f_1602_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__9), 4, 3);
lean_closure_set(v___f_1602_, 0, v_toBind_1593_);
lean_closure_set(v___f_1602_, 1, v_getEnv_1594_);
lean_closure_set(v___f_1602_, 2, v___f_1601_);
v___f_1603_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__10___boxed), 8, 7);
lean_closure_set(v___f_1603_, 0, v_declName_1591_);
lean_closure_set(v___f_1603_, 1, v_toBind_1593_);
lean_closure_set(v___f_1603_, 2, v_getEnv_1594_);
lean_closure_set(v___f_1603_, 3, v___f_1601_);
lean_closure_set(v___f_1603_, 4, v_inst_1587_);
lean_closure_set(v___f_1603_, 5, v_inst_1588_);
lean_closure_set(v___f_1603_, 6, v___f_1602_);
lean_inc_ref(v___f_1603_);
v___f_1604_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__9), 4, 3);
lean_closure_set(v___f_1604_, 0, v_toBind_1593_);
lean_closure_set(v___f_1604_, 1, v_getEnv_1594_);
lean_closure_set(v___f_1604_, 2, v___f_1603_);
v___f_1605_ = lean_alloc_closure((void*)(l_Lean_addInheritedDocString___redArg___lam__12___boxed), 8, 7);
lean_closure_set(v___f_1605_, 0, v_declName_1591_);
lean_closure_set(v___f_1605_, 1, v_toBind_1593_);
lean_closure_set(v___f_1605_, 2, v_getEnv_1594_);
lean_closure_set(v___f_1605_, 3, v___f_1603_);
lean_closure_set(v___f_1605_, 4, v_inst_1587_);
lean_closure_set(v___f_1605_, 5, v_inst_1588_);
lean_closure_set(v___f_1605_, 6, v___f_1604_);
v___x_1606_ = lean_apply_4(v_toBind_1593_, lean_box(0), lean_box(0), v_getEnv_1594_, v___f_1605_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_addInheritedDocString(lean_object* v_m_1607_, lean_object* v_inst_1608_, lean_object* v_inst_1609_, lean_object* v_inst_1610_, lean_object* v_inst_1611_, lean_object* v_declName_1612_, lean_object* v_target_1613_){
_start:
{
lean_object* v___x_1614_; 
v___x_1614_ = l_Lean_addInheritedDocString___redArg(v_inst_1608_, v_inst_1609_, v_inst_1610_, v_inst_1611_, v_declName_1612_, v_target_1613_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(lean_object* v_es_1615_){
_start:
{
lean_object* v___x_1616_; 
v___x_1616_ = lean_array_mk(v_es_1615_);
return v___x_1616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(lean_object* v_x_1619_, lean_object* v_x_1620_, lean_object* v_es_1621_){
_start:
{
lean_object* v_ents_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
v_ents_1622_ = lean_array_mk(v_es_1621_);
v___x_1623_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_));
lean_inc_ref(v_ents_1622_);
v___x_1624_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1624_, 0, v___x_1623_);
lean_ctor_set(v___x_1624_, 1, v_ents_1622_);
lean_ctor_set(v___x_1624_, 2, v_ents_1622_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed(lean_object* v_x_1625_, lean_object* v_x_1626_, lean_object* v_es_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(v_x_1625_, v_x_1626_, v_es_1627_);
lean_dec_ref(v_x_1626_);
lean_dec_ref(v_x_1625_);
return v_res_1628_;
}
}
static lean_object* _init_l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1629_ = lean_unsigned_to_nat(32u);
v___x_1630_ = lean_mk_empty_array_with_capacity(v___x_1629_);
v___x_1631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(lean_object* v___x_1632_, lean_object* v_x_1633_){
_start:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; size_t v___x_1637_; lean_object* v___x_1638_; 
v___x_1634_ = lean_unsigned_to_nat(32u);
v___x_1635_ = lean_mk_empty_array_with_capacity(v___x_1634_);
v___x_1636_ = lean_obj_once(&l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_, &l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2__once, _init_l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_);
v___x_1637_ = ((size_t)5ULL);
lean_inc(v___x_1632_);
v___x_1638_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1638_, 0, v___x_1636_);
lean_ctor_set(v___x_1638_, 1, v___x_1635_);
lean_ctor_set(v___x_1638_, 2, v___x_1632_);
lean_ctor_set(v___x_1638_, 3, v___x_1632_);
lean_ctor_set_usize(v___x_1638_, 4, v___x_1637_);
return v___x_1638_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed(lean_object* v___x_1639_, lean_object* v_x_1640_){
_start:
{
lean_object* v_res_1641_; 
v_res_1641_ = l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(v___x_1639_, v_x_1640_);
lean_dec_ref(v_x_1640_);
return v_res_1641_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1663_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed(lean_object* v_a_1666_){
_start:
{
lean_object* v_res_1667_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2_();
v_res_1667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1667_, 0, _res.v0);
}
return v_res_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMainModuleDoc___lam__0(lean_object* v_addEntryFn_1668_, lean_object* v_doc_1669_, lean_object* v_s_1670_){
_start:
{
lean_object* v_importedEntries_1671_; lean_object* v_state_1672_; lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1680_; 
v_importedEntries_1671_ = lean_ctor_get(v_s_1670_, 0);
v_state_1672_ = lean_ctor_get(v_s_1670_, 1);
v_isSharedCheck_1680_ = !lean_is_exclusive(v_s_1670_);
if (v_isSharedCheck_1680_ == 0)
{
v___x_1674_ = v_s_1670_;
v_isShared_1675_ = v_isSharedCheck_1680_;
goto v_resetjp_1673_;
}
else
{
lean_inc(v_state_1672_);
lean_inc(v_importedEntries_1671_);
lean_dec(v_s_1670_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1680_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
lean_object* v_state_1676_; lean_object* v___x_1678_; 
v_state_1676_ = lean_apply_2(v_addEntryFn_1668_, v_state_1672_, v_doc_1669_);
if (v_isShared_1675_ == 0)
{
lean_ctor_set(v___x_1674_, 1, v_state_1676_);
v___x_1678_ = v___x_1674_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v_importedEntries_1671_);
lean_ctor_set(v_reuseFailAlloc_1679_, 1, v_state_1676_);
v___x_1678_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
return v___x_1678_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addMainModuleDoc(lean_object* v_env_1681_, lean_object* v_doc_1682_){
_start:
{
lean_object* v___x_1683_; lean_object* v_toEnvExtension_1684_; lean_object* v_addEntryFn_1685_; lean_object* v_asyncMode_1686_; uint8_t v_logWrites_1687_; lean_object* v___f_1688_; lean_object* v___x_1689_; uint8_t v___x_1690_; 
v___x_1683_ = l___private_Lean_DocString_Extension_0__Lean_moduleDocExt;
v_toEnvExtension_1684_ = lean_ctor_get(v___x_1683_, 0);
v_addEntryFn_1685_ = lean_ctor_get(v___x_1683_, 3);
v_asyncMode_1686_ = lean_ctor_get(v_toEnvExtension_1684_, 2);
v_logWrites_1687_ = lean_ctor_get_uint8(v_toEnvExtension_1684_, sizeof(void*)*6);
lean_inc(v_addEntryFn_1685_);
v___f_1688_ = lean_alloc_closure((void*)(l_Lean_addMainModuleDoc___lam__0), 3, 2);
lean_closure_set(v___f_1688_, 0, v_addEntryFn_1685_);
lean_closure_set(v___f_1688_, 1, v_doc_1682_);
v___x_1689_ = lean_box(0);
v___x_1690_ = 1;
if (v_logWrites_1687_ == 0)
{
lean_object* v___x_1691_; 
lean_inc_ref(v_toEnvExtension_1684_);
v___x_1691_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1684_, v_env_1681_, v___f_1688_, v_asyncMode_1686_, v___x_1689_, v___x_1690_);
return v___x_1691_;
}
else
{
lean_object* v___x_1692_; lean_object* v___x_1693_; 
lean_inc_ref_n(v_toEnvExtension_1684_, 2);
v___x_1692_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1684_, v_env_1681_);
lean_dec_ref(v_env_1681_);
v___x_1693_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1684_, v___x_1692_, v___f_1688_, v_asyncMode_1686_, v___x_1689_, v___x_1690_);
return v___x_1693_;
}
}
}
static lean_object* _init_l_Lean_getMainModuleDoc___closed__0(void){
_start:
{
lean_object* v___x_1694_; 
v___x_1694_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_1694_;
}
}
static lean_object* _init_l_Lean_getMainModuleDoc___closed__1(void){
_start:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = lean_obj_once(&l_Lean_getMainModuleDoc___closed__0, &l_Lean_getMainModuleDoc___closed__0_once, _init_l_Lean_getMainModuleDoc___closed__0);
v___x_1696_ = lean_thunk_pure(v___x_1695_);
return v___x_1696_;
}
}
static lean_object* _init_l_Lean_getMainModuleDoc___closed__2(void){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1697_ = lean_obj_once(&l_Lean_getMainModuleDoc___closed__1, &l_Lean_getMainModuleDoc___closed__1_once, _init_l_Lean_getMainModuleDoc___closed__1);
v___x_1698_ = lean_box(0);
v___x_1699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1699_, 0, v___x_1698_);
lean_ctor_set(v___x_1699_, 1, v___x_1697_);
return v___x_1699_;
}
}
static lean_object* _init_l_Lean_getMainModuleDoc___closed__3(void){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = lean_obj_once(&l_Lean_getMainModuleDoc___closed__2, &l_Lean_getMainModuleDoc___closed__2_once, _init_l_Lean_getMainModuleDoc___closed__2);
v___x_1701_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1700_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModuleDoc(lean_object* v_env_1702_){
_start:
{
lean_object* v___x_1703_; lean_object* v_toEnvExtension_1704_; lean_object* v_asyncMode_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v_state_1710_; lean_object* v_snd_1711_; lean_object* v___x_1712_; 
v___x_1703_ = l___private_Lean_DocString_Extension_0__Lean_moduleDocExt;
v_toEnvExtension_1704_ = lean_ctor_get(v___x_1703_, 0);
v_asyncMode_1705_ = lean_ctor_get(v_toEnvExtension_1704_, 2);
v___x_1706_ = lean_box(0);
v___x_1707_ = 0;
v___x_1708_ = lean_obj_once(&l_Lean_getMainModuleDoc___closed__3, &l_Lean_getMainModuleDoc___closed__3_once, _init_l_Lean_getMainModuleDoc___closed__3);
v___x_1709_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1708_, v_toEnvExtension_1704_, v_env_1702_, v_asyncMode_1705_, v___x_1706_, v___x_1707_);
v_state_1710_ = lean_ctor_get(v___x_1709_, 1);
lean_inc(v_state_1710_);
lean_dec(v___x_1709_);
v_snd_1711_ = lean_ctor_get(v_state_1710_, 1);
lean_inc(v_snd_1711_);
lean_dec(v_state_1710_);
v___x_1712_ = lean_thunk_get_own(v_snd_1711_);
lean_dec(v_snd_1711_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModuleDoc___boxed(lean_object* v_env_1713_){
_start:
{
lean_object* v_res_1714_; 
v_res_1714_ = l_Lean_getMainModuleDoc(v_env_1713_);
lean_dec_ref(v_env_1713_);
return v_res_1714_;
}
}
LEAN_EXPORT lean_object* l_Lean_getModuleDoc_x3f(lean_object* v_env_1715_, lean_object* v_moduleName_1716_){
_start:
{
lean_object* v___x_1717_; 
v___x_1717_ = l_Lean_Environment_getModuleIdx_x3f(v_env_1715_, v_moduleName_1716_);
if (!lean_is_scalar(v___x_1717_))
{
lean_object* v_val_1719_; lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1730_; 
v_val_1719_ = lean_ctor_get(v___x_1717_, 0);
v_isSharedCheck_1730_ = !lean_is_exclusive(v___x_1717_);
if (v_isSharedCheck_1730_ == 0)
{
v___x_1721_ = v___x_1717_;
v_isShared_1722_ = v_isSharedCheck_1730_;
goto v_resetjp_1720_;
}
else
{
lean_inc(v_val_1719_);
lean_dec(v___x_1717_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1730_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1728_; 
v___x_1723_ = lean_obj_once(&l_Lean_getMainModuleDoc___closed__2, &l_Lean_getMainModuleDoc___closed__2_once, _init_l_Lean_getMainModuleDoc___closed__2);
v___x_1724_ = l___private_Lean_DocString_Extension_0__Lean_moduleDocExt;
v___x_1725_ = 1;
v___x_1726_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1723_, v___x_1724_, v_env_1715_, v_val_1719_, v___x_1725_);
lean_dec(v_val_1719_);
if (v_isShared_1722_ == 0)
{
lean_ctor_set(v___x_1721_, 0, v___x_1726_);
v___x_1728_ = v___x_1721_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v___x_1726_);
v___x_1728_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
return v___x_1728_;
}
}
}
else
{
lean_object* v___x_1718_; 
v___x_1718_ = lean_box(0);
return v___x_1718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getModuleDoc_x3f___boxed(lean_object* v_env_1731_, lean_object* v_moduleName_1732_){
_start:
{
lean_object* v_res_1733_; 
v_res_1733_ = l_Lean_getModuleDoc_x3f(v_env_1731_, v_moduleName_1732_);
lean_dec(v_moduleName_1732_);
lean_dec_ref(v_env_1731_);
return v_res_1733_;
}
}
static lean_object* _init_l_Lean_getDocStringText___redArg___closed__1(void){
_start:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1735_ = ((lean_object*)(l_Lean_getDocStringText___redArg___closed__0));
v___x_1736_ = l_Lean_stringToMessageData(v___x_1735_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText___redArg(lean_object* v_inst_1740_, lean_object* v_inst_1741_, lean_object* v_stx_1742_){
_start:
{
lean_object* v_toApplicative_1749_; lean_object* v_toPure_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v_toApplicative_1749_ = lean_ctor_get(v_inst_1740_, 0);
v_toPure_1750_ = lean_ctor_get(v_toApplicative_1749_, 1);
v___x_1751_ = lean_unsigned_to_nat(1u);
v___x_1752_ = l_Lean_Syntax_getArg(v_stx_1742_, v___x_1751_);
if (lean_obj_tag(v___x_1752_) == 1)
{
lean_object* v_kind_1753_; 
v_kind_1753_ = lean_ctor_get(v___x_1752_, 1);
lean_inc(v_kind_1753_);
if (lean_obj_tag(v_kind_1753_) == 1)
{
lean_object* v_pre_1754_; 
v_pre_1754_ = lean_ctor_get(v_kind_1753_, 0);
lean_inc(v_pre_1754_);
if (lean_obj_tag(v_pre_1754_) == 1)
{
lean_object* v_pre_1755_; 
v_pre_1755_ = lean_ctor_get(v_pre_1754_, 0);
lean_inc(v_pre_1755_);
if (lean_obj_tag(v_pre_1755_) == 1)
{
lean_object* v_pre_1756_; 
v_pre_1756_ = lean_ctor_get(v_pre_1755_, 0);
lean_inc(v_pre_1756_);
if (lean_obj_tag(v_pre_1756_) == 1)
{
lean_object* v_pre_1757_; 
v_pre_1757_ = lean_ctor_get(v_pre_1756_, 0);
if (lean_obj_tag(v_pre_1757_) == 0)
{
lean_object* v_args_1758_; lean_object* v_str_1759_; lean_object* v_str_1760_; lean_object* v_str_1761_; lean_object* v_str_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; 
v_args_1758_ = lean_ctor_get(v___x_1752_, 2);
lean_inc_ref(v_args_1758_);
lean_dec_ref_known(v___x_1752_, 3);
v_str_1759_ = lean_ctor_get(v_kind_1753_, 1);
lean_inc_ref(v_str_1759_);
lean_dec_ref_known(v_kind_1753_, 2);
v_str_1760_ = lean_ctor_get(v_pre_1754_, 1);
lean_inc_ref(v_str_1760_);
lean_dec_ref_known(v_pre_1754_, 2);
v_str_1761_ = lean_ctor_get(v_pre_1755_, 1);
lean_inc_ref(v_str_1761_);
lean_dec_ref_known(v_pre_1755_, 2);
v_str_1762_ = lean_ctor_get(v_pre_1756_, 1);
lean_inc_ref(v_str_1762_);
lean_dec_ref_known(v_pre_1756_, 2);
v___x_1763_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__5_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4_));
v___x_1764_ = lean_string_dec_eq(v_str_1762_, v___x_1763_);
lean_dec_ref(v_str_1762_);
if (v___x_1764_ == 0)
{
lean_dec_ref(v_str_1761_);
lean_dec_ref(v_str_1760_);
lean_dec_ref(v_str_1759_);
lean_dec_ref(v_args_1758_);
goto v___jp_1743_;
}
else
{
lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1765_ = ((lean_object*)(l_Lean_getDocStringText___redArg___closed__2));
v___x_1766_ = lean_string_dec_eq(v_str_1761_, v___x_1765_);
lean_dec_ref(v_str_1761_);
if (v___x_1766_ == 0)
{
lean_dec_ref(v_str_1760_);
lean_dec_ref(v_str_1759_);
lean_dec_ref(v_args_1758_);
goto v___jp_1743_;
}
else
{
lean_object* v___x_1767_; uint8_t v___x_1768_; 
v___x_1767_ = ((lean_object*)(l_Lean_getDocStringText___redArg___closed__3));
v___x_1768_ = lean_string_dec_eq(v_str_1760_, v___x_1767_);
lean_dec_ref(v_str_1760_);
if (v___x_1768_ == 0)
{
lean_dec_ref(v_str_1759_);
lean_dec_ref(v_args_1758_);
goto v___jp_1743_;
}
else
{
lean_object* v___x_1769_; uint8_t v___x_1770_; 
v___x_1769_ = ((lean_object*)(l_Lean_getDocStringText___redArg___closed__4));
v___x_1770_ = lean_string_dec_eq(v_str_1759_, v___x_1769_);
lean_dec_ref(v_str_1759_);
if (v___x_1770_ == 0)
{
lean_dec_ref(v_args_1758_);
goto v___jp_1743_;
}
else
{
lean_object* v___x_1771_; lean_object* v___x_1772_; uint8_t v___x_1773_; 
v___x_1771_ = lean_array_get_size(v_args_1758_);
v___x_1772_ = lean_unsigned_to_nat(2u);
v___x_1773_ = lean_nat_dec_eq(v___x_1771_, v___x_1772_);
if (v___x_1773_ == 0)
{
lean_dec_ref(v_args_1758_);
goto v___jp_1743_;
}
else
{
lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1774_ = lean_unsigned_to_nat(0u);
v___x_1775_ = lean_array_fget(v_args_1758_, v___x_1774_);
lean_dec_ref(v_args_1758_);
if (lean_obj_tag(v___x_1775_) == 2)
{
lean_object* v_val_1776_; lean_object* v___x_1777_; 
lean_inc(v_toPure_1750_);
lean_dec(v_stx_1742_);
lean_dec_ref(v_inst_1741_);
lean_dec_ref(v_inst_1740_);
v_val_1776_ = lean_ctor_get(v___x_1775_, 1);
lean_inc_ref(v_val_1776_);
lean_dec_ref_known(v___x_1775_, 2);
v___x_1777_ = lean_apply_2(v_toPure_1750_, lean_box(0), v_val_1776_);
return v___x_1777_;
}
else
{
lean_dec(v___x_1775_);
goto v___jp_1743_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1756_, 2);
lean_dec_ref_known(v_pre_1755_, 2);
lean_dec_ref_known(v_pre_1754_, 2);
lean_dec_ref_known(v_kind_1753_, 2);
lean_dec_ref_known(v___x_1752_, 3);
goto v___jp_1743_;
}
}
else
{
lean_dec(v_pre_1756_);
lean_dec_ref_known(v_pre_1755_, 2);
lean_dec_ref_known(v_pre_1754_, 2);
lean_dec_ref_known(v_kind_1753_, 2);
lean_dec_ref_known(v___x_1752_, 3);
goto v___jp_1743_;
}
}
else
{
lean_dec_ref_known(v_pre_1754_, 2);
lean_dec(v_pre_1755_);
lean_dec_ref_known(v_kind_1753_, 2);
lean_dec_ref_known(v___x_1752_, 3);
goto v___jp_1743_;
}
}
else
{
lean_dec_ref_known(v_kind_1753_, 2);
lean_dec(v_pre_1754_);
lean_dec_ref_known(v___x_1752_, 3);
goto v___jp_1743_;
}
}
else
{
lean_dec(v_kind_1753_);
lean_dec_ref_known(v___x_1752_, 3);
goto v___jp_1743_;
}
}
else
{
lean_dec(v___x_1752_);
goto v___jp_1743_;
}
v___jp_1743_:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1744_ = lean_obj_once(&l_Lean_getDocStringText___redArg___closed__1, &l_Lean_getDocStringText___redArg___closed__1_once, _init_l_Lean_getDocStringText___redArg___closed__1);
lean_inc(v_stx_1742_);
v___x_1745_ = l_Lean_MessageData_ofSyntax(v_stx_1742_);
v___x_1746_ = l_Lean_indentD(v___x_1745_);
v___x_1747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1744_);
lean_ctor_set(v___x_1747_, 1, v___x_1746_);
v___x_1748_ = l_Lean_throwErrorAt___redArg(v_inst_1740_, v_inst_1741_, v_stx_1742_, v___x_1747_);
return v___x_1748_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText(lean_object* v_m_1778_, lean_object* v_inst_1779_, lean_object* v_inst_1780_, lean_object* v_stx_1781_){
_start:
{
lean_object* v___x_1782_; 
v___x_1782_ = l_Lean_getDocStringText___redArg(v_inst_1779_, v_inst_1780_, v_stx_1781_);
return v___x_1782_;
}
}
LEAN_EXPORT uint8_t l_Lean_isVersoDocComment(lean_object* v_stx_1789_){
_start:
{
lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; uint8_t v___x_1793_; 
v___x_1790_ = lean_unsigned_to_nat(1u);
v___x_1791_ = l_Lean_Syntax_getArg(v_stx_1789_, v___x_1790_);
v___x_1792_ = ((lean_object*)(l_Lean_isVersoDocComment___closed__1));
v___x_1793_ = l_Lean_Syntax_isOfKind(v___x_1791_, v___x_1792_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_Lean_isVersoDocComment___boxed(lean_object* v_stx_1794_){
_start:
{
uint8_t v_res_1795_; lean_object* v_r_1796_; 
v_res_1795_ = l_Lean_isVersoDocComment(v_stx_1794_);
lean_dec(v_stx_1794_);
v_r_1796_ = lean_box(v_res_1795_);
return v_r_1796_;
}
}
static lean_object* _init_l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__1(void){
_start:
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1799_ = l_Lean_instInhabitedDeclarationRange_default;
v___x_1800_ = ((lean_object*)(l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__0));
v___x_1801_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1800_);
lean_ctor_set(v___x_1801_, 1, v___x_1800_);
lean_ctor_set(v___x_1801_, 2, v___x_1799_);
return v___x_1801_;
}
}
static lean_object* _init_l_Lean_VersoModuleDocs_instInhabitedSnippet_default(void){
_start:
{
lean_object* v___x_1802_; 
v___x_1802_ = lean_obj_once(&l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__1, &l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__1_once, _init_l_Lean_VersoModuleDocs_instInhabitedSnippet_default___closed__1);
return v___x_1802_;
}
}
static lean_object* _init_l_Lean_VersoModuleDocs_instInhabitedSnippet(void){
_start:
{
lean_object* v___x_1803_; 
v___x_1803_ = l_Lean_VersoModuleDocs_instInhabitedSnippet_default;
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__2(lean_object* v_a_1804_){
_start:
{
lean_object* v___x_1805_; 
v___x_1805_ = lean_nat_to_int(v_a_1804_);
return v___x_1805_;
}
}
static lean_object* _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1812_; lean_object* v___x_1813_; 
v___x_1812_ = lean_unsigned_to_nat(2u);
v___x_1813_ = lean_nat_to_int(v___x_1812_);
return v___x_1813_;
}
}
static lean_object* _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4(void){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1814_ = lean_unsigned_to_nat(1u);
v___x_1815_ = lean_nat_to_int(v___x_1814_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5_spec__10_spec__18(lean_object* v_x_1828_, lean_object* v_x_1829_, lean_object* v_x_1830_){
_start:
{
if (!lean_is_scalar(v_x_1830_))
{
lean_object* v_head_1831_; lean_object* v_tail_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1843_; 
v_head_1831_ = lean_ctor_get(v_x_1830_, 0);
v_tail_1832_ = lean_ctor_get(v_x_1830_, 1);
v_isSharedCheck_1843_ = !lean_is_exclusive(v_x_1830_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1834_ = v_x_1830_;
v_isShared_1835_ = v_isSharedCheck_1843_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_tail_1832_);
lean_inc(v_head_1831_);
lean_dec(v_x_1830_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1843_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v___x_1837_; 
lean_inc(v_x_1828_);
if (v_isShared_1835_ == 0)
{
lean_ctor_set_tag(v___x_1834_, 5);
lean_ctor_set(v___x_1834_, 1, v_x_1828_);
lean_ctor_set(v___x_1834_, 0, v_x_1829_);
v___x_1837_ = v___x_1834_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_x_1829_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v_x_1828_);
v___x_1837_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; 
v___x_1838_ = lean_unsigned_to_nat(0u);
v___x_1839_ = l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4(v_head_1831_, v___x_1838_);
v___x_1840_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1837_);
lean_ctor_set(v___x_1840_, 1, v___x_1839_);
v_x_1829_ = v___x_1840_;
v_x_1830_ = v_tail_1832_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1828_);
return v_x_1829_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5_spec__10(lean_object* v_x_1844_, lean_object* v_x_1845_, lean_object* v_x_1846_){
_start:
{
if (!lean_is_scalar(v_x_1846_))
{
lean_object* v_head_1847_; lean_object* v_tail_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1859_; 
v_head_1847_ = lean_ctor_get(v_x_1846_, 0);
v_tail_1848_ = lean_ctor_get(v_x_1846_, 1);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_x_1846_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1850_ = v_x_1846_;
v_isShared_1851_ = v_isSharedCheck_1859_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_tail_1848_);
lean_inc(v_head_1847_);
lean_dec(v_x_1846_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1859_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1853_; 
lean_inc(v_x_1844_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set_tag(v___x_1850_, 5);
lean_ctor_set(v___x_1850_, 1, v_x_1844_);
lean_ctor_set(v___x_1850_, 0, v_x_1845_);
v___x_1853_ = v___x_1850_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v_x_1845_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v_x_1844_);
v___x_1853_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1854_ = lean_unsigned_to_nat(0u);
v___x_1855_ = l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4(v_head_1847_, v___x_1854_);
v___x_1856_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1853_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
v___x_1857_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5_spec__10_spec__18(v_x_1844_, v___x_1856_, v_tail_1848_);
return v___x_1857_;
}
}
}
else
{
lean_dec(v_x_1844_);
return v_x_1845_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5(lean_object* v_x_1860_, lean_object* v_x_1861_){
_start:
{
if (!lean_is_scalar(v_x_1860_))
{
lean_object* v_tail_1863_; 
v_tail_1863_ = lean_ctor_get(v_x_1860_, 1);
if (!lean_is_scalar(v_tail_1863_))
{
lean_object* v_head_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
lean_inc_ref(v_tail_1863_);
v_head_1866_ = lean_ctor_get(v_x_1860_, 0);
lean_inc(v_head_1866_);
lean_dec_ref_known(v_x_1860_, 2);
v___x_1867_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5___lam__0(v_head_1866_);
v___x_1868_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5_spec__10(v_x_1861_, v___x_1867_, v_tail_1863_);
return v___x_1868_;
}
else
{
lean_object* v_head_1864_; lean_object* v___x_1865_; 
lean_dec(v_x_1861_);
v_head_1864_ = lean_ctor_get(v_x_1860_, 0);
lean_inc(v_head_1864_);
lean_dec_ref_known(v_x_1860_, 2);
v___x_1865_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5___lam__0(v_head_1864_);
return v___x_1865_;
}
}
else
{
lean_object* v___x_1862_; 
lean_dec(v_x_1861_);
v___x_1862_ = lean_box(0);
return v___x_1862_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__5(void){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1870_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__0));
v___x_1871_ = lean_string_length(v___x_1870_);
return v___x_1871_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6(void){
_start:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__5, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__5_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__5);
v___x_1873_ = lean_nat_to_int(v___x_1872_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8(lean_object* v_xs_1882_){
_start:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; uint8_t v___x_1885_; 
v___x_1883_ = lean_array_get_size(v_xs_1882_);
v___x_1884_ = lean_unsigned_to_nat(0u);
v___x_1885_ = lean_nat_dec_eq(v___x_1883_, v___x_1884_);
if (v___x_1885_ == 0)
{
lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v___x_1886_ = lean_array_to_list(v_xs_1882_);
v___x_1887_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_1888_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5(v___x_1886_, v___x_1887_);
v___x_1889_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6);
v___x_1890_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7));
v___x_1891_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1891_, 0, v___x_1890_);
lean_ctor_set(v___x_1891_, 1, v___x_1888_);
v___x_1892_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8));
v___x_1893_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1891_);
lean_ctor_set(v___x_1893_, 1, v___x_1892_);
v___x_1894_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1889_);
lean_ctor_set(v___x_1894_, 1, v___x_1893_);
v___x_1895_ = l_Std_Format_fill(v___x_1894_);
return v___x_1895_;
}
else
{
lean_object* v___x_1896_; 
lean_dec_ref(v_xs_1882_);
v___x_1896_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10));
return v___x_1896_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4(lean_object* v_x_1951_, lean_object* v_prec_1952_){
_start:
{
switch(lean_ptr_tag(v_x_1951_))
{
case 0:
{
lean_object* v_string_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1973_; 
v_string_1953_ = lean_ctor_get(v_x_1951_, 0);
v_isSharedCheck_1973_ = !lean_is_exclusive(v_x_1951_);
if (v_isSharedCheck_1973_ == 0)
{
v___x_1955_ = v_x_1951_;
v_isShared_1956_ = v_isSharedCheck_1973_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_string_1953_);
lean_dec(v_x_1951_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1973_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___y_1958_; lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1969_ = lean_unsigned_to_nat(1024u);
v___x_1970_ = lean_nat_dec_le(v___x_1969_, v_prec_1952_);
if (v___x_1970_ == 0)
{
lean_object* v___x_1971_; 
v___x_1971_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_1958_ = v___x_1971_;
goto v___jp_1957_;
}
else
{
lean_object* v___x_1972_; 
v___x_1972_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_1958_ = v___x_1972_;
goto v___jp_1957_;
}
v___jp_1957_:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1962_; 
v___x_1959_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__2));
v___x_1960_ = l_String_quote(v_string_1953_);
if (v_isShared_1956_ == 0)
{
lean_ctor_set_tag(v___x_1955_, 3);
lean_ctor_set(v___x_1955_, 0, v___x_1960_);
v___x_1962_ = v___x_1955_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v___x_1960_);
v___x_1962_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; uint8_t v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; 
v___x_1963_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1959_);
lean_ctor_set(v___x_1963_, 1, v___x_1962_);
lean_inc(v___y_1958_);
v___x_1964_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1964_, 0, v___y_1958_);
lean_ctor_set(v___x_1964_, 1, v___x_1963_);
v___x_1965_ = 0;
v___x_1966_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1966_, 0, v___x_1964_);
lean_ctor_set_uint8(v___x_1966_, sizeof(void*)*1, v___x_1965_);
v___x_1967_ = l_Repr_addAppParen(v___x_1966_, v_prec_1952_);
return v___x_1967_;
}
}
}
}
case 1:
{
lean_object* v_content_1974_; lean_object* v___y_1976_; lean_object* v___x_1984_; uint8_t v___x_1985_; 
v_content_1974_ = lean_ctor_get(v_x_1951_, 0);
lean_inc_ref(v_content_1974_);
lean_dec_ref_known(v_x_1951_, 1);
v___x_1984_ = lean_unsigned_to_nat(1024u);
v___x_1985_ = lean_nat_dec_le(v___x_1984_, v_prec_1952_);
if (v___x_1985_ == 0)
{
lean_object* v___x_1986_; 
v___x_1986_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_1976_ = v___x_1986_;
goto v___jp_1975_;
}
else
{
lean_object* v___x_1987_; 
v___x_1987_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_1976_ = v___x_1987_;
goto v___jp_1975_;
}
v___jp_1975_:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; uint8_t v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1977_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__7));
v___x_1978_ = l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_content_1974_);
v___x_1979_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1977_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
lean_inc(v___y_1976_);
v___x_1980_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1980_, 0, v___y_1976_);
lean_ctor_set(v___x_1980_, 1, v___x_1979_);
v___x_1981_ = 0;
v___x_1982_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1982_, 0, v___x_1980_);
lean_ctor_set_uint8(v___x_1982_, sizeof(void*)*1, v___x_1981_);
v___x_1983_ = l_Repr_addAppParen(v___x_1982_, v_prec_1952_);
return v___x_1983_;
}
}
case 2:
{
lean_object* v_content_1988_; lean_object* v___y_1990_; lean_object* v___x_1998_; uint8_t v___x_1999_; 
v_content_1988_ = lean_ctor_get(v_x_1951_, 0);
lean_inc_ref(v_content_1988_);
lean_dec_ref_known(v_x_1951_, 1);
v___x_1998_ = lean_unsigned_to_nat(1024u);
v___x_1999_ = lean_nat_dec_le(v___x_1998_, v_prec_1952_);
if (v___x_1999_ == 0)
{
lean_object* v___x_2000_; 
v___x_2000_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_1990_ = v___x_2000_;
goto v___jp_1989_;
}
else
{
lean_object* v___x_2001_; 
v___x_2001_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_1990_ = v___x_2001_;
goto v___jp_1989_;
}
v___jp_1989_:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; uint8_t v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1991_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__10));
v___x_1992_ = l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_content_1988_);
v___x_1993_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1991_);
lean_ctor_set(v___x_1993_, 1, v___x_1992_);
lean_inc(v___y_1990_);
v___x_1994_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1994_, 0, v___y_1990_);
lean_ctor_set(v___x_1994_, 1, v___x_1993_);
v___x_1995_ = 0;
v___x_1996_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1996_, 0, v___x_1994_);
lean_ctor_set_uint8(v___x_1996_, sizeof(void*)*1, v___x_1995_);
v___x_1997_ = l_Repr_addAppParen(v___x_1996_, v_prec_1952_);
return v___x_1997_;
}
}
case 3:
{
lean_object* v_string_2002_; lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2022_; 
v_string_2002_ = lean_ctor_get(v_x_1951_, 0);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_x_1951_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_2004_ = v_x_1951_;
v_isShared_2005_ = v_isSharedCheck_2022_;
goto v_resetjp_2003_;
}
else
{
lean_inc(v_string_2002_);
lean_dec(v_x_1951_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2022_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
lean_object* v___y_2007_; lean_object* v___x_2018_; uint8_t v___x_2019_; 
v___x_2018_ = lean_unsigned_to_nat(1024u);
v___x_2019_ = lean_nat_dec_le(v___x_2018_, v_prec_1952_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; 
v___x_2020_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2007_ = v___x_2020_;
goto v___jp_2006_;
}
else
{
lean_object* v___x_2021_; 
v___x_2021_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2007_ = v___x_2021_;
goto v___jp_2006_;
}
v___jp_2006_:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2011_; 
v___x_2008_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__13));
v___x_2009_ = l_String_quote(v_string_2002_);
if (v_isShared_2005_ == 0)
{
lean_ctor_set(v___x_2004_, 0, v___x_2009_);
v___x_2011_ = v___x_2004_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v___x_2009_);
v___x_2011_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; uint8_t v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; 
v___x_2012_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2012_, 0, v___x_2008_);
lean_ctor_set(v___x_2012_, 1, v___x_2011_);
lean_inc(v___y_2007_);
v___x_2013_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2013_, 0, v___y_2007_);
lean_ctor_set(v___x_2013_, 1, v___x_2012_);
v___x_2014_ = 0;
v___x_2015_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2015_, 0, v___x_2013_);
lean_ctor_set_uint8(v___x_2015_, sizeof(void*)*1, v___x_2014_);
v___x_2016_ = l_Repr_addAppParen(v___x_2015_, v_prec_1952_);
return v___x_2016_;
}
}
}
}
case 4:
{
uint8_t v_mode_2023_; lean_object* v_string_2024_; lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2049_; 
v_mode_2023_ = lean_ctor_get_uint8(v_x_1951_, sizeof(void*)*1);
v_string_2024_ = lean_ctor_get(v_x_1951_, 0);
v_isSharedCheck_2049_ = !lean_is_exclusive(v_x_1951_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2026_ = v_x_1951_;
v_isShared_2027_ = v_isSharedCheck_2049_;
goto v_resetjp_2025_;
}
else
{
lean_inc(v_string_2024_);
lean_dec(v_x_1951_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2049_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v___y_2029_; lean_object* v___x_2045_; uint8_t v___x_2046_; 
v___x_2045_ = lean_unsigned_to_nat(1024u);
v___x_2046_ = lean_nat_dec_le(v___x_2045_, v_prec_1952_);
if (v___x_2046_ == 0)
{
lean_object* v___x_2047_; 
v___x_2047_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2029_ = v___x_2047_;
goto v___jp_2028_;
}
else
{
lean_object* v___x_2048_; 
v___x_2048_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2029_ = v___x_2048_;
goto v___jp_2028_;
}
v___jp_2028_:
{
lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; uint8_t v___x_2040_; lean_object* v___x_2042_; 
v___x_2030_ = lean_box(1);
v___x_2031_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__16));
v___x_2032_ = lean_unsigned_to_nat(1024u);
v___x_2033_ = l_Lean_Doc_instReprMathMode_repr(v_mode_2023_, v___x_2032_);
v___x_2034_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2034_, 0, v___x_2031_);
lean_ctor_set(v___x_2034_, 1, v___x_2033_);
v___x_2035_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2035_, 0, v___x_2034_);
lean_ctor_set(v___x_2035_, 1, v___x_2030_);
v___x_2036_ = l_String_quote(v_string_2024_);
v___x_2037_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2037_, 0, v___x_2036_);
v___x_2038_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2035_);
lean_ctor_set(v___x_2038_, 1, v___x_2037_);
lean_inc(v___y_2029_);
v___x_2039_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2039_, 0, v___y_2029_);
lean_ctor_set(v___x_2039_, 1, v___x_2038_);
v___x_2040_ = 0;
if (v_isShared_2027_ == 0)
{
lean_ctor_set_tag(v___x_2026_, 6);
lean_ctor_set(v___x_2026_, 0, v___x_2039_);
v___x_2042_ = v___x_2026_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v___x_2039_);
v___x_2042_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
lean_object* v___x_2043_; 
lean_ctor_set_uint8(v___x_2042_, sizeof(void*)*1, v___x_2040_);
v___x_2043_ = l_Repr_addAppParen(v___x_2042_, v_prec_1952_);
return v___x_2043_;
}
}
}
}
case 5:
{
lean_object* v_string_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2070_; 
v_string_2050_ = lean_ctor_get(v_x_1951_, 0);
v_isSharedCheck_2070_ = !lean_is_exclusive(v_x_1951_);
if (v_isSharedCheck_2070_ == 0)
{
v___x_2052_ = v_x_1951_;
v_isShared_2053_ = v_isSharedCheck_2070_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_string_2050_);
lean_dec(v_x_1951_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2070_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___y_2055_; lean_object* v___x_2066_; uint8_t v___x_2067_; 
v___x_2066_ = lean_unsigned_to_nat(1024u);
v___x_2067_ = lean_nat_dec_le(v___x_2066_, v_prec_1952_);
if (v___x_2067_ == 0)
{
lean_object* v___x_2068_; 
v___x_2068_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2055_ = v___x_2068_;
goto v___jp_2054_;
}
else
{
lean_object* v___x_2069_; 
v___x_2069_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2055_ = v___x_2069_;
goto v___jp_2054_;
}
v___jp_2054_:
{
lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2059_; 
v___x_2056_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__19));
v___x_2057_ = l_String_quote(v_string_2050_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set_tag(v___x_2052_, 3);
lean_ctor_set(v___x_2052_, 0, v___x_2057_);
v___x_2059_ = v___x_2052_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v___x_2057_);
v___x_2059_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; uint8_t v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2060_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2056_);
lean_ctor_set(v___x_2060_, 1, v___x_2059_);
lean_inc(v___y_2055_);
v___x_2061_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2061_, 0, v___y_2055_);
lean_ctor_set(v___x_2061_, 1, v___x_2060_);
v___x_2062_ = 0;
v___x_2063_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2063_, 0, v___x_2061_);
lean_ctor_set_uint8(v___x_2063_, sizeof(void*)*1, v___x_2062_);
v___x_2064_ = l_Repr_addAppParen(v___x_2063_, v_prec_1952_);
return v___x_2064_;
}
}
}
}
case 6:
{
lean_object* v_content_2071_; lean_object* v_url_2072_; lean_object* v___x_2074_; uint8_t v_isShared_2075_; uint8_t v_isSharedCheck_2096_; 
v_content_2071_ = lean_ctor_get(v_x_1951_, 0);
v_url_2072_ = lean_ctor_get(v_x_1951_, 1);
v_isSharedCheck_2096_ = !lean_is_exclusive(v_x_1951_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2074_ = v_x_1951_;
v_isShared_2075_ = v_isSharedCheck_2096_;
goto v_resetjp_2073_;
}
else
{
lean_inc(v_url_2072_);
lean_inc(v_content_2071_);
lean_dec(v_x_1951_);
v___x_2074_ = lean_box(0);
v_isShared_2075_ = v_isSharedCheck_2096_;
goto v_resetjp_2073_;
}
v_resetjp_2073_:
{
lean_object* v___y_2077_; lean_object* v___x_2092_; uint8_t v___x_2093_; 
v___x_2092_ = lean_unsigned_to_nat(1024u);
v___x_2093_ = lean_nat_dec_le(v___x_2092_, v_prec_1952_);
if (v___x_2093_ == 0)
{
lean_object* v___x_2094_; 
v___x_2094_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2077_ = v___x_2094_;
goto v___jp_2076_;
}
else
{
lean_object* v___x_2095_; 
v___x_2095_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2077_ = v___x_2095_;
goto v___jp_2076_;
}
v___jp_2076_:
{
lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2082_; 
v___x_2078_ = lean_box(1);
v___x_2079_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__22));
v___x_2080_ = l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_content_2071_);
if (v_isShared_2075_ == 0)
{
lean_ctor_set_tag(v___x_2074_, 5);
lean_ctor_set(v___x_2074_, 1, v___x_2080_);
lean_ctor_set(v___x_2074_, 0, v___x_2079_);
v___x_2082_ = v___x_2074_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v___x_2079_);
lean_ctor_set(v_reuseFailAlloc_2091_, 1, v___x_2080_);
v___x_2082_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; uint8_t v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; 
v___x_2083_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2082_);
lean_ctor_set(v___x_2083_, 1, v___x_2078_);
v___x_2084_ = l_String_quote(v_url_2072_);
v___x_2085_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2085_, 0, v___x_2084_);
v___x_2086_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2086_, 0, v___x_2083_);
lean_ctor_set(v___x_2086_, 1, v___x_2085_);
lean_inc(v___y_2077_);
v___x_2087_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___y_2077_);
lean_ctor_set(v___x_2087_, 1, v___x_2086_);
v___x_2088_ = 0;
v___x_2089_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2089_, 0, v___x_2087_);
lean_ctor_set_uint8(v___x_2089_, sizeof(void*)*1, v___x_2088_);
v___x_2090_ = l_Repr_addAppParen(v___x_2089_, v_prec_1952_);
return v___x_2090_;
}
}
}
}
case 7:
{
lean_object* v_name_2097_; lean_object* v_content_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2122_; 
v_name_2097_ = lean_ctor_get(v_x_1951_, 0);
v_content_2098_ = lean_ctor_get(v_x_1951_, 1);
v_isSharedCheck_2122_ = !lean_is_exclusive(v_x_1951_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2100_ = v_x_1951_;
v_isShared_2101_ = v_isSharedCheck_2122_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_content_2098_);
lean_inc(v_name_2097_);
lean_dec(v_x_1951_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2122_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v___y_2103_; lean_object* v___x_2118_; uint8_t v___x_2119_; 
v___x_2118_ = lean_unsigned_to_nat(1024u);
v___x_2119_ = lean_nat_dec_le(v___x_2118_, v_prec_1952_);
if (v___x_2119_ == 0)
{
lean_object* v___x_2120_; 
v___x_2120_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2103_ = v___x_2120_;
goto v___jp_2102_;
}
else
{
lean_object* v___x_2121_; 
v___x_2121_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2103_ = v___x_2121_;
goto v___jp_2102_;
}
v___jp_2102_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2109_; 
v___x_2104_ = lean_box(1);
v___x_2105_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__25));
v___x_2106_ = l_String_quote(v_name_2097_);
v___x_2107_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2107_, 0, v___x_2106_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set_tag(v___x_2100_, 5);
lean_ctor_set(v___x_2100_, 1, v___x_2107_);
lean_ctor_set(v___x_2100_, 0, v___x_2105_);
v___x_2109_ = v___x_2100_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v___x_2105_);
lean_ctor_set(v_reuseFailAlloc_2117_, 1, v___x_2107_);
v___x_2109_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; uint8_t v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v___x_2110_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2110_, 0, v___x_2109_);
lean_ctor_set(v___x_2110_, 1, v___x_2104_);
v___x_2111_ = l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_content_2098_);
v___x_2112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2112_, 0, v___x_2110_);
lean_ctor_set(v___x_2112_, 1, v___x_2111_);
lean_inc(v___y_2103_);
v___x_2113_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2113_, 0, v___y_2103_);
lean_ctor_set(v___x_2113_, 1, v___x_2112_);
v___x_2114_ = 0;
v___x_2115_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2115_, 0, v___x_2113_);
lean_ctor_set_uint8(v___x_2115_, sizeof(void*)*1, v___x_2114_);
v___x_2116_ = l_Repr_addAppParen(v___x_2115_, v_prec_1952_);
return v___x_2116_;
}
}
}
}
case 8:
{
lean_object* v_alt_2123_; lean_object* v_url_2124_; lean_object* v___x_2126_; uint8_t v_isShared_2127_; uint8_t v_isSharedCheck_2149_; 
v_alt_2123_ = lean_ctor_get(v_x_1951_, 0);
v_url_2124_ = lean_ctor_get(v_x_1951_, 1);
v_isSharedCheck_2149_ = !lean_is_exclusive(v_x_1951_);
if (v_isSharedCheck_2149_ == 0)
{
v___x_2126_ = v_x_1951_;
v_isShared_2127_ = v_isSharedCheck_2149_;
goto v_resetjp_2125_;
}
else
{
lean_inc(v_url_2124_);
lean_inc(v_alt_2123_);
lean_dec(v_x_1951_);
v___x_2126_ = lean_box(0);
v_isShared_2127_ = v_isSharedCheck_2149_;
goto v_resetjp_2125_;
}
v_resetjp_2125_:
{
lean_object* v___y_2129_; lean_object* v___x_2145_; uint8_t v___x_2146_; 
v___x_2145_ = lean_unsigned_to_nat(1024u);
v___x_2146_ = lean_nat_dec_le(v___x_2145_, v_prec_1952_);
if (v___x_2146_ == 0)
{
lean_object* v___x_2147_; 
v___x_2147_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2129_ = v___x_2147_;
goto v___jp_2128_;
}
else
{
lean_object* v___x_2148_; 
v___x_2148_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2129_ = v___x_2148_;
goto v___jp_2128_;
}
v___jp_2128_:
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2135_; 
v___x_2130_ = lean_box(1);
v___x_2131_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__28));
v___x_2132_ = l_String_quote(v_alt_2123_);
v___x_2133_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2132_);
if (v_isShared_2127_ == 0)
{
lean_ctor_set_tag(v___x_2126_, 5);
lean_ctor_set(v___x_2126_, 1, v___x_2133_);
lean_ctor_set(v___x_2126_, 0, v___x_2131_);
v___x_2135_ = v___x_2126_;
goto v_reusejp_2134_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v___x_2131_);
lean_ctor_set(v_reuseFailAlloc_2144_, 1, v___x_2133_);
v___x_2135_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2134_;
}
v_reusejp_2134_:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; uint8_t v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2136_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2135_);
lean_ctor_set(v___x_2136_, 1, v___x_2130_);
v___x_2137_ = l_String_quote(v_url_2124_);
v___x_2138_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2137_);
v___x_2139_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2136_);
lean_ctor_set(v___x_2139_, 1, v___x_2138_);
lean_inc(v___y_2129_);
v___x_2140_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2140_, 0, v___y_2129_);
lean_ctor_set(v___x_2140_, 1, v___x_2139_);
v___x_2141_ = 0;
v___x_2142_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2142_, 0, v___x_2140_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*1, v___x_2141_);
v___x_2143_ = l_Repr_addAppParen(v___x_2142_, v_prec_1952_);
return v___x_2143_;
}
}
}
}
case 9:
{
lean_object* v_content_2150_; lean_object* v___y_2152_; lean_object* v___x_2160_; uint8_t v___x_2161_; 
v_content_2150_ = lean_ctor_get(v_x_1951_, 0);
lean_inc_ref(v_content_2150_);
lean_dec_ref_known(v_x_1951_, 1);
v___x_2160_ = lean_unsigned_to_nat(1024u);
v___x_2161_ = lean_nat_dec_le(v___x_2160_, v_prec_1952_);
if (v___x_2161_ == 0)
{
lean_object* v___x_2162_; 
v___x_2162_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2152_ = v___x_2162_;
goto v___jp_2151_;
}
else
{
lean_object* v___x_2163_; 
v___x_2163_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2152_ = v___x_2163_;
goto v___jp_2151_;
}
v___jp_2151_:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; uint8_t v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; 
v___x_2153_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__31));
v___x_2154_ = l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_content_2150_);
v___x_2155_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2153_);
lean_ctor_set(v___x_2155_, 1, v___x_2154_);
lean_inc(v___y_2152_);
v___x_2156_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___y_2152_);
lean_ctor_set(v___x_2156_, 1, v___x_2155_);
v___x_2157_ = 0;
v___x_2158_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2158_, 0, v___x_2156_);
lean_ctor_set_uint8(v___x_2158_, sizeof(void*)*1, v___x_2157_);
v___x_2159_ = l_Repr_addAppParen(v___x_2158_, v_prec_1952_);
return v___x_2159_;
}
}
case 10:
{
lean_object* v_container_2164_; lean_object* v_content_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2215_; 
v_container_2164_ = lean_ctor_get(v_x_1951_, 0);
v_content_2165_ = lean_ctor_get(v_x_1951_, 1);
v_isSharedCheck_2215_ = !lean_is_exclusive(v_x_1951_);
if (v_isSharedCheck_2215_ == 0)
{
v___x_2167_ = v_x_1951_;
v_isShared_2168_ = v_isSharedCheck_2215_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_content_2165_);
lean_inc(v_container_2164_);
lean_dec(v_x_1951_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2215_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v___y_2170_; lean_object* v___y_2171_; lean_object* v___y_2172_; lean_object* v___y_2173_; lean_object* v___y_2185_; lean_object* v___x_2211_; uint8_t v___x_2212_; 
v___x_2211_ = lean_unsigned_to_nat(1024u);
v___x_2212_ = lean_nat_dec_le(v___x_2211_, v_prec_1952_);
if (v___x_2212_ == 0)
{
lean_object* v___x_2213_; 
v___x_2213_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2185_ = v___x_2213_;
goto v___jp_2184_;
}
else
{
lean_object* v___x_2214_; 
v___x_2214_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2185_ = v___x_2214_;
goto v___jp_2184_;
}
v___jp_2169_:
{
lean_object* v___x_2175_; 
lean_inc(v___y_2170_);
if (v_isShared_2168_ == 0)
{
lean_ctor_set_tag(v___x_2167_, 5);
lean_ctor_set(v___x_2167_, 1, v___y_2173_);
lean_ctor_set(v___x_2167_, 0, v___y_2170_);
v___x_2175_ = v___x_2167_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v___y_2170_);
lean_ctor_set(v_reuseFailAlloc_2183_, 1, v___y_2173_);
v___x_2175_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; uint8_t v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; 
lean_inc(v___y_2172_);
v___x_2176_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2176_, 0, v___x_2175_);
lean_ctor_set(v___x_2176_, 1, v___y_2172_);
v___x_2177_ = l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_content_2165_);
v___x_2178_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2176_);
lean_ctor_set(v___x_2178_, 1, v___x_2177_);
lean_inc(v___y_2171_);
v___x_2179_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2179_, 0, v___y_2171_);
lean_ctor_set(v___x_2179_, 1, v___x_2178_);
v___x_2180_ = 0;
v___x_2181_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2181_, 0, v___x_2179_);
lean_ctor_set_uint8(v___x_2181_, sizeof(void*)*1, v___x_2180_);
v___x_2182_ = l_Repr_addAppParen(v___x_2181_, v_prec_1952_);
return v___x_2182_;
}
}
v___jp_2184_:
{
lean_object* v___x_2186_; lean_object* v___x_2187_; 
v___x_2186_ = lean_box(1);
v___x_2187_ = ((lean_object*)(l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__34));
if (lean_obj_tag(v_container_2164_) == 0)
{
lean_object* v_val_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; uint8_t v___x_2196_; lean_object* v___x_2197_; 
v_val_2188_ = lean_ctor_get(v_container_2164_, 0);
lean_inc(v_val_2188_);
lean_dec_ref_known(v_container_2164_, 1);
v___x_2189_ = ((lean_object*)(l_Lean_instReprElabInline___lam__0___closed__5));
v___x_2190_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_2188_);
lean_dec(v_val_2188_);
v___x_2191_ = lean_unsigned_to_nat(0u);
v___x_2192_ = l_Lean_Name_reprPrec(v___x_2190_, v___x_2191_);
v___x_2193_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2189_);
lean_ctor_set(v___x_2193_, 1, v___x_2192_);
v___x_2194_ = ((lean_object*)(l_Lean_instReprElabInline___lam__0___closed__7));
v___x_2195_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2193_);
lean_ctor_set(v___x_2195_, 1, v___x_2194_);
v___x_2196_ = 0;
v___x_2197_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2197_, 0, v___x_2195_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*1, v___x_2196_);
v___y_2170_ = v___x_2187_;
v___y_2171_ = v___y_2185_;
v___y_2172_ = v___x_2186_;
v___y_2173_ = v___x_2197_;
goto v___jp_2169_;
}
else
{
lean_object* v_index_2198_; lean_object* v___x_2200_; uint8_t v_isShared_2201_; uint8_t v_isSharedCheck_2210_; 
v_index_2198_ = lean_ctor_get(v_container_2164_, 0);
v_isSharedCheck_2210_ = !lean_is_exclusive(v_container_2164_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2200_ = v_container_2164_;
v_isShared_2201_ = v_isSharedCheck_2210_;
goto v_resetjp_2199_;
}
else
{
lean_inc(v_index_2198_);
lean_dec(v_container_2164_);
v___x_2200_ = lean_box(0);
v_isShared_2201_ = v_isSharedCheck_2210_;
goto v_resetjp_2199_;
}
v_resetjp_2199_:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2205_; 
v___x_2202_ = ((lean_object*)(l_Lean_instReprElabInline___lam__0___closed__10));
v___x_2203_ = l_Nat_reprFast(v_index_2198_);
lean_dec(v_index_2198_);
if (v_isShared_2201_ == 0)
{
lean_ctor_set_tag(v___x_2200_, 3);
lean_ctor_set(v___x_2200_, 0, v___x_2203_);
v___x_2205_ = v___x_2200_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v___x_2203_);
v___x_2205_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
lean_object* v___x_2206_; uint8_t v___x_2207_; lean_object* v___x_2208_; 
v___x_2206_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2206_, 0, v___x_2202_);
lean_ctor_set(v___x_2206_, 1, v___x_2205_);
v___x_2207_ = 0;
v___x_2208_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2208_, 0, v___x_2206_);
lean_ctor_set_uint8(v___x_2208_, sizeof(void*)*1, v___x_2207_);
v___y_2170_ = v___x_2187_;
v___y_2171_ = v___y_2185_;
v___y_2172_ = v___x_2186_;
v___y_2173_ = v___x_2208_;
goto v___jp_2169_;
}
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5___lam__0(lean_object* v___y_2216_){
_start:
{
lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2217_ = lean_unsigned_to_nat(0u);
v___x_2218_ = l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4(v___y_2216_, v___x_2217_);
return v___x_2218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_x_2219_, lean_object* v_prec_2220_){
_start:
{
lean_object* v_res_2221_; 
v_res_2221_ = l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4(v_x_2219_, v_prec_2220_);
lean_dec(v_prec_2220_);
return v_res_2221_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2(lean_object* v_xs_2222_){
_start:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; uint8_t v___x_2225_; 
v___x_2223_ = lean_array_get_size(v_xs_2222_);
v___x_2224_ = lean_unsigned_to_nat(0u);
v___x_2225_ = lean_nat_dec_eq(v___x_2223_, v___x_2224_);
if (v___x_2225_ == 0)
{
lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2226_ = lean_array_to_list(v_xs_2222_);
v___x_2227_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_2228_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__5(v___x_2226_, v___x_2227_);
v___x_2229_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6);
v___x_2230_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7));
v___x_2231_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2230_);
lean_ctor_set(v___x_2231_, 1, v___x_2228_);
v___x_2232_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8));
v___x_2233_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2233_, 0, v___x_2231_);
lean_ctor_set(v___x_2233_, 1, v___x_2232_);
v___x_2234_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2229_);
lean_ctor_set(v___x_2234_, 1, v___x_2233_);
v___x_2235_ = l_Std_Format_fill(v___x_2234_);
return v___x_2235_;
}
else
{
lean_object* v___x_2236_; 
lean_dec_ref(v_xs_2222_);
v___x_2236_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10));
return v___x_2236_;
}
}
}
static lean_object* _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2267_ = lean_unsigned_to_nat(12u);
v___x_2268_ = lean_nat_to_int(v___x_2267_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1_spec__7_spec__15(lean_object* v_x_2269_, lean_object* v_x_2270_, lean_object* v_x_2271_){
_start:
{
if (!lean_is_scalar(v_x_2271_))
{
lean_object* v_head_2272_; lean_object* v_tail_2273_; lean_object* v___x_2275_; uint8_t v_isShared_2276_; uint8_t v_isSharedCheck_2284_; 
v_head_2272_ = lean_ctor_get(v_x_2271_, 0);
v_tail_2273_ = lean_ctor_get(v_x_2271_, 1);
v_isSharedCheck_2284_ = !lean_is_exclusive(v_x_2271_);
if (v_isSharedCheck_2284_ == 0)
{
v___x_2275_ = v_x_2271_;
v_isShared_2276_ = v_isSharedCheck_2284_;
goto v_resetjp_2274_;
}
else
{
lean_inc(v_tail_2273_);
lean_inc(v_head_2272_);
lean_dec(v_x_2271_);
v___x_2275_ = lean_box(0);
v_isShared_2276_ = v_isSharedCheck_2284_;
goto v_resetjp_2274_;
}
v_resetjp_2274_:
{
lean_object* v___x_2278_; 
lean_inc(v_x_2269_);
if (v_isShared_2276_ == 0)
{
lean_ctor_set_tag(v___x_2275_, 5);
lean_ctor_set(v___x_2275_, 1, v_x_2269_);
lean_ctor_set(v___x_2275_, 0, v_x_2270_);
v___x_2278_ = v___x_2275_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2283_; 
v_reuseFailAlloc_2283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2283_, 0, v_x_2270_);
lean_ctor_set(v_reuseFailAlloc_2283_, 1, v_x_2269_);
v___x_2278_ = v_reuseFailAlloc_2283_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___x_2279_ = lean_unsigned_to_nat(0u);
v___x_2280_ = l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0(v_head_2272_, v___x_2279_);
v___x_2281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2278_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
v_x_2270_ = v___x_2281_;
v_x_2271_ = v_tail_2273_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2269_);
return v_x_2270_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1_spec__7(lean_object* v_x_2285_, lean_object* v_x_2286_, lean_object* v_x_2287_){
_start:
{
if (!lean_is_scalar(v_x_2287_))
{
lean_object* v_head_2288_; lean_object* v_tail_2289_; lean_object* v___x_2291_; uint8_t v_isShared_2292_; uint8_t v_isSharedCheck_2300_; 
v_head_2288_ = lean_ctor_get(v_x_2287_, 0);
v_tail_2289_ = lean_ctor_get(v_x_2287_, 1);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_x_2287_);
if (v_isSharedCheck_2300_ == 0)
{
v___x_2291_ = v_x_2287_;
v_isShared_2292_ = v_isSharedCheck_2300_;
goto v_resetjp_2290_;
}
else
{
lean_inc(v_tail_2289_);
lean_inc(v_head_2288_);
lean_dec(v_x_2287_);
v___x_2291_ = lean_box(0);
v_isShared_2292_ = v_isSharedCheck_2300_;
goto v_resetjp_2290_;
}
v_resetjp_2290_:
{
lean_object* v___x_2294_; 
lean_inc(v_x_2285_);
if (v_isShared_2292_ == 0)
{
lean_ctor_set_tag(v___x_2291_, 5);
lean_ctor_set(v___x_2291_, 1, v_x_2285_);
lean_ctor_set(v___x_2291_, 0, v_x_2286_);
v___x_2294_ = v___x_2291_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v_x_2286_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v_x_2285_);
v___x_2294_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; 
v___x_2295_ = lean_unsigned_to_nat(0u);
v___x_2296_ = l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0(v_head_2288_, v___x_2295_);
v___x_2297_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2297_, 0, v___x_2294_);
lean_ctor_set(v___x_2297_, 1, v___x_2296_);
v___x_2298_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1_spec__7_spec__15(v_x_2285_, v___x_2297_, v_tail_2289_);
return v___x_2298_;
}
}
}
else
{
lean_dec(v_x_2285_);
return v_x_2286_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1(lean_object* v_x_2301_, lean_object* v_x_2302_){
_start:
{
if (!lean_is_scalar(v_x_2301_))
{
lean_object* v_tail_2304_; 
v_tail_2304_ = lean_ctor_get(v_x_2301_, 1);
if (!lean_is_scalar(v_tail_2304_))
{
lean_object* v_head_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
lean_inc_ref(v_tail_2304_);
v_head_2307_ = lean_ctor_get(v_x_2301_, 0);
lean_inc(v_head_2307_);
lean_dec_ref_known(v_x_2301_, 2);
v___x_2308_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1___lam__0(v_head_2307_);
v___x_2309_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1_spec__7(v_x_2302_, v___x_2308_, v_tail_2304_);
return v___x_2309_;
}
else
{
lean_object* v_head_2305_; lean_object* v___x_2306_; 
lean_dec(v_x_2302_);
v_head_2305_ = lean_ctor_get(v_x_2301_, 0);
lean_inc(v_head_2305_);
lean_dec_ref_known(v_x_2301_, 2);
v___x_2306_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1___lam__0(v_head_2305_);
return v___x_2306_;
}
}
else
{
lean_object* v___x_2303_; 
lean_dec(v_x_2302_);
v___x_2303_ = lean_box(0);
return v___x_2303_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__5(lean_object* v_xs_2310_){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; uint8_t v___x_2313_; 
v___x_2311_ = lean_array_get_size(v_xs_2310_);
v___x_2312_ = lean_unsigned_to_nat(0u);
v___x_2313_ = lean_nat_dec_eq(v___x_2311_, v___x_2312_);
if (v___x_2313_ == 0)
{
lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2314_ = lean_array_to_list(v_xs_2310_);
v___x_2315_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_2316_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1(v___x_2314_, v___x_2315_);
v___x_2317_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6);
v___x_2318_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7));
v___x_2319_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2318_);
lean_ctor_set(v___x_2319_, 1, v___x_2316_);
v___x_2320_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8));
v___x_2321_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2321_, 0, v___x_2319_);
lean_ctor_set(v___x_2321_, 1, v___x_2320_);
v___x_2322_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2322_, 0, v___x_2317_);
lean_ctor_set(v___x_2322_, 1, v___x_2321_);
v___x_2323_ = l_Std_Format_fill(v___x_2322_);
return v___x_2323_;
}
else
{
lean_object* v___x_2324_; 
lean_dec_ref(v_xs_2310_);
v___x_2324_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10));
return v___x_2324_;
}
}
}
static lean_object* _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__9(void){
_start:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; 
v___x_2326_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__0));
v___x_2327_ = lean_string_length(v___x_2326_);
return v___x_2327_;
}
}
static lean_object* _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10(void){
_start:
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2328_ = lean_obj_once(&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__9, &l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__9_once, _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__9);
v___x_2329_ = lean_nat_to_int(v___x_2328_);
return v___x_2329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg(lean_object* v_x_2335_){
_start:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; uint8_t v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2336_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__6));
v___x_2337_ = lean_obj_once(&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7, &l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7_once, _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7);
v___x_2338_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__5(v_x_2335_);
v___x_2339_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2339_, 0, v___x_2337_);
lean_ctor_set(v___x_2339_, 1, v___x_2338_);
v___x_2340_ = 0;
v___x_2341_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2341_, 0, v___x_2339_);
lean_ctor_set_uint8(v___x_2341_, sizeof(void*)*1, v___x_2340_);
v___x_2342_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2336_);
lean_ctor_set(v___x_2342_, 1, v___x_2341_);
v___x_2343_ = lean_obj_once(&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10, &l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10_once, _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10);
v___x_2344_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__11));
v___x_2345_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2345_, 0, v___x_2344_);
lean_ctor_set(v___x_2345_, 1, v___x_2342_);
v___x_2346_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__12));
v___x_2347_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2345_);
lean_ctor_set(v___x_2347_, 1, v___x_2346_);
v___x_2348_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2348_, 0, v___x_2343_);
lean_ctor_set(v___x_2348_, 1, v___x_2347_);
v___x_2349_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2349_, 0, v___x_2348_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*1, v___x_2340_);
return v___x_2349_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8_spec__14_spec__22(lean_object* v_x_2350_, lean_object* v_x_2351_, lean_object* v_x_2352_){
_start:
{
if (!lean_is_scalar(v_x_2352_))
{
lean_object* v_head_2353_; lean_object* v_tail_2354_; lean_object* v___x_2356_; uint8_t v_isShared_2357_; uint8_t v_isSharedCheck_2364_; 
v_head_2353_ = lean_ctor_get(v_x_2352_, 0);
v_tail_2354_ = lean_ctor_get(v_x_2352_, 1);
v_isSharedCheck_2364_ = !lean_is_exclusive(v_x_2352_);
if (v_isSharedCheck_2364_ == 0)
{
v___x_2356_ = v_x_2352_;
v_isShared_2357_ = v_isSharedCheck_2364_;
goto v_resetjp_2355_;
}
else
{
lean_inc(v_tail_2354_);
lean_inc(v_head_2353_);
lean_dec(v_x_2352_);
v___x_2356_ = lean_box(0);
v_isShared_2357_ = v_isSharedCheck_2364_;
goto v_resetjp_2355_;
}
v_resetjp_2355_:
{
lean_object* v___x_2359_; 
lean_inc(v_x_2350_);
if (v_isShared_2357_ == 0)
{
lean_ctor_set_tag(v___x_2356_, 5);
lean_ctor_set(v___x_2356_, 1, v_x_2350_);
lean_ctor_set(v___x_2356_, 0, v_x_2351_);
v___x_2359_ = v___x_2356_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v_x_2351_);
lean_ctor_set(v_reuseFailAlloc_2363_, 1, v_x_2350_);
v___x_2359_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
lean_object* v___x_2360_; lean_object* v___x_2361_; 
v___x_2360_ = l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg(v_head_2353_);
v___x_2361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2359_);
lean_ctor_set(v___x_2361_, 1, v___x_2360_);
v_x_2351_ = v___x_2361_;
v_x_2352_ = v_tail_2354_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2350_);
return v_x_2351_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8_spec__14(lean_object* v_x_2365_, lean_object* v_x_2366_, lean_object* v_x_2367_){
_start:
{
if (!lean_is_scalar(v_x_2367_))
{
lean_object* v_head_2368_; lean_object* v_tail_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2379_; 
v_head_2368_ = lean_ctor_get(v_x_2367_, 0);
v_tail_2369_ = lean_ctor_get(v_x_2367_, 1);
v_isSharedCheck_2379_ = !lean_is_exclusive(v_x_2367_);
if (v_isSharedCheck_2379_ == 0)
{
v___x_2371_ = v_x_2367_;
v_isShared_2372_ = v_isSharedCheck_2379_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_tail_2369_);
lean_inc(v_head_2368_);
lean_dec(v_x_2367_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2379_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v___x_2374_; 
lean_inc(v_x_2365_);
if (v_isShared_2372_ == 0)
{
lean_ctor_set_tag(v___x_2371_, 5);
lean_ctor_set(v___x_2371_, 1, v_x_2365_);
lean_ctor_set(v___x_2371_, 0, v_x_2366_);
v___x_2374_ = v___x_2371_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v_x_2366_);
lean_ctor_set(v_reuseFailAlloc_2378_, 1, v_x_2365_);
v___x_2374_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; 
v___x_2375_ = l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg(v_head_2368_);
v___x_2376_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2376_, 0, v___x_2374_);
lean_ctor_set(v___x_2376_, 1, v___x_2375_);
v___x_2377_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8_spec__14_spec__22(v_x_2365_, v___x_2376_, v_tail_2369_);
return v___x_2377_;
}
}
}
else
{
lean_dec(v_x_2365_);
return v_x_2366_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8(lean_object* v_x_2380_, lean_object* v_x_2381_){
_start:
{
if (!lean_is_scalar(v_x_2380_))
{
lean_object* v_tail_2383_; 
v_tail_2383_ = lean_ctor_get(v_x_2380_, 1);
if (!lean_is_scalar(v_tail_2383_))
{
lean_object* v_head_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; 
lean_inc_ref(v_tail_2383_);
v_head_2386_ = lean_ctor_get(v_x_2380_, 0);
lean_inc(v_head_2386_);
lean_dec_ref_known(v_x_2380_, 2);
v___x_2387_ = l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg(v_head_2386_);
v___x_2388_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8_spec__14(v_x_2381_, v___x_2387_, v_tail_2383_);
return v___x_2388_;
}
else
{
lean_object* v_head_2384_; lean_object* v___x_2385_; 
lean_dec(v_x_2381_);
v_head_2384_ = lean_ctor_get(v_x_2380_, 0);
lean_inc(v_head_2384_);
lean_dec_ref_known(v_x_2380_, 2);
v___x_2385_ = l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg(v_head_2384_);
return v___x_2385_;
}
}
else
{
lean_object* v___x_2382_; 
lean_dec(v_x_2381_);
v___x_2382_ = lean_box(0);
return v___x_2382_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3(lean_object* v_xs_2389_){
_start:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v___x_2390_ = lean_array_get_size(v_xs_2389_);
v___x_2391_ = lean_unsigned_to_nat(0u);
v___x_2392_ = lean_nat_dec_eq(v___x_2390_, v___x_2391_);
if (v___x_2392_ == 0)
{
lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; 
v___x_2393_ = lean_array_to_list(v_xs_2389_);
v___x_2394_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_2395_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__8(v___x_2393_, v___x_2394_);
v___x_2396_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6);
v___x_2397_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7));
v___x_2398_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2398_, 0, v___x_2397_);
lean_ctor_set(v___x_2398_, 1, v___x_2395_);
v___x_2399_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8));
v___x_2400_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2400_, 0, v___x_2398_);
lean_ctor_set(v___x_2400_, 1, v___x_2399_);
v___x_2401_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2396_);
lean_ctor_set(v___x_2401_, 1, v___x_2400_);
v___x_2402_ = l_Std_Format_fill(v___x_2401_);
return v___x_2402_;
}
else
{
lean_object* v___x_2403_; 
lean_dec_ref(v_xs_2389_);
v___x_2403_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10));
return v___x_2403_;
}
}
}
static lean_object* _init_l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__12(void){
_start:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; 
v___x_2410_ = lean_unsigned_to_nat(0u);
v___x_2411_ = lean_nat_to_int(v___x_2410_);
return v___x_2411_;
}
}
static lean_object* _init_l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4(void){
_start:
{
lean_object* v___x_2427_; lean_object* v___x_2428_; 
v___x_2427_ = lean_unsigned_to_nat(8u);
v___x_2428_ = lean_nat_to_int(v___x_2427_);
return v___x_2428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg(lean_object* v_x_2432_){
_start:
{
lean_object* v_term_2433_; lean_object* v_desc_2434_; lean_object* v___x_2436_; uint8_t v_isShared_2437_; uint8_t v_isSharedCheck_2466_; 
v_term_2433_ = lean_ctor_get(v_x_2432_, 0);
v_desc_2434_ = lean_ctor_get(v_x_2432_, 1);
v_isSharedCheck_2466_ = !lean_is_exclusive(v_x_2432_);
if (v_isSharedCheck_2466_ == 0)
{
v___x_2436_ = v_x_2432_;
v_isShared_2437_ = v_isSharedCheck_2466_;
goto v_resetjp_2435_;
}
else
{
lean_inc(v_desc_2434_);
lean_inc(v_term_2433_);
lean_dec(v_x_2432_);
v___x_2436_ = lean_box(0);
v_isShared_2437_ = v_isSharedCheck_2466_;
goto v_resetjp_2435_;
}
v_resetjp_2435_:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2443_; 
v___x_2438_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5));
v___x_2439_ = ((lean_object*)(l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__3));
v___x_2440_ = lean_obj_once(&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4, &l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4_once, _init_l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4);
v___x_2441_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2(v_term_2433_);
if (v_isShared_2437_ == 0)
{
lean_ctor_set_tag(v___x_2436_, 4);
lean_ctor_set(v___x_2436_, 1, v___x_2441_);
lean_ctor_set(v___x_2436_, 0, v___x_2440_);
v___x_2443_ = v___x_2436_;
goto v_reusejp_2442_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v___x_2440_);
lean_ctor_set(v_reuseFailAlloc_2465_, 1, v___x_2441_);
v___x_2443_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2442_;
}
v_reusejp_2442_:
{
uint8_t v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; 
v___x_2444_ = 0;
v___x_2445_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2445_, 0, v___x_2443_);
lean_ctor_set_uint8(v___x_2445_, sizeof(void*)*1, v___x_2444_);
v___x_2446_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2446_, 0, v___x_2439_);
lean_ctor_set(v___x_2446_, 1, v___x_2445_);
v___x_2447_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__2));
v___x_2448_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2448_, 0, v___x_2446_);
lean_ctor_set(v___x_2448_, 1, v___x_2447_);
v___x_2449_ = lean_box(1);
v___x_2450_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2448_);
lean_ctor_set(v___x_2450_, 1, v___x_2449_);
v___x_2451_ = ((lean_object*)(l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__6));
v___x_2452_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2452_, 0, v___x_2450_);
lean_ctor_set(v___x_2452_, 1, v___x_2451_);
v___x_2453_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2452_);
lean_ctor_set(v___x_2453_, 1, v___x_2438_);
v___x_2454_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__5(v_desc_2434_);
v___x_2455_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2455_, 0, v___x_2440_);
lean_ctor_set(v___x_2455_, 1, v___x_2454_);
v___x_2456_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2456_, 0, v___x_2455_);
lean_ctor_set_uint8(v___x_2456_, sizeof(void*)*1, v___x_2444_);
v___x_2457_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2457_, 0, v___x_2453_);
lean_ctor_set(v___x_2457_, 1, v___x_2456_);
v___x_2458_ = lean_obj_once(&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10, &l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10_once, _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10);
v___x_2459_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__11));
v___x_2460_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2460_, 0, v___x_2459_);
lean_ctor_set(v___x_2460_, 1, v___x_2457_);
v___x_2461_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__12));
v___x_2462_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2462_, 0, v___x_2460_);
lean_ctor_set(v___x_2462_, 1, v___x_2461_);
v___x_2463_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2463_, 0, v___x_2458_);
lean_ctor_set(v___x_2463_, 1, v___x_2462_);
v___x_2464_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2464_, 0, v___x_2463_);
lean_ctor_set_uint8(v___x_2464_, sizeof(void*)*1, v___x_2444_);
return v___x_2464_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11_spec__18_spec__26(lean_object* v_x_2467_, lean_object* v_x_2468_, lean_object* v_x_2469_){
_start:
{
if (!lean_is_scalar(v_x_2469_))
{
lean_object* v_head_2470_; lean_object* v_tail_2471_; lean_object* v___x_2473_; uint8_t v_isShared_2474_; uint8_t v_isSharedCheck_2481_; 
v_head_2470_ = lean_ctor_get(v_x_2469_, 0);
v_tail_2471_ = lean_ctor_get(v_x_2469_, 1);
v_isSharedCheck_2481_ = !lean_is_exclusive(v_x_2469_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2473_ = v_x_2469_;
v_isShared_2474_ = v_isSharedCheck_2481_;
goto v_resetjp_2472_;
}
else
{
lean_inc(v_tail_2471_);
lean_inc(v_head_2470_);
lean_dec(v_x_2469_);
v___x_2473_ = lean_box(0);
v_isShared_2474_ = v_isSharedCheck_2481_;
goto v_resetjp_2472_;
}
v_resetjp_2472_:
{
lean_object* v___x_2476_; 
lean_inc(v_x_2467_);
if (v_isShared_2474_ == 0)
{
lean_ctor_set_tag(v___x_2473_, 5);
lean_ctor_set(v___x_2473_, 1, v_x_2467_);
lean_ctor_set(v___x_2473_, 0, v_x_2468_);
v___x_2476_ = v___x_2473_;
goto v_reusejp_2475_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v_x_2468_);
lean_ctor_set(v_reuseFailAlloc_2480_, 1, v_x_2467_);
v___x_2476_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2475_;
}
v_reusejp_2475_:
{
lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___x_2477_ = l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg(v_head_2470_);
v___x_2478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2476_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
v_x_2468_ = v___x_2478_;
v_x_2469_ = v_tail_2471_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2467_);
return v_x_2468_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11_spec__18(lean_object* v_x_2482_, lean_object* v_x_2483_, lean_object* v_x_2484_){
_start:
{
if (!lean_is_scalar(v_x_2484_))
{
lean_object* v_head_2485_; lean_object* v_tail_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2496_; 
v_head_2485_ = lean_ctor_get(v_x_2484_, 0);
v_tail_2486_ = lean_ctor_get(v_x_2484_, 1);
v_isSharedCheck_2496_ = !lean_is_exclusive(v_x_2484_);
if (v_isSharedCheck_2496_ == 0)
{
v___x_2488_ = v_x_2484_;
v_isShared_2489_ = v_isSharedCheck_2496_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_tail_2486_);
lean_inc(v_head_2485_);
lean_dec(v_x_2484_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2496_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
lean_object* v___x_2491_; 
lean_inc(v_x_2482_);
if (v_isShared_2489_ == 0)
{
lean_ctor_set_tag(v___x_2488_, 5);
lean_ctor_set(v___x_2488_, 1, v_x_2482_);
lean_ctor_set(v___x_2488_, 0, v_x_2483_);
v___x_2491_ = v___x_2488_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v_x_2483_);
lean_ctor_set(v_reuseFailAlloc_2495_, 1, v_x_2482_);
v___x_2491_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2492_ = l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg(v_head_2485_);
v___x_2493_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2491_);
lean_ctor_set(v___x_2493_, 1, v___x_2492_);
v___x_2494_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11_spec__18_spec__26(v_x_2482_, v___x_2493_, v_tail_2486_);
return v___x_2494_;
}
}
}
else
{
lean_dec(v_x_2482_);
return v_x_2483_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11(lean_object* v_x_2497_, lean_object* v_x_2498_){
_start:
{
if (!lean_is_scalar(v_x_2497_))
{
lean_object* v_tail_2500_; 
v_tail_2500_ = lean_ctor_get(v_x_2497_, 1);
if (!lean_is_scalar(v_tail_2500_))
{
lean_object* v_head_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; 
lean_inc_ref(v_tail_2500_);
v_head_2503_ = lean_ctor_get(v_x_2497_, 0);
lean_inc(v_head_2503_);
lean_dec_ref_known(v_x_2497_, 2);
v___x_2504_ = l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg(v_head_2503_);
v___x_2505_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11_spec__18(v_x_2498_, v___x_2504_, v_tail_2500_);
return v___x_2505_;
}
else
{
lean_object* v_head_2501_; lean_object* v___x_2502_; 
lean_dec(v_x_2498_);
v_head_2501_ = lean_ctor_get(v_x_2497_, 0);
lean_inc(v_head_2501_);
lean_dec_ref_known(v_x_2497_, 2);
v___x_2502_ = l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg(v_head_2501_);
return v___x_2502_;
}
}
else
{
lean_object* v___x_2499_; 
lean_dec(v_x_2498_);
v___x_2499_ = lean_box(0);
return v___x_2499_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4(lean_object* v_xs_2506_){
_start:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; uint8_t v___x_2509_; 
v___x_2507_ = lean_array_get_size(v_xs_2506_);
v___x_2508_ = lean_unsigned_to_nat(0u);
v___x_2509_ = lean_nat_dec_eq(v___x_2507_, v___x_2508_);
if (v___x_2509_ == 0)
{
lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; 
v___x_2510_ = lean_array_to_list(v_xs_2506_);
v___x_2511_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_2512_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__11(v___x_2510_, v___x_2511_);
v___x_2513_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6);
v___x_2514_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7));
v___x_2515_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2515_, 0, v___x_2514_);
lean_ctor_set(v___x_2515_, 1, v___x_2512_);
v___x_2516_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8));
v___x_2517_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2517_, 0, v___x_2515_);
lean_ctor_set(v___x_2517_, 1, v___x_2516_);
v___x_2518_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2513_);
lean_ctor_set(v___x_2518_, 1, v___x_2517_);
v___x_2519_ = l_Std_Format_fill(v___x_2518_);
return v___x_2519_;
}
else
{
lean_object* v___x_2520_; 
lean_dec_ref(v_xs_2506_);
v___x_2520_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10));
return v___x_2520_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0(lean_object* v_x_2539_, lean_object* v_prec_2540_){
_start:
{
switch(lean_ptr_tag(v_x_2539_))
{
case 0:
{
lean_object* v_contents_2541_; lean_object* v___y_2543_; lean_object* v___x_2551_; uint8_t v___x_2552_; 
v_contents_2541_ = lean_ctor_get(v_x_2539_, 0);
lean_inc_ref(v_contents_2541_);
lean_dec_ref_known(v_x_2539_, 1);
v___x_2551_ = lean_unsigned_to_nat(1024u);
v___x_2552_ = lean_nat_dec_le(v___x_2551_, v_prec_2540_);
if (v___x_2552_ == 0)
{
lean_object* v___x_2553_; 
v___x_2553_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2543_ = v___x_2553_;
goto v___jp_2542_;
}
else
{
lean_object* v___x_2554_; 
v___x_2554_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2543_ = v___x_2554_;
goto v___jp_2542_;
}
v___jp_2542_:
{
lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; uint8_t v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; 
v___x_2544_ = ((lean_object*)(l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__2));
v___x_2545_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2(v_contents_2541_);
v___x_2546_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2544_);
lean_ctor_set(v___x_2546_, 1, v___x_2545_);
lean_inc(v___y_2543_);
v___x_2547_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2547_, 0, v___y_2543_);
lean_ctor_set(v___x_2547_, 1, v___x_2546_);
v___x_2548_ = 0;
v___x_2549_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2549_, 0, v___x_2547_);
lean_ctor_set_uint8(v___x_2549_, sizeof(void*)*1, v___x_2548_);
v___x_2550_ = l_Repr_addAppParen(v___x_2549_, v_prec_2540_);
return v___x_2550_;
}
}
case 1:
{
lean_object* v_content_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2575_; 
v_content_2555_ = lean_ctor_get(v_x_2539_, 0);
v_isSharedCheck_2575_ = !lean_is_exclusive(v_x_2539_);
if (v_isSharedCheck_2575_ == 0)
{
v___x_2557_ = v_x_2539_;
v_isShared_2558_ = v_isSharedCheck_2575_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_content_2555_);
lean_dec(v_x_2539_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2575_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
lean_object* v___y_2560_; lean_object* v___x_2571_; uint8_t v___x_2572_; 
v___x_2571_ = lean_unsigned_to_nat(1024u);
v___x_2572_ = lean_nat_dec_le(v___x_2571_, v_prec_2540_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; 
v___x_2573_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2560_ = v___x_2573_;
goto v___jp_2559_;
}
else
{
lean_object* v___x_2574_; 
v___x_2574_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2560_ = v___x_2574_;
goto v___jp_2559_;
}
v___jp_2559_:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2564_; 
v___x_2561_ = ((lean_object*)(l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__5));
v___x_2562_ = l_String_quote(v_content_2555_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set_tag(v___x_2557_, 3);
lean_ctor_set(v___x_2557_, 0, v___x_2562_);
v___x_2564_ = v___x_2557_;
goto v_reusejp_2563_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v___x_2562_);
v___x_2564_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2563_;
}
v_reusejp_2563_:
{
lean_object* v___x_2565_; lean_object* v___x_2566_; uint8_t v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; 
v___x_2565_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2561_);
lean_ctor_set(v___x_2565_, 1, v___x_2564_);
lean_inc(v___y_2560_);
v___x_2566_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2566_, 0, v___y_2560_);
lean_ctor_set(v___x_2566_, 1, v___x_2565_);
v___x_2567_ = 0;
v___x_2568_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2568_, 0, v___x_2566_);
lean_ctor_set_uint8(v___x_2568_, sizeof(void*)*1, v___x_2567_);
v___x_2569_ = l_Repr_addAppParen(v___x_2568_, v_prec_2540_);
return v___x_2569_;
}
}
}
}
case 2:
{
lean_object* v_items_2576_; lean_object* v___y_2578_; lean_object* v___x_2586_; uint8_t v___x_2587_; 
v_items_2576_ = lean_ctor_get(v_x_2539_, 0);
lean_inc_ref(v_items_2576_);
lean_dec_ref_known(v_x_2539_, 1);
v___x_2586_ = lean_unsigned_to_nat(1024u);
v___x_2587_ = lean_nat_dec_le(v___x_2586_, v_prec_2540_);
if (v___x_2587_ == 0)
{
lean_object* v___x_2588_; 
v___x_2588_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2578_ = v___x_2588_;
goto v___jp_2577_;
}
else
{
lean_object* v___x_2589_; 
v___x_2589_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2578_ = v___x_2589_;
goto v___jp_2577_;
}
v___jp_2577_:
{
lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; uint8_t v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; 
v___x_2579_ = ((lean_object*)(l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__8));
v___x_2580_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3(v_items_2576_);
v___x_2581_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2581_, 0, v___x_2579_);
lean_ctor_set(v___x_2581_, 1, v___x_2580_);
lean_inc(v___y_2578_);
v___x_2582_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2582_, 0, v___y_2578_);
lean_ctor_set(v___x_2582_, 1, v___x_2581_);
v___x_2583_ = 0;
v___x_2584_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2584_, 0, v___x_2582_);
lean_ctor_set_uint8(v___x_2584_, sizeof(void*)*1, v___x_2583_);
v___x_2585_ = l_Repr_addAppParen(v___x_2584_, v_prec_2540_);
return v___x_2585_;
}
}
case 3:
{
lean_object* v_start_2590_; lean_object* v_items_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2626_; 
v_start_2590_ = lean_ctor_get(v_x_2539_, 0);
v_items_2591_ = lean_ctor_get(v_x_2539_, 1);
v_isSharedCheck_2626_ = !lean_is_exclusive(v_x_2539_);
if (v_isSharedCheck_2626_ == 0)
{
v___x_2593_ = v_x_2539_;
v_isShared_2594_ = v_isSharedCheck_2626_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_items_2591_);
lean_inc(v_start_2590_);
lean_dec(v_x_2539_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2626_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2611_; lean_object* v___x_2622_; uint8_t v___x_2623_; 
v___x_2622_ = lean_unsigned_to_nat(1024u);
v___x_2623_ = lean_nat_dec_le(v___x_2622_, v_prec_2540_);
if (v___x_2623_ == 0)
{
lean_object* v___x_2624_; 
v___x_2624_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2611_ = v___x_2624_;
goto v___jp_2610_;
}
else
{
lean_object* v___x_2625_; 
v___x_2625_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2611_ = v___x_2625_;
goto v___jp_2610_;
}
v___jp_2595_:
{
lean_object* v___x_2601_; 
lean_inc(v___y_2598_);
if (v_isShared_2594_ == 0)
{
lean_ctor_set_tag(v___x_2593_, 5);
lean_ctor_set(v___x_2593_, 1, v___y_2599_);
lean_ctor_set(v___x_2593_, 0, v___y_2598_);
v___x_2601_ = v___x_2593_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___y_2598_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v___y_2599_);
v___x_2601_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; uint8_t v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; 
lean_inc(v___y_2597_);
v___x_2602_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2602_, 0, v___x_2601_);
lean_ctor_set(v___x_2602_, 1, v___y_2597_);
v___x_2603_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3(v_items_2591_);
v___x_2604_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2604_, 0, v___x_2602_);
lean_ctor_set(v___x_2604_, 1, v___x_2603_);
lean_inc(v___y_2596_);
v___x_2605_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2605_, 0, v___y_2596_);
lean_ctor_set(v___x_2605_, 1, v___x_2604_);
v___x_2606_ = 0;
v___x_2607_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2607_, 0, v___x_2605_);
lean_ctor_set_uint8(v___x_2607_, sizeof(void*)*1, v___x_2606_);
v___x_2608_ = l_Repr_addAppParen(v___x_2607_, v_prec_2540_);
return v___x_2608_;
}
}
v___jp_2610_:
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; uint8_t v___x_2615_; 
v___x_2612_ = lean_box(1);
v___x_2613_ = ((lean_object*)(l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__11));
v___x_2614_ = lean_obj_once(&l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__12, &l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__12_once, _init_l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__12);
v___x_2615_ = lean_int_dec_lt(v_start_2590_, v___x_2614_);
if (v___x_2615_ == 0)
{
lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2616_ = l_Int_repr(v_start_2590_);
lean_dec(v_start_2590_);
v___x_2617_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2616_);
v___y_2596_ = v___y_2611_;
v___y_2597_ = v___x_2612_;
v___y_2598_ = v___x_2613_;
v___y_2599_ = v___x_2617_;
goto v___jp_2595_;
}
else
{
lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2618_ = lean_unsigned_to_nat(1024u);
v___x_2619_ = l_Int_repr(v_start_2590_);
lean_dec(v_start_2590_);
v___x_2620_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2620_, 0, v___x_2619_);
v___x_2621_ = l_Repr_addAppParen(v___x_2620_, v___x_2618_);
v___y_2596_ = v___y_2611_;
v___y_2597_ = v___x_2612_;
v___y_2598_ = v___x_2613_;
v___y_2599_ = v___x_2621_;
goto v___jp_2595_;
}
}
}
}
case 4:
{
lean_object* v_items_2627_; lean_object* v___y_2629_; lean_object* v___x_2637_; uint8_t v___x_2638_; 
v_items_2627_ = lean_ctor_get(v_x_2539_, 0);
lean_inc_ref(v_items_2627_);
lean_dec_ref_known(v_x_2539_, 1);
v___x_2637_ = lean_unsigned_to_nat(1024u);
v___x_2638_ = lean_nat_dec_le(v___x_2637_, v_prec_2540_);
if (v___x_2638_ == 0)
{
lean_object* v___x_2639_; 
v___x_2639_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2629_ = v___x_2639_;
goto v___jp_2628_;
}
else
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2629_ = v___x_2640_;
goto v___jp_2628_;
}
v___jp_2628_:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; uint8_t v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; 
v___x_2630_ = ((lean_object*)(l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__15));
v___x_2631_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4(v_items_2627_);
v___x_2632_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2630_);
lean_ctor_set(v___x_2632_, 1, v___x_2631_);
lean_inc(v___y_2629_);
v___x_2633_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2633_, 0, v___y_2629_);
lean_ctor_set(v___x_2633_, 1, v___x_2632_);
v___x_2634_ = 0;
v___x_2635_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2635_, 0, v___x_2633_);
lean_ctor_set_uint8(v___x_2635_, sizeof(void*)*1, v___x_2634_);
v___x_2636_ = l_Repr_addAppParen(v___x_2635_, v_prec_2540_);
return v___x_2636_;
}
}
case 5:
{
lean_object* v_items_2641_; lean_object* v___y_2643_; lean_object* v___x_2651_; uint8_t v___x_2652_; 
v_items_2641_ = lean_ctor_get(v_x_2539_, 0);
lean_inc_ref(v_items_2641_);
lean_dec_ref_known(v_x_2539_, 1);
v___x_2651_ = lean_unsigned_to_nat(1024u);
v___x_2652_ = lean_nat_dec_le(v___x_2651_, v_prec_2540_);
if (v___x_2652_ == 0)
{
lean_object* v___x_2653_; 
v___x_2653_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2643_ = v___x_2653_;
goto v___jp_2642_;
}
else
{
lean_object* v___x_2654_; 
v___x_2654_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2643_ = v___x_2654_;
goto v___jp_2642_;
}
v___jp_2642_:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; uint8_t v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2644_ = ((lean_object*)(l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__18));
v___x_2645_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__5(v_items_2641_);
v___x_2646_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2644_);
lean_ctor_set(v___x_2646_, 1, v___x_2645_);
lean_inc(v___y_2643_);
v___x_2647_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2647_, 0, v___y_2643_);
lean_ctor_set(v___x_2647_, 1, v___x_2646_);
v___x_2648_ = 0;
v___x_2649_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2649_, 0, v___x_2647_);
lean_ctor_set_uint8(v___x_2649_, sizeof(void*)*1, v___x_2648_);
v___x_2650_ = l_Repr_addAppParen(v___x_2649_, v_prec_2540_);
return v___x_2650_;
}
}
case 6:
{
lean_object* v_content_2655_; lean_object* v___y_2657_; lean_object* v___x_2665_; uint8_t v___x_2666_; 
v_content_2655_ = lean_ctor_get(v_x_2539_, 0);
lean_inc_ref(v_content_2655_);
lean_dec_ref_known(v_x_2539_, 1);
v___x_2665_ = lean_unsigned_to_nat(1024u);
v___x_2666_ = lean_nat_dec_le(v___x_2665_, v_prec_2540_);
if (v___x_2666_ == 0)
{
lean_object* v___x_2667_; 
v___x_2667_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2657_ = v___x_2667_;
goto v___jp_2656_;
}
else
{
lean_object* v___x_2668_; 
v___x_2668_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2657_ = v___x_2668_;
goto v___jp_2656_;
}
v___jp_2656_:
{
lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; uint8_t v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; 
v___x_2658_ = ((lean_object*)(l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__21));
v___x_2659_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__5(v_content_2655_);
v___x_2660_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2660_, 0, v___x_2658_);
lean_ctor_set(v___x_2660_, 1, v___x_2659_);
lean_inc(v___y_2657_);
v___x_2661_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2661_, 0, v___y_2657_);
lean_ctor_set(v___x_2661_, 1, v___x_2660_);
v___x_2662_ = 0;
v___x_2663_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2663_, 0, v___x_2661_);
lean_ctor_set_uint8(v___x_2663_, sizeof(void*)*1, v___x_2662_);
v___x_2664_ = l_Repr_addAppParen(v___x_2663_, v_prec_2540_);
return v___x_2664_;
}
}
case 7:
{
lean_object* v_container_2669_; lean_object* v_content_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2720_; 
v_container_2669_ = lean_ctor_get(v_x_2539_, 0);
v_content_2670_ = lean_ctor_get(v_x_2539_, 1);
v_isSharedCheck_2720_ = !lean_is_exclusive(v_x_2539_);
if (v_isSharedCheck_2720_ == 0)
{
v___x_2672_ = v_x_2539_;
v_isShared_2673_ = v_isSharedCheck_2720_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_content_2670_);
lean_inc(v_container_2669_);
lean_dec(v_x_2539_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2720_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v___y_2690_; lean_object* v___x_2716_; uint8_t v___x_2717_; 
v___x_2716_ = lean_unsigned_to_nat(1024u);
v___x_2717_ = lean_nat_dec_le(v___x_2716_, v_prec_2540_);
if (v___x_2717_ == 0)
{
lean_object* v___x_2718_; 
v___x_2718_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___y_2690_ = v___x_2718_;
goto v___jp_2689_;
}
else
{
lean_object* v___x_2719_; 
v___x_2719_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__4);
v___y_2690_ = v___x_2719_;
goto v___jp_2689_;
}
v___jp_2674_:
{
lean_object* v___x_2680_; 
lean_inc(v___y_2676_);
if (v_isShared_2673_ == 0)
{
lean_ctor_set_tag(v___x_2672_, 5);
lean_ctor_set(v___x_2672_, 1, v___y_2678_);
lean_ctor_set(v___x_2672_, 0, v___y_2676_);
v___x_2680_ = v___x_2672_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v___y_2676_);
lean_ctor_set(v_reuseFailAlloc_2688_, 1, v___y_2678_);
v___x_2680_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; uint8_t v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; 
lean_inc(v___y_2677_);
v___x_2681_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2681_, 0, v___x_2680_);
lean_ctor_set(v___x_2681_, 1, v___y_2677_);
v___x_2682_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__5(v_content_2670_);
v___x_2683_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2683_, 0, v___x_2681_);
lean_ctor_set(v___x_2683_, 1, v___x_2682_);
lean_inc(v___y_2675_);
v___x_2684_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2684_, 0, v___y_2675_);
lean_ctor_set(v___x_2684_, 1, v___x_2683_);
v___x_2685_ = 0;
v___x_2686_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2686_, 0, v___x_2684_);
lean_ctor_set_uint8(v___x_2686_, sizeof(void*)*1, v___x_2685_);
v___x_2687_ = l_Repr_addAppParen(v___x_2686_, v_prec_2540_);
return v___x_2687_;
}
}
v___jp_2689_:
{
lean_object* v___x_2691_; lean_object* v___x_2692_; 
v___x_2691_ = lean_box(1);
v___x_2692_ = ((lean_object*)(l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___closed__24));
if (lean_obj_tag(v_container_2669_) == 0)
{
lean_object* v_val_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; uint8_t v___x_2701_; lean_object* v___x_2702_; 
v_val_2693_ = lean_ctor_get(v_container_2669_, 0);
lean_inc(v_val_2693_);
lean_dec_ref_known(v_container_2669_, 1);
v___x_2694_ = ((lean_object*)(l_Lean_instReprElabBlock___lam__0___closed__3));
v___x_2695_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_val_2693_);
lean_dec(v_val_2693_);
v___x_2696_ = lean_unsigned_to_nat(0u);
v___x_2697_ = l_Lean_Name_reprPrec(v___x_2695_, v___x_2696_);
v___x_2698_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2694_);
lean_ctor_set(v___x_2698_, 1, v___x_2697_);
v___x_2699_ = ((lean_object*)(l_Lean_instReprElabInline___lam__0___closed__7));
v___x_2700_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2698_);
lean_ctor_set(v___x_2700_, 1, v___x_2699_);
v___x_2701_ = 0;
v___x_2702_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2702_, 0, v___x_2700_);
lean_ctor_set_uint8(v___x_2702_, sizeof(void*)*1, v___x_2701_);
v___y_2675_ = v___y_2690_;
v___y_2676_ = v___x_2692_;
v___y_2677_ = v___x_2691_;
v___y_2678_ = v___x_2702_;
goto v___jp_2674_;
}
else
{
lean_object* v_index_2703_; lean_object* v___x_2705_; uint8_t v_isShared_2706_; uint8_t v_isSharedCheck_2715_; 
v_index_2703_ = lean_ctor_get(v_container_2669_, 0);
v_isSharedCheck_2715_ = !lean_is_exclusive(v_container_2669_);
if (v_isSharedCheck_2715_ == 0)
{
v___x_2705_ = v_container_2669_;
v_isShared_2706_ = v_isSharedCheck_2715_;
goto v_resetjp_2704_;
}
else
{
lean_inc(v_index_2703_);
lean_dec(v_container_2669_);
v___x_2705_ = lean_box(0);
v_isShared_2706_ = v_isSharedCheck_2715_;
goto v_resetjp_2704_;
}
v_resetjp_2704_:
{
lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2710_; 
v___x_2707_ = ((lean_object*)(l_Lean_instReprElabBlock___lam__0___closed__6));
v___x_2708_ = l_Nat_reprFast(v_index_2703_);
lean_dec(v_index_2703_);
if (v_isShared_2706_ == 0)
{
lean_ctor_set_tag(v___x_2705_, 3);
lean_ctor_set(v___x_2705_, 0, v___x_2708_);
v___x_2710_ = v___x_2705_;
goto v_reusejp_2709_;
}
else
{
lean_object* v_reuseFailAlloc_2714_; 
v_reuseFailAlloc_2714_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2714_, 0, v___x_2708_);
v___x_2710_ = v_reuseFailAlloc_2714_;
goto v_reusejp_2709_;
}
v_reusejp_2709_:
{
lean_object* v___x_2711_; uint8_t v___x_2712_; lean_object* v___x_2713_; 
v___x_2711_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2707_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
v___x_2712_ = 0;
v___x_2713_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2713_, 0, v___x_2711_);
lean_ctor_set_uint8(v___x_2713_, sizeof(void*)*1, v___x_2712_);
v___y_2675_ = v___y_2690_;
v___y_2676_ = v___x_2692_;
v___y_2677_ = v___x_2691_;
v___y_2678_ = v___x_2713_;
goto v___jp_2674_;
}
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1___lam__0(lean_object* v___y_2721_){
_start:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2722_ = lean_unsigned_to_nat(0u);
v___x_2723_ = l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0(v___y_2721_, v___x_2722_);
return v___x_2723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0___boxed(lean_object* v_x_2724_, lean_object* v_prec_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l_Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0(v_x_2724_, v_prec_2725_);
lean_dec(v_prec_2725_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0(lean_object* v_xs_2727_){
_start:
{
lean_object* v___x_2728_; lean_object* v___x_2729_; uint8_t v___x_2730_; 
v___x_2728_ = lean_array_get_size(v_xs_2727_);
v___x_2729_ = lean_unsigned_to_nat(0u);
v___x_2730_ = lean_nat_dec_eq(v___x_2728_, v___x_2729_);
if (v___x_2730_ == 0)
{
lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; 
v___x_2731_ = lean_array_to_list(v_xs_2727_);
v___x_2732_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_2733_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__1(v___x_2731_, v___x_2732_);
v___x_2734_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6);
v___x_2735_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7));
v___x_2736_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___x_2735_);
lean_ctor_set(v___x_2736_, 1, v___x_2733_);
v___x_2737_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8));
v___x_2738_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2738_, 0, v___x_2736_);
lean_ctor_set(v___x_2738_, 1, v___x_2737_);
v___x_2739_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2734_);
lean_ctor_set(v___x_2739_, 1, v___x_2738_);
v___x_2740_ = l_Std_Format_fill(v___x_2739_);
return v___x_2740_;
}
else
{
lean_object* v___x_2741_; 
lean_dec_ref(v_xs_2727_);
v___x_2741_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10));
return v___x_2741_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg(lean_object* v_x_2745_){
_start:
{
lean_object* v___x_2746_; 
v___x_2746_ = ((lean_object*)(l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___closed__1));
return v___x_2746_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg___boxed(lean_object* v_x_2747_){
_start:
{
lean_object* v_res_2748_; 
v_res_2748_ = l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg(v_x_2747_);
lean_dec(v_x_2747_);
return v_res_2748_;
}
}
static lean_object* _init_l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__4(void){
_start:
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2758_ = lean_unsigned_to_nat(9u);
v___x_2759_ = lean_nat_to_int(v___x_2758_);
return v___x_2759_;
}
}
static lean_object* _init_l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__7(void){
_start:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2763_ = lean_unsigned_to_nat(15u);
v___x_2764_ = lean_nat_to_int(v___x_2763_);
return v___x_2764_;
}
}
static lean_object* _init_l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__12(void){
_start:
{
lean_object* v___x_2771_; lean_object* v___x_2772_; 
v___x_2771_ = lean_unsigned_to_nat(11u);
v___x_2772_ = lean_nat_to_int(v___x_2771_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31_spec__34(lean_object* v_x_2776_, lean_object* v_x_2777_, lean_object* v_x_2778_){
_start:
{
if (!lean_is_scalar(v_x_2778_))
{
lean_object* v_head_2779_; lean_object* v_tail_2780_; lean_object* v___x_2782_; uint8_t v_isShared_2783_; uint8_t v_isSharedCheck_2790_; 
v_head_2779_ = lean_ctor_get(v_x_2778_, 0);
v_tail_2780_ = lean_ctor_get(v_x_2778_, 1);
v_isSharedCheck_2790_ = !lean_is_exclusive(v_x_2778_);
if (v_isSharedCheck_2790_ == 0)
{
v___x_2782_ = v_x_2778_;
v_isShared_2783_ = v_isSharedCheck_2790_;
goto v_resetjp_2781_;
}
else
{
lean_inc(v_tail_2780_);
lean_inc(v_head_2779_);
lean_dec(v_x_2778_);
v___x_2782_ = lean_box(0);
v_isShared_2783_ = v_isSharedCheck_2790_;
goto v_resetjp_2781_;
}
v_resetjp_2781_:
{
lean_object* v___x_2785_; 
lean_inc(v_x_2776_);
if (v_isShared_2783_ == 0)
{
lean_ctor_set_tag(v___x_2782_, 5);
lean_ctor_set(v___x_2782_, 1, v_x_2776_);
lean_ctor_set(v___x_2782_, 0, v_x_2777_);
v___x_2785_ = v___x_2782_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v_x_2777_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v_x_2776_);
v___x_2785_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; 
v___x_2786_ = l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg(v_head_2779_);
v___x_2787_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2785_);
lean_ctor_set(v___x_2787_, 1, v___x_2786_);
v___x_2788_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31_spec__34_spec__35(v_x_2776_, v___x_2787_, v_tail_2780_);
return v___x_2788_;
}
}
}
else
{
lean_dec(v_x_2776_);
return v_x_2777_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31(lean_object* v_x_2791_, lean_object* v_x_2792_){
_start:
{
if (!lean_is_scalar(v_x_2791_))
{
lean_object* v_tail_2794_; 
v_tail_2794_ = lean_ctor_get(v_x_2791_, 1);
if (!lean_is_scalar(v_tail_2794_))
{
lean_object* v_head_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
lean_inc_ref(v_tail_2794_);
v_head_2797_ = lean_ctor_get(v_x_2791_, 0);
lean_inc(v_head_2797_);
lean_dec_ref_known(v_x_2791_, 2);
v___x_2798_ = l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg(v_head_2797_);
v___x_2799_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31_spec__34(v_x_2792_, v___x_2798_, v_tail_2794_);
return v___x_2799_;
}
else
{
lean_object* v_head_2795_; lean_object* v___x_2796_; 
lean_dec(v_x_2792_);
v_head_2795_ = lean_ctor_get(v_x_2791_, 0);
lean_inc(v_head_2795_);
lean_dec_ref_known(v_x_2791_, 2);
v___x_2796_ = l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg(v_head_2795_);
return v___x_2796_;
}
}
else
{
lean_object* v___x_2793_; 
lean_dec(v_x_2792_);
v___x_2793_ = lean_box(0);
return v___x_2793_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25(lean_object* v_xs_2800_){
_start:
{
lean_object* v___x_2801_; lean_object* v___x_2802_; uint8_t v___x_2803_; 
v___x_2801_ = lean_array_get_size(v_xs_2800_);
v___x_2802_ = lean_unsigned_to_nat(0u);
v___x_2803_ = lean_nat_dec_eq(v___x_2801_, v___x_2802_);
if (v___x_2803_ == 0)
{
lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; 
v___x_2804_ = lean_array_to_list(v_xs_2800_);
v___x_2805_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_2806_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31(v___x_2804_, v___x_2805_);
v___x_2807_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6);
v___x_2808_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7));
v___x_2809_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
lean_ctor_set(v___x_2809_, 1, v___x_2806_);
v___x_2810_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8));
v___x_2811_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2811_, 0, v___x_2809_);
lean_ctor_set(v___x_2811_, 1, v___x_2810_);
v___x_2812_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2812_, 0, v___x_2807_);
lean_ctor_set(v___x_2812_, 1, v___x_2811_);
v___x_2813_ = l_Std_Format_fill(v___x_2812_);
return v___x_2813_;
}
else
{
lean_object* v___x_2814_; 
lean_dec_ref(v_xs_2800_);
v___x_2814_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10));
return v___x_2814_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg(lean_object* v_x_2815_){
_start:
{
lean_object* v_title_2816_; lean_object* v_titleString_2817_; lean_object* v_metadata_2818_; lean_object* v_content_2819_; lean_object* v_subParts_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; uint8_t v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; 
v_title_2816_ = lean_ctor_get(v_x_2815_, 0);
lean_inc_ref(v_title_2816_);
v_titleString_2817_ = lean_ctor_get(v_x_2815_, 1);
lean_inc_ref(v_titleString_2817_);
v_metadata_2818_ = lean_ctor_get(v_x_2815_, 2);
lean_inc(v_metadata_2818_);
v_content_2819_ = lean_ctor_get(v_x_2815_, 3);
lean_inc_ref(v_content_2819_);
v_subParts_2820_ = lean_ctor_get(v_x_2815_, 4);
lean_inc_ref(v_subParts_2820_);
lean_dec_ref(v_x_2815_);
v___x_2821_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5));
v___x_2822_ = ((lean_object*)(l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__3));
v___x_2823_ = lean_obj_once(&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__4, &l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__4_once, _init_l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__4);
v___x_2824_ = l_Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2(v_title_2816_);
v___x_2825_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2825_, 0, v___x_2823_);
lean_ctor_set(v___x_2825_, 1, v___x_2824_);
v___x_2826_ = 0;
v___x_2827_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2827_, 0, v___x_2825_);
lean_ctor_set_uint8(v___x_2827_, sizeof(void*)*1, v___x_2826_);
v___x_2828_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2828_, 0, v___x_2822_);
lean_ctor_set(v___x_2828_, 1, v___x_2827_);
v___x_2829_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__2));
v___x_2830_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2830_, 0, v___x_2828_);
lean_ctor_set(v___x_2830_, 1, v___x_2829_);
v___x_2831_ = lean_box(1);
v___x_2832_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2832_, 0, v___x_2830_);
lean_ctor_set(v___x_2832_, 1, v___x_2831_);
v___x_2833_ = ((lean_object*)(l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__6));
v___x_2834_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2834_, 0, v___x_2832_);
lean_ctor_set(v___x_2834_, 1, v___x_2833_);
v___x_2835_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2835_, 0, v___x_2834_);
lean_ctor_set(v___x_2835_, 1, v___x_2821_);
v___x_2836_ = lean_obj_once(&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__7, &l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__7_once, _init_l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__7);
v___x_2837_ = l_String_quote(v_titleString_2817_);
v___x_2838_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2838_, 0, v___x_2837_);
v___x_2839_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2836_);
lean_ctor_set(v___x_2839_, 1, v___x_2838_);
v___x_2840_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2840_, 0, v___x_2839_);
lean_ctor_set_uint8(v___x_2840_, sizeof(void*)*1, v___x_2826_);
v___x_2841_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2841_, 0, v___x_2835_);
lean_ctor_set(v___x_2841_, 1, v___x_2840_);
v___x_2842_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2842_, 0, v___x_2841_);
lean_ctor_set(v___x_2842_, 1, v___x_2829_);
v___x_2843_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2843_, 0, v___x_2842_);
lean_ctor_set(v___x_2843_, 1, v___x_2831_);
v___x_2844_ = ((lean_object*)(l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__9));
v___x_2845_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2845_, 0, v___x_2843_);
lean_ctor_set(v___x_2845_, 1, v___x_2844_);
v___x_2846_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2846_, 0, v___x_2845_);
lean_ctor_set(v___x_2846_, 1, v___x_2821_);
v___x_2847_ = lean_obj_once(&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7, &l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7_once, _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7);
v___x_2848_ = l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg(v_metadata_2818_);
lean_dec(v_metadata_2818_);
v___x_2849_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2849_, 0, v___x_2847_);
lean_ctor_set(v___x_2849_, 1, v___x_2848_);
v___x_2850_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2850_, 0, v___x_2849_);
lean_ctor_set_uint8(v___x_2850_, sizeof(void*)*1, v___x_2826_);
v___x_2851_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2851_, 0, v___x_2846_);
lean_ctor_set(v___x_2851_, 1, v___x_2850_);
v___x_2852_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2852_, 0, v___x_2851_);
lean_ctor_set(v___x_2852_, 1, v___x_2829_);
v___x_2853_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2853_, 0, v___x_2852_);
lean_ctor_set(v___x_2853_, 1, v___x_2831_);
v___x_2854_ = ((lean_object*)(l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__11));
v___x_2855_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2855_, 0, v___x_2853_);
lean_ctor_set(v___x_2855_, 1, v___x_2854_);
v___x_2856_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2856_, 0, v___x_2855_);
lean_ctor_set(v___x_2856_, 1, v___x_2821_);
v___x_2857_ = lean_obj_once(&l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__12, &l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__12_once, _init_l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__12);
v___x_2858_ = l_Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0(v_content_2819_);
v___x_2859_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2859_, 0, v___x_2857_);
lean_ctor_set(v___x_2859_, 1, v___x_2858_);
v___x_2860_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2860_, 0, v___x_2859_);
lean_ctor_set_uint8(v___x_2860_, sizeof(void*)*1, v___x_2826_);
v___x_2861_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2861_, 0, v___x_2856_);
lean_ctor_set(v___x_2861_, 1, v___x_2860_);
v___x_2862_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2862_, 0, v___x_2861_);
lean_ctor_set(v___x_2862_, 1, v___x_2829_);
v___x_2863_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2863_, 0, v___x_2862_);
lean_ctor_set(v___x_2863_, 1, v___x_2831_);
v___x_2864_ = ((lean_object*)(l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg___closed__14));
v___x_2865_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2863_);
lean_ctor_set(v___x_2865_, 1, v___x_2864_);
v___x_2866_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2866_, 0, v___x_2865_);
lean_ctor_set(v___x_2866_, 1, v___x_2821_);
v___x_2867_ = l_Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25(v_subParts_2820_);
v___x_2868_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2868_, 0, v___x_2847_);
lean_ctor_set(v___x_2868_, 1, v___x_2867_);
v___x_2869_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2869_, 0, v___x_2868_);
lean_ctor_set_uint8(v___x_2869_, sizeof(void*)*1, v___x_2826_);
v___x_2870_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2870_, 0, v___x_2866_);
lean_ctor_set(v___x_2870_, 1, v___x_2869_);
v___x_2871_ = lean_obj_once(&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10, &l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10_once, _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10);
v___x_2872_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__11));
v___x_2873_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2872_);
lean_ctor_set(v___x_2873_, 1, v___x_2870_);
v___x_2874_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__12));
v___x_2875_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2875_, 0, v___x_2873_);
lean_ctor_set(v___x_2875_, 1, v___x_2874_);
v___x_2876_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2876_, 0, v___x_2871_);
lean_ctor_set(v___x_2876_, 1, v___x_2875_);
v___x_2877_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2877_, 0, v___x_2876_);
lean_ctor_set_uint8(v___x_2877_, sizeof(void*)*1, v___x_2826_);
return v___x_2877_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__25_spec__31_spec__34_spec__35(lean_object* v_x_2878_, lean_object* v_x_2879_, lean_object* v_x_2880_){
_start:
{
if (!lean_is_scalar(v_x_2880_))
{
lean_object* v_head_2881_; lean_object* v_tail_2882_; lean_object* v___x_2884_; uint8_t v_isShared_2885_; uint8_t v_isSharedCheck_2892_; 
v_head_2881_ = lean_ctor_get(v_x_2880_, 0);
v_tail_2882_ = lean_ctor_get(v_x_2880_, 1);
v_isSharedCheck_2892_ = !lean_is_exclusive(v_x_2880_);
if (v_isSharedCheck_2892_ == 0)
{
v___x_2884_ = v_x_2880_;
v_isShared_2885_ = v_isSharedCheck_2892_;
goto v_resetjp_2883_;
}
else
{
lean_inc(v_tail_2882_);
lean_inc(v_head_2881_);
lean_dec(v_x_2880_);
v___x_2884_ = lean_box(0);
v_isShared_2885_ = v_isSharedCheck_2892_;
goto v_resetjp_2883_;
}
v_resetjp_2883_:
{
lean_object* v___x_2887_; 
lean_inc(v_x_2878_);
if (v_isShared_2885_ == 0)
{
lean_ctor_set_tag(v___x_2884_, 5);
lean_ctor_set(v___x_2884_, 1, v_x_2878_);
lean_ctor_set(v___x_2884_, 0, v_x_2879_);
v___x_2887_ = v___x_2884_;
goto v_reusejp_2886_;
}
else
{
lean_object* v_reuseFailAlloc_2891_; 
v_reuseFailAlloc_2891_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2891_, 0, v_x_2879_);
lean_ctor_set(v_reuseFailAlloc_2891_, 1, v_x_2878_);
v___x_2887_ = v_reuseFailAlloc_2891_;
goto v_reusejp_2886_;
}
v_reusejp_2886_:
{
lean_object* v___x_2888_; lean_object* v___x_2889_; 
v___x_2888_ = l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg(v_head_2881_);
v___x_2889_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2889_, 0, v___x_2887_);
lean_ctor_set(v___x_2889_, 1, v___x_2888_);
v_x_2879_ = v___x_2889_;
v_x_2880_ = v_tail_2882_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2878_);
return v_x_2879_;
}
}
}
LEAN_EXPORT lean_object* l_Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10(lean_object* v_x_2893_, lean_object* v_x_2894_){
_start:
{
lean_object* v_fst_2895_; lean_object* v_snd_2896_; lean_object* v___x_2898_; uint8_t v_isShared_2899_; uint8_t v_isSharedCheck_2906_; 
v_fst_2895_ = lean_ctor_get(v_x_2893_, 0);
v_snd_2896_ = lean_ctor_get(v_x_2893_, 1);
v_isSharedCheck_2906_ = !lean_is_exclusive(v_x_2893_);
if (v_isSharedCheck_2906_ == 0)
{
v___x_2898_ = v_x_2893_;
v_isShared_2899_ = v_isSharedCheck_2906_;
goto v_resetjp_2897_;
}
else
{
lean_inc(v_snd_2896_);
lean_inc(v_fst_2895_);
lean_dec(v_x_2893_);
v___x_2898_ = lean_box(0);
v_isShared_2899_ = v_isSharedCheck_2906_;
goto v_resetjp_2897_;
}
v_resetjp_2897_:
{
lean_object* v___x_2900_; lean_object* v___x_2902_; 
v___x_2900_ = l_Lean_instReprDeclarationRange_repr___redArg(v_fst_2895_);
if (v_isShared_2899_ == 0)
{
lean_ctor_set_tag(v___x_2898_, 1);
lean_ctor_set(v___x_2898_, 1, v_x_2894_);
lean_ctor_set(v___x_2898_, 0, v___x_2900_);
v___x_2902_ = v___x_2898_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2905_; 
v_reuseFailAlloc_2905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2905_, 0, v___x_2900_);
lean_ctor_set(v_reuseFailAlloc_2905_, 1, v_x_2894_);
v___x_2902_ = v_reuseFailAlloc_2905_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2903_ = l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg(v_snd_2896_);
v___x_2904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2903_);
lean_ctor_set(v___x_2904_, 1, v___x_2902_);
return v___x_2904_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__11_spec__20(lean_object* v_x_2907_, lean_object* v_x_2908_, lean_object* v_x_2909_){
_start:
{
if (!lean_is_scalar(v_x_2909_))
{
lean_object* v_head_2910_; lean_object* v_tail_2911_; lean_object* v___x_2913_; uint8_t v_isShared_2914_; uint8_t v_isSharedCheck_2920_; 
v_head_2910_ = lean_ctor_get(v_x_2909_, 0);
v_tail_2911_ = lean_ctor_get(v_x_2909_, 1);
v_isSharedCheck_2920_ = !lean_is_exclusive(v_x_2909_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2913_ = v_x_2909_;
v_isShared_2914_ = v_isSharedCheck_2920_;
goto v_resetjp_2912_;
}
else
{
lean_inc(v_tail_2911_);
lean_inc(v_head_2910_);
lean_dec(v_x_2909_);
v___x_2913_ = lean_box(0);
v_isShared_2914_ = v_isSharedCheck_2920_;
goto v_resetjp_2912_;
}
v_resetjp_2912_:
{
lean_object* v___x_2916_; 
lean_inc(v_x_2907_);
if (v_isShared_2914_ == 0)
{
lean_ctor_set_tag(v___x_2913_, 5);
lean_ctor_set(v___x_2913_, 1, v_x_2907_);
lean_ctor_set(v___x_2913_, 0, v_x_2908_);
v___x_2916_ = v___x_2913_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v_x_2908_);
lean_ctor_set(v_reuseFailAlloc_2919_, 1, v_x_2907_);
v___x_2916_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2915_;
}
v_reusejp_2915_:
{
lean_object* v___x_2917_; 
v___x_2917_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2917_, 0, v___x_2916_);
lean_ctor_set(v___x_2917_, 1, v_head_2910_);
v_x_2908_ = v___x_2917_;
v_x_2909_ = v_tail_2911_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2907_);
return v_x_2908_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__11(lean_object* v_x_2921_, lean_object* v_x_2922_){
_start:
{
if (!lean_is_scalar(v_x_2921_))
{
lean_object* v_tail_2924_; 
v_tail_2924_ = lean_ctor_get(v_x_2921_, 1);
if (!lean_is_scalar(v_tail_2924_))
{
lean_object* v_head_2926_; lean_object* v___x_2927_; 
lean_inc_ref(v_tail_2924_);
v_head_2926_ = lean_ctor_get(v_x_2921_, 0);
lean_inc(v_head_2926_);
lean_dec_ref_known(v_x_2921_, 2);
v___x_2927_ = l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__11_spec__20(v_x_2922_, v_head_2926_, v_tail_2924_);
return v___x_2927_;
}
else
{
lean_object* v_head_2925_; 
lean_dec(v_x_2922_);
v_head_2925_ = lean_ctor_get(v_x_2921_, 0);
lean_inc(v_head_2925_);
lean_dec_ref_known(v_x_2921_, 2);
return v_head_2925_;
}
}
else
{
lean_object* v___x_2923_; 
lean_dec(v_x_2922_);
v___x_2923_ = lean_box(0);
return v___x_2923_;
}
}
}
static lean_object* _init_l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2930_ = ((lean_object*)(l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__0));
v___x_2931_ = lean_string_length(v___x_2930_);
return v___x_2931_;
}
}
static lean_object* _init_l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2932_ = lean_obj_once(&l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__2, &l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__2_once, _init_l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__2);
v___x_2933_ = lean_nat_to_int(v___x_2932_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg(lean_object* v_x_2938_){
_start:
{
lean_object* v_fst_2939_; lean_object* v_snd_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2962_; 
v_fst_2939_ = lean_ctor_get(v_x_2938_, 0);
v_snd_2940_ = lean_ctor_get(v_x_2938_, 1);
v_isSharedCheck_2962_ = !lean_is_exclusive(v_x_2938_);
if (v_isSharedCheck_2962_ == 0)
{
v___x_2942_ = v_x_2938_;
v_isShared_2943_ = v_isSharedCheck_2962_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_snd_2940_);
lean_inc(v_fst_2939_);
lean_dec(v_x_2938_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2962_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2948_; 
v___x_2944_ = l_Nat_reprFast(v_fst_2939_);
lean_dec(v_fst_2939_);
v___x_2945_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2944_);
v___x_2946_ = lean_box(0);
if (v_isShared_2943_ == 0)
{
lean_ctor_set_tag(v___x_2942_, 1);
lean_ctor_set(v___x_2942_, 1, v___x_2946_);
lean_ctor_set(v___x_2942_, 0, v___x_2945_);
v___x_2948_ = v___x_2942_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2961_; 
v_reuseFailAlloc_2961_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2961_, 0, v___x_2945_);
lean_ctor_set(v_reuseFailAlloc_2961_, 1, v___x_2946_);
v___x_2948_ = v_reuseFailAlloc_2961_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; 
v___x_2949_ = l_Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10(v_snd_2940_, v___x_2948_);
v___x_2950_ = l_List_reverse___redArg(v___x_2949_);
v___x_2951_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_2952_ = l_Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__11(v___x_2950_, v___x_2951_);
v___x_2953_ = lean_obj_once(&l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__3, &l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__3_once, _init_l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__3);
v___x_2954_ = ((lean_object*)(l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__4));
v___x_2955_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2954_);
lean_ctor_set(v___x_2955_, 1, v___x_2952_);
v___x_2956_ = ((lean_object*)(l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__5));
v___x_2957_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2955_);
lean_ctor_set(v___x_2957_, 1, v___x_2956_);
v___x_2958_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2953_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
v___x_2959_ = 0;
v___x_2960_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1, v___x_2959_);
return v___x_2960_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4_spec__13_spec__23(lean_object* v_x_2963_, lean_object* v_x_2964_, lean_object* v_x_2965_){
_start:
{
if (!lean_is_scalar(v_x_2965_))
{
lean_object* v_head_2966_; lean_object* v_tail_2967_; lean_object* v___x_2969_; uint8_t v_isShared_2970_; uint8_t v_isSharedCheck_2977_; 
v_head_2966_ = lean_ctor_get(v_x_2965_, 0);
v_tail_2967_ = lean_ctor_get(v_x_2965_, 1);
v_isSharedCheck_2977_ = !lean_is_exclusive(v_x_2965_);
if (v_isSharedCheck_2977_ == 0)
{
v___x_2969_ = v_x_2965_;
v_isShared_2970_ = v_isSharedCheck_2977_;
goto v_resetjp_2968_;
}
else
{
lean_inc(v_tail_2967_);
lean_inc(v_head_2966_);
lean_dec(v_x_2965_);
v___x_2969_ = lean_box(0);
v_isShared_2970_ = v_isSharedCheck_2977_;
goto v_resetjp_2968_;
}
v_resetjp_2968_:
{
lean_object* v___x_2972_; 
lean_inc(v_x_2963_);
if (v_isShared_2970_ == 0)
{
lean_ctor_set_tag(v___x_2969_, 5);
lean_ctor_set(v___x_2969_, 1, v_x_2963_);
lean_ctor_set(v___x_2969_, 0, v_x_2964_);
v___x_2972_ = v___x_2969_;
goto v_reusejp_2971_;
}
else
{
lean_object* v_reuseFailAlloc_2976_; 
v_reuseFailAlloc_2976_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2976_, 0, v_x_2964_);
lean_ctor_set(v_reuseFailAlloc_2976_, 1, v_x_2963_);
v___x_2972_ = v_reuseFailAlloc_2976_;
goto v_reusejp_2971_;
}
v_reusejp_2971_:
{
lean_object* v___x_2973_; lean_object* v___x_2974_; 
v___x_2973_ = l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg(v_head_2966_);
v___x_2974_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2974_, 0, v___x_2972_);
lean_ctor_set(v___x_2974_, 1, v___x_2973_);
v_x_2964_ = v___x_2974_;
v_x_2965_ = v_tail_2967_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2963_);
return v_x_2964_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4_spec__13(lean_object* v_x_2978_, lean_object* v_x_2979_, lean_object* v_x_2980_){
_start:
{
if (!lean_is_scalar(v_x_2980_))
{
lean_object* v_head_2981_; lean_object* v_tail_2982_; lean_object* v___x_2984_; uint8_t v_isShared_2985_; uint8_t v_isSharedCheck_2992_; 
v_head_2981_ = lean_ctor_get(v_x_2980_, 0);
v_tail_2982_ = lean_ctor_get(v_x_2980_, 1);
v_isSharedCheck_2992_ = !lean_is_exclusive(v_x_2980_);
if (v_isSharedCheck_2992_ == 0)
{
v___x_2984_ = v_x_2980_;
v_isShared_2985_ = v_isSharedCheck_2992_;
goto v_resetjp_2983_;
}
else
{
lean_inc(v_tail_2982_);
lean_inc(v_head_2981_);
lean_dec(v_x_2980_);
v___x_2984_ = lean_box(0);
v_isShared_2985_ = v_isSharedCheck_2992_;
goto v_resetjp_2983_;
}
v_resetjp_2983_:
{
lean_object* v___x_2987_; 
lean_inc(v_x_2978_);
if (v_isShared_2985_ == 0)
{
lean_ctor_set_tag(v___x_2984_, 5);
lean_ctor_set(v___x_2984_, 1, v_x_2978_);
lean_ctor_set(v___x_2984_, 0, v_x_2979_);
v___x_2987_ = v___x_2984_;
goto v_reusejp_2986_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v_x_2979_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v_x_2978_);
v___x_2987_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2986_;
}
v_reusejp_2986_:
{
lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; 
v___x_2988_ = l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg(v_head_2981_);
v___x_2989_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2989_, 0, v___x_2987_);
lean_ctor_set(v___x_2989_, 1, v___x_2988_);
v___x_2990_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4_spec__13_spec__23(v_x_2978_, v___x_2989_, v_tail_2982_);
return v___x_2990_;
}
}
}
else
{
lean_dec(v_x_2978_);
return v_x_2979_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4(lean_object* v_x_2993_, lean_object* v_x_2994_){
_start:
{
if (!lean_is_scalar(v_x_2993_))
{
lean_object* v_tail_2996_; 
v_tail_2996_ = lean_ctor_get(v_x_2993_, 1);
if (!lean_is_scalar(v_tail_2996_))
{
lean_object* v_head_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; 
lean_inc_ref(v_tail_2996_);
v_head_2999_ = lean_ctor_get(v_x_2993_, 0);
lean_inc(v_head_2999_);
lean_dec_ref_known(v_x_2993_, 2);
v___x_3000_ = l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg(v_head_2999_);
v___x_3001_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4_spec__13(v_x_2994_, v___x_3000_, v_tail_2996_);
return v___x_3001_;
}
else
{
lean_object* v_head_2997_; lean_object* v___x_2998_; 
lean_dec(v_x_2994_);
v_head_2997_ = lean_ctor_get(v_x_2993_, 0);
lean_inc(v_head_2997_);
lean_dec_ref_known(v_x_2993_, 2);
v___x_2998_ = l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg(v_head_2997_);
return v___x_2998_;
}
}
else
{
lean_object* v___x_2995_; 
lean_dec(v_x_2994_);
v___x_2995_ = lean_box(0);
return v___x_2995_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1(lean_object* v_xs_3002_){
_start:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; uint8_t v___x_3005_; 
v___x_3003_ = lean_array_get_size(v_xs_3002_);
v___x_3004_ = lean_unsigned_to_nat(0u);
v___x_3005_ = lean_nat_dec_eq(v___x_3003_, v___x_3004_);
if (v___x_3005_ == 0)
{
lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; 
v___x_3006_ = lean_array_to_list(v_xs_3002_);
v___x_3007_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__3));
v___x_3008_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__4(v___x_3006_, v___x_3007_);
v___x_3009_ = lean_obj_once(&l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6, &l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6_once, _init_l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__6);
v___x_3010_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__7));
v___x_3011_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3011_, 0, v___x_3010_);
lean_ctor_set(v___x_3011_, 1, v___x_3008_);
v___x_3012_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__8));
v___x_3013_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3013_, 0, v___x_3011_);
lean_ctor_set(v___x_3013_, 1, v___x_3012_);
v___x_3014_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3014_, 0, v___x_3009_);
lean_ctor_set(v___x_3014_, 1, v___x_3013_);
v___x_3015_ = l_Std_Format_fill(v___x_3014_);
return v___x_3015_;
}
else
{
lean_object* v___x_3016_; 
lean_dec_ref(v_xs_3002_);
v___x_3016_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__10));
return v___x_3016_;
}
}
}
static lean_object* _init_l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__8(void){
_start:
{
lean_object* v___x_3032_; lean_object* v___x_3033_; 
v___x_3032_ = lean_unsigned_to_nat(20u);
v___x_3033_ = lean_nat_to_int(v___x_3032_);
return v___x_3033_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg(lean_object* v_x_3034_){
_start:
{
lean_object* v_text_3035_; lean_object* v_sections_3036_; lean_object* v_declarationRange_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; uint8_t v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; 
v_text_3035_ = lean_ctor_get(v_x_3034_, 0);
lean_inc_ref(v_text_3035_);
v_sections_3036_ = lean_ctor_get(v_x_3034_, 1);
lean_inc_ref(v_sections_3036_);
v_declarationRange_3037_ = lean_ctor_get(v_x_3034_, 2);
lean_inc_ref(v_declarationRange_3037_);
lean_dec_ref(v_x_3034_);
v___x_3038_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__5));
v___x_3039_ = ((lean_object*)(l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__3));
v___x_3040_ = lean_obj_once(&l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4, &l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4_once, _init_l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg___closed__4);
v___x_3041_ = l_Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0(v_text_3035_);
v___x_3042_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3042_, 0, v___x_3040_);
lean_ctor_set(v___x_3042_, 1, v___x_3041_);
v___x_3043_ = 0;
v___x_3044_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3044_, 0, v___x_3042_);
lean_ctor_set_uint8(v___x_3044_, sizeof(void*)*1, v___x_3043_);
v___x_3045_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3045_, 0, v___x_3039_);
lean_ctor_set(v___x_3045_, 1, v___x_3044_);
v___x_3046_ = ((lean_object*)(l_Array_repr___at___00Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4_spec__8___closed__2));
v___x_3047_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3047_, 0, v___x_3045_);
lean_ctor_set(v___x_3047_, 1, v___x_3046_);
v___x_3048_ = lean_box(1);
v___x_3049_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3049_, 0, v___x_3047_);
lean_ctor_set(v___x_3049_, 1, v___x_3048_);
v___x_3050_ = ((lean_object*)(l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__5));
v___x_3051_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3051_, 0, v___x_3049_);
lean_ctor_set(v___x_3051_, 1, v___x_3050_);
v___x_3052_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3052_, 0, v___x_3051_);
lean_ctor_set(v___x_3052_, 1, v___x_3038_);
v___x_3053_ = lean_obj_once(&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7, &l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7_once, _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__7);
v___x_3054_ = l_Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1(v_sections_3036_);
v___x_3055_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3055_, 0, v___x_3053_);
lean_ctor_set(v___x_3055_, 1, v___x_3054_);
v___x_3056_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3056_, 0, v___x_3055_);
lean_ctor_set_uint8(v___x_3056_, sizeof(void*)*1, v___x_3043_);
v___x_3057_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3057_, 0, v___x_3052_);
lean_ctor_set(v___x_3057_, 1, v___x_3056_);
v___x_3058_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3058_, 0, v___x_3057_);
lean_ctor_set(v___x_3058_, 1, v___x_3046_);
v___x_3059_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3059_, 0, v___x_3058_);
lean_ctor_set(v___x_3059_, 1, v___x_3048_);
v___x_3060_ = ((lean_object*)(l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__7));
v___x_3061_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3061_, 0, v___x_3059_);
lean_ctor_set(v___x_3061_, 1, v___x_3060_);
v___x_3062_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3061_);
lean_ctor_set(v___x_3062_, 1, v___x_3038_);
v___x_3063_ = lean_obj_once(&l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__8, &l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__8_once, _init_l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg___closed__8);
v___x_3064_ = l_Lean_instReprDeclarationRange_repr___redArg(v_declarationRange_3037_);
v___x_3065_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3063_);
lean_ctor_set(v___x_3065_, 1, v___x_3064_);
v___x_3066_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3066_, 0, v___x_3065_);
lean_ctor_set_uint8(v___x_3066_, sizeof(void*)*1, v___x_3043_);
v___x_3067_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3067_, 0, v___x_3062_);
lean_ctor_set(v___x_3067_, 1, v___x_3066_);
v___x_3068_ = lean_obj_once(&l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10, &l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10_once, _init_l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__10);
v___x_3069_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__11));
v___x_3070_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3070_, 0, v___x_3069_);
lean_ctor_set(v___x_3070_, 1, v___x_3067_);
v___x_3071_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__12));
v___x_3072_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3072_, 0, v___x_3070_);
lean_ctor_set(v___x_3072_, 1, v___x_3071_);
v___x_3073_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3073_, 0, v___x_3068_);
lean_ctor_set(v___x_3073_, 1, v___x_3072_);
v___x_3074_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3074_, 0, v___x_3073_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*1, v___x_3043_);
return v___x_3074_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr(lean_object* v_x_3075_, lean_object* v_prec_3076_){
_start:
{
lean_object* v___x_3077_; 
v___x_3077_ = l_Lean_VersoModuleDocs_instReprSnippet_repr___redArg(v_x_3075_);
return v___x_3077_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_instReprSnippet_repr___boxed(lean_object* v_x_3078_, lean_object* v_prec_3079_){
_start:
{
lean_object* v_res_3080_; 
v_res_3080_ = l_Lean_VersoModuleDocs_instReprSnippet_repr(v_x_3078_, v_prec_3079_);
lean_dec(v_prec_3079_);
return v_res_3080_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3(lean_object* v_x_3081_, lean_object* v_x_3082_){
_start:
{
lean_object* v___x_3083_; 
v___x_3083_ = l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg(v_x_3081_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___boxed(lean_object* v_x_3084_, lean_object* v_x_3085_){
_start:
{
lean_object* v_res_3086_; 
v_res_3086_ = l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3(v_x_3084_, v_x_3085_);
lean_dec(v_x_3085_);
return v_res_3086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7(lean_object* v_x_3087_, lean_object* v_prec_3088_){
_start:
{
lean_object* v___x_3089_; 
v___x_3089_ = l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg(v_x_3087_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___boxed(lean_object* v_x_3090_, lean_object* v_prec_3091_){
_start:
{
lean_object* v_res_3092_; 
v_res_3092_ = l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7(v_x_3090_, v_prec_3091_);
lean_dec(v_prec_3091_);
return v_res_3092_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10(lean_object* v_x_3093_, lean_object* v_prec_3094_){
_start:
{
lean_object* v___x_3095_; 
v___x_3095_ = l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___redArg(v_x_3093_);
return v___x_3095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10___boxed(lean_object* v_x_3096_, lean_object* v_prec_3097_){
_start:
{
lean_object* v_res_3098_; 
v_res_3098_ = l_Lean_Doc_instReprDescItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__4_spec__10(v_x_3096_, v_prec_3097_);
lean_dec(v_prec_3097_);
return v_res_3098_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24(lean_object* v_x_3099_, lean_object* v_x_3100_){
_start:
{
lean_object* v___x_3101_; 
v___x_3101_ = l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___redArg(v_x_3099_);
return v___x_3101_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24___boxed(lean_object* v_x_3102_, lean_object* v_x_3103_){
_start:
{
lean_object* v_res_3104_; 
v_res_3104_ = l_Option_repr___at___00Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18_spec__24(v_x_3102_, v_x_3103_);
lean_dec(v_x_3103_);
lean_dec(v_x_3102_);
return v_res_3104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18(lean_object* v_x_3105_, lean_object* v_prec_3106_){
_start:
{
lean_object* v___x_3107_; 
v___x_3107_ = l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___redArg(v_x_3105_);
return v___x_3107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18___boxed(lean_object* v_x_3108_, lean_object* v_prec_3109_){
_start:
{
lean_object* v_res_3110_; 
v_res_3110_ = l_Lean_Doc_instReprPart_repr___at___00Prod_reprTuple___at___00Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3_spec__10_spec__18(v_x_3108_, v_prec_3109_);
lean_dec(v_prec_3109_);
return v_res_3110_;
}
}
LEAN_EXPORT uint8_t l_Lean_VersoModuleDocs_Snippet_canNestIn(lean_object* v_level_3113_, lean_object* v_snippet_3114_){
_start:
{
lean_object* v_sections_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; uint8_t v___x_3118_; 
v_sections_3115_ = lean_ctor_get(v_snippet_3114_, 1);
v___x_3116_ = lean_unsigned_to_nat(0u);
v___x_3117_ = lean_array_get_size(v_sections_3115_);
v___x_3118_ = lean_nat_dec_lt(v___x_3116_, v___x_3117_);
if (v___x_3118_ == 0)
{
uint8_t v___x_3119_; 
v___x_3119_ = 1;
return v___x_3119_;
}
else
{
lean_object* v___x_3120_; lean_object* v_fst_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; uint8_t v___x_3124_; 
v___x_3120_ = lean_array_fget_borrowed(v_sections_3115_, v___x_3116_);
v_fst_3121_ = lean_ctor_get(v___x_3120_, 0);
v___x_3122_ = lean_unsigned_to_nat(1u);
v___x_3123_ = lean_nat_add(v_level_3113_, v___x_3122_);
v___x_3124_ = lean_nat_dec_le(v_fst_3121_, v___x_3123_);
lean_dec(v___x_3123_);
return v___x_3124_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_canNestIn___boxed(lean_object* v_level_3125_, lean_object* v_snippet_3126_){
_start:
{
uint8_t v_res_3127_; lean_object* v_r_3128_; 
v_res_3127_ = l_Lean_VersoModuleDocs_Snippet_canNestIn(v_level_3125_, v_snippet_3126_);
lean_dec_ref(v_snippet_3126_);
lean_dec(v_level_3125_);
v_r_3128_ = lean_box(v_res_3127_);
return v_r_3128_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_terminalNesting(lean_object* v_snippet_3129_){
_start:
{
lean_object* v_sections_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; uint8_t v___x_3134_; 
v_sections_3130_ = lean_ctor_get(v_snippet_3129_, 1);
v___x_3131_ = lean_array_get_size(v_sections_3130_);
v___x_3132_ = lean_unsigned_to_nat(1u);
v___x_3133_ = lean_nat_sub(v___x_3131_, v___x_3132_);
v___x_3134_ = lean_nat_dec_lt(v___x_3133_, v___x_3131_);
if (v___x_3134_ == 0)
{
lean_object* v___x_3135_; 
lean_dec(v___x_3133_);
v___x_3135_ = lean_box(0);
return v___x_3135_;
}
else
{
lean_object* v___x_3136_; lean_object* v_fst_3137_; lean_object* v___x_3138_; 
v___x_3136_ = lean_array_fget_borrowed(v_sections_3130_, v___x_3133_);
lean_dec(v___x_3133_);
v_fst_3137_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_fst_3137_);
v___x_3138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3138_, 0, v_fst_3137_);
return v___x_3138_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_terminalNesting___boxed(lean_object* v_snippet_3139_){
_start:
{
lean_object* v_res_3140_; 
v_res_3140_ = l_Lean_VersoModuleDocs_Snippet_terminalNesting(v_snippet_3139_);
lean_dec_ref(v_snippet_3139_);
return v_res_3140_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_addBlock(lean_object* v_snippet_3141_, lean_object* v_block_3142_){
_start:
{
lean_object* v_text_3143_; lean_object* v_sections_3144_; lean_object* v_declarationRange_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; uint8_t v___x_3148_; 
v_text_3143_ = lean_ctor_get(v_snippet_3141_, 0);
v_sections_3144_ = lean_ctor_get(v_snippet_3141_, 1);
v_declarationRange_3145_ = lean_ctor_get(v_snippet_3141_, 2);
v___x_3146_ = lean_array_get_size(v_sections_3144_);
v___x_3147_ = lean_unsigned_to_nat(0u);
v___x_3148_ = lean_nat_dec_eq(v___x_3146_, v___x_3147_);
if (v___x_3148_ == 0)
{
lean_object* v___x_3149_; lean_object* v___x_3150_; uint8_t v___x_3151_; 
v___x_3149_ = lean_unsigned_to_nat(1u);
v___x_3150_ = lean_nat_sub(v___x_3146_, v___x_3149_);
v___x_3151_ = lean_nat_dec_lt(v___x_3150_, v___x_3146_);
if (v___x_3151_ == 0)
{
lean_dec(v___x_3150_);
lean_dec_ref(v_block_3142_);
return v_snippet_3141_;
}
else
{
lean_object* v___x_3153_; uint8_t v_isShared_3154_; uint8_t v_isSharedCheck_3195_; 
lean_inc_ref(v_declarationRange_3145_);
lean_inc_ref(v_sections_3144_);
lean_inc_ref(v_text_3143_);
v_isSharedCheck_3195_ = !lean_is_exclusive(v_snippet_3141_);
if (v_isSharedCheck_3195_ == 0)
{
lean_object* v_unused_3196_; lean_object* v_unused_3197_; lean_object* v_unused_3198_; 
v_unused_3196_ = lean_ctor_get(v_snippet_3141_, 2);
lean_dec(v_unused_3196_);
v_unused_3197_ = lean_ctor_get(v_snippet_3141_, 1);
lean_dec(v_unused_3197_);
v_unused_3198_ = lean_ctor_get(v_snippet_3141_, 0);
lean_dec(v_unused_3198_);
v___x_3153_ = v_snippet_3141_;
v_isShared_3154_ = v_isSharedCheck_3195_;
goto v_resetjp_3152_;
}
else
{
lean_dec(v_snippet_3141_);
v___x_3153_ = lean_box(0);
v_isShared_3154_ = v_isSharedCheck_3195_;
goto v_resetjp_3152_;
}
v_resetjp_3152_:
{
lean_object* v_v_3155_; lean_object* v_snd_3156_; lean_object* v_snd_3157_; lean_object* v_fst_3158_; lean_object* v___x_3160_; uint8_t v_isShared_3161_; uint8_t v_isSharedCheck_3193_; 
v_v_3155_ = lean_array_fget(v_sections_3144_, v___x_3150_);
v_snd_3156_ = lean_ctor_get(v_v_3155_, 1);
lean_inc(v_snd_3156_);
v_snd_3157_ = lean_ctor_get(v_snd_3156_, 1);
lean_inc(v_snd_3157_);
v_fst_3158_ = lean_ctor_get(v_v_3155_, 0);
v_isSharedCheck_3193_ = !lean_is_exclusive(v_v_3155_);
if (v_isSharedCheck_3193_ == 0)
{
lean_object* v_unused_3194_; 
v_unused_3194_ = lean_ctor_get(v_v_3155_, 1);
lean_dec(v_unused_3194_);
v___x_3160_ = v_v_3155_;
v_isShared_3161_ = v_isSharedCheck_3193_;
goto v_resetjp_3159_;
}
else
{
lean_inc(v_fst_3158_);
lean_dec(v_v_3155_);
v___x_3160_ = lean_box(0);
v_isShared_3161_ = v_isSharedCheck_3193_;
goto v_resetjp_3159_;
}
v_resetjp_3159_:
{
lean_object* v_fst_3162_; lean_object* v___x_3164_; uint8_t v_isShared_3165_; uint8_t v_isSharedCheck_3191_; 
v_fst_3162_ = lean_ctor_get(v_snd_3156_, 0);
v_isSharedCheck_3191_ = !lean_is_exclusive(v_snd_3156_);
if (v_isSharedCheck_3191_ == 0)
{
lean_object* v_unused_3192_; 
v_unused_3192_ = lean_ctor_get(v_snd_3156_, 1);
lean_dec(v_unused_3192_);
v___x_3164_ = v_snd_3156_;
v_isShared_3165_ = v_isSharedCheck_3191_;
goto v_resetjp_3163_;
}
else
{
lean_inc(v_fst_3162_);
lean_dec(v_snd_3156_);
v___x_3164_ = lean_box(0);
v_isShared_3165_ = v_isSharedCheck_3191_;
goto v_resetjp_3163_;
}
v_resetjp_3163_:
{
lean_object* v_title_3166_; lean_object* v_titleString_3167_; lean_object* v_metadata_3168_; lean_object* v_content_3169_; lean_object* v_subParts_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3190_; 
v_title_3166_ = lean_ctor_get(v_snd_3157_, 0);
v_titleString_3167_ = lean_ctor_get(v_snd_3157_, 1);
v_metadata_3168_ = lean_ctor_get(v_snd_3157_, 2);
v_content_3169_ = lean_ctor_get(v_snd_3157_, 3);
v_subParts_3170_ = lean_ctor_get(v_snd_3157_, 4);
v_isSharedCheck_3190_ = !lean_is_exclusive(v_snd_3157_);
if (v_isSharedCheck_3190_ == 0)
{
v___x_3172_ = v_snd_3157_;
v_isShared_3173_ = v_isSharedCheck_3190_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_subParts_3170_);
lean_inc(v_content_3169_);
lean_inc(v_metadata_3168_);
lean_inc(v_titleString_3167_);
lean_inc(v_title_3166_);
lean_dec(v_snd_3157_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3190_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
lean_object* v___x_3174_; lean_object* v_xs_x27_3175_; lean_object* v___x_3176_; lean_object* v___x_3178_; 
v___x_3174_ = lean_box(0);
v_xs_x27_3175_ = lean_array_fset(v_sections_3144_, v___x_3150_, v___x_3174_);
v___x_3176_ = lean_array_push(v_content_3169_, v_block_3142_);
if (v_isShared_3173_ == 0)
{
lean_ctor_set(v___x_3172_, 3, v___x_3176_);
v___x_3178_ = v___x_3172_;
goto v_reusejp_3177_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v_title_3166_);
lean_ctor_set(v_reuseFailAlloc_3189_, 1, v_titleString_3167_);
lean_ctor_set(v_reuseFailAlloc_3189_, 2, v_metadata_3168_);
lean_ctor_set(v_reuseFailAlloc_3189_, 3, v___x_3176_);
lean_ctor_set(v_reuseFailAlloc_3189_, 4, v_subParts_3170_);
v___x_3178_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3177_;
}
v_reusejp_3177_:
{
lean_object* v___x_3180_; 
if (v_isShared_3165_ == 0)
{
lean_ctor_set(v___x_3164_, 1, v___x_3178_);
v___x_3180_ = v___x_3164_;
goto v_reusejp_3179_;
}
else
{
lean_object* v_reuseFailAlloc_3188_; 
v_reuseFailAlloc_3188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3188_, 0, v_fst_3162_);
lean_ctor_set(v_reuseFailAlloc_3188_, 1, v___x_3178_);
v___x_3180_ = v_reuseFailAlloc_3188_;
goto v_reusejp_3179_;
}
v_reusejp_3179_:
{
lean_object* v___x_3182_; 
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 1, v___x_3180_);
v___x_3182_ = v___x_3160_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3187_; 
v_reuseFailAlloc_3187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3187_, 0, v_fst_3158_);
lean_ctor_set(v_reuseFailAlloc_3187_, 1, v___x_3180_);
v___x_3182_ = v_reuseFailAlloc_3187_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
lean_object* v___x_3183_; lean_object* v___x_3185_; 
v___x_3183_ = lean_array_fset(v_xs_x27_3175_, v___x_3150_, v___x_3182_);
lean_dec(v___x_3150_);
if (v_isShared_3154_ == 0)
{
lean_ctor_set(v___x_3153_, 1, v___x_3183_);
v___x_3185_ = v___x_3153_;
goto v_reusejp_3184_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v_text_3143_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v___x_3183_);
lean_ctor_set(v_reuseFailAlloc_3186_, 2, v_declarationRange_3145_);
v___x_3185_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3184_;
}
v_reusejp_3184_:
{
return v___x_3185_;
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
lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3206_; 
lean_inc_ref(v_declarationRange_3145_);
lean_inc_ref(v_sections_3144_);
lean_inc_ref(v_text_3143_);
v_isSharedCheck_3206_ = !lean_is_exclusive(v_snippet_3141_);
if (v_isSharedCheck_3206_ == 0)
{
lean_object* v_unused_3207_; lean_object* v_unused_3208_; lean_object* v_unused_3209_; 
v_unused_3207_ = lean_ctor_get(v_snippet_3141_, 2);
lean_dec(v_unused_3207_);
v_unused_3208_ = lean_ctor_get(v_snippet_3141_, 1);
lean_dec(v_unused_3208_);
v_unused_3209_ = lean_ctor_get(v_snippet_3141_, 0);
lean_dec(v_unused_3209_);
v___x_3200_ = v_snippet_3141_;
v_isShared_3201_ = v_isSharedCheck_3206_;
goto v_resetjp_3199_;
}
else
{
lean_dec(v_snippet_3141_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3206_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
lean_object* v___x_3202_; lean_object* v___x_3204_; 
v___x_3202_ = lean_array_push(v_text_3143_, v_block_3142_);
if (v_isShared_3201_ == 0)
{
lean_ctor_set(v___x_3200_, 0, v___x_3202_);
v___x_3204_ = v___x_3200_;
goto v_reusejp_3203_;
}
else
{
lean_object* v_reuseFailAlloc_3205_; 
v_reuseFailAlloc_3205_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3205_, 0, v___x_3202_);
lean_ctor_set(v_reuseFailAlloc_3205_, 1, v_sections_3144_);
lean_ctor_set(v_reuseFailAlloc_3205_, 2, v_declarationRange_3145_);
v___x_3204_ = v_reuseFailAlloc_3205_;
goto v_reusejp_3203_;
}
v_reusejp_3203_:
{
return v___x_3204_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_Snippet_addPart(lean_object* v_snippet_3210_, lean_object* v_level_3211_, lean_object* v_range_3212_, lean_object* v_part_3213_){
_start:
{
lean_object* v_text_3214_; lean_object* v_sections_3215_; lean_object* v_declarationRange_3216_; lean_object* v___x_3218_; uint8_t v_isShared_3219_; uint8_t v_isSharedCheck_3226_; 
v_text_3214_ = lean_ctor_get(v_snippet_3210_, 0);
v_sections_3215_ = lean_ctor_get(v_snippet_3210_, 1);
v_declarationRange_3216_ = lean_ctor_get(v_snippet_3210_, 2);
v_isSharedCheck_3226_ = !lean_is_exclusive(v_snippet_3210_);
if (v_isSharedCheck_3226_ == 0)
{
v___x_3218_ = v_snippet_3210_;
v_isShared_3219_ = v_isSharedCheck_3226_;
goto v_resetjp_3217_;
}
else
{
lean_inc(v_declarationRange_3216_);
lean_inc(v_sections_3215_);
lean_inc(v_text_3214_);
lean_dec(v_snippet_3210_);
v___x_3218_ = lean_box(0);
v_isShared_3219_ = v_isSharedCheck_3226_;
goto v_resetjp_3217_;
}
v_resetjp_3217_:
{
lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3224_; 
v___x_3220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3220_, 0, v_range_3212_);
lean_ctor_set(v___x_3220_, 1, v_part_3213_);
v___x_3221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3221_, 0, v_level_3211_);
lean_ctor_set(v___x_3221_, 1, v___x_3220_);
v___x_3222_ = lean_array_push(v_sections_3215_, v___x_3221_);
if (v_isShared_3219_ == 0)
{
lean_ctor_set(v___x_3218_, 1, v___x_3222_);
v___x_3224_ = v___x_3218_;
goto v_reusejp_3223_;
}
else
{
lean_object* v_reuseFailAlloc_3225_; 
v_reuseFailAlloc_3225_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3225_, 0, v_text_3214_);
lean_ctor_set(v_reuseFailAlloc_3225_, 1, v___x_3222_);
lean_ctor_set(v_reuseFailAlloc_3225_, 2, v_declarationRange_3216_);
v___x_3224_ = v_reuseFailAlloc_3225_;
goto v_reusejp_3223_;
}
v_reusejp_3223_:
{
return v___x_3224_;
}
}
}
}
static lean_object* _init_l_Lean_instInhabitedVersoModuleDocs_default___closed__0(void){
_start:
{
lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; 
v___x_3227_ = lean_unsigned_to_nat(32u);
v___x_3228_ = lean_mk_empty_array_with_capacity(v___x_3227_);
v___x_3229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3229_, 0, v___x_3228_);
return v___x_3229_;
}
}
static lean_object* _init_l_Lean_instInhabitedVersoModuleDocs_default___closed__1(void){
_start:
{
size_t v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3230_ = ((size_t)5ULL);
v___x_3231_ = lean_unsigned_to_nat(0u);
v___x_3232_ = lean_unsigned_to_nat(32u);
v___x_3233_ = lean_mk_empty_array_with_capacity(v___x_3232_);
v___x_3234_ = lean_obj_once(&l_Lean_instInhabitedVersoModuleDocs_default___closed__0, &l_Lean_instInhabitedVersoModuleDocs_default___closed__0_once, _init_l_Lean_instInhabitedVersoModuleDocs_default___closed__0);
v___x_3235_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3235_, 0, v___x_3234_);
lean_ctor_set(v___x_3235_, 1, v___x_3233_);
lean_ctor_set(v___x_3235_, 2, v___x_3231_);
lean_ctor_set(v___x_3235_, 3, v___x_3231_);
lean_ctor_set_usize(v___x_3235_, 4, v___x_3230_);
return v___x_3235_;
}
}
static lean_object* _init_l_Lean_instInhabitedVersoModuleDocs_default(void){
_start:
{
lean_object* v___x_3236_; 
v___x_3236_ = lean_obj_once(&l_Lean_instInhabitedVersoModuleDocs_default___closed__1, &l_Lean_instInhabitedVersoModuleDocs_default___closed__1_once, _init_l_Lean_instInhabitedVersoModuleDocs_default___closed__1);
return v___x_3236_;
}
}
static lean_object* _init_l_Lean_instInhabitedVersoModuleDocs(void){
_start:
{
lean_object* v___x_3237_; 
v___x_3237_ = l_Lean_instInhabitedVersoModuleDocs_default;
return v___x_3237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___redArg(lean_object* v_as_3238_, lean_object* v_i_3239_){
_start:
{
lean_object* v_zero_3240_; uint8_t v_isZero_3241_; 
v_zero_3240_ = lean_unsigned_to_nat(0u);
v_isZero_3241_ = lean_nat_dec_eq(v_i_3239_, v_zero_3240_);
if (v_isZero_3241_ == 1)
{
lean_object* v___x_3242_; 
lean_dec(v_i_3239_);
v___x_3242_ = lean_box(0);
return v___x_3242_;
}
else
{
lean_object* v_one_3243_; lean_object* v_n_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; 
v_one_3243_ = lean_unsigned_to_nat(1u);
v_n_3244_ = lean_nat_sub(v_i_3239_, v_one_3243_);
lean_dec(v_i_3239_);
v___x_3245_ = lean_array_fget_borrowed(v_as_3238_, v_n_3244_);
v___x_3246_ = l_Lean_VersoModuleDocs_Snippet_terminalNesting(v___x_3245_);
if (!lean_is_scalar(v___x_3246_))
{
lean_dec(v_n_3244_);
return v___x_3246_;
}
else
{
v_i_3239_ = v_n_3244_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___redArg___boxed(lean_object* v_as_3248_, lean_object* v_i_3249_){
_start:
{
lean_object* v_res_3250_; 
v_res_3250_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___redArg(v_as_3248_, v_i_3249_);
lean_dec_ref(v_as_3248_);
return v_res_3250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3251_, lean_object* v_i_3252_){
_start:
{
lean_object* v_zero_3253_; uint8_t v_isZero_3254_; 
v_zero_3253_ = lean_unsigned_to_nat(0u);
v_isZero_3254_ = lean_nat_dec_eq(v_i_3252_, v_zero_3253_);
if (v_isZero_3254_ == 1)
{
lean_object* v___x_3255_; 
lean_dec(v_i_3252_);
v___x_3255_ = lean_box(0);
return v___x_3255_;
}
else
{
lean_object* v_one_3256_; lean_object* v_n_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; 
v_one_3256_ = lean_unsigned_to_nat(1u);
v_n_3257_ = lean_nat_sub(v_i_3252_, v_one_3256_);
lean_dec(v_i_3252_);
v___x_3258_ = lean_array_fget_borrowed(v_as_3251_, v_n_3257_);
v___x_3259_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1(v___x_3258_);
if (!lean_is_scalar(v___x_3259_))
{
lean_dec(v_n_3257_);
return v___x_3259_;
}
else
{
v_i_3252_ = v_n_3257_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1(lean_object* v_x_3261_){
_start:
{
if (lean_ptr_tag(v_x_3261_) == 0)
{
lean_object* v_cs_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; 
v_cs_3262_ = lean_ctor_get(v_x_3261_, 0);
v___x_3263_ = lean_array_get_size(v_cs_3262_);
v___x_3264_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___redArg(v_cs_3262_, v___x_3263_);
return v___x_3264_;
}
else
{
lean_object* v_vs_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; 
v_vs_3265_ = lean_ctor_get(v_x_3261_, 0);
v___x_3266_ = lean_array_get_size(v_vs_3265_);
v___x_3267_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___redArg(v_vs_3265_, v___x_3266_);
return v___x_3267_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1___boxed(lean_object* v_x_3268_){
_start:
{
lean_object* v_res_3269_; 
v_res_3269_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1(v_x_3268_);
lean_dec_ref(v_x_3268_);
return v_res_3269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3270_, lean_object* v_i_3271_){
_start:
{
lean_object* v_res_3272_; 
v_res_3272_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___redArg(v_as_3270_, v_i_3271_);
lean_dec_ref(v_as_3270_);
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0(lean_object* v_t_3273_){
_start:
{
lean_object* v_root_3274_; lean_object* v_tail_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
v_root_3274_ = lean_ctor_get(v_t_3273_, 0);
v_tail_3275_ = lean_ctor_get(v_t_3273_, 1);
v___x_3276_ = lean_array_get_size(v_tail_3275_);
v___x_3277_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___redArg(v_tail_3275_, v___x_3276_);
if (!lean_is_scalar(v___x_3277_))
{
return v___x_3277_;
}
else
{
lean_object* v___x_3278_; 
v___x_3278_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1(v_root_3274_);
return v___x_3278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0___boxed(lean_object* v_t_3279_){
_start:
{
lean_object* v_res_3280_; 
v_res_3280_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0(v_t_3279_);
lean_dec_ref(v_t_3279_);
return v_res_3280_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_terminalNesting(lean_object* v_x_3281_){
_start:
{
lean_object* v___x_3282_; 
v___x_3282_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0(v_x_3281_);
return v___x_3282_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_terminalNesting___boxed(lean_object* v_x_3283_){
_start:
{
lean_object* v_res_3284_; 
v_res_3284_ = l_Lean_VersoModuleDocs_terminalNesting(v_x_3283_);
lean_dec_ref(v_x_3283_);
return v_res_3284_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0(lean_object* v_as_3285_, lean_object* v_i_3286_, lean_object* v_a_3287_){
_start:
{
lean_object* v___x_3288_; 
v___x_3288_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___redArg(v_as_3285_, v_i_3286_);
return v___x_3288_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0___boxed(lean_object* v_as_3289_, lean_object* v_i_3290_, lean_object* v_a_3291_){
_start:
{
lean_object* v_res_3292_; 
v_res_3292_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__0(v_as_3289_, v_i_3290_, v_a_3291_);
lean_dec_ref(v_as_3289_);
return v_res_3292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2(lean_object* v_as_3293_, lean_object* v_i_3294_, lean_object* v_a_3295_){
_start:
{
lean_object* v___x_3296_; 
v___x_3296_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___redArg(v_as_3293_, v_i_3294_);
return v___x_3296_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2___boxed(lean_object* v_as_3297_, lean_object* v_i_3298_, lean_object* v_a_3299_){
_start:
{
lean_object* v_res_3300_; 
v_res_3300_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0_spec__1_spec__2(v_as_3297_, v_i_3298_, v_a_3299_);
lean_dec_ref(v_as_3297_);
return v_res_3300_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprVersoModuleDocs___lam__0(lean_object* v___x_3307_, lean_object* v_v_3308_, lean_object* v_x_3309_){
_start:
{
lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; uint8_t v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; 
v___x_3310_ = lean_obj_once(&l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3, &l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3_once, _init_l_Lean_Doc_instReprInline_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__2_spec__4___closed__3);
v___x_3311_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__11));
v___x_3312_ = lean_box(1);
v___x_3313_ = ((lean_object*)(l_Lean_instReprVersoModuleDocs___lam__0___closed__2));
v___x_3314_ = l_Lean_PersistentArray_toArray___redArg(v_v_3308_);
v___x_3315_ = l_Array_repr___redArg(v___x_3307_, v___x_3314_);
v___x_3316_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3316_, 0, v___x_3313_);
lean_ctor_set(v___x_3316_, 1, v___x_3315_);
v___x_3317_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3317_, 0, v___x_3310_);
lean_ctor_set(v___x_3317_, 1, v___x_3316_);
v___x_3318_ = 0;
v___x_3319_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3319_, 0, v___x_3317_);
lean_ctor_set_uint8(v___x_3319_, sizeof(void*)*1, v___x_3318_);
lean_inc_ref(v___x_3319_);
v___x_3320_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3320_, 0, v___x_3311_);
lean_ctor_set(v___x_3320_, 1, v___x_3319_);
v___x_3321_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3321_, 0, v___x_3320_);
lean_ctor_set(v___x_3321_, 1, v___x_3312_);
v___x_3322_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3322_, 0, v___x_3321_);
lean_ctor_set(v___x_3322_, 1, v___x_3319_);
v___x_3323_ = ((lean_object*)(l_Lean_Doc_instReprListItem_repr___at___00Array_repr___at___00Lean_Doc_instReprBlock_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__0_spec__0_spec__3_spec__7___redArg___closed__12));
v___x_3324_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3324_, 0, v___x_3322_);
lean_ctor_set(v___x_3324_, 1, v___x_3323_);
v___x_3325_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3325_, 0, v___x_3310_);
lean_ctor_set(v___x_3325_, 1, v___x_3324_);
v___x_3326_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3326_, 0, v___x_3325_);
lean_ctor_set_uint8(v___x_3326_, sizeof(void*)*1, v___x_3318_);
return v___x_3326_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprVersoModuleDocs___lam__0___boxed(lean_object* v___x_3327_, lean_object* v_v_3328_, lean_object* v_x_3329_){
_start:
{
lean_object* v_res_3330_; 
v_res_3330_ = l_Lean_instReprVersoModuleDocs___lam__0(v___x_3327_, v_v_3328_, v_x_3329_);
lean_dec(v_x_3329_);
lean_dec_ref(v_v_3328_);
return v_res_3330_;
}
}
LEAN_EXPORT uint8_t l_Lean_VersoModuleDocs_isEmpty(lean_object* v_docs_3334_){
_start:
{
uint8_t v___x_3335_; 
v___x_3335_ = l_Lean_PersistentArray_isEmpty___redArg(v_docs_3334_);
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_isEmpty___boxed(lean_object* v_docs_3336_){
_start:
{
uint8_t v_res_3337_; lean_object* v_r_3338_; 
v_res_3337_ = l_Lean_VersoModuleDocs_isEmpty(v_docs_3336_);
lean_dec_ref(v_docs_3336_);
v_r_3338_ = lean_box(v_res_3337_);
return v_r_3338_;
}
}
LEAN_EXPORT uint8_t l_Lean_VersoModuleDocs_canAdd(lean_object* v_docs_3339_, lean_object* v_snippet_3340_){
_start:
{
lean_object* v___x_3341_; 
v___x_3341_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0(v_docs_3339_);
if (lean_obj_tag(v___x_3341_) == 1)
{
lean_object* v_val_3342_; uint8_t v___x_3343_; 
v_val_3342_ = lean_ctor_get(v___x_3341_, 0);
lean_inc(v_val_3342_);
lean_dec_ref_known(v___x_3341_, 1);
v___x_3343_ = l_Lean_VersoModuleDocs_Snippet_canNestIn(v_val_3342_, v_snippet_3340_);
lean_dec(v_val_3342_);
return v___x_3343_;
}
else
{
uint8_t v___x_3344_; 
lean_dec(v___x_3341_);
v___x_3344_ = 1;
return v___x_3344_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_canAdd___boxed(lean_object* v_docs_3345_, lean_object* v_snippet_3346_){
_start:
{
uint8_t v_res_3347_; lean_object* v_r_3348_; 
v_res_3347_ = l_Lean_VersoModuleDocs_canAdd(v_docs_3345_, v_snippet_3346_);
lean_dec_ref(v_snippet_3346_);
lean_dec_ref(v_docs_3345_);
v_r_3348_ = lean_box(v_res_3347_);
return v_r_3348_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_VersoModuleDocs_add(lean_object* v_docs_3352_, lean_object* v_snippet_3353_){
_start:
{
uint8_t v___x_3354_; 
v___x_3354_ = l_Lean_VersoModuleDocs_canAdd(v_docs_3352_, v_snippet_3353_);
if (v___x_3354_ == 0)
{
lean_object* v___x_3355_; 
lean_dec_ref(v_snippet_3353_);
lean_dec_ref(v_docs_3352_);
v___x_3355_ = ((lean_object*)(l_Lean_VersoModuleDocs_add___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3355_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3355_);
lean_dec_ref(v___x_3355_);
return _res;
}
else
{
lean_object* v___x_3356_; uint8_t v_tag_3357_; 
v___x_3356_ = l_Lean_PersistentArray_push___redArg(v_docs_3352_, v_snippet_3353_);
v_tag_3357_ = 1;
struct lean_results_1 _res = {v___x_3356_, v_tag_3357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_add___boxed(lean_object* v_docs_3358_, lean_object* v_snippet_3359_){
_start:
{
lean_object* v_res_3360_; 
{
struct lean_results_1 _res = l_Lean_VersoModuleDocs_add(v_docs_3358_, v_snippet_3359_);
v_res_3360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3360_, 0, _res.v0);
}
return v_res_3360_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_VersoModuleDocs_add_x21_spec__0(lean_object* v_msg_3361_){
_start:
{
lean_object* v___x_3362_; lean_object* v___x_3363_; 
v___x_3362_ = l_Lean_instInhabitedVersoModuleDocs_default;
v___x_3363_ = lean_panic_fn_borrowed(v___x_3362_, v_msg_3361_);
return v___x_3363_;
}
}
static lean_object* _init_l_Lean_VersoModuleDocs_add_x21___closed__2(void){
_start:
{
lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; 
v___x_3366_ = ((lean_object*)(l_Lean_VersoModuleDocs_add___closed__0));
v___x_3367_ = lean_unsigned_to_nat(4u);
v___x_3368_ = lean_unsigned_to_nat(367u);
v___x_3369_ = ((lean_object*)(l_Lean_VersoModuleDocs_add_x21___closed__1));
v___x_3370_ = ((lean_object*)(l_Lean_VersoModuleDocs_add_x21___closed__0));
v___x_3371_ = l_mkPanicMessageWithDecl(v___x_3370_, v___x_3369_, v___x_3368_, v___x_3367_, v___x_3366_);
return v___x_3371_;
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_add_x21(lean_object* v_docs_3372_, lean_object* v_snippet_3373_){
_start:
{
lean_object* v___x_3374_; 
v___x_3374_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0(v_docs_3372_);
if (lean_obj_tag(v___x_3374_) == 1)
{
lean_object* v_val_3375_; uint8_t v___x_3376_; 
v_val_3375_ = lean_ctor_get(v___x_3374_, 0);
lean_inc(v_val_3375_);
lean_dec_ref_known(v___x_3374_, 1);
v___x_3376_ = l_Lean_VersoModuleDocs_Snippet_canNestIn(v_val_3375_, v_snippet_3373_);
lean_dec(v_val_3375_);
if (v___x_3376_ == 0)
{
lean_object* v___x_3377_; lean_object* v___x_3378_; 
lean_dec_ref(v_snippet_3373_);
lean_dec_ref(v_docs_3372_);
v___x_3377_ = lean_obj_once(&l_Lean_VersoModuleDocs_add_x21___closed__2, &l_Lean_VersoModuleDocs_add_x21___closed__2_once, _init_l_Lean_VersoModuleDocs_add_x21___closed__2);
v___x_3378_ = l_panic___at___00Lean_VersoModuleDocs_add_x21_spec__0(v___x_3377_);
return v___x_3378_;
}
else
{
lean_object* v___x_3379_; 
v___x_3379_ = l_Lean_PersistentArray_push___redArg(v_docs_3372_, v_snippet_3373_);
return v___x_3379_;
}
}
else
{
lean_object* v___x_3380_; 
lean_dec(v___x_3374_);
v___x_3380_ = l_Lean_PersistentArray_push___redArg(v_docs_3372_, v_snippet_3373_);
return v___x_3380_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_level(lean_object* v_ctx_3381_){
_start:
{
lean_object* v_context_3382_; lean_object* v___x_3383_; 
v_context_3382_ = lean_ctor_get(v_ctx_3381_, 2);
v___x_3383_ = lean_array_get_size(v_context_3382_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_level___boxed(lean_object* v_ctx_3384_){
_start:
{
lean_object* v_res_3385_; 
v_res_3385_ = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_level(v_ctx_3384_);
lean_dec_ref(v_ctx_3384_);
return v_res_3385_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close(lean_object* v_ctx_3389_){
_start:
{
lean_object* v_content_3390_; lean_object* v_priorParts_3391_; lean_object* v_context_3392_; lean_object* v___x_3394_; uint8_t v_isShared_3395_; uint8_t v_isSharedCheck_3415_; 
v_content_3390_ = lean_ctor_get(v_ctx_3389_, 0);
v_priorParts_3391_ = lean_ctor_get(v_ctx_3389_, 1);
v_context_3392_ = lean_ctor_get(v_ctx_3389_, 2);
v_isSharedCheck_3415_ = !lean_is_exclusive(v_ctx_3389_);
if (v_isSharedCheck_3415_ == 0)
{
v___x_3394_ = v_ctx_3389_;
v_isShared_3395_ = v_isSharedCheck_3415_;
goto v_resetjp_3393_;
}
else
{
lean_inc(v_context_3392_);
lean_inc(v_priorParts_3391_);
lean_inc(v_content_3390_);
lean_dec(v_ctx_3389_);
v___x_3394_ = lean_box(0);
v_isShared_3395_ = v_isSharedCheck_3415_;
goto v_resetjp_3393_;
}
v_resetjp_3393_:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; uint8_t v___x_3398_; 
v___x_3396_ = lean_array_get_size(v_context_3392_);
v___x_3397_ = lean_unsigned_to_nat(0u);
v___x_3398_ = lean_nat_dec_eq(v___x_3396_, v___x_3397_);
if (v___x_3398_ == 0)
{
lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v_last_3401_; lean_object* v_content_3402_; lean_object* v_priorParts_3403_; lean_object* v_titleString_3404_; lean_object* v_title_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3411_; 
v___x_3399_ = lean_unsigned_to_nat(1u);
v___x_3400_ = lean_nat_sub(v___x_3396_, v___x_3399_);
v_last_3401_ = lean_array_fget_borrowed(v_context_3392_, v___x_3400_);
lean_dec(v___x_3400_);
v_content_3402_ = lean_ctor_get(v_last_3401_, 0);
lean_inc_ref(v_content_3402_);
v_priorParts_3403_ = lean_ctor_get(v_last_3401_, 1);
v_titleString_3404_ = lean_ctor_get(v_last_3401_, 2);
v_title_3405_ = lean_ctor_get(v_last_3401_, 3);
v___x_3406_ = lean_box(0);
lean_inc_ref(v_titleString_3404_);
lean_inc_ref(v_title_3405_);
v___x_3407_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3407_, 0, v_title_3405_);
lean_ctor_set(v___x_3407_, 1, v_titleString_3404_);
lean_ctor_set(v___x_3407_, 2, v___x_3406_);
lean_ctor_set(v___x_3407_, 3, v_content_3390_);
lean_ctor_set(v___x_3407_, 4, v_priorParts_3391_);
lean_inc_ref(v_priorParts_3403_);
v___x_3408_ = lean_array_push(v_priorParts_3403_, v___x_3407_);
v___x_3409_ = lean_array_pop(v_context_3392_);
if (v_isShared_3395_ == 0)
{
lean_ctor_set(v___x_3394_, 2, v___x_3409_);
lean_ctor_set(v___x_3394_, 1, v___x_3408_);
lean_ctor_set(v___x_3394_, 0, v_content_3402_);
v___x_3411_ = v___x_3394_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3413_; 
v_reuseFailAlloc_3413_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3413_, 0, v_content_3402_);
lean_ctor_set(v_reuseFailAlloc_3413_, 1, v___x_3408_);
lean_ctor_set(v_reuseFailAlloc_3413_, 2, v___x_3409_);
v___x_3411_ = v_reuseFailAlloc_3413_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
uint8_t v_tag_3412_; 
v_tag_3412_ = 1;
struct lean_results_1 _res = {v___x_3411_, v_tag_3412_};
return _res;
}
}
else
{
lean_object* v___x_3414_; 
lean_del_object(v___x_3394_);
lean_dec_ref(v_context_3392_);
lean_dec_ref(v_priorParts_3391_);
lean_dec_ref(v_content_3390_);
v___x_3414_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3414_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3414_);
lean_dec_ref(v___x_3414_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close___boxed(lean_object* v_ctx_3416_){
_start:
{
lean_object* v_res_3417_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close(v_ctx_3416_);
v_res_3417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3417_, 0, _res.v0);
}
return v_res_3417_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_closeAll(lean_object* v_ctx_3418_){
_start:
{
lean_object* v_context_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; uint8_t v___x_3422_; 
v_context_3419_ = lean_ctor_get(v_ctx_3418_, 2);
v___x_3420_ = lean_array_get_size(v_context_3419_);
v___x_3421_ = lean_unsigned_to_nat(0u);
v___x_3422_ = lean_nat_dec_eq(v___x_3420_, v___x_3421_);
if (v___x_3422_ == 0)
{
lean_object* v___y_3423_; uint8_t v___y_3424_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close(v_ctx_3418_);
v___y_3423_ = _res.v0;
v___y_3424_ = _res.v1;
}
if (v___y_3424_ == 0)
{
struct lean_results_1 _res = {v___y_3423_, v___y_3424_};
return _res;
}
else
{
v_ctx_3418_ = v___y_3423_;
goto _start;
}
}
else
{
uint8_t v_tag_3427_; 
v_tag_3427_ = 1;
struct lean_results_1 _res = {v_ctx_3418_, v_tag_3427_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_closeAll___boxed(lean_object* v_ctx_3428_){
_start:
{
lean_object* v_res_3429_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_closeAll(v_ctx_3428_);
v_res_3429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3429_, 0, _res.v0);
}
return v_res_3429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart(lean_object* v_ctx_3432_, lean_object* v_partLevel_3433_, lean_object* v_part_3434_){
_start:
{
lean_object* v___x_3435_; uint8_t v___x_3436_; 
v___x_3435_ = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_level(v_ctx_3432_);
v___x_3436_ = lean_nat_dec_lt(v___x_3435_, v_partLevel_3433_);
if (v___x_3436_ == 0)
{
uint8_t v___x_3437_; 
v___x_3437_ = lean_nat_dec_eq(v_partLevel_3433_, v___x_3435_);
lean_dec(v___x_3435_);
if (v___x_3437_ == 0)
{
lean_object* v___y_3438_; uint8_t v___y_3439_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_close(v_ctx_3432_);
v___y_3438_ = _res.v0;
v___y_3439_ = _res.v1;
}
if (v___y_3439_ == 0)
{
lean_dec_ref(v_part_3434_);
struct lean_results_1 _res = {v___y_3438_, v___y_3439_};
return _res;
}
else
{
v_ctx_3432_ = v___y_3438_;
goto _start;
}
}
else
{
lean_object* v_content_3442_; lean_object* v_priorParts_3443_; lean_object* v_context_3444_; lean_object* v___x_3446_; uint8_t v_isShared_3447_; uint8_t v_isSharedCheck_3453_; 
v_content_3442_ = lean_ctor_get(v_ctx_3432_, 0);
v_priorParts_3443_ = lean_ctor_get(v_ctx_3432_, 1);
v_context_3444_ = lean_ctor_get(v_ctx_3432_, 2);
v_isSharedCheck_3453_ = !lean_is_exclusive(v_ctx_3432_);
if (v_isSharedCheck_3453_ == 0)
{
v___x_3446_ = v_ctx_3432_;
v_isShared_3447_ = v_isSharedCheck_3453_;
goto v_resetjp_3445_;
}
else
{
lean_inc(v_context_3444_);
lean_inc(v_priorParts_3443_);
lean_inc(v_content_3442_);
lean_dec(v_ctx_3432_);
v___x_3446_ = lean_box(0);
v_isShared_3447_ = v_isSharedCheck_3453_;
goto v_resetjp_3445_;
}
v_resetjp_3445_:
{
lean_object* v___x_3448_; lean_object* v___x_3450_; 
v___x_3448_ = lean_array_push(v_priorParts_3443_, v_part_3434_);
if (v_isShared_3447_ == 0)
{
lean_ctor_set(v___x_3446_, 1, v___x_3448_);
v___x_3450_ = v___x_3446_;
goto v_reusejp_3449_;
}
else
{
lean_object* v_reuseFailAlloc_3452_; 
v_reuseFailAlloc_3452_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3452_, 0, v_content_3442_);
lean_ctor_set(v_reuseFailAlloc_3452_, 1, v___x_3448_);
lean_ctor_set(v_reuseFailAlloc_3452_, 2, v_context_3444_);
v___x_3450_ = v_reuseFailAlloc_3452_;
goto v_reusejp_3449_;
}
v_reusejp_3449_:
{
uint8_t v_tag_3451_; 
v_tag_3451_ = 1;
struct lean_results_1 _res = {v___x_3450_, v_tag_3451_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; uint8_t v_tag_3461_; 
lean_dec_ref(v_part_3434_);
lean_dec_ref(v_ctx_3432_);
v___x_3454_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___closed__0));
v___x_3455_ = l_Nat_reprFast(v___x_3435_);
lean_dec(v___x_3435_);
v___x_3456_ = lean_string_append(v___x_3454_, v___x_3455_);
lean_dec_ref(v___x_3455_);
v___x_3457_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___closed__1));
v___x_3458_ = lean_string_append(v___x_3456_, v___x_3457_);
v___x_3459_ = l_Nat_reprFast(v_partLevel_3433_);
v___x_3460_ = lean_string_append(v___x_3458_, v___x_3459_);
lean_dec_ref(v___x_3459_);
v_tag_3461_ = 0;
struct lean_results_1 _res = {v___x_3460_, v_tag_3461_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart___boxed(lean_object* v_ctx_3462_, lean_object* v_partLevel_3463_, lean_object* v_part_3464_){
_start:
{
lean_object* v_res_3465_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart(v_ctx_3462_, v_partLevel_3463_, v_part_3464_);
v_res_3465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3465_, 0, _res.v0);
}
lean_dec(v_partLevel_3463_);
return v_res_3465_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks(lean_object* v_ctx_3469_, lean_object* v_blocks_3470_){
_start:
{
lean_object* v_content_3471_; lean_object* v_priorParts_3472_; lean_object* v_context_3473_; lean_object* v___x_3475_; uint8_t v_isShared_3476_; uint8_t v_isSharedCheck_3486_; 
v_content_3471_ = lean_ctor_get(v_ctx_3469_, 0);
v_priorParts_3472_ = lean_ctor_get(v_ctx_3469_, 1);
v_context_3473_ = lean_ctor_get(v_ctx_3469_, 2);
v_isSharedCheck_3486_ = !lean_is_exclusive(v_ctx_3469_);
if (v_isSharedCheck_3486_ == 0)
{
v___x_3475_ = v_ctx_3469_;
v_isShared_3476_ = v_isSharedCheck_3486_;
goto v_resetjp_3474_;
}
else
{
lean_inc(v_context_3473_);
lean_inc(v_priorParts_3472_);
lean_inc(v_content_3471_);
lean_dec(v_ctx_3469_);
v___x_3475_ = lean_box(0);
v_isShared_3476_ = v_isSharedCheck_3486_;
goto v_resetjp_3474_;
}
v_resetjp_3474_:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; uint8_t v___x_3479_; 
v___x_3477_ = lean_array_get_size(v_priorParts_3472_);
v___x_3478_ = lean_unsigned_to_nat(0u);
v___x_3479_ = lean_nat_dec_eq(v___x_3477_, v___x_3478_);
if (v___x_3479_ == 0)
{
lean_object* v___x_3480_; 
lean_del_object(v___x_3475_);
lean_dec_ref(v_context_3473_);
lean_dec_ref(v_priorParts_3472_);
lean_dec_ref(v_content_3471_);
v___x_3480_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3480_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3480_);
lean_dec_ref(v___x_3480_);
return _res;
}
else
{
lean_object* v___x_3481_; lean_object* v___x_3483_; 
v___x_3481_ = l_Array_append___redArg(v_content_3471_, v_blocks_3470_);
if (v_isShared_3476_ == 0)
{
lean_ctor_set(v___x_3475_, 0, v___x_3481_);
v___x_3483_ = v___x_3475_;
goto v_reusejp_3482_;
}
else
{
lean_object* v_reuseFailAlloc_3485_; 
v_reuseFailAlloc_3485_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3485_, 0, v___x_3481_);
lean_ctor_set(v_reuseFailAlloc_3485_, 1, v_priorParts_3472_);
lean_ctor_set(v_reuseFailAlloc_3485_, 2, v_context_3473_);
v___x_3483_ = v_reuseFailAlloc_3485_;
goto v_reusejp_3482_;
}
v_reusejp_3482_:
{
uint8_t v_tag_3484_; 
v_tag_3484_ = 1;
struct lean_results_1 _res = {v___x_3483_, v_tag_3484_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks___boxed(lean_object* v_ctx_3487_, lean_object* v_blocks_3488_){
_start:
{
lean_object* v_res_3489_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks(v_ctx_3487_, v_blocks_3488_);
v_res_3489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3489_, 0, _res.v0);
}
lean_dec_ref(v_blocks_3488_);
return v_res_3489_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet_spec__0(lean_object* v_as_3490_, size_t v_sz_3491_, size_t v_i_3492_, lean_object* v_b_3493_){
_start:
{
uint8_t v___x_3494_; 
v___x_3494_ = lean_usize_dec_lt(v_i_3492_, v_sz_3491_);
if (v___x_3494_ == 0)
{
uint8_t v_tag_3495_; 
v_tag_3495_ = 1;
struct lean_results_1 _res = {v_b_3493_, v_tag_3495_};
return _res;
}
else
{
lean_object* v_a_3496_; lean_object* v_snd_3497_; lean_object* v_fst_3498_; lean_object* v_snd_3499_; lean_object* v___y_3500_; uint8_t v___y_3501_; 
v_a_3496_ = lean_array_uget_borrowed(v_as_3490_, v_i_3492_);
v_snd_3497_ = lean_ctor_get(v_a_3496_, 1);
v_fst_3498_ = lean_ctor_get(v_a_3496_, 0);
v_snd_3499_ = lean_ctor_get(v_snd_3497_, 1);
lean_inc(v_snd_3499_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addPart(v_b_3493_, v_fst_3498_, v_snd_3499_);
v___y_3500_ = _res.v0;
v___y_3501_ = _res.v1;
}
if (v___y_3501_ == 0)
{
struct lean_results_1 _res = {v___y_3500_, v___y_3501_};
return _res;
}
else
{
size_t v___x_3502_; size_t v___x_3503_; 
v___x_3502_ = ((size_t)1ULL);
v___x_3503_ = lean_usize_add(v_i_3492_, v___x_3502_);
v_i_3492_ = v___x_3503_;
v_b_3493_ = v___y_3500_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet_spec__0___boxed(lean_object* v_as_3506_, lean_object* v_sz_3507_, lean_object* v_i_3508_, lean_object* v_b_3509_){
_start:
{
size_t v_sz_boxed_3510_; size_t v_i_boxed_3511_; lean_object* v_res_3512_; 
v_sz_boxed_3510_ = lean_unbox_usize(v_sz_3507_);
lean_dec(v_sz_3507_);
v_i_boxed_3511_ = lean_unbox_usize(v_i_3508_);
lean_dec(v_i_3508_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet_spec__0(v_as_3506_, v_sz_boxed_3510_, v_i_boxed_3511_, v_b_3509_);
v_res_3512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3512_, 0, _res.v0);
}
lean_dec_ref(v_as_3506_);
return v_res_3512_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet(lean_object* v_ctx_3513_, lean_object* v_snippet_3514_){
_start:
{
lean_object* v_text_3515_; lean_object* v_sections_3516_; lean_object* v___y_3517_; uint8_t v___y_3518_; 
v_text_3515_ = lean_ctor_get(v_snippet_3514_, 0);
v_sections_3516_ = lean_ctor_get(v_snippet_3514_, 1);
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addBlocks(v_ctx_3513_, v_text_3515_);
v___y_3517_ = _res.v0;
v___y_3518_ = _res.v1;
}
if (v___y_3518_ == 0)
{
struct lean_results_1 _res = {v___y_3517_, v___y_3518_};
return _res;
}
else
{
size_t v_sz_3519_; size_t v___x_3520_; 
v_sz_3519_ = lean_array_size(v_sections_3516_);
v___x_3520_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet_spec__0(v_sections_3516_, v_sz_3519_, v___x_3520_, v___y_3517_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet___boxed(lean_object* v_ctx_3523_, lean_object* v_snippet_3524_){
_start:
{
lean_object* v_res_3525_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet(v_ctx_3523_, v_snippet_3524_);
v_res_3525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3525_, 0, _res.v0);
}
lean_dec_ref(v_snippet_3524_);
return v_res_3525_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1_spec__4(lean_object* v_as_3526_, size_t v_sz_3527_, size_t v_i_3528_, lean_object* v_b_3529_){
_start:
{
uint8_t v___x_3530_; 
v___x_3530_ = lean_usize_dec_lt(v_i_3528_, v_sz_3527_);
if (v___x_3530_ == 0)
{
uint8_t v_tag_3531_; 
v_tag_3531_ = 1;
struct lean_results_1 _res = {v_b_3529_, v_tag_3531_};
return _res;
}
else
{
lean_object* v_snd_3532_; lean_object* v___x_3534_; uint8_t v_isShared_3535_; uint8_t v_isSharedCheck_3548_; 
v_snd_3532_ = lean_ctor_get(v_b_3529_, 1);
v_isSharedCheck_3548_ = !lean_is_exclusive(v_b_3529_);
if (v_isSharedCheck_3548_ == 0)
{
lean_object* v_unused_3549_; 
v_unused_3549_ = lean_ctor_get(v_b_3529_, 0);
lean_dec(v_unused_3549_);
v___x_3534_ = v_b_3529_;
v_isShared_3535_ = v_isSharedCheck_3548_;
goto v_resetjp_3533_;
}
else
{
lean_inc(v_snd_3532_);
lean_dec(v_b_3529_);
v___x_3534_ = lean_box(0);
v_isShared_3535_ = v_isSharedCheck_3548_;
goto v_resetjp_3533_;
}
v_resetjp_3533_:
{
lean_object* v_a_3536_; lean_object* v___y_3537_; uint8_t v___y_3538_; 
v_a_3536_ = lean_array_uget_borrowed(v_as_3526_, v_i_3528_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet(v_snd_3532_, v_a_3536_);
v___y_3537_ = _res.v0;
v___y_3538_ = _res.v1;
}
if (v___y_3538_ == 0)
{
uint8_t v_tag_3539_; 
lean_del_object(v___x_3534_);
v_tag_3539_ = 0;
struct lean_results_1 _res = {v___y_3537_, v_tag_3539_};
return _res;
}
else
{
lean_object* v___x_3540_; lean_object* v___x_3542_; 
v___x_3540_ = lean_box(0);
if (v_isShared_3535_ == 0)
{
lean_ctor_set(v___x_3534_, 1, v___y_3537_);
lean_ctor_set(v___x_3534_, 0, v___x_3540_);
v___x_3542_ = v___x_3534_;
goto v_reusejp_3541_;
}
else
{
lean_object* v_reuseFailAlloc_3547_; 
v_reuseFailAlloc_3547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3547_, 0, v___x_3540_);
lean_ctor_set(v_reuseFailAlloc_3547_, 1, v___y_3537_);
v___x_3542_ = v_reuseFailAlloc_3547_;
goto v_reusejp_3541_;
}
v_reusejp_3541_:
{
size_t v___x_3543_; size_t v___x_3544_; 
v___x_3543_ = ((size_t)1ULL);
v___x_3544_ = lean_usize_add(v_i_3528_, v___x_3543_);
v_i_3528_ = v___x_3544_;
v_b_3529_ = v___x_3542_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1_spec__4___boxed(lean_object* v_as_3550_, lean_object* v_sz_3551_, lean_object* v_i_3552_, lean_object* v_b_3553_){
_start:
{
size_t v_sz_boxed_3554_; size_t v_i_boxed_3555_; lean_object* v_res_3556_; 
v_sz_boxed_3554_ = lean_unbox_usize(v_sz_3551_);
lean_dec(v_sz_3551_);
v_i_boxed_3555_ = lean_unbox_usize(v_i_3552_);
lean_dec(v_i_3552_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1_spec__4(v_as_3550_, v_sz_boxed_3554_, v_i_boxed_3555_, v_b_3553_);
v_res_3556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3556_, 0, _res.v0);
}
lean_dec_ref(v_as_3550_);
return v_res_3556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1(lean_object* v_as_3557_, size_t v_sz_3558_, size_t v_i_3559_, lean_object* v_b_3560_){
_start:
{
uint8_t v___x_3561_; 
v___x_3561_ = lean_usize_dec_lt(v_i_3559_, v_sz_3558_);
if (v___x_3561_ == 0)
{
uint8_t v_tag_3562_; 
v_tag_3562_ = 1;
struct lean_results_1 _res = {v_b_3560_, v_tag_3562_};
return _res;
}
else
{
lean_object* v_snd_3563_; lean_object* v___x_3565_; uint8_t v_isShared_3566_; uint8_t v_isSharedCheck_3579_; 
v_snd_3563_ = lean_ctor_get(v_b_3560_, 1);
v_isSharedCheck_3579_ = !lean_is_exclusive(v_b_3560_);
if (v_isSharedCheck_3579_ == 0)
{
lean_object* v_unused_3580_; 
v_unused_3580_ = lean_ctor_get(v_b_3560_, 0);
lean_dec(v_unused_3580_);
v___x_3565_ = v_b_3560_;
v_isShared_3566_ = v_isSharedCheck_3579_;
goto v_resetjp_3564_;
}
else
{
lean_inc(v_snd_3563_);
lean_dec(v_b_3560_);
v___x_3565_ = lean_box(0);
v_isShared_3566_ = v_isSharedCheck_3579_;
goto v_resetjp_3564_;
}
v_resetjp_3564_:
{
lean_object* v_a_3567_; lean_object* v___y_3568_; uint8_t v___y_3569_; 
v_a_3567_ = lean_array_uget_borrowed(v_as_3557_, v_i_3559_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet(v_snd_3563_, v_a_3567_);
v___y_3568_ = _res.v0;
v___y_3569_ = _res.v1;
}
if (v___y_3569_ == 0)
{
uint8_t v_tag_3570_; 
lean_del_object(v___x_3565_);
v_tag_3570_ = 0;
struct lean_results_1 _res = {v___y_3568_, v_tag_3570_};
return _res;
}
else
{
lean_object* v___x_3571_; lean_object* v___x_3573_; 
v___x_3571_ = lean_box(0);
if (v_isShared_3566_ == 0)
{
lean_ctor_set(v___x_3565_, 1, v___y_3568_);
lean_ctor_set(v___x_3565_, 0, v___x_3571_);
v___x_3573_ = v___x_3565_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3578_; 
v_reuseFailAlloc_3578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3578_, 0, v___x_3571_);
lean_ctor_set(v_reuseFailAlloc_3578_, 1, v___y_3568_);
v___x_3573_ = v_reuseFailAlloc_3578_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
size_t v___x_3574_; size_t v___x_3575_; 
v___x_3574_ = ((size_t)1ULL);
v___x_3575_ = lean_usize_add(v_i_3559_, v___x_3574_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1_spec__4(v_as_3557_, v_sz_3558_, v___x_3575_, v___x_3573_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1___boxed(lean_object* v_as_3581_, lean_object* v_sz_3582_, lean_object* v_i_3583_, lean_object* v_b_3584_){
_start:
{
size_t v_sz_boxed_3585_; size_t v_i_boxed_3586_; lean_object* v_res_3587_; 
v_sz_boxed_3585_ = lean_unbox_usize(v_sz_3582_);
lean_dec(v_sz_3582_);
v_i_boxed_3586_ = lean_unbox_usize(v_i_3583_);
lean_dec(v_i_3583_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1(v_as_3581_, v_sz_boxed_3585_, v_i_boxed_3586_, v_b_3584_);
v_res_3587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3587_, 0, _res.v0);
}
lean_dec_ref(v_as_3581_);
return v_res_3587_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2_spec__3(lean_object* v_as_3588_, size_t v_sz_3589_, size_t v_i_3590_, lean_object* v_b_3591_){
_start:
{
uint8_t v___x_3592_; 
v___x_3592_ = lean_usize_dec_lt(v_i_3590_, v_sz_3589_);
if (v___x_3592_ == 0)
{
uint8_t v_tag_3593_; 
v_tag_3593_ = 1;
struct lean_results_1 _res = {v_b_3591_, v_tag_3593_};
return _res;
}
else
{
lean_object* v_snd_3594_; lean_object* v___x_3596_; uint8_t v_isShared_3597_; uint8_t v_isSharedCheck_3610_; 
v_snd_3594_ = lean_ctor_get(v_b_3591_, 1);
v_isSharedCheck_3610_ = !lean_is_exclusive(v_b_3591_);
if (v_isSharedCheck_3610_ == 0)
{
lean_object* v_unused_3611_; 
v_unused_3611_ = lean_ctor_get(v_b_3591_, 0);
lean_dec(v_unused_3611_);
v___x_3596_ = v_b_3591_;
v_isShared_3597_ = v_isSharedCheck_3610_;
goto v_resetjp_3595_;
}
else
{
lean_inc(v_snd_3594_);
lean_dec(v_b_3591_);
v___x_3596_ = lean_box(0);
v_isShared_3597_ = v_isSharedCheck_3610_;
goto v_resetjp_3595_;
}
v_resetjp_3595_:
{
lean_object* v_a_3598_; lean_object* v___y_3599_; uint8_t v___y_3600_; 
v_a_3598_ = lean_array_uget_borrowed(v_as_3588_, v_i_3590_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet(v_snd_3594_, v_a_3598_);
v___y_3599_ = _res.v0;
v___y_3600_ = _res.v1;
}
if (v___y_3600_ == 0)
{
uint8_t v_tag_3601_; 
lean_del_object(v___x_3596_);
v_tag_3601_ = 0;
struct lean_results_1 _res = {v___y_3599_, v_tag_3601_};
return _res;
}
else
{
lean_object* v___x_3602_; lean_object* v___x_3604_; 
v___x_3602_ = lean_box(0);
if (v_isShared_3597_ == 0)
{
lean_ctor_set(v___x_3596_, 1, v___y_3599_);
lean_ctor_set(v___x_3596_, 0, v___x_3602_);
v___x_3604_ = v___x_3596_;
goto v_reusejp_3603_;
}
else
{
lean_object* v_reuseFailAlloc_3609_; 
v_reuseFailAlloc_3609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3609_, 0, v___x_3602_);
lean_ctor_set(v_reuseFailAlloc_3609_, 1, v___y_3599_);
v___x_3604_ = v_reuseFailAlloc_3609_;
goto v_reusejp_3603_;
}
v_reusejp_3603_:
{
size_t v___x_3605_; size_t v___x_3606_; 
v___x_3605_ = ((size_t)1ULL);
v___x_3606_ = lean_usize_add(v_i_3590_, v___x_3605_);
v_i_3590_ = v___x_3606_;
v_b_3591_ = v___x_3604_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_as_3612_, lean_object* v_sz_3613_, lean_object* v_i_3614_, lean_object* v_b_3615_){
_start:
{
size_t v_sz_boxed_3616_; size_t v_i_boxed_3617_; lean_object* v_res_3618_; 
v_sz_boxed_3616_ = lean_unbox_usize(v_sz_3613_);
lean_dec(v_sz_3613_);
v_i_boxed_3617_ = lean_unbox_usize(v_i_3614_);
lean_dec(v_i_3614_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2_spec__3(v_as_3612_, v_sz_boxed_3616_, v_i_boxed_3617_, v_b_3615_);
v_res_3618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3618_, 0, _res.v0);
}
lean_dec_ref(v_as_3612_);
return v_res_3618_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2(lean_object* v_as_3619_, size_t v_sz_3620_, size_t v_i_3621_, lean_object* v_b_3622_){
_start:
{
uint8_t v___x_3623_; 
v___x_3623_ = lean_usize_dec_lt(v_i_3621_, v_sz_3620_);
if (v___x_3623_ == 0)
{
uint8_t v_tag_3624_; 
v_tag_3624_ = 1;
struct lean_results_1 _res = {v_b_3622_, v_tag_3624_};
return _res;
}
else
{
lean_object* v_snd_3625_; lean_object* v___x_3627_; uint8_t v_isShared_3628_; uint8_t v_isSharedCheck_3641_; 
v_snd_3625_ = lean_ctor_get(v_b_3622_, 1);
v_isSharedCheck_3641_ = !lean_is_exclusive(v_b_3622_);
if (v_isSharedCheck_3641_ == 0)
{
lean_object* v_unused_3642_; 
v_unused_3642_ = lean_ctor_get(v_b_3622_, 0);
lean_dec(v_unused_3642_);
v___x_3627_ = v_b_3622_;
v_isShared_3628_ = v_isSharedCheck_3641_;
goto v_resetjp_3626_;
}
else
{
lean_inc(v_snd_3625_);
lean_dec(v_b_3622_);
v___x_3627_ = lean_box(0);
v_isShared_3628_ = v_isSharedCheck_3641_;
goto v_resetjp_3626_;
}
v_resetjp_3626_:
{
lean_object* v_a_3629_; lean_object* v___y_3630_; uint8_t v___y_3631_; 
v_a_3629_ = lean_array_uget_borrowed(v_as_3619_, v_i_3621_);
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_addSnippet(v_snd_3625_, v_a_3629_);
v___y_3630_ = _res.v0;
v___y_3631_ = _res.v1;
}
if (v___y_3631_ == 0)
{
uint8_t v_tag_3632_; 
lean_del_object(v___x_3627_);
v_tag_3632_ = 0;
struct lean_results_1 _res = {v___y_3630_, v_tag_3632_};
return _res;
}
else
{
lean_object* v___x_3633_; lean_object* v___x_3635_; 
v___x_3633_ = lean_box(0);
if (v_isShared_3628_ == 0)
{
lean_ctor_set(v___x_3627_, 1, v___y_3630_);
lean_ctor_set(v___x_3627_, 0, v___x_3633_);
v___x_3635_ = v___x_3627_;
goto v_reusejp_3634_;
}
else
{
lean_object* v_reuseFailAlloc_3640_; 
v_reuseFailAlloc_3640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3640_, 0, v___x_3633_);
lean_ctor_set(v_reuseFailAlloc_3640_, 1, v___y_3630_);
v___x_3635_ = v_reuseFailAlloc_3640_;
goto v_reusejp_3634_;
}
v_reusejp_3634_:
{
size_t v___x_3636_; size_t v___x_3637_; 
v___x_3636_ = ((size_t)1ULL);
v___x_3637_ = lean_usize_add(v_i_3621_, v___x_3636_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2_spec__3(v_as_3619_, v_sz_3620_, v___x_3637_, v___x_3635_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2___boxed(lean_object* v_as_3643_, lean_object* v_sz_3644_, lean_object* v_i_3645_, lean_object* v_b_3646_){
_start:
{
size_t v_sz_boxed_3647_; size_t v_i_boxed_3648_; lean_object* v_res_3649_; 
v_sz_boxed_3647_ = lean_unbox_usize(v_sz_3644_);
lean_dec(v_sz_3644_);
v_i_boxed_3648_ = lean_unbox_usize(v_i_3645_);
lean_dec(v_i_3645_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2(v_as_3643_, v_sz_boxed_3647_, v_i_boxed_3648_, v_b_3646_);
v_res_3649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3649_, 0, _res.v0);
}
lean_dec_ref(v_as_3643_);
return v_res_3649_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0(lean_object* v_init_3650_, lean_object* v_n_3651_, lean_object* v_b_3652_){
_start:
{
if (lean_ptr_tag(v_n_3651_) == 0)
{
lean_object* v_cs_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; size_t v_sz_3656_; size_t v___x_3657_; lean_object* v___y_3658_; uint8_t v___y_3659_; 
v_cs_3653_ = lean_ctor_get(v_n_3651_, 0);
v___x_3654_ = lean_box(0);
v___x_3655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3654_);
lean_ctor_set(v___x_3655_, 1, v_b_3652_);
v_sz_3656_ = lean_array_size(v_cs_3653_);
v___x_3657_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__1(v_init_3650_, v_cs_3653_, v_sz_3656_, v___x_3657_, v___x_3655_);
v___y_3658_ = _res.v0;
v___y_3659_ = _res.v1;
}
if (v___y_3659_ == 0)
{
uint8_t v_tag_3660_; 
v_tag_3660_ = 0;
struct lean_results_1 _res = {v___y_3658_, v_tag_3660_};
return _res;
}
else
{
lean_object* v_fst_3661_; 
v_fst_3661_ = lean_ctor_get(v___y_3658_, 0);
if (!lean_is_scalar(v_fst_3661_))
{
lean_object* v_val_3665_; uint8_t v_tag_3666_; 
lean_inc_ref(v_fst_3661_);
lean_dec(v___y_3658_);
v_val_3665_ = lean_ctor_get(v_fst_3661_, 0);
lean_inc(v_val_3665_);
lean_dec_ref_known(v_fst_3661_, 1);
v_tag_3666_ = 1;
struct lean_results_1 _res = {v_val_3665_, v_tag_3666_};
return _res;
}
else
{
lean_object* v_snd_3662_; lean_object* v___x_3663_; uint8_t v_tag_3664_; 
v_snd_3662_ = lean_ctor_get(v___y_3658_, 1);
lean_inc(v_snd_3662_);
lean_dec(v___y_3658_);
v___x_3663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3663_, 0, v_snd_3662_);
v_tag_3664_ = 1;
struct lean_results_1 _res = {v___x_3663_, v_tag_3664_};
return _res;
}
}
}
else
{
lean_object* v_vs_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; size_t v_sz_3670_; size_t v___x_3671_; lean_object* v___y_3672_; uint8_t v___y_3673_; 
v_vs_3667_ = lean_ctor_get(v_n_3651_, 0);
v___x_3668_ = lean_box(0);
v___x_3669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3669_, 0, v___x_3668_);
lean_ctor_set(v___x_3669_, 1, v_b_3652_);
v_sz_3670_ = lean_array_size(v_vs_3667_);
v___x_3671_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__2(v_vs_3667_, v_sz_3670_, v___x_3671_, v___x_3669_);
v___y_3672_ = _res.v0;
v___y_3673_ = _res.v1;
}
if (v___y_3673_ == 0)
{
uint8_t v_tag_3674_; 
v_tag_3674_ = 0;
struct lean_results_1 _res = {v___y_3672_, v_tag_3674_};
return _res;
}
else
{
lean_object* v_fst_3675_; 
v_fst_3675_ = lean_ctor_get(v___y_3672_, 0);
if (!lean_is_scalar(v_fst_3675_))
{
lean_object* v_val_3679_; uint8_t v_tag_3680_; 
lean_inc_ref(v_fst_3675_);
lean_dec(v___y_3672_);
v_val_3679_ = lean_ctor_get(v_fst_3675_, 0);
lean_inc(v_val_3679_);
lean_dec_ref_known(v_fst_3675_, 1);
v_tag_3680_ = 1;
struct lean_results_1 _res = {v_val_3679_, v_tag_3680_};
return _res;
}
else
{
lean_object* v_snd_3676_; lean_object* v___x_3677_; uint8_t v_tag_3678_; 
v_snd_3676_ = lean_ctor_get(v___y_3672_, 1);
lean_inc(v_snd_3676_);
lean_dec(v___y_3672_);
v___x_3677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3677_, 0, v_snd_3676_);
v_tag_3678_ = 1;
struct lean_results_1 _res = {v___x_3677_, v_tag_3678_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__1(lean_object* v_init_3681_, lean_object* v_as_3682_, size_t v_sz_3683_, size_t v_i_3684_, lean_object* v_b_3685_){
_start:
{
uint8_t v___x_3686_; 
v___x_3686_ = lean_usize_dec_lt(v_i_3684_, v_sz_3683_);
if (v___x_3686_ == 0)
{
uint8_t v_tag_3687_; 
v_tag_3687_ = 1;
struct lean_results_1 _res = {v_b_3685_, v_tag_3687_};
return _res;
}
else
{
lean_object* v_snd_3688_; lean_object* v___x_3690_; uint8_t v_isShared_3691_; uint8_t v_isSharedCheck_3710_; 
v_snd_3688_ = lean_ctor_get(v_b_3685_, 1);
v_isSharedCheck_3710_ = !lean_is_exclusive(v_b_3685_);
if (v_isSharedCheck_3710_ == 0)
{
lean_object* v_unused_3711_; 
v_unused_3711_ = lean_ctor_get(v_b_3685_, 0);
lean_dec(v_unused_3711_);
v___x_3690_ = v_b_3685_;
v_isShared_3691_ = v_isSharedCheck_3710_;
goto v_resetjp_3689_;
}
else
{
lean_inc(v_snd_3688_);
lean_dec(v_b_3685_);
v___x_3690_ = lean_box(0);
v_isShared_3691_ = v_isSharedCheck_3710_;
goto v_resetjp_3689_;
}
v_resetjp_3689_:
{
lean_object* v_a_3692_; lean_object* v___y_3693_; uint8_t v___y_3694_; 
v_a_3692_ = lean_array_uget_borrowed(v_as_3682_, v_i_3684_);
lean_inc(v_snd_3688_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0(v_init_3681_, v_a_3692_, v_snd_3688_);
v___y_3693_ = _res.v0;
v___y_3694_ = _res.v1;
}
if (v___y_3694_ == 0)
{
uint8_t v_tag_3695_; 
lean_del_object(v___x_3690_);
lean_dec(v_snd_3688_);
v_tag_3695_ = 0;
struct lean_results_1 _res = {v___y_3693_, v_tag_3695_};
return _res;
}
else
{
if (lean_obj_tag(v___y_3693_) == 0)
{
lean_object* v___x_3696_; lean_object* v___x_3698_; 
v___x_3696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3696_, 0, v___y_3693_);
if (v_isShared_3691_ == 0)
{
lean_ctor_set(v___x_3690_, 0, v___x_3696_);
v___x_3698_ = v___x_3690_;
goto v_reusejp_3697_;
}
else
{
lean_object* v_reuseFailAlloc_3700_; 
v_reuseFailAlloc_3700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3700_, 0, v___x_3696_);
lean_ctor_set(v_reuseFailAlloc_3700_, 1, v_snd_3688_);
v___x_3698_ = v_reuseFailAlloc_3700_;
goto v_reusejp_3697_;
}
v_reusejp_3697_:
{
uint8_t v_tag_3699_; 
v_tag_3699_ = 1;
struct lean_results_1 _res = {v___x_3698_, v_tag_3699_};
return _res;
}
}
else
{
lean_object* v_a_3701_; lean_object* v___x_3702_; lean_object* v___x_3704_; 
lean_dec(v_snd_3688_);
v_a_3701_ = lean_ctor_get(v___y_3693_, 0);
lean_inc(v_a_3701_);
lean_dec_ref_known(v___y_3693_, 1);
v___x_3702_ = lean_box(0);
if (v_isShared_3691_ == 0)
{
lean_ctor_set(v___x_3690_, 1, v_a_3701_);
lean_ctor_set(v___x_3690_, 0, v___x_3702_);
v___x_3704_ = v___x_3690_;
goto v_reusejp_3703_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v___x_3702_);
lean_ctor_set(v_reuseFailAlloc_3709_, 1, v_a_3701_);
v___x_3704_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3703_;
}
v_reusejp_3703_:
{
size_t v___x_3705_; size_t v___x_3706_; 
v___x_3705_ = ((size_t)1ULL);
v___x_3706_ = lean_usize_add(v_i_3684_, v___x_3705_);
v_i_3684_ = v___x_3706_;
v_b_3685_ = v___x_3704_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__1___boxed(lean_object* v_init_3712_, lean_object* v_as_3713_, lean_object* v_sz_3714_, lean_object* v_i_3715_, lean_object* v_b_3716_){
_start:
{
size_t v_sz_boxed_3717_; size_t v_i_boxed_3718_; lean_object* v_res_3719_; 
v_sz_boxed_3717_ = lean_unbox_usize(v_sz_3714_);
lean_dec(v_sz_3714_);
v_i_boxed_3718_ = lean_unbox_usize(v_i_3715_);
lean_dec(v_i_3715_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0_spec__1(v_init_3712_, v_as_3713_, v_sz_boxed_3717_, v_i_boxed_3718_, v_b_3716_);
v_res_3719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3719_, 0, _res.v0);
}
lean_dec_ref(v_as_3713_);
lean_dec_ref(v_init_3712_);
return v_res_3719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0___boxed(lean_object* v_init_3720_, lean_object* v_n_3721_, lean_object* v_b_3722_){
_start:
{
lean_object* v_res_3723_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0(v_init_3720_, v_n_3721_, v_b_3722_);
v_res_3723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3723_, 0, _res.v0);
}
lean_dec_ref(v_n_3721_);
lean_dec_ref(v_init_3720_);
return v_res_3723_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0(lean_object* v_t_3724_, lean_object* v_init_3725_){
_start:
{
lean_object* v_root_3726_; lean_object* v_tail_3727_; lean_object* v___y_3728_; uint8_t v___y_3729_; 
v_root_3726_ = lean_ctor_get(v_t_3724_, 0);
v_tail_3727_ = lean_ctor_get(v_t_3724_, 1);
lean_inc_ref(v_init_3725_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__0(v_init_3725_, v_root_3726_, v_init_3725_);
v___y_3728_ = _res.v0;
v___y_3729_ = _res.v1;
}
lean_dec_ref(v_init_3725_);
if (v___y_3729_ == 0)
{
uint8_t v_tag_3730_; 
v_tag_3730_ = 0;
struct lean_results_1 _res = {v___y_3728_, v_tag_3730_};
return _res;
}
else
{
if (lean_obj_tag(v___y_3728_) == 0)
{
lean_object* v_a_3731_; uint8_t v_tag_3732_; 
v_a_3731_ = lean_ctor_get(v___y_3728_, 0);
lean_inc(v_a_3731_);
lean_dec_ref_known(v___y_3728_, 1);
v_tag_3732_ = 1;
struct lean_results_1 _res = {v_a_3731_, v_tag_3732_};
return _res;
}
else
{
lean_object* v_a_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; size_t v_sz_3736_; size_t v___x_3737_; lean_object* v___y_3738_; uint8_t v___y_3739_; 
v_a_3733_ = lean_ctor_get(v___y_3728_, 0);
lean_inc(v_a_3733_);
lean_dec_ref_known(v___y_3728_, 1);
v___x_3734_ = lean_box(0);
v___x_3735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3735_, 0, v___x_3734_);
lean_ctor_set(v___x_3735_, 1, v_a_3733_);
v_sz_3736_ = lean_array_size(v_tail_3727_);
v___x_3737_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0_spec__1(v_tail_3727_, v_sz_3736_, v___x_3737_, v___x_3735_);
v___y_3738_ = _res.v0;
v___y_3739_ = _res.v1;
}
if (v___y_3739_ == 0)
{
uint8_t v_tag_3740_; 
v_tag_3740_ = 0;
struct lean_results_1 _res = {v___y_3738_, v_tag_3740_};
return _res;
}
else
{
lean_object* v_fst_3741_; 
v_fst_3741_ = lean_ctor_get(v___y_3738_, 0);
if (!lean_is_scalar(v_fst_3741_))
{
lean_object* v_val_3744_; uint8_t v_tag_3745_; 
lean_inc_ref(v_fst_3741_);
lean_dec(v___y_3738_);
v_val_3744_ = lean_ctor_get(v_fst_3741_, 0);
lean_inc(v_val_3744_);
lean_dec_ref_known(v_fst_3741_, 1);
v_tag_3745_ = 1;
struct lean_results_1 _res = {v_val_3744_, v_tag_3745_};
return _res;
}
else
{
lean_object* v_snd_3742_; uint8_t v_tag_3743_; 
v_snd_3742_ = lean_ctor_get(v___y_3738_, 1);
lean_inc(v_snd_3742_);
lean_dec(v___y_3738_);
v_tag_3743_ = 1;
struct lean_results_1 _res = {v_snd_3742_, v_tag_3743_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0___boxed(lean_object* v_t_3746_, lean_object* v_init_3747_){
_start:
{
lean_object* v_res_3748_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0(v_t_3746_, v_init_3747_);
v_res_3748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3748_, 0, _res.v0);
}
lean_dec_ref(v_t_3746_);
return v_res_3748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_VersoModuleDocs_assemble(lean_object* v_docs_3751_){
_start:
{
lean_object* v_ctx_3752_; lean_object* v___y_3753_; uint8_t v___y_3754_; 
v_ctx_3752_ = ((lean_object*)(l_Lean_VersoModuleDocs_assemble___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_VersoModuleDocs_assemble_spec__0(v_docs_3751_, v_ctx_3752_);
v___y_3753_ = _res.v0;
v___y_3754_ = _res.v1;
}
if (v___y_3754_ == 0)
{
uint8_t v_tag_3755_; 
v_tag_3755_ = 0;
struct lean_results_1 _res = {v___y_3753_, v_tag_3755_};
return _res;
}
else
{
lean_object* v___y_3756_; uint8_t v___y_3757_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_VersoModuleDocs_DocContext_closeAll(v___y_3753_);
v___y_3756_ = _res.v0;
v___y_3757_ = _res.v1;
}
if (v___y_3757_ == 0)
{
uint8_t v_tag_3758_; 
v_tag_3758_ = 0;
struct lean_results_1 _res = {v___y_3756_, v_tag_3758_};
return _res;
}
else
{
lean_object* v_content_3759_; lean_object* v_priorParts_3760_; lean_object* v___x_3761_; uint8_t v_tag_3762_; 
v_content_3759_ = lean_ctor_get(v___y_3756_, 0);
lean_inc_ref(v_content_3759_);
v_priorParts_3760_ = lean_ctor_get(v___y_3756_, 1);
lean_inc_ref(v_priorParts_3760_);
lean_dec(v___y_3756_);
v___x_3761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3761_, 0, v_content_3759_);
lean_ctor_set(v___x_3761_, 1, v_priorParts_3760_);
v_tag_3762_ = 1;
struct lean_results_1 _res = {v___x_3761_, v_tag_3762_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_VersoModuleDocs_assemble___boxed(lean_object* v_docs_3763_){
_start:
{
lean_object* v_res_3764_; 
{
struct lean_results_1 _res = l_Lean_VersoModuleDocs_assemble(v_docs_3763_);
v_res_3764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3764_, 0, _res.v0);
}
lean_dec_ref(v_docs_3763_);
return v_res_3764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(lean_object* v_es_3765_){
_start:
{
lean_object* v___x_3766_; 
v___x_3766_ = lean_array_mk(v_es_3765_);
return v___x_3766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(lean_object* v_x_3769_, lean_object* v_x_3770_, lean_object* v_es_3771_){
_start:
{
lean_object* v_ents_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; 
v_ents_3772_ = lean_array_mk(v_es_3771_);
v___x_3773_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_));
lean_inc_ref(v_ents_3772_);
v___x_3774_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3774_, 0, v___x_3773_);
lean_ctor_set(v___x_3774_, 1, v_ents_3772_);
lean_ctor_set(v___x_3774_, 2, v_ents_3772_);
return v___x_3774_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed(lean_object* v_x_3775_, lean_object* v_x_3776_, lean_object* v_es_3777_){
_start:
{
lean_object* v_res_3778_; 
v_res_3778_ = l___private_Lean_DocString_Extension_0__Lean_initFn___lam__1_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(v_x_3775_, v_x_3776_, v_es_3777_);
lean_dec_ref(v_x_3776_);
lean_dec_ref(v_x_3775_);
return v_res_3778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(lean_object* v___x_3779_, lean_object* v_x_3780_){
_start:
{
lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; size_t v___x_3784_; lean_object* v___x_3785_; 
v___x_3781_ = lean_unsigned_to_nat(32u);
v___x_3782_ = lean_mk_empty_array_with_capacity(v___x_3781_);
v___x_3783_ = lean_obj_once(&l_Lean_instInhabitedVersoModuleDocs_default___closed__0, &l_Lean_instInhabitedVersoModuleDocs_default___closed__0_once, _init_l_Lean_instInhabitedVersoModuleDocs_default___closed__0);
v___x_3784_ = ((size_t)5ULL);
lean_inc(v___x_3779_);
v___x_3785_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3785_, 0, v___x_3783_);
lean_ctor_set(v___x_3785_, 1, v___x_3782_);
lean_ctor_set(v___x_3785_, 2, v___x_3779_);
lean_ctor_set(v___x_3785_, 3, v___x_3779_);
lean_ctor_set_usize(v___x_3785_, 4, v___x_3784_);
return v___x_3785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed(lean_object* v___x_3786_, lean_object* v_x_3787_){
_start:
{
lean_object* v_res_3788_; 
v_res_3788_ = l___private_Lean_DocString_Extension_0__Lean_initFn___lam__2_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(v___x_3786_, v_x_3787_);
lean_dec_ref(v_x_3787_);
return v_res_3788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3810_; 
v___x_3810_ = ((lean_object*)(l___private_Lean_DocString_Extension_0__Lean_initFn___closed__7_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_3810_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed(lean_object* v_a_3813_){
_start:
{
lean_object* v_res_3814_; 
{
struct lean_results_1 _res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2_();
v_res_3814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3814_, 0, _res.v0);
}
return v_res_3814_;
}
}
static lean_object* _init_l_Lean_getMainVersoModuleDocs___closed__0(void){
_start:
{
lean_object* v___x_3815_; lean_object* v___x_3816_; 
v___x_3815_ = l_Lean_instInhabitedVersoModuleDocs_default;
v___x_3816_ = lean_thunk_pure(v___x_3815_);
return v___x_3816_;
}
}
static lean_object* _init_l_Lean_getMainVersoModuleDocs___closed__1(void){
_start:
{
lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; 
v___x_3817_ = lean_obj_once(&l_Lean_getMainVersoModuleDocs___closed__0, &l_Lean_getMainVersoModuleDocs___closed__0_once, _init_l_Lean_getMainVersoModuleDocs___closed__0);
v___x_3818_ = lean_box(0);
v___x_3819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3819_, 0, v___x_3818_);
lean_ctor_set(v___x_3819_, 1, v___x_3817_);
return v___x_3819_;
}
}
static lean_object* _init_l_Lean_getMainVersoModuleDocs___closed__2(void){
_start:
{
lean_object* v___x_3820_; lean_object* v___x_3821_; 
v___x_3820_ = lean_obj_once(&l_Lean_getMainVersoModuleDocs___closed__1, &l_Lean_getMainVersoModuleDocs___closed__1_once, _init_l_Lean_getMainVersoModuleDocs___closed__1);
v___x_3821_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3820_);
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainVersoModuleDocs(lean_object* v_env_3822_){
_start:
{
lean_object* v___x_3823_; lean_object* v_toEnvExtension_3824_; lean_object* v_asyncMode_3825_; lean_object* v___x_3826_; uint8_t v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v_state_3830_; lean_object* v_snd_3831_; lean_object* v___x_3832_; 
v___x_3823_ = l___private_Lean_DocString_Extension_0__Lean_versoModuleDocExt;
v_toEnvExtension_3824_ = lean_ctor_get(v___x_3823_, 0);
v_asyncMode_3825_ = lean_ctor_get(v_toEnvExtension_3824_, 2);
v___x_3826_ = lean_box(0);
v___x_3827_ = 0;
v___x_3828_ = lean_obj_once(&l_Lean_getMainVersoModuleDocs___closed__2, &l_Lean_getMainVersoModuleDocs___closed__2_once, _init_l_Lean_getMainVersoModuleDocs___closed__2);
v___x_3829_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3828_, v_toEnvExtension_3824_, v_env_3822_, v_asyncMode_3825_, v___x_3826_, v___x_3827_);
v_state_3830_ = lean_ctor_get(v___x_3829_, 1);
lean_inc(v_state_3830_);
lean_dec(v___x_3829_);
v_snd_3831_ = lean_ctor_get(v_state_3830_, 1);
lean_inc(v_snd_3831_);
lean_dec(v_state_3830_);
v___x_3832_ = lean_thunk_get_own(v_snd_3831_);
lean_dec(v_snd_3831_);
return v___x_3832_;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainVersoModuleDocs___boxed(lean_object* v_env_3833_){
_start:
{
lean_object* v_res_3834_; 
v_res_3834_ = l_Lean_getMainVersoModuleDocs(v_env_3833_);
lean_dec_ref(v_env_3833_);
return v_res_3834_;
}
}
LEAN_EXPORT lean_object* l_Lean_getVersoModuleDocs(lean_object* v_env_3835_){
_start:
{
lean_object* v___x_3836_; 
v___x_3836_ = l_Lean_getMainVersoModuleDocs(v_env_3835_);
return v___x_3836_;
}
}
LEAN_EXPORT lean_object* l_Lean_getVersoModuleDocs___boxed(lean_object* v_env_3837_){
_start:
{
lean_object* v_res_3838_; 
v_res_3838_ = l_Lean_getVersoModuleDocs(v_env_3837_);
lean_dec_ref(v_env_3837_);
return v_res_3838_;
}
}
LEAN_EXPORT lean_object* l_Lean_getVersoModuleDoc_x3f(lean_object* v_env_3839_, lean_object* v_moduleName_3840_){
_start:
{
lean_object* v___x_3841_; 
v___x_3841_ = l_Lean_Environment_getModuleIdx_x3f(v_env_3839_, v_moduleName_3840_);
if (!lean_is_scalar(v___x_3841_))
{
lean_object* v_val_3843_; lean_object* v___x_3845_; uint8_t v_isShared_3846_; uint8_t v_isSharedCheck_3854_; 
v_val_3843_ = lean_ctor_get(v___x_3841_, 0);
v_isSharedCheck_3854_ = !lean_is_exclusive(v___x_3841_);
if (v_isSharedCheck_3854_ == 0)
{
v___x_3845_ = v___x_3841_;
v_isShared_3846_ = v_isSharedCheck_3854_;
goto v_resetjp_3844_;
}
else
{
lean_inc(v_val_3843_);
lean_dec(v___x_3841_);
v___x_3845_ = lean_box(0);
v_isShared_3846_ = v_isSharedCheck_3854_;
goto v_resetjp_3844_;
}
v_resetjp_3844_:
{
lean_object* v___x_3847_; lean_object* v___x_3848_; uint8_t v___x_3849_; lean_object* v___x_3850_; lean_object* v___x_3852_; 
v___x_3847_ = lean_obj_once(&l_Lean_getMainVersoModuleDocs___closed__1, &l_Lean_getMainVersoModuleDocs___closed__1_once, _init_l_Lean_getMainVersoModuleDocs___closed__1);
v___x_3848_ = l___private_Lean_DocString_Extension_0__Lean_versoModuleDocExt;
v___x_3849_ = 1;
v___x_3850_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3847_, v___x_3848_, v_env_3839_, v_val_3843_, v___x_3849_);
lean_dec(v_val_3843_);
if (v_isShared_3846_ == 0)
{
lean_ctor_set(v___x_3845_, 0, v___x_3850_);
v___x_3852_ = v___x_3845_;
goto v_reusejp_3851_;
}
else
{
lean_object* v_reuseFailAlloc_3853_; 
v_reuseFailAlloc_3853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3853_, 0, v___x_3850_);
v___x_3852_ = v_reuseFailAlloc_3853_;
goto v_reusejp_3851_;
}
v_reusejp_3851_:
{
return v___x_3852_;
}
}
}
else
{
lean_object* v___x_3842_; 
v___x_3842_ = lean_box(0);
return v___x_3842_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getVersoModuleDoc_x3f___boxed(lean_object* v_env_3855_, lean_object* v_moduleName_3856_){
_start:
{
lean_object* v_res_3857_; 
v_res_3857_ = l_Lean_getVersoModuleDoc_x3f(v_env_3855_, v_moduleName_3856_);
lean_dec(v_moduleName_3856_);
lean_dec_ref(v_env_3855_);
return v_res_3857_;
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModuleDocSnippet___lam__0(lean_object* v_addEntryFn_3858_, lean_object* v_snippet_3859_, lean_object* v_s_3860_){
_start:
{
lean_object* v_importedEntries_3861_; lean_object* v_state_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3870_; 
v_importedEntries_3861_ = lean_ctor_get(v_s_3860_, 0);
v_state_3862_ = lean_ctor_get(v_s_3860_, 1);
v_isSharedCheck_3870_ = !lean_is_exclusive(v_s_3860_);
if (v_isSharedCheck_3870_ == 0)
{
v___x_3864_ = v_s_3860_;
v_isShared_3865_ = v_isSharedCheck_3870_;
goto v_resetjp_3863_;
}
else
{
lean_inc(v_state_3862_);
lean_inc(v_importedEntries_3861_);
lean_dec(v_s_3860_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3870_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v_state_3866_; lean_object* v___x_3868_; 
v_state_3866_ = lean_apply_2(v_addEntryFn_3858_, v_state_3862_, v_snippet_3859_);
if (v_isShared_3865_ == 0)
{
lean_ctor_set(v___x_3864_, 1, v_state_3866_);
v___x_3868_ = v___x_3864_;
goto v_reusejp_3867_;
}
else
{
lean_object* v_reuseFailAlloc_3869_; 
v_reuseFailAlloc_3869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3869_, 0, v_importedEntries_3861_);
lean_ctor_set(v_reuseFailAlloc_3869_, 1, v_state_3866_);
v___x_3868_ = v_reuseFailAlloc_3869_;
goto v_reusejp_3867_;
}
v_reusejp_3867_:
{
return v___x_3868_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addVersoModuleDocSnippet(lean_object* v_env_3874_, lean_object* v_snippet_3875_){
_start:
{
lean_object* v_docs_3876_; uint8_t v___x_3877_; 
v_docs_3876_ = l_Lean_getMainVersoModuleDocs(v_env_3874_);
v___x_3877_ = l_Lean_VersoModuleDocs_canAdd(v_docs_3876_, v_snippet_3875_);
if (v___x_3877_ == 0)
{
lean_object* v___x_3878_; lean_object* v___y_3880_; lean_object* v___x_3885_; 
lean_dec_ref(v_snippet_3875_);
lean_dec_ref(v_env_3874_);
v___x_3878_ = ((lean_object*)(l_Lean_addVersoModuleDocSnippet___closed__0));
v___x_3885_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_VersoModuleDocs_terminalNesting_spec__0(v_docs_3876_);
lean_dec_ref(v_docs_3876_);
if (!lean_is_scalar(v___x_3885_))
{
lean_object* v_val_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v_val_3887_ = lean_ctor_get(v___x_3885_, 0);
lean_inc(v_val_3887_);
lean_dec_ref_known(v___x_3885_, 1);
v___x_3888_ = ((lean_object*)(l_Lean_addVersoModuleDocSnippet___closed__2));
v___x_3889_ = l_Nat_reprFast(v_val_3887_);
lean_dec(v_val_3887_);
v___x_3890_ = lean_string_append(v___x_3888_, v___x_3889_);
lean_dec_ref(v___x_3889_);
v___x_3891_ = ((lean_object*)(l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__1));
v___x_3892_ = lean_string_append(v___x_3890_, v___x_3891_);
v___y_3880_ = v___x_3892_;
goto v___jp_3879_;
}
else
{
lean_object* v___x_3886_; 
v___x_3886_ = ((lean_object*)(l_Lean_addVersoModuleDocSnippet___closed__1));
v___y_3880_ = v___x_3886_;
goto v___jp_3879_;
}
v___jp_3879_:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; uint8_t v_tag_3884_; 
v___x_3881_ = lean_string_append(v___x_3878_, v___y_3880_);
lean_dec_ref(v___y_3880_);
v___x_3882_ = ((lean_object*)(l_Prod_repr___at___00Array_repr___at___00Lean_VersoModuleDocs_instReprSnippet_repr_spec__1_spec__3___redArg___closed__1));
v___x_3883_ = lean_string_append(v___x_3881_, v___x_3882_);
v_tag_3884_ = 0;
struct lean_results_1 _res = {v___x_3883_, v_tag_3884_};
return _res;
}
}
else
{
lean_object* v___x_3893_; lean_object* v_toEnvExtension_3894_; lean_object* v_addEntryFn_3895_; lean_object* v_asyncMode_3896_; uint8_t v_logWrites_3897_; lean_object* v___f_3898_; lean_object* v___x_3899_; 
lean_dec_ref(v_docs_3876_);
v___x_3893_ = l___private_Lean_DocString_Extension_0__Lean_versoModuleDocExt;
v_toEnvExtension_3894_ = lean_ctor_get(v___x_3893_, 0);
v_addEntryFn_3895_ = lean_ctor_get(v___x_3893_, 3);
v_asyncMode_3896_ = lean_ctor_get(v_toEnvExtension_3894_, 2);
v_logWrites_3897_ = lean_ctor_get_uint8(v_toEnvExtension_3894_, sizeof(void*)*6);
lean_inc(v_addEntryFn_3895_);
v___f_3898_ = lean_alloc_closure((void*)(l_Lean_addVersoModuleDocSnippet___lam__0), 3, 2);
lean_closure_set(v___f_3898_, 0, v_addEntryFn_3895_);
lean_closure_set(v___f_3898_, 1, v_snippet_3875_);
v___x_3899_ = lean_box(0);
if (v_logWrites_3897_ == 0)
{
lean_object* v___x_3900_; uint8_t v_tag_3901_; 
lean_inc_ref(v_toEnvExtension_3894_);
v___x_3900_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3894_, v_env_3874_, v___f_3898_, v_asyncMode_3896_, v___x_3899_, v___x_3877_);
v_tag_3901_ = 1;
struct lean_results_1 _res = {v___x_3900_, v_tag_3901_};
return _res;
}
else
{
lean_object* v___x_3902_; lean_object* v___x_3903_; uint8_t v_tag_3904_; 
lean_inc_ref_n(v_toEnvExtension_3894_, 2);
v___x_3902_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3894_, v_env_3874_);
lean_dec_ref(v_env_3874_);
v___x_3903_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3894_, v___x_3902_, v___f_3898_, v_asyncMode_3896_, v___x_3899_, v___x_3877_);
v_tag_3904_ = 1;
struct lean_results_1 _res = {v___x_3903_, v_tag_3904_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addVersoModuleDocSnippet___boxed(lean_object* v_env_3905_, lean_object* v_snippet_3906_){
_start:
{
lean_object* v_res_3907_; 
{
struct lean_results_1 _res = l_Lean_addVersoModuleDocSnippet(v_env_3905_, v_snippet_3906_);
v_res_3907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3907_, 0, _res.v0);
}
return v_res_3907_;
}
}
lean_object* runtime_initialize_Lean_DeclarationRange(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_DeferredCheck(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Lean_PrivateName(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DocString_Extension(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_DeclarationRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_DeferredCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_PrivateName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1462683259____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_doc_verso = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_doc_verso);
lean_dec_ref(res);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2096677768____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_doc_verso_module = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_doc_verso_module);
lean_dec_ref(res);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1174734686____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_DocString_Extension_0__Lean_builtinDocStrings = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_DocString_Extension_0__Lean_builtinDocStrings);
lean_dec_ref(res);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_101684723____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_docStringExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_docStringExt);
lean_dec_ref(res);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2763720193____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt);
lean_dec_ref(res);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_797151674____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_DocString_Extension_0__Lean_builtinVersoDocStrings = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_DocString_Extension_0__Lean_builtinVersoDocStrings);
lean_dec_ref(res);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_2538023809____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_versoDocStringExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_versoDocStringExt);
lean_dec_ref(res);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1709132598____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_DocString_Extension_0__Lean_moduleDocExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_DocString_Extension_0__Lean_moduleDocExt);
lean_dec_ref(res);
l_Lean_VersoModuleDocs_instInhabitedSnippet_default = _init_l_Lean_VersoModuleDocs_instInhabitedSnippet_default();
lean_mark_persistent(l_Lean_VersoModuleDocs_instInhabitedSnippet_default);
l_Lean_VersoModuleDocs_instInhabitedSnippet = _init_l_Lean_VersoModuleDocs_instInhabitedSnippet();
lean_mark_persistent(l_Lean_VersoModuleDocs_instInhabitedSnippet);
l_Lean_instInhabitedVersoModuleDocs_default = _init_l_Lean_instInhabitedVersoModuleDocs_default();
lean_mark_persistent(l_Lean_instInhabitedVersoModuleDocs_default);
l_Lean_instInhabitedVersoModuleDocs = _init_l_Lean_instInhabitedVersoModuleDocs();
lean_mark_persistent(l_Lean_instInhabitedVersoModuleDocs);
res = l___private_Lean_DocString_Extension_0__Lean_initFn_00___x40_Lean_DocString_Extension_1795461544____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_DocString_Extension_0__Lean_versoModuleDocExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_DocString_Extension_0__Lean_versoModuleDocExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DocString_Extension(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_DeclarationRange(uint8_t builtin);
lean_object* initialize_Lean_DocString_Types(uint8_t builtin);
lean_object* initialize_Lean_DocString_DeferredCheck(uint8_t builtin);
lean_object* initialize_Init_Data_String_Extra(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Lean_PrivateName(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DocString_Extension(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_DeclarationRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_DeferredCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_PrivateName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DocString_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DocString_Extension(builtin);
}
#ifdef __cplusplus
}
#endif
