// Lean compiler output
// Module: Lean.Server.CodeActions.Provider
// Imports: public import Std.Data.Iterators.Producers.Range public import Std.Data.Iterators.Combinators.StepSize public import Lean.Elab.BuiltinTerm public import Lean.Elab.BuiltinNotation public import Lean.Server.CodeActions.Attr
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_CodeAction_cmdCodeActionExt;
lean_object* l_Lean_Server_Snapshots_Snapshot_env(lean_object*);
extern lean_object* l_Lean_CodeAction_instInhabitedCommandCodeActions_default;
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_FileMap_lspPosToUtf8Pos(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree(lean_object*);
lean_object* l_Lean_Elab_InfoTree_foldInfoTree___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Server_instInhabitedRequestError_default;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailInfo(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_updateContext_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_stx(lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_InfoTree_foldInfo___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_CodeAction_holeCodeActionExt;
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Server_addBuiltinCodeActionProvider(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_CodeAction_holeCodeActionProvider_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_CodeAction_holeCodeActionProvider_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value;
static const lean_string_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__1 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__1_value;
static const lean_string_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__2 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__2_value;
static const lean_string_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "elabHole"};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__3 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value_aux_0),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value_aux_1),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value_aux_2),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(6, 231, 135, 173, 201, 53, 99, 157)}};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value;
static const lean_string_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "elabSyntheticHole"};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__5 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value_aux_0),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value_aux_1),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value_aux_2),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(54, 70, 171, 41, 20, 127, 159, 116)}};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value;
static const lean_string_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabSorry"};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__7 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__7_value;
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value_aux_0),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value_aux_1),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value_aux_2),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(188, 135, 76, 60, 43, 16, 249, 86)}};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value;
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__9 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__9_value;
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__6_value),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__9_value)}};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__10 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__10_value;
static const lean_ctor_object l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__4_value),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__10_value)}};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__11 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_CodeAction_holeCodeActionProvider___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CodeAction_holeCodeActionProvider___closed__0;
static lean_once_cell_t l_Lean_CodeAction_holeCodeActionProvider___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CodeAction_holeCodeActionProvider___closed__1;
static const lean_array_object l_Lean_CodeAction_holeCodeActionProvider___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___closed__2 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___closed__2_value;
static lean_once_cell_t l_Lean_CodeAction_holeCodeActionProvider___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CodeAction_holeCodeActionProvider___closed__3;
static const lean_array_object l_Lean_CodeAction_holeCodeActionProvider___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_CodeAction_holeCodeActionProvider___closed__4 = (const lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_CodeAction_holeCodeActionProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "CodeAction"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0_value;
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "holeCodeActionProvider"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__1 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 156, 186, 144, 130, 73, 162, 22)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(136, 16, 220, 55, 95, 189, 101, 35)}};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1();
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tactic_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tactic_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tacticSeq_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tacticSeq_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__2 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__2_value;
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__1 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__1_value;
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3_value;
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__4 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__4_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeqBracketed"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__5 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__5_value;
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(142, 80, 121, 250, 245, 54, 71, 145)}};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_findTactic_x3f(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_findInfoTree_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_findInfoTree_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Server.CodeActions.Provider"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.CodeAction.cmdCodeActionProvider"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_CodeAction_cmdCodeActionProvider___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CodeAction_cmdCodeActionProvider___closed__0;
static lean_once_cell_t l_Lean_CodeAction_cmdCodeActionProvider___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CodeAction_cmdCodeActionProvider___closed__1;
static const lean_array_object l_Lean_CodeAction_cmdCodeActionProvider___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_CodeAction_cmdCodeActionProvider___closed__2 = (const lean_object*)&l_Lean_CodeAction_cmdCodeActionProvider___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_CodeAction_cmdCodeActionProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "cmdCodeActionProvider"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__0 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 156, 186, 144, 130, 73, 162, 22)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 13, 245, 170, 192, 34, 91, 12)}};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1();
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(lean_object* v___y_1_){
_start:
{
lean_object* v_doc_3_; uint8_t v_tag_4_; 
v_doc_3_ = lean_ctor_get(v___y_1_, 1);
v_tag_4_ = 0;
lean_inc_ref(v_doc_3_);
struct lean_results_1 _res = {v_doc_3_, v_tag_4_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0___boxed(lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v_res_7_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(v___y_5_);
v_res_7_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7_, 0, _res.v0);
}
lean_dec_ref(v___y_5_);
return v_res_7_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_CodeAction_holeCodeActionProvider_spec__1(lean_object* v_a_8_, lean_object* v_x_9_){
_start:
{
if (!lean_is_scalar(v_x_9_))
{
lean_object* v_head_11_; lean_object* v_tail_12_; uint8_t v___x_13_; 
v_head_11_ = lean_ctor_get(v_x_9_, 0);
v_tail_12_ = lean_ctor_get(v_x_9_, 1);
v___x_13_ = lean_name_eq(v_a_8_, v_head_11_);
if (v___x_13_ == 0)
{
v_x_9_ = v_tail_12_;
goto _start;
}
else
{
return v___x_13_;
}
}
else
{
uint8_t v___x_10_; 
v___x_10_ = 0;
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_CodeAction_holeCodeActionProvider_spec__1___boxed(lean_object* v_a_15_, lean_object* v_x_16_){
_start:
{
uint8_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l_List_elem___at___00Lean_CodeAction_holeCodeActionProvider_spec__1(v_a_15_, v_x_16_);
lean_dec(v_x_16_);
lean_dec(v_a_15_);
v_r_18_ = lean_box(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0(lean_object* v___x_49_, lean_object* v___x_50_, lean_object* v_ctx_51_, lean_object* v_info_52_, lean_object* v_result_53_){
_start:
{
if (lean_ptr_tag(v_info_52_) == 1)
{
lean_object* v_i_54_; lean_object* v_toElabInfo_55_; lean_object* v_elaborator_56_; lean_object* v_stx_57_; lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_73_; 
v_i_54_ = lean_ctor_get(v_info_52_, 0);
lean_inc_ref(v_i_54_);
lean_dec_ref_known(v_info_52_, 1);
v_toElabInfo_55_ = lean_ctor_get(v_i_54_, 0);
lean_inc_ref(v_toElabInfo_55_);
v_elaborator_56_ = lean_ctor_get(v_toElabInfo_55_, 0);
v_stx_57_ = lean_ctor_get(v_toElabInfo_55_, 1);
v_isSharedCheck_73_ = !lean_is_exclusive(v_toElabInfo_55_);
if (v_isSharedCheck_73_ == 0)
{
v___x_59_ = v_toElabInfo_55_;
v_isShared_60_ = v_isSharedCheck_73_;
goto v_resetjp_58_;
}
else
{
lean_inc(v_stx_57_);
lean_inc(v_elaborator_56_);
lean_dec(v_toElabInfo_55_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_73_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v___x_61_; uint8_t v___x_62_; 
v___x_61_ = ((lean_object*)(l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__11));
v___x_62_ = l_List_elem___at___00Lean_CodeAction_holeCodeActionProvider_spec__1(v_elaborator_56_, v___x_61_);
lean_dec(v_elaborator_56_);
if (v___x_62_ == 0)
{
lean_del_object(v___x_59_);
lean_dec(v_stx_57_);
lean_dec_ref(v_i_54_);
lean_dec_ref(v_ctx_51_);
return v_result_53_;
}
else
{
lean_object* v___x_63_; 
v___x_63_ = l_Lean_Syntax_getPos_x3f(v_stx_57_, v___x_62_);
if (lean_obj_tag(v___x_63_) == 1)
{
lean_object* v_val_64_; lean_object* v___x_65_; 
v_val_64_ = lean_ctor_get(v___x_63_, 0);
lean_inc(v_val_64_);
lean_dec_ref_known(v___x_63_, 1);
v___x_65_ = l_Lean_Syntax_getTailPos_x3f(v_stx_57_, v___x_62_);
lean_dec(v_stx_57_);
if (lean_obj_tag(v___x_65_) == 1)
{
lean_object* v_val_66_; uint8_t v___x_67_; 
v_val_66_ = lean_ctor_get(v___x_65_, 0);
lean_inc(v_val_66_);
lean_dec_ref_known(v___x_65_, 1);
v___x_67_ = lean_nat_dec_le(v_val_64_, v___x_49_);
lean_dec(v_val_64_);
if (v___x_67_ == 0)
{
lean_dec(v_val_66_);
lean_del_object(v___x_59_);
lean_dec_ref(v_i_54_);
lean_dec_ref(v_ctx_51_);
return v_result_53_;
}
else
{
uint8_t v___x_68_; 
v___x_68_ = lean_nat_dec_le(v___x_50_, v_val_66_);
lean_dec(v_val_66_);
if (v___x_68_ == 0)
{
lean_del_object(v___x_59_);
lean_dec_ref(v_i_54_);
lean_dec_ref(v_ctx_51_);
return v_result_53_;
}
else
{
lean_object* v___x_70_; 
if (v_isShared_60_ == 0)
{
lean_ctor_set(v___x_59_, 1, v_i_54_);
lean_ctor_set(v___x_59_, 0, v_ctx_51_);
v___x_70_ = v___x_59_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v_ctx_51_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v_i_54_);
v___x_70_ = v_reuseFailAlloc_72_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
lean_object* v___x_71_; 
v___x_71_ = lean_array_push(v_result_53_, v___x_70_);
return v___x_71_;
}
}
}
}
else
{
lean_dec(v___x_65_);
lean_dec(v_val_64_);
lean_del_object(v___x_59_);
lean_dec_ref(v_i_54_);
lean_dec_ref(v_ctx_51_);
return v_result_53_;
}
}
else
{
lean_dec(v___x_63_);
lean_del_object(v___x_59_);
lean_dec(v_stx_57_);
lean_dec_ref(v_i_54_);
lean_dec_ref(v_ctx_51_);
return v_result_53_;
}
}
}
}
else
{
lean_dec_ref(v_info_52_);
lean_dec_ref(v_ctx_51_);
return v_result_53_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider___lam__0___boxed(lean_object* v___x_74_, lean_object* v___x_75_, lean_object* v_ctx_76_, lean_object* v_info_77_, lean_object* v_result_78_){
_start:
{
lean_object* v_res_79_; 
v_res_79_ = l_Lean_CodeAction_holeCodeActionProvider___lam__0(v___x_74_, v___x_75_, v_ctx_76_, v_info_77_, v_result_78_);
lean_dec(v___x_75_);
lean_dec(v___x_74_);
return v_res_79_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2(lean_object* v_params_80_, lean_object* v_snap_81_, lean_object* v_fst_82_, lean_object* v_snd_83_, lean_object* v_as_84_, size_t v_i_85_, size_t v_stop_86_, lean_object* v_b_87_, lean_object* v___y_88_){
_start:
{
uint8_t v___x_90_; 
v___x_90_ = lean_usize_dec_eq(v_i_85_, v_stop_86_);
if (v___x_90_ == 0)
{
lean_object* v___x_1210__overap_91_; lean_object* v___x_92_; 
v___x_1210__overap_91_ = lean_array_uget_borrowed(v_as_84_, v_i_85_);
lean_inc(v___x_1210__overap_91_);
lean_inc_ref(v___y_88_);
lean_inc_ref(v_snd_83_);
lean_inc_ref(v_fst_82_);
lean_inc_ref(v_snap_81_);
lean_inc_ref(v_params_80_);
v___x_92_ = lean_apply_6(v___x_1210__overap_91_, v_params_80_, v_snap_81_, v_fst_82_, v_snd_83_, v___y_88_, lean_box(0));
if (lean_ptr_tag(v___x_92_) == 0)
{
lean_object* v_a_93_; lean_object* v___x_94_; size_t v___x_95_; size_t v___x_96_; 
v_a_93_ = lean_ctor_get(v___x_92_, 0);
lean_inc(v_a_93_);
lean_dec_ref_known(v___x_92_, 1);
v___x_94_ = l_Array_append___redArg(v_b_87_, v_a_93_);
lean_dec(v_a_93_);
v___x_95_ = ((size_t)1ULL);
v___x_96_ = lean_usize_add(v_i_85_, v___x_95_);
v_i_85_ = v___x_96_;
v_b_87_ = v___x_94_;
goto _start;
}
else
{
lean_dec_ref(v_b_87_);
lean_dec_ref(v_snd_83_);
lean_dec_ref(v_fst_82_);
lean_dec_ref(v_snap_81_);
lean_dec_ref(v_params_80_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_92_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_92_);
lean_dec_ref(v___x_92_);
return _res;
}
}
else
{
uint8_t v_tag_99_; 
lean_dec_ref(v_snd_83_);
lean_dec_ref(v_fst_82_);
lean_dec_ref(v_snap_81_);
lean_dec_ref(v_params_80_);
v_tag_99_ = 0;
struct lean_results_1 _res = {v_b_87_, v_tag_99_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2___boxed(lean_object* v_params_100_, lean_object* v_snap_101_, lean_object* v_fst_102_, lean_object* v_snd_103_, lean_object* v_as_104_, lean_object* v_i_105_, lean_object* v_stop_106_, lean_object* v_b_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
size_t v_i_boxed_110_; size_t v_stop_boxed_111_; lean_object* v_res_112_; 
v_i_boxed_110_ = lean_unbox_usize(v_i_105_);
lean_dec(v_i_105_);
v_stop_boxed_111_ = lean_unbox_usize(v_stop_106_);
lean_dec(v_stop_106_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2(v_params_100_, v_snap_101_, v_fst_102_, v_snd_103_, v_as_104_, v_i_boxed_110_, v_stop_boxed_111_, v_b_107_, v___y_108_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec_ref(v___y_108_);
lean_dec_ref(v_as_104_);
return v_res_112_;
}
}
static lean_object* _init_l_Lean_CodeAction_holeCodeActionProvider___closed__0(void){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_Array_instInhabited___redArg();
return v___x_113_;
}
}
static lean_object* _init_l_Lean_CodeAction_holeCodeActionProvider___closed__1(void){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__0, &l_Lean_CodeAction_holeCodeActionProvider___closed__0_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__0);
v___x_115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v___x_114_);
return v___x_115_;
}
}
static lean_object* _init_l_Lean_CodeAction_holeCodeActionProvider___closed__3(void){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__1, &l_Lean_CodeAction_holeCodeActionProvider___closed__1_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__1);
v___x_119_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_118_);
return v___x_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_CodeAction_holeCodeActionProvider(lean_object* v_params_122_, lean_object* v_snap_123_, lean_object* v_a_124_){
_start:
{
lean_object* v___y_126_; uint8_t v___y_127_; lean_object* v_toEditableDocumentCore_128_; lean_object* v_meta_129_; lean_object* v_range_130_; lean_object* v_text_131_; lean_object* v_start_132_; lean_object* v_end_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___f_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(v_a_124_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
v_toEditableDocumentCore_128_ = lean_ctor_get(v___y_126_, 0);
lean_inc_ref(v_toEditableDocumentCore_128_);
lean_dec(v___y_126_);
v_meta_129_ = lean_ctor_get(v_toEditableDocumentCore_128_, 0);
lean_inc_ref(v_meta_129_);
lean_dec_ref(v_toEditableDocumentCore_128_);
v_range_130_ = lean_ctor_get(v_params_122_, 3);
v_text_131_ = lean_ctor_get(v_meta_129_, 3);
lean_inc_ref(v_text_131_);
lean_dec_ref(v_meta_129_);
v_start_132_ = lean_ctor_get(v_range_130_, 0);
v_end_133_ = lean_ctor_get(v_range_130_, 1);
lean_inc_ref(v_start_132_);
v___x_134_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_131_, v_start_132_);
lean_inc_ref(v_end_133_);
v___x_135_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_131_, v_end_133_);
lean_dec_ref(v_text_131_);
v___f_136_ = lean_alloc_closure((void*)(l_Lean_CodeAction_holeCodeActionProvider___lam__0___boxed), 5, 2);
lean_closure_set(v___f_136_, 0, v___x_135_);
lean_closure_set(v___f_136_, 1, v___x_134_);
v___x_137_ = lean_unsigned_to_nat(0u);
v___x_138_ = ((lean_object*)(l_Lean_CodeAction_holeCodeActionProvider___closed__2));
lean_inc_ref(v_snap_123_);
v___x_139_ = l_Lean_Server_Snapshots_Snapshot_infoTree(v_snap_123_);
v___x_140_ = l_Lean_Elab_InfoTree_foldInfo___redArg(v___f_136_, v___x_138_, v___x_139_);
v___x_141_ = lean_array_get_size(v___x_140_);
v___x_142_ = lean_unsigned_to_nat(1u);
v___x_143_ = lean_nat_dec_eq(v___x_141_, v___x_142_);
if (v___x_143_ == 0)
{
uint8_t v_tag_144_; 
lean_dec(v___x_140_);
lean_dec_ref(v_snap_123_);
lean_dec_ref(v_params_122_);
v_tag_144_ = 0;
struct lean_results_1 _res = {v___x_138_, v_tag_144_};
return _res;
}
else
{
lean_object* v___x_145_; lean_object* v_fst_146_; lean_object* v_snd_147_; lean_object* v___x_148_; lean_object* v_toEnvExtension_149_; lean_object* v_asyncMode_150_; lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v_state_156_; lean_object* v_snd_157_; lean_object* v___x_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v___x_145_ = lean_array_fget(v___x_140_, v___x_137_);
lean_dec(v___x_140_);
v_fst_146_ = lean_ctor_get(v___x_145_, 0);
lean_inc(v_fst_146_);
v_snd_147_ = lean_ctor_get(v___x_145_, 1);
lean_inc(v_snd_147_);
lean_dec(v___x_145_);
v___x_148_ = l_Lean_CodeAction_holeCodeActionExt;
v_toEnvExtension_149_ = lean_ctor_get(v___x_148_, 0);
v_asyncMode_150_ = lean_ctor_get(v_toEnvExtension_149_, 2);
v___x_151_ = l_Lean_Server_Snapshots_Snapshot_env(v_snap_123_);
v___x_152_ = lean_box(0);
v___x_153_ = 0;
v___x_154_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__3, &l_Lean_CodeAction_holeCodeActionProvider___closed__3_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__3);
v___x_155_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_154_, v_toEnvExtension_149_, v___x_151_, v_asyncMode_150_, v___x_152_, v___x_153_);
lean_dec_ref(v___x_151_);
v_state_156_ = lean_ctor_get(v___x_155_, 1);
lean_inc(v_state_156_);
lean_dec(v___x_155_);
v_snd_157_ = lean_ctor_get(v_state_156_, 1);
lean_inc(v_snd_157_);
lean_dec(v_state_156_);
v___x_158_ = ((lean_object*)(l_Lean_CodeAction_holeCodeActionProvider___closed__4));
v___x_159_ = lean_array_get_size(v_snd_157_);
v___x_160_ = lean_nat_dec_lt(v___x_137_, v___x_159_);
if (v___x_160_ == 0)
{
uint8_t v_tag_161_; 
lean_dec(v_snd_157_);
lean_dec(v_snd_147_);
lean_dec(v_fst_146_);
lean_dec_ref(v_snap_123_);
lean_dec_ref(v_params_122_);
v_tag_161_ = 0;
struct lean_results_1 _res = {v___x_158_, v_tag_161_};
return _res;
}
else
{
size_t v___x_162_; size_t v___x_163_; lean_object* v___y_164_; uint8_t v___y_165_; 
v___x_162_ = ((size_t)0ULL);
v___x_163_ = lean_usize_of_nat(v___x_159_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2(v_params_122_, v_snap_123_, v_fst_146_, v_snd_147_, v_snd_157_, v___x_162_, v___x_163_, v___x_158_, v_a_124_);
v___y_164_ = _res.v0;
v___y_165_ = _res.v1;
}
lean_dec(v_snd_157_);
struct lean_results_1 _res = {v___y_164_, v___y_165_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider___boxed(lean_object* v_params_166_, lean_object* v_snap_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
{
struct lean_results_1 _res = l_Lean_CodeAction_holeCodeActionProvider(v_params_166_, v_snap_167_, v_a_168_);
v_res_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_170_, 0, _res.v0);
}
lean_dec_ref(v_a_168_);
return v_res_170_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1(){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_178_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2));
v___x_179_ = lean_alloc_closure((void*)(l_Lean_CodeAction_holeCodeActionProvider___boxed), 4, 0);
return l_Lean_Server_addBuiltinCodeActionProvider(v___x_178_, v___x_179_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___boxed(lean_object* v_a_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1();
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorIdx___impl(lean_object* v_x_184_){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = lean_obj_tag_nat(v_x_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorIdx___impl___boxed(lean_object* v_x_186_){
_start:
{
lean_object* v_res_187_; 
v_res_187_ = l_Lean_CodeAction_FindTacticResult_ctorIdx___impl(v_x_186_);
lean_dec_ref(v_x_186_);
return v_res_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(lean_object* v_t_188_, lean_object* v_k_189_){
_start:
{
if (lean_ptr_tag(v_t_188_) == 0)
{
lean_object* v_a_190_; lean_object* v___x_191_; 
v_a_190_ = lean_ctor_get(v_t_188_, 0);
lean_inc(v_a_190_);
lean_dec_ref_known(v_t_188_, 1);
v___x_191_ = lean_apply_1(v_k_189_, v_a_190_);
return v___x_191_;
}
else
{
uint8_t v_preferred_192_; lean_object* v_insertIdx_193_; lean_object* v_a_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v_preferred_192_ = lean_ctor_get_uint8(v_t_188_, sizeof(void*)*2);
v_insertIdx_193_ = lean_ctor_get(v_t_188_, 0);
lean_inc(v_insertIdx_193_);
v_a_194_ = lean_ctor_get(v_t_188_, 1);
lean_inc(v_a_194_);
lean_dec_ref_known(v_t_188_, 2);
v___x_195_ = lean_box(v_preferred_192_);
v___x_196_ = lean_apply_3(v_k_189_, v___x_195_, v_insertIdx_193_, v_a_194_);
return v___x_196_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim(lean_object* v_motive_197_, lean_object* v_ctorIdx_198_, lean_object* v_t_199_, lean_object* v_h_200_, lean_object* v_k_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_199_, v_k_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim___boxed(lean_object* v_motive_203_, lean_object* v_ctorIdx_204_, lean_object* v_t_205_, lean_object* v_h_206_, lean_object* v_k_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_Lean_CodeAction_FindTacticResult_ctorElim(v_motive_203_, v_ctorIdx_204_, v_t_205_, v_h_206_, v_k_207_);
lean_dec(v_ctorIdx_204_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tactic_elim___redArg(lean_object* v_t_209_, lean_object* v_tactic_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_209_, v_tactic_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tactic_elim(lean_object* v_motive_212_, lean_object* v_t_213_, lean_object* v_h_214_, lean_object* v_tactic_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_213_, v_tactic_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tacticSeq_elim___redArg(lean_object* v_t_217_, lean_object* v_tacticSeq_218_){
_start:
{
lean_object* v___x_219_; 
v___x_219_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_217_, v_tacticSeq_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tacticSeq_elim(lean_object* v_motive_220_, lean_object* v_t_221_, lean_object* v_h_222_, lean_object* v_tacticSeq_223_){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_221_, v_tacticSeq_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(lean_object* v_range_225_, lean_object* v_stx_226_, lean_object* v_prev_x3f_227_){
_start:
{
uint8_t v___x_228_; lean_object* v___x_229_; 
v___x_228_ = 1;
v___x_229_ = l_Lean_Syntax_getPos_x3f(v_stx_226_, v___x_228_);
if (!lean_is_scalar(v___x_229_))
{
lean_object* v_val_231_; lean_object* v___x_233_; uint8_t v_isShared_234_; uint8_t v_isSharedCheck_262_; 
v_val_231_ = lean_ctor_get(v___x_229_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_229_);
if (v_isSharedCheck_262_ == 0)
{
v___x_233_ = v___x_229_;
v_isShared_234_ = v_isSharedCheck_262_;
goto v_resetjp_232_;
}
else
{
lean_inc(v_val_231_);
lean_dec(v___x_229_);
v___x_233_ = lean_box(0);
v_isShared_234_ = v_isSharedCheck_262_;
goto v_resetjp_232_;
}
v_resetjp_232_:
{
lean_object* v___y_236_; 
if (!lean_is_scalar(v_prev_x3f_227_))
{
lean_object* v_val_261_; 
v_val_261_ = lean_ctor_get(v_prev_x3f_227_, 0);
lean_inc(v_val_261_);
lean_dec_ref_known(v_prev_x3f_227_, 1);
v___y_236_ = v_val_261_;
goto v___jp_235_;
}
else
{
lean_inc(v_val_231_);
v___y_236_ = v_val_231_;
goto v___jp_235_;
}
v___jp_235_:
{
lean_object* v_start_237_; lean_object* v_stop_238_; uint8_t v___x_239_; 
v_start_237_ = lean_ctor_get(v_range_225_, 0);
v_stop_238_ = lean_ctor_get(v_range_225_, 1);
v___x_239_ = lean_nat_dec_le(v___y_236_, v_start_237_);
lean_dec(v___y_236_);
if (v___x_239_ == 0)
{
lean_object* v___x_240_; 
lean_del_object(v___x_233_);
lean_dec(v_val_231_);
v___x_240_ = lean_box(0);
return v___x_240_;
}
else
{
lean_object* v___x_241_; 
v___x_241_ = l_Lean_Syntax_getTailInfo(v_stx_226_);
if (lean_obj_tag(v___x_241_) == 0)
{
lean_object* v_trailing_242_; lean_object* v_endPos_243_; lean_object* v_startPos_244_; lean_object* v_stopPos_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v_trailing_242_ = lean_ctor_get(v___x_241_, 2);
lean_inc_ref(v_trailing_242_);
v_endPos_243_ = lean_ctor_get(v___x_241_, 3);
lean_inc(v_endPos_243_);
lean_dec_ref_known(v___x_241_, 4);
v_startPos_244_ = lean_ctor_get(v_trailing_242_, 1);
lean_inc(v_startPos_244_);
v_stopPos_245_ = lean_ctor_get(v_trailing_242_, 2);
lean_inc(v_stopPos_245_);
lean_dec_ref(v_trailing_242_);
v___x_246_ = lean_nat_sub(v_stopPos_245_, v_startPos_244_);
lean_dec(v_startPos_244_);
lean_dec(v_stopPos_245_);
v___x_247_ = lean_nat_add(v_endPos_243_, v___x_246_);
lean_dec(v___x_246_);
v___x_248_ = lean_nat_dec_le(v_stop_238_, v___x_247_);
lean_dec(v___x_247_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; 
lean_dec(v_endPos_243_);
lean_del_object(v___x_233_);
lean_dec(v_val_231_);
v___x_249_ = lean_box(0);
return v___x_249_;
}
else
{
uint8_t v___x_250_; 
v___x_250_ = lean_nat_dec_le(v_val_231_, v_start_237_);
lean_dec(v_val_231_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; lean_object* v___x_253_; 
lean_dec(v_endPos_243_);
v___x_251_ = lean_box(v___x_250_);
if (v_isShared_234_ == 0)
{
lean_ctor_set(v___x_233_, 0, v___x_251_);
v___x_253_ = v___x_233_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_251_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
else
{
uint8_t v___x_255_; lean_object* v___x_256_; lean_object* v___x_258_; 
v___x_255_ = lean_nat_dec_le(v_stop_238_, v_endPos_243_);
lean_dec(v_endPos_243_);
v___x_256_ = lean_box(v___x_255_);
if (v_isShared_234_ == 0)
{
lean_ctor_set(v___x_233_, 0, v___x_256_);
v___x_258_ = v___x_233_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_256_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
}
else
{
lean_object* v___x_260_; 
lean_dec(v___x_241_);
lean_del_object(v___x_233_);
lean_dec(v_val_231_);
v___x_260_ = lean_box(0);
return v___x_260_;
}
}
}
}
}
else
{
lean_object* v___x_230_; 
lean_dec(v_prev_x3f_227_);
v___x_230_ = lean_box(0);
return v___x_230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit___boxed(lean_object* v_range_263_, lean_object* v_stx_264_, lean_object* v_prev_x3f_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_263_, v_stx_264_, v_prev_x3f_265_);
lean_dec(v_stx_264_);
lean_dec_ref(v_range_263_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge(lean_object* v_r_u2081_267_, lean_object* v_r_u2082_268_){
_start:
{
if (lean_obj_tag(v_r_u2081_267_) == 1)
{
lean_object* v_val_269_; 
v_val_269_ = lean_ctor_get(v_r_u2081_267_, 0);
if (lean_obj_tag(v_val_269_) == 1)
{
uint8_t v_preferred_270_; 
v_preferred_270_ = lean_ctor_get_uint8(v_val_269_, sizeof(void*)*2);
if (v_preferred_270_ == 1)
{
if (lean_ptr_tag(v_r_u2082_268_) == 1)
{
uint8_t v_preferred_271_; 
v_preferred_271_ = lean_ctor_get_uint8(v_r_u2082_268_, sizeof(void*)*2);
if (v_preferred_271_ == 0)
{
lean_inc_ref(v_val_269_);
return v_val_269_;
}
else
{
lean_inc_ref(v_r_u2082_268_);
return v_r_u2082_268_;
}
}
else
{
lean_inc_ref(v_r_u2082_268_);
return v_r_u2082_268_;
}
}
else
{
lean_inc_ref(v_r_u2082_268_);
return v_r_u2082_268_;
}
}
else
{
lean_inc_ref(v_r_u2082_268_);
return v_r_u2082_268_;
}
}
else
{
lean_inc_ref(v_r_u2082_268_);
return v_r_u2082_268_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge___boxed(lean_object* v_r_u2081_272_, lean_object* v_r_u2082_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge(v_r_u2081_272_, v_r_u2082_273_);
lean_dec_ref(v_r_u2082_273_);
lean_dec(v_r_u2081_272_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(lean_object* v_upperBound_278_, lean_object* v___x_279_, lean_object* v_range_280_, lean_object* v_a_281_, lean_object* v_b_282_){
_start:
{
lean_object* v_a_284_; uint8_t v___x_288_; 
v___x_288_ = lean_nat_dec_lt(v_a_281_, v_upperBound_278_);
if (v___x_288_ == 0)
{
lean_dec(v_a_281_);
lean_dec_ref(v_range_280_);
lean_inc_ref(v_b_282_);
return v_b_282_;
}
else
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; lean_object* v___x_295_; 
v___x_289_ = lean_box(0);
v___x_290_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___closed__0));
v___x_291_ = lean_unsigned_to_nat(2u);
v___x_292_ = lean_nat_mul(v___x_291_, v_a_281_);
v___x_293_ = l_Lean_Syntax_getArg(v___x_279_, v___x_292_);
lean_dec(v___x_292_);
v___x_294_ = 0;
v___x_295_ = l_Lean_Syntax_getPos_x3f(v___x_293_, v___x_294_);
lean_dec(v___x_293_);
if (lean_obj_tag(v___x_295_) == 1)
{
lean_object* v_val_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_314_; 
v_val_296_ = lean_ctor_get(v___x_295_, 0);
v_isSharedCheck_314_ = !lean_is_exclusive(v___x_295_);
if (v_isSharedCheck_314_ == 0)
{
v___x_298_ = v___x_295_;
v_isShared_299_ = v_isSharedCheck_314_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_val_296_);
lean_dec(v___x_295_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_314_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
lean_object* v_stop_300_; uint8_t v___x_301_; 
v_stop_300_ = lean_ctor_get(v_range_280_, 1);
v___x_301_ = lean_nat_dec_lt(v_stop_300_, v_val_296_);
lean_dec(v_val_296_);
if (v___x_301_ == 0)
{
lean_del_object(v___x_298_);
v_a_284_ = v___x_290_;
goto v___jp_283_;
}
else
{
lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_311_; 
v_isSharedCheck_311_ = !lean_is_exclusive(v_range_280_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; lean_object* v_unused_313_; 
v_unused_312_ = lean_ctor_get(v_range_280_, 1);
lean_dec(v_unused_312_);
v_unused_313_ = lean_ctor_get(v_range_280_, 0);
lean_dec(v_unused_313_);
v___x_303_ = v_range_280_;
v_isShared_304_ = v_isSharedCheck_311_;
goto v_resetjp_302_;
}
else
{
lean_dec(v_range_280_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_311_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v___x_306_; 
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 0, v_a_281_);
v___x_306_ = v___x_298_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_a_281_);
v___x_306_ = v_reuseFailAlloc_310_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
lean_object* v___x_308_; 
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 1, v___x_289_);
lean_ctor_set(v___x_303_, 0, v___x_306_);
v___x_308_ = v___x_303_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_306_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v___x_289_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
}
}
else
{
lean_dec(v___x_295_);
v_a_284_ = v___x_290_;
goto v___jp_283_;
}
}
v___jp_283_:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = lean_unsigned_to_nat(1u);
v___x_286_ = lean_nat_add(v_a_281_, v___x_285_);
lean_dec(v_a_281_);
v_a_281_ = v___x_286_;
v_b_282_ = v_a_284_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___boxed(lean_object* v_upperBound_315_, lean_object* v___x_316_, lean_object* v_range_317_, lean_object* v_a_318_, lean_object* v_b_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v_upperBound_315_, v___x_316_, v_range_317_, v_a_318_, v_b_319_);
lean_dec_ref(v_b_319_);
lean_dec(v___x_316_);
lean_dec(v_upperBound_315_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(lean_object* v_stx_321_, lean_object* v_a_322_, uint8_t v___x_323_, lean_object* v_snd_324_, lean_object* v_____r_325_, lean_object* v_childRes_326_){
_start:
{
lean_object* v___y_328_; lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = l_Lean_Syntax_getArg(v_stx_321_, v_a_322_);
v___x_333_ = l_Lean_Syntax_getTailPos_x3f(v___x_332_, v___x_323_);
lean_dec(v___x_332_);
if (!lean_is_scalar(v___x_333_))
{
lean_dec(v_snd_324_);
v___y_328_ = v___x_333_;
goto v___jp_327_;
}
else
{
v___y_328_ = v_snd_324_;
goto v___jp_327_;
}
v___jp_327_:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_329_, 0, v_childRes_326_);
lean_ctor_set(v___x_329_, 1, v___y_328_);
v___x_330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
v___x_331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_331_, 0, v___x_330_);
return v___x_331_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0___boxed(lean_object* v_stx_334_, lean_object* v_a_335_, lean_object* v___x_336_, lean_object* v_snd_337_, lean_object* v_____r_338_, lean_object* v_childRes_339_){
_start:
{
uint8_t v___x_2752__boxed_340_; lean_object* v_res_341_; 
v___x_2752__boxed_340_ = lean_unbox(v___x_336_);
v_res_341_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_334_, v_a_335_, v___x_2752__boxed_340_, v_snd_337_, v_____r_338_, v_childRes_339_);
lean_dec(v_a_335_);
lean_dec(v_stx_334_);
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(lean_object* v___y_352_, lean_object* v___x_353_, lean_object* v_range_354_, lean_object* v___x_355_, lean_object* v_preferred_356_, lean_object* v_a_357_, lean_object* v_b_358_){
_start:
{
lean_object* v_inner_359_; lean_object* v_next_360_; 
v_inner_359_ = lean_ctor_get(v_a_357_, 2);
lean_inc(v_inner_359_);
v_next_360_ = lean_ctor_get(v_inner_359_, 0);
lean_inc(v_next_360_);
if (!lean_is_scalar(v_next_360_))
{
lean_object* v_nextIdx_362_; lean_object* v_n_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_422_; 
v_nextIdx_362_ = lean_ctor_get(v_a_357_, 0);
v_n_363_ = lean_ctor_get(v_a_357_, 1);
v_isSharedCheck_422_ = !lean_is_exclusive(v_a_357_);
if (v_isSharedCheck_422_ == 0)
{
lean_object* v_unused_423_; 
v_unused_423_ = lean_ctor_get(v_a_357_, 2);
lean_dec(v_unused_423_);
v___x_365_ = v_a_357_;
v_isShared_366_ = v_isSharedCheck_422_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_n_363_);
lean_inc(v_nextIdx_362_);
lean_dec(v_a_357_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_422_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v_upperBound_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_420_; 
v_upperBound_367_ = lean_ctor_get(v_inner_359_, 1);
v_isSharedCheck_420_ = !lean_is_exclusive(v_inner_359_);
if (v_isSharedCheck_420_ == 0)
{
lean_object* v_unused_421_; 
v_unused_421_ = lean_ctor_get(v_inner_359_, 0);
lean_dec(v_unused_421_);
v___x_369_ = v_inner_359_;
v_isShared_370_ = v_isSharedCheck_420_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_upperBound_367_);
lean_dec(v_inner_359_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_420_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v_val_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_419_; 
v_val_371_ = lean_ctor_get(v_next_360_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v_next_360_);
if (v_isSharedCheck_419_ == 0)
{
v___x_373_ = v_next_360_;
v_isShared_374_ = v_isSharedCheck_419_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_val_371_);
lean_dec(v_next_360_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_419_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_375_ = lean_nat_add(v_val_371_, v_nextIdx_362_);
lean_dec(v_nextIdx_362_);
lean_dec(v_val_371_);
v___x_376_ = lean_nat_dec_lt(v___x_375_, v_upperBound_367_);
if (v___x_376_ == 0)
{
lean_object* v___x_378_; 
lean_dec(v___x_375_);
lean_del_object(v___x_369_);
lean_dec(v_upperBound_367_);
lean_del_object(v___x_365_);
lean_dec(v_n_363_);
lean_dec_ref(v_preferred_356_);
lean_dec(v___x_355_);
lean_dec_ref(v_range_354_);
lean_dec(v___x_353_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 0, v_b_358_);
v___x_378_ = v___x_373_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v_b_358_);
v___x_378_ = v_reuseFailAlloc_379_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
return v___x_378_;
}
}
else
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_383_; 
v___x_380_ = lean_unsigned_to_nat(1u);
v___x_381_ = lean_nat_add(v___x_375_, v___x_380_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 0, v___x_381_);
v___x_383_ = v___x_373_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_381_);
v___x_383_ = v_reuseFailAlloc_418_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
lean_object* v___x_385_; 
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 0, v___x_383_);
v___x_385_ = v___x_369_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v___x_383_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v_upperBound_367_);
v___x_385_ = v_reuseFailAlloc_417_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_387_; 
lean_inc(v_n_363_);
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 2, v___x_385_);
lean_ctor_set(v___x_365_, 0, v_n_363_);
v___x_387_ = v___x_365_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v_n_363_);
lean_ctor_set(v_reuseFailAlloc_416_, 1, v_n_363_);
lean_ctor_set(v_reuseFailAlloc_416_, 2, v___x_385_);
v___x_387_ = v_reuseFailAlloc_416_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v_val_389_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_394_ = l_Lean_Syntax_getArg(v___x_353_, v___x_375_);
v___x_395_ = lean_box(0);
v___x_396_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_354_, v___x_394_, v___x_395_);
if (lean_obj_tag(v___x_396_) == 1)
{
lean_object* v_val_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v_val_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_val_397_);
lean_dec_ref_known(v___x_396_, 1);
lean_inc(v___x_353_);
v___x_398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_398_, 0, v___x_353_);
lean_ctor_set(v___x_398_, 1, v___x_375_);
lean_inc(v___x_355_);
v___x_399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_399_, 0, v___x_398_);
lean_ctor_set(v___x_399_, 1, v___x_355_);
lean_inc(v___x_394_);
lean_inc_ref(v___x_399_);
lean_inc_ref(v_range_354_);
lean_inc_ref(v_preferred_356_);
v___x_400_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_356_, v_range_354_, v___x_399_, v___x_394_, v___x_395_);
if (!lean_is_scalar(v___x_400_))
{
lean_object* v_val_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_414_; 
v_val_401_ = lean_ctor_get(v___x_400_, 0);
v_isSharedCheck_414_ = !lean_is_exclusive(v___x_400_);
if (v_isSharedCheck_414_ == 0)
{
v___x_403_ = v___x_400_;
v_isShared_404_ = v_isSharedCheck_414_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_val_401_);
lean_dec(v___x_400_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_414_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
if (!lean_is_scalar(v_val_401_))
{
lean_object* v_val_413_; 
lean_del_object(v___x_403_);
lean_dec_ref_known(v___x_399_, 2);
lean_dec(v_val_397_);
lean_dec(v___x_394_);
v_val_413_ = lean_ctor_get(v_val_401_, 0);
lean_inc(v_val_413_);
lean_dec_ref_known(v_val_401_, 1);
v_val_389_ = v_val_413_;
goto v___jp_388_;
}
else
{
uint8_t v___x_405_; 
v___x_405_ = lean_unbox(v_val_397_);
lean_dec(v_val_397_);
if (v___x_405_ == 0)
{
lean_del_object(v___x_403_);
lean_dec_ref_known(v___x_399_, 2);
lean_dec(v___x_394_);
v_a_357_ = v___x_387_;
goto _start;
}
else
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_411_; 
v___x_407_ = lean_unsigned_to_nat(0u);
v___x_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_408_, 0, v___x_394_);
lean_ctor_set(v___x_408_, 1, v___x_407_);
v___x_409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
lean_ctor_set(v___x_409_, 1, v___x_399_);
if (v_isShared_404_ == 0)
{
lean_ctor_set_tag(v___x_403_, 0);
lean_ctor_set(v___x_403_, 0, v___x_409_);
v___x_411_ = v___x_403_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_409_);
v___x_411_ = v_reuseFailAlloc_412_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
v_val_389_ = v___x_411_;
goto v___jp_388_;
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_399_, 2);
lean_dec(v_val_397_);
lean_dec(v___x_394_);
lean_dec_ref(v___x_387_);
lean_dec(v_b_358_);
lean_dec_ref(v_preferred_356_);
lean_dec(v___x_355_);
lean_dec_ref(v_range_354_);
lean_dec(v___x_353_);
return v___x_400_;
}
}
else
{
lean_dec(v___x_396_);
lean_dec(v___x_394_);
lean_dec(v___x_375_);
v_a_357_ = v___x_387_;
goto _start;
}
v___jp_388_:
{
if (!lean_is_scalar(v_b_358_))
{
lean_object* v___x_393_; 
lean_dec_ref_known(v_b_358_, 1);
lean_dec_ref(v_val_389_);
lean_dec_ref(v___x_387_);
lean_dec_ref(v_preferred_356_);
lean_dec(v___x_355_);
lean_dec_ref(v_range_354_);
lean_dec(v___x_353_);
v___x_393_ = lean_box(0);
return v___x_393_;
}
else
{
lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_390_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge(v___y_352_, v_val_389_);
lean_dec_ref(v_val_389_);
v___x_391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
v_a_357_ = v___x_387_;
v_b_358_ = v___x_391_;
goto _start;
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
lean_object* v___x_361_; 
lean_dec(v_inner_359_);
lean_dec_ref(v_a_357_);
lean_dec_ref(v_preferred_356_);
lean_dec(v___x_355_);
lean_dec_ref(v_range_354_);
lean_dec(v___x_353_);
v___x_361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_361_, 0, v_b_358_);
return v___x_361_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(lean_object* v_preferred_430_, lean_object* v_range_431_, lean_object* v_stack_432_, lean_object* v_stx_433_, lean_object* v_prev_x3f_434_){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v___x_437_; 
lean_inc(v_stx_433_);
v___x_435_ = l_Lean_Syntax_getKind(v_stx_433_);
v___x_436_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3));
v___x_437_ = lean_name_eq(v___x_435_, v___x_436_);
lean_dec(v___x_435_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v_childRes_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_438_ = l_Lean_Syntax_getNumArgs(v_stx_433_);
v___x_439_ = lean_unsigned_to_nat(0u);
v_childRes_440_ = lean_box(0);
v___x_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_441_, 0, v_childRes_440_);
lean_ctor_set(v___x_441_, 1, v_prev_x3f_434_);
v___x_442_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v___x_438_, v_stx_433_, v_range_431_, v_stack_432_, v_preferred_430_, v___x_439_, v___x_441_);
lean_dec(v___x_438_);
if (!lean_is_scalar(v___x_442_))
{
lean_object* v_val_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_451_; 
v_val_443_ = lean_ctor_get(v___x_442_, 0);
v_isSharedCheck_451_ = !lean_is_exclusive(v___x_442_);
if (v_isSharedCheck_451_ == 0)
{
v___x_445_ = v___x_442_;
v_isShared_446_ = v_isSharedCheck_451_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_val_443_);
lean_dec(v___x_442_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_451_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v_fst_447_; lean_object* v___x_449_; 
v_fst_447_ = lean_ctor_get(v_val_443_, 0);
lean_inc(v_fst_447_);
lean_dec(v_val_443_);
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 0, v_fst_447_);
v___x_449_ = v___x_445_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v_fst_447_);
v___x_449_ = v_reuseFailAlloc_450_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
return v___x_449_;
}
}
}
else
{
return v_childRes_440_;
}
}
else
{
lean_object* v___x_452_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v___y_474_; lean_object* v___y_475_; lean_object* v___y_476_; uint8_t v___y_477_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v_bracket_485_; lean_object* v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___y_494_; 
lean_dec(v_prev_x3f_434_);
v___x_452_ = lean_unsigned_to_nat(0u);
v___x_482_ = l_Lean_Syntax_getArg(v_stx_433_, v___x_452_);
lean_inc(v___x_482_);
v___x_483_ = l_Lean_Syntax_getKind(v___x_482_);
v___x_484_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6));
v_bracket_485_ = lean_name_eq(v___x_483_, v___x_484_);
lean_dec(v___x_483_);
if (v_bracket_485_ == 0)
{
v___y_494_ = v___x_452_;
goto v___jp_493_;
}
else
{
lean_object* v___x_513_; 
v___x_513_ = lean_unsigned_to_nat(1u);
v___y_494_ = v___x_513_;
goto v___jp_493_;
}
v___jp_453_:
{
lean_object* v_childRes_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v_childRes_457_ = lean_box(0);
v___x_458_ = l_Lean_Syntax_getNumArgs(v___y_455_);
v___x_459_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__4));
v___x_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v___x_458_);
v___x_461_ = lean_unsigned_to_nat(1u);
v___x_462_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_462_, 0, v___x_452_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
lean_ctor_set(v___x_462_, 2, v___x_460_);
v___x_463_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_456_, v___y_455_, v_range_431_, v___y_454_, v_preferred_430_, v___x_462_, v_childRes_457_);
if (!lean_is_scalar(v___x_463_))
{
lean_object* v_val_464_; 
v_val_464_ = lean_ctor_get(v___x_463_, 0);
if (!lean_is_scalar(v_val_464_))
{
lean_dec(v___y_456_);
return v___x_463_;
}
else
{
lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_471_; 
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_463_);
if (v_isSharedCheck_471_ == 0)
{
lean_object* v_unused_472_; 
v_unused_472_ = lean_ctor_get(v___x_463_, 0);
lean_dec(v_unused_472_);
v___x_466_ = v___x_463_;
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
else
{
lean_dec(v___x_463_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
lean_ctor_set(v___x_466_, 0, v___y_456_);
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v___y_456_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
}
else
{
lean_dec(v___y_456_);
return v___x_463_;
}
}
v___jp_473_:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
lean_inc(v___y_476_);
v___x_478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_478_, 0, v___y_476_);
lean_ctor_set(v___x_478_, 1, v___x_452_);
lean_inc(v___y_475_);
v___x_479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
lean_ctor_set(v___x_479_, 1, v___y_475_);
v___x_480_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_480_, 0, v___y_474_);
lean_ctor_set(v___x_480_, 1, v___x_479_);
lean_ctor_set_uint8(v___x_480_, sizeof(void*)*2, v___y_477_);
v___x_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_481_, 0, v___x_480_);
v___y_454_ = v___y_475_;
v___y_455_ = v___y_476_;
v___y_456_ = v___x_481_;
goto v___jp_453_;
}
v___jp_486_:
{
if (v_bracket_485_ == 0)
{
lean_object* v___x_491_; uint8_t v___x_492_; 
lean_inc_ref(v_preferred_430_);
v___x_491_ = lean_apply_1(v_preferred_430_, v___y_487_);
v___x_492_ = lean_unbox(v___x_491_);
v___y_474_ = v___y_490_;
v___y_475_ = v___y_488_;
v___y_476_ = v___y_489_;
v___y_477_ = v___x_492_;
goto v___jp_473_;
}
else
{
lean_dec(v___y_487_);
v___y_474_ = v___y_490_;
v___y_475_ = v___y_488_;
v___y_476_ = v___y_489_;
v___y_477_ = v___x_437_;
goto v___jp_473_;
}
}
v___jp_493_:
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v___x_501_; lean_object* v___x_502_; 
lean_inc(v___y_494_);
lean_inc(v___x_482_);
v___x_495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_495_, 0, v___x_482_);
lean_ctor_set(v___x_495_, 1, v___y_494_);
v___x_496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_496_, 0, v_stx_433_);
lean_ctor_set(v___x_496_, 1, v___x_452_);
v___x_497_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_497_, 0, v___x_496_);
lean_ctor_set(v___x_497_, 1, v_stack_432_);
v___x_498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_495_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
v___x_499_ = l_Lean_Syntax_getArg(v___x_482_, v___y_494_);
lean_dec(v___y_494_);
lean_dec(v___x_482_);
v___x_500_ = l_Lean_Syntax_getArg(v___x_499_, v___x_452_);
v___x_501_ = 0;
v___x_502_ = l_Lean_Syntax_getPos_x3f(v___x_500_, v___x_501_);
lean_dec(v___x_500_);
if (!lean_is_scalar(v___x_502_))
{
lean_object* v_val_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v_fst_508_; 
v_val_504_ = lean_ctor_get(v___x_502_, 0);
lean_inc(v_val_504_);
lean_dec_ref_known(v___x_502_, 1);
v___x_505_ = l_Lean_Syntax_getNumArgs(v___x_499_);
v___x_506_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___closed__0));
lean_inc_ref(v_range_431_);
v___x_507_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v___x_505_, v___x_499_, v_range_431_, v___x_452_, v___x_506_);
v_fst_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_fst_508_);
lean_dec_ref(v___x_507_);
if (!lean_is_scalar(v_fst_508_))
{
lean_object* v_val_512_; 
lean_dec(v___x_505_);
v_val_512_ = lean_ctor_get(v_fst_508_, 0);
lean_inc(v_val_512_);
lean_dec_ref_known(v_fst_508_, 1);
v___y_487_ = v_val_504_;
v___y_488_ = v___x_498_;
v___y_489_ = v___x_499_;
v___y_490_ = v_val_512_;
goto v___jp_486_;
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_509_ = lean_unsigned_to_nat(1u);
v___x_510_ = lean_nat_add(v___x_505_, v___x_509_);
lean_dec(v___x_505_);
v___x_511_ = lean_nat_shiftr(v___x_510_, v___x_509_);
lean_dec(v___x_510_);
v___y_487_ = v_val_504_;
v___y_488_ = v___x_498_;
v___y_489_ = v___x_499_;
v___y_490_ = v___x_511_;
goto v___jp_486_;
}
}
else
{
lean_object* v___x_503_; 
v___x_503_ = lean_box(0);
v___y_454_ = v___x_498_;
v___y_455_ = v___x_499_;
v___y_456_ = v___x_503_;
goto v___jp_453_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(lean_object* v_upperBound_514_, lean_object* v_stx_515_, lean_object* v_range_516_, lean_object* v_stack_517_, lean_object* v_preferred_518_, lean_object* v_a_519_, lean_object* v_b_520_){
_start:
{
lean_object* v___y_522_; uint8_t v___x_537_; 
v___x_537_ = lean_nat_dec_lt(v_a_519_, v_upperBound_514_);
if (v___x_537_ == 0)
{
lean_object* v___x_538_; 
lean_dec(v_a_519_);
lean_dec_ref(v_preferred_518_);
lean_dec(v_stack_517_);
lean_dec_ref(v_range_516_);
lean_dec(v_stx_515_);
v___x_538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_538_, 0, v_b_520_);
return v___x_538_;
}
else
{
lean_object* v_fst_539_; lean_object* v_snd_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_560_; 
v_fst_539_ = lean_ctor_get(v_b_520_, 0);
v_snd_540_ = lean_ctor_get(v_b_520_, 1);
v_isSharedCheck_560_ = !lean_is_exclusive(v_b_520_);
if (v_isSharedCheck_560_ == 0)
{
v___x_542_ = v_b_520_;
v_isShared_543_ = v_isSharedCheck_560_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_snd_540_);
lean_inc(v_fst_539_);
lean_dec(v_b_520_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_560_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = l_Lean_Syntax_getArg(v_stx_515_, v_a_519_);
lean_inc(v_snd_540_);
v___x_545_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_516_, v___x_544_, v_snd_540_);
if (lean_obj_tag(v___x_545_) == 1)
{
lean_object* v___x_547_; 
lean_dec_ref_known(v___x_545_, 1);
lean_inc(v_a_519_);
lean_inc(v_stx_515_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v_a_519_);
lean_ctor_set(v___x_542_, 0, v_stx_515_);
v___x_547_ = v___x_542_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_stx_515_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v_a_519_);
v___x_547_ = v_reuseFailAlloc_557_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___x_548_; lean_object* v___x_549_; 
lean_inc(v_stack_517_);
v___x_548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
lean_ctor_set(v___x_548_, 1, v_stack_517_);
lean_inc(v_snd_540_);
lean_inc_ref(v_range_516_);
lean_inc_ref(v_preferred_518_);
v___x_549_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_518_, v_range_516_, v___x_548_, v___x_544_, v_snd_540_);
if (!lean_is_scalar(v___x_549_))
{
lean_object* v_val_551_; 
v_val_551_ = lean_ctor_get(v___x_549_, 0);
lean_inc(v_val_551_);
lean_dec_ref_known(v___x_549_, 1);
if (lean_obj_tag(v_val_551_) == 1)
{
if (!lean_is_scalar(v_fst_539_))
{
lean_object* v___x_554_; 
lean_dec_ref_known(v_fst_539_, 1);
lean_dec_ref_known(v_val_551_, 1);
lean_dec(v_snd_540_);
lean_dec(v_a_519_);
lean_dec_ref(v_preferred_518_);
lean_dec(v_stack_517_);
lean_dec_ref(v_range_516_);
lean_dec(v_stx_515_);
v___x_554_ = lean_box(0);
return v___x_554_;
}
else
{
lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_552_ = lean_box(0);
v___x_553_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_515_, v_a_519_, v___x_537_, v_snd_540_, v___x_552_, v_val_551_);
v___y_522_ = v___x_553_;
goto v___jp_521_;
}
}
else
{
lean_object* v___x_555_; lean_object* v___x_556_; 
lean_dec(v_val_551_);
v___x_555_ = lean_box(0);
v___x_556_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_515_, v_a_519_, v___x_537_, v_snd_540_, v___x_555_, v_fst_539_);
v___y_522_ = v___x_556_;
goto v___jp_521_;
}
}
else
{
lean_object* v___x_550_; 
lean_dec(v_snd_540_);
lean_dec(v_fst_539_);
lean_dec(v_a_519_);
lean_dec_ref(v_preferred_518_);
lean_dec(v_stack_517_);
lean_dec_ref(v_range_516_);
lean_dec(v_stx_515_);
v___x_550_ = lean_box(0);
return v___x_550_;
}
}
}
else
{
lean_object* v___x_558_; lean_object* v___x_559_; 
lean_dec(v___x_545_);
lean_dec(v___x_544_);
lean_del_object(v___x_542_);
v___x_558_ = lean_box(0);
v___x_559_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_515_, v_a_519_, v___x_537_, v_snd_540_, v___x_558_, v_fst_539_);
v___y_522_ = v___x_559_;
goto v___jp_521_;
}
}
}
v___jp_521_:
{
if (!lean_is_scalar(v___y_522_))
{
lean_object* v_val_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_536_; 
v_val_524_ = lean_ctor_get(v___y_522_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v___y_522_);
if (v_isSharedCheck_536_ == 0)
{
v___x_526_ = v___y_522_;
v_isShared_527_ = v_isSharedCheck_536_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_val_524_);
lean_dec(v___y_522_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_536_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
if (lean_obj_tag(v_val_524_) == 0)
{
lean_object* v_a_528_; lean_object* v___x_530_; 
lean_dec(v_a_519_);
lean_dec_ref(v_preferred_518_);
lean_dec(v_stack_517_);
lean_dec_ref(v_range_516_);
lean_dec(v_stx_515_);
v_a_528_ = lean_ctor_get(v_val_524_, 0);
lean_inc(v_a_528_);
lean_dec_ref_known(v_val_524_, 1);
if (v_isShared_527_ == 0)
{
lean_ctor_set(v___x_526_, 0, v_a_528_);
v___x_530_ = v___x_526_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v_a_528_);
v___x_530_ = v_reuseFailAlloc_531_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
return v___x_530_;
}
}
else
{
lean_object* v_a_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
lean_del_object(v___x_526_);
v_a_532_ = lean_ctor_get(v_val_524_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v_val_524_, 1);
v___x_533_ = lean_unsigned_to_nat(1u);
v___x_534_ = lean_nat_add(v_a_519_, v___x_533_);
lean_dec(v_a_519_);
v_a_519_ = v___x_534_;
v_b_520_ = v_a_532_;
goto _start;
}
}
}
else
{
lean_object* v___x_523_; 
lean_dec(v_a_519_);
lean_dec_ref(v_preferred_518_);
lean_dec(v_stack_517_);
lean_dec_ref(v_range_516_);
lean_dec(v_stx_515_);
v___x_523_ = lean_box(0);
return v___x_523_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___boxed(lean_object* v_upperBound_561_, lean_object* v_stx_562_, lean_object* v_range_563_, lean_object* v_stack_564_, lean_object* v_preferred_565_, lean_object* v_a_566_, lean_object* v_b_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v_upperBound_561_, v_stx_562_, v_range_563_, v_stack_564_, v_preferred_565_, v_a_566_, v_b_567_);
lean_dec(v_upperBound_561_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg___boxed(lean_object* v___y_569_, lean_object* v___x_570_, lean_object* v_range_571_, lean_object* v___x_572_, lean_object* v_preferred_573_, lean_object* v_a_574_, lean_object* v_b_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_569_, v___x_570_, v_range_571_, v___x_572_, v_preferred_573_, v_a_574_, v_b_575_);
lean_dec(v___y_569_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0(lean_object* v_upperBound_577_, lean_object* v_stx_578_, lean_object* v_range_579_, lean_object* v_stack_580_, lean_object* v_preferred_581_, lean_object* v_inst_582_, lean_object* v_R_583_, lean_object* v_a_584_, lean_object* v_b_585_, lean_object* v_c_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v_upperBound_577_, v_stx_578_, v_range_579_, v_stack_580_, v_preferred_581_, v_a_584_, v_b_585_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___boxed(lean_object* v_upperBound_588_, lean_object* v_stx_589_, lean_object* v_range_590_, lean_object* v_stack_591_, lean_object* v_preferred_592_, lean_object* v_inst_593_, lean_object* v_R_594_, lean_object* v_a_595_, lean_object* v_b_596_, lean_object* v_c_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0(v_upperBound_588_, v_stx_589_, v_range_590_, v_stack_591_, v_preferred_592_, v_inst_593_, v_R_594_, v_a_595_, v_b_596_, v_c_597_);
lean_dec(v_upperBound_588_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1(lean_object* v___y_599_, lean_object* v___x_600_, lean_object* v_range_601_, lean_object* v___x_602_, lean_object* v_preferred_603_, lean_object* v_inst_604_, lean_object* v_R_605_, lean_object* v_a_606_, lean_object* v_b_607_, lean_object* v_c_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_599_, v___x_600_, v_range_601_, v___x_602_, v_preferred_603_, v_a_606_, v_b_607_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___boxed(lean_object* v___y_610_, lean_object* v___x_611_, lean_object* v_range_612_, lean_object* v___x_613_, lean_object* v_preferred_614_, lean_object* v_inst_615_, lean_object* v_R_616_, lean_object* v_a_617_, lean_object* v_b_618_, lean_object* v_c_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1(v___y_610_, v___x_611_, v_range_612_, v___x_613_, v_preferred_614_, v_inst_615_, v_R_616_, v_a_617_, v_b_618_, v_c_619_);
lean_dec(v___y_610_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2(lean_object* v_upperBound_621_, lean_object* v___x_622_, lean_object* v_range_623_, lean_object* v_inst_624_, lean_object* v_R_625_, lean_object* v_a_626_, lean_object* v_b_627_, lean_object* v_c_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v_upperBound_621_, v___x_622_, v_range_623_, v_a_626_, v_b_627_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___boxed(lean_object* v_upperBound_630_, lean_object* v___x_631_, lean_object* v_range_632_, lean_object* v_inst_633_, lean_object* v_R_634_, lean_object* v_a_635_, lean_object* v_b_636_, lean_object* v_c_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2(v_upperBound_630_, v___x_631_, v_range_632_, v_inst_633_, v_R_634_, v_a_635_, v_b_636_, v_c_637_);
lean_dec_ref(v_b_636_);
lean_dec(v___x_631_);
lean_dec(v_upperBound_630_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findTactic_x3f(lean_object* v_preferred_639_, lean_object* v_range_640_, lean_object* v_root_641_){
_start:
{
lean_object* v___x_642_; lean_object* v___x_643_; 
v___x_642_ = lean_box(0);
v___x_643_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_640_, v_root_641_, v___x_642_);
if (!lean_is_scalar(v___x_643_))
{
lean_object* v___x_644_; lean_object* v___x_645_; 
lean_dec_ref_known(v___x_643_, 1);
v___x_644_ = lean_box(0);
v___x_645_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_639_, v_range_640_, v___x_644_, v_root_641_, v___x_642_);
if (!lean_is_scalar(v___x_645_))
{
lean_object* v_val_646_; 
v_val_646_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_val_646_);
lean_dec_ref_known(v___x_645_, 1);
return v_val_646_;
}
else
{
return v___x_642_;
}
}
else
{
lean_dec(v_root_641_);
lean_dec_ref(v_range_640_);
lean_dec_ref(v_preferred_639_);
return v___x_642_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(lean_object* v_ctx_x3f_659_, lean_object* v_i_660_, lean_object* v_kind_661_, lean_object* v_tgtRange_662_, lean_object* v_f_663_, uint8_t v_canonicalOnly_664_, lean_object* v_as_665_, size_t v_sz_666_, size_t v_i_667_, lean_object* v_b_668_){
_start:
{
uint8_t v___x_669_; 
v___x_669_ = lean_usize_dec_lt(v_i_667_, v_sz_666_);
if (v___x_669_ == 0)
{
lean_object* v___x_670_; 
lean_dec_ref(v_f_663_);
lean_dec(v_ctx_x3f_659_);
v___x_670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_670_, 0, v_b_668_);
return v___x_670_;
}
else
{
lean_object* v_snd_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_689_; 
v_snd_671_ = lean_ctor_get(v_b_668_, 1);
v_isSharedCheck_689_ = !lean_is_exclusive(v_b_668_);
if (v_isSharedCheck_689_ == 0)
{
lean_object* v_unused_690_; 
v_unused_690_ = lean_ctor_get(v_b_668_, 0);
lean_dec(v_unused_690_);
v___x_673_ = v_b_668_;
v_isShared_674_ = v_isSharedCheck_689_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_snd_671_);
lean_dec(v_b_668_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_689_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v___x_675_; lean_object* v_a_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_675_ = lean_box(0);
v_a_676_ = lean_array_uget_borrowed(v_as_665_, v_i_667_);
lean_inc(v_ctx_x3f_659_);
v___x_677_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_659_, v_i_660_);
lean_inc_ref(v_f_663_);
lean_inc(v_a_676_);
v___x_678_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_661_, v_tgtRange_662_, v___x_677_, v_a_676_, v_f_663_, v_canonicalOnly_664_);
if (lean_obj_tag(v___x_678_) == 1)
{
lean_object* v___x_680_; 
lean_dec_ref(v_f_663_);
lean_dec(v_ctx_x3f_659_);
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 1, v___x_675_);
lean_ctor_set(v___x_673_, 0, v___x_678_);
v___x_680_ = v___x_673_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_678_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v___x_675_);
v___x_680_ = v_reuseFailAlloc_684_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
v___x_682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
lean_ctor_set(v___x_682_, 1, v_snd_671_);
v___x_683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_683_, 0, v___x_682_);
return v___x_683_;
}
}
else
{
lean_object* v___x_685_; size_t v___x_686_; size_t v___x_687_; 
lean_dec(v___x_678_);
lean_del_object(v___x_673_);
lean_dec(v_snd_671_);
v___x_685_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__1));
v___x_686_ = ((size_t)1ULL);
v___x_687_ = lean_usize_add(v_i_667_, v___x_686_);
v_i_667_ = v___x_687_;
v_b_668_ = v___x_685_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(lean_object* v_ctx_x3f_691_, lean_object* v_i_692_, lean_object* v_kind_693_, lean_object* v_tgtRange_694_, lean_object* v_f_695_, uint8_t v_canonicalOnly_696_, lean_object* v_as_697_, size_t v_sz_698_, size_t v_i_699_, lean_object* v_b_700_){
_start:
{
uint8_t v___x_701_; 
v___x_701_ = lean_usize_dec_lt(v_i_699_, v_sz_698_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; 
lean_dec_ref(v_f_695_);
lean_dec(v_ctx_x3f_691_);
v___x_702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_702_, 0, v_b_700_);
return v___x_702_;
}
else
{
lean_object* v_snd_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_721_; 
v_snd_703_ = lean_ctor_get(v_b_700_, 1);
v_isSharedCheck_721_ = !lean_is_exclusive(v_b_700_);
if (v_isSharedCheck_721_ == 0)
{
lean_object* v_unused_722_; 
v_unused_722_ = lean_ctor_get(v_b_700_, 0);
lean_dec(v_unused_722_);
v___x_705_ = v_b_700_;
v_isShared_706_ = v_isSharedCheck_721_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_snd_703_);
lean_dec(v_b_700_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_721_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_707_; lean_object* v_a_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_707_ = lean_box(0);
v_a_708_ = lean_array_uget_borrowed(v_as_697_, v_i_699_);
lean_inc(v_ctx_x3f_691_);
v___x_709_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_691_, v_i_692_);
lean_inc_ref(v_f_695_);
lean_inc(v_a_708_);
v___x_710_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_693_, v_tgtRange_694_, v___x_709_, v_a_708_, v_f_695_, v_canonicalOnly_696_);
if (lean_obj_tag(v___x_710_) == 1)
{
lean_object* v___x_712_; 
lean_dec_ref(v_f_695_);
lean_dec(v_ctx_x3f_691_);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v___x_707_);
lean_ctor_set(v___x_705_, 0, v___x_710_);
v___x_712_ = v___x_705_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_710_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v___x_707_);
v___x_712_ = v_reuseFailAlloc_716_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
v___x_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
lean_ctor_set(v___x_714_, 1, v_snd_703_);
v___x_715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
return v___x_715_;
}
}
else
{
lean_object* v___x_717_; size_t v___x_718_; size_t v___x_719_; lean_object* v___x_720_; 
lean_dec(v___x_710_);
lean_del_object(v___x_705_);
lean_dec(v_snd_703_);
v___x_717_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__1));
v___x_718_ = ((size_t)1ULL);
v___x_719_ = lean_usize_add(v_i_699_, v___x_718_);
v___x_720_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(v_ctx_x3f_691_, v_i_692_, v_kind_693_, v_tgtRange_694_, v_f_695_, v_canonicalOnly_696_, v_as_697_, v_sz_698_, v___x_719_, v___x_717_);
return v___x_720_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(lean_object* v_ctx_x3f_723_, lean_object* v_i_724_, lean_object* v_kind_725_, lean_object* v_tgtRange_726_, lean_object* v_f_727_, uint8_t v_canonicalOnly_728_, lean_object* v_t_729_, lean_object* v_init_730_){
_start:
{
lean_object* v_root_731_; lean_object* v_tail_732_; lean_object* v___x_733_; 
v_root_731_ = lean_ctor_get(v_t_729_, 0);
v_tail_732_ = lean_ctor_get(v_t_729_, 1);
lean_inc_ref(v_f_727_);
lean_inc(v_ctx_x3f_723_);
lean_inc_ref(v_init_730_);
v___x_733_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_730_, v_ctx_x3f_723_, v_i_724_, v_kind_725_, v_tgtRange_726_, v_f_727_, v_canonicalOnly_728_, v_root_731_, v_init_730_);
lean_dec_ref(v_init_730_);
if (!lean_is_scalar(v___x_733_))
{
lean_object* v_val_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_759_; 
v_val_735_ = lean_ctor_get(v___x_733_, 0);
v_isSharedCheck_759_ = !lean_is_exclusive(v___x_733_);
if (v_isSharedCheck_759_ == 0)
{
v___x_737_ = v___x_733_;
v_isShared_738_ = v_isSharedCheck_759_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_val_735_);
lean_dec(v___x_733_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_759_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
if (lean_obj_tag(v_val_735_) == 0)
{
lean_object* v_a_739_; lean_object* v___x_741_; 
lean_dec_ref(v_f_727_);
lean_dec(v_ctx_x3f_723_);
v_a_739_ = lean_ctor_get(v_val_735_, 0);
lean_inc(v_a_739_);
lean_dec_ref_known(v_val_735_, 1);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 0, v_a_739_);
v___x_741_ = v___x_737_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_a_739_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
else
{
lean_object* v_a_743_; lean_object* v___x_744_; lean_object* v___x_745_; size_t v_sz_746_; size_t v___x_747_; lean_object* v___x_748_; 
lean_del_object(v___x_737_);
v_a_743_ = lean_ctor_get(v_val_735_, 0);
lean_inc(v_a_743_);
lean_dec_ref_known(v_val_735_, 1);
v___x_744_ = lean_box(0);
v___x_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_744_);
lean_ctor_set(v___x_745_, 1, v_a_743_);
v_sz_746_ = lean_array_size(v_tail_732_);
v___x_747_ = ((size_t)0ULL);
v___x_748_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(v_ctx_x3f_723_, v_i_724_, v_kind_725_, v_tgtRange_726_, v_f_727_, v_canonicalOnly_728_, v_tail_732_, v_sz_746_, v___x_747_, v___x_745_);
if (!lean_is_scalar(v___x_748_))
{
lean_object* v_val_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_758_; 
v_val_749_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_758_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_758_ == 0)
{
v___x_751_ = v___x_748_;
v_isShared_752_ = v_isSharedCheck_758_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_val_749_);
lean_dec(v___x_748_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_758_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v_fst_753_; 
v_fst_753_ = lean_ctor_get(v_val_749_, 0);
if (!lean_is_scalar(v_fst_753_))
{
lean_inc_ref(v_fst_753_);
lean_del_object(v___x_751_);
lean_dec(v_val_749_);
return v_fst_753_;
}
else
{
lean_object* v_snd_754_; lean_object* v___x_756_; 
v_snd_754_ = lean_ctor_get(v_val_749_, 1);
lean_inc(v_snd_754_);
lean_dec(v_val_749_);
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 0, v_snd_754_);
v___x_756_ = v___x_751_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_snd_754_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
}
else
{
return v___x_744_;
}
}
}
}
else
{
lean_object* v___x_734_; 
lean_dec_ref(v_f_727_);
lean_dec(v_ctx_x3f_723_);
v___x_734_ = lean_box(0);
return v___x_734_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findInfoTree_x3f(lean_object* v_kind_760_, lean_object* v_tgtRange_761_, lean_object* v_ctx_x3f_762_, lean_object* v_t_763_, lean_object* v_f_764_, uint8_t v_canonicalOnly_765_){
_start:
{
switch(lean_ptr_tag(v_t_763_))
{
case 0:
{
lean_object* v_i_766_; lean_object* v_t_767_; lean_object* v___x_768_; 
v_i_766_ = lean_ctor_get(v_t_763_, 0);
lean_inc_ref(v_i_766_);
v_t_767_ = lean_ctor_get(v_t_763_, 1);
lean_inc_ref(v_t_767_);
lean_dec_ref_known(v_t_763_, 2);
v___x_768_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_766_, v_ctx_x3f_762_);
v_ctx_x3f_762_ = v___x_768_;
v_t_763_ = v_t_767_;
goto _start;
}
case 1:
{
lean_object* v_i_770_; lean_object* v_children_771_; 
v_i_770_ = lean_ctor_get(v_t_763_, 0);
v_children_771_ = lean_ctor_get(v_t_763_, 1);
if (lean_obj_tag(v_ctx_x3f_762_) == 1)
{
lean_object* v_val_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
v_val_778_ = lean_ctor_get(v_ctx_x3f_762_, 0);
v___x_779_ = l_Lean_Elab_Info_stx(v_i_770_);
v___x_780_ = l_Lean_Syntax_getRange_x3f(v___x_779_, v_canonicalOnly_765_);
if (lean_obj_tag(v___x_780_) == 1)
{
lean_object* v_val_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_794_; 
v_val_781_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_794_ == 0)
{
v___x_783_ = v___x_780_;
v_isShared_784_ = v_isSharedCheck_794_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_val_781_);
lean_dec(v___x_780_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_794_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___x_785_; uint8_t v___x_786_; 
v___x_785_ = l_Lean_Syntax_getKind(v___x_779_);
v___x_786_ = lean_name_eq(v___x_785_, v_kind_760_);
lean_dec(v___x_785_);
if (v___x_786_ == 0)
{
lean_inc_ref(v_children_771_);
lean_inc_ref(v_i_770_);
lean_del_object(v___x_783_);
lean_dec(v_val_781_);
lean_dec_ref_known(v_t_763_, 2);
goto v___jp_772_;
}
else
{
uint8_t v___x_787_; 
v___x_787_ = l_Lean_Syntax_instBEqRange_beq(v_val_781_, v_tgtRange_761_);
lean_dec(v_val_781_);
if (v___x_787_ == 0)
{
lean_inc_ref(v_children_771_);
lean_inc_ref(v_i_770_);
lean_del_object(v___x_783_);
lean_dec_ref_known(v_t_763_, 2);
goto v___jp_772_;
}
else
{
lean_object* v___x_788_; uint8_t v___x_789_; 
lean_inc_ref(v_f_764_);
lean_inc_ref(v_i_770_);
lean_inc(v_val_778_);
v___x_788_ = lean_apply_2(v_f_764_, v_val_778_, v_i_770_);
v___x_789_ = lean_unbox(v___x_788_);
if (v___x_789_ == 0)
{
lean_inc_ref(v_children_771_);
lean_inc_ref(v_i_770_);
lean_del_object(v___x_783_);
lean_dec_ref_known(v_t_763_, 2);
goto v___jp_772_;
}
else
{
lean_object* v___x_790_; lean_object* v___x_792_; 
lean_inc(v_val_778_);
lean_dec_ref_known(v_ctx_x3f_762_, 1);
lean_dec_ref(v_f_764_);
v___x_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_790_, 0, v_val_778_);
lean_ctor_set(v___x_790_, 1, v_t_763_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v___x_790_);
v___x_792_ = v___x_783_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v___x_790_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
}
}
else
{
lean_inc_ref(v_children_771_);
lean_inc_ref(v_i_770_);
lean_dec(v___x_780_);
lean_dec(v___x_779_);
lean_dec_ref_known(v_t_763_, 2);
goto v___jp_772_;
}
}
else
{
lean_inc_ref(v_children_771_);
lean_inc_ref(v_i_770_);
lean_dec_ref_known(v_t_763_, 2);
goto v___jp_772_;
}
v___jp_772_:
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; 
v___x_773_ = lean_box(0);
v___x_774_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__0));
v___x_775_ = l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(v_ctx_x3f_762_, v_i_770_, v_kind_760_, v_tgtRange_761_, v_f_764_, v_canonicalOnly_765_, v_children_771_, v___x_774_);
lean_dec_ref(v_children_771_);
lean_dec_ref(v_i_770_);
if (!lean_is_scalar(v___x_775_))
{
lean_object* v_val_776_; lean_object* v_fst_777_; 
v_val_776_ = lean_ctor_get(v___x_775_, 0);
lean_inc(v_val_776_);
lean_dec_ref_known(v___x_775_, 1);
v_fst_777_ = lean_ctor_get(v_val_776_, 0);
lean_inc(v_fst_777_);
lean_dec(v_val_776_);
if (!lean_is_scalar(v_fst_777_))
{
return v_fst_777_;
}
else
{
return v___x_773_;
}
}
else
{
return v___x_773_;
}
}
}
default: 
{
lean_object* v___x_795_; 
lean_dec_ref(v_f_764_);
lean_dec_ref(v_t_763_);
lean_dec(v_ctx_x3f_762_);
v___x_795_ = lean_box(0);
return v___x_795_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_ctx_x3f_805_, lean_object* v_i_806_, lean_object* v_kind_807_, lean_object* v_tgtRange_808_, lean_object* v_f_809_, uint8_t v_canonicalOnly_810_, lean_object* v_as_811_, size_t v_sz_812_, size_t v_i_813_, lean_object* v_b_814_){
_start:
{
uint8_t v___x_815_; 
v___x_815_ = lean_usize_dec_lt(v_i_813_, v_sz_812_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; 
lean_dec_ref(v_f_809_);
lean_dec(v_ctx_x3f_805_);
v___x_816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_816_, 0, v_b_814_);
return v___x_816_;
}
else
{
lean_object* v_snd_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_836_; 
v_snd_817_ = lean_ctor_get(v_b_814_, 1);
v_isSharedCheck_836_ = !lean_is_exclusive(v_b_814_);
if (v_isSharedCheck_836_ == 0)
{
lean_object* v_unused_837_; 
v_unused_837_ = lean_ctor_get(v_b_814_, 0);
lean_dec(v_unused_837_);
v___x_819_ = v_b_814_;
v_isShared_820_ = v_isSharedCheck_836_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_snd_817_);
lean_dec(v_b_814_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_836_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_821_; lean_object* v_a_822_; lean_object* v___x_823_; lean_object* v___x_824_; 
v___x_821_ = lean_box(0);
v_a_822_ = lean_array_uget_borrowed(v_as_811_, v_i_813_);
lean_inc(v_ctx_x3f_805_);
v___x_823_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_805_, v_i_806_);
lean_inc_ref(v_f_809_);
lean_inc(v_a_822_);
v___x_824_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_807_, v_tgtRange_808_, v___x_823_, v_a_822_, v_f_809_, v_canonicalOnly_810_);
if (lean_obj_tag(v___x_824_) == 1)
{
lean_object* v___x_826_; 
lean_dec_ref(v_f_809_);
lean_dec(v_ctx_x3f_805_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v___x_821_);
lean_ctor_set(v___x_819_, 0, v___x_824_);
v___x_826_ = v___x_819_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v___x_824_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v___x_821_);
v___x_826_ = v_reuseFailAlloc_831_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
v___x_828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
v___x_829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
lean_ctor_set(v___x_829_, 1, v_snd_817_);
v___x_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
return v___x_830_;
}
}
else
{
lean_object* v___x_832_; size_t v___x_833_; size_t v___x_834_; 
lean_dec(v___x_824_);
lean_del_object(v___x_819_);
lean_dec(v_snd_817_);
v___x_832_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__1));
v___x_833_ = ((size_t)1ULL);
v___x_834_ = lean_usize_add(v_i_813_, v___x_833_);
v_i_813_ = v___x_834_;
v_b_814_ = v___x_832_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(lean_object* v_ctx_x3f_838_, lean_object* v_i_839_, lean_object* v_kind_840_, lean_object* v_tgtRange_841_, lean_object* v_f_842_, uint8_t v_canonicalOnly_843_, lean_object* v_as_844_, size_t v_sz_845_, size_t v_i_846_, lean_object* v_b_847_){
_start:
{
uint8_t v___x_848_; 
v___x_848_ = lean_usize_dec_lt(v_i_846_, v_sz_845_);
if (v___x_848_ == 0)
{
lean_object* v___x_849_; 
lean_dec_ref(v_f_842_);
lean_dec(v_ctx_x3f_838_);
v___x_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_849_, 0, v_b_847_);
return v___x_849_;
}
else
{
lean_object* v_snd_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_869_; 
v_snd_850_ = lean_ctor_get(v_b_847_, 1);
v_isSharedCheck_869_ = !lean_is_exclusive(v_b_847_);
if (v_isSharedCheck_869_ == 0)
{
lean_object* v_unused_870_; 
v_unused_870_ = lean_ctor_get(v_b_847_, 0);
lean_dec(v_unused_870_);
v___x_852_ = v_b_847_;
v_isShared_853_ = v_isSharedCheck_869_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_snd_850_);
lean_dec(v_b_847_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_869_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v___x_854_; lean_object* v_a_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_854_ = lean_box(0);
v_a_855_ = lean_array_uget_borrowed(v_as_844_, v_i_846_);
lean_inc(v_ctx_x3f_838_);
v___x_856_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_838_, v_i_839_);
lean_inc_ref(v_f_842_);
lean_inc(v_a_855_);
v___x_857_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_840_, v_tgtRange_841_, v___x_856_, v_a_855_, v_f_842_, v_canonicalOnly_843_);
if (lean_obj_tag(v___x_857_) == 1)
{
lean_object* v___x_859_; 
lean_dec_ref(v_f_842_);
lean_dec(v_ctx_x3f_838_);
if (v_isShared_853_ == 0)
{
lean_ctor_set(v___x_852_, 1, v___x_854_);
lean_ctor_set(v___x_852_, 0, v___x_857_);
v___x_859_ = v___x_852_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_857_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v___x_854_);
v___x_859_ = v_reuseFailAlloc_864_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_860_, 0, v___x_859_);
v___x_861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_861_, 0, v___x_860_);
v___x_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
lean_ctor_set(v___x_862_, 1, v_snd_850_);
v___x_863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_863_, 0, v___x_862_);
return v___x_863_;
}
}
else
{
lean_object* v___x_865_; size_t v___x_866_; size_t v___x_867_; lean_object* v___x_868_; 
lean_dec(v___x_857_);
lean_del_object(v___x_852_);
lean_dec(v_snd_850_);
v___x_865_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___closed__0));
v___x_866_ = ((size_t)1ULL);
v___x_867_ = lean_usize_add(v_i_846_, v___x_866_);
v___x_868_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(v_ctx_x3f_838_, v_i_839_, v_kind_840_, v_tgtRange_841_, v_f_842_, v_canonicalOnly_843_, v_as_844_, v_sz_845_, v___x_867_, v___x_865_);
return v___x_868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(lean_object* v_init_871_, lean_object* v_ctx_x3f_872_, lean_object* v_i_873_, lean_object* v_kind_874_, lean_object* v_tgtRange_875_, lean_object* v_f_876_, uint8_t v_canonicalOnly_877_, lean_object* v_n_878_, lean_object* v_b_879_){
_start:
{
if (lean_ptr_tag(v_n_878_) == 0)
{
lean_object* v_cs_880_; lean_object* v___x_881_; lean_object* v___x_882_; size_t v_sz_883_; size_t v___x_884_; lean_object* v___x_885_; 
v_cs_880_ = lean_ctor_get(v_n_878_, 0);
v___x_881_ = lean_box(0);
v___x_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_882_, 0, v___x_881_);
lean_ctor_set(v___x_882_, 1, v_b_879_);
v_sz_883_ = lean_array_size(v_cs_880_);
v___x_884_ = ((size_t)0ULL);
v___x_885_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(v_init_871_, v_ctx_x3f_872_, v_i_873_, v_kind_874_, v_tgtRange_875_, v_f_876_, v_canonicalOnly_877_, v_cs_880_, v_sz_883_, v___x_884_, v___x_882_);
if (!lean_is_scalar(v___x_885_))
{
lean_object* v_val_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_896_; 
v_val_886_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_896_ == 0)
{
v___x_888_ = v___x_885_;
v_isShared_889_ = v_isSharedCheck_896_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_val_886_);
lean_dec(v___x_885_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_896_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v_fst_890_; 
v_fst_890_ = lean_ctor_get(v_val_886_, 0);
if (!lean_is_scalar(v_fst_890_))
{
lean_inc_ref(v_fst_890_);
lean_del_object(v___x_888_);
lean_dec(v_val_886_);
return v_fst_890_;
}
else
{
lean_object* v_snd_891_; lean_object* v___x_892_; lean_object* v___x_894_; 
v_snd_891_ = lean_ctor_get(v_val_886_, 1);
lean_inc(v_snd_891_);
lean_dec(v_val_886_);
v___x_892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_892_, 0, v_snd_891_);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 0, v___x_892_);
v___x_894_ = v___x_888_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v___x_892_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
}
else
{
return v___x_881_;
}
}
else
{
lean_object* v_vs_897_; lean_object* v___x_898_; lean_object* v___x_899_; size_t v_sz_900_; size_t v___x_901_; lean_object* v___x_902_; 
v_vs_897_ = lean_ctor_get(v_n_878_, 0);
v___x_898_ = lean_box(0);
v___x_899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_899_, 0, v___x_898_);
lean_ctor_set(v___x_899_, 1, v_b_879_);
v_sz_900_ = lean_array_size(v_vs_897_);
v___x_901_ = ((size_t)0ULL);
v___x_902_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(v_ctx_x3f_872_, v_i_873_, v_kind_874_, v_tgtRange_875_, v_f_876_, v_canonicalOnly_877_, v_vs_897_, v_sz_900_, v___x_901_, v___x_899_);
if (!lean_is_scalar(v___x_902_))
{
lean_object* v_val_903_; lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_913_; 
v_val_903_ = lean_ctor_get(v___x_902_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_902_);
if (v_isSharedCheck_913_ == 0)
{
v___x_905_ = v___x_902_;
v_isShared_906_ = v_isSharedCheck_913_;
goto v_resetjp_904_;
}
else
{
lean_inc(v_val_903_);
lean_dec(v___x_902_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_913_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v_fst_907_; 
v_fst_907_ = lean_ctor_get(v_val_903_, 0);
if (!lean_is_scalar(v_fst_907_))
{
lean_inc_ref(v_fst_907_);
lean_del_object(v___x_905_);
lean_dec(v_val_903_);
return v_fst_907_;
}
else
{
lean_object* v_snd_908_; lean_object* v___x_909_; lean_object* v___x_911_; 
v_snd_908_ = lean_ctor_get(v_val_903_, 1);
lean_inc(v_snd_908_);
lean_dec(v_val_903_);
v___x_909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_909_, 0, v_snd_908_);
if (v_isShared_906_ == 0)
{
lean_ctor_set(v___x_905_, 0, v___x_909_);
v___x_911_ = v___x_905_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v___x_909_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
}
else
{
return v___x_898_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(lean_object* v_init_914_, lean_object* v_ctx_x3f_915_, lean_object* v_i_916_, lean_object* v_kind_917_, lean_object* v_tgtRange_918_, lean_object* v_f_919_, uint8_t v_canonicalOnly_920_, lean_object* v_as_921_, size_t v_sz_922_, size_t v_i_923_, lean_object* v_b_924_){
_start:
{
uint8_t v___x_925_; 
v___x_925_ = lean_usize_dec_lt(v_i_923_, v_sz_922_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; 
lean_dec_ref(v_f_919_);
lean_dec(v_ctx_x3f_915_);
v___x_926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_926_, 0, v_b_924_);
return v___x_926_;
}
else
{
lean_object* v_snd_927_; lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_954_; 
v_snd_927_ = lean_ctor_get(v_b_924_, 1);
v_isSharedCheck_954_ = !lean_is_exclusive(v_b_924_);
if (v_isSharedCheck_954_ == 0)
{
lean_object* v_unused_955_; 
v_unused_955_ = lean_ctor_get(v_b_924_, 0);
lean_dec(v_unused_955_);
v___x_929_ = v_b_924_;
v_isShared_930_ = v_isSharedCheck_954_;
goto v_resetjp_928_;
}
else
{
lean_inc(v_snd_927_);
lean_dec(v_b_924_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_954_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
lean_object* v_a_931_; lean_object* v___x_932_; 
v_a_931_ = lean_array_uget_borrowed(v_as_921_, v_i_923_);
lean_inc(v_snd_927_);
lean_inc_ref(v_f_919_);
lean_inc(v_ctx_x3f_915_);
v___x_932_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_914_, v_ctx_x3f_915_, v_i_916_, v_kind_917_, v_tgtRange_918_, v_f_919_, v_canonicalOnly_920_, v_a_931_, v_snd_927_);
if (!lean_is_scalar(v___x_932_))
{
lean_object* v_val_934_; 
v_val_934_ = lean_ctor_get(v___x_932_, 0);
lean_inc(v_val_934_);
if (lean_obj_tag(v_val_934_) == 0)
{
lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_944_; 
lean_dec_ref(v_f_919_);
lean_dec(v_ctx_x3f_915_);
v_isSharedCheck_944_ = !lean_is_exclusive(v_val_934_);
if (v_isSharedCheck_944_ == 0)
{
lean_object* v_unused_945_; 
v_unused_945_ = lean_ctor_get(v_val_934_, 0);
lean_dec(v_unused_945_);
v___x_936_ = v_val_934_;
v_isShared_937_ = v_isSharedCheck_944_;
goto v_resetjp_935_;
}
else
{
lean_dec(v_val_934_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_944_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v___x_939_; 
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 0, v___x_932_);
v___x_939_ = v___x_929_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v___x_932_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v_snd_927_);
v___x_939_ = v_reuseFailAlloc_943_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
lean_object* v___x_941_; 
if (v_isShared_937_ == 0)
{
lean_ctor_set_tag(v___x_936_, 1);
lean_ctor_set(v___x_936_, 0, v___x_939_);
v___x_941_ = v___x_936_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v___x_939_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
return v___x_941_;
}
}
}
}
else
{
lean_object* v_a_946_; lean_object* v___x_947_; lean_object* v___x_949_; 
lean_dec_ref_known(v___x_932_, 1);
lean_dec(v_snd_927_);
v_a_946_ = lean_ctor_get(v_val_934_, 0);
lean_inc(v_a_946_);
lean_dec_ref_known(v_val_934_, 1);
v___x_947_ = lean_box(0);
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 1, v_a_946_);
lean_ctor_set(v___x_929_, 0, v___x_947_);
v___x_949_ = v___x_929_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v___x_947_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_a_946_);
v___x_949_ = v_reuseFailAlloc_953_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
size_t v___x_950_; size_t v___x_951_; 
v___x_950_ = ((size_t)1ULL);
v___x_951_ = lean_usize_add(v_i_923_, v___x_950_);
v_i_923_ = v___x_951_;
v_b_924_ = v___x_949_;
goto _start;
}
}
}
else
{
lean_object* v___x_933_; 
lean_del_object(v___x_929_);
lean_dec(v_snd_927_);
lean_dec_ref(v_f_919_);
lean_dec(v_ctx_x3f_915_);
v___x_933_ = lean_box(0);
return v___x_933_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_init_956_, lean_object* v_ctx_x3f_957_, lean_object* v_i_958_, lean_object* v_kind_959_, lean_object* v_tgtRange_960_, lean_object* v_f_961_, lean_object* v_canonicalOnly_962_, lean_object* v_as_963_, lean_object* v_sz_964_, lean_object* v_i_965_, lean_object* v_b_966_){
_start:
{
uint8_t v_canonicalOnly_boxed_967_; size_t v_sz_boxed_968_; size_t v_i_boxed_969_; lean_object* v_res_970_; 
v_canonicalOnly_boxed_967_ = lean_unbox(v_canonicalOnly_962_);
v_sz_boxed_968_ = lean_unbox_usize(v_sz_964_);
lean_dec(v_sz_964_);
v_i_boxed_969_ = lean_unbox_usize(v_i_965_);
lean_dec(v_i_965_);
v_res_970_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(v_init_956_, v_ctx_x3f_957_, v_i_958_, v_kind_959_, v_tgtRange_960_, v_f_961_, v_canonicalOnly_boxed_967_, v_as_963_, v_sz_boxed_968_, v_i_boxed_969_, v_b_966_);
lean_dec_ref(v_as_963_);
lean_dec_ref(v_tgtRange_960_);
lean_dec(v_kind_959_);
lean_dec_ref(v_i_958_);
lean_dec_ref(v_init_956_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0___boxed(lean_object* v_ctx_x3f_971_, lean_object* v_i_972_, lean_object* v_kind_973_, lean_object* v_tgtRange_974_, lean_object* v_f_975_, lean_object* v_canonicalOnly_976_, lean_object* v_t_977_, lean_object* v_init_978_){
_start:
{
uint8_t v_canonicalOnly_boxed_979_; lean_object* v_res_980_; 
v_canonicalOnly_boxed_979_ = lean_unbox(v_canonicalOnly_976_);
v_res_980_ = l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(v_ctx_x3f_971_, v_i_972_, v_kind_973_, v_tgtRange_974_, v_f_975_, v_canonicalOnly_boxed_979_, v_t_977_, v_init_978_);
lean_dec_ref(v_t_977_);
lean_dec_ref(v_tgtRange_974_);
lean_dec(v_kind_973_);
lean_dec_ref(v_i_972_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___boxed(lean_object* v_ctx_x3f_981_, lean_object* v_i_982_, lean_object* v_kind_983_, lean_object* v_tgtRange_984_, lean_object* v_f_985_, lean_object* v_canonicalOnly_986_, lean_object* v_as_987_, lean_object* v_sz_988_, lean_object* v_i_989_, lean_object* v_b_990_){
_start:
{
uint8_t v_canonicalOnly_boxed_991_; size_t v_sz_boxed_992_; size_t v_i_boxed_993_; lean_object* v_res_994_; 
v_canonicalOnly_boxed_991_ = lean_unbox(v_canonicalOnly_986_);
v_sz_boxed_992_ = lean_unbox_usize(v_sz_988_);
lean_dec(v_sz_988_);
v_i_boxed_993_ = lean_unbox_usize(v_i_989_);
lean_dec(v_i_989_);
v_res_994_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(v_ctx_x3f_981_, v_i_982_, v_kind_983_, v_tgtRange_984_, v_f_985_, v_canonicalOnly_boxed_991_, v_as_987_, v_sz_boxed_992_, v_i_boxed_993_, v_b_990_);
lean_dec_ref(v_as_987_);
lean_dec_ref(v_tgtRange_984_);
lean_dec(v_kind_983_);
lean_dec_ref(v_i_982_);
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___boxed(lean_object* v_ctx_x3f_995_, lean_object* v_i_996_, lean_object* v_kind_997_, lean_object* v_tgtRange_998_, lean_object* v_f_999_, lean_object* v_canonicalOnly_1000_, lean_object* v_as_1001_, lean_object* v_sz_1002_, lean_object* v_i_1003_, lean_object* v_b_1004_){
_start:
{
uint8_t v_canonicalOnly_boxed_1005_; size_t v_sz_boxed_1006_; size_t v_i_boxed_1007_; lean_object* v_res_1008_; 
v_canonicalOnly_boxed_1005_ = lean_unbox(v_canonicalOnly_1000_);
v_sz_boxed_1006_ = lean_unbox_usize(v_sz_1002_);
lean_dec(v_sz_1002_);
v_i_boxed_1007_ = lean_unbox_usize(v_i_1003_);
lean_dec(v_i_1003_);
v_res_1008_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(v_ctx_x3f_995_, v_i_996_, v_kind_997_, v_tgtRange_998_, v_f_999_, v_canonicalOnly_boxed_1005_, v_as_1001_, v_sz_boxed_1006_, v_i_boxed_1007_, v_b_1004_);
lean_dec_ref(v_as_1001_);
lean_dec_ref(v_tgtRange_998_);
lean_dec(v_kind_997_);
lean_dec_ref(v_i_996_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_ctx_x3f_1009_, lean_object* v_i_1010_, lean_object* v_kind_1011_, lean_object* v_tgtRange_1012_, lean_object* v_f_1013_, lean_object* v_canonicalOnly_1014_, lean_object* v_as_1015_, lean_object* v_sz_1016_, lean_object* v_i_1017_, lean_object* v_b_1018_){
_start:
{
uint8_t v_canonicalOnly_boxed_1019_; size_t v_sz_boxed_1020_; size_t v_i_boxed_1021_; lean_object* v_res_1022_; 
v_canonicalOnly_boxed_1019_ = lean_unbox(v_canonicalOnly_1014_);
v_sz_boxed_1020_ = lean_unbox_usize(v_sz_1016_);
lean_dec(v_sz_1016_);
v_i_boxed_1021_ = lean_unbox_usize(v_i_1017_);
lean_dec(v_i_1017_);
v_res_1022_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(v_ctx_x3f_1009_, v_i_1010_, v_kind_1011_, v_tgtRange_1012_, v_f_1013_, v_canonicalOnly_boxed_1019_, v_as_1015_, v_sz_boxed_1020_, v_i_boxed_1021_, v_b_1018_);
lean_dec_ref(v_as_1015_);
lean_dec_ref(v_tgtRange_1012_);
lean_dec(v_kind_1011_);
lean_dec_ref(v_i_1010_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_ctx_x3f_1023_, lean_object* v_i_1024_, lean_object* v_kind_1025_, lean_object* v_tgtRange_1026_, lean_object* v_f_1027_, lean_object* v_canonicalOnly_1028_, lean_object* v_as_1029_, lean_object* v_sz_1030_, lean_object* v_i_1031_, lean_object* v_b_1032_){
_start:
{
uint8_t v_canonicalOnly_boxed_1033_; size_t v_sz_boxed_1034_; size_t v_i_boxed_1035_; lean_object* v_res_1036_; 
v_canonicalOnly_boxed_1033_ = lean_unbox(v_canonicalOnly_1028_);
v_sz_boxed_1034_ = lean_unbox_usize(v_sz_1030_);
lean_dec(v_sz_1030_);
v_i_boxed_1035_ = lean_unbox_usize(v_i_1031_);
lean_dec(v_i_1031_);
v_res_1036_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(v_ctx_x3f_1023_, v_i_1024_, v_kind_1025_, v_tgtRange_1026_, v_f_1027_, v_canonicalOnly_boxed_1033_, v_as_1029_, v_sz_boxed_1034_, v_i_boxed_1035_, v_b_1032_);
lean_dec_ref(v_as_1029_);
lean_dec_ref(v_tgtRange_1026_);
lean_dec(v_kind_1025_);
lean_dec_ref(v_i_1024_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0___boxed(lean_object* v_init_1037_, lean_object* v_ctx_x3f_1038_, lean_object* v_i_1039_, lean_object* v_kind_1040_, lean_object* v_tgtRange_1041_, lean_object* v_f_1042_, lean_object* v_canonicalOnly_1043_, lean_object* v_n_1044_, lean_object* v_b_1045_){
_start:
{
uint8_t v_canonicalOnly_boxed_1046_; lean_object* v_res_1047_; 
v_canonicalOnly_boxed_1046_ = lean_unbox(v_canonicalOnly_1043_);
v_res_1047_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_1037_, v_ctx_x3f_1038_, v_i_1039_, v_kind_1040_, v_tgtRange_1041_, v_f_1042_, v_canonicalOnly_boxed_1046_, v_n_1044_, v_b_1045_);
lean_dec_ref(v_n_1044_);
lean_dec_ref(v_tgtRange_1041_);
lean_dec(v_kind_1040_);
lean_dec_ref(v_i_1039_);
lean_dec_ref(v_init_1037_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findInfoTree_x3f___boxed(lean_object* v_kind_1048_, lean_object* v_tgtRange_1049_, lean_object* v_ctx_x3f_1050_, lean_object* v_t_1051_, lean_object* v_f_1052_, lean_object* v_canonicalOnly_1053_){
_start:
{
uint8_t v_canonicalOnly_boxed_1054_; lean_object* v_res_1055_; 
v_canonicalOnly_boxed_1054_ = lean_unbox(v_canonicalOnly_1053_);
v_res_1055_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_1048_, v_tgtRange_1049_, v_ctx_x3f_1050_, v_t_1051_, v_f_1052_, v_canonicalOnly_boxed_1054_);
lean_dec_ref(v_tgtRange_1049_);
lean_dec(v_kind_1048_);
return v_res_1055_;
}
}
static lean_object* _init_l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; 
v___x_1056_ = l_Lean_Server_instInhabitedRequestError_default;
v___x_1057_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_1057_, 0, lean_box(0));
lean_closure_set(v___x_1057_, 1, lean_box(0));
lean_closure_set(v___x_1057_, 2, v___x_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(lean_object* v_msg_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v___x_1061_; lean_object* v___f_1062_; lean_object* v___x_3006__overap_1063_; lean_object* v___x_1064_; 
v___x_1061_ = lean_obj_once(&l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0, &l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0_once, _init_l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0);
v___f_1062_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1062_, 0, v___x_1061_);
v___x_3006__overap_1063_ = lean_panic_fn_borrowed(v___f_1062_, v_msg_1058_);
lean_dec_ref(v___f_1062_);
lean_inc_ref(v___y_1059_);
v___x_1064_ = lean_apply_2(v___x_3006__overap_1063_, v___y_1059_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1064_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1064_);
lean_dec_ref(v___x_1064_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___boxed(lean_object* v_msg_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v_res_1068_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v_msg_1065_, v___y_1066_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec_ref(v___y_1066_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0(lean_object* v___x_1069_, lean_object* v___x_1070_, lean_object* v_ctx_1071_, lean_object* v_node_1072_, lean_object* v_result_1073_){
_start:
{
if (lean_ptr_tag(v_node_1072_) == 1)
{
lean_object* v_i_1074_; 
v_i_1074_ = lean_ctor_get(v_node_1072_, 0);
if (lean_ptr_tag(v_i_1074_) == 3)
{
lean_object* v_i_1075_; lean_object* v_stx_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1091_; 
v_i_1075_ = lean_ctor_get(v_i_1074_, 0);
lean_inc_ref(v_i_1075_);
v_stx_1076_ = lean_ctor_get(v_i_1075_, 1);
v_isSharedCheck_1091_ = !lean_is_exclusive(v_i_1075_);
if (v_isSharedCheck_1091_ == 0)
{
lean_object* v_unused_1092_; 
v_unused_1092_ = lean_ctor_get(v_i_1075_, 0);
lean_dec(v_unused_1092_);
v___x_1078_ = v_i_1075_;
v_isShared_1079_ = v_isSharedCheck_1091_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_stx_1076_);
lean_dec(v_i_1075_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1091_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
uint8_t v___x_1080_; lean_object* v___x_1081_; 
v___x_1080_ = 1;
v___x_1081_ = l_Lean_Syntax_getPos_x3f(v_stx_1076_, v___x_1080_);
if (lean_obj_tag(v___x_1081_) == 1)
{
lean_object* v_val_1082_; lean_object* v___x_1083_; 
v_val_1082_ = lean_ctor_get(v___x_1081_, 0);
lean_inc(v_val_1082_);
lean_dec_ref_known(v___x_1081_, 1);
v___x_1083_ = l_Lean_Syntax_getTailPos_x3f(v_stx_1076_, v___x_1080_);
lean_dec(v_stx_1076_);
if (lean_obj_tag(v___x_1083_) == 1)
{
lean_object* v_val_1084_; uint8_t v___x_1085_; 
v_val_1084_ = lean_ctor_get(v___x_1083_, 0);
lean_inc(v_val_1084_);
lean_dec_ref_known(v___x_1083_, 1);
v___x_1085_ = lean_nat_dec_le(v_val_1082_, v___x_1069_);
lean_dec(v_val_1082_);
if (v___x_1085_ == 0)
{
lean_dec(v_val_1084_);
lean_del_object(v___x_1078_);
lean_dec_ref_known(v_node_1072_, 2);
lean_dec_ref(v_ctx_1071_);
return v_result_1073_;
}
else
{
uint8_t v___x_1086_; 
v___x_1086_ = lean_nat_dec_le(v___x_1070_, v_val_1084_);
lean_dec(v_val_1084_);
if (v___x_1086_ == 0)
{
lean_del_object(v___x_1078_);
lean_dec_ref_known(v_node_1072_, 2);
lean_dec_ref(v_ctx_1071_);
return v_result_1073_;
}
else
{
lean_object* v___x_1088_; 
if (v_isShared_1079_ == 0)
{
lean_ctor_set(v___x_1078_, 1, v_node_1072_);
lean_ctor_set(v___x_1078_, 0, v_ctx_1071_);
v___x_1088_ = v___x_1078_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v_ctx_1071_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v_node_1072_);
v___x_1088_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_array_push(v_result_1073_, v___x_1088_);
return v___x_1089_;
}
}
}
}
else
{
lean_dec(v___x_1083_);
lean_dec(v_val_1082_);
lean_del_object(v___x_1078_);
lean_dec_ref_known(v_node_1072_, 2);
lean_dec_ref(v_ctx_1071_);
return v_result_1073_;
}
}
else
{
lean_dec(v___x_1081_);
lean_del_object(v___x_1078_);
lean_dec(v_stx_1076_);
lean_dec_ref_known(v_node_1072_, 2);
lean_dec_ref(v_ctx_1071_);
return v_result_1073_;
}
}
}
else
{
lean_dec_ref_known(v_node_1072_, 2);
lean_dec_ref(v_ctx_1071_);
return v_result_1073_;
}
}
else
{
lean_dec_ref(v_node_1072_);
lean_dec_ref(v_ctx_1071_);
return v_result_1073_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0___boxed(lean_object* v___x_1093_, lean_object* v___x_1094_, lean_object* v_ctx_1095_, lean_object* v_node_1096_, lean_object* v_result_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lean_CodeAction_cmdCodeActionProvider___lam__0(v___x_1093_, v___x_1094_, v_ctx_1095_, v_node_1096_, v_result_1097_);
lean_dec(v___x_1094_);
lean_dec(v___x_1093_);
return v_res_1098_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(lean_object* v_params_1099_, lean_object* v_snap_1100_, lean_object* v_fst_1101_, lean_object* v_snd_1102_, lean_object* v_as_1103_, size_t v_sz_1104_, size_t v_i_1105_, lean_object* v_b_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_snd_1110_; uint8_t v___x_1115_; 
v___x_1115_ = lean_usize_dec_lt(v_i_1105_, v_sz_1104_);
if (v___x_1115_ == 0)
{
uint8_t v_tag_1116_; 
lean_dec_ref(v_snd_1102_);
lean_dec_ref(v_fst_1101_);
lean_dec_ref(v_snap_1100_);
lean_dec_ref(v_params_1099_);
v_tag_1116_ = 0;
struct lean_results_1 _res = {v_b_1106_, v_tag_1116_};
return _res;
}
else
{
lean_object* v___x_3398__overap_1117_; lean_object* v___x_1118_; 
v___x_3398__overap_1117_ = lean_array_uget_borrowed(v_as_1103_, v_i_1105_);
lean_inc(v___x_3398__overap_1117_);
lean_inc_ref(v___y_1107_);
lean_inc_ref(v_snd_1102_);
lean_inc_ref(v_fst_1101_);
lean_inc_ref(v_snap_1100_);
lean_inc_ref(v_params_1099_);
v___x_1118_ = lean_apply_6(v___x_3398__overap_1117_, v_params_1099_, v_snap_1100_, v_fst_1101_, v_snd_1102_, v___y_1107_, lean_box(0));
if (lean_ptr_tag(v___x_1118_) == 0)
{
lean_object* v_a_1119_; lean_object* v___x_1120_; 
v_a_1119_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_a_1119_);
lean_dec_ref_known(v___x_1118_, 1);
v___x_1120_ = l_Array_append___redArg(v_b_1106_, v_a_1119_);
lean_dec(v_a_1119_);
v_snd_1110_ = v___x_1120_;
goto v___jp_1109_;
}
else
{
lean_dec_ref_known(v___x_1118_, 1);
v_snd_1110_ = v_b_1106_;
goto v___jp_1109_;
}
}
v___jp_1109_:
{
size_t v___x_1111_; size_t v___x_1112_; 
v___x_1111_ = ((size_t)1ULL);
v___x_1112_ = lean_usize_add(v_i_1105_, v___x_1111_);
v_i_1105_ = v___x_1112_;
v_b_1106_ = v_snd_1110_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1___boxed(lean_object* v_params_1121_, lean_object* v_snap_1122_, lean_object* v_fst_1123_, lean_object* v_snd_1124_, lean_object* v_as_1125_, lean_object* v_sz_1126_, lean_object* v_i_1127_, lean_object* v_b_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_){
_start:
{
size_t v_sz_boxed_1131_; size_t v_i_boxed_1132_; lean_object* v_res_1133_; 
v_sz_boxed_1131_ = lean_unbox_usize(v_sz_1126_);
lean_dec(v_sz_1126_);
v_i_boxed_1132_ = lean_unbox_usize(v_i_1127_);
lean_dec(v_i_1127_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1121_, v_snap_1122_, v_fst_1123_, v_snd_1124_, v_as_1125_, v_sz_boxed_1131_, v_i_boxed_1132_, v_b_1128_, v___y_1129_);
v_res_1133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1133_, 0, _res.v0);
}
lean_dec_ref(v___y_1129_);
lean_dec_ref(v_as_1125_);
return v_res_1133_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
v___x_1137_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2));
v___x_1138_ = lean_unsigned_to_nat(48u);
v___x_1139_ = lean_unsigned_to_nat(185u);
v___x_1140_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1));
v___x_1141_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0));
v___x_1142_ = l_mkPanicMessageWithDecl(v___x_1141_, v___x_1140_, v___x_1139_, v___x_1138_, v___x_1137_);
return v___x_1142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(lean_object* v___x_1143_, lean_object* v_params_1144_, lean_object* v_snap_1145_, lean_object* v_as_1146_, size_t v_sz_1147_, size_t v_i_1148_, lean_object* v_b_1149_, lean_object* v___y_1150_){
_start:
{
lean_object* v_a_1153_; lean_object* v___y_1159_; uint8_t v___x_1164_; 
v___x_1164_ = lean_usize_dec_lt(v_i_1148_, v_sz_1147_);
if (v___x_1164_ == 0)
{
uint8_t v_tag_1165_; 
lean_dec_ref(v_snap_1145_);
lean_dec_ref(v_params_1144_);
v_tag_1165_ = 0;
struct lean_results_1 _res = {v_b_1149_, v_tag_1165_};
return _res;
}
else
{
lean_object* v_a_1166_; lean_object* v_snd_1167_; 
v_a_1166_ = lean_array_uget_borrowed(v_as_1146_, v_i_1148_);
v_snd_1167_ = lean_ctor_get(v_a_1166_, 1);
if (lean_obj_tag(v_snd_1167_) == 1)
{
lean_object* v_i_1168_; 
v_i_1168_ = lean_ctor_get(v_snd_1167_, 0);
if (lean_ptr_tag(v_i_1168_) == 3)
{
lean_object* v_fst_1169_; lean_object* v_i_1170_; lean_object* v_onAnyCmd_1171_; lean_object* v_onCmd_1172_; lean_object* v_out_1174_; lean_object* v___y_1175_; lean_object* v_stx_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v_fst_1169_ = lean_ctor_get(v_a_1166_, 0);
v_i_1170_ = lean_ctor_get(v_i_1168_, 0);
v_onAnyCmd_1171_ = lean_ctor_get(v___x_1143_, 0);
v_onCmd_1172_ = lean_ctor_get(v___x_1143_, 1);
v_stx_1180_ = lean_ctor_get(v_i_1170_, 1);
lean_inc(v_stx_1180_);
v___x_1181_ = l_Lean_Syntax_getKind(v_stx_1180_);
v___x_1182_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_onCmd_1172_, v___x_1181_);
lean_dec(v___x_1181_);
if (lean_obj_tag(v___x_1182_) == 1)
{
lean_object* v_val_1183_; size_t v_sz_1184_; size_t v___x_1185_; lean_object* v___y_1186_; uint8_t v___y_1187_; 
v_val_1183_ = lean_ctor_get(v___x_1182_, 0);
lean_inc(v_val_1183_);
lean_dec_ref_known(v___x_1182_, 1);
v_sz_1184_ = lean_array_size(v_val_1183_);
v___x_1185_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1167_);
lean_inc(v_fst_1169_);
lean_inc_ref(v_snap_1145_);
lean_inc_ref(v_params_1144_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1144_, v_snap_1145_, v_fst_1169_, v_snd_1167_, v_val_1183_, v_sz_1184_, v___x_1185_, v_b_1149_, v___y_1150_);
v___y_1186_ = _res.v0;
v___y_1187_ = _res.v1;
}
lean_dec(v_val_1183_);
if (v___y_1187_ == 0)
{
v_out_1174_ = v___y_1186_;
v___y_1175_ = v___y_1150_;
goto v___jp_1173_;
}
else
{
lean_dec_ref(v_snap_1145_);
lean_dec_ref(v_params_1144_);
struct lean_results_1 _res = {v___y_1186_, v___y_1187_};
return _res;
}
}
else
{
lean_dec(v___x_1182_);
v_out_1174_ = v_b_1149_;
v___y_1175_ = v___y_1150_;
goto v___jp_1173_;
}
v___jp_1173_:
{
size_t v_sz_1176_; size_t v___x_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
v_sz_1176_ = lean_array_size(v_onAnyCmd_1171_);
v___x_1177_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1167_);
lean_inc(v_fst_1169_);
lean_inc_ref(v_snap_1145_);
lean_inc_ref(v_params_1144_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1144_, v_snap_1145_, v_fst_1169_, v_snd_1167_, v_onAnyCmd_1171_, v_sz_1176_, v___x_1177_, v_out_1174_, v___y_1175_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
if (v___y_1179_ == 0)
{
v_a_1153_ = v___y_1178_;
goto v___jp_1152_;
}
else
{
lean_dec_ref(v_snap_1145_);
lean_dec_ref(v_params_1144_);
struct lean_results_1 _res = {v___y_1178_, v___y_1179_};
return _res;
}
}
}
else
{
v___y_1159_ = v___y_1150_;
goto v___jp_1158_;
}
}
else
{
v___y_1159_ = v___y_1150_;
goto v___jp_1158_;
}
}
v___jp_1152_:
{
size_t v___x_1154_; size_t v___x_1155_; 
v___x_1154_ = ((size_t)1ULL);
v___x_1155_ = lean_usize_add(v_i_1148_, v___x_1154_);
v_i_1148_ = v___x_1155_;
v_b_1149_ = v_a_1153_;
goto _start;
}
v___jp_1158_:
{
lean_object* v___x_1160_; lean_object* v___y_1161_; uint8_t v___y_1162_; 
v___x_1160_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v___x_1160_, v___y_1159_);
v___y_1161_ = _res.v0;
v___y_1162_ = _res.v1;
}
if (v___y_1162_ == 0)
{
lean_dec(v___y_1161_);
v_a_1153_ = v_b_1149_;
goto v___jp_1152_;
}
else
{
uint8_t v_tag_1163_; 
lean_dec_ref(v_b_1149_);
lean_dec_ref(v_snap_1145_);
lean_dec_ref(v_params_1144_);
v_tag_1163_ = 1;
struct lean_results_1 _res = {v___y_1161_, v_tag_1163_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___boxed(lean_object* v___x_1188_, lean_object* v_params_1189_, lean_object* v_snap_1190_, lean_object* v_as_1191_, lean_object* v_sz_1192_, lean_object* v_i_1193_, lean_object* v_b_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_){
_start:
{
size_t v_sz_boxed_1197_; size_t v_i_boxed_1198_; lean_object* v_res_1199_; 
v_sz_boxed_1197_ = lean_unbox_usize(v_sz_1192_);
lean_dec(v_sz_1192_);
v_i_boxed_1198_ = lean_unbox_usize(v_i_1193_);
lean_dec(v_i_1193_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(v___x_1188_, v_params_1189_, v_snap_1190_, v_as_1191_, v_sz_boxed_1197_, v_i_boxed_1198_, v_b_1194_, v___y_1195_);
v_res_1199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1199_, 0, _res.v0);
}
lean_dec_ref(v___y_1195_);
lean_dec_ref(v_as_1191_);
lean_dec_ref(v___x_1188_);
return v_res_1199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(lean_object* v_params_1200_, lean_object* v_snap_1201_, lean_object* v___x_1202_, lean_object* v_as_1203_, size_t v_sz_1204_, size_t v_i_1205_, lean_object* v_b_1206_, lean_object* v___y_1207_){
_start:
{
lean_object* v_a_1210_; lean_object* v___y_1216_; uint8_t v___x_1221_; 
v___x_1221_ = lean_usize_dec_lt(v_i_1205_, v_sz_1204_);
if (v___x_1221_ == 0)
{
uint8_t v_tag_1222_; 
lean_dec_ref(v_snap_1201_);
lean_dec_ref(v_params_1200_);
v_tag_1222_ = 0;
struct lean_results_1 _res = {v_b_1206_, v_tag_1222_};
return _res;
}
else
{
lean_object* v_a_1223_; lean_object* v_snd_1224_; 
v_a_1223_ = lean_array_uget_borrowed(v_as_1203_, v_i_1205_);
v_snd_1224_ = lean_ctor_get(v_a_1223_, 1);
if (lean_obj_tag(v_snd_1224_) == 1)
{
lean_object* v_i_1225_; 
v_i_1225_ = lean_ctor_get(v_snd_1224_, 0);
if (lean_ptr_tag(v_i_1225_) == 3)
{
lean_object* v_fst_1226_; lean_object* v_i_1227_; lean_object* v_onAnyCmd_1228_; lean_object* v_onCmd_1229_; lean_object* v_out_1231_; lean_object* v___y_1232_; lean_object* v_stx_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; 
v_fst_1226_ = lean_ctor_get(v_a_1223_, 0);
v_i_1227_ = lean_ctor_get(v_i_1225_, 0);
v_onAnyCmd_1228_ = lean_ctor_get(v___x_1202_, 0);
v_onCmd_1229_ = lean_ctor_get(v___x_1202_, 1);
v_stx_1237_ = lean_ctor_get(v_i_1227_, 1);
lean_inc(v_stx_1237_);
v___x_1238_ = l_Lean_Syntax_getKind(v_stx_1237_);
v___x_1239_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_onCmd_1229_, v___x_1238_);
lean_dec(v___x_1238_);
if (lean_obj_tag(v___x_1239_) == 1)
{
lean_object* v_val_1240_; size_t v_sz_1241_; size_t v___x_1242_; lean_object* v___y_1243_; uint8_t v___y_1244_; 
v_val_1240_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_val_1240_);
lean_dec_ref_known(v___x_1239_, 1);
v_sz_1241_ = lean_array_size(v_val_1240_);
v___x_1242_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1224_);
lean_inc(v_fst_1226_);
lean_inc_ref(v_snap_1201_);
lean_inc_ref(v_params_1200_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1200_, v_snap_1201_, v_fst_1226_, v_snd_1224_, v_val_1240_, v_sz_1241_, v___x_1242_, v_b_1206_, v___y_1207_);
v___y_1243_ = _res.v0;
v___y_1244_ = _res.v1;
}
lean_dec(v_val_1240_);
if (v___y_1244_ == 0)
{
v_out_1231_ = v___y_1243_;
v___y_1232_ = v___y_1207_;
goto v___jp_1230_;
}
else
{
lean_dec_ref(v_snap_1201_);
lean_dec_ref(v_params_1200_);
struct lean_results_1 _res = {v___y_1243_, v___y_1244_};
return _res;
}
}
else
{
lean_dec(v___x_1239_);
v_out_1231_ = v_b_1206_;
v___y_1232_ = v___y_1207_;
goto v___jp_1230_;
}
v___jp_1230_:
{
size_t v_sz_1233_; size_t v___x_1234_; lean_object* v___y_1235_; uint8_t v___y_1236_; 
v_sz_1233_ = lean_array_size(v_onAnyCmd_1228_);
v___x_1234_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1224_);
lean_inc(v_fst_1226_);
lean_inc_ref(v_snap_1201_);
lean_inc_ref(v_params_1200_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1200_, v_snap_1201_, v_fst_1226_, v_snd_1224_, v_onAnyCmd_1228_, v_sz_1233_, v___x_1234_, v_out_1231_, v___y_1232_);
v___y_1235_ = _res.v0;
v___y_1236_ = _res.v1;
}
if (v___y_1236_ == 0)
{
v_a_1210_ = v___y_1235_;
goto v___jp_1209_;
}
else
{
lean_dec_ref(v_snap_1201_);
lean_dec_ref(v_params_1200_);
struct lean_results_1 _res = {v___y_1235_, v___y_1236_};
return _res;
}
}
}
else
{
v___y_1216_ = v___y_1207_;
goto v___jp_1215_;
}
}
else
{
v___y_1216_ = v___y_1207_;
goto v___jp_1215_;
}
}
v___jp_1209_:
{
size_t v___x_1211_; size_t v___x_1212_; 
v___x_1211_ = ((size_t)1ULL);
v___x_1212_ = lean_usize_add(v_i_1205_, v___x_1211_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(v___x_1202_, v_params_1200_, v_snap_1201_, v_as_1203_, v_sz_1204_, v___x_1212_, v_a_1210_, v___y_1207_);
}
v___jp_1215_:
{
lean_object* v___x_1217_; lean_object* v___y_1218_; uint8_t v___y_1219_; 
v___x_1217_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v___x_1217_, v___y_1216_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
if (v___y_1219_ == 0)
{
lean_dec(v___y_1218_);
v_a_1210_ = v_b_1206_;
goto v___jp_1209_;
}
else
{
uint8_t v_tag_1220_; 
lean_dec_ref(v_b_1206_);
lean_dec_ref(v_snap_1201_);
lean_dec_ref(v_params_1200_);
v_tag_1220_ = 1;
struct lean_results_1 _res = {v___y_1218_, v_tag_1220_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2___boxed(lean_object* v_params_1245_, lean_object* v_snap_1246_, lean_object* v___x_1247_, lean_object* v_as_1248_, lean_object* v_sz_1249_, lean_object* v_i_1250_, lean_object* v_b_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
size_t v_sz_boxed_1254_; size_t v_i_boxed_1255_; lean_object* v_res_1256_; 
v_sz_boxed_1254_ = lean_unbox_usize(v_sz_1249_);
lean_dec(v_sz_1249_);
v_i_boxed_1255_ = lean_unbox_usize(v_i_1250_);
lean_dec(v_i_1250_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(v_params_1245_, v_snap_1246_, v___x_1247_, v_as_1248_, v_sz_boxed_1254_, v_i_boxed_1255_, v_b_1251_, v___y_1252_);
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
lean_dec_ref(v___y_1252_);
lean_dec_ref(v_as_1248_);
lean_dec_ref(v___x_1247_);
return v_res_1256_;
}
}
static lean_object* _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__0(void){
_start:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1257_ = l_Lean_CodeAction_instInhabitedCommandCodeActions_default;
v___x_1258_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__0, &l_Lean_CodeAction_holeCodeActionProvider___closed__0_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__0);
v___x_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
lean_ctor_set(v___x_1259_, 1, v___x_1257_);
return v___x_1259_;
}
}
static lean_object* _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__1(void){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; 
v___x_1260_ = lean_obj_once(&l_Lean_CodeAction_cmdCodeActionProvider___closed__0, &l_Lean_CodeAction_cmdCodeActionProvider___closed__0_once, _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__0);
v___x_1261_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1260_);
return v___x_1261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_CodeAction_cmdCodeActionProvider(lean_object* v_params_1264_, lean_object* v_snap_1265_, lean_object* v_a_1266_){
_start:
{
lean_object* v___y_1268_; uint8_t v___y_1269_; lean_object* v_toEditableDocumentCore_1270_; lean_object* v_meta_1271_; lean_object* v_range_1272_; lean_object* v_text_1273_; lean_object* v_start_1274_; lean_object* v_end_1275_; lean_object* v___x_1276_; lean_object* v_toEnvExtension_1277_; lean_object* v_asyncMode_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v_state_1284_; lean_object* v_snd_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___f_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; size_t v_sz_1292_; size_t v___x_1293_; lean_object* v___y_1294_; uint8_t v___y_1295_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(v_a_1266_);
v___y_1268_ = _res.v0;
v___y_1269_ = _res.v1;
}
v_toEditableDocumentCore_1270_ = lean_ctor_get(v___y_1268_, 0);
lean_inc_ref(v_toEditableDocumentCore_1270_);
lean_dec(v___y_1268_);
v_meta_1271_ = lean_ctor_get(v_toEditableDocumentCore_1270_, 0);
lean_inc_ref(v_meta_1271_);
lean_dec_ref(v_toEditableDocumentCore_1270_);
v_range_1272_ = lean_ctor_get(v_params_1264_, 3);
v_text_1273_ = lean_ctor_get(v_meta_1271_, 3);
lean_inc_ref(v_text_1273_);
lean_dec_ref(v_meta_1271_);
v_start_1274_ = lean_ctor_get(v_range_1272_, 0);
v_end_1275_ = lean_ctor_get(v_range_1272_, 1);
v___x_1276_ = l_Lean_CodeAction_cmdCodeActionExt;
v_toEnvExtension_1277_ = lean_ctor_get(v___x_1276_, 0);
v_asyncMode_1278_ = lean_ctor_get(v_toEnvExtension_1277_, 2);
v___x_1279_ = l_Lean_Server_Snapshots_Snapshot_env(v_snap_1265_);
v___x_1280_ = lean_box(0);
v___x_1281_ = 0;
v___x_1282_ = lean_obj_once(&l_Lean_CodeAction_cmdCodeActionProvider___closed__1, &l_Lean_CodeAction_cmdCodeActionProvider___closed__1_once, _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__1);
v___x_1283_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1282_, v_toEnvExtension_1277_, v___x_1279_, v_asyncMode_1278_, v___x_1280_, v___x_1281_);
lean_dec_ref(v___x_1279_);
v_state_1284_ = lean_ctor_get(v___x_1283_, 1);
lean_inc(v_state_1284_);
lean_dec(v___x_1283_);
v_snd_1285_ = lean_ctor_get(v_state_1284_, 1);
lean_inc(v_snd_1285_);
lean_dec(v_state_1284_);
lean_inc_ref(v_start_1274_);
v___x_1286_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1273_, v_start_1274_);
lean_inc_ref(v_end_1275_);
v___x_1287_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1273_, v_end_1275_);
lean_dec_ref(v_text_1273_);
v___f_1288_ = lean_alloc_closure((void*)(l_Lean_CodeAction_cmdCodeActionProvider___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1288_, 0, v___x_1287_);
lean_closure_set(v___f_1288_, 1, v___x_1286_);
v___x_1289_ = ((lean_object*)(l_Lean_CodeAction_cmdCodeActionProvider___closed__2));
lean_inc_ref(v_snap_1265_);
v___x_1290_ = l_Lean_Server_Snapshots_Snapshot_infoTree(v_snap_1265_);
v___x_1291_ = l_Lean_Elab_InfoTree_foldInfoTree___redArg(v___x_1289_, v___f_1288_, v___x_1290_);
v_sz_1292_ = lean_array_size(v___x_1291_);
v___x_1293_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(v_params_1264_, v_snap_1265_, v_snd_1285_, v___x_1291_, v_sz_1292_, v___x_1293_, v___x_1289_, v_a_1266_);
v___y_1294_ = _res.v0;
v___y_1295_ = _res.v1;
}
lean_dec(v___x_1291_);
lean_dec(v_snd_1285_);
struct lean_results_1 _res = {v___y_1294_, v___y_1295_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___boxed(lean_object* v_params_1296_, lean_object* v_snap_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v_res_1300_; 
{
struct lean_results_1 _res = l_Lean_CodeAction_cmdCodeActionProvider(v_params_1296_, v_snap_1297_, v_a_1298_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec_ref(v_a_1298_);
return v_res_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1(){
_start:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; 
v___x_1307_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1));
v___x_1308_ = lean_alloc_closure((void*)(l_Lean_CodeAction_cmdCodeActionProvider___boxed), 4, 0);
return l_Lean_Server_addBuiltinCodeActionProvider(v___x_1307_, v___x_1308_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___boxed(lean_object* v_a_1311_){
_start:
{
lean_object* v_res_1312_; 
{
struct lean_results_1 _res = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1();
v_res_1312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1312_, 0, _res.v0);
}
return v_res_1312_;
}
}
lean_object* runtime_initialize_Std_Data_Iterators_Producers_Range(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_Iterators_Combinators_StepSize(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_BuiltinTerm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_BuiltinNotation(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_CodeActions_Attr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_CodeActions_Provider(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_Iterators_Producers_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Iterators_Combinators_StepSize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_BuiltinTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_BuiltinNotation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_CodeActions_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_CodeActions_Provider(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_Iterators_Producers_Range(uint8_t builtin);
lean_object* initialize_Std_Data_Iterators_Combinators_StepSize(uint8_t builtin);
lean_object* initialize_Lean_Elab_BuiltinTerm(uint8_t builtin);
lean_object* initialize_Lean_Elab_BuiltinNotation(uint8_t builtin);
lean_object* initialize_Lean_Server_CodeActions_Attr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_CodeActions_Provider(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_Iterators_Producers_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_Iterators_Combinators_StepSize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_BuiltinTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_BuiltinNotation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_CodeActions_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_CodeActions_Provider(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_CodeActions_Provider(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_CodeActions_Provider(builtin);
}
#ifdef __cplusplus
}
#endif
