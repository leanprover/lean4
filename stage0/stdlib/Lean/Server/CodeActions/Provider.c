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
lean_object* l_Lean_Server_addBuiltinCodeActionProvider(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "CodeAction"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0_value;
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "holeCodeActionProvider"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__1 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 156, 186, 144, 130, 73, 162, 22)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(136, 16, 220, 55, 95, 189, 101, 35)}};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1();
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Server.CodeActions.Provider"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.CodeAction.cmdCodeActionProvider"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_CodeAction_cmdCodeActionProvider___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CodeAction_cmdCodeActionProvider___closed__0;
static lean_once_cell_t l_Lean_CodeAction_cmdCodeActionProvider___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CodeAction_cmdCodeActionProvider___closed__1;
static const lean_array_object l_Lean_CodeAction_cmdCodeActionProvider___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_CodeAction_cmdCodeActionProvider___closed__2 = (const lean_object*)&l_Lean_CodeAction_cmdCodeActionProvider___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "cmdCodeActionProvider"};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__0 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_CodeAction_holeCodeActionProvider___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 156, 186, 144, 130, 73, 162, 22)}};
static const lean_ctor_object l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 13, 245, 170, 192, 34, 91, 12)}};
static const lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1 = (const lean_object*)&l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1();
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(lean_object* v___y_1_){
_start:
{
lean_object* v_doc_3_; lean_object* v___x_4_; 
v_doc_3_ = lean_ctor_get(v___y_1_, 1);
lean_inc_ref(v_doc_3_);
v___x_4_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4_, 0, v_doc_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0___boxed(lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(v___y_5_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2(lean_object* v_params_80_, lean_object* v_snap_81_, lean_object* v_fst_82_, lean_object* v_snd_83_, lean_object* v_as_84_, size_t v_i_85_, size_t v_stop_86_, lean_object* v_b_87_, lean_object* v___y_88_){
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
return v___x_92_;
}
}
else
{
lean_object* v___x_98_; 
lean_dec_ref(v_snd_83_);
lean_dec_ref(v_fst_82_);
lean_dec_ref(v_snap_81_);
lean_dec_ref(v_params_80_);
v___x_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_98_, 0, v_b_87_);
return v___x_98_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2___boxed(lean_object* v_params_99_, lean_object* v_snap_100_, lean_object* v_fst_101_, lean_object* v_snd_102_, lean_object* v_as_103_, lean_object* v_i_104_, lean_object* v_stop_105_, lean_object* v_b_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
size_t v_i_boxed_109_; size_t v_stop_boxed_110_; lean_object* v_res_111_; 
v_i_boxed_109_ = lean_unbox_usize(v_i_104_);
lean_dec(v_i_104_);
v_stop_boxed_110_ = lean_unbox_usize(v_stop_105_);
lean_dec(v_stop_105_);
v_res_111_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2(v_params_99_, v_snap_100_, v_fst_101_, v_snd_102_, v_as_103_, v_i_boxed_109_, v_stop_boxed_110_, v_b_106_, v___y_107_);
lean_dec_ref(v___y_107_);
lean_dec_ref(v_as_103_);
return v_res_111_;
}
}
static lean_object* _init_l_Lean_CodeAction_holeCodeActionProvider___closed__0(void){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l_Array_instInhabited___redArg();
return v___x_112_;
}
}
static lean_object* _init_l_Lean_CodeAction_holeCodeActionProvider___closed__1(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_113_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__0, &l_Lean_CodeAction_holeCodeActionProvider___closed__0_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__0);
v___x_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_113_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
return v___x_114_;
}
}
static lean_object* _init_l_Lean_CodeAction_holeCodeActionProvider___closed__3(void){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_117_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__1, &l_Lean_CodeAction_holeCodeActionProvider___closed__1_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__1);
v___x_118_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_117_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider(lean_object* v_params_121_, lean_object* v_snap_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___x_125_; lean_object* v_a_126_; lean_object* v___x_128_; uint8_t v_isShared_129_; uint8_t v_isSharedCheck_171_; 
v___x_125_ = l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(v_a_123_);
v_a_126_ = lean_ctor_get(v___x_125_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_125_);
if (v_isSharedCheck_171_ == 0)
{
v___x_128_ = v___x_125_;
v_isShared_129_ = v_isSharedCheck_171_;
goto v_resetjp_127_;
}
else
{
lean_inc(v_a_126_);
lean_dec(v___x_125_);
v___x_128_ = lean_box(0);
v_isShared_129_ = v_isSharedCheck_171_;
goto v_resetjp_127_;
}
v_resetjp_127_:
{
lean_object* v_toEditableDocumentCore_130_; lean_object* v_meta_131_; lean_object* v_range_132_; lean_object* v_text_133_; lean_object* v_start_134_; lean_object* v_end_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___f_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v_toEditableDocumentCore_130_ = lean_ctor_get(v_a_126_, 0);
lean_inc_ref(v_toEditableDocumentCore_130_);
lean_dec(v_a_126_);
v_meta_131_ = lean_ctor_get(v_toEditableDocumentCore_130_, 0);
lean_inc_ref(v_meta_131_);
lean_dec_ref(v_toEditableDocumentCore_130_);
v_range_132_ = lean_ctor_get(v_params_121_, 3);
v_text_133_ = lean_ctor_get(v_meta_131_, 3);
lean_inc_ref(v_text_133_);
lean_dec_ref(v_meta_131_);
v_start_134_ = lean_ctor_get(v_range_132_, 0);
v_end_135_ = lean_ctor_get(v_range_132_, 1);
lean_inc_ref(v_start_134_);
v___x_136_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_133_, v_start_134_);
lean_inc_ref(v_end_135_);
v___x_137_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_133_, v_end_135_);
lean_dec_ref(v_text_133_);
v___f_138_ = lean_alloc_closure((void*)(l_Lean_CodeAction_holeCodeActionProvider___lam__0___boxed), 5, 2);
lean_closure_set(v___f_138_, 0, v___x_137_);
lean_closure_set(v___f_138_, 1, v___x_136_);
v___x_139_ = lean_unsigned_to_nat(0u);
v___x_140_ = ((lean_object*)(l_Lean_CodeAction_holeCodeActionProvider___closed__2));
lean_inc_ref(v_snap_122_);
v___x_141_ = l_Lean_Server_Snapshots_Snapshot_infoTree(v_snap_122_);
v___x_142_ = l_Lean_Elab_InfoTree_foldInfo___redArg(v___f_138_, v___x_140_, v___x_141_);
v___x_143_ = lean_array_get_size(v___x_142_);
v___x_144_ = lean_unsigned_to_nat(1u);
v___x_145_ = lean_nat_dec_eq(v___x_143_, v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_147_; 
lean_dec(v___x_142_);
lean_dec_ref(v_snap_122_);
lean_dec_ref(v_params_121_);
if (v_isShared_129_ == 0)
{
lean_ctor_set(v___x_128_, 0, v___x_140_);
v___x_147_ = v___x_128_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_140_);
v___x_147_ = v_reuseFailAlloc_148_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
return v___x_147_;
}
}
else
{
lean_object* v___x_149_; lean_object* v_fst_150_; lean_object* v_snd_151_; lean_object* v___x_152_; lean_object* v_toEnvExtension_153_; lean_object* v_asyncMode_154_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v_state_160_; lean_object* v_snd_161_; lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_149_ = lean_array_fget(v___x_142_, v___x_139_);
lean_dec(v___x_142_);
v_fst_150_ = lean_ctor_get(v___x_149_, 0);
lean_inc(v_fst_150_);
v_snd_151_ = lean_ctor_get(v___x_149_, 1);
lean_inc(v_snd_151_);
lean_dec(v___x_149_);
v___x_152_ = l_Lean_CodeAction_holeCodeActionExt;
v_toEnvExtension_153_ = lean_ctor_get(v___x_152_, 0);
v_asyncMode_154_ = lean_ctor_get(v_toEnvExtension_153_, 2);
v___x_155_ = l_Lean_Server_Snapshots_Snapshot_env(v_snap_122_);
v___x_156_ = lean_box(0);
v___x_157_ = 0;
v___x_158_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__3, &l_Lean_CodeAction_holeCodeActionProvider___closed__3_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__3);
v___x_159_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_158_, v_toEnvExtension_153_, v___x_155_, v_asyncMode_154_, v___x_156_, v___x_157_);
lean_dec_ref(v___x_155_);
v_state_160_ = lean_ctor_get(v___x_159_, 1);
lean_inc(v_state_160_);
lean_dec(v___x_159_);
v_snd_161_ = lean_ctor_get(v_state_160_, 1);
lean_inc(v_snd_161_);
lean_dec(v_state_160_);
v___x_162_ = ((lean_object*)(l_Lean_CodeAction_holeCodeActionProvider___closed__4));
v___x_163_ = lean_array_get_size(v_snd_161_);
v___x_164_ = lean_nat_dec_lt(v___x_139_, v___x_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_166_; 
lean_dec(v_snd_161_);
lean_dec(v_snd_151_);
lean_dec(v_fst_150_);
lean_dec_ref(v_snap_122_);
lean_dec_ref(v_params_121_);
if (v_isShared_129_ == 0)
{
lean_ctor_set(v___x_128_, 0, v___x_162_);
v___x_166_ = v___x_128_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v___x_162_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
return v___x_166_;
}
}
else
{
size_t v___x_168_; size_t v___x_169_; lean_object* v___x_170_; 
lean_del_object(v___x_128_);
v___x_168_ = ((size_t)0ULL);
v___x_169_ = lean_usize_of_nat(v___x_163_);
v___x_170_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_CodeAction_holeCodeActionProvider_spec__2(v_params_121_, v_snap_122_, v_fst_150_, v_snd_151_, v_snd_161_, v___x_168_, v___x_169_, v___x_162_, v_a_123_);
lean_dec(v_snd_161_);
return v___x_170_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_holeCodeActionProvider___boxed(lean_object* v_params_172_, lean_object* v_snap_173_, lean_object* v_a_174_, lean_object* v_a_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = l_Lean_CodeAction_holeCodeActionProvider(v_params_172_, v_snap_173_, v_a_174_);
lean_dec_ref(v_a_174_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1(){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_184_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___closed__2));
v___x_185_ = lean_alloc_closure((void*)(l_Lean_CodeAction_holeCodeActionProvider___boxed), 4, 0);
v___x_186_ = l_Lean_Server_addBuiltinCodeActionProvider(v___x_184_, v___x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1___boxed(lean_object* v_a_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1();
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorIdx___impl(lean_object* v_x_189_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = lean_obj_tag_nat(v_x_189_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorIdx___impl___boxed(lean_object* v_x_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_CodeAction_FindTacticResult_ctorIdx___impl(v_x_191_);
lean_dec_ref(v_x_191_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(lean_object* v_t_193_, lean_object* v_k_194_){
_start:
{
if (lean_ptr_tag(v_t_193_) == 0)
{
lean_object* v_a_195_; lean_object* v___x_196_; 
v_a_195_ = lean_ctor_get(v_t_193_, 0);
lean_inc(v_a_195_);
lean_dec_ref_known(v_t_193_, 1);
v___x_196_ = lean_apply_1(v_k_194_, v_a_195_);
return v___x_196_;
}
else
{
uint8_t v_preferred_197_; lean_object* v_insertIdx_198_; lean_object* v_a_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v_preferred_197_ = lean_ctor_get_uint8(v_t_193_, sizeof(void*)*2);
v_insertIdx_198_ = lean_ctor_get(v_t_193_, 0);
lean_inc(v_insertIdx_198_);
v_a_199_ = lean_ctor_get(v_t_193_, 1);
lean_inc(v_a_199_);
lean_dec_ref_known(v_t_193_, 2);
v___x_200_ = lean_box(v_preferred_197_);
v___x_201_ = lean_apply_3(v_k_194_, v___x_200_, v_insertIdx_198_, v_a_199_);
return v___x_201_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim(lean_object* v_motive_202_, lean_object* v_ctorIdx_203_, lean_object* v_t_204_, lean_object* v_h_205_, lean_object* v_k_206_){
_start:
{
lean_object* v___x_207_; 
v___x_207_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_204_, v_k_206_);
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_ctorElim___boxed(lean_object* v_motive_208_, lean_object* v_ctorIdx_209_, lean_object* v_t_210_, lean_object* v_h_211_, lean_object* v_k_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = l_Lean_CodeAction_FindTacticResult_ctorElim(v_motive_208_, v_ctorIdx_209_, v_t_210_, v_h_211_, v_k_212_);
lean_dec(v_ctorIdx_209_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tactic_elim___redArg(lean_object* v_t_214_, lean_object* v_tactic_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_214_, v_tactic_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tactic_elim(lean_object* v_motive_217_, lean_object* v_t_218_, lean_object* v_h_219_, lean_object* v_tactic_220_){
_start:
{
lean_object* v___x_221_; 
v___x_221_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_218_, v_tactic_220_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tacticSeq_elim___redArg(lean_object* v_t_222_, lean_object* v_tacticSeq_223_){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_222_, v_tacticSeq_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_FindTacticResult_tacticSeq_elim(lean_object* v_motive_225_, lean_object* v_t_226_, lean_object* v_h_227_, lean_object* v_tacticSeq_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = l_Lean_CodeAction_FindTacticResult_ctorElim___redArg(v_t_226_, v_tacticSeq_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(lean_object* v_range_230_, lean_object* v_stx_231_, lean_object* v_prev_x3f_232_){
_start:
{
uint8_t v___x_233_; lean_object* v___x_234_; 
v___x_233_ = 1;
v___x_234_ = l_Lean_Syntax_getPos_x3f(v_stx_231_, v___x_233_);
if (!lean_is_scalar(v___x_234_))
{
lean_object* v_val_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_267_; 
v_val_236_ = lean_ctor_get(v___x_234_, 0);
v_isSharedCheck_267_ = !lean_is_exclusive(v___x_234_);
if (v_isSharedCheck_267_ == 0)
{
v___x_238_ = v___x_234_;
v_isShared_239_ = v_isSharedCheck_267_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_val_236_);
lean_dec(v___x_234_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_267_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___y_241_; 
if (!lean_is_scalar(v_prev_x3f_232_))
{
lean_object* v_val_266_; 
v_val_266_ = lean_ctor_get(v_prev_x3f_232_, 0);
lean_inc(v_val_266_);
lean_dec_ref_known(v_prev_x3f_232_, 1);
v___y_241_ = v_val_266_;
goto v___jp_240_;
}
else
{
lean_inc(v_val_236_);
v___y_241_ = v_val_236_;
goto v___jp_240_;
}
v___jp_240_:
{
lean_object* v_start_242_; lean_object* v_stop_243_; uint8_t v___x_244_; 
v_start_242_ = lean_ctor_get(v_range_230_, 0);
v_stop_243_ = lean_ctor_get(v_range_230_, 1);
v___x_244_ = lean_nat_dec_le(v___y_241_, v_start_242_);
lean_dec(v___y_241_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; 
lean_del_object(v___x_238_);
lean_dec(v_val_236_);
v___x_245_ = lean_box(0);
return v___x_245_;
}
else
{
lean_object* v___x_246_; 
v___x_246_ = l_Lean_Syntax_getTailInfo(v_stx_231_);
if (lean_obj_tag(v___x_246_) == 0)
{
lean_object* v_trailing_247_; lean_object* v_endPos_248_; lean_object* v_startPos_249_; lean_object* v_stopPos_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v_trailing_247_ = lean_ctor_get(v___x_246_, 2);
lean_inc_ref(v_trailing_247_);
v_endPos_248_ = lean_ctor_get(v___x_246_, 3);
lean_inc(v_endPos_248_);
lean_dec_ref_known(v___x_246_, 4);
v_startPos_249_ = lean_ctor_get(v_trailing_247_, 1);
lean_inc(v_startPos_249_);
v_stopPos_250_ = lean_ctor_get(v_trailing_247_, 2);
lean_inc(v_stopPos_250_);
lean_dec_ref(v_trailing_247_);
v___x_251_ = lean_nat_sub(v_stopPos_250_, v_startPos_249_);
lean_dec(v_startPos_249_);
lean_dec(v_stopPos_250_);
v___x_252_ = lean_nat_add(v_endPos_248_, v___x_251_);
lean_dec(v___x_251_);
v___x_253_ = lean_nat_dec_le(v_stop_243_, v___x_252_);
lean_dec(v___x_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
lean_dec(v_endPos_248_);
lean_del_object(v___x_238_);
lean_dec(v_val_236_);
v___x_254_ = lean_box(0);
return v___x_254_;
}
else
{
uint8_t v___x_255_; 
v___x_255_ = lean_nat_dec_le(v_val_236_, v_start_242_);
lean_dec(v_val_236_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_258_; 
lean_dec(v_endPos_248_);
v___x_256_ = lean_box(v___x_255_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 0, v___x_256_);
v___x_258_ = v___x_238_;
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
else
{
uint8_t v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_260_ = lean_nat_dec_le(v_stop_243_, v_endPos_248_);
lean_dec(v_endPos_248_);
v___x_261_ = lean_box(v___x_260_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 0, v___x_261_);
v___x_263_ = v___x_238_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
else
{
lean_object* v___x_265_; 
lean_dec(v___x_246_);
lean_del_object(v___x_238_);
lean_dec(v_val_236_);
v___x_265_ = lean_box(0);
return v___x_265_;
}
}
}
}
}
else
{
lean_object* v___x_235_; 
lean_dec(v_prev_x3f_232_);
v___x_235_ = lean_box(0);
return v___x_235_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit___boxed(lean_object* v_range_268_, lean_object* v_stx_269_, lean_object* v_prev_x3f_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_268_, v_stx_269_, v_prev_x3f_270_);
lean_dec(v_stx_269_);
lean_dec_ref(v_range_268_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge(lean_object* v_r_u2081_272_, lean_object* v_r_u2082_273_){
_start:
{
if (lean_obj_tag(v_r_u2081_272_) == 1)
{
lean_object* v_val_274_; 
v_val_274_ = lean_ctor_get(v_r_u2081_272_, 0);
if (lean_obj_tag(v_val_274_) == 1)
{
uint8_t v_preferred_275_; 
v_preferred_275_ = lean_ctor_get_uint8(v_val_274_, sizeof(void*)*2);
if (v_preferred_275_ == 1)
{
if (lean_ptr_tag(v_r_u2082_273_) == 1)
{
uint8_t v_preferred_276_; 
v_preferred_276_ = lean_ctor_get_uint8(v_r_u2082_273_, sizeof(void*)*2);
if (v_preferred_276_ == 0)
{
lean_inc_ref(v_val_274_);
return v_val_274_;
}
else
{
lean_inc_ref(v_r_u2082_273_);
return v_r_u2082_273_;
}
}
else
{
lean_inc_ref(v_r_u2082_273_);
return v_r_u2082_273_;
}
}
else
{
lean_inc_ref(v_r_u2082_273_);
return v_r_u2082_273_;
}
}
else
{
lean_inc_ref(v_r_u2082_273_);
return v_r_u2082_273_;
}
}
else
{
lean_inc_ref(v_r_u2082_273_);
return v_r_u2082_273_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge___boxed(lean_object* v_r_u2081_277_, lean_object* v_r_u2082_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge(v_r_u2081_277_, v_r_u2082_278_);
lean_dec_ref(v_r_u2082_278_);
lean_dec(v_r_u2081_277_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(lean_object* v_upperBound_283_, lean_object* v___x_284_, lean_object* v_range_285_, lean_object* v_a_286_, lean_object* v_b_287_){
_start:
{
lean_object* v_a_289_; uint8_t v___x_293_; 
v___x_293_ = lean_nat_dec_lt(v_a_286_, v_upperBound_283_);
if (v___x_293_ == 0)
{
lean_dec(v_a_286_);
lean_dec_ref(v_range_285_);
lean_inc_ref(v_b_287_);
return v_b_287_;
}
else
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; lean_object* v___x_300_; 
v___x_294_ = lean_box(0);
v___x_295_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___closed__0));
v___x_296_ = lean_unsigned_to_nat(2u);
v___x_297_ = lean_nat_mul(v___x_296_, v_a_286_);
v___x_298_ = l_Lean_Syntax_getArg(v___x_284_, v___x_297_);
lean_dec(v___x_297_);
v___x_299_ = 0;
v___x_300_ = l_Lean_Syntax_getPos_x3f(v___x_298_, v___x_299_);
lean_dec(v___x_298_);
if (lean_obj_tag(v___x_300_) == 1)
{
lean_object* v_val_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_319_; 
v_val_301_ = lean_ctor_get(v___x_300_, 0);
v_isSharedCheck_319_ = !lean_is_exclusive(v___x_300_);
if (v_isSharedCheck_319_ == 0)
{
v___x_303_ = v___x_300_;
v_isShared_304_ = v_isSharedCheck_319_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_val_301_);
lean_dec(v___x_300_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_319_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v_stop_305_; uint8_t v___x_306_; 
v_stop_305_ = lean_ctor_get(v_range_285_, 1);
v___x_306_ = lean_nat_dec_lt(v_stop_305_, v_val_301_);
lean_dec(v_val_301_);
if (v___x_306_ == 0)
{
lean_del_object(v___x_303_);
v_a_289_ = v___x_295_;
goto v___jp_288_;
}
else
{
lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_316_; 
v_isSharedCheck_316_ = !lean_is_exclusive(v_range_285_);
if (v_isSharedCheck_316_ == 0)
{
lean_object* v_unused_317_; lean_object* v_unused_318_; 
v_unused_317_ = lean_ctor_get(v_range_285_, 1);
lean_dec(v_unused_317_);
v_unused_318_ = lean_ctor_get(v_range_285_, 0);
lean_dec(v_unused_318_);
v___x_308_ = v_range_285_;
v_isShared_309_ = v_isSharedCheck_316_;
goto v_resetjp_307_;
}
else
{
lean_dec(v_range_285_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_316_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v___x_311_; 
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v_a_286_);
v___x_311_ = v___x_303_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_a_286_);
v___x_311_ = v_reuseFailAlloc_315_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_313_; 
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 1, v___x_294_);
lean_ctor_set(v___x_308_, 0, v___x_311_);
v___x_313_ = v___x_308_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_311_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v___x_294_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
}
}
}
}
else
{
lean_dec(v___x_300_);
v_a_289_ = v___x_295_;
goto v___jp_288_;
}
}
v___jp_288_:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_unsigned_to_nat(1u);
v___x_291_ = lean_nat_add(v_a_286_, v___x_290_);
lean_dec(v_a_286_);
v_a_286_ = v___x_291_;
v_b_287_ = v_a_289_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___boxed(lean_object* v_upperBound_320_, lean_object* v___x_321_, lean_object* v_range_322_, lean_object* v_a_323_, lean_object* v_b_324_){
_start:
{
lean_object* v_res_325_; 
v_res_325_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v_upperBound_320_, v___x_321_, v_range_322_, v_a_323_, v_b_324_);
lean_dec_ref(v_b_324_);
lean_dec(v___x_321_);
lean_dec(v_upperBound_320_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(lean_object* v_stx_326_, lean_object* v_a_327_, uint8_t v___x_328_, lean_object* v_snd_329_, lean_object* v_____r_330_, lean_object* v_childRes_331_){
_start:
{
lean_object* v___y_333_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = l_Lean_Syntax_getArg(v_stx_326_, v_a_327_);
v___x_338_ = l_Lean_Syntax_getTailPos_x3f(v___x_337_, v___x_328_);
lean_dec(v___x_337_);
if (!lean_is_scalar(v___x_338_))
{
lean_dec(v_snd_329_);
v___y_333_ = v___x_338_;
goto v___jp_332_;
}
else
{
v___y_333_ = v_snd_329_;
goto v___jp_332_;
}
v___jp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_334_, 0, v_childRes_331_);
lean_ctor_set(v___x_334_, 1, v___y_333_);
v___x_335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
v___x_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
return v___x_336_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0___boxed(lean_object* v_stx_339_, lean_object* v_a_340_, lean_object* v___x_341_, lean_object* v_snd_342_, lean_object* v_____r_343_, lean_object* v_childRes_344_){
_start:
{
uint8_t v___x_2752__boxed_345_; lean_object* v_res_346_; 
v___x_2752__boxed_345_ = lean_unbox(v___x_341_);
v_res_346_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_339_, v_a_340_, v___x_2752__boxed_345_, v_snd_342_, v_____r_343_, v_childRes_344_);
lean_dec(v_a_340_);
lean_dec(v_stx_339_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(lean_object* v___y_357_, lean_object* v___x_358_, lean_object* v_range_359_, lean_object* v___x_360_, lean_object* v_preferred_361_, lean_object* v_a_362_, lean_object* v_b_363_){
_start:
{
lean_object* v_inner_364_; lean_object* v_next_365_; 
v_inner_364_ = lean_ctor_get(v_a_362_, 2);
lean_inc(v_inner_364_);
v_next_365_ = lean_ctor_get(v_inner_364_, 0);
lean_inc(v_next_365_);
if (!lean_is_scalar(v_next_365_))
{
lean_object* v_nextIdx_367_; lean_object* v_n_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_427_; 
v_nextIdx_367_ = lean_ctor_get(v_a_362_, 0);
v_n_368_ = lean_ctor_get(v_a_362_, 1);
v_isSharedCheck_427_ = !lean_is_exclusive(v_a_362_);
if (v_isSharedCheck_427_ == 0)
{
lean_object* v_unused_428_; 
v_unused_428_ = lean_ctor_get(v_a_362_, 2);
lean_dec(v_unused_428_);
v___x_370_ = v_a_362_;
v_isShared_371_ = v_isSharedCheck_427_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_n_368_);
lean_inc(v_nextIdx_367_);
lean_dec(v_a_362_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_427_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v_upperBound_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_425_; 
v_upperBound_372_ = lean_ctor_get(v_inner_364_, 1);
v_isSharedCheck_425_ = !lean_is_exclusive(v_inner_364_);
if (v_isSharedCheck_425_ == 0)
{
lean_object* v_unused_426_; 
v_unused_426_ = lean_ctor_get(v_inner_364_, 0);
lean_dec(v_unused_426_);
v___x_374_ = v_inner_364_;
v_isShared_375_ = v_isSharedCheck_425_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_upperBound_372_);
lean_dec(v_inner_364_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_425_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v_val_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_424_; 
v_val_376_ = lean_ctor_get(v_next_365_, 0);
v_isSharedCheck_424_ = !lean_is_exclusive(v_next_365_);
if (v_isSharedCheck_424_ == 0)
{
v___x_378_ = v_next_365_;
v_isShared_379_ = v_isSharedCheck_424_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_val_376_);
lean_dec(v_next_365_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_424_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_380_ = lean_nat_add(v_val_376_, v_nextIdx_367_);
lean_dec(v_nextIdx_367_);
lean_dec(v_val_376_);
v___x_381_ = lean_nat_dec_lt(v___x_380_, v_upperBound_372_);
if (v___x_381_ == 0)
{
lean_object* v___x_383_; 
lean_dec(v___x_380_);
lean_del_object(v___x_374_);
lean_dec(v_upperBound_372_);
lean_del_object(v___x_370_);
lean_dec(v_n_368_);
lean_dec_ref(v_preferred_361_);
lean_dec(v___x_360_);
lean_dec_ref(v_range_359_);
lean_dec(v___x_358_);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 0, v_b_363_);
v___x_383_ = v___x_378_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v_b_363_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
else
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_388_; 
v___x_385_ = lean_unsigned_to_nat(1u);
v___x_386_ = lean_nat_add(v___x_380_, v___x_385_);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 0, v___x_386_);
v___x_388_ = v___x_378_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_386_);
v___x_388_ = v_reuseFailAlloc_423_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
lean_object* v___x_390_; 
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 0, v___x_388_);
v___x_390_ = v___x_374_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v_upperBound_372_);
v___x_390_ = v_reuseFailAlloc_422_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
lean_object* v___x_392_; 
lean_inc(v_n_368_);
if (v_isShared_371_ == 0)
{
lean_ctor_set(v___x_370_, 2, v___x_390_);
lean_ctor_set(v___x_370_, 0, v_n_368_);
v___x_392_ = v___x_370_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v_n_368_);
lean_ctor_set(v_reuseFailAlloc_421_, 1, v_n_368_);
lean_ctor_set(v_reuseFailAlloc_421_, 2, v___x_390_);
v___x_392_ = v_reuseFailAlloc_421_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
lean_object* v_val_394_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_399_ = l_Lean_Syntax_getArg(v___x_358_, v___x_380_);
v___x_400_ = lean_box(0);
v___x_401_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_359_, v___x_399_, v___x_400_);
if (lean_obj_tag(v___x_401_) == 1)
{
lean_object* v_val_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v_val_402_ = lean_ctor_get(v___x_401_, 0);
lean_inc(v_val_402_);
lean_dec_ref_known(v___x_401_, 1);
lean_inc(v___x_358_);
v___x_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_403_, 0, v___x_358_);
lean_ctor_set(v___x_403_, 1, v___x_380_);
lean_inc(v___x_360_);
v___x_404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
lean_ctor_set(v___x_404_, 1, v___x_360_);
lean_inc(v___x_399_);
lean_inc_ref(v___x_404_);
lean_inc_ref(v_range_359_);
lean_inc_ref(v_preferred_361_);
v___x_405_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_361_, v_range_359_, v___x_404_, v___x_399_, v___x_400_);
if (!lean_is_scalar(v___x_405_))
{
lean_object* v_val_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_419_; 
v_val_406_ = lean_ctor_get(v___x_405_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_405_);
if (v_isSharedCheck_419_ == 0)
{
v___x_408_ = v___x_405_;
v_isShared_409_ = v_isSharedCheck_419_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_val_406_);
lean_dec(v___x_405_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_419_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
if (!lean_is_scalar(v_val_406_))
{
lean_object* v_val_418_; 
lean_del_object(v___x_408_);
lean_dec_ref_known(v___x_404_, 2);
lean_dec(v_val_402_);
lean_dec(v___x_399_);
v_val_418_ = lean_ctor_get(v_val_406_, 0);
lean_inc(v_val_418_);
lean_dec_ref_known(v_val_406_, 1);
v_val_394_ = v_val_418_;
goto v___jp_393_;
}
else
{
uint8_t v___x_410_; 
v___x_410_ = lean_unbox(v_val_402_);
lean_dec(v_val_402_);
if (v___x_410_ == 0)
{
lean_del_object(v___x_408_);
lean_dec_ref_known(v___x_404_, 2);
lean_dec(v___x_399_);
v_a_362_ = v___x_392_;
goto _start;
}
else
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_416_; 
v___x_412_ = lean_unsigned_to_nat(0u);
v___x_413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_413_, 0, v___x_399_);
lean_ctor_set(v___x_413_, 1, v___x_412_);
v___x_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
lean_ctor_set(v___x_414_, 1, v___x_404_);
if (v_isShared_409_ == 0)
{
lean_ctor_set_tag(v___x_408_, 0);
lean_ctor_set(v___x_408_, 0, v___x_414_);
v___x_416_ = v___x_408_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v___x_414_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
v_val_394_ = v___x_416_;
goto v___jp_393_;
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_404_, 2);
lean_dec(v_val_402_);
lean_dec(v___x_399_);
lean_dec_ref(v___x_392_);
lean_dec(v_b_363_);
lean_dec_ref(v_preferred_361_);
lean_dec(v___x_360_);
lean_dec_ref(v_range_359_);
lean_dec(v___x_358_);
return v___x_405_;
}
}
else
{
lean_dec(v___x_401_);
lean_dec(v___x_399_);
lean_dec(v___x_380_);
v_a_362_ = v___x_392_;
goto _start;
}
v___jp_393_:
{
if (!lean_is_scalar(v_b_363_))
{
lean_object* v___x_398_; 
lean_dec_ref_known(v_b_363_, 1);
lean_dec_ref(v_val_394_);
lean_dec_ref(v___x_392_);
lean_dec_ref(v_preferred_361_);
lean_dec(v___x_360_);
lean_dec_ref(v_range_359_);
lean_dec(v___x_358_);
v___x_398_ = lean_box(0);
return v___x_398_;
}
else
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge(v___y_357_, v_val_394_);
lean_dec_ref(v_val_394_);
v___x_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_396_, 0, v___x_395_);
v_a_362_ = v___x_392_;
v_b_363_ = v___x_396_;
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
lean_object* v___x_366_; 
lean_dec(v_inner_364_);
lean_dec_ref(v_a_362_);
lean_dec_ref(v_preferred_361_);
lean_dec(v___x_360_);
lean_dec_ref(v_range_359_);
lean_dec(v___x_358_);
v___x_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_366_, 0, v_b_363_);
return v___x_366_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(lean_object* v_preferred_435_, lean_object* v_range_436_, lean_object* v_stack_437_, lean_object* v_stx_438_, lean_object* v_prev_x3f_439_){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
lean_inc(v_stx_438_);
v___x_440_ = l_Lean_Syntax_getKind(v_stx_438_);
v___x_441_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3));
v___x_442_ = lean_name_eq(v___x_440_, v___x_441_);
lean_dec(v___x_440_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v_childRes_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_443_ = l_Lean_Syntax_getNumArgs(v_stx_438_);
v___x_444_ = lean_unsigned_to_nat(0u);
v_childRes_445_ = lean_box(0);
v___x_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_446_, 0, v_childRes_445_);
lean_ctor_set(v___x_446_, 1, v_prev_x3f_439_);
v___x_447_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v___x_443_, v_stx_438_, v_range_436_, v_stack_437_, v_preferred_435_, v___x_444_, v___x_446_);
lean_dec(v___x_443_);
if (!lean_is_scalar(v___x_447_))
{
lean_object* v_val_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_456_; 
v_val_448_ = lean_ctor_get(v___x_447_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_447_);
if (v_isSharedCheck_456_ == 0)
{
v___x_450_ = v___x_447_;
v_isShared_451_ = v_isSharedCheck_456_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_val_448_);
lean_dec(v___x_447_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_456_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v_fst_452_; lean_object* v___x_454_; 
v_fst_452_ = lean_ctor_get(v_val_448_, 0);
lean_inc(v_fst_452_);
lean_dec(v_val_448_);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 0, v_fst_452_);
v___x_454_ = v___x_450_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v_fst_452_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
}
}
else
{
return v_childRes_445_;
}
}
else
{
lean_object* v___x_457_; lean_object* v___y_459_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_479_; lean_object* v___y_480_; lean_object* v___y_481_; uint8_t v___y_482_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; uint8_t v_bracket_490_; lean_object* v___y_492_; lean_object* v___y_493_; lean_object* v___y_494_; lean_object* v___y_495_; lean_object* v___y_499_; 
lean_dec(v_prev_x3f_439_);
v___x_457_ = lean_unsigned_to_nat(0u);
v___x_487_ = l_Lean_Syntax_getArg(v_stx_438_, v___x_457_);
lean_inc(v___x_487_);
v___x_488_ = l_Lean_Syntax_getKind(v___x_487_);
v___x_489_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6));
v_bracket_490_ = lean_name_eq(v___x_488_, v___x_489_);
lean_dec(v___x_488_);
if (v_bracket_490_ == 0)
{
v___y_499_ = v___x_457_;
goto v___jp_498_;
}
else
{
lean_object* v___x_518_; 
v___x_518_ = lean_unsigned_to_nat(1u);
v___y_499_ = v___x_518_;
goto v___jp_498_;
}
v___jp_458_:
{
lean_object* v_childRes_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v_childRes_462_ = lean_box(0);
v___x_463_ = l_Lean_Syntax_getNumArgs(v___y_460_);
v___x_464_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__4));
v___x_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
lean_ctor_set(v___x_465_, 1, v___x_463_);
v___x_466_ = lean_unsigned_to_nat(1u);
v___x_467_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_467_, 0, v___x_457_);
lean_ctor_set(v___x_467_, 1, v___x_466_);
lean_ctor_set(v___x_467_, 2, v___x_465_);
v___x_468_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_461_, v___y_460_, v_range_436_, v___y_459_, v_preferred_435_, v___x_467_, v_childRes_462_);
if (!lean_is_scalar(v___x_468_))
{
lean_object* v_val_469_; 
v_val_469_ = lean_ctor_get(v___x_468_, 0);
if (!lean_is_scalar(v_val_469_))
{
lean_dec(v___y_461_);
return v___x_468_;
}
else
{
lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_476_; 
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_468_);
if (v_isSharedCheck_476_ == 0)
{
lean_object* v_unused_477_; 
v_unused_477_ = lean_ctor_get(v___x_468_, 0);
lean_dec(v_unused_477_);
v___x_471_ = v___x_468_;
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
else
{
lean_dec(v___x_468_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_474_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 0, v___y_461_);
v___x_474_ = v___x_471_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v___y_461_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
}
else
{
lean_dec(v___y_461_);
return v___x_468_;
}
}
v___jp_478_:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
lean_inc(v___y_481_);
v___x_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_483_, 0, v___y_481_);
lean_ctor_set(v___x_483_, 1, v___x_457_);
lean_inc(v___y_480_);
v___x_484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_484_, 0, v___x_483_);
lean_ctor_set(v___x_484_, 1, v___y_480_);
v___x_485_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_485_, 0, v___y_479_);
lean_ctor_set(v___x_485_, 1, v___x_484_);
lean_ctor_set_uint8(v___x_485_, sizeof(void*)*2, v___y_482_);
v___x_486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_486_, 0, v___x_485_);
v___y_459_ = v___y_480_;
v___y_460_ = v___y_481_;
v___y_461_ = v___x_486_;
goto v___jp_458_;
}
v___jp_491_:
{
if (v_bracket_490_ == 0)
{
lean_object* v___x_496_; uint8_t v___x_497_; 
lean_inc_ref(v_preferred_435_);
v___x_496_ = lean_apply_1(v_preferred_435_, v___y_492_);
v___x_497_ = lean_unbox(v___x_496_);
v___y_479_ = v___y_495_;
v___y_480_ = v___y_493_;
v___y_481_ = v___y_494_;
v___y_482_ = v___x_497_;
goto v___jp_478_;
}
else
{
lean_dec(v___y_492_);
v___y_479_ = v___y_495_;
v___y_480_ = v___y_493_;
v___y_481_ = v___y_494_;
v___y_482_ = v___x_442_;
goto v___jp_478_;
}
}
v___jp_498_:
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; lean_object* v___x_507_; 
lean_inc(v___y_499_);
lean_inc(v___x_487_);
v___x_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_500_, 0, v___x_487_);
lean_ctor_set(v___x_500_, 1, v___y_499_);
v___x_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_501_, 0, v_stx_438_);
lean_ctor_set(v___x_501_, 1, v___x_457_);
v___x_502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_502_, 0, v___x_501_);
lean_ctor_set(v___x_502_, 1, v_stack_437_);
v___x_503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_500_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v___x_504_ = l_Lean_Syntax_getArg(v___x_487_, v___y_499_);
lean_dec(v___y_499_);
lean_dec(v___x_487_);
v___x_505_ = l_Lean_Syntax_getArg(v___x_504_, v___x_457_);
v___x_506_ = 0;
v___x_507_ = l_Lean_Syntax_getPos_x3f(v___x_505_, v___x_506_);
lean_dec(v___x_505_);
if (!lean_is_scalar(v___x_507_))
{
lean_object* v_val_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v_fst_513_; 
v_val_509_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_val_509_);
lean_dec_ref_known(v___x_507_, 1);
v___x_510_ = l_Lean_Syntax_getNumArgs(v___x_504_);
v___x_511_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___closed__0));
lean_inc_ref(v_range_436_);
v___x_512_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v___x_510_, v___x_504_, v_range_436_, v___x_457_, v___x_511_);
v_fst_513_ = lean_ctor_get(v___x_512_, 0);
lean_inc(v_fst_513_);
lean_dec_ref(v___x_512_);
if (!lean_is_scalar(v_fst_513_))
{
lean_object* v_val_517_; 
lean_dec(v___x_510_);
v_val_517_ = lean_ctor_get(v_fst_513_, 0);
lean_inc(v_val_517_);
lean_dec_ref_known(v_fst_513_, 1);
v___y_492_ = v_val_509_;
v___y_493_ = v___x_503_;
v___y_494_ = v___x_504_;
v___y_495_ = v_val_517_;
goto v___jp_491_;
}
else
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_514_ = lean_unsigned_to_nat(1u);
v___x_515_ = lean_nat_add(v___x_510_, v___x_514_);
lean_dec(v___x_510_);
v___x_516_ = lean_nat_shiftr(v___x_515_, v___x_514_);
lean_dec(v___x_515_);
v___y_492_ = v_val_509_;
v___y_493_ = v___x_503_;
v___y_494_ = v___x_504_;
v___y_495_ = v___x_516_;
goto v___jp_491_;
}
}
else
{
lean_object* v___x_508_; 
v___x_508_ = lean_box(0);
v___y_459_ = v___x_503_;
v___y_460_ = v___x_504_;
v___y_461_ = v___x_508_;
goto v___jp_458_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(lean_object* v_upperBound_519_, lean_object* v_stx_520_, lean_object* v_range_521_, lean_object* v_stack_522_, lean_object* v_preferred_523_, lean_object* v_a_524_, lean_object* v_b_525_){
_start:
{
lean_object* v___y_527_; uint8_t v___x_542_; 
v___x_542_ = lean_nat_dec_lt(v_a_524_, v_upperBound_519_);
if (v___x_542_ == 0)
{
lean_object* v___x_543_; 
lean_dec(v_a_524_);
lean_dec_ref(v_preferred_523_);
lean_dec(v_stack_522_);
lean_dec_ref(v_range_521_);
lean_dec(v_stx_520_);
v___x_543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_543_, 0, v_b_525_);
return v___x_543_;
}
else
{
lean_object* v_fst_544_; lean_object* v_snd_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_565_; 
v_fst_544_ = lean_ctor_get(v_b_525_, 0);
v_snd_545_ = lean_ctor_get(v_b_525_, 1);
v_isSharedCheck_565_ = !lean_is_exclusive(v_b_525_);
if (v_isSharedCheck_565_ == 0)
{
v___x_547_ = v_b_525_;
v_isShared_548_ = v_isSharedCheck_565_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_snd_545_);
lean_inc(v_fst_544_);
lean_dec(v_b_525_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_565_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_549_ = l_Lean_Syntax_getArg(v_stx_520_, v_a_524_);
lean_inc(v_snd_545_);
v___x_550_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_521_, v___x_549_, v_snd_545_);
if (lean_obj_tag(v___x_550_) == 1)
{
lean_object* v___x_552_; 
lean_dec_ref_known(v___x_550_, 1);
lean_inc(v_a_524_);
lean_inc(v_stx_520_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 1, v_a_524_);
lean_ctor_set(v___x_547_, 0, v_stx_520_);
v___x_552_ = v___x_547_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v_stx_520_);
lean_ctor_set(v_reuseFailAlloc_562_, 1, v_a_524_);
v___x_552_ = v_reuseFailAlloc_562_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
lean_object* v___x_553_; lean_object* v___x_554_; 
lean_inc(v_stack_522_);
v___x_553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_553_, 0, v___x_552_);
lean_ctor_set(v___x_553_, 1, v_stack_522_);
lean_inc(v_snd_545_);
lean_inc_ref(v_range_521_);
lean_inc_ref(v_preferred_523_);
v___x_554_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_523_, v_range_521_, v___x_553_, v___x_549_, v_snd_545_);
if (!lean_is_scalar(v___x_554_))
{
lean_object* v_val_556_; 
v_val_556_ = lean_ctor_get(v___x_554_, 0);
lean_inc(v_val_556_);
lean_dec_ref_known(v___x_554_, 1);
if (lean_obj_tag(v_val_556_) == 1)
{
if (!lean_is_scalar(v_fst_544_))
{
lean_object* v___x_559_; 
lean_dec_ref_known(v_fst_544_, 1);
lean_dec_ref_known(v_val_556_, 1);
lean_dec(v_snd_545_);
lean_dec(v_a_524_);
lean_dec_ref(v_preferred_523_);
lean_dec(v_stack_522_);
lean_dec_ref(v_range_521_);
lean_dec(v_stx_520_);
v___x_559_ = lean_box(0);
return v___x_559_;
}
else
{
lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_557_ = lean_box(0);
v___x_558_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_520_, v_a_524_, v___x_542_, v_snd_545_, v___x_557_, v_val_556_);
v___y_527_ = v___x_558_;
goto v___jp_526_;
}
}
else
{
lean_object* v___x_560_; lean_object* v___x_561_; 
lean_dec(v_val_556_);
v___x_560_ = lean_box(0);
v___x_561_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_520_, v_a_524_, v___x_542_, v_snd_545_, v___x_560_, v_fst_544_);
v___y_527_ = v___x_561_;
goto v___jp_526_;
}
}
else
{
lean_object* v___x_555_; 
lean_dec(v_snd_545_);
lean_dec(v_fst_544_);
lean_dec(v_a_524_);
lean_dec_ref(v_preferred_523_);
lean_dec(v_stack_522_);
lean_dec_ref(v_range_521_);
lean_dec(v_stx_520_);
v___x_555_ = lean_box(0);
return v___x_555_;
}
}
}
else
{
lean_object* v___x_563_; lean_object* v___x_564_; 
lean_dec(v___x_550_);
lean_dec(v___x_549_);
lean_del_object(v___x_547_);
v___x_563_ = lean_box(0);
v___x_564_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_520_, v_a_524_, v___x_542_, v_snd_545_, v___x_563_, v_fst_544_);
v___y_527_ = v___x_564_;
goto v___jp_526_;
}
}
}
v___jp_526_:
{
if (!lean_is_scalar(v___y_527_))
{
lean_object* v_val_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_541_; 
v_val_529_ = lean_ctor_get(v___y_527_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v___y_527_);
if (v_isSharedCheck_541_ == 0)
{
v___x_531_ = v___y_527_;
v_isShared_532_ = v_isSharedCheck_541_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_val_529_);
lean_dec(v___y_527_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_541_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
if (lean_obj_tag(v_val_529_) == 0)
{
lean_object* v_a_533_; lean_object* v___x_535_; 
lean_dec(v_a_524_);
lean_dec_ref(v_preferred_523_);
lean_dec(v_stack_522_);
lean_dec_ref(v_range_521_);
lean_dec(v_stx_520_);
v_a_533_ = lean_ctor_get(v_val_529_, 0);
lean_inc(v_a_533_);
lean_dec_ref_known(v_val_529_, 1);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 0, v_a_533_);
v___x_535_ = v___x_531_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_a_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
else
{
lean_object* v_a_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
lean_del_object(v___x_531_);
v_a_537_ = lean_ctor_get(v_val_529_, 0);
lean_inc(v_a_537_);
lean_dec_ref_known(v_val_529_, 1);
v___x_538_ = lean_unsigned_to_nat(1u);
v___x_539_ = lean_nat_add(v_a_524_, v___x_538_);
lean_dec(v_a_524_);
v_a_524_ = v___x_539_;
v_b_525_ = v_a_537_;
goto _start;
}
}
}
else
{
lean_object* v___x_528_; 
lean_dec(v_a_524_);
lean_dec_ref(v_preferred_523_);
lean_dec(v_stack_522_);
lean_dec_ref(v_range_521_);
lean_dec(v_stx_520_);
v___x_528_ = lean_box(0);
return v___x_528_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___boxed(lean_object* v_upperBound_566_, lean_object* v_stx_567_, lean_object* v_range_568_, lean_object* v_stack_569_, lean_object* v_preferred_570_, lean_object* v_a_571_, lean_object* v_b_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v_upperBound_566_, v_stx_567_, v_range_568_, v_stack_569_, v_preferred_570_, v_a_571_, v_b_572_);
lean_dec(v_upperBound_566_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg___boxed(lean_object* v___y_574_, lean_object* v___x_575_, lean_object* v_range_576_, lean_object* v___x_577_, lean_object* v_preferred_578_, lean_object* v_a_579_, lean_object* v_b_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_574_, v___x_575_, v_range_576_, v___x_577_, v_preferred_578_, v_a_579_, v_b_580_);
lean_dec(v___y_574_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0(lean_object* v_upperBound_582_, lean_object* v_stx_583_, lean_object* v_range_584_, lean_object* v_stack_585_, lean_object* v_preferred_586_, lean_object* v_inst_587_, lean_object* v_R_588_, lean_object* v_a_589_, lean_object* v_b_590_, lean_object* v_c_591_){
_start:
{
lean_object* v___x_592_; 
v___x_592_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v_upperBound_582_, v_stx_583_, v_range_584_, v_stack_585_, v_preferred_586_, v_a_589_, v_b_590_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___boxed(lean_object* v_upperBound_593_, lean_object* v_stx_594_, lean_object* v_range_595_, lean_object* v_stack_596_, lean_object* v_preferred_597_, lean_object* v_inst_598_, lean_object* v_R_599_, lean_object* v_a_600_, lean_object* v_b_601_, lean_object* v_c_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0(v_upperBound_593_, v_stx_594_, v_range_595_, v_stack_596_, v_preferred_597_, v_inst_598_, v_R_599_, v_a_600_, v_b_601_, v_c_602_);
lean_dec(v_upperBound_593_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1(lean_object* v___y_604_, lean_object* v___x_605_, lean_object* v_range_606_, lean_object* v___x_607_, lean_object* v_preferred_608_, lean_object* v_inst_609_, lean_object* v_R_610_, lean_object* v_a_611_, lean_object* v_b_612_, lean_object* v_c_613_){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_604_, v___x_605_, v_range_606_, v___x_607_, v_preferred_608_, v_a_611_, v_b_612_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___boxed(lean_object* v___y_615_, lean_object* v___x_616_, lean_object* v_range_617_, lean_object* v___x_618_, lean_object* v_preferred_619_, lean_object* v_inst_620_, lean_object* v_R_621_, lean_object* v_a_622_, lean_object* v_b_623_, lean_object* v_c_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1(v___y_615_, v___x_616_, v_range_617_, v___x_618_, v_preferred_619_, v_inst_620_, v_R_621_, v_a_622_, v_b_623_, v_c_624_);
lean_dec(v___y_615_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2(lean_object* v_upperBound_626_, lean_object* v___x_627_, lean_object* v_range_628_, lean_object* v_inst_629_, lean_object* v_R_630_, lean_object* v_a_631_, lean_object* v_b_632_, lean_object* v_c_633_){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v_upperBound_626_, v___x_627_, v_range_628_, v_a_631_, v_b_632_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___boxed(lean_object* v_upperBound_635_, lean_object* v___x_636_, lean_object* v_range_637_, lean_object* v_inst_638_, lean_object* v_R_639_, lean_object* v_a_640_, lean_object* v_b_641_, lean_object* v_c_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2(v_upperBound_635_, v___x_636_, v_range_637_, v_inst_638_, v_R_639_, v_a_640_, v_b_641_, v_c_642_);
lean_dec_ref(v_b_641_);
lean_dec(v___x_636_);
lean_dec(v_upperBound_635_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findTactic_x3f(lean_object* v_preferred_644_, lean_object* v_range_645_, lean_object* v_root_646_){
_start:
{
lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_647_ = lean_box(0);
v___x_648_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_645_, v_root_646_, v___x_647_);
if (!lean_is_scalar(v___x_648_))
{
lean_object* v___x_649_; lean_object* v___x_650_; 
lean_dec_ref_known(v___x_648_, 1);
v___x_649_ = lean_box(0);
v___x_650_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_644_, v_range_645_, v___x_649_, v_root_646_, v___x_647_);
if (!lean_is_scalar(v___x_650_))
{
lean_object* v_val_651_; 
v_val_651_ = lean_ctor_get(v___x_650_, 0);
lean_inc(v_val_651_);
lean_dec_ref_known(v___x_650_, 1);
return v_val_651_;
}
else
{
return v___x_647_;
}
}
else
{
lean_dec(v_root_646_);
lean_dec_ref(v_range_645_);
lean_dec_ref(v_preferred_644_);
return v___x_647_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(lean_object* v_ctx_x3f_664_, lean_object* v_i_665_, lean_object* v_kind_666_, lean_object* v_tgtRange_667_, lean_object* v_f_668_, uint8_t v_canonicalOnly_669_, lean_object* v_as_670_, size_t v_sz_671_, size_t v_i_672_, lean_object* v_b_673_){
_start:
{
uint8_t v___x_674_; 
v___x_674_ = lean_usize_dec_lt(v_i_672_, v_sz_671_);
if (v___x_674_ == 0)
{
lean_object* v___x_675_; 
lean_dec_ref(v_f_668_);
lean_dec(v_ctx_x3f_664_);
v___x_675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_675_, 0, v_b_673_);
return v___x_675_;
}
else
{
lean_object* v_snd_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_701_; 
v_snd_676_ = lean_ctor_get(v_b_673_, 1);
v_isSharedCheck_701_ = !lean_is_exclusive(v_b_673_);
if (v_isSharedCheck_701_ == 0)
{
lean_object* v_unused_702_; 
v_unused_702_ = lean_ctor_get(v_b_673_, 0);
lean_dec(v_unused_702_);
v___x_678_ = v_b_673_;
v_isShared_679_ = v_isSharedCheck_701_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_snd_676_);
lean_dec(v_b_673_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_701_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_680_; lean_object* v_a_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_680_ = lean_box(0);
v_a_681_ = lean_array_uget_borrowed(v_as_670_, v_i_672_);
lean_inc(v_ctx_x3f_664_);
v___x_682_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_664_, v_i_665_);
lean_inc_ref(v_f_668_);
lean_inc(v_a_681_);
v___x_683_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_666_, v_tgtRange_667_, v___x_682_, v_a_681_, v_f_668_, v_canonicalOnly_669_);
if (lean_obj_tag(v___x_683_) == 1)
{
lean_object* v___x_685_; 
lean_dec_ref(v_f_668_);
lean_dec(v_ctx_x3f_664_);
lean_inc_ref(v___x_683_);
if (v_isShared_679_ == 0)
{
lean_ctor_set(v___x_678_, 1, v___x_680_);
lean_ctor_set(v___x_678_, 0, v___x_683_);
v___x_685_ = v___x_678_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_683_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v___x_680_);
v___x_685_ = v_reuseFailAlloc_696_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_694_; 
v_isSharedCheck_694_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_694_ == 0)
{
lean_object* v_unused_695_; 
v_unused_695_ = lean_ctor_get(v___x_683_, 0);
lean_dec(v_unused_695_);
v___x_687_ = v___x_683_;
v_isShared_688_ = v_isSharedCheck_694_;
goto v_resetjp_686_;
}
else
{
lean_dec(v___x_683_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_694_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_690_; 
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_685_);
v___x_690_ = v___x_687_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v___x_685_);
v___x_690_ = v_reuseFailAlloc_693_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_691_, 0, v___x_690_);
lean_ctor_set(v___x_691_, 1, v_snd_676_);
v___x_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_692_, 0, v___x_691_);
return v___x_692_;
}
}
}
}
else
{
lean_object* v___x_697_; size_t v___x_698_; size_t v___x_699_; 
lean_dec(v___x_683_);
lean_del_object(v___x_678_);
lean_dec(v_snd_676_);
v___x_697_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__1));
v___x_698_ = ((size_t)1ULL);
v___x_699_ = lean_usize_add(v_i_672_, v___x_698_);
v_i_672_ = v___x_699_;
v_b_673_ = v___x_697_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(lean_object* v_ctx_x3f_703_, lean_object* v_i_704_, lean_object* v_kind_705_, lean_object* v_tgtRange_706_, lean_object* v_f_707_, uint8_t v_canonicalOnly_708_, lean_object* v_as_709_, size_t v_sz_710_, size_t v_i_711_, lean_object* v_b_712_){
_start:
{
uint8_t v___x_713_; 
v___x_713_ = lean_usize_dec_lt(v_i_711_, v_sz_710_);
if (v___x_713_ == 0)
{
lean_object* v___x_714_; 
lean_dec_ref(v_f_707_);
lean_dec(v_ctx_x3f_703_);
v___x_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_714_, 0, v_b_712_);
return v___x_714_;
}
else
{
lean_object* v_snd_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_740_; 
v_snd_715_ = lean_ctor_get(v_b_712_, 1);
v_isSharedCheck_740_ = !lean_is_exclusive(v_b_712_);
if (v_isSharedCheck_740_ == 0)
{
lean_object* v_unused_741_; 
v_unused_741_ = lean_ctor_get(v_b_712_, 0);
lean_dec(v_unused_741_);
v___x_717_ = v_b_712_;
v_isShared_718_ = v_isSharedCheck_740_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_snd_715_);
lean_dec(v_b_712_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_740_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_719_; lean_object* v_a_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_719_ = lean_box(0);
v_a_720_ = lean_array_uget_borrowed(v_as_709_, v_i_711_);
lean_inc(v_ctx_x3f_703_);
v___x_721_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_703_, v_i_704_);
lean_inc_ref(v_f_707_);
lean_inc(v_a_720_);
v___x_722_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_705_, v_tgtRange_706_, v___x_721_, v_a_720_, v_f_707_, v_canonicalOnly_708_);
if (lean_obj_tag(v___x_722_) == 1)
{
lean_object* v___x_724_; 
lean_dec_ref(v_f_707_);
lean_dec(v_ctx_x3f_703_);
lean_inc_ref(v___x_722_);
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 1, v___x_719_);
lean_ctor_set(v___x_717_, 0, v___x_722_);
v___x_724_ = v___x_717_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v___x_722_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v___x_719_);
v___x_724_ = v_reuseFailAlloc_735_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_733_; 
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_722_);
if (v_isSharedCheck_733_ == 0)
{
lean_object* v_unused_734_; 
v_unused_734_ = lean_ctor_get(v___x_722_, 0);
lean_dec(v_unused_734_);
v___x_726_ = v___x_722_;
v_isShared_727_ = v_isSharedCheck_733_;
goto v_resetjp_725_;
}
else
{
lean_dec(v___x_722_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_733_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_729_; 
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 0, v___x_724_);
v___x_729_ = v___x_726_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_724_);
v___x_729_ = v_reuseFailAlloc_732_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_729_);
lean_ctor_set(v___x_730_, 1, v_snd_715_);
v___x_731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_731_, 0, v___x_730_);
return v___x_731_;
}
}
}
}
else
{
lean_object* v___x_736_; size_t v___x_737_; size_t v___x_738_; lean_object* v___x_739_; 
lean_dec(v___x_722_);
lean_del_object(v___x_717_);
lean_dec(v_snd_715_);
v___x_736_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__1));
v___x_737_ = ((size_t)1ULL);
v___x_738_ = lean_usize_add(v_i_711_, v___x_737_);
v___x_739_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(v_ctx_x3f_703_, v_i_704_, v_kind_705_, v_tgtRange_706_, v_f_707_, v_canonicalOnly_708_, v_as_709_, v_sz_710_, v___x_738_, v___x_736_);
return v___x_739_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(lean_object* v_ctx_x3f_742_, lean_object* v_i_743_, lean_object* v_kind_744_, lean_object* v_tgtRange_745_, lean_object* v_f_746_, uint8_t v_canonicalOnly_747_, lean_object* v_t_748_, lean_object* v_init_749_){
_start:
{
lean_object* v_root_750_; lean_object* v_tail_751_; lean_object* v___x_752_; 
v_root_750_ = lean_ctor_get(v_t_748_, 0);
v_tail_751_ = lean_ctor_get(v_t_748_, 1);
lean_inc_ref(v_f_746_);
lean_inc(v_ctx_x3f_742_);
lean_inc_ref(v_init_749_);
v___x_752_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_749_, v_ctx_x3f_742_, v_i_743_, v_kind_744_, v_tgtRange_745_, v_f_746_, v_canonicalOnly_747_, v_root_750_, v_init_749_);
lean_dec_ref(v_init_749_);
if (!lean_is_scalar(v___x_752_))
{
lean_object* v_val_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_778_; 
v_val_754_ = lean_ctor_get(v___x_752_, 0);
v_isSharedCheck_778_ = !lean_is_exclusive(v___x_752_);
if (v_isSharedCheck_778_ == 0)
{
v___x_756_ = v___x_752_;
v_isShared_757_ = v_isSharedCheck_778_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_val_754_);
lean_dec(v___x_752_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_778_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
if (lean_obj_tag(v_val_754_) == 0)
{
lean_object* v_a_758_; lean_object* v___x_760_; 
lean_dec_ref(v_f_746_);
lean_dec(v_ctx_x3f_742_);
v_a_758_ = lean_ctor_get(v_val_754_, 0);
lean_inc(v_a_758_);
lean_dec_ref_known(v_val_754_, 1);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 0, v_a_758_);
v___x_760_ = v___x_756_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_758_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
else
{
lean_object* v_a_762_; lean_object* v___x_763_; lean_object* v___x_764_; size_t v_sz_765_; size_t v___x_766_; lean_object* v___x_767_; 
lean_del_object(v___x_756_);
v_a_762_ = lean_ctor_get(v_val_754_, 0);
lean_inc(v_a_762_);
lean_dec_ref_known(v_val_754_, 1);
v___x_763_ = lean_box(0);
v___x_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
lean_ctor_set(v___x_764_, 1, v_a_762_);
v_sz_765_ = lean_array_size(v_tail_751_);
v___x_766_ = ((size_t)0ULL);
v___x_767_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(v_ctx_x3f_742_, v_i_743_, v_kind_744_, v_tgtRange_745_, v_f_746_, v_canonicalOnly_747_, v_tail_751_, v_sz_765_, v___x_766_, v___x_764_);
if (!lean_is_scalar(v___x_767_))
{
lean_object* v_val_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_777_; 
v_val_768_ = lean_ctor_get(v___x_767_, 0);
v_isSharedCheck_777_ = !lean_is_exclusive(v___x_767_);
if (v_isSharedCheck_777_ == 0)
{
v___x_770_ = v___x_767_;
v_isShared_771_ = v_isSharedCheck_777_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_val_768_);
lean_dec(v___x_767_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_777_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v_fst_772_; 
v_fst_772_ = lean_ctor_get(v_val_768_, 0);
if (!lean_is_scalar(v_fst_772_))
{
lean_inc_ref(v_fst_772_);
lean_del_object(v___x_770_);
lean_dec(v_val_768_);
return v_fst_772_;
}
else
{
lean_object* v_snd_773_; lean_object* v___x_775_; 
v_snd_773_ = lean_ctor_get(v_val_768_, 1);
lean_inc(v_snd_773_);
lean_dec(v_val_768_);
if (v_isShared_771_ == 0)
{
lean_ctor_set(v___x_770_, 0, v_snd_773_);
v___x_775_ = v___x_770_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_snd_773_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
}
else
{
return v___x_763_;
}
}
}
}
else
{
lean_object* v___x_753_; 
lean_dec_ref(v_f_746_);
lean_dec(v_ctx_x3f_742_);
v___x_753_ = lean_box(0);
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findInfoTree_x3f(lean_object* v_kind_779_, lean_object* v_tgtRange_780_, lean_object* v_ctx_x3f_781_, lean_object* v_t_782_, lean_object* v_f_783_, uint8_t v_canonicalOnly_784_){
_start:
{
switch(lean_ptr_tag(v_t_782_))
{
case 0:
{
lean_object* v_i_785_; lean_object* v_t_786_; lean_object* v___x_787_; 
v_i_785_ = lean_ctor_get(v_t_782_, 0);
lean_inc_ref(v_i_785_);
v_t_786_ = lean_ctor_get(v_t_782_, 1);
lean_inc_ref(v_t_786_);
lean_dec_ref_known(v_t_782_, 2);
v___x_787_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_785_, v_ctx_x3f_781_);
v_ctx_x3f_781_ = v___x_787_;
v_t_782_ = v_t_786_;
goto _start;
}
case 1:
{
lean_object* v_i_789_; lean_object* v_children_790_; 
v_i_789_ = lean_ctor_get(v_t_782_, 0);
v_children_790_ = lean_ctor_get(v_t_782_, 1);
if (lean_obj_tag(v_ctx_x3f_781_) == 1)
{
lean_object* v_val_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v_val_797_ = lean_ctor_get(v_ctx_x3f_781_, 0);
v___x_798_ = l_Lean_Elab_Info_stx(v_i_789_);
v___x_799_ = l_Lean_Syntax_getRange_x3f(v___x_798_, v_canonicalOnly_784_);
if (lean_obj_tag(v___x_799_) == 1)
{
lean_object* v_val_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_813_; 
v_val_800_ = lean_ctor_get(v___x_799_, 0);
v_isSharedCheck_813_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_813_ == 0)
{
v___x_802_ = v___x_799_;
v_isShared_803_ = v_isSharedCheck_813_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_val_800_);
lean_dec(v___x_799_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_813_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v___x_804_; uint8_t v___x_805_; 
v___x_804_ = l_Lean_Syntax_getKind(v___x_798_);
v___x_805_ = lean_name_eq(v___x_804_, v_kind_779_);
lean_dec(v___x_804_);
if (v___x_805_ == 0)
{
lean_inc_ref(v_children_790_);
lean_inc_ref(v_i_789_);
lean_del_object(v___x_802_);
lean_dec(v_val_800_);
lean_dec_ref_known(v_t_782_, 2);
goto v___jp_791_;
}
else
{
uint8_t v___x_806_; 
v___x_806_ = l_Lean_Syntax_instBEqRange_beq(v_val_800_, v_tgtRange_780_);
lean_dec(v_val_800_);
if (v___x_806_ == 0)
{
lean_inc_ref(v_children_790_);
lean_inc_ref(v_i_789_);
lean_del_object(v___x_802_);
lean_dec_ref_known(v_t_782_, 2);
goto v___jp_791_;
}
else
{
lean_object* v___x_807_; uint8_t v___x_808_; 
lean_inc_ref(v_f_783_);
lean_inc_ref(v_i_789_);
lean_inc(v_val_797_);
v___x_807_ = lean_apply_2(v_f_783_, v_val_797_, v_i_789_);
v___x_808_ = lean_unbox(v___x_807_);
if (v___x_808_ == 0)
{
lean_inc_ref(v_children_790_);
lean_inc_ref(v_i_789_);
lean_del_object(v___x_802_);
lean_dec_ref_known(v_t_782_, 2);
goto v___jp_791_;
}
else
{
lean_object* v___x_809_; lean_object* v___x_811_; 
lean_inc(v_val_797_);
lean_dec_ref_known(v_ctx_x3f_781_, 1);
lean_dec_ref(v_f_783_);
v___x_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_809_, 0, v_val_797_);
lean_ctor_set(v___x_809_, 1, v_t_782_);
if (v_isShared_803_ == 0)
{
lean_ctor_set(v___x_802_, 0, v___x_809_);
v___x_811_ = v___x_802_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_809_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
}
}
}
}
else
{
lean_inc_ref(v_children_790_);
lean_inc_ref(v_i_789_);
lean_dec(v___x_799_);
lean_dec(v___x_798_);
lean_dec_ref_known(v_t_782_, 2);
goto v___jp_791_;
}
}
else
{
lean_inc_ref(v_children_790_);
lean_inc_ref(v_i_789_);
lean_dec_ref_known(v_t_782_, 2);
goto v___jp_791_;
}
v___jp_791_:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_792_ = lean_box(0);
v___x_793_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__0));
v___x_794_ = l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(v_ctx_x3f_781_, v_i_789_, v_kind_779_, v_tgtRange_780_, v_f_783_, v_canonicalOnly_784_, v_children_790_, v___x_793_);
lean_dec_ref(v_children_790_);
lean_dec_ref(v_i_789_);
if (!lean_is_scalar(v___x_794_))
{
lean_object* v_val_795_; lean_object* v_fst_796_; 
v_val_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_val_795_);
lean_dec_ref_known(v___x_794_, 1);
v_fst_796_ = lean_ctor_get(v_val_795_, 0);
lean_inc(v_fst_796_);
lean_dec(v_val_795_);
if (!lean_is_scalar(v_fst_796_))
{
return v_fst_796_;
}
else
{
return v___x_792_;
}
}
else
{
return v___x_792_;
}
}
}
default: 
{
lean_object* v___x_814_; 
lean_dec_ref(v_f_783_);
lean_dec_ref(v_t_782_);
lean_dec(v_ctx_x3f_781_);
v___x_814_ = lean_box(0);
return v___x_814_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_ctx_x3f_824_, lean_object* v_i_825_, lean_object* v_kind_826_, lean_object* v_tgtRange_827_, lean_object* v_f_828_, uint8_t v_canonicalOnly_829_, lean_object* v_as_830_, size_t v_sz_831_, size_t v_i_832_, lean_object* v_b_833_){
_start:
{
uint8_t v___x_834_; 
v___x_834_ = lean_usize_dec_lt(v_i_832_, v_sz_831_);
if (v___x_834_ == 0)
{
lean_object* v___x_835_; 
lean_dec_ref(v_f_828_);
lean_dec(v_ctx_x3f_824_);
v___x_835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_835_, 0, v_b_833_);
return v___x_835_;
}
else
{
lean_object* v_snd_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_862_; 
v_snd_836_ = lean_ctor_get(v_b_833_, 1);
v_isSharedCheck_862_ = !lean_is_exclusive(v_b_833_);
if (v_isSharedCheck_862_ == 0)
{
lean_object* v_unused_863_; 
v_unused_863_ = lean_ctor_get(v_b_833_, 0);
lean_dec(v_unused_863_);
v___x_838_ = v_b_833_;
v_isShared_839_ = v_isSharedCheck_862_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_snd_836_);
lean_dec(v_b_833_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_862_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_840_; lean_object* v_a_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_840_ = lean_box(0);
v_a_841_ = lean_array_uget_borrowed(v_as_830_, v_i_832_);
lean_inc(v_ctx_x3f_824_);
v___x_842_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_824_, v_i_825_);
lean_inc_ref(v_f_828_);
lean_inc(v_a_841_);
v___x_843_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_826_, v_tgtRange_827_, v___x_842_, v_a_841_, v_f_828_, v_canonicalOnly_829_);
if (lean_obj_tag(v___x_843_) == 1)
{
lean_object* v___x_845_; 
lean_dec_ref(v_f_828_);
lean_dec(v_ctx_x3f_824_);
lean_inc_ref(v___x_843_);
if (v_isShared_839_ == 0)
{
lean_ctor_set(v___x_838_, 1, v___x_840_);
lean_ctor_set(v___x_838_, 0, v___x_843_);
v___x_845_ = v___x_838_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_843_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v___x_840_);
v___x_845_ = v_reuseFailAlloc_857_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_855_; 
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_855_ == 0)
{
lean_object* v_unused_856_; 
v_unused_856_ = lean_ctor_get(v___x_843_, 0);
lean_dec(v_unused_856_);
v___x_847_ = v___x_843_;
v_isShared_848_ = v_isSharedCheck_855_;
goto v_resetjp_846_;
}
else
{
lean_dec(v___x_843_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_855_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_850_; 
if (v_isShared_848_ == 0)
{
lean_ctor_set_tag(v___x_847_, 0);
lean_ctor_set(v___x_847_, 0, v___x_845_);
v___x_850_ = v___x_847_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_845_);
v___x_850_ = v_reuseFailAlloc_854_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
v___x_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_851_);
lean_ctor_set(v___x_852_, 1, v_snd_836_);
v___x_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
return v___x_853_;
}
}
}
}
else
{
lean_object* v___x_858_; size_t v___x_859_; size_t v___x_860_; 
lean_dec(v___x_843_);
lean_del_object(v___x_838_);
lean_dec(v_snd_836_);
v___x_858_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__1));
v___x_859_ = ((size_t)1ULL);
v___x_860_ = lean_usize_add(v_i_832_, v___x_859_);
v_i_832_ = v___x_860_;
v_b_833_ = v___x_858_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(lean_object* v_ctx_x3f_864_, lean_object* v_i_865_, lean_object* v_kind_866_, lean_object* v_tgtRange_867_, lean_object* v_f_868_, uint8_t v_canonicalOnly_869_, lean_object* v_as_870_, size_t v_sz_871_, size_t v_i_872_, lean_object* v_b_873_){
_start:
{
uint8_t v___x_874_; 
v___x_874_ = lean_usize_dec_lt(v_i_872_, v_sz_871_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; 
lean_dec_ref(v_f_868_);
lean_dec(v_ctx_x3f_864_);
v___x_875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_875_, 0, v_b_873_);
return v___x_875_;
}
else
{
lean_object* v_snd_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_902_; 
v_snd_876_ = lean_ctor_get(v_b_873_, 1);
v_isSharedCheck_902_ = !lean_is_exclusive(v_b_873_);
if (v_isSharedCheck_902_ == 0)
{
lean_object* v_unused_903_; 
v_unused_903_ = lean_ctor_get(v_b_873_, 0);
lean_dec(v_unused_903_);
v___x_878_ = v_b_873_;
v_isShared_879_ = v_isSharedCheck_902_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_snd_876_);
lean_dec(v_b_873_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_902_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v___x_880_; lean_object* v_a_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_880_ = lean_box(0);
v_a_881_ = lean_array_uget_borrowed(v_as_870_, v_i_872_);
lean_inc(v_ctx_x3f_864_);
v___x_882_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_864_, v_i_865_);
lean_inc_ref(v_f_868_);
lean_inc(v_a_881_);
v___x_883_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_866_, v_tgtRange_867_, v___x_882_, v_a_881_, v_f_868_, v_canonicalOnly_869_);
if (lean_obj_tag(v___x_883_) == 1)
{
lean_object* v___x_885_; 
lean_dec_ref(v_f_868_);
lean_dec(v_ctx_x3f_864_);
lean_inc_ref(v___x_883_);
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 1, v___x_880_);
lean_ctor_set(v___x_878_, 0, v___x_883_);
v___x_885_ = v___x_878_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v___x_883_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v___x_880_);
v___x_885_ = v_reuseFailAlloc_897_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_895_; 
v_isSharedCheck_895_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_895_ == 0)
{
lean_object* v_unused_896_; 
v_unused_896_ = lean_ctor_get(v___x_883_, 0);
lean_dec(v_unused_896_);
v___x_887_ = v___x_883_;
v_isShared_888_ = v_isSharedCheck_895_;
goto v_resetjp_886_;
}
else
{
lean_dec(v___x_883_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_895_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_890_; 
if (v_isShared_888_ == 0)
{
lean_ctor_set_tag(v___x_887_, 0);
lean_ctor_set(v___x_887_, 0, v___x_885_);
v___x_890_ = v___x_887_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v___x_885_);
v___x_890_ = v_reuseFailAlloc_894_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_891_);
lean_ctor_set(v___x_892_, 1, v_snd_876_);
v___x_893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_893_, 0, v___x_892_);
return v___x_893_;
}
}
}
}
else
{
lean_object* v___x_898_; size_t v___x_899_; size_t v___x_900_; lean_object* v___x_901_; 
lean_dec(v___x_883_);
lean_del_object(v___x_878_);
lean_dec(v_snd_876_);
v___x_898_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___closed__0));
v___x_899_ = ((size_t)1ULL);
v___x_900_ = lean_usize_add(v_i_872_, v___x_899_);
v___x_901_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(v_ctx_x3f_864_, v_i_865_, v_kind_866_, v_tgtRange_867_, v_f_868_, v_canonicalOnly_869_, v_as_870_, v_sz_871_, v___x_900_, v___x_898_);
return v___x_901_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(lean_object* v_init_904_, lean_object* v_ctx_x3f_905_, lean_object* v_i_906_, lean_object* v_kind_907_, lean_object* v_tgtRange_908_, lean_object* v_f_909_, uint8_t v_canonicalOnly_910_, lean_object* v_n_911_, lean_object* v_b_912_){
_start:
{
if (lean_ptr_tag(v_n_911_) == 0)
{
lean_object* v_cs_913_; lean_object* v___x_914_; lean_object* v___x_915_; size_t v_sz_916_; size_t v___x_917_; lean_object* v___x_918_; 
v_cs_913_ = lean_ctor_get(v_n_911_, 0);
v___x_914_ = lean_box(0);
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
lean_ctor_set(v___x_915_, 1, v_b_912_);
v_sz_916_ = lean_array_size(v_cs_913_);
v___x_917_ = ((size_t)0ULL);
v___x_918_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(v_init_904_, v_ctx_x3f_905_, v_i_906_, v_kind_907_, v_tgtRange_908_, v_f_909_, v_canonicalOnly_910_, v_cs_913_, v_sz_916_, v___x_917_, v___x_915_);
if (!lean_is_scalar(v___x_918_))
{
lean_object* v_val_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_929_; 
v_val_919_ = lean_ctor_get(v___x_918_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_929_ == 0)
{
v___x_921_ = v___x_918_;
v_isShared_922_ = v_isSharedCheck_929_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_val_919_);
lean_dec(v___x_918_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_929_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v_fst_923_; 
v_fst_923_ = lean_ctor_get(v_val_919_, 0);
if (!lean_is_scalar(v_fst_923_))
{
lean_inc_ref(v_fst_923_);
lean_del_object(v___x_921_);
lean_dec(v_val_919_);
return v_fst_923_;
}
else
{
lean_object* v_snd_924_; lean_object* v___x_925_; lean_object* v___x_927_; 
v_snd_924_ = lean_ctor_get(v_val_919_, 1);
lean_inc(v_snd_924_);
lean_dec(v_val_919_);
v___x_925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_925_, 0, v_snd_924_);
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 0, v___x_925_);
v___x_927_ = v___x_921_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_925_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
}
}
else
{
return v___x_914_;
}
}
else
{
lean_object* v_vs_930_; lean_object* v___x_931_; lean_object* v___x_932_; size_t v_sz_933_; size_t v___x_934_; lean_object* v___x_935_; 
v_vs_930_ = lean_ctor_get(v_n_911_, 0);
v___x_931_ = lean_box(0);
v___x_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
lean_ctor_set(v___x_932_, 1, v_b_912_);
v_sz_933_ = lean_array_size(v_vs_930_);
v___x_934_ = ((size_t)0ULL);
v___x_935_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(v_ctx_x3f_905_, v_i_906_, v_kind_907_, v_tgtRange_908_, v_f_909_, v_canonicalOnly_910_, v_vs_930_, v_sz_933_, v___x_934_, v___x_932_);
if (!lean_is_scalar(v___x_935_))
{
lean_object* v_val_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_946_; 
v_val_936_ = lean_ctor_get(v___x_935_, 0);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_935_);
if (v_isSharedCheck_946_ == 0)
{
v___x_938_ = v___x_935_;
v_isShared_939_ = v_isSharedCheck_946_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_val_936_);
lean_dec(v___x_935_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_946_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v_fst_940_; 
v_fst_940_ = lean_ctor_get(v_val_936_, 0);
if (!lean_is_scalar(v_fst_940_))
{
lean_inc_ref(v_fst_940_);
lean_del_object(v___x_938_);
lean_dec(v_val_936_);
return v_fst_940_;
}
else
{
lean_object* v_snd_941_; lean_object* v___x_942_; lean_object* v___x_944_; 
v_snd_941_ = lean_ctor_get(v_val_936_, 1);
lean_inc(v_snd_941_);
lean_dec(v_val_936_);
v___x_942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_942_, 0, v_snd_941_);
if (v_isShared_939_ == 0)
{
lean_ctor_set(v___x_938_, 0, v___x_942_);
v___x_944_ = v___x_938_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v___x_942_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
}
else
{
return v___x_931_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(lean_object* v_init_947_, lean_object* v_ctx_x3f_948_, lean_object* v_i_949_, lean_object* v_kind_950_, lean_object* v_tgtRange_951_, lean_object* v_f_952_, uint8_t v_canonicalOnly_953_, lean_object* v_as_954_, size_t v_sz_955_, size_t v_i_956_, lean_object* v_b_957_){
_start:
{
uint8_t v___x_958_; 
v___x_958_ = lean_usize_dec_lt(v_i_956_, v_sz_955_);
if (v___x_958_ == 0)
{
lean_object* v___x_959_; 
lean_dec_ref(v_f_952_);
lean_dec(v_ctx_x3f_948_);
v___x_959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_959_, 0, v_b_957_);
return v___x_959_;
}
else
{
lean_object* v_snd_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_987_; 
v_snd_960_ = lean_ctor_get(v_b_957_, 1);
v_isSharedCheck_987_ = !lean_is_exclusive(v_b_957_);
if (v_isSharedCheck_987_ == 0)
{
lean_object* v_unused_988_; 
v_unused_988_ = lean_ctor_get(v_b_957_, 0);
lean_dec(v_unused_988_);
v___x_962_ = v_b_957_;
v_isShared_963_ = v_isSharedCheck_987_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_snd_960_);
lean_dec(v_b_957_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_987_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v_a_964_; lean_object* v___x_965_; 
v_a_964_ = lean_array_uget_borrowed(v_as_954_, v_i_956_);
lean_inc(v_snd_960_);
lean_inc_ref(v_f_952_);
lean_inc(v_ctx_x3f_948_);
v___x_965_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_947_, v_ctx_x3f_948_, v_i_949_, v_kind_950_, v_tgtRange_951_, v_f_952_, v_canonicalOnly_953_, v_a_964_, v_snd_960_);
if (!lean_is_scalar(v___x_965_))
{
lean_object* v_val_967_; 
v_val_967_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_val_967_);
if (lean_obj_tag(v_val_967_) == 0)
{
lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_977_; 
lean_dec_ref(v_f_952_);
lean_dec(v_ctx_x3f_948_);
v_isSharedCheck_977_ = !lean_is_exclusive(v_val_967_);
if (v_isSharedCheck_977_ == 0)
{
lean_object* v_unused_978_; 
v_unused_978_ = lean_ctor_get(v_val_967_, 0);
lean_dec(v_unused_978_);
v___x_969_ = v_val_967_;
v_isShared_970_ = v_isSharedCheck_977_;
goto v_resetjp_968_;
}
else
{
lean_dec(v_val_967_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_977_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v___x_972_; 
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 0, v___x_965_);
v___x_972_ = v___x_962_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_976_, 1, v_snd_960_);
v___x_972_ = v_reuseFailAlloc_976_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
lean_object* v___x_974_; 
if (v_isShared_970_ == 0)
{
lean_ctor_set_tag(v___x_969_, 1);
lean_ctor_set(v___x_969_, 0, v___x_972_);
v___x_974_ = v___x_969_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v___x_972_);
v___x_974_ = v_reuseFailAlloc_975_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
return v___x_974_;
}
}
}
}
else
{
lean_object* v_a_979_; lean_object* v___x_980_; lean_object* v___x_982_; 
lean_dec_ref_known(v___x_965_, 1);
lean_dec(v_snd_960_);
v_a_979_ = lean_ctor_get(v_val_967_, 0);
lean_inc(v_a_979_);
lean_dec_ref_known(v_val_967_, 1);
v___x_980_ = lean_box(0);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 1, v_a_979_);
lean_ctor_set(v___x_962_, 0, v___x_980_);
v___x_982_ = v___x_962_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_980_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v_a_979_);
v___x_982_ = v_reuseFailAlloc_986_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
size_t v___x_983_; size_t v___x_984_; 
v___x_983_ = ((size_t)1ULL);
v___x_984_ = lean_usize_add(v_i_956_, v___x_983_);
v_i_956_ = v___x_984_;
v_b_957_ = v___x_982_;
goto _start;
}
}
}
else
{
lean_object* v___x_966_; 
lean_del_object(v___x_962_);
lean_dec(v_snd_960_);
lean_dec_ref(v_f_952_);
lean_dec(v_ctx_x3f_948_);
v___x_966_ = lean_box(0);
return v___x_966_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_init_989_, lean_object* v_ctx_x3f_990_, lean_object* v_i_991_, lean_object* v_kind_992_, lean_object* v_tgtRange_993_, lean_object* v_f_994_, lean_object* v_canonicalOnly_995_, lean_object* v_as_996_, lean_object* v_sz_997_, lean_object* v_i_998_, lean_object* v_b_999_){
_start:
{
uint8_t v_canonicalOnly_boxed_1000_; size_t v_sz_boxed_1001_; size_t v_i_boxed_1002_; lean_object* v_res_1003_; 
v_canonicalOnly_boxed_1000_ = lean_unbox(v_canonicalOnly_995_);
v_sz_boxed_1001_ = lean_unbox_usize(v_sz_997_);
lean_dec(v_sz_997_);
v_i_boxed_1002_ = lean_unbox_usize(v_i_998_);
lean_dec(v_i_998_);
v_res_1003_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(v_init_989_, v_ctx_x3f_990_, v_i_991_, v_kind_992_, v_tgtRange_993_, v_f_994_, v_canonicalOnly_boxed_1000_, v_as_996_, v_sz_boxed_1001_, v_i_boxed_1002_, v_b_999_);
lean_dec_ref(v_as_996_);
lean_dec_ref(v_tgtRange_993_);
lean_dec(v_kind_992_);
lean_dec_ref(v_i_991_);
lean_dec_ref(v_init_989_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0___boxed(lean_object* v_ctx_x3f_1004_, lean_object* v_i_1005_, lean_object* v_kind_1006_, lean_object* v_tgtRange_1007_, lean_object* v_f_1008_, lean_object* v_canonicalOnly_1009_, lean_object* v_t_1010_, lean_object* v_init_1011_){
_start:
{
uint8_t v_canonicalOnly_boxed_1012_; lean_object* v_res_1013_; 
v_canonicalOnly_boxed_1012_ = lean_unbox(v_canonicalOnly_1009_);
v_res_1013_ = l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(v_ctx_x3f_1004_, v_i_1005_, v_kind_1006_, v_tgtRange_1007_, v_f_1008_, v_canonicalOnly_boxed_1012_, v_t_1010_, v_init_1011_);
lean_dec_ref(v_t_1010_);
lean_dec_ref(v_tgtRange_1007_);
lean_dec(v_kind_1006_);
lean_dec_ref(v_i_1005_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___boxed(lean_object* v_ctx_x3f_1014_, lean_object* v_i_1015_, lean_object* v_kind_1016_, lean_object* v_tgtRange_1017_, lean_object* v_f_1018_, lean_object* v_canonicalOnly_1019_, lean_object* v_as_1020_, lean_object* v_sz_1021_, lean_object* v_i_1022_, lean_object* v_b_1023_){
_start:
{
uint8_t v_canonicalOnly_boxed_1024_; size_t v_sz_boxed_1025_; size_t v_i_boxed_1026_; lean_object* v_res_1027_; 
v_canonicalOnly_boxed_1024_ = lean_unbox(v_canonicalOnly_1019_);
v_sz_boxed_1025_ = lean_unbox_usize(v_sz_1021_);
lean_dec(v_sz_1021_);
v_i_boxed_1026_ = lean_unbox_usize(v_i_1022_);
lean_dec(v_i_1022_);
v_res_1027_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(v_ctx_x3f_1014_, v_i_1015_, v_kind_1016_, v_tgtRange_1017_, v_f_1018_, v_canonicalOnly_boxed_1024_, v_as_1020_, v_sz_boxed_1025_, v_i_boxed_1026_, v_b_1023_);
lean_dec_ref(v_as_1020_);
lean_dec_ref(v_tgtRange_1017_);
lean_dec(v_kind_1016_);
lean_dec_ref(v_i_1015_);
return v_res_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___boxed(lean_object* v_ctx_x3f_1028_, lean_object* v_i_1029_, lean_object* v_kind_1030_, lean_object* v_tgtRange_1031_, lean_object* v_f_1032_, lean_object* v_canonicalOnly_1033_, lean_object* v_as_1034_, lean_object* v_sz_1035_, lean_object* v_i_1036_, lean_object* v_b_1037_){
_start:
{
uint8_t v_canonicalOnly_boxed_1038_; size_t v_sz_boxed_1039_; size_t v_i_boxed_1040_; lean_object* v_res_1041_; 
v_canonicalOnly_boxed_1038_ = lean_unbox(v_canonicalOnly_1033_);
v_sz_boxed_1039_ = lean_unbox_usize(v_sz_1035_);
lean_dec(v_sz_1035_);
v_i_boxed_1040_ = lean_unbox_usize(v_i_1036_);
lean_dec(v_i_1036_);
v_res_1041_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(v_ctx_x3f_1028_, v_i_1029_, v_kind_1030_, v_tgtRange_1031_, v_f_1032_, v_canonicalOnly_boxed_1038_, v_as_1034_, v_sz_boxed_1039_, v_i_boxed_1040_, v_b_1037_);
lean_dec_ref(v_as_1034_);
lean_dec_ref(v_tgtRange_1031_);
lean_dec(v_kind_1030_);
lean_dec_ref(v_i_1029_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_ctx_x3f_1042_, lean_object* v_i_1043_, lean_object* v_kind_1044_, lean_object* v_tgtRange_1045_, lean_object* v_f_1046_, lean_object* v_canonicalOnly_1047_, lean_object* v_as_1048_, lean_object* v_sz_1049_, lean_object* v_i_1050_, lean_object* v_b_1051_){
_start:
{
uint8_t v_canonicalOnly_boxed_1052_; size_t v_sz_boxed_1053_; size_t v_i_boxed_1054_; lean_object* v_res_1055_; 
v_canonicalOnly_boxed_1052_ = lean_unbox(v_canonicalOnly_1047_);
v_sz_boxed_1053_ = lean_unbox_usize(v_sz_1049_);
lean_dec(v_sz_1049_);
v_i_boxed_1054_ = lean_unbox_usize(v_i_1050_);
lean_dec(v_i_1050_);
v_res_1055_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(v_ctx_x3f_1042_, v_i_1043_, v_kind_1044_, v_tgtRange_1045_, v_f_1046_, v_canonicalOnly_boxed_1052_, v_as_1048_, v_sz_boxed_1053_, v_i_boxed_1054_, v_b_1051_);
lean_dec_ref(v_as_1048_);
lean_dec_ref(v_tgtRange_1045_);
lean_dec(v_kind_1044_);
lean_dec_ref(v_i_1043_);
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_ctx_x3f_1056_, lean_object* v_i_1057_, lean_object* v_kind_1058_, lean_object* v_tgtRange_1059_, lean_object* v_f_1060_, lean_object* v_canonicalOnly_1061_, lean_object* v_as_1062_, lean_object* v_sz_1063_, lean_object* v_i_1064_, lean_object* v_b_1065_){
_start:
{
uint8_t v_canonicalOnly_boxed_1066_; size_t v_sz_boxed_1067_; size_t v_i_boxed_1068_; lean_object* v_res_1069_; 
v_canonicalOnly_boxed_1066_ = lean_unbox(v_canonicalOnly_1061_);
v_sz_boxed_1067_ = lean_unbox_usize(v_sz_1063_);
lean_dec(v_sz_1063_);
v_i_boxed_1068_ = lean_unbox_usize(v_i_1064_);
lean_dec(v_i_1064_);
v_res_1069_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(v_ctx_x3f_1056_, v_i_1057_, v_kind_1058_, v_tgtRange_1059_, v_f_1060_, v_canonicalOnly_boxed_1066_, v_as_1062_, v_sz_boxed_1067_, v_i_boxed_1068_, v_b_1065_);
lean_dec_ref(v_as_1062_);
lean_dec_ref(v_tgtRange_1059_);
lean_dec(v_kind_1058_);
lean_dec_ref(v_i_1057_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0___boxed(lean_object* v_init_1070_, lean_object* v_ctx_x3f_1071_, lean_object* v_i_1072_, lean_object* v_kind_1073_, lean_object* v_tgtRange_1074_, lean_object* v_f_1075_, lean_object* v_canonicalOnly_1076_, lean_object* v_n_1077_, lean_object* v_b_1078_){
_start:
{
uint8_t v_canonicalOnly_boxed_1079_; lean_object* v_res_1080_; 
v_canonicalOnly_boxed_1079_ = lean_unbox(v_canonicalOnly_1076_);
v_res_1080_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_1070_, v_ctx_x3f_1071_, v_i_1072_, v_kind_1073_, v_tgtRange_1074_, v_f_1075_, v_canonicalOnly_boxed_1079_, v_n_1077_, v_b_1078_);
lean_dec_ref(v_n_1077_);
lean_dec_ref(v_tgtRange_1074_);
lean_dec(v_kind_1073_);
lean_dec_ref(v_i_1072_);
lean_dec_ref(v_init_1070_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findInfoTree_x3f___boxed(lean_object* v_kind_1081_, lean_object* v_tgtRange_1082_, lean_object* v_ctx_x3f_1083_, lean_object* v_t_1084_, lean_object* v_f_1085_, lean_object* v_canonicalOnly_1086_){
_start:
{
uint8_t v_canonicalOnly_boxed_1087_; lean_object* v_res_1088_; 
v_canonicalOnly_boxed_1087_ = lean_unbox(v_canonicalOnly_1086_);
v_res_1088_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_1081_, v_tgtRange_1082_, v_ctx_x3f_1083_, v_t_1084_, v_f_1085_, v_canonicalOnly_boxed_1087_);
lean_dec_ref(v_tgtRange_1082_);
lean_dec(v_kind_1081_);
return v_res_1088_;
}
}
static lean_object* _init_l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = l_Lean_Server_instInhabitedRequestError_default;
v___x_1090_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_1090_, 0, lean_box(0));
lean_closure_set(v___x_1090_, 1, lean_box(0));
lean_closure_set(v___x_1090_, 2, v___x_1089_);
return v___x_1090_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(lean_object* v_msg_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v___x_1094_; lean_object* v___f_1095_; lean_object* v___x_3006__overap_1096_; lean_object* v___x_1097_; 
v___x_1094_ = lean_obj_once(&l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0, &l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0_once, _init_l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0);
v___f_1095_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1095_, 0, v___x_1094_);
v___x_3006__overap_1096_ = lean_panic_fn_borrowed(v___f_1095_, v_msg_1091_);
lean_dec_ref(v___f_1095_);
lean_inc_ref(v___y_1092_);
v___x_1097_ = lean_apply_2(v___x_3006__overap_1096_, v___y_1092_, lean_box(0));
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___boxed(lean_object* v_msg_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_res_1101_; 
v_res_1101_ = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v_msg_1098_, v___y_1099_);
lean_dec_ref(v___y_1099_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0(lean_object* v___x_1102_, lean_object* v___x_1103_, lean_object* v_ctx_1104_, lean_object* v_node_1105_, lean_object* v_result_1106_){
_start:
{
if (lean_ptr_tag(v_node_1105_) == 1)
{
lean_object* v_i_1107_; 
v_i_1107_ = lean_ctor_get(v_node_1105_, 0);
if (lean_ptr_tag(v_i_1107_) == 3)
{
lean_object* v_i_1108_; lean_object* v_stx_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1124_; 
v_i_1108_ = lean_ctor_get(v_i_1107_, 0);
lean_inc_ref(v_i_1108_);
v_stx_1109_ = lean_ctor_get(v_i_1108_, 1);
v_isSharedCheck_1124_ = !lean_is_exclusive(v_i_1108_);
if (v_isSharedCheck_1124_ == 0)
{
lean_object* v_unused_1125_; 
v_unused_1125_ = lean_ctor_get(v_i_1108_, 0);
lean_dec(v_unused_1125_);
v___x_1111_ = v_i_1108_;
v_isShared_1112_ = v_isSharedCheck_1124_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_stx_1109_);
lean_dec(v_i_1108_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1124_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
uint8_t v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = 1;
v___x_1114_ = l_Lean_Syntax_getPos_x3f(v_stx_1109_, v___x_1113_);
if (lean_obj_tag(v___x_1114_) == 1)
{
lean_object* v_val_1115_; lean_object* v___x_1116_; 
v_val_1115_ = lean_ctor_get(v___x_1114_, 0);
lean_inc(v_val_1115_);
lean_dec_ref_known(v___x_1114_, 1);
v___x_1116_ = l_Lean_Syntax_getTailPos_x3f(v_stx_1109_, v___x_1113_);
lean_dec(v_stx_1109_);
if (lean_obj_tag(v___x_1116_) == 1)
{
lean_object* v_val_1117_; uint8_t v___x_1118_; 
v_val_1117_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_val_1117_);
lean_dec_ref_known(v___x_1116_, 1);
v___x_1118_ = lean_nat_dec_le(v_val_1115_, v___x_1102_);
lean_dec(v_val_1115_);
if (v___x_1118_ == 0)
{
lean_dec(v_val_1117_);
lean_del_object(v___x_1111_);
lean_dec_ref_known(v_node_1105_, 2);
lean_dec_ref(v_ctx_1104_);
return v_result_1106_;
}
else
{
uint8_t v___x_1119_; 
v___x_1119_ = lean_nat_dec_le(v___x_1103_, v_val_1117_);
lean_dec(v_val_1117_);
if (v___x_1119_ == 0)
{
lean_del_object(v___x_1111_);
lean_dec_ref_known(v_node_1105_, 2);
lean_dec_ref(v_ctx_1104_);
return v_result_1106_;
}
else
{
lean_object* v___x_1121_; 
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 1, v_node_1105_);
lean_ctor_set(v___x_1111_, 0, v_ctx_1104_);
v___x_1121_ = v___x_1111_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v_ctx_1104_);
lean_ctor_set(v_reuseFailAlloc_1123_, 1, v_node_1105_);
v___x_1121_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
lean_object* v___x_1122_; 
v___x_1122_ = lean_array_push(v_result_1106_, v___x_1121_);
return v___x_1122_;
}
}
}
}
else
{
lean_dec(v___x_1116_);
lean_dec(v_val_1115_);
lean_del_object(v___x_1111_);
lean_dec_ref_known(v_node_1105_, 2);
lean_dec_ref(v_ctx_1104_);
return v_result_1106_;
}
}
else
{
lean_dec(v___x_1114_);
lean_del_object(v___x_1111_);
lean_dec(v_stx_1109_);
lean_dec_ref_known(v_node_1105_, 2);
lean_dec_ref(v_ctx_1104_);
return v_result_1106_;
}
}
}
else
{
lean_dec_ref_known(v_node_1105_, 2);
lean_dec_ref(v_ctx_1104_);
return v_result_1106_;
}
}
else
{
lean_dec_ref(v_node_1105_);
lean_dec_ref(v_ctx_1104_);
return v_result_1106_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0___boxed(lean_object* v___x_1126_, lean_object* v___x_1127_, lean_object* v_ctx_1128_, lean_object* v_node_1129_, lean_object* v_result_1130_){
_start:
{
lean_object* v_res_1131_; 
v_res_1131_ = l_Lean_CodeAction_cmdCodeActionProvider___lam__0(v___x_1126_, v___x_1127_, v_ctx_1128_, v_node_1129_, v_result_1130_);
lean_dec(v___x_1127_);
lean_dec(v___x_1126_);
return v_res_1131_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(lean_object* v_params_1132_, lean_object* v_snap_1133_, lean_object* v_fst_1134_, lean_object* v_snd_1135_, lean_object* v_as_1136_, size_t v_sz_1137_, size_t v_i_1138_, lean_object* v_b_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v_snd_1143_; uint8_t v___x_1147_; 
v___x_1147_ = lean_usize_dec_lt(v_i_1138_, v_sz_1137_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; 
lean_dec_ref(v_snd_1135_);
lean_dec_ref(v_fst_1134_);
lean_dec_ref(v_snap_1133_);
lean_dec_ref(v_params_1132_);
v___x_1148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1148_, 0, v_b_1139_);
return v___x_1148_;
}
else
{
lean_object* v___x_3398__overap_1149_; lean_object* v___x_1150_; 
v___x_3398__overap_1149_ = lean_array_uget_borrowed(v_as_1136_, v_i_1138_);
lean_inc(v___x_3398__overap_1149_);
lean_inc_ref(v___y_1140_);
lean_inc_ref(v_snd_1135_);
lean_inc_ref(v_fst_1134_);
lean_inc_ref(v_snap_1133_);
lean_inc_ref(v_params_1132_);
v___x_1150_ = lean_apply_6(v___x_3398__overap_1149_, v_params_1132_, v_snap_1133_, v_fst_1134_, v_snd_1135_, v___y_1140_, lean_box(0));
if (lean_ptr_tag(v___x_1150_) == 0)
{
lean_object* v_a_1151_; lean_object* v___x_1152_; 
v_a_1151_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_a_1151_);
lean_dec_ref_known(v___x_1150_, 1);
v___x_1152_ = l_Array_append___redArg(v_b_1139_, v_a_1151_);
lean_dec(v_a_1151_);
v_snd_1143_ = v___x_1152_;
goto v___jp_1142_;
}
else
{
lean_dec_ref_known(v___x_1150_, 1);
v_snd_1143_ = v_b_1139_;
goto v___jp_1142_;
}
}
v___jp_1142_:
{
size_t v___x_1144_; size_t v___x_1145_; 
v___x_1144_ = ((size_t)1ULL);
v___x_1145_ = lean_usize_add(v_i_1138_, v___x_1144_);
v_i_1138_ = v___x_1145_;
v_b_1139_ = v_snd_1143_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1___boxed(lean_object* v_params_1153_, lean_object* v_snap_1154_, lean_object* v_fst_1155_, lean_object* v_snd_1156_, lean_object* v_as_1157_, lean_object* v_sz_1158_, lean_object* v_i_1159_, lean_object* v_b_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
size_t v_sz_boxed_1163_; size_t v_i_boxed_1164_; lean_object* v_res_1165_; 
v_sz_boxed_1163_ = lean_unbox_usize(v_sz_1158_);
lean_dec(v_sz_1158_);
v_i_boxed_1164_ = lean_unbox_usize(v_i_1159_);
lean_dec(v_i_1159_);
v_res_1165_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1153_, v_snap_1154_, v_fst_1155_, v_snd_1156_, v_as_1157_, v_sz_boxed_1163_, v_i_boxed_1164_, v_b_1160_, v___y_1161_);
lean_dec_ref(v___y_1161_);
lean_dec_ref(v_as_1157_);
return v_res_1165_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; 
v___x_1169_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2));
v___x_1170_ = lean_unsigned_to_nat(48u);
v___x_1171_ = lean_unsigned_to_nat(185u);
v___x_1172_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1));
v___x_1173_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0));
v___x_1174_ = l_mkPanicMessageWithDecl(v___x_1173_, v___x_1172_, v___x_1171_, v___x_1170_, v___x_1169_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(lean_object* v___x_1175_, lean_object* v_params_1176_, lean_object* v_snap_1177_, lean_object* v_as_1178_, size_t v_sz_1179_, size_t v_i_1180_, lean_object* v_b_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v_a_1185_; lean_object* v___y_1190_; uint8_t v___x_1201_; 
v___x_1201_ = lean_usize_dec_lt(v_i_1180_, v_sz_1179_);
if (v___x_1201_ == 0)
{
lean_object* v___x_1202_; 
lean_dec_ref(v_snap_1177_);
lean_dec_ref(v_params_1176_);
v___x_1202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1202_, 0, v_b_1181_);
return v___x_1202_;
}
else
{
lean_object* v_a_1203_; lean_object* v_snd_1204_; 
v_a_1203_ = lean_array_uget_borrowed(v_as_1178_, v_i_1180_);
v_snd_1204_ = lean_ctor_get(v_a_1203_, 1);
if (lean_obj_tag(v_snd_1204_) == 1)
{
lean_object* v_i_1205_; 
v_i_1205_ = lean_ctor_get(v_snd_1204_, 0);
if (lean_ptr_tag(v_i_1205_) == 3)
{
lean_object* v_fst_1206_; lean_object* v_i_1207_; lean_object* v_onAnyCmd_1208_; lean_object* v_onCmd_1209_; lean_object* v_out_1211_; lean_object* v___y_1212_; lean_object* v_stx_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v_fst_1206_ = lean_ctor_get(v_a_1203_, 0);
v_i_1207_ = lean_ctor_get(v_i_1205_, 0);
v_onAnyCmd_1208_ = lean_ctor_get(v___x_1175_, 0);
v_onCmd_1209_ = lean_ctor_get(v___x_1175_, 1);
v_stx_1217_ = lean_ctor_get(v_i_1207_, 1);
lean_inc(v_stx_1217_);
v___x_1218_ = l_Lean_Syntax_getKind(v_stx_1217_);
v___x_1219_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_onCmd_1209_, v___x_1218_);
lean_dec(v___x_1218_);
if (lean_obj_tag(v___x_1219_) == 1)
{
lean_object* v_val_1220_; size_t v_sz_1221_; size_t v___x_1222_; lean_object* v___x_1223_; 
v_val_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_val_1220_);
lean_dec_ref_known(v___x_1219_, 1);
v_sz_1221_ = lean_array_size(v_val_1220_);
v___x_1222_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1204_);
lean_inc(v_fst_1206_);
lean_inc_ref(v_snap_1177_);
lean_inc_ref(v_params_1176_);
v___x_1223_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1176_, v_snap_1177_, v_fst_1206_, v_snd_1204_, v_val_1220_, v_sz_1221_, v___x_1222_, v_b_1181_, v___y_1182_);
lean_dec(v_val_1220_);
if (lean_ptr_tag(v___x_1223_) == 0)
{
lean_object* v_a_1224_; 
v_a_1224_ = lean_ctor_get(v___x_1223_, 0);
lean_inc(v_a_1224_);
lean_dec_ref_known(v___x_1223_, 1);
v_out_1211_ = v_a_1224_;
v___y_1212_ = v___y_1182_;
goto v___jp_1210_;
}
else
{
lean_dec_ref(v_snap_1177_);
lean_dec_ref(v_params_1176_);
return v___x_1223_;
}
}
else
{
lean_dec(v___x_1219_);
v_out_1211_ = v_b_1181_;
v___y_1212_ = v___y_1182_;
goto v___jp_1210_;
}
v___jp_1210_:
{
size_t v_sz_1213_; size_t v___x_1214_; lean_object* v___x_1215_; 
v_sz_1213_ = lean_array_size(v_onAnyCmd_1208_);
v___x_1214_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1204_);
lean_inc(v_fst_1206_);
lean_inc_ref(v_snap_1177_);
lean_inc_ref(v_params_1176_);
v___x_1215_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1176_, v_snap_1177_, v_fst_1206_, v_snd_1204_, v_onAnyCmd_1208_, v_sz_1213_, v___x_1214_, v_out_1211_, v___y_1212_);
if (lean_ptr_tag(v___x_1215_) == 0)
{
lean_object* v_a_1216_; 
v_a_1216_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_a_1216_);
lean_dec_ref_known(v___x_1215_, 1);
v_a_1185_ = v_a_1216_;
goto v___jp_1184_;
}
else
{
lean_dec_ref(v_snap_1177_);
lean_dec_ref(v_params_1176_);
return v___x_1215_;
}
}
}
else
{
v___y_1190_ = v___y_1182_;
goto v___jp_1189_;
}
}
else
{
v___y_1190_ = v___y_1182_;
goto v___jp_1189_;
}
}
v___jp_1184_:
{
size_t v___x_1186_; size_t v___x_1187_; 
v___x_1186_ = ((size_t)1ULL);
v___x_1187_ = lean_usize_add(v_i_1180_, v___x_1186_);
v_i_1180_ = v___x_1187_;
v_b_1181_ = v_a_1185_;
goto _start;
}
v___jp_1189_:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3);
v___x_1192_ = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v___x_1191_, v___y_1190_);
if (lean_ptr_tag(v___x_1192_) == 0)
{
lean_dec_ref_known(v___x_1192_, 1);
v_a_1185_ = v_b_1181_;
goto v___jp_1184_;
}
else
{
lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
lean_dec_ref(v_b_1181_);
lean_dec_ref(v_snap_1177_);
lean_dec_ref(v_params_1176_);
v_a_1193_ = lean_ctor_get(v___x_1192_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1192_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1195_ = v___x_1192_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_dec(v___x_1192_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1193_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___boxed(lean_object* v___x_1225_, lean_object* v_params_1226_, lean_object* v_snap_1227_, lean_object* v_as_1228_, lean_object* v_sz_1229_, lean_object* v_i_1230_, lean_object* v_b_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
size_t v_sz_boxed_1234_; size_t v_i_boxed_1235_; lean_object* v_res_1236_; 
v_sz_boxed_1234_ = lean_unbox_usize(v_sz_1229_);
lean_dec(v_sz_1229_);
v_i_boxed_1235_ = lean_unbox_usize(v_i_1230_);
lean_dec(v_i_1230_);
v_res_1236_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(v___x_1225_, v_params_1226_, v_snap_1227_, v_as_1228_, v_sz_boxed_1234_, v_i_boxed_1235_, v_b_1231_, v___y_1232_);
lean_dec_ref(v___y_1232_);
lean_dec_ref(v_as_1228_);
lean_dec_ref(v___x_1225_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(lean_object* v_params_1237_, lean_object* v_snap_1238_, lean_object* v___x_1239_, lean_object* v_as_1240_, size_t v_sz_1241_, size_t v_i_1242_, lean_object* v_b_1243_, lean_object* v___y_1244_){
_start:
{
lean_object* v_a_1247_; lean_object* v___y_1252_; uint8_t v___x_1263_; 
v___x_1263_ = lean_usize_dec_lt(v_i_1242_, v_sz_1241_);
if (v___x_1263_ == 0)
{
lean_object* v___x_1264_; 
lean_dec_ref(v_snap_1238_);
lean_dec_ref(v_params_1237_);
v___x_1264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1264_, 0, v_b_1243_);
return v___x_1264_;
}
else
{
lean_object* v_a_1265_; lean_object* v_snd_1266_; 
v_a_1265_ = lean_array_uget_borrowed(v_as_1240_, v_i_1242_);
v_snd_1266_ = lean_ctor_get(v_a_1265_, 1);
if (lean_obj_tag(v_snd_1266_) == 1)
{
lean_object* v_i_1267_; 
v_i_1267_ = lean_ctor_get(v_snd_1266_, 0);
if (lean_ptr_tag(v_i_1267_) == 3)
{
lean_object* v_fst_1268_; lean_object* v_i_1269_; lean_object* v_onAnyCmd_1270_; lean_object* v_onCmd_1271_; lean_object* v_out_1273_; lean_object* v___y_1274_; lean_object* v_stx_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v_fst_1268_ = lean_ctor_get(v_a_1265_, 0);
v_i_1269_ = lean_ctor_get(v_i_1267_, 0);
v_onAnyCmd_1270_ = lean_ctor_get(v___x_1239_, 0);
v_onCmd_1271_ = lean_ctor_get(v___x_1239_, 1);
v_stx_1279_ = lean_ctor_get(v_i_1269_, 1);
lean_inc(v_stx_1279_);
v___x_1280_ = l_Lean_Syntax_getKind(v_stx_1279_);
v___x_1281_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_onCmd_1271_, v___x_1280_);
lean_dec(v___x_1280_);
if (lean_obj_tag(v___x_1281_) == 1)
{
lean_object* v_val_1282_; size_t v_sz_1283_; size_t v___x_1284_; lean_object* v___x_1285_; 
v_val_1282_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_val_1282_);
lean_dec_ref_known(v___x_1281_, 1);
v_sz_1283_ = lean_array_size(v_val_1282_);
v___x_1284_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1266_);
lean_inc(v_fst_1268_);
lean_inc_ref(v_snap_1238_);
lean_inc_ref(v_params_1237_);
v___x_1285_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1237_, v_snap_1238_, v_fst_1268_, v_snd_1266_, v_val_1282_, v_sz_1283_, v___x_1284_, v_b_1243_, v___y_1244_);
lean_dec(v_val_1282_);
if (lean_ptr_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_a_1286_);
lean_dec_ref_known(v___x_1285_, 1);
v_out_1273_ = v_a_1286_;
v___y_1274_ = v___y_1244_;
goto v___jp_1272_;
}
else
{
lean_dec_ref(v_snap_1238_);
lean_dec_ref(v_params_1237_);
return v___x_1285_;
}
}
else
{
lean_dec(v___x_1281_);
v_out_1273_ = v_b_1243_;
v___y_1274_ = v___y_1244_;
goto v___jp_1272_;
}
v___jp_1272_:
{
size_t v_sz_1275_; size_t v___x_1276_; lean_object* v___x_1277_; 
v_sz_1275_ = lean_array_size(v_onAnyCmd_1270_);
v___x_1276_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1266_);
lean_inc(v_fst_1268_);
lean_inc_ref(v_snap_1238_);
lean_inc_ref(v_params_1237_);
v___x_1277_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1237_, v_snap_1238_, v_fst_1268_, v_snd_1266_, v_onAnyCmd_1270_, v_sz_1275_, v___x_1276_, v_out_1273_, v___y_1274_);
if (lean_ptr_tag(v___x_1277_) == 0)
{
lean_object* v_a_1278_; 
v_a_1278_ = lean_ctor_get(v___x_1277_, 0);
lean_inc(v_a_1278_);
lean_dec_ref_known(v___x_1277_, 1);
v_a_1247_ = v_a_1278_;
goto v___jp_1246_;
}
else
{
lean_dec_ref(v_snap_1238_);
lean_dec_ref(v_params_1237_);
return v___x_1277_;
}
}
}
else
{
v___y_1252_ = v___y_1244_;
goto v___jp_1251_;
}
}
else
{
v___y_1252_ = v___y_1244_;
goto v___jp_1251_;
}
}
v___jp_1246_:
{
size_t v___x_1248_; size_t v___x_1249_; lean_object* v___x_1250_; 
v___x_1248_ = ((size_t)1ULL);
v___x_1249_ = lean_usize_add(v_i_1242_, v___x_1248_);
v___x_1250_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(v___x_1239_, v_params_1237_, v_snap_1238_, v_as_1240_, v_sz_1241_, v___x_1249_, v_a_1247_, v___y_1244_);
return v___x_1250_;
}
v___jp_1251_:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1253_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3);
v___x_1254_ = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v___x_1253_, v___y_1252_);
if (lean_ptr_tag(v___x_1254_) == 0)
{
lean_dec_ref_known(v___x_1254_, 1);
v_a_1247_ = v_b_1243_;
goto v___jp_1246_;
}
else
{
lean_object* v_a_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1262_; 
lean_dec_ref(v_b_1243_);
lean_dec_ref(v_snap_1238_);
lean_dec_ref(v_params_1237_);
v_a_1255_ = lean_ctor_get(v___x_1254_, 0);
v_isSharedCheck_1262_ = !lean_is_exclusive(v___x_1254_);
if (v_isSharedCheck_1262_ == 0)
{
v___x_1257_ = v___x_1254_;
v_isShared_1258_ = v_isSharedCheck_1262_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_a_1255_);
lean_dec(v___x_1254_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1262_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v___x_1260_; 
if (v_isShared_1258_ == 0)
{
v___x_1260_ = v___x_1257_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v_a_1255_);
v___x_1260_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
return v___x_1260_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2___boxed(lean_object* v_params_1287_, lean_object* v_snap_1288_, lean_object* v___x_1289_, lean_object* v_as_1290_, lean_object* v_sz_1291_, lean_object* v_i_1292_, lean_object* v_b_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_){
_start:
{
size_t v_sz_boxed_1296_; size_t v_i_boxed_1297_; lean_object* v_res_1298_; 
v_sz_boxed_1296_ = lean_unbox_usize(v_sz_1291_);
lean_dec(v_sz_1291_);
v_i_boxed_1297_ = lean_unbox_usize(v_i_1292_);
lean_dec(v_i_1292_);
v_res_1298_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(v_params_1287_, v_snap_1288_, v___x_1289_, v_as_1290_, v_sz_boxed_1296_, v_i_boxed_1297_, v_b_1293_, v___y_1294_);
lean_dec_ref(v___y_1294_);
lean_dec_ref(v_as_1290_);
lean_dec_ref(v___x_1289_);
return v_res_1298_;
}
}
static lean_object* _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__0(void){
_start:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1299_ = l_Lean_CodeAction_instInhabitedCommandCodeActions_default;
v___x_1300_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__0, &l_Lean_CodeAction_holeCodeActionProvider___closed__0_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__0);
v___x_1301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
lean_ctor_set(v___x_1301_, 1, v___x_1299_);
return v___x_1301_;
}
}
static lean_object* _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__1(void){
_start:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1302_ = lean_obj_once(&l_Lean_CodeAction_cmdCodeActionProvider___closed__0, &l_Lean_CodeAction_cmdCodeActionProvider___closed__0_once, _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__0);
v___x_1303_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1302_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider(lean_object* v_params_1306_, lean_object* v_snap_1307_, lean_object* v_a_1308_){
_start:
{
lean_object* v___x_1310_; lean_object* v_a_1311_; lean_object* v_toEditableDocumentCore_1312_; lean_object* v_meta_1313_; lean_object* v_range_1314_; lean_object* v_text_1315_; lean_object* v_start_1316_; lean_object* v_end_1317_; lean_object* v___x_1318_; lean_object* v_toEnvExtension_1319_; lean_object* v_asyncMode_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v_state_1326_; lean_object* v_snd_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___f_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; size_t v_sz_1334_; size_t v___x_1335_; lean_object* v___x_1336_; 
v___x_1310_ = l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(v_a_1308_);
v_a_1311_ = lean_ctor_get(v___x_1310_, 0);
lean_inc(v_a_1311_);
lean_dec_ref(v___x_1310_);
v_toEditableDocumentCore_1312_ = lean_ctor_get(v_a_1311_, 0);
lean_inc_ref(v_toEditableDocumentCore_1312_);
lean_dec(v_a_1311_);
v_meta_1313_ = lean_ctor_get(v_toEditableDocumentCore_1312_, 0);
lean_inc_ref(v_meta_1313_);
lean_dec_ref(v_toEditableDocumentCore_1312_);
v_range_1314_ = lean_ctor_get(v_params_1306_, 3);
v_text_1315_ = lean_ctor_get(v_meta_1313_, 3);
lean_inc_ref(v_text_1315_);
lean_dec_ref(v_meta_1313_);
v_start_1316_ = lean_ctor_get(v_range_1314_, 0);
v_end_1317_ = lean_ctor_get(v_range_1314_, 1);
v___x_1318_ = l_Lean_CodeAction_cmdCodeActionExt;
v_toEnvExtension_1319_ = lean_ctor_get(v___x_1318_, 0);
v_asyncMode_1320_ = lean_ctor_get(v_toEnvExtension_1319_, 2);
v___x_1321_ = l_Lean_Server_Snapshots_Snapshot_env(v_snap_1307_);
v___x_1322_ = lean_box(0);
v___x_1323_ = 0;
v___x_1324_ = lean_obj_once(&l_Lean_CodeAction_cmdCodeActionProvider___closed__1, &l_Lean_CodeAction_cmdCodeActionProvider___closed__1_once, _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__1);
v___x_1325_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1324_, v_toEnvExtension_1319_, v___x_1321_, v_asyncMode_1320_, v___x_1322_, v___x_1323_);
lean_dec_ref(v___x_1321_);
v_state_1326_ = lean_ctor_get(v___x_1325_, 1);
lean_inc(v_state_1326_);
lean_dec(v___x_1325_);
v_snd_1327_ = lean_ctor_get(v_state_1326_, 1);
lean_inc(v_snd_1327_);
lean_dec(v_state_1326_);
lean_inc_ref(v_start_1316_);
v___x_1328_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1315_, v_start_1316_);
lean_inc_ref(v_end_1317_);
v___x_1329_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1315_, v_end_1317_);
lean_dec_ref(v_text_1315_);
v___f_1330_ = lean_alloc_closure((void*)(l_Lean_CodeAction_cmdCodeActionProvider___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1330_, 0, v___x_1329_);
lean_closure_set(v___f_1330_, 1, v___x_1328_);
v___x_1331_ = ((lean_object*)(l_Lean_CodeAction_cmdCodeActionProvider___closed__2));
lean_inc_ref(v_snap_1307_);
v___x_1332_ = l_Lean_Server_Snapshots_Snapshot_infoTree(v_snap_1307_);
v___x_1333_ = l_Lean_Elab_InfoTree_foldInfoTree___redArg(v___x_1331_, v___f_1330_, v___x_1332_);
v_sz_1334_ = lean_array_size(v___x_1333_);
v___x_1335_ = ((size_t)0ULL);
v___x_1336_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(v_params_1306_, v_snap_1307_, v_snd_1327_, v___x_1333_, v_sz_1334_, v___x_1335_, v___x_1331_, v_a_1308_);
lean_dec(v___x_1333_);
lean_dec(v_snd_1327_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___boxed(lean_object* v_params_1337_, lean_object* v_snap_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_){
_start:
{
lean_object* v_res_1341_; 
v_res_1341_ = l_Lean_CodeAction_cmdCodeActionProvider(v_params_1337_, v_snap_1338_, v_a_1339_);
lean_dec_ref(v_a_1339_);
return v_res_1341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1(){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1348_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1));
v___x_1349_ = lean_alloc_closure((void*)(l_Lean_CodeAction_cmdCodeActionProvider___boxed), 4, 0);
v___x_1350_ = l_Lean_Server_addBuiltinCodeActionProvider(v___x_1348_, v___x_1349_);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___boxed(lean_object* v_a_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1();
return v_res_1352_;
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
res = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_holeCodeActionProvider___regBuiltin_Lean_CodeAction_holeCodeActionProvider__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1();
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
