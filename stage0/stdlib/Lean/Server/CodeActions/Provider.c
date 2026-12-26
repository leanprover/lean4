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
if (lean_obj_tag(v_x_9_) == 0)
{
uint8_t v___x_10_; 
v___x_10_ = 0;
return v___x_10_;
}
else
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
if (lean_obj_tag(v_info_52_) == 1)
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
lean_object* v___x_1590__overap_91_; lean_object* v___x_92_; 
v___x_1590__overap_91_ = lean_array_uget_borrowed(v_as_84_, v_i_85_);
lean_inc(v___x_1590__overap_91_);
lean_inc_ref(v___y_88_);
lean_inc_ref(v_snd_83_);
lean_inc_ref(v_fst_82_);
lean_inc_ref(v_snap_81_);
lean_inc_ref(v_params_80_);
v___x_92_ = lean_apply_6(v___x_1590__overap_91_, v_params_80_, v_snap_81_, v_fst_82_, v_snd_83_, v___y_88_, lean_box(0));
if (lean_obj_tag(v___x_92_) == 0)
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
if (lean_obj_tag(v_t_193_) == 0)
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
if (lean_obj_tag(v___x_234_) == 0)
{
lean_object* v___x_235_; 
lean_dec(v_prev_x3f_232_);
v___x_235_ = lean_box(0);
return v___x_235_;
}
else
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
if (lean_obj_tag(v_prev_x3f_232_) == 0)
{
lean_inc(v_val_236_);
v___y_241_ = v_val_236_;
goto v___jp_240_;
}
else
{
lean_object* v_val_266_; 
v_val_266_ = lean_ctor_get(v_prev_x3f_232_, 0);
lean_inc(v_val_266_);
lean_dec_ref_known(v_prev_x3f_232_, 1);
v___y_241_ = v_val_266_;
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
if (lean_obj_tag(v_r_u2082_273_) == 1)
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
lean_object* v_val_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_321_; 
v_val_301_ = lean_ctor_get(v___x_300_, 0);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_300_);
if (v_isSharedCheck_321_ == 0)
{
v___x_303_ = v___x_300_;
v_isShared_304_ = v_isSharedCheck_321_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_val_301_);
lean_dec(v___x_300_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_321_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v_stop_305_; lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v_stop_305_ = lean_ctor_get(v_range_285_, 1);
v___x_306_ = lean_unsigned_to_nat(1u);
v___x_307_ = lean_nat_add(v_stop_305_, v___x_306_);
v___x_308_ = lean_nat_dec_le(v___x_307_, v_val_301_);
lean_dec(v_val_301_);
lean_dec(v___x_307_);
if (v___x_308_ == 0)
{
lean_del_object(v___x_303_);
v_a_289_ = v___x_295_;
goto v___jp_288_;
}
else
{
lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_318_; 
v_isSharedCheck_318_ = !lean_is_exclusive(v_range_285_);
if (v_isSharedCheck_318_ == 0)
{
lean_object* v_unused_319_; lean_object* v_unused_320_; 
v_unused_319_ = lean_ctor_get(v_range_285_, 1);
lean_dec(v_unused_319_);
v_unused_320_ = lean_ctor_get(v_range_285_, 0);
lean_dec(v_unused_320_);
v___x_310_ = v_range_285_;
v_isShared_311_ = v_isSharedCheck_318_;
goto v_resetjp_309_;
}
else
{
lean_dec(v_range_285_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_318_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v___x_313_; 
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v_a_286_);
v___x_313_ = v___x_303_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_a_286_);
v___x_313_ = v_reuseFailAlloc_317_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
lean_object* v___x_315_; 
if (v_isShared_311_ == 0)
{
lean_ctor_set(v___x_310_, 1, v___x_294_);
lean_ctor_set(v___x_310_, 0, v___x_313_);
v___x_315_ = v___x_310_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_313_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v___x_294_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
return v___x_315_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___boxed(lean_object* v_upperBound_322_, lean_object* v___x_323_, lean_object* v_range_324_, lean_object* v_a_325_, lean_object* v_b_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v_upperBound_322_, v___x_323_, v_range_324_, v_a_325_, v_b_326_);
lean_dec_ref(v_b_326_);
lean_dec(v___x_323_);
lean_dec(v_upperBound_322_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(lean_object* v_stx_328_, lean_object* v_a_329_, uint8_t v___x_330_, lean_object* v_snd_331_, lean_object* v_____r_332_, lean_object* v_childRes_333_){
_start:
{
lean_object* v___y_335_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_339_ = l_Lean_Syntax_getArg(v_stx_328_, v_a_329_);
v___x_340_ = l_Lean_Syntax_getTailPos_x3f(v___x_339_, v___x_330_);
lean_dec(v___x_339_);
if (lean_obj_tag(v___x_340_) == 0)
{
v___y_335_ = v_snd_331_;
goto v___jp_334_;
}
else
{
lean_dec(v_snd_331_);
v___y_335_ = v___x_340_;
goto v___jp_334_;
}
v___jp_334_:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_336_, 0, v_childRes_333_);
lean_ctor_set(v___x_336_, 1, v___y_335_);
v___x_337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
v___x_338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_338_, 0, v___x_337_);
return v___x_338_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0___boxed(lean_object* v_stx_341_, lean_object* v_a_342_, lean_object* v___x_343_, lean_object* v_snd_344_, lean_object* v_____r_345_, lean_object* v_childRes_346_){
_start:
{
uint8_t v___x_3787__boxed_347_; lean_object* v_res_348_; 
v___x_3787__boxed_347_ = lean_unbox(v___x_343_);
v_res_348_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_341_, v_a_342_, v___x_3787__boxed_347_, v_snd_344_, v_____r_345_, v_childRes_346_);
lean_dec(v_a_342_);
lean_dec(v_stx_341_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(lean_object* v___y_359_, lean_object* v___x_360_, lean_object* v_range_361_, lean_object* v___x_362_, lean_object* v_preferred_363_, lean_object* v_a_364_, lean_object* v_b_365_){
_start:
{
lean_object* v_inner_366_; lean_object* v_next_367_; 
v_inner_366_ = lean_ctor_get(v_a_364_, 2);
lean_inc(v_inner_366_);
v_next_367_ = lean_ctor_get(v_inner_366_, 0);
lean_inc(v_next_367_);
if (lean_obj_tag(v_next_367_) == 0)
{
lean_object* v___x_368_; 
lean_dec(v_inner_366_);
lean_dec_ref(v_a_364_);
lean_dec_ref(v_preferred_363_);
lean_dec(v___x_362_);
lean_dec_ref(v_range_361_);
lean_dec(v___x_360_);
v___x_368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_368_, 0, v_b_365_);
return v___x_368_;
}
else
{
lean_object* v_nextIdx_369_; lean_object* v_n_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_429_; 
v_nextIdx_369_ = lean_ctor_get(v_a_364_, 0);
v_n_370_ = lean_ctor_get(v_a_364_, 1);
v_isSharedCheck_429_ = !lean_is_exclusive(v_a_364_);
if (v_isSharedCheck_429_ == 0)
{
lean_object* v_unused_430_; 
v_unused_430_ = lean_ctor_get(v_a_364_, 2);
lean_dec(v_unused_430_);
v___x_372_ = v_a_364_;
v_isShared_373_ = v_isSharedCheck_429_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_n_370_);
lean_inc(v_nextIdx_369_);
lean_dec(v_a_364_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_429_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v_upperBound_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_427_; 
v_upperBound_374_ = lean_ctor_get(v_inner_366_, 1);
v_isSharedCheck_427_ = !lean_is_exclusive(v_inner_366_);
if (v_isSharedCheck_427_ == 0)
{
lean_object* v_unused_428_; 
v_unused_428_ = lean_ctor_get(v_inner_366_, 0);
lean_dec(v_unused_428_);
v___x_376_ = v_inner_366_;
v_isShared_377_ = v_isSharedCheck_427_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_upperBound_374_);
lean_dec(v_inner_366_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_427_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v_val_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_426_; 
v_val_378_ = lean_ctor_get(v_next_367_, 0);
v_isSharedCheck_426_ = !lean_is_exclusive(v_next_367_);
if (v_isSharedCheck_426_ == 0)
{
v___x_380_ = v_next_367_;
v_isShared_381_ = v_isSharedCheck_426_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_val_378_);
lean_dec(v_next_367_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_426_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = lean_nat_add(v_val_378_, v_nextIdx_369_);
lean_dec(v_nextIdx_369_);
lean_dec(v_val_378_);
v___x_383_ = lean_nat_dec_lt(v___x_382_, v_upperBound_374_);
if (v___x_383_ == 0)
{
lean_object* v___x_385_; 
lean_dec(v___x_382_);
lean_del_object(v___x_376_);
lean_dec(v_upperBound_374_);
lean_del_object(v___x_372_);
lean_dec(v_n_370_);
lean_dec_ref(v_preferred_363_);
lean_dec(v___x_362_);
lean_dec_ref(v_range_361_);
lean_dec(v___x_360_);
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 0, v_b_365_);
v___x_385_ = v___x_380_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v_b_365_);
v___x_385_ = v_reuseFailAlloc_386_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
return v___x_385_;
}
}
else
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_387_ = lean_unsigned_to_nat(1u);
v___x_388_ = lean_nat_add(v___x_382_, v___x_387_);
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 0, v___x_388_);
v___x_390_ = v___x_380_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_388_);
v___x_390_ = v_reuseFailAlloc_425_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
lean_object* v___x_392_; 
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 0, v___x_390_);
v___x_392_ = v___x_376_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_upperBound_374_);
v___x_392_ = v_reuseFailAlloc_424_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
lean_object* v___x_394_; 
lean_inc(v_n_370_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 2, v___x_392_);
lean_ctor_set(v___x_372_, 0, v_n_370_);
v___x_394_ = v___x_372_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v_n_370_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_n_370_);
lean_ctor_set(v_reuseFailAlloc_423_, 2, v___x_392_);
v___x_394_ = v_reuseFailAlloc_423_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
lean_object* v_val_396_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_401_ = l_Lean_Syntax_getArg(v___x_360_, v___x_382_);
v___x_402_ = lean_box(0);
v___x_403_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_361_, v___x_401_, v___x_402_);
if (lean_obj_tag(v___x_403_) == 1)
{
lean_object* v_val_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v_val_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_val_404_);
lean_dec_ref_known(v___x_403_, 1);
lean_inc(v___x_360_);
v___x_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_405_, 0, v___x_360_);
lean_ctor_set(v___x_405_, 1, v___x_382_);
lean_inc(v___x_362_);
v___x_406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_406_, 0, v___x_405_);
lean_ctor_set(v___x_406_, 1, v___x_362_);
lean_inc(v___x_401_);
lean_inc_ref(v___x_406_);
lean_inc_ref(v_range_361_);
lean_inc_ref(v_preferred_363_);
v___x_407_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_363_, v_range_361_, v___x_406_, v___x_401_, v___x_402_);
if (lean_obj_tag(v___x_407_) == 0)
{
lean_dec_ref_known(v___x_406_, 2);
lean_dec(v_val_404_);
lean_dec(v___x_401_);
lean_dec_ref(v___x_394_);
lean_dec(v_b_365_);
lean_dec_ref(v_preferred_363_);
lean_dec(v___x_362_);
lean_dec_ref(v_range_361_);
lean_dec(v___x_360_);
return v___x_407_;
}
else
{
lean_object* v_val_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_421_; 
v_val_408_ = lean_ctor_get(v___x_407_, 0);
v_isSharedCheck_421_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_421_ == 0)
{
v___x_410_ = v___x_407_;
v_isShared_411_ = v_isSharedCheck_421_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_val_408_);
lean_dec(v___x_407_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_421_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
if (lean_obj_tag(v_val_408_) == 0)
{
uint8_t v___x_412_; 
v___x_412_ = lean_unbox(v_val_404_);
lean_dec(v_val_404_);
if (v___x_412_ == 0)
{
lean_del_object(v___x_410_);
lean_dec_ref_known(v___x_406_, 2);
lean_dec(v___x_401_);
v_a_364_ = v___x_394_;
goto _start;
}
else
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_418_; 
v___x_414_ = lean_unsigned_to_nat(0u);
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_401_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
v___x_416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
lean_ctor_set(v___x_416_, 1, v___x_406_);
if (v_isShared_411_ == 0)
{
lean_ctor_set_tag(v___x_410_, 0);
lean_ctor_set(v___x_410_, 0, v___x_416_);
v___x_418_ = v___x_410_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_416_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
v_val_396_ = v___x_418_;
goto v___jp_395_;
}
}
}
else
{
lean_object* v_val_420_; 
lean_del_object(v___x_410_);
lean_dec_ref_known(v___x_406_, 2);
lean_dec(v_val_404_);
lean_dec(v___x_401_);
v_val_420_ = lean_ctor_get(v_val_408_, 0);
lean_inc(v_val_420_);
lean_dec_ref_known(v_val_408_, 1);
v_val_396_ = v_val_420_;
goto v___jp_395_;
}
}
}
}
else
{
lean_dec(v___x_403_);
lean_dec(v___x_401_);
lean_dec(v___x_382_);
v_a_364_ = v___x_394_;
goto _start;
}
v___jp_395_:
{
if (lean_obj_tag(v_b_365_) == 0)
{
lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_397_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_merge(v___y_359_, v_val_396_);
lean_dec_ref(v_val_396_);
v___x_398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
v_a_364_ = v___x_394_;
v_b_365_ = v___x_398_;
goto _start;
}
else
{
lean_object* v___x_400_; 
lean_dec_ref_known(v_b_365_, 1);
lean_dec_ref(v_val_396_);
lean_dec_ref(v___x_394_);
lean_dec_ref(v_preferred_363_);
lean_dec(v___x_362_);
lean_dec_ref(v_range_361_);
lean_dec(v___x_360_);
v___x_400_ = lean_box(0);
return v___x_400_;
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(lean_object* v_preferred_437_, lean_object* v_range_438_, lean_object* v_stack_439_, lean_object* v_stx_440_, lean_object* v_prev_x3f_441_){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; uint8_t v___x_444_; 
lean_inc(v_stx_440_);
v___x_442_ = l_Lean_Syntax_getKind(v_stx_440_);
v___x_443_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__3));
v___x_444_ = lean_name_eq(v___x_442_, v___x_443_);
lean_dec(v___x_442_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v_childRes_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_445_ = l_Lean_Syntax_getNumArgs(v_stx_440_);
v___x_446_ = lean_unsigned_to_nat(0u);
v_childRes_447_ = lean_box(0);
v___x_448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_448_, 0, v_childRes_447_);
lean_ctor_set(v___x_448_, 1, v_prev_x3f_441_);
v___x_449_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v___x_445_, v_stx_440_, v_range_438_, v_stack_439_, v_preferred_437_, v___x_446_, v___x_448_);
lean_dec(v___x_445_);
if (lean_obj_tag(v___x_449_) == 0)
{
return v_childRes_447_;
}
else
{
lean_object* v_val_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_458_; 
v_val_450_ = lean_ctor_get(v___x_449_, 0);
v_isSharedCheck_458_ = !lean_is_exclusive(v___x_449_);
if (v_isSharedCheck_458_ == 0)
{
v___x_452_ = v___x_449_;
v_isShared_453_ = v_isSharedCheck_458_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_val_450_);
lean_dec(v___x_449_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_458_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v_fst_454_; lean_object* v___x_456_; 
v_fst_454_ = lean_ctor_get(v_val_450_, 0);
lean_inc(v_fst_454_);
lean_dec(v_val_450_);
if (v_isShared_453_ == 0)
{
lean_ctor_set(v___x_452_, 0, v_fst_454_);
v___x_456_ = v___x_452_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v_fst_454_);
v___x_456_ = v_reuseFailAlloc_457_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
return v___x_456_;
}
}
}
}
else
{
lean_object* v___x_459_; lean_object* v___y_461_; lean_object* v___y_462_; lean_object* v___y_463_; lean_object* v___y_481_; lean_object* v___y_482_; lean_object* v___y_483_; uint8_t v___y_484_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; uint8_t v_bracket_492_; lean_object* v___y_494_; lean_object* v___y_495_; lean_object* v___y_496_; lean_object* v___y_497_; lean_object* v___y_501_; 
lean_dec(v_prev_x3f_441_);
v___x_459_ = lean_unsigned_to_nat(0u);
v___x_489_ = l_Lean_Syntax_getArg(v_stx_440_, v___x_459_);
lean_inc(v___x_489_);
v___x_490_ = l_Lean_Syntax_getKind(v___x_489_);
v___x_491_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__6));
v_bracket_492_ = lean_name_eq(v___x_490_, v___x_491_);
lean_dec(v___x_490_);
if (v_bracket_492_ == 0)
{
v___y_501_ = v___x_459_;
goto v___jp_500_;
}
else
{
lean_object* v___x_520_; 
v___x_520_ = lean_unsigned_to_nat(1u);
v___y_501_ = v___x_520_;
goto v___jp_500_;
}
v___jp_460_:
{
lean_object* v_childRes_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; 
v_childRes_464_ = lean_box(0);
v___x_465_ = l_Lean_Syntax_getNumArgs(v___y_462_);
v___x_466_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go___closed__4));
v___x_467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_467_, 0, v___x_466_);
lean_ctor_set(v___x_467_, 1, v___x_465_);
v___x_468_ = lean_unsigned_to_nat(1u);
v___x_469_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_469_, 0, v___x_459_);
lean_ctor_set(v___x_469_, 1, v___x_468_);
lean_ctor_set(v___x_469_, 2, v___x_467_);
v___x_470_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_463_, v___y_462_, v_range_438_, v___y_461_, v_preferred_437_, v___x_469_, v_childRes_464_);
if (lean_obj_tag(v___x_470_) == 0)
{
lean_dec(v___y_463_);
return v___x_470_;
}
else
{
lean_object* v_val_471_; 
v_val_471_ = lean_ctor_get(v___x_470_, 0);
if (lean_obj_tag(v_val_471_) == 0)
{
lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_478_; 
v_isSharedCheck_478_ = !lean_is_exclusive(v___x_470_);
if (v_isSharedCheck_478_ == 0)
{
lean_object* v_unused_479_; 
v_unused_479_ = lean_ctor_get(v___x_470_, 0);
lean_dec(v_unused_479_);
v___x_473_ = v___x_470_;
v_isShared_474_ = v_isSharedCheck_478_;
goto v_resetjp_472_;
}
else
{
lean_dec(v___x_470_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_478_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
lean_object* v___x_476_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 0, v___y_463_);
v___x_476_ = v___x_473_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___y_463_);
v___x_476_ = v_reuseFailAlloc_477_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
return v___x_476_;
}
}
}
else
{
lean_dec(v___y_463_);
return v___x_470_;
}
}
}
v___jp_480_:
{
lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
lean_inc(v___y_482_);
v___x_485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_485_, 0, v___y_482_);
lean_ctor_set(v___x_485_, 1, v___x_459_);
lean_inc(v___y_481_);
v___x_486_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_486_, 0, v___x_485_);
lean_ctor_set(v___x_486_, 1, v___y_481_);
v___x_487_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_487_, 0, v___y_483_);
lean_ctor_set(v___x_487_, 1, v___x_486_);
lean_ctor_set_uint8(v___x_487_, sizeof(void*)*2, v___y_484_);
v___x_488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_488_, 0, v___x_487_);
v___y_461_ = v___y_481_;
v___y_462_ = v___y_482_;
v___y_463_ = v___x_488_;
goto v___jp_460_;
}
v___jp_493_:
{
if (v_bracket_492_ == 0)
{
lean_object* v___x_498_; uint8_t v___x_499_; 
lean_inc_ref(v_preferred_437_);
v___x_498_ = lean_apply_1(v_preferred_437_, v___y_496_);
v___x_499_ = lean_unbox(v___x_498_);
v___y_481_ = v___y_494_;
v___y_482_ = v___y_495_;
v___y_483_ = v___y_497_;
v___y_484_ = v___x_499_;
goto v___jp_480_;
}
else
{
lean_dec(v___y_496_);
v___y_481_ = v___y_494_;
v___y_482_ = v___y_495_;
v___y_483_ = v___y_497_;
v___y_484_ = v___x_444_;
goto v___jp_480_;
}
}
v___jp_500_:
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; lean_object* v___x_509_; 
lean_inc(v___y_501_);
lean_inc(v___x_489_);
v___x_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_502_, 0, v___x_489_);
lean_ctor_set(v___x_502_, 1, v___y_501_);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v_stx_440_);
lean_ctor_set(v___x_503_, 1, v___x_459_);
v___x_504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
lean_ctor_set(v___x_504_, 1, v_stack_439_);
v___x_505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_505_, 0, v___x_502_);
lean_ctor_set(v___x_505_, 1, v___x_504_);
v___x_506_ = l_Lean_Syntax_getArg(v___x_489_, v___y_501_);
lean_dec(v___y_501_);
lean_dec(v___x_489_);
v___x_507_ = l_Lean_Syntax_getArg(v___x_506_, v___x_459_);
v___x_508_ = 0;
v___x_509_ = l_Lean_Syntax_getPos_x3f(v___x_507_, v___x_508_);
lean_dec(v___x_507_);
if (lean_obj_tag(v___x_509_) == 0)
{
lean_object* v___x_510_; 
v___x_510_ = lean_box(0);
v___y_461_ = v___x_505_;
v___y_462_ = v___x_506_;
v___y_463_ = v___x_510_;
goto v___jp_460_;
}
else
{
lean_object* v_val_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v_fst_515_; 
v_val_511_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_val_511_);
lean_dec_ref_known(v___x_509_, 1);
v___x_512_ = l_Lean_Syntax_getNumArgs(v___x_506_);
v___x_513_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg___closed__0));
lean_inc_ref(v_range_438_);
v___x_514_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v___x_512_, v___x_506_, v_range_438_, v___x_459_, v___x_513_);
v_fst_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc(v_fst_515_);
lean_dec_ref(v___x_514_);
if (lean_obj_tag(v_fst_515_) == 0)
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; 
v___x_516_ = lean_unsigned_to_nat(1u);
v___x_517_ = lean_nat_add(v___x_512_, v___x_516_);
lean_dec(v___x_512_);
v___x_518_ = lean_nat_shiftr(v___x_517_, v___x_516_);
lean_dec(v___x_517_);
v___y_494_ = v___x_505_;
v___y_495_ = v___x_506_;
v___y_496_ = v_val_511_;
v___y_497_ = v___x_518_;
goto v___jp_493_;
}
else
{
lean_object* v_val_519_; 
lean_dec(v___x_512_);
v_val_519_ = lean_ctor_get(v_fst_515_, 0);
lean_inc(v_val_519_);
lean_dec_ref_known(v_fst_515_, 1);
v___y_494_ = v___x_505_;
v___y_495_ = v___x_506_;
v___y_496_ = v_val_511_;
v___y_497_ = v_val_519_;
goto v___jp_493_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(lean_object* v_upperBound_521_, lean_object* v_stx_522_, lean_object* v_range_523_, lean_object* v_stack_524_, lean_object* v_preferred_525_, lean_object* v_a_526_, lean_object* v_b_527_){
_start:
{
lean_object* v___y_529_; uint8_t v___x_544_; 
v___x_544_ = lean_nat_dec_lt(v_a_526_, v_upperBound_521_);
if (v___x_544_ == 0)
{
lean_object* v___x_545_; 
lean_dec(v_a_526_);
lean_dec_ref(v_preferred_525_);
lean_dec(v_stack_524_);
lean_dec_ref(v_range_523_);
lean_dec(v_stx_522_);
v___x_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_545_, 0, v_b_527_);
return v___x_545_;
}
else
{
lean_object* v_fst_546_; lean_object* v_snd_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_567_; 
v_fst_546_ = lean_ctor_get(v_b_527_, 0);
v_snd_547_ = lean_ctor_get(v_b_527_, 1);
v_isSharedCheck_567_ = !lean_is_exclusive(v_b_527_);
if (v_isSharedCheck_567_ == 0)
{
v___x_549_ = v_b_527_;
v_isShared_550_ = v_isSharedCheck_567_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_snd_547_);
lean_inc(v_fst_546_);
lean_dec(v_b_527_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_567_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = l_Lean_Syntax_getArg(v_stx_522_, v_a_526_);
lean_inc(v_snd_547_);
v___x_552_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_523_, v___x_551_, v_snd_547_);
if (lean_obj_tag(v___x_552_) == 1)
{
lean_object* v___x_554_; 
lean_dec_ref_known(v___x_552_, 1);
lean_inc(v_a_526_);
lean_inc(v_stx_522_);
if (v_isShared_550_ == 0)
{
lean_ctor_set(v___x_549_, 1, v_a_526_);
lean_ctor_set(v___x_549_, 0, v_stx_522_);
v___x_554_ = v___x_549_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v_stx_522_);
lean_ctor_set(v_reuseFailAlloc_564_, 1, v_a_526_);
v___x_554_ = v_reuseFailAlloc_564_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
lean_object* v___x_555_; lean_object* v___x_556_; 
lean_inc(v_stack_524_);
v___x_555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_555_, 0, v___x_554_);
lean_ctor_set(v___x_555_, 1, v_stack_524_);
lean_inc(v_snd_547_);
lean_inc_ref(v_range_523_);
lean_inc_ref(v_preferred_525_);
v___x_556_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_525_, v_range_523_, v___x_555_, v___x_551_, v_snd_547_);
if (lean_obj_tag(v___x_556_) == 0)
{
lean_object* v___x_557_; 
lean_dec(v_snd_547_);
lean_dec(v_fst_546_);
lean_dec(v_a_526_);
lean_dec_ref(v_preferred_525_);
lean_dec(v_stack_524_);
lean_dec_ref(v_range_523_);
lean_dec(v_stx_522_);
v___x_557_ = lean_box(0);
return v___x_557_;
}
else
{
lean_object* v_val_558_; 
v_val_558_ = lean_ctor_get(v___x_556_, 0);
lean_inc(v_val_558_);
lean_dec_ref_known(v___x_556_, 1);
if (lean_obj_tag(v_val_558_) == 1)
{
if (lean_obj_tag(v_fst_546_) == 0)
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_box(0);
v___x_560_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_522_, v_a_526_, v___x_544_, v_snd_547_, v___x_559_, v_val_558_);
v___y_529_ = v___x_560_;
goto v___jp_528_;
}
else
{
lean_object* v___x_561_; 
lean_dec_ref_known(v_fst_546_, 1);
lean_dec_ref_known(v_val_558_, 1);
lean_dec(v_snd_547_);
lean_dec(v_a_526_);
lean_dec_ref(v_preferred_525_);
lean_dec(v_stack_524_);
lean_dec_ref(v_range_523_);
lean_dec(v_stx_522_);
v___x_561_ = lean_box(0);
return v___x_561_;
}
}
else
{
lean_object* v___x_562_; lean_object* v___x_563_; 
lean_dec(v_val_558_);
v___x_562_ = lean_box(0);
v___x_563_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_522_, v_a_526_, v___x_544_, v_snd_547_, v___x_562_, v_fst_546_);
v___y_529_ = v___x_563_;
goto v___jp_528_;
}
}
}
}
else
{
lean_object* v___x_565_; lean_object* v___x_566_; 
lean_dec(v___x_552_);
lean_dec(v___x_551_);
lean_del_object(v___x_549_);
v___x_565_ = lean_box(0);
v___x_566_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___lam__0(v_stx_522_, v_a_526_, v___x_544_, v_snd_547_, v___x_565_, v_fst_546_);
v___y_529_ = v___x_566_;
goto v___jp_528_;
}
}
}
v___jp_528_:
{
if (lean_obj_tag(v___y_529_) == 0)
{
lean_object* v___x_530_; 
lean_dec(v_a_526_);
lean_dec_ref(v_preferred_525_);
lean_dec(v_stack_524_);
lean_dec_ref(v_range_523_);
lean_dec(v_stx_522_);
v___x_530_ = lean_box(0);
return v___x_530_;
}
else
{
lean_object* v_val_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_543_; 
v_val_531_ = lean_ctor_get(v___y_529_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___y_529_);
if (v_isSharedCheck_543_ == 0)
{
v___x_533_ = v___y_529_;
v_isShared_534_ = v_isSharedCheck_543_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_val_531_);
lean_dec(v___y_529_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_543_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
if (lean_obj_tag(v_val_531_) == 0)
{
lean_object* v_a_535_; lean_object* v___x_537_; 
lean_dec(v_a_526_);
lean_dec_ref(v_preferred_525_);
lean_dec(v_stack_524_);
lean_dec_ref(v_range_523_);
lean_dec(v_stx_522_);
v_a_535_ = lean_ctor_get(v_val_531_, 0);
lean_inc(v_a_535_);
lean_dec_ref_known(v_val_531_, 1);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v_a_535_);
v___x_537_ = v___x_533_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_a_535_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
else
{
lean_object* v_a_539_; lean_object* v___x_540_; lean_object* v___x_541_; 
lean_del_object(v___x_533_);
v_a_539_ = lean_ctor_get(v_val_531_, 0);
lean_inc(v_a_539_);
lean_dec_ref_known(v_val_531_, 1);
v___x_540_ = lean_unsigned_to_nat(1u);
v___x_541_ = lean_nat_add(v_a_526_, v___x_540_);
lean_dec(v_a_526_);
v_a_526_ = v___x_541_;
v_b_527_ = v_a_539_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg___boxed(lean_object* v_upperBound_568_, lean_object* v_stx_569_, lean_object* v_range_570_, lean_object* v_stack_571_, lean_object* v_preferred_572_, lean_object* v_a_573_, lean_object* v_b_574_){
_start:
{
lean_object* v_res_575_; 
v_res_575_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v_upperBound_568_, v_stx_569_, v_range_570_, v_stack_571_, v_preferred_572_, v_a_573_, v_b_574_);
lean_dec(v_upperBound_568_);
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg___boxed(lean_object* v___y_576_, lean_object* v___x_577_, lean_object* v_range_578_, lean_object* v___x_579_, lean_object* v_preferred_580_, lean_object* v_a_581_, lean_object* v_b_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_576_, v___x_577_, v_range_578_, v___x_579_, v_preferred_580_, v_a_581_, v_b_582_);
lean_dec(v___y_576_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0(lean_object* v_upperBound_584_, lean_object* v_stx_585_, lean_object* v_range_586_, lean_object* v_stack_587_, lean_object* v_preferred_588_, lean_object* v_inst_589_, lean_object* v_R_590_, lean_object* v_a_591_, lean_object* v_b_592_, lean_object* v_c_593_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___redArg(v_upperBound_584_, v_stx_585_, v_range_586_, v_stack_587_, v_preferred_588_, v_a_591_, v_b_592_);
return v___x_594_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0___boxed(lean_object* v_upperBound_595_, lean_object* v_stx_596_, lean_object* v_range_597_, lean_object* v_stack_598_, lean_object* v_preferred_599_, lean_object* v_inst_600_, lean_object* v_R_601_, lean_object* v_a_602_, lean_object* v_b_603_, lean_object* v_c_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__0(v_upperBound_595_, v_stx_596_, v_range_597_, v_stack_598_, v_preferred_599_, v_inst_600_, v_R_601_, v_a_602_, v_b_603_, v_c_604_);
lean_dec(v_upperBound_595_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1(lean_object* v___y_606_, lean_object* v___x_607_, lean_object* v_range_608_, lean_object* v___x_609_, lean_object* v_preferred_610_, lean_object* v_inst_611_, lean_object* v_R_612_, lean_object* v_a_613_, lean_object* v_b_614_, lean_object* v_c_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___redArg(v___y_606_, v___x_607_, v_range_608_, v___x_609_, v_preferred_610_, v_a_613_, v_b_614_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1___boxed(lean_object* v___y_617_, lean_object* v___x_618_, lean_object* v_range_619_, lean_object* v___x_620_, lean_object* v_preferred_621_, lean_object* v_inst_622_, lean_object* v_R_623_, lean_object* v_a_624_, lean_object* v_b_625_, lean_object* v_c_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__1(v___y_617_, v___x_618_, v_range_619_, v___x_620_, v_preferred_621_, v_inst_622_, v_R_623_, v_a_624_, v_b_625_, v_c_626_);
lean_dec(v___y_617_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2(lean_object* v_upperBound_628_, lean_object* v___x_629_, lean_object* v_range_630_, lean_object* v_inst_631_, lean_object* v_R_632_, lean_object* v_a_633_, lean_object* v_b_634_, lean_object* v_c_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___redArg(v_upperBound_628_, v___x_629_, v_range_630_, v_a_633_, v_b_634_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2___boxed(lean_object* v_upperBound_637_, lean_object* v___x_638_, lean_object* v_range_639_, lean_object* v_inst_640_, lean_object* v_R_641_, lean_object* v_a_642_, lean_object* v_b_643_, lean_object* v_c_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go_spec__2(v_upperBound_637_, v___x_638_, v_range_639_, v_inst_640_, v_R_641_, v_a_642_, v_b_643_, v_c_644_);
lean_dec_ref(v_b_643_);
lean_dec(v___x_638_);
lean_dec(v_upperBound_637_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findTactic_x3f(lean_object* v_preferred_646_, lean_object* v_range_647_, lean_object* v_root_648_){
_start:
{
lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_649_ = lean_box(0);
v___x_650_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_visit(v_range_647_, v_root_648_, v___x_649_);
if (lean_obj_tag(v___x_650_) == 0)
{
lean_dec(v_root_648_);
lean_dec_ref(v_range_647_);
lean_dec_ref(v_preferred_646_);
return v___x_649_;
}
else
{
lean_object* v___x_651_; lean_object* v___x_652_; 
lean_dec_ref_known(v___x_650_, 1);
v___x_651_ = lean_box(0);
v___x_652_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_findTactic_x3f_go(v_preferred_646_, v_range_647_, v___x_651_, v_root_648_, v___x_649_);
if (lean_obj_tag(v___x_652_) == 0)
{
return v___x_649_;
}
else
{
lean_object* v_val_653_; 
v_val_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc(v_val_653_);
lean_dec_ref_known(v___x_652_, 1);
return v_val_653_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(lean_object* v_ctx_x3f_666_, lean_object* v_i_667_, lean_object* v_kind_668_, lean_object* v_tgtRange_669_, lean_object* v_f_670_, uint8_t v_canonicalOnly_671_, lean_object* v_as_672_, size_t v_sz_673_, size_t v_i_674_, lean_object* v_b_675_){
_start:
{
uint8_t v___x_676_; 
v___x_676_ = lean_usize_dec_lt(v_i_674_, v_sz_673_);
if (v___x_676_ == 0)
{
lean_object* v___x_677_; 
lean_dec_ref(v_f_670_);
lean_dec(v_ctx_x3f_666_);
v___x_677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_677_, 0, v_b_675_);
return v___x_677_;
}
else
{
lean_object* v_snd_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_703_; 
v_snd_678_ = lean_ctor_get(v_b_675_, 1);
v_isSharedCheck_703_ = !lean_is_exclusive(v_b_675_);
if (v_isSharedCheck_703_ == 0)
{
lean_object* v_unused_704_; 
v_unused_704_ = lean_ctor_get(v_b_675_, 0);
lean_dec(v_unused_704_);
v___x_680_ = v_b_675_;
v_isShared_681_ = v_isSharedCheck_703_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_snd_678_);
lean_dec(v_b_675_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_703_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_682_; lean_object* v_a_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_682_ = lean_box(0);
v_a_683_ = lean_array_uget_borrowed(v_as_672_, v_i_674_);
lean_inc(v_ctx_x3f_666_);
v___x_684_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_666_, v_i_667_);
lean_inc_ref(v_f_670_);
lean_inc(v_a_683_);
v___x_685_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_668_, v_tgtRange_669_, v___x_684_, v_a_683_, v_f_670_, v_canonicalOnly_671_);
if (lean_obj_tag(v___x_685_) == 1)
{
lean_object* v___x_687_; 
lean_dec_ref(v_f_670_);
lean_dec(v_ctx_x3f_666_);
lean_inc_ref(v___x_685_);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 1, v___x_682_);
lean_ctor_set(v___x_680_, 0, v___x_685_);
v___x_687_ = v___x_680_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v___x_682_);
v___x_687_ = v_reuseFailAlloc_698_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_696_; 
v_isSharedCheck_696_ = !lean_is_exclusive(v___x_685_);
if (v_isSharedCheck_696_ == 0)
{
lean_object* v_unused_697_; 
v_unused_697_ = lean_ctor_get(v___x_685_, 0);
lean_dec(v_unused_697_);
v___x_689_ = v___x_685_;
v_isShared_690_ = v_isSharedCheck_696_;
goto v_resetjp_688_;
}
else
{
lean_dec(v___x_685_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_696_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_692_; 
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_687_);
v___x_692_ = v___x_689_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v___x_687_);
v___x_692_ = v_reuseFailAlloc_695_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
lean_ctor_set(v___x_693_, 1, v_snd_678_);
v___x_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
return v___x_694_;
}
}
}
}
else
{
lean_object* v___x_699_; size_t v___x_700_; size_t v___x_701_; 
lean_dec(v___x_685_);
lean_del_object(v___x_680_);
lean_dec(v_snd_678_);
v___x_699_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___closed__1));
v___x_700_ = ((size_t)1ULL);
v___x_701_ = lean_usize_add(v_i_674_, v___x_700_);
v_i_674_ = v___x_701_;
v_b_675_ = v___x_699_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(lean_object* v_ctx_x3f_705_, lean_object* v_i_706_, lean_object* v_kind_707_, lean_object* v_tgtRange_708_, lean_object* v_f_709_, uint8_t v_canonicalOnly_710_, lean_object* v_as_711_, size_t v_sz_712_, size_t v_i_713_, lean_object* v_b_714_){
_start:
{
uint8_t v___x_715_; 
v___x_715_ = lean_usize_dec_lt(v_i_713_, v_sz_712_);
if (v___x_715_ == 0)
{
lean_object* v___x_716_; 
lean_dec_ref(v_f_709_);
lean_dec(v_ctx_x3f_705_);
v___x_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_716_, 0, v_b_714_);
return v___x_716_;
}
else
{
lean_object* v_snd_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_742_; 
v_snd_717_ = lean_ctor_get(v_b_714_, 1);
v_isSharedCheck_742_ = !lean_is_exclusive(v_b_714_);
if (v_isSharedCheck_742_ == 0)
{
lean_object* v_unused_743_; 
v_unused_743_ = lean_ctor_get(v_b_714_, 0);
lean_dec(v_unused_743_);
v___x_719_ = v_b_714_;
v_isShared_720_ = v_isSharedCheck_742_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_snd_717_);
lean_dec(v_b_714_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_742_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_721_; lean_object* v_a_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_721_ = lean_box(0);
v_a_722_ = lean_array_uget_borrowed(v_as_711_, v_i_713_);
lean_inc(v_ctx_x3f_705_);
v___x_723_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_705_, v_i_706_);
lean_inc_ref(v_f_709_);
lean_inc(v_a_722_);
v___x_724_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_707_, v_tgtRange_708_, v___x_723_, v_a_722_, v_f_709_, v_canonicalOnly_710_);
if (lean_obj_tag(v___x_724_) == 1)
{
lean_object* v___x_726_; 
lean_dec_ref(v_f_709_);
lean_dec(v_ctx_x3f_705_);
lean_inc_ref(v___x_724_);
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 1, v___x_721_);
lean_ctor_set(v___x_719_, 0, v___x_724_);
v___x_726_ = v___x_719_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_724_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v___x_721_);
v___x_726_ = v_reuseFailAlloc_737_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_735_; 
v_isSharedCheck_735_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_735_ == 0)
{
lean_object* v_unused_736_; 
v_unused_736_ = lean_ctor_get(v___x_724_, 0);
lean_dec(v_unused_736_);
v___x_728_ = v___x_724_;
v_isShared_729_ = v_isSharedCheck_735_;
goto v_resetjp_727_;
}
else
{
lean_dec(v___x_724_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_735_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v___x_726_);
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v___x_726_);
v___x_731_ = v_reuseFailAlloc_734_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
lean_ctor_set(v___x_732_, 1, v_snd_717_);
v___x_733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_733_, 0, v___x_732_);
return v___x_733_;
}
}
}
}
else
{
lean_object* v___x_738_; size_t v___x_739_; size_t v___x_740_; lean_object* v___x_741_; 
lean_dec(v___x_724_);
lean_del_object(v___x_719_);
lean_dec(v_snd_717_);
v___x_738_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__1));
v___x_739_ = ((size_t)1ULL);
v___x_740_ = lean_usize_add(v_i_713_, v___x_739_);
v___x_741_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(v_ctx_x3f_705_, v_i_706_, v_kind_707_, v_tgtRange_708_, v_f_709_, v_canonicalOnly_710_, v_as_711_, v_sz_712_, v___x_740_, v___x_738_);
return v___x_741_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(lean_object* v_ctx_x3f_744_, lean_object* v_i_745_, lean_object* v_kind_746_, lean_object* v_tgtRange_747_, lean_object* v_f_748_, uint8_t v_canonicalOnly_749_, lean_object* v_t_750_, lean_object* v_init_751_){
_start:
{
lean_object* v_root_752_; lean_object* v_tail_753_; lean_object* v___x_754_; 
v_root_752_ = lean_ctor_get(v_t_750_, 0);
v_tail_753_ = lean_ctor_get(v_t_750_, 1);
lean_inc_ref(v_f_748_);
lean_inc(v_ctx_x3f_744_);
lean_inc_ref(v_init_751_);
v___x_754_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_751_, v_ctx_x3f_744_, v_i_745_, v_kind_746_, v_tgtRange_747_, v_f_748_, v_canonicalOnly_749_, v_root_752_, v_init_751_);
lean_dec_ref(v_init_751_);
if (lean_obj_tag(v___x_754_) == 0)
{
lean_object* v___x_755_; 
lean_dec_ref(v_f_748_);
lean_dec(v_ctx_x3f_744_);
v___x_755_ = lean_box(0);
return v___x_755_;
}
else
{
lean_object* v_val_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_780_; 
v_val_756_ = lean_ctor_get(v___x_754_, 0);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_754_);
if (v_isSharedCheck_780_ == 0)
{
v___x_758_ = v___x_754_;
v_isShared_759_ = v_isSharedCheck_780_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_val_756_);
lean_dec(v___x_754_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_780_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
if (lean_obj_tag(v_val_756_) == 0)
{
lean_object* v_a_760_; lean_object* v___x_762_; 
lean_dec_ref(v_f_748_);
lean_dec(v_ctx_x3f_744_);
v_a_760_ = lean_ctor_get(v_val_756_, 0);
lean_inc(v_a_760_);
lean_dec_ref_known(v_val_756_, 1);
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 0, v_a_760_);
v___x_762_ = v___x_758_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v_a_760_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
return v___x_762_;
}
}
else
{
lean_object* v_a_764_; lean_object* v___x_765_; lean_object* v___x_766_; size_t v_sz_767_; size_t v___x_768_; lean_object* v___x_769_; 
lean_del_object(v___x_758_);
v_a_764_ = lean_ctor_get(v_val_756_, 0);
lean_inc(v_a_764_);
lean_dec_ref_known(v_val_756_, 1);
v___x_765_ = lean_box(0);
v___x_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_766_, 0, v___x_765_);
lean_ctor_set(v___x_766_, 1, v_a_764_);
v_sz_767_ = lean_array_size(v_tail_753_);
v___x_768_ = ((size_t)0ULL);
v___x_769_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(v_ctx_x3f_744_, v_i_745_, v_kind_746_, v_tgtRange_747_, v_f_748_, v_canonicalOnly_749_, v_tail_753_, v_sz_767_, v___x_768_, v___x_766_);
if (lean_obj_tag(v___x_769_) == 0)
{
return v___x_765_;
}
else
{
lean_object* v_val_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_779_; 
v_val_770_ = lean_ctor_get(v___x_769_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v___x_769_);
if (v_isSharedCheck_779_ == 0)
{
v___x_772_ = v___x_769_;
v_isShared_773_ = v_isSharedCheck_779_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_val_770_);
lean_dec(v___x_769_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_779_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v_fst_774_; 
v_fst_774_ = lean_ctor_get(v_val_770_, 0);
if (lean_obj_tag(v_fst_774_) == 0)
{
lean_object* v_snd_775_; lean_object* v___x_777_; 
v_snd_775_ = lean_ctor_get(v_val_770_, 1);
lean_inc(v_snd_775_);
lean_dec(v_val_770_);
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 0, v_snd_775_);
v___x_777_ = v___x_772_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_snd_775_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
else
{
lean_inc_ref(v_fst_774_);
lean_del_object(v___x_772_);
lean_dec(v_val_770_);
return v_fst_774_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findInfoTree_x3f(lean_object* v_kind_781_, lean_object* v_tgtRange_782_, lean_object* v_ctx_x3f_783_, lean_object* v_t_784_, lean_object* v_f_785_, uint8_t v_canonicalOnly_786_){
_start:
{
switch(lean_obj_tag(v_t_784_))
{
case 0:
{
lean_object* v_i_787_; lean_object* v_t_788_; lean_object* v___x_789_; 
v_i_787_ = lean_ctor_get(v_t_784_, 0);
lean_inc_ref(v_i_787_);
v_t_788_ = lean_ctor_get(v_t_784_, 1);
lean_inc_ref(v_t_788_);
lean_dec_ref_known(v_t_784_, 2);
v___x_789_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_787_, v_ctx_x3f_783_);
v_ctx_x3f_783_ = v___x_789_;
v_t_784_ = v_t_788_;
goto _start;
}
case 1:
{
lean_object* v_i_791_; lean_object* v_children_792_; 
v_i_791_ = lean_ctor_get(v_t_784_, 0);
v_children_792_ = lean_ctor_get(v_t_784_, 1);
if (lean_obj_tag(v_ctx_x3f_783_) == 1)
{
lean_object* v_val_799_; lean_object* v___x_800_; lean_object* v___x_801_; 
v_val_799_ = lean_ctor_get(v_ctx_x3f_783_, 0);
v___x_800_ = l_Lean_Elab_Info_stx(v_i_791_);
v___x_801_ = l_Lean_Syntax_getRange_x3f(v___x_800_, v_canonicalOnly_786_);
if (lean_obj_tag(v___x_801_) == 1)
{
lean_object* v_val_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_815_; 
v_val_802_ = lean_ctor_get(v___x_801_, 0);
v_isSharedCheck_815_ = !lean_is_exclusive(v___x_801_);
if (v_isSharedCheck_815_ == 0)
{
v___x_804_ = v___x_801_;
v_isShared_805_ = v_isSharedCheck_815_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_val_802_);
lean_dec(v___x_801_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_815_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_806_ = l_Lean_Syntax_getKind(v___x_800_);
v___x_807_ = lean_name_eq(v___x_806_, v_kind_781_);
lean_dec(v___x_806_);
if (v___x_807_ == 0)
{
lean_inc_ref(v_children_792_);
lean_inc_ref(v_i_791_);
lean_del_object(v___x_804_);
lean_dec(v_val_802_);
lean_dec_ref_known(v_t_784_, 2);
goto v___jp_793_;
}
else
{
uint8_t v___x_808_; 
v___x_808_ = l_Lean_Syntax_instBEqRange_beq(v_val_802_, v_tgtRange_782_);
lean_dec(v_val_802_);
if (v___x_808_ == 0)
{
lean_inc_ref(v_children_792_);
lean_inc_ref(v_i_791_);
lean_del_object(v___x_804_);
lean_dec_ref_known(v_t_784_, 2);
goto v___jp_793_;
}
else
{
lean_object* v___x_809_; uint8_t v___x_810_; 
lean_inc_ref(v_f_785_);
lean_inc_ref(v_i_791_);
lean_inc(v_val_799_);
v___x_809_ = lean_apply_2(v_f_785_, v_val_799_, v_i_791_);
v___x_810_ = lean_unbox(v___x_809_);
if (v___x_810_ == 0)
{
lean_inc_ref(v_children_792_);
lean_inc_ref(v_i_791_);
lean_del_object(v___x_804_);
lean_dec_ref_known(v_t_784_, 2);
goto v___jp_793_;
}
else
{
lean_object* v___x_811_; lean_object* v___x_813_; 
lean_inc(v_val_799_);
lean_dec_ref_known(v_ctx_x3f_783_, 1);
lean_dec_ref(v_f_785_);
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v_val_799_);
lean_ctor_set(v___x_811_, 1, v_t_784_);
if (v_isShared_805_ == 0)
{
lean_ctor_set(v___x_804_, 0, v___x_811_);
v___x_813_ = v___x_804_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v___x_811_);
v___x_813_ = v_reuseFailAlloc_814_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
return v___x_813_;
}
}
}
}
}
}
else
{
lean_inc_ref(v_children_792_);
lean_inc_ref(v_i_791_);
lean_dec(v___x_801_);
lean_dec(v___x_800_);
lean_dec_ref_known(v_t_784_, 2);
goto v___jp_793_;
}
}
else
{
lean_inc_ref(v_children_792_);
lean_inc_ref(v_i_791_);
lean_dec_ref_known(v_t_784_, 2);
goto v___jp_793_;
}
v___jp_793_:
{
lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_794_ = lean_box(0);
v___x_795_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___closed__0));
v___x_796_ = l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(v_ctx_x3f_783_, v_i_791_, v_kind_781_, v_tgtRange_782_, v_f_785_, v_canonicalOnly_786_, v_children_792_, v___x_795_);
lean_dec_ref(v_children_792_);
lean_dec_ref(v_i_791_);
if (lean_obj_tag(v___x_796_) == 0)
{
return v___x_794_;
}
else
{
lean_object* v_val_797_; lean_object* v_fst_798_; 
v_val_797_ = lean_ctor_get(v___x_796_, 0);
lean_inc(v_val_797_);
lean_dec_ref_known(v___x_796_, 1);
v_fst_798_ = lean_ctor_get(v_val_797_, 0);
lean_inc(v_fst_798_);
lean_dec(v_val_797_);
if (lean_obj_tag(v_fst_798_) == 0)
{
return v___x_794_;
}
else
{
return v_fst_798_;
}
}
}
}
default: 
{
lean_object* v___x_816_; 
lean_dec_ref(v_f_785_);
lean_dec_ref(v_t_784_);
lean_dec(v_ctx_x3f_783_);
v___x_816_ = lean_box(0);
return v___x_816_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_ctx_x3f_826_, lean_object* v_i_827_, lean_object* v_kind_828_, lean_object* v_tgtRange_829_, lean_object* v_f_830_, uint8_t v_canonicalOnly_831_, lean_object* v_as_832_, size_t v_sz_833_, size_t v_i_834_, lean_object* v_b_835_){
_start:
{
uint8_t v___x_836_; 
v___x_836_ = lean_usize_dec_lt(v_i_834_, v_sz_833_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; 
lean_dec_ref(v_f_830_);
lean_dec(v_ctx_x3f_826_);
v___x_837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_837_, 0, v_b_835_);
return v___x_837_;
}
else
{
lean_object* v_snd_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_864_; 
v_snd_838_ = lean_ctor_get(v_b_835_, 1);
v_isSharedCheck_864_ = !lean_is_exclusive(v_b_835_);
if (v_isSharedCheck_864_ == 0)
{
lean_object* v_unused_865_; 
v_unused_865_ = lean_ctor_get(v_b_835_, 0);
lean_dec(v_unused_865_);
v___x_840_ = v_b_835_;
v_isShared_841_ = v_isSharedCheck_864_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_snd_838_);
lean_dec(v_b_835_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_864_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v___x_842_; lean_object* v_a_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_842_ = lean_box(0);
v_a_843_ = lean_array_uget_borrowed(v_as_832_, v_i_834_);
lean_inc(v_ctx_x3f_826_);
v___x_844_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_826_, v_i_827_);
lean_inc_ref(v_f_830_);
lean_inc(v_a_843_);
v___x_845_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_828_, v_tgtRange_829_, v___x_844_, v_a_843_, v_f_830_, v_canonicalOnly_831_);
if (lean_obj_tag(v___x_845_) == 1)
{
lean_object* v___x_847_; 
lean_dec_ref(v_f_830_);
lean_dec(v_ctx_x3f_826_);
lean_inc_ref(v___x_845_);
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 1, v___x_842_);
lean_ctor_set(v___x_840_, 0, v___x_845_);
v___x_847_ = v___x_840_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v___x_845_);
lean_ctor_set(v_reuseFailAlloc_859_, 1, v___x_842_);
v___x_847_ = v_reuseFailAlloc_859_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_857_; 
v_isSharedCheck_857_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_857_ == 0)
{
lean_object* v_unused_858_; 
v_unused_858_ = lean_ctor_get(v___x_845_, 0);
lean_dec(v_unused_858_);
v___x_849_ = v___x_845_;
v_isShared_850_ = v_isSharedCheck_857_;
goto v_resetjp_848_;
}
else
{
lean_dec(v___x_845_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_857_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_852_; 
if (v_isShared_850_ == 0)
{
lean_ctor_set_tag(v___x_849_, 0);
lean_ctor_set(v___x_849_, 0, v___x_847_);
v___x_852_ = v___x_849_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_847_);
v___x_852_ = v_reuseFailAlloc_856_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
v___x_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_854_, 0, v___x_853_);
lean_ctor_set(v___x_854_, 1, v_snd_838_);
v___x_855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_855_, 0, v___x_854_);
return v___x_855_;
}
}
}
}
else
{
lean_object* v___x_860_; size_t v___x_861_; size_t v___x_862_; 
lean_dec(v___x_845_);
lean_del_object(v___x_840_);
lean_dec(v_snd_838_);
v___x_860_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___closed__1));
v___x_861_ = ((size_t)1ULL);
v___x_862_ = lean_usize_add(v_i_834_, v___x_861_);
v_i_834_ = v___x_862_;
v_b_835_ = v___x_860_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(lean_object* v_ctx_x3f_866_, lean_object* v_i_867_, lean_object* v_kind_868_, lean_object* v_tgtRange_869_, lean_object* v_f_870_, uint8_t v_canonicalOnly_871_, lean_object* v_as_872_, size_t v_sz_873_, size_t v_i_874_, lean_object* v_b_875_){
_start:
{
uint8_t v___x_876_; 
v___x_876_ = lean_usize_dec_lt(v_i_874_, v_sz_873_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; 
lean_dec_ref(v_f_870_);
lean_dec(v_ctx_x3f_866_);
v___x_877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_877_, 0, v_b_875_);
return v___x_877_;
}
else
{
lean_object* v_snd_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_904_; 
v_snd_878_ = lean_ctor_get(v_b_875_, 1);
v_isSharedCheck_904_ = !lean_is_exclusive(v_b_875_);
if (v_isSharedCheck_904_ == 0)
{
lean_object* v_unused_905_; 
v_unused_905_ = lean_ctor_get(v_b_875_, 0);
lean_dec(v_unused_905_);
v___x_880_ = v_b_875_;
v_isShared_881_ = v_isSharedCheck_904_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_snd_878_);
lean_dec(v_b_875_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_904_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_882_; lean_object* v_a_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_882_ = lean_box(0);
v_a_883_ = lean_array_uget_borrowed(v_as_872_, v_i_874_);
lean_inc(v_ctx_x3f_866_);
v___x_884_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_866_, v_i_867_);
lean_inc_ref(v_f_870_);
lean_inc(v_a_883_);
v___x_885_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_868_, v_tgtRange_869_, v___x_884_, v_a_883_, v_f_870_, v_canonicalOnly_871_);
if (lean_obj_tag(v___x_885_) == 1)
{
lean_object* v___x_887_; 
lean_dec_ref(v_f_870_);
lean_dec(v_ctx_x3f_866_);
lean_inc_ref(v___x_885_);
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 1, v___x_882_);
lean_ctor_set(v___x_880_, 0, v___x_885_);
v___x_887_ = v___x_880_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___x_885_);
lean_ctor_set(v_reuseFailAlloc_899_, 1, v___x_882_);
v___x_887_ = v_reuseFailAlloc_899_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_897_; 
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_897_ == 0)
{
lean_object* v_unused_898_; 
v_unused_898_ = lean_ctor_get(v___x_885_, 0);
lean_dec(v_unused_898_);
v___x_889_ = v___x_885_;
v_isShared_890_ = v_isSharedCheck_897_;
goto v_resetjp_888_;
}
else
{
lean_dec(v___x_885_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_897_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
lean_object* v___x_892_; 
if (v_isShared_890_ == 0)
{
lean_ctor_set_tag(v___x_889_, 0);
lean_ctor_set(v___x_889_, 0, v___x_887_);
v___x_892_ = v___x_889_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_887_);
v___x_892_ = v_reuseFailAlloc_896_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_893_, 0, v___x_892_);
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_893_);
lean_ctor_set(v___x_894_, 1, v_snd_878_);
v___x_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_895_, 0, v___x_894_);
return v___x_895_;
}
}
}
}
else
{
lean_object* v___x_900_; size_t v___x_901_; size_t v___x_902_; lean_object* v___x_903_; 
lean_dec(v___x_885_);
lean_del_object(v___x_880_);
lean_dec(v_snd_878_);
v___x_900_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___closed__0));
v___x_901_ = ((size_t)1ULL);
v___x_902_ = lean_usize_add(v_i_874_, v___x_901_);
v___x_903_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(v_ctx_x3f_866_, v_i_867_, v_kind_868_, v_tgtRange_869_, v_f_870_, v_canonicalOnly_871_, v_as_872_, v_sz_873_, v___x_902_, v___x_900_);
return v___x_903_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(lean_object* v_init_906_, lean_object* v_ctx_x3f_907_, lean_object* v_i_908_, lean_object* v_kind_909_, lean_object* v_tgtRange_910_, lean_object* v_f_911_, uint8_t v_canonicalOnly_912_, lean_object* v_n_913_, lean_object* v_b_914_){
_start:
{
if (lean_obj_tag(v_n_913_) == 0)
{
lean_object* v_cs_915_; lean_object* v___x_916_; lean_object* v___x_917_; size_t v_sz_918_; size_t v___x_919_; lean_object* v___x_920_; 
v_cs_915_ = lean_ctor_get(v_n_913_, 0);
v___x_916_ = lean_box(0);
v___x_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
lean_ctor_set(v___x_917_, 1, v_b_914_);
v_sz_918_ = lean_array_size(v_cs_915_);
v___x_919_ = ((size_t)0ULL);
v___x_920_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(v_init_906_, v_ctx_x3f_907_, v_i_908_, v_kind_909_, v_tgtRange_910_, v_f_911_, v_canonicalOnly_912_, v_cs_915_, v_sz_918_, v___x_919_, v___x_917_);
if (lean_obj_tag(v___x_920_) == 0)
{
return v___x_916_;
}
else
{
lean_object* v_val_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_931_; 
v_val_921_ = lean_ctor_get(v___x_920_, 0);
v_isSharedCheck_931_ = !lean_is_exclusive(v___x_920_);
if (v_isSharedCheck_931_ == 0)
{
v___x_923_ = v___x_920_;
v_isShared_924_ = v_isSharedCheck_931_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_val_921_);
lean_dec(v___x_920_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_931_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v_fst_925_; 
v_fst_925_ = lean_ctor_get(v_val_921_, 0);
if (lean_obj_tag(v_fst_925_) == 0)
{
lean_object* v_snd_926_; lean_object* v___x_927_; lean_object* v___x_929_; 
v_snd_926_ = lean_ctor_get(v_val_921_, 1);
lean_inc(v_snd_926_);
lean_dec(v_val_921_);
v___x_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_927_, 0, v_snd_926_);
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 0, v___x_927_);
v___x_929_ = v___x_923_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_927_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
return v___x_929_;
}
}
else
{
lean_inc_ref(v_fst_925_);
lean_del_object(v___x_923_);
lean_dec(v_val_921_);
return v_fst_925_;
}
}
}
}
else
{
lean_object* v_vs_932_; lean_object* v___x_933_; lean_object* v___x_934_; size_t v_sz_935_; size_t v___x_936_; lean_object* v___x_937_; 
v_vs_932_ = lean_ctor_get(v_n_913_, 0);
v___x_933_ = lean_box(0);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_933_);
lean_ctor_set(v___x_934_, 1, v_b_914_);
v_sz_935_ = lean_array_size(v_vs_932_);
v___x_936_ = ((size_t)0ULL);
v___x_937_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(v_ctx_x3f_907_, v_i_908_, v_kind_909_, v_tgtRange_910_, v_f_911_, v_canonicalOnly_912_, v_vs_932_, v_sz_935_, v___x_936_, v___x_934_);
if (lean_obj_tag(v___x_937_) == 0)
{
return v___x_933_;
}
else
{
lean_object* v_val_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_948_; 
v_val_938_ = lean_ctor_get(v___x_937_, 0);
v_isSharedCheck_948_ = !lean_is_exclusive(v___x_937_);
if (v_isSharedCheck_948_ == 0)
{
v___x_940_ = v___x_937_;
v_isShared_941_ = v_isSharedCheck_948_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_val_938_);
lean_dec(v___x_937_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_948_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v_fst_942_; 
v_fst_942_ = lean_ctor_get(v_val_938_, 0);
if (lean_obj_tag(v_fst_942_) == 0)
{
lean_object* v_snd_943_; lean_object* v___x_944_; lean_object* v___x_946_; 
v_snd_943_ = lean_ctor_get(v_val_938_, 1);
lean_inc(v_snd_943_);
lean_dec(v_val_938_);
v___x_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_944_, 0, v_snd_943_);
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 0, v___x_944_);
v___x_946_ = v___x_940_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v___x_944_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
else
{
lean_inc_ref(v_fst_942_);
lean_del_object(v___x_940_);
lean_dec(v_val_938_);
return v_fst_942_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(lean_object* v_init_949_, lean_object* v_ctx_x3f_950_, lean_object* v_i_951_, lean_object* v_kind_952_, lean_object* v_tgtRange_953_, lean_object* v_f_954_, uint8_t v_canonicalOnly_955_, lean_object* v_as_956_, size_t v_sz_957_, size_t v_i_958_, lean_object* v_b_959_){
_start:
{
uint8_t v___x_960_; 
v___x_960_ = lean_usize_dec_lt(v_i_958_, v_sz_957_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; 
lean_dec_ref(v_f_954_);
lean_dec(v_ctx_x3f_950_);
v___x_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_961_, 0, v_b_959_);
return v___x_961_;
}
else
{
lean_object* v_snd_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_989_; 
v_snd_962_ = lean_ctor_get(v_b_959_, 1);
v_isSharedCheck_989_ = !lean_is_exclusive(v_b_959_);
if (v_isSharedCheck_989_ == 0)
{
lean_object* v_unused_990_; 
v_unused_990_ = lean_ctor_get(v_b_959_, 0);
lean_dec(v_unused_990_);
v___x_964_ = v_b_959_;
v_isShared_965_ = v_isSharedCheck_989_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_snd_962_);
lean_dec(v_b_959_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_989_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v_a_966_; lean_object* v___x_967_; 
v_a_966_ = lean_array_uget_borrowed(v_as_956_, v_i_958_);
lean_inc(v_snd_962_);
lean_inc_ref(v_f_954_);
lean_inc(v_ctx_x3f_950_);
v___x_967_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_949_, v_ctx_x3f_950_, v_i_951_, v_kind_952_, v_tgtRange_953_, v_f_954_, v_canonicalOnly_955_, v_a_966_, v_snd_962_);
if (lean_obj_tag(v___x_967_) == 0)
{
lean_object* v___x_968_; 
lean_del_object(v___x_964_);
lean_dec(v_snd_962_);
lean_dec_ref(v_f_954_);
lean_dec(v_ctx_x3f_950_);
v___x_968_ = lean_box(0);
return v___x_968_;
}
else
{
lean_object* v_val_969_; 
v_val_969_ = lean_ctor_get(v___x_967_, 0);
lean_inc(v_val_969_);
if (lean_obj_tag(v_val_969_) == 0)
{
lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_979_; 
lean_dec_ref(v_f_954_);
lean_dec(v_ctx_x3f_950_);
v_isSharedCheck_979_ = !lean_is_exclusive(v_val_969_);
if (v_isSharedCheck_979_ == 0)
{
lean_object* v_unused_980_; 
v_unused_980_ = lean_ctor_get(v_val_969_, 0);
lean_dec(v_unused_980_);
v___x_971_ = v_val_969_;
v_isShared_972_ = v_isSharedCheck_979_;
goto v_resetjp_970_;
}
else
{
lean_dec(v_val_969_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_979_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v___x_974_; 
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 0, v___x_967_);
v___x_974_ = v___x_964_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v___x_967_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v_snd_962_);
v___x_974_ = v_reuseFailAlloc_978_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
lean_object* v___x_976_; 
if (v_isShared_972_ == 0)
{
lean_ctor_set_tag(v___x_971_, 1);
lean_ctor_set(v___x_971_, 0, v___x_974_);
v___x_976_ = v___x_971_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v___x_974_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
return v___x_976_;
}
}
}
}
else
{
lean_object* v_a_981_; lean_object* v___x_982_; lean_object* v___x_984_; 
lean_dec_ref_known(v___x_967_, 1);
lean_dec(v_snd_962_);
v_a_981_ = lean_ctor_get(v_val_969_, 0);
lean_inc(v_a_981_);
lean_dec_ref_known(v_val_969_, 1);
v___x_982_ = lean_box(0);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 1, v_a_981_);
lean_ctor_set(v___x_964_, 0, v___x_982_);
v___x_984_ = v___x_964_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v___x_982_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v_a_981_);
v___x_984_ = v_reuseFailAlloc_988_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
size_t v___x_985_; size_t v___x_986_; 
v___x_985_ = ((size_t)1ULL);
v___x_986_ = lean_usize_add(v_i_958_, v___x_985_);
v_i_958_ = v___x_986_;
v_b_959_ = v___x_984_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_init_991_, lean_object* v_ctx_x3f_992_, lean_object* v_i_993_, lean_object* v_kind_994_, lean_object* v_tgtRange_995_, lean_object* v_f_996_, lean_object* v_canonicalOnly_997_, lean_object* v_as_998_, lean_object* v_sz_999_, lean_object* v_i_1000_, lean_object* v_b_1001_){
_start:
{
uint8_t v_canonicalOnly_boxed_1002_; size_t v_sz_boxed_1003_; size_t v_i_boxed_1004_; lean_object* v_res_1005_; 
v_canonicalOnly_boxed_1002_ = lean_unbox(v_canonicalOnly_997_);
v_sz_boxed_1003_ = lean_unbox_usize(v_sz_999_);
lean_dec(v_sz_999_);
v_i_boxed_1004_ = lean_unbox_usize(v_i_1000_);
lean_dec(v_i_1000_);
v_res_1005_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__1(v_init_991_, v_ctx_x3f_992_, v_i_993_, v_kind_994_, v_tgtRange_995_, v_f_996_, v_canonicalOnly_boxed_1002_, v_as_998_, v_sz_boxed_1003_, v_i_boxed_1004_, v_b_1001_);
lean_dec_ref(v_as_998_);
lean_dec_ref(v_tgtRange_995_);
lean_dec(v_kind_994_);
lean_dec_ref(v_i_993_);
lean_dec_ref(v_init_991_);
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0___boxed(lean_object* v_ctx_x3f_1006_, lean_object* v_i_1007_, lean_object* v_kind_1008_, lean_object* v_tgtRange_1009_, lean_object* v_f_1010_, lean_object* v_canonicalOnly_1011_, lean_object* v_t_1012_, lean_object* v_init_1013_){
_start:
{
uint8_t v_canonicalOnly_boxed_1014_; lean_object* v_res_1015_; 
v_canonicalOnly_boxed_1014_ = lean_unbox(v_canonicalOnly_1011_);
v_res_1015_ = l_Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0(v_ctx_x3f_1006_, v_i_1007_, v_kind_1008_, v_tgtRange_1009_, v_f_1010_, v_canonicalOnly_boxed_1014_, v_t_1012_, v_init_1013_);
lean_dec_ref(v_t_1012_);
lean_dec_ref(v_tgtRange_1009_);
lean_dec(v_kind_1008_);
lean_dec_ref(v_i_1007_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1___boxed(lean_object* v_ctx_x3f_1016_, lean_object* v_i_1017_, lean_object* v_kind_1018_, lean_object* v_tgtRange_1019_, lean_object* v_f_1020_, lean_object* v_canonicalOnly_1021_, lean_object* v_as_1022_, lean_object* v_sz_1023_, lean_object* v_i_1024_, lean_object* v_b_1025_){
_start:
{
uint8_t v_canonicalOnly_boxed_1026_; size_t v_sz_boxed_1027_; size_t v_i_boxed_1028_; lean_object* v_res_1029_; 
v_canonicalOnly_boxed_1026_ = lean_unbox(v_canonicalOnly_1021_);
v_sz_boxed_1027_ = lean_unbox_usize(v_sz_1023_);
lean_dec(v_sz_1023_);
v_i_boxed_1028_ = lean_unbox_usize(v_i_1024_);
lean_dec(v_i_1024_);
v_res_1029_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1(v_ctx_x3f_1016_, v_i_1017_, v_kind_1018_, v_tgtRange_1019_, v_f_1020_, v_canonicalOnly_boxed_1026_, v_as_1022_, v_sz_boxed_1027_, v_i_boxed_1028_, v_b_1025_);
lean_dec_ref(v_as_1022_);
lean_dec_ref(v_tgtRange_1019_);
lean_dec(v_kind_1018_);
lean_dec_ref(v_i_1017_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4___boxed(lean_object* v_ctx_x3f_1030_, lean_object* v_i_1031_, lean_object* v_kind_1032_, lean_object* v_tgtRange_1033_, lean_object* v_f_1034_, lean_object* v_canonicalOnly_1035_, lean_object* v_as_1036_, lean_object* v_sz_1037_, lean_object* v_i_1038_, lean_object* v_b_1039_){
_start:
{
uint8_t v_canonicalOnly_boxed_1040_; size_t v_sz_boxed_1041_; size_t v_i_boxed_1042_; lean_object* v_res_1043_; 
v_canonicalOnly_boxed_1040_ = lean_unbox(v_canonicalOnly_1035_);
v_sz_boxed_1041_ = lean_unbox_usize(v_sz_1037_);
lean_dec(v_sz_1037_);
v_i_boxed_1042_ = lean_unbox_usize(v_i_1038_);
lean_dec(v_i_1038_);
v_res_1043_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__1_spec__4(v_ctx_x3f_1030_, v_i_1031_, v_kind_1032_, v_tgtRange_1033_, v_f_1034_, v_canonicalOnly_boxed_1040_, v_as_1036_, v_sz_boxed_1041_, v_i_boxed_1042_, v_b_1039_);
lean_dec_ref(v_as_1036_);
lean_dec_ref(v_tgtRange_1033_);
lean_dec(v_kind_1032_);
lean_dec_ref(v_i_1031_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_ctx_x3f_1044_, lean_object* v_i_1045_, lean_object* v_kind_1046_, lean_object* v_tgtRange_1047_, lean_object* v_f_1048_, lean_object* v_canonicalOnly_1049_, lean_object* v_as_1050_, lean_object* v_sz_1051_, lean_object* v_i_1052_, lean_object* v_b_1053_){
_start:
{
uint8_t v_canonicalOnly_boxed_1054_; size_t v_sz_boxed_1055_; size_t v_i_boxed_1056_; lean_object* v_res_1057_; 
v_canonicalOnly_boxed_1054_ = lean_unbox(v_canonicalOnly_1049_);
v_sz_boxed_1055_ = lean_unbox_usize(v_sz_1051_);
lean_dec(v_sz_1051_);
v_i_boxed_1056_ = lean_unbox_usize(v_i_1052_);
lean_dec(v_i_1052_);
v_res_1057_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2(v_ctx_x3f_1044_, v_i_1045_, v_kind_1046_, v_tgtRange_1047_, v_f_1048_, v_canonicalOnly_boxed_1054_, v_as_1050_, v_sz_boxed_1055_, v_i_boxed_1056_, v_b_1053_);
lean_dec_ref(v_as_1050_);
lean_dec_ref(v_tgtRange_1047_);
lean_dec(v_kind_1046_);
lean_dec_ref(v_i_1045_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_ctx_x3f_1058_, lean_object* v_i_1059_, lean_object* v_kind_1060_, lean_object* v_tgtRange_1061_, lean_object* v_f_1062_, lean_object* v_canonicalOnly_1063_, lean_object* v_as_1064_, lean_object* v_sz_1065_, lean_object* v_i_1066_, lean_object* v_b_1067_){
_start:
{
uint8_t v_canonicalOnly_boxed_1068_; size_t v_sz_boxed_1069_; size_t v_i_boxed_1070_; lean_object* v_res_1071_; 
v_canonicalOnly_boxed_1068_ = lean_unbox(v_canonicalOnly_1063_);
v_sz_boxed_1069_ = lean_unbox_usize(v_sz_1065_);
lean_dec(v_sz_1065_);
v_i_boxed_1070_ = lean_unbox_usize(v_i_1066_);
lean_dec(v_i_1066_);
v_res_1071_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0_spec__2_spec__3(v_ctx_x3f_1058_, v_i_1059_, v_kind_1060_, v_tgtRange_1061_, v_f_1062_, v_canonicalOnly_boxed_1068_, v_as_1064_, v_sz_boxed_1069_, v_i_boxed_1070_, v_b_1067_);
lean_dec_ref(v_as_1064_);
lean_dec_ref(v_tgtRange_1061_);
lean_dec(v_kind_1060_);
lean_dec_ref(v_i_1059_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0___boxed(lean_object* v_init_1072_, lean_object* v_ctx_x3f_1073_, lean_object* v_i_1074_, lean_object* v_kind_1075_, lean_object* v_tgtRange_1076_, lean_object* v_f_1077_, lean_object* v_canonicalOnly_1078_, lean_object* v_n_1079_, lean_object* v_b_1080_){
_start:
{
uint8_t v_canonicalOnly_boxed_1081_; lean_object* v_res_1082_; 
v_canonicalOnly_boxed_1081_ = lean_unbox(v_canonicalOnly_1078_);
v_res_1082_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_CodeAction_findInfoTree_x3f_spec__0_spec__0(v_init_1072_, v_ctx_x3f_1073_, v_i_1074_, v_kind_1075_, v_tgtRange_1076_, v_f_1077_, v_canonicalOnly_boxed_1081_, v_n_1079_, v_b_1080_);
lean_dec_ref(v_n_1079_);
lean_dec_ref(v_tgtRange_1076_);
lean_dec(v_kind_1075_);
lean_dec_ref(v_i_1074_);
lean_dec_ref(v_init_1072_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_findInfoTree_x3f___boxed(lean_object* v_kind_1083_, lean_object* v_tgtRange_1084_, lean_object* v_ctx_x3f_1085_, lean_object* v_t_1086_, lean_object* v_f_1087_, lean_object* v_canonicalOnly_1088_){
_start:
{
uint8_t v_canonicalOnly_boxed_1089_; lean_object* v_res_1090_; 
v_canonicalOnly_boxed_1089_ = lean_unbox(v_canonicalOnly_1088_);
v_res_1090_ = l_Lean_CodeAction_findInfoTree_x3f(v_kind_1083_, v_tgtRange_1084_, v_ctx_x3f_1085_, v_t_1086_, v_f_1087_, v_canonicalOnly_boxed_1089_);
lean_dec_ref(v_tgtRange_1084_);
lean_dec(v_kind_1083_);
return v_res_1090_;
}
}
static lean_object* _init_l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1091_ = l_Lean_Server_instInhabitedRequestError_default;
v___x_1092_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_1092_, 0, lean_box(0));
lean_closure_set(v___x_1092_, 1, lean_box(0));
lean_closure_set(v___x_1092_, 2, v___x_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(lean_object* v_msg_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v___x_1096_; lean_object* v___f_1097_; lean_object* v___x_3985__overap_1098_; lean_object* v___x_1099_; 
v___x_1096_ = lean_obj_once(&l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0, &l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0_once, _init_l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___closed__0);
v___f_1097_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1097_, 0, v___x_1096_);
v___x_3985__overap_1098_ = lean_panic_fn_borrowed(v___f_1097_, v_msg_1093_);
lean_dec_ref(v___f_1097_);
lean_inc_ref(v___y_1094_);
v___x_1099_ = lean_apply_2(v___x_3985__overap_1098_, v___y_1094_, lean_box(0));
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0___boxed(lean_object* v_msg_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v_msg_1100_, v___y_1101_);
lean_dec_ref(v___y_1101_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0(lean_object* v___x_1104_, lean_object* v___x_1105_, lean_object* v_ctx_1106_, lean_object* v_node_1107_, lean_object* v_result_1108_){
_start:
{
if (lean_obj_tag(v_node_1107_) == 1)
{
lean_object* v_i_1109_; 
v_i_1109_ = lean_ctor_get(v_node_1107_, 0);
if (lean_obj_tag(v_i_1109_) == 3)
{
lean_object* v_i_1110_; lean_object* v_stx_1111_; lean_object* v___x_1113_; uint8_t v_isShared_1114_; uint8_t v_isSharedCheck_1126_; 
v_i_1110_ = lean_ctor_get(v_i_1109_, 0);
lean_inc_ref(v_i_1110_);
v_stx_1111_ = lean_ctor_get(v_i_1110_, 1);
v_isSharedCheck_1126_ = !lean_is_exclusive(v_i_1110_);
if (v_isSharedCheck_1126_ == 0)
{
lean_object* v_unused_1127_; 
v_unused_1127_ = lean_ctor_get(v_i_1110_, 0);
lean_dec(v_unused_1127_);
v___x_1113_ = v_i_1110_;
v_isShared_1114_ = v_isSharedCheck_1126_;
goto v_resetjp_1112_;
}
else
{
lean_inc(v_stx_1111_);
lean_dec(v_i_1110_);
v___x_1113_ = lean_box(0);
v_isShared_1114_ = v_isSharedCheck_1126_;
goto v_resetjp_1112_;
}
v_resetjp_1112_:
{
uint8_t v___x_1115_; lean_object* v___x_1116_; 
v___x_1115_ = 1;
v___x_1116_ = l_Lean_Syntax_getPos_x3f(v_stx_1111_, v___x_1115_);
if (lean_obj_tag(v___x_1116_) == 1)
{
lean_object* v_val_1117_; lean_object* v___x_1118_; 
v_val_1117_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_val_1117_);
lean_dec_ref_known(v___x_1116_, 1);
v___x_1118_ = l_Lean_Syntax_getTailPos_x3f(v_stx_1111_, v___x_1115_);
lean_dec(v_stx_1111_);
if (lean_obj_tag(v___x_1118_) == 1)
{
lean_object* v_val_1119_; uint8_t v___x_1120_; 
v_val_1119_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_val_1119_);
lean_dec_ref_known(v___x_1118_, 1);
v___x_1120_ = lean_nat_dec_le(v_val_1117_, v___x_1104_);
lean_dec(v_val_1117_);
if (v___x_1120_ == 0)
{
lean_dec(v_val_1119_);
lean_del_object(v___x_1113_);
lean_dec_ref_known(v_node_1107_, 2);
lean_dec_ref(v_ctx_1106_);
return v_result_1108_;
}
else
{
uint8_t v___x_1121_; 
v___x_1121_ = lean_nat_dec_le(v___x_1105_, v_val_1119_);
lean_dec(v_val_1119_);
if (v___x_1121_ == 0)
{
lean_del_object(v___x_1113_);
lean_dec_ref_known(v_node_1107_, 2);
lean_dec_ref(v_ctx_1106_);
return v_result_1108_;
}
else
{
lean_object* v___x_1123_; 
if (v_isShared_1114_ == 0)
{
lean_ctor_set(v___x_1113_, 1, v_node_1107_);
lean_ctor_set(v___x_1113_, 0, v_ctx_1106_);
v___x_1123_ = v___x_1113_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_ctx_1106_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_node_1107_);
v___x_1123_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
lean_object* v___x_1124_; 
v___x_1124_ = lean_array_push(v_result_1108_, v___x_1123_);
return v___x_1124_;
}
}
}
}
else
{
lean_dec(v___x_1118_);
lean_dec(v_val_1117_);
lean_del_object(v___x_1113_);
lean_dec_ref_known(v_node_1107_, 2);
lean_dec_ref(v_ctx_1106_);
return v_result_1108_;
}
}
else
{
lean_dec(v___x_1116_);
lean_del_object(v___x_1113_);
lean_dec(v_stx_1111_);
lean_dec_ref_known(v_node_1107_, 2);
lean_dec_ref(v_ctx_1106_);
return v_result_1108_;
}
}
}
else
{
lean_dec_ref_known(v_node_1107_, 2);
lean_dec_ref(v_ctx_1106_);
return v_result_1108_;
}
}
else
{
lean_dec_ref(v_node_1107_);
lean_dec_ref(v_ctx_1106_);
return v_result_1108_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___lam__0___boxed(lean_object* v___x_1128_, lean_object* v___x_1129_, lean_object* v_ctx_1130_, lean_object* v_node_1131_, lean_object* v_result_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Lean_CodeAction_cmdCodeActionProvider___lam__0(v___x_1128_, v___x_1129_, v_ctx_1130_, v_node_1131_, v_result_1132_);
lean_dec(v___x_1129_);
lean_dec(v___x_1128_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(lean_object* v_params_1134_, lean_object* v_snap_1135_, lean_object* v_fst_1136_, lean_object* v_snd_1137_, lean_object* v_as_1138_, size_t v_sz_1139_, size_t v_i_1140_, lean_object* v_b_1141_, lean_object* v___y_1142_){
_start:
{
lean_object* v_snd_1145_; uint8_t v___x_1149_; 
v___x_1149_ = lean_usize_dec_lt(v_i_1140_, v_sz_1139_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; 
lean_dec_ref(v_snd_1137_);
lean_dec_ref(v_fst_1136_);
lean_dec_ref(v_snap_1135_);
lean_dec_ref(v_params_1134_);
v___x_1150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1150_, 0, v_b_1141_);
return v___x_1150_;
}
else
{
lean_object* v___x_4607__overap_1151_; lean_object* v___x_1152_; 
v___x_4607__overap_1151_ = lean_array_uget_borrowed(v_as_1138_, v_i_1140_);
lean_inc(v___x_4607__overap_1151_);
lean_inc_ref(v___y_1142_);
lean_inc_ref(v_snd_1137_);
lean_inc_ref(v_fst_1136_);
lean_inc_ref(v_snap_1135_);
lean_inc_ref(v_params_1134_);
v___x_1152_ = lean_apply_6(v___x_4607__overap_1151_, v_params_1134_, v_snap_1135_, v_fst_1136_, v_snd_1137_, v___y_1142_, lean_box(0));
if (lean_obj_tag(v___x_1152_) == 0)
{
lean_object* v_a_1153_; lean_object* v___x_1154_; 
v_a_1153_ = lean_ctor_get(v___x_1152_, 0);
lean_inc(v_a_1153_);
lean_dec_ref_known(v___x_1152_, 1);
v___x_1154_ = l_Array_append___redArg(v_b_1141_, v_a_1153_);
lean_dec(v_a_1153_);
v_snd_1145_ = v___x_1154_;
goto v___jp_1144_;
}
else
{
lean_dec_ref_known(v___x_1152_, 1);
v_snd_1145_ = v_b_1141_;
goto v___jp_1144_;
}
}
v___jp_1144_:
{
size_t v___x_1146_; size_t v___x_1147_; 
v___x_1146_ = ((size_t)1ULL);
v___x_1147_ = lean_usize_add(v_i_1140_, v___x_1146_);
v_i_1140_ = v___x_1147_;
v_b_1141_ = v_snd_1145_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1___boxed(lean_object* v_params_1155_, lean_object* v_snap_1156_, lean_object* v_fst_1157_, lean_object* v_snd_1158_, lean_object* v_as_1159_, lean_object* v_sz_1160_, lean_object* v_i_1161_, lean_object* v_b_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
size_t v_sz_boxed_1165_; size_t v_i_boxed_1166_; lean_object* v_res_1167_; 
v_sz_boxed_1165_ = lean_unbox_usize(v_sz_1160_);
lean_dec(v_sz_1160_);
v_i_boxed_1166_ = lean_unbox_usize(v_i_1161_);
lean_dec(v_i_1161_);
v_res_1167_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1155_, v_snap_1156_, v_fst_1157_, v_snd_1158_, v_as_1159_, v_sz_boxed_1165_, v_i_boxed_1166_, v_b_1162_, v___y_1163_);
lean_dec_ref(v___y_1163_);
lean_dec_ref(v_as_1159_);
return v_res_1167_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1171_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__2));
v___x_1172_ = lean_unsigned_to_nat(48u);
v___x_1173_ = lean_unsigned_to_nat(185u);
v___x_1174_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__1));
v___x_1175_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__0));
v___x_1176_ = l_mkPanicMessageWithDecl(v___x_1175_, v___x_1174_, v___x_1173_, v___x_1172_, v___x_1171_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(lean_object* v___x_1177_, lean_object* v_params_1178_, lean_object* v_snap_1179_, lean_object* v_as_1180_, size_t v_sz_1181_, size_t v_i_1182_, lean_object* v_b_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v_a_1187_; lean_object* v___y_1192_; uint8_t v___x_1203_; 
v___x_1203_ = lean_usize_dec_lt(v_i_1182_, v_sz_1181_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; 
lean_dec_ref(v_snap_1179_);
lean_dec_ref(v_params_1178_);
v___x_1204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1204_, 0, v_b_1183_);
return v___x_1204_;
}
else
{
lean_object* v_a_1205_; lean_object* v_snd_1206_; 
v_a_1205_ = lean_array_uget_borrowed(v_as_1180_, v_i_1182_);
v_snd_1206_ = lean_ctor_get(v_a_1205_, 1);
if (lean_obj_tag(v_snd_1206_) == 1)
{
lean_object* v_i_1207_; 
v_i_1207_ = lean_ctor_get(v_snd_1206_, 0);
if (lean_obj_tag(v_i_1207_) == 3)
{
lean_object* v_fst_1208_; lean_object* v_i_1209_; lean_object* v_onAnyCmd_1210_; lean_object* v_onCmd_1211_; lean_object* v_out_1213_; lean_object* v___y_1214_; lean_object* v_stx_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; 
v_fst_1208_ = lean_ctor_get(v_a_1205_, 0);
v_i_1209_ = lean_ctor_get(v_i_1207_, 0);
v_onAnyCmd_1210_ = lean_ctor_get(v___x_1177_, 0);
v_onCmd_1211_ = lean_ctor_get(v___x_1177_, 1);
v_stx_1219_ = lean_ctor_get(v_i_1209_, 1);
lean_inc(v_stx_1219_);
v___x_1220_ = l_Lean_Syntax_getKind(v_stx_1219_);
v___x_1221_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_onCmd_1211_, v___x_1220_);
lean_dec(v___x_1220_);
if (lean_obj_tag(v___x_1221_) == 1)
{
lean_object* v_val_1222_; size_t v_sz_1223_; size_t v___x_1224_; lean_object* v___x_1225_; 
v_val_1222_ = lean_ctor_get(v___x_1221_, 0);
lean_inc(v_val_1222_);
lean_dec_ref_known(v___x_1221_, 1);
v_sz_1223_ = lean_array_size(v_val_1222_);
v___x_1224_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1206_);
lean_inc(v_fst_1208_);
lean_inc_ref(v_snap_1179_);
lean_inc_ref(v_params_1178_);
v___x_1225_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1178_, v_snap_1179_, v_fst_1208_, v_snd_1206_, v_val_1222_, v_sz_1223_, v___x_1224_, v_b_1183_, v___y_1184_);
lean_dec(v_val_1222_);
if (lean_obj_tag(v___x_1225_) == 0)
{
lean_object* v_a_1226_; 
v_a_1226_ = lean_ctor_get(v___x_1225_, 0);
lean_inc(v_a_1226_);
lean_dec_ref_known(v___x_1225_, 1);
v_out_1213_ = v_a_1226_;
v___y_1214_ = v___y_1184_;
goto v___jp_1212_;
}
else
{
lean_dec_ref(v_snap_1179_);
lean_dec_ref(v_params_1178_);
return v___x_1225_;
}
}
else
{
lean_dec(v___x_1221_);
v_out_1213_ = v_b_1183_;
v___y_1214_ = v___y_1184_;
goto v___jp_1212_;
}
v___jp_1212_:
{
size_t v_sz_1215_; size_t v___x_1216_; lean_object* v___x_1217_; 
v_sz_1215_ = lean_array_size(v_onAnyCmd_1210_);
v___x_1216_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1206_);
lean_inc(v_fst_1208_);
lean_inc_ref(v_snap_1179_);
lean_inc_ref(v_params_1178_);
v___x_1217_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1178_, v_snap_1179_, v_fst_1208_, v_snd_1206_, v_onAnyCmd_1210_, v_sz_1215_, v___x_1216_, v_out_1213_, v___y_1214_);
if (lean_obj_tag(v___x_1217_) == 0)
{
lean_object* v_a_1218_; 
v_a_1218_ = lean_ctor_get(v___x_1217_, 0);
lean_inc(v_a_1218_);
lean_dec_ref_known(v___x_1217_, 1);
v_a_1187_ = v_a_1218_;
goto v___jp_1186_;
}
else
{
lean_dec_ref(v_snap_1179_);
lean_dec_ref(v_params_1178_);
return v___x_1217_;
}
}
}
else
{
v___y_1192_ = v___y_1184_;
goto v___jp_1191_;
}
}
else
{
v___y_1192_ = v___y_1184_;
goto v___jp_1191_;
}
}
v___jp_1186_:
{
size_t v___x_1188_; size_t v___x_1189_; 
v___x_1188_ = ((size_t)1ULL);
v___x_1189_ = lean_usize_add(v_i_1182_, v___x_1188_);
v_i_1182_ = v___x_1189_;
v_b_1183_ = v_a_1187_;
goto _start;
}
v___jp_1191_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3);
v___x_1194_ = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v___x_1193_, v___y_1192_);
if (lean_obj_tag(v___x_1194_) == 0)
{
lean_dec_ref_known(v___x_1194_, 1);
v_a_1187_ = v_b_1183_;
goto v___jp_1186_;
}
else
{
lean_object* v_a_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1202_; 
lean_dec_ref(v_b_1183_);
lean_dec_ref(v_snap_1179_);
lean_dec_ref(v_params_1178_);
v_a_1195_ = lean_ctor_get(v___x_1194_, 0);
v_isSharedCheck_1202_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1202_ == 0)
{
v___x_1197_ = v___x_1194_;
v_isShared_1198_ = v_isSharedCheck_1202_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_a_1195_);
lean_dec(v___x_1194_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1202_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v___x_1200_; 
if (v_isShared_1198_ == 0)
{
v___x_1200_ = v___x_1197_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v_a_1195_);
v___x_1200_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
return v___x_1200_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___boxed(lean_object* v___x_1227_, lean_object* v_params_1228_, lean_object* v_snap_1229_, lean_object* v_as_1230_, lean_object* v_sz_1231_, lean_object* v_i_1232_, lean_object* v_b_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
size_t v_sz_boxed_1236_; size_t v_i_boxed_1237_; lean_object* v_res_1238_; 
v_sz_boxed_1236_ = lean_unbox_usize(v_sz_1231_);
lean_dec(v_sz_1231_);
v_i_boxed_1237_ = lean_unbox_usize(v_i_1232_);
lean_dec(v_i_1232_);
v_res_1238_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(v___x_1227_, v_params_1228_, v_snap_1229_, v_as_1230_, v_sz_boxed_1236_, v_i_boxed_1237_, v_b_1233_, v___y_1234_);
lean_dec_ref(v___y_1234_);
lean_dec_ref(v_as_1230_);
lean_dec_ref(v___x_1227_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(lean_object* v_params_1239_, lean_object* v_snap_1240_, lean_object* v___x_1241_, lean_object* v_as_1242_, size_t v_sz_1243_, size_t v_i_1244_, lean_object* v_b_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v_a_1249_; lean_object* v___y_1254_; uint8_t v___x_1265_; 
v___x_1265_ = lean_usize_dec_lt(v_i_1244_, v_sz_1243_);
if (v___x_1265_ == 0)
{
lean_object* v___x_1266_; 
lean_dec_ref(v_snap_1240_);
lean_dec_ref(v_params_1239_);
v___x_1266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1266_, 0, v_b_1245_);
return v___x_1266_;
}
else
{
lean_object* v_a_1267_; lean_object* v_snd_1268_; 
v_a_1267_ = lean_array_uget_borrowed(v_as_1242_, v_i_1244_);
v_snd_1268_ = lean_ctor_get(v_a_1267_, 1);
if (lean_obj_tag(v_snd_1268_) == 1)
{
lean_object* v_i_1269_; 
v_i_1269_ = lean_ctor_get(v_snd_1268_, 0);
if (lean_obj_tag(v_i_1269_) == 3)
{
lean_object* v_fst_1270_; lean_object* v_i_1271_; lean_object* v_onAnyCmd_1272_; lean_object* v_onCmd_1273_; lean_object* v_out_1275_; lean_object* v___y_1276_; lean_object* v_stx_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v_fst_1270_ = lean_ctor_get(v_a_1267_, 0);
v_i_1271_ = lean_ctor_get(v_i_1269_, 0);
v_onAnyCmd_1272_ = lean_ctor_get(v___x_1241_, 0);
v_onCmd_1273_ = lean_ctor_get(v___x_1241_, 1);
v_stx_1281_ = lean_ctor_get(v_i_1271_, 1);
lean_inc(v_stx_1281_);
v___x_1282_ = l_Lean_Syntax_getKind(v_stx_1281_);
v___x_1283_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_onCmd_1273_, v___x_1282_);
lean_dec(v___x_1282_);
if (lean_obj_tag(v___x_1283_) == 1)
{
lean_object* v_val_1284_; size_t v_sz_1285_; size_t v___x_1286_; lean_object* v___x_1287_; 
v_val_1284_ = lean_ctor_get(v___x_1283_, 0);
lean_inc(v_val_1284_);
lean_dec_ref_known(v___x_1283_, 1);
v_sz_1285_ = lean_array_size(v_val_1284_);
v___x_1286_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1268_);
lean_inc(v_fst_1270_);
lean_inc_ref(v_snap_1240_);
lean_inc_ref(v_params_1239_);
v___x_1287_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1239_, v_snap_1240_, v_fst_1270_, v_snd_1268_, v_val_1284_, v_sz_1285_, v___x_1286_, v_b_1245_, v___y_1246_);
lean_dec(v_val_1284_);
if (lean_obj_tag(v___x_1287_) == 0)
{
lean_object* v_a_1288_; 
v_a_1288_ = lean_ctor_get(v___x_1287_, 0);
lean_inc(v_a_1288_);
lean_dec_ref_known(v___x_1287_, 1);
v_out_1275_ = v_a_1288_;
v___y_1276_ = v___y_1246_;
goto v___jp_1274_;
}
else
{
lean_dec_ref(v_snap_1240_);
lean_dec_ref(v_params_1239_);
return v___x_1287_;
}
}
else
{
lean_dec(v___x_1283_);
v_out_1275_ = v_b_1245_;
v___y_1276_ = v___y_1246_;
goto v___jp_1274_;
}
v___jp_1274_:
{
size_t v_sz_1277_; size_t v___x_1278_; lean_object* v___x_1279_; 
v_sz_1277_ = lean_array_size(v_onAnyCmd_1272_);
v___x_1278_ = ((size_t)0ULL);
lean_inc_ref(v_snd_1268_);
lean_inc(v_fst_1270_);
lean_inc_ref(v_snap_1240_);
lean_inc_ref(v_params_1239_);
v___x_1279_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__1(v_params_1239_, v_snap_1240_, v_fst_1270_, v_snd_1268_, v_onAnyCmd_1272_, v_sz_1277_, v___x_1278_, v_out_1275_, v___y_1276_);
if (lean_obj_tag(v___x_1279_) == 0)
{
lean_object* v_a_1280_; 
v_a_1280_ = lean_ctor_get(v___x_1279_, 0);
lean_inc(v_a_1280_);
lean_dec_ref_known(v___x_1279_, 1);
v_a_1249_ = v_a_1280_;
goto v___jp_1248_;
}
else
{
lean_dec_ref(v_snap_1240_);
lean_dec_ref(v_params_1239_);
return v___x_1279_;
}
}
}
else
{
v___y_1254_ = v___y_1246_;
goto v___jp_1253_;
}
}
else
{
v___y_1254_ = v___y_1246_;
goto v___jp_1253_;
}
}
v___jp_1248_:
{
size_t v___x_1250_; size_t v___x_1251_; lean_object* v___x_1252_; 
v___x_1250_ = ((size_t)1ULL);
v___x_1251_ = lean_usize_add(v_i_1244_, v___x_1250_);
v___x_1252_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2(v___x_1241_, v_params_1239_, v_snap_1240_, v_as_1242_, v_sz_1243_, v___x_1251_, v_a_1249_, v___y_1246_);
return v___x_1252_;
}
v___jp_1253_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1255_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2_spec__2___closed__3);
v___x_1256_ = l_panic___at___00Lean_CodeAction_cmdCodeActionProvider_spec__0(v___x_1255_, v___y_1254_);
if (lean_obj_tag(v___x_1256_) == 0)
{
lean_dec_ref_known(v___x_1256_, 1);
v_a_1249_ = v_b_1245_;
goto v___jp_1248_;
}
else
{
lean_object* v_a_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1264_; 
lean_dec_ref(v_b_1245_);
lean_dec_ref(v_snap_1240_);
lean_dec_ref(v_params_1239_);
v_a_1257_ = lean_ctor_get(v___x_1256_, 0);
v_isSharedCheck_1264_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1264_ == 0)
{
v___x_1259_ = v___x_1256_;
v_isShared_1260_ = v_isSharedCheck_1264_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_a_1257_);
lean_dec(v___x_1256_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1264_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1262_; 
if (v_isShared_1260_ == 0)
{
v___x_1262_ = v___x_1259_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_a_1257_);
v___x_1262_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
return v___x_1262_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2___boxed(lean_object* v_params_1289_, lean_object* v_snap_1290_, lean_object* v___x_1291_, lean_object* v_as_1292_, lean_object* v_sz_1293_, lean_object* v_i_1294_, lean_object* v_b_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
size_t v_sz_boxed_1298_; size_t v_i_boxed_1299_; lean_object* v_res_1300_; 
v_sz_boxed_1298_ = lean_unbox_usize(v_sz_1293_);
lean_dec(v_sz_1293_);
v_i_boxed_1299_ = lean_unbox_usize(v_i_1294_);
lean_dec(v_i_1294_);
v_res_1300_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(v_params_1289_, v_snap_1290_, v___x_1291_, v_as_1292_, v_sz_boxed_1298_, v_i_boxed_1299_, v_b_1295_, v___y_1296_);
lean_dec_ref(v___y_1296_);
lean_dec_ref(v_as_1292_);
lean_dec_ref(v___x_1291_);
return v_res_1300_;
}
}
static lean_object* _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__0(void){
_start:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1301_ = l_Lean_CodeAction_instInhabitedCommandCodeActions_default;
v___x_1302_ = lean_obj_once(&l_Lean_CodeAction_holeCodeActionProvider___closed__0, &l_Lean_CodeAction_holeCodeActionProvider___closed__0_once, _init_l_Lean_CodeAction_holeCodeActionProvider___closed__0);
v___x_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
lean_ctor_set(v___x_1303_, 1, v___x_1301_);
return v___x_1303_;
}
}
static lean_object* _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__1(void){
_start:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1304_ = lean_obj_once(&l_Lean_CodeAction_cmdCodeActionProvider___closed__0, &l_Lean_CodeAction_cmdCodeActionProvider___closed__0_once, _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__0);
v___x_1305_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1304_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider(lean_object* v_params_1308_, lean_object* v_snap_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v___x_1312_; lean_object* v_a_1313_; lean_object* v_toEditableDocumentCore_1314_; lean_object* v_meta_1315_; lean_object* v_range_1316_; lean_object* v_text_1317_; lean_object* v_start_1318_; lean_object* v_end_1319_; lean_object* v___x_1320_; lean_object* v_toEnvExtension_1321_; lean_object* v_asyncMode_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; uint8_t v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v_state_1328_; lean_object* v_snd_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___f_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; size_t v_sz_1336_; size_t v___x_1337_; lean_object* v___x_1338_; 
v___x_1312_ = l_Lean_Server_RequestM_readDoc___at___00Lean_CodeAction_holeCodeActionProvider_spec__0(v_a_1310_);
v_a_1313_ = lean_ctor_get(v___x_1312_, 0);
lean_inc(v_a_1313_);
lean_dec_ref(v___x_1312_);
v_toEditableDocumentCore_1314_ = lean_ctor_get(v_a_1313_, 0);
lean_inc_ref(v_toEditableDocumentCore_1314_);
lean_dec(v_a_1313_);
v_meta_1315_ = lean_ctor_get(v_toEditableDocumentCore_1314_, 0);
lean_inc_ref(v_meta_1315_);
lean_dec_ref(v_toEditableDocumentCore_1314_);
v_range_1316_ = lean_ctor_get(v_params_1308_, 3);
v_text_1317_ = lean_ctor_get(v_meta_1315_, 3);
lean_inc_ref(v_text_1317_);
lean_dec_ref(v_meta_1315_);
v_start_1318_ = lean_ctor_get(v_range_1316_, 0);
v_end_1319_ = lean_ctor_get(v_range_1316_, 1);
v___x_1320_ = l_Lean_CodeAction_cmdCodeActionExt;
v_toEnvExtension_1321_ = lean_ctor_get(v___x_1320_, 0);
v_asyncMode_1322_ = lean_ctor_get(v_toEnvExtension_1321_, 2);
v___x_1323_ = l_Lean_Server_Snapshots_Snapshot_env(v_snap_1309_);
v___x_1324_ = lean_box(0);
v___x_1325_ = 0;
v___x_1326_ = lean_obj_once(&l_Lean_CodeAction_cmdCodeActionProvider___closed__1, &l_Lean_CodeAction_cmdCodeActionProvider___closed__1_once, _init_l_Lean_CodeAction_cmdCodeActionProvider___closed__1);
v___x_1327_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1326_, v_toEnvExtension_1321_, v___x_1323_, v_asyncMode_1322_, v___x_1324_, v___x_1325_);
lean_dec_ref(v___x_1323_);
v_state_1328_ = lean_ctor_get(v___x_1327_, 1);
lean_inc(v_state_1328_);
lean_dec(v___x_1327_);
v_snd_1329_ = lean_ctor_get(v_state_1328_, 1);
lean_inc(v_snd_1329_);
lean_dec(v_state_1328_);
lean_inc_ref(v_start_1318_);
v___x_1330_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1317_, v_start_1318_);
lean_inc_ref(v_end_1319_);
v___x_1331_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1317_, v_end_1319_);
lean_dec_ref(v_text_1317_);
v___f_1332_ = lean_alloc_closure((void*)(l_Lean_CodeAction_cmdCodeActionProvider___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1332_, 0, v___x_1331_);
lean_closure_set(v___f_1332_, 1, v___x_1330_);
v___x_1333_ = ((lean_object*)(l_Lean_CodeAction_cmdCodeActionProvider___closed__2));
lean_inc_ref(v_snap_1309_);
v___x_1334_ = l_Lean_Server_Snapshots_Snapshot_infoTree(v_snap_1309_);
v___x_1335_ = l_Lean_Elab_InfoTree_foldInfoTree___redArg(v___x_1333_, v___f_1332_, v___x_1334_);
v_sz_1336_ = lean_array_size(v___x_1335_);
v___x_1337_ = ((size_t)0ULL);
v___x_1338_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_CodeAction_cmdCodeActionProvider_spec__2(v_params_1308_, v_snap_1309_, v_snd_1329_, v___x_1335_, v_sz_1336_, v___x_1337_, v___x_1333_, v_a_1310_);
lean_dec(v___x_1335_);
lean_dec(v_snd_1329_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_Lean_CodeAction_cmdCodeActionProvider___boxed(lean_object* v_params_1339_, lean_object* v_snap_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_){
_start:
{
lean_object* v_res_1343_; 
v_res_1343_ = l_Lean_CodeAction_cmdCodeActionProvider(v_params_1339_, v_snap_1340_, v_a_1341_);
lean_dec_ref(v_a_1341_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1(){
_start:
{
lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1350_ = ((lean_object*)(l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___closed__1));
v___x_1351_ = lean_alloc_closure((void*)(l_Lean_CodeAction_cmdCodeActionProvider___boxed), 4, 0);
v___x_1352_ = l_Lean_Server_addBuiltinCodeActionProvider(v___x_1350_, v___x_1351_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1___boxed(lean_object* v_a_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l___private_Lean_Server_CodeActions_Provider_0__Lean_CodeAction_cmdCodeActionProvider___regBuiltin_Lean_CodeAction_cmdCodeActionProvider__1();
return v_res_1354_;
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
