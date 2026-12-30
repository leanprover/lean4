// Lean compiler output
// Module: Lean.Elab.Open
// Imports: public import Lean.Elab.Util public import Lean.Parser.Command meta import Lean.Parser.Command public import Lean.Linter.AmbiguousOpen public import Lean.Linter.Deprecated import Init.Omega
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
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_ST_Prim_Ref_modifyGetUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_addConstInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_forIn_x27_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_activateScoped___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadEnvOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadRefOfMonadLiftOfMonadFunctor___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instMonadLogOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instMonadOptionsOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_StateRefT_x27_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Elab_throwErrorWithNestedErrors___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Elab_throwUnsupportedSyntax___redArg(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Linter_checkAmbiguousOpen___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_resolveUniqueNamespace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_resolveNamespace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Option_bind(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadOption___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instFunctorOption___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadOption___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Option_map(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_instMonadOption___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadOption___lam__0(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId___boxed(lean_object*);
lean_object* l_Lean_Elab_instMonadInfoTreeOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Linter_mkReplacementHint___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_Name_getNumParts(lean_object*);
lean_object* l_List_range(lean_object*);
struct lean_results_1 l_Lean_Linter_checkDeprecatedAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__0 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__0_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__1 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__1_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__2 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__2_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__3 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__3_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__4 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__4_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__5 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__5_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__6 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__6_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__0_value),((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__1_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__7 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__7_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__7_value),((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__2_value),((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__3_value),((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__4_value),((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__5_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__8 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__8_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__8_value),((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__6_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__9 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__9_value;
static const lean_string_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ambiguous identifier `"};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__10 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__10_value;
static lean_once_cell_t l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__11;
static const lean_string_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "`, possible interpretations: "};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__12 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__12_value;
static lean_once_cell_t l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__13;
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__14 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__14_value;
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "failed to open"};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__0 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__0_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__0_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__1 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__1_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__1_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__2 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__0_value;
static const lean_array_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__1_value),((lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__7(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "openRenamingItem"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9___closed__0 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__16___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__17___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__18___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__19(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__23___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__24___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__26___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__31(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__31___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__32(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__32___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__33(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__33___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__36(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__35(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__34(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__34___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__37(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__37___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__40(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__40___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__38(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__38___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "openScoped"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__0 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__0_value;
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "openOnly"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__1 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__1_value;
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "openHiding"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__2 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__2_value;
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "openRenaming"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__3 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__3_value;
static const lean_array_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__4 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__4_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___boxed__const__1 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___boxed__const__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__39(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__0 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__0_value;
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__1 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__1_value;
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__2 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__2_value;
static const lean_string_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "openSimple"};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__3 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__3_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__3_value),LEAN_SCALAR_PTR_LITERAL(171, 238, 134, 92, 162, 110, 43, 67)}};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__42(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__42___boxed(lean_object**);
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadOption___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__0_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadOption___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__1_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadOption___lam__2___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__2_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadOption___lam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__3_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instFunctorOption___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__4_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Option_map, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__5_value),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__4_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__6_value),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__0_value),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__1_value),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__2_value),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__3_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__7_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Option_bind, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__7_value),((lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__8_value)}};
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__9_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_TSyntax_getId___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__10 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__10_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__11_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__12 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__12_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__13 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__13_value;
static const lean_closure_object l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__14 = (const lean_object*)&l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__14_value;
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_OpenDecl_checkDeprecatedOpenedName_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_OpenDecl_checkDeprecatedOpenedName_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__0(lean_object* v_inst_1_, lean_object* v_____do__lift_2_, lean_object* v___y_3_){
_start:
{
lean_object* v_toApplicative_4_; lean_object* v_currNamespace_5_; lean_object* v_toPure_6_; lean_object* v___x_7_; 
v_toApplicative_4_ = lean_ctor_get(v_inst_1_, 0);
lean_inc_ref(v_toApplicative_4_);
lean_dec_ref(v_inst_1_);
v_currNamespace_5_ = lean_ctor_get(v_____do__lift_2_, 1);
lean_inc(v_currNamespace_5_);
lean_dec_ref(v_____do__lift_2_);
v_toPure_6_ = lean_ctor_get(v_toApplicative_4_, 1);
lean_inc(v_toPure_6_);
lean_dec_ref(v_toApplicative_4_);
v___x_7_ = lean_apply_2(v_toPure_6_, lean_box(0), v_currNamespace_5_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__0___boxed(lean_object* v_inst_8_, lean_object* v_____do__lift_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__0(v_inst_8_, v_____do__lift_9_, v___y_10_);
lean_dec(v___y_10_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__1(lean_object* v_inst_12_, lean_object* v_____do__lift_13_, lean_object* v___y_14_){
_start:
{
lean_object* v_toApplicative_15_; lean_object* v_openDecls_16_; lean_object* v_toPure_17_; lean_object* v___x_18_; 
v_toApplicative_15_ = lean_ctor_get(v_inst_12_, 0);
lean_inc_ref(v_toApplicative_15_);
lean_dec_ref(v_inst_12_);
v_openDecls_16_ = lean_ctor_get(v_____do__lift_13_, 0);
lean_inc(v_openDecls_16_);
lean_dec_ref(v_____do__lift_13_);
v_toPure_17_ = lean_ctor_get(v_toApplicative_15_, 1);
lean_inc(v_toPure_17_);
lean_dec_ref(v_toApplicative_15_);
v___x_18_ = lean_apply_2(v_toPure_17_, lean_box(0), v_openDecls_16_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__1___boxed(lean_object* v_inst_19_, lean_object* v_____do__lift_20_, lean_object* v___y_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__1(v_inst_19_, v_____do__lift_20_, v___y_21_);
lean_dec(v___y_21_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg(lean_object* v_inst_23_, lean_object* v_inst_24_){
_start:
{
lean_object* v___f_25_; lean_object* v___f_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
lean_inc_ref_n(v_inst_23_, 3);
v___f_25_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_25_, 0, v_inst_23_);
v___f_26_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_26_, 0, v_inst_23_);
v___x_27_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_27_, 0, lean_box(0));
lean_closure_set(v___x_27_, 1, lean_box(0));
lean_closure_set(v___x_27_, 2, lean_box(0));
lean_closure_set(v___x_27_, 3, v_inst_24_);
lean_inc_ref(v___x_27_);
v___x_28_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_28_, 0, lean_box(0));
lean_closure_set(v___x_28_, 1, lean_box(0));
lean_closure_set(v___x_28_, 2, v_inst_23_);
lean_closure_set(v___x_28_, 3, lean_box(0));
lean_closure_set(v___x_28_, 4, lean_box(0));
lean_closure_set(v___x_28_, 5, v___x_27_);
lean_closure_set(v___x_28_, 6, v___f_25_);
v___x_29_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_29_, 0, lean_box(0));
lean_closure_set(v___x_29_, 1, lean_box(0));
lean_closure_set(v___x_29_, 2, v_inst_23_);
lean_closure_set(v___x_29_, 3, lean_box(0));
lean_closure_set(v___x_29_, 4, lean_box(0));
lean_closure_set(v___x_29_, 5, v___x_27_);
lean_closure_set(v___x_29_, 6, v___f_26_);
v___x_30_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_30_, 0, v___x_28_);
lean_ctor_set(v___x_30_, 1, v___x_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_instMonadResolveNameM(lean_object* v_m_31_, lean_object* v_inst_32_, lean_object* v_inst_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg(v_inst_32_, v_inst_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg___lam__0(lean_object* v_idStx_35_, lean_object* v_withRef_36_, lean_object* v___x_37_, lean_object* v_oldRef_38_){
_start:
{
lean_object* v_ref_39_; lean_object* v___x_40_; 
v_ref_39_ = l_Lean_replaceRef(v_idStx_35_, v_oldRef_38_);
v___x_40_ = lean_apply_3(v_withRef_36_, lean_box(0), v_ref_39_, v___x_37_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg___lam__0___boxed(lean_object* v_idStx_41_, lean_object* v_withRef_42_, lean_object* v___x_43_, lean_object* v_oldRef_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l_Lean_Elab_OpenDecl_resolveId___redArg___lam__0(v_idStx_41_, v_withRef_42_, v___x_43_, v_oldRef_44_);
lean_dec(v_oldRef_44_);
lean_dec(v_idStx_41_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg___lam__1(lean_object* v_declName_46_, lean_object* v_inst_47_, lean_object* v_inst_48_, lean_object* v_inst_49_, lean_object* v_inst_50_, lean_object* v_inst_51_, lean_object* v_inst_52_, lean_object* v_inst_53_, lean_object* v___x_54_, lean_object* v_idStx_55_, lean_object* v_toBind_56_, lean_object* v_toPure_57_, lean_object* v_____do__lift_58_){
_start:
{
uint8_t v___x_59_; uint8_t v___x_60_; 
v___x_59_ = 1;
v___x_60_ = l_Lean_Environment_contains(v_____do__lift_58_, v_declName_46_, v___x_59_);
if (v___x_60_ == 0)
{
lean_object* v_getRef_61_; lean_object* v_withRef_62_; lean_object* v___x_63_; lean_object* v___f_64_; lean_object* v___x_65_; 
lean_dec(v_toPure_57_);
v_getRef_61_ = lean_ctor_get(v_inst_47_, 0);
lean_inc(v_getRef_61_);
v_withRef_62_ = lean_ctor_get(v_inst_47_, 1);
lean_inc(v_withRef_62_);
lean_dec_ref(v_inst_47_);
v___x_63_ = l_Lean_resolveGlobalConstNoOverloadCore___redArg(v_inst_48_, v_inst_49_, v_inst_50_, v_inst_51_, v_inst_52_, v_inst_53_, v___x_54_, v_declName_46_);
v___f_64_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveId___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_64_, 0, v_idStx_55_);
lean_closure_set(v___f_64_, 1, v_withRef_62_);
lean_closure_set(v___f_64_, 2, v___x_63_);
v___x_65_ = lean_apply_4(v_toBind_56_, lean_box(0), lean_box(0), v_getRef_61_, v___f_64_);
return v___x_65_;
}
else
{
lean_object* v___x_66_; 
lean_dec(v_toBind_56_);
lean_dec(v_idStx_55_);
lean_dec_ref(v___x_54_);
lean_dec(v_inst_53_);
lean_dec_ref(v_inst_52_);
lean_dec_ref(v_inst_51_);
lean_dec_ref(v_inst_50_);
lean_dec_ref(v_inst_49_);
lean_dec_ref(v_inst_48_);
lean_dec_ref(v_inst_47_);
v___x_66_ = lean_apply_2(v_toPure_57_, lean_box(0), v_declName_46_);
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg___lam__1___boxed(lean_object* v_declName_67_, lean_object* v_inst_68_, lean_object* v_inst_69_, lean_object* v_inst_70_, lean_object* v_inst_71_, lean_object* v_inst_72_, lean_object* v_inst_73_, lean_object* v_inst_74_, lean_object* v___x_75_, lean_object* v_idStx_76_, lean_object* v_toBind_77_, lean_object* v_toPure_78_, lean_object* v_____do__lift_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = l_Lean_Elab_OpenDecl_resolveId___redArg___lam__1(v_declName_67_, v_inst_68_, v_inst_69_, v_inst_70_, v_inst_71_, v_inst_72_, v_inst_73_, v_inst_74_, v___x_75_, v_idStx_76_, v_toBind_77_, v_toPure_78_, v_____do__lift_79_);
lean_dec_ref(v_____do__lift_79_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId___redArg(lean_object* v_inst_81_, lean_object* v_inst_82_, lean_object* v_inst_83_, lean_object* v_inst_84_, lean_object* v_inst_85_, lean_object* v_inst_86_, lean_object* v_inst_87_, lean_object* v_inst_88_, lean_object* v_inst_89_, lean_object* v_ns_90_, lean_object* v_idStx_91_){
_start:
{
lean_object* v_toApplicative_92_; lean_object* v_toBind_93_; lean_object* v_getEnv_94_; lean_object* v___x_95_; lean_object* v_toPure_96_; lean_object* v___x_97_; lean_object* v_declName_98_; lean_object* v___f_99_; lean_object* v___x_100_; 
v_toApplicative_92_ = lean_ctor_get(v_inst_81_, 0);
v_toBind_93_ = lean_ctor_get(v_inst_81_, 1);
lean_inc_n(v_toBind_93_, 2);
v_getEnv_94_ = lean_ctor_get(v_inst_82_, 0);
lean_inc(v_getEnv_94_);
lean_inc_ref(v_inst_84_);
v___x_95_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_95_, 0, v_inst_83_);
lean_ctor_set(v___x_95_, 1, v_inst_84_);
lean_ctor_set(v___x_95_, 2, v_inst_85_);
v_toPure_96_ = lean_ctor_get(v_toApplicative_92_, 1);
lean_inc(v_toPure_96_);
v___x_97_ = l_Lean_Syntax_getId(v_idStx_91_);
v_declName_98_ = l_Lean_Name_append(v_ns_90_, v___x_97_);
v___f_99_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveId___redArg___lam__1___boxed), 13, 12);
lean_closure_set(v___f_99_, 0, v_declName_98_);
lean_closure_set(v___f_99_, 1, v_inst_84_);
lean_closure_set(v___f_99_, 2, v_inst_81_);
lean_closure_set(v___f_99_, 3, v_inst_89_);
lean_closure_set(v___f_99_, 4, v_inst_82_);
lean_closure_set(v___f_99_, 5, v_inst_88_);
lean_closure_set(v___f_99_, 6, v_inst_87_);
lean_closure_set(v___f_99_, 7, v_inst_86_);
lean_closure_set(v___f_99_, 8, v___x_95_);
lean_closure_set(v___f_99_, 9, v_idStx_91_);
lean_closure_set(v___f_99_, 10, v_toBind_93_);
lean_closure_set(v___f_99_, 11, v_toPure_96_);
v___x_100_ = lean_apply_4(v_toBind_93_, lean_box(0), lean_box(0), v_getEnv_94_, v___f_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveId(lean_object* v_m_101_, lean_object* v_inst_102_, lean_object* v_inst_103_, lean_object* v_inst_104_, lean_object* v_inst_105_, lean_object* v_inst_106_, lean_object* v_inst_107_, lean_object* v_inst_108_, lean_object* v_inst_109_, lean_object* v_inst_110_, lean_object* v_ns_111_, lean_object* v_idStx_112_){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_Lean_Elab_OpenDecl_resolveId___redArg(v_inst_102_, v_inst_103_, v_inst_104_, v_inst_105_, v_inst_106_, v_inst_107_, v_inst_108_, v_inst_109_, v_inst_110_, v_ns_111_, v_idStx_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg___lam__0(lean_object* v_decl_114_, lean_object* v_s_115_){
_start:
{
lean_object* v_openDecls_116_; lean_object* v_currNamespace_117_; lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_127_; 
v_openDecls_116_ = lean_ctor_get(v_s_115_, 0);
v_currNamespace_117_ = lean_ctor_get(v_s_115_, 1);
v_isSharedCheck_127_ = !lean_is_exclusive(v_s_115_);
if (v_isSharedCheck_127_ == 0)
{
v___x_119_ = v_s_115_;
v_isShared_120_ = v_isSharedCheck_127_;
goto v_resetjp_118_;
}
else
{
lean_inc(v_currNamespace_117_);
lean_inc(v_openDecls_116_);
lean_dec(v_s_115_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_127_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_124_; 
v___x_121_ = lean_box(0);
v___x_122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_122_, 0, v_decl_114_);
lean_ctor_set(v___x_122_, 1, v_openDecls_116_);
if (v_isShared_120_ == 0)
{
lean_ctor_set(v___x_119_, 0, v___x_122_);
v___x_124_ = v___x_119_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v___x_122_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v_currNamespace_117_);
v___x_124_ = v_reuseFailAlloc_126_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
lean_object* v___x_125_; 
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_121_);
lean_ctor_set(v___x_125_, 1, v___x_124_);
return v___x_125_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg(lean_object* v_inst_128_, lean_object* v_decl_129_, lean_object* v_a_130_){
_start:
{
lean_object* v___f_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___f_131_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg___lam__0), 2, 1);
lean_closure_set(v___f_131_, 0, v_decl_129_);
lean_inc(v_a_130_);
v___x_132_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_132_, 0, lean_box(0));
lean_closure_set(v___x_132_, 1, lean_box(0));
lean_closure_set(v___x_132_, 2, lean_box(0));
lean_closure_set(v___x_132_, 3, v_a_130_);
lean_closure_set(v___x_132_, 4, v___f_131_);
v___x_133_ = lean_apply_2(v_inst_128_, lean_box(0), v___x_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg___boxed(lean_object* v_inst_134_, lean_object* v_decl_135_, lean_object* v_a_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg(v_inst_134_, v_decl_135_, v_a_136_);
lean_dec(v_a_136_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl(lean_object* v_m_138_, lean_object* v_inst_139_, lean_object* v_decl_140_, lean_object* v_a_141_){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg(v_inst_139_, v_decl_140_, v_a_141_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___boxed(lean_object* v_m_143_, lean_object* v_inst_144_, lean_object* v_decl_145_, lean_object* v_a_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl(v_m_143_, v_inst_144_, v_decl_145_, v_a_146_);
lean_dec(v_a_146_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__0(lean_object* v_x_148_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = lean_box(0);
v___x_150_ = l_Lean_mkConst(v_x_148_, v___x_149_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__1(lean_object* v_toPure_151_, lean_object* v_p_152_){
_start:
{
lean_object* v_snd_153_; lean_object* v_fst_154_; lean_object* v_snd_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_164_; 
v_snd_153_ = lean_ctor_get(v_p_152_, 1);
lean_inc(v_snd_153_);
lean_dec_ref(v_p_152_);
v_fst_154_ = lean_ctor_get(v_snd_153_, 0);
v_snd_155_ = lean_ctor_get(v_snd_153_, 1);
v_isSharedCheck_164_ = !lean_is_exclusive(v_snd_153_);
if (v_isSharedCheck_164_ == 0)
{
v___x_157_ = v_snd_153_;
v_isShared_158_ = v_isSharedCheck_164_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_snd_155_);
lean_inc(v_fst_154_);
lean_dec(v_snd_153_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_164_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_160_; 
if (v_isShared_158_ == 0)
{
v___x_160_ = v___x_157_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_fst_154_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_snd_155_);
v___x_160_ = v_reuseFailAlloc_163_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_161_, 0, v___x_160_);
v___x_162_ = lean_apply_2(v_toPure_151_, lean_box(0), v___x_161_);
return v___x_162_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__2(lean_object* v_snd_165_, lean_object* v_fst_166_, lean_object* v_toPure_167_, lean_object* v_declName_168_){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_169_ = lean_array_push(v_snd_165_, v_declName_168_);
v___x_170_ = lean_box(0);
v___x_171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_171_, 0, v_fst_166_);
lean_ctor_set(v___x_171_, 1, v___x_169_);
v___x_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_172_, 0, v___x_170_);
lean_ctor_set(v___x_172_, 1, v___x_171_);
v___x_173_ = lean_apply_2(v_toPure_167_, lean_box(0), v___x_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__3(lean_object* v_fst_174_, lean_object* v_snd_175_, lean_object* v_toPure_176_, lean_object* v_ex_177_){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_178_ = lean_array_push(v_fst_174_, v_ex_177_);
v___x_179_ = lean_box(0);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v___x_178_);
lean_ctor_set(v___x_180_, 1, v_snd_175_);
v___x_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_179_);
lean_ctor_set(v___x_181_, 1, v___x_180_);
v___x_182_ = lean_apply_2(v_toPure_176_, lean_box(0), v___x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__4(lean_object* v_inst_183_, lean_object* v_toPure_184_, lean_object* v_inst_185_, lean_object* v_inst_186_, lean_object* v_inst_187_, lean_object* v_inst_188_, lean_object* v_inst_189_, lean_object* v_inst_190_, lean_object* v_inst_191_, lean_object* v_inst_192_, lean_object* v_idStx_193_, lean_object* v_toBind_194_, lean_object* v___f_195_, lean_object* v_a_196_, lean_object* v_x_197_, lean_object* v___y_198_){
_start:
{
lean_object* v_fst_199_; lean_object* v_snd_200_; lean_object* v_tryCatch_201_; lean_object* v___f_202_; lean_object* v___f_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v_fst_199_ = lean_ctor_get(v___y_198_, 0);
lean_inc_n(v_fst_199_, 2);
v_snd_200_ = lean_ctor_get(v___y_198_, 1);
lean_inc_n(v_snd_200_, 2);
lean_dec_ref(v___y_198_);
v_tryCatch_201_ = lean_ctor_get(v_inst_183_, 1);
lean_inc(v_tryCatch_201_);
lean_inc(v_toPure_184_);
v___f_202_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__2), 4, 3);
lean_closure_set(v___f_202_, 0, v_snd_200_);
lean_closure_set(v___f_202_, 1, v_fst_199_);
lean_closure_set(v___f_202_, 2, v_toPure_184_);
v___f_203_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__3), 4, 3);
lean_closure_set(v___f_203_, 0, v_fst_199_);
lean_closure_set(v___f_203_, 1, v_snd_200_);
lean_closure_set(v___f_203_, 2, v_toPure_184_);
v___x_204_ = l_Lean_Elab_OpenDecl_resolveId___redArg(v_inst_185_, v_inst_186_, v_inst_183_, v_inst_187_, v_inst_188_, v_inst_189_, v_inst_190_, v_inst_191_, v_inst_192_, v_a_196_, v_idStx_193_);
lean_inc(v_toBind_194_);
v___x_205_ = lean_apply_4(v_toBind_194_, lean_box(0), lean_box(0), v___x_204_, v___f_202_);
v___x_206_ = lean_apply_3(v_tryCatch_201_, lean_box(0), v___x_205_, v___f_203_);
v___x_207_ = lean_apply_4(v_toBind_194_, lean_box(0), lean_box(0), v___x_206_, v___f_195_);
return v___x_207_;
}
}
static lean_object* _init_l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__11(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__10));
v___x_229_ = l_Lean_stringToMessageData(v___x_228_);
return v___x_229_;
}
}
static lean_object* _init_l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__13(void){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_231_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__12));
v___x_232_ = l_Lean_stringToMessageData(v___x_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6(lean_object* v_snd_234_, lean_object* v_inst_235_, lean_object* v_idStx_236_, lean_object* v___f_237_, lean_object* v_inst_238_, lean_object* v___x_239_, lean_object* v_toBind_240_, lean_object* v___x_241_, lean_object* v_toPure_242_, lean_object* v_____r_243_){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; uint8_t v___x_246_; 
v___x_244_ = lean_array_get_size(v_snd_234_);
v___x_245_ = lean_unsigned_to_nat(1u);
v___x_246_ = lean_nat_dec_eq(v___x_244_, v___x_245_);
if (v___x_246_ == 0)
{
lean_object* v___x_247_; lean_object* v_getRef_248_; lean_object* v_withRef_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_273_; 
lean_dec(v_toPure_242_);
v___x_247_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__9));
v_getRef_248_ = lean_ctor_get(v_inst_235_, 0);
v_withRef_249_ = lean_ctor_get(v_inst_235_, 1);
v_isSharedCheck_273_ = !lean_is_exclusive(v_inst_235_);
if (v_isSharedCheck_273_ == 0)
{
v___x_251_ = v_inst_235_;
v_isShared_252_ = v_isSharedCheck_273_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_withRef_249_);
lean_inc(v_getRef_248_);
lean_dec(v_inst_235_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_273_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
size_t v_sz_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_258_; 
v_sz_253_ = lean_array_size(v_snd_234_);
v___x_254_ = lean_obj_once(&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__11, &l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__11_once, _init_l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__11);
v___x_255_ = l_Lean_Syntax_getId(v_idStx_236_);
v___x_256_ = l_Lean_MessageData_ofName(v___x_255_);
if (v_isShared_252_ == 0)
{
lean_ctor_set_tag(v___x_251_, 8);
lean_ctor_set(v___x_251_, 1, v___x_256_);
lean_ctor_set(v___x_251_, 0, v___x_254_);
v___x_258_ = v___x_251_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v___x_256_);
v___x_258_ = v_reuseFailAlloc_272_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
lean_object* v___x_259_; lean_object* v___x_260_; size_t v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___f_270_; lean_object* v___x_271_; 
v___x_259_ = lean_obj_once(&l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__13, &l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__13_once, _init_l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__13);
v___x_260_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_258_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
v___x_261_ = ((size_t)0ULL);
v___x_262_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_247_, v___f_237_, v_sz_253_, v___x_261_, v_snd_234_);
v___x_263_ = lean_array_to_list(v___x_262_);
v___x_264_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__14));
v___x_265_ = lean_box(0);
v___x_266_ = l_List_mapTR_loop___redArg(v___x_264_, v___x_263_, v___x_265_);
v___x_267_ = l_Lean_MessageData_ofList(v___x_266_);
v___x_268_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_268_, 0, v___x_260_);
lean_ctor_set(v___x_268_, 1, v___x_267_);
v___x_269_ = l_Lean_throwError___redArg(v_inst_238_, v___x_239_, v___x_268_);
v___f_270_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveId___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_270_, 0, v_idStx_236_);
lean_closure_set(v___f_270_, 1, v_withRef_249_);
lean_closure_set(v___f_270_, 2, v___x_269_);
v___x_271_ = lean_apply_4(v_toBind_240_, lean_box(0), lean_box(0), v_getRef_248_, v___f_270_);
return v___x_271_;
}
}
}
else
{
lean_object* v___x_274_; lean_object* v___x_275_; 
lean_dec(v_toBind_240_);
lean_dec_ref(v___x_239_);
lean_dec_ref(v_inst_238_);
lean_dec_ref(v___f_237_);
lean_dec(v_idStx_236_);
lean_dec_ref(v_inst_235_);
v___x_274_ = lean_array_fget(v_snd_234_, v___x_241_);
lean_dec(v_snd_234_);
v___x_275_ = lean_apply_2(v_toPure_242_, lean_box(0), v___x_274_);
return v___x_275_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___boxed(lean_object* v_snd_276_, lean_object* v_inst_277_, lean_object* v_idStx_278_, lean_object* v___f_279_, lean_object* v_inst_280_, lean_object* v___x_281_, lean_object* v_toBind_282_, lean_object* v___x_283_, lean_object* v_toPure_284_, lean_object* v_____r_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6(v_snd_276_, v_inst_277_, v_idStx_278_, v___f_279_, v_inst_280_, v___x_281_, v_toBind_282_, v___x_283_, v_toPure_284_, v_____r_285_);
lean_dec(v___x_283_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__5(lean_object* v___f_287_, lean_object* v_____r_288_){
_start:
{
lean_object* v___x_289_; 
v___x_289_ = lean_apply_1(v___f_287_, v_____r_288_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__7(lean_object* v_idStx_290_, lean_object* v_withRef_291_, lean_object* v___y_292_, lean_object* v_oldRef_293_){
_start:
{
lean_object* v_ref_294_; lean_object* v___x_295_; 
v_ref_294_ = l_Lean_replaceRef(v_idStx_290_, v_oldRef_293_);
v___x_295_ = lean_apply_3(v_withRef_291_, lean_box(0), v_ref_294_, v___y_292_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__7___boxed(lean_object* v_idStx_296_, lean_object* v_withRef_297_, lean_object* v___y_298_, lean_object* v_oldRef_299_){
_start:
{
lean_object* v_res_300_; 
v_res_300_ = l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__7(v_idStx_296_, v_withRef_297_, v___y_298_, v_oldRef_299_);
lean_dec(v_oldRef_299_);
lean_dec(v_idStx_296_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8(lean_object* v_inst_306_, lean_object* v_idStx_307_, lean_object* v___f_308_, lean_object* v_inst_309_, lean_object* v___x_310_, lean_object* v_toBind_311_, lean_object* v___x_312_, lean_object* v_toPure_313_, lean_object* v_nss_314_, lean_object* v_inst_315_, lean_object* v_inst_316_, lean_object* v_____s_317_){
_start:
{
lean_object* v_fst_318_; lean_object* v_snd_319_; lean_object* v___f_320_; lean_object* v___x_321_; lean_object* v___x_322_; uint8_t v___x_323_; 
v_fst_318_ = lean_ctor_get(v_____s_317_, 0);
lean_inc(v_fst_318_);
v_snd_319_ = lean_ctor_get(v_____s_317_, 1);
lean_inc_n(v_snd_319_, 2);
lean_dec_ref(v_____s_317_);
lean_inc(v_toPure_313_);
lean_inc(v___x_312_);
lean_inc(v_toBind_311_);
lean_inc_ref(v___x_310_);
lean_inc_ref(v_inst_309_);
lean_inc_ref(v___f_308_);
lean_inc(v_idStx_307_);
lean_inc_ref(v_inst_306_);
v___f_320_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___boxed), 10, 9);
lean_closure_set(v___f_320_, 0, v_snd_319_);
lean_closure_set(v___f_320_, 1, v_inst_306_);
lean_closure_set(v___f_320_, 2, v_idStx_307_);
lean_closure_set(v___f_320_, 3, v___f_308_);
lean_closure_set(v___f_320_, 4, v_inst_309_);
lean_closure_set(v___f_320_, 5, v___x_310_);
lean_closure_set(v___f_320_, 6, v_toBind_311_);
lean_closure_set(v___f_320_, 7, v___x_312_);
lean_closure_set(v___f_320_, 8, v_toPure_313_);
v___x_321_ = lean_array_get_size(v_fst_318_);
v___x_322_ = l_List_lengthTR___redArg(v_nss_314_);
v___x_323_ = lean_nat_dec_eq(v___x_321_, v___x_322_);
lean_dec(v___x_322_);
if (v___x_323_ == 0)
{
lean_object* v___x_324_; lean_object* v___x_325_; 
lean_dec_ref(v___f_320_);
lean_dec(v_fst_318_);
lean_dec_ref(v_inst_316_);
lean_dec_ref(v_inst_315_);
v___x_324_ = lean_box(0);
v___x_325_ = l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6(v_snd_319_, v_inst_306_, v_idStx_307_, v___f_308_, v_inst_309_, v___x_310_, v_toBind_311_, v___x_312_, v_toPure_313_, v___x_324_);
lean_dec(v___x_312_);
return v___x_325_;
}
else
{
lean_object* v___f_326_; lean_object* v___y_328_; lean_object* v___x_334_; uint8_t v___x_335_; 
lean_dec(v_snd_319_);
lean_dec(v_toPure_313_);
lean_dec_ref(v___f_308_);
v___f_326_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__5), 2, 1);
lean_closure_set(v___f_326_, 0, v___f_320_);
v___x_334_ = lean_unsigned_to_nat(1u);
v___x_335_ = lean_nat_dec_eq(v___x_321_, v___x_334_);
if (v___x_335_ == 0)
{
lean_object* v___x_336_; lean_object* v___x_337_; 
lean_dec_ref(v_inst_316_);
lean_dec(v___x_312_);
v___x_336_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___closed__2));
v___x_337_ = l_Lean_Elab_throwErrorWithNestedErrors___redArg(v___x_310_, v_inst_309_, v_inst_315_, v___x_336_, v_fst_318_);
v___y_328_ = v___x_337_;
goto v___jp_327_;
}
else
{
lean_object* v_throw_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
lean_dec_ref(v_inst_315_);
lean_dec_ref(v___x_310_);
lean_dec_ref(v_inst_309_);
v_throw_338_ = lean_ctor_get(v_inst_316_, 0);
lean_inc(v_throw_338_);
lean_dec_ref(v_inst_316_);
v___x_339_ = lean_array_fget(v_fst_318_, v___x_312_);
lean_dec(v___x_312_);
lean_dec(v_fst_318_);
v___x_340_ = lean_apply_2(v_throw_338_, lean_box(0), v___x_339_);
v___y_328_ = v___x_340_;
goto v___jp_327_;
}
v___jp_327_:
{
lean_object* v_getRef_329_; lean_object* v_withRef_330_; lean_object* v___f_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v_getRef_329_ = lean_ctor_get(v_inst_306_, 0);
lean_inc(v_getRef_329_);
v_withRef_330_ = lean_ctor_get(v_inst_306_, 1);
lean_inc(v_withRef_330_);
lean_dec_ref(v_inst_306_);
v___f_331_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__7___boxed), 4, 3);
lean_closure_set(v___f_331_, 0, v_idStx_307_);
lean_closure_set(v___f_331_, 1, v_withRef_330_);
lean_closure_set(v___f_331_, 2, v___y_328_);
lean_inc(v_toBind_311_);
v___x_332_ = lean_apply_4(v_toBind_311_, lean_box(0), lean_box(0), v_getRef_329_, v___f_331_);
v___x_333_ = lean_apply_4(v_toBind_311_, lean_box(0), lean_box(0), v___x_332_, v___f_326_);
return v___x_333_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___boxed(lean_object* v_inst_341_, lean_object* v_idStx_342_, lean_object* v___f_343_, lean_object* v_inst_344_, lean_object* v___x_345_, lean_object* v_toBind_346_, lean_object* v___x_347_, lean_object* v_toPure_348_, lean_object* v_nss_349_, lean_object* v_inst_350_, lean_object* v_inst_351_, lean_object* v_____s_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8(v_inst_341_, v_idStx_342_, v___f_343_, v_inst_344_, v___x_345_, v_toBind_346_, v___x_347_, v_toPure_348_, v_nss_349_, v_inst_350_, v_inst_351_, v_____s_352_);
lean_dec(v_nss_349_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg(lean_object* v_inst_359_, lean_object* v_inst_360_, lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_inst_364_, lean_object* v_inst_365_, lean_object* v_inst_366_, lean_object* v_inst_367_, lean_object* v_nss_368_, lean_object* v_idStx_369_){
_start:
{
lean_object* v_toApplicative_370_; lean_object* v_toBind_371_; lean_object* v_toPure_372_; lean_object* v___f_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___f_376_; lean_object* v___f_377_; lean_object* v___x_378_; lean_object* v___f_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v_toApplicative_370_ = lean_ctor_get(v_inst_359_, 0);
v_toBind_371_ = lean_ctor_get(v_inst_359_, 1);
lean_inc_n(v_toBind_371_, 3);
v_toPure_372_ = lean_ctor_get(v_toApplicative_370_, 1);
v___f_373_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__0));
v___x_374_ = lean_unsigned_to_nat(0u);
v___x_375_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___closed__2));
lean_inc_n(v_toPure_372_, 3);
v___f_376_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__1), 2, 1);
lean_closure_set(v___f_376_, 0, v_toPure_372_);
lean_inc(v_idStx_369_);
lean_inc_ref(v_inst_365_);
lean_inc(v_inst_363_);
lean_inc_ref_n(v_inst_362_, 2);
lean_inc_ref_n(v_inst_359_, 2);
lean_inc_ref_n(v_inst_361_, 2);
v___f_377_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__4), 16, 13);
lean_closure_set(v___f_377_, 0, v_inst_361_);
lean_closure_set(v___f_377_, 1, v_toPure_372_);
lean_closure_set(v___f_377_, 2, v_inst_359_);
lean_closure_set(v___f_377_, 3, v_inst_360_);
lean_closure_set(v___f_377_, 4, v_inst_362_);
lean_closure_set(v___f_377_, 5, v_inst_363_);
lean_closure_set(v___f_377_, 6, v_inst_364_);
lean_closure_set(v___f_377_, 7, v_inst_365_);
lean_closure_set(v___f_377_, 8, v_inst_366_);
lean_closure_set(v___f_377_, 9, v_inst_367_);
lean_closure_set(v___f_377_, 10, v_idStx_369_);
lean_closure_set(v___f_377_, 11, v_toBind_371_);
lean_closure_set(v___f_377_, 12, v___f_376_);
v___x_378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_378_, 0, v_inst_361_);
lean_ctor_set(v___x_378_, 1, v_inst_362_);
lean_ctor_set(v___x_378_, 2, v_inst_363_);
lean_inc(v_nss_368_);
v___f_379_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__8___boxed), 12, 11);
lean_closure_set(v___f_379_, 0, v_inst_362_);
lean_closure_set(v___f_379_, 1, v_idStx_369_);
lean_closure_set(v___f_379_, 2, v___f_373_);
lean_closure_set(v___f_379_, 3, v_inst_359_);
lean_closure_set(v___f_379_, 4, v___x_378_);
lean_closure_set(v___f_379_, 5, v_toBind_371_);
lean_closure_set(v___f_379_, 6, v___x_374_);
lean_closure_set(v___f_379_, 7, v_toPure_372_);
lean_closure_set(v___f_379_, 8, v_nss_368_);
lean_closure_set(v___f_379_, 9, v_inst_365_);
lean_closure_set(v___f_379_, 10, v_inst_361_);
v___x_380_ = l_List_forIn_x27_loop___redArg(v_inst_359_, v___f_377_, v_nss_368_, v___x_375_);
lean_dec(v_nss_368_);
v___x_381_ = lean_apply_4(v_toBind_371_, lean_box(0), lean_box(0), v___x_380_, v___f_379_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore(lean_object* v_m_382_, lean_object* v_inst_383_, lean_object* v_inst_384_, lean_object* v_inst_385_, lean_object* v_inst_386_, lean_object* v_inst_387_, lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_inst_390_, lean_object* v_inst_391_, lean_object* v_nss_392_, lean_object* v_idStx_393_){
_start:
{
lean_object* v___x_394_; 
v___x_394_ = l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg(v_inst_383_, v_inst_384_, v_inst_385_, v_inst_386_, v_inst_387_, v_inst_388_, v_inst_389_, v_inst_390_, v_inst_391_, v_nss_392_, v_idStx_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__0(lean_object* v_toApplicative_395_, lean_object* v_a_396_){
_start:
{
lean_object* v_openDecls_397_; lean_object* v_toPure_398_; lean_object* v___x_399_; 
v_openDecls_397_ = lean_ctor_get(v_a_396_, 0);
lean_inc(v_openDecls_397_);
lean_dec_ref(v_a_396_);
v_toPure_398_ = lean_ctor_get(v_toApplicative_395_, 1);
lean_inc(v_toPure_398_);
lean_dec_ref(v_toApplicative_395_);
v___x_399_ = lean_apply_2(v_toPure_398_, lean_box(0), v_openDecls_397_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__1(lean_object* v_inst_400_, lean_object* v_toBind_401_, lean_object* v___f_402_, lean_object* v_____r_403_, lean_object* v___y_404_){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
lean_inc(v___y_404_);
v___x_405_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_405_, 0, lean_box(0));
lean_closure_set(v___x_405_, 1, lean_box(0));
lean_closure_set(v___x_405_, 2, v___y_404_);
v___x_406_ = lean_apply_2(v_inst_400_, lean_box(0), v___x_405_);
v___x_407_ = lean_apply_4(v_toBind_401_, lean_box(0), lean_box(0), v___x_406_, v___f_402_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__1___boxed(lean_object* v_inst_408_, lean_object* v_toBind_409_, lean_object* v___f_410_, lean_object* v_____r_411_, lean_object* v___y_412_){
_start:
{
lean_object* v_res_413_; 
v_res_413_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__1(v_inst_408_, v_toBind_409_, v___f_410_, v_____r_411_, v___y_412_);
lean_dec(v___y_412_);
return v_res_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__2(lean_object* v_x_414_){
_start:
{
lean_object* v_fst_415_; 
v_fst_415_ = lean_ctor_get(v_x_414_, 0);
lean_inc(v_fst_415_);
return v_fst_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__2___boxed(lean_object* v_x_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__2(v_x_416_);
lean_dec_ref(v_x_416_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__3(lean_object* v_x_418_){
_start:
{
lean_object* v_snd_419_; 
v_snd_419_ = lean_ctor_get(v_x_418_, 1);
lean_inc(v_snd_419_);
return v_snd_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__3___boxed(lean_object* v_x_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__3(v_x_420_);
lean_dec_ref(v_x_420_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__4(lean_object* v_a_422_, lean_object* v_toPure_423_, lean_object* v_s_424_){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_425_, 0, v_a_422_);
lean_ctor_set(v___x_425_, 1, v_s_424_);
v___x_426_ = lean_apply_2(v_toPure_423_, lean_box(0), v___x_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__5(lean_object* v_toPure_427_, lean_object* v_ref_428_, lean_object* v_inst_429_, lean_object* v_toBind_430_, lean_object* v_a_431_){
_start:
{
lean_object* v___f_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___f_432_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__4), 3, 2);
lean_closure_set(v___f_432_, 0, v_a_431_);
lean_closure_set(v___f_432_, 1, v_toPure_427_);
v___x_433_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_433_, 0, lean_box(0));
lean_closure_set(v___x_433_, 1, lean_box(0));
lean_closure_set(v___x_433_, 2, v_ref_428_);
v___x_434_ = lean_apply_2(v_inst_429_, lean_box(0), v___x_433_);
v___x_435_ = lean_apply_4(v_toBind_430_, lean_box(0), lean_box(0), v___x_434_, v___f_432_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__6(lean_object* v___f_436_, lean_object* v_ref_437_, lean_object* v_a_438_){
_start:
{
lean_object* v___x_439_; 
v___x_439_ = lean_apply_2(v___f_436_, v_a_438_, v_ref_437_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__7(lean_object* v___f_440_, lean_object* v_ref_441_, lean_object* v_a_442_){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_443_ = lean_box(0);
v___x_444_ = lean_apply_2(v___f_440_, v___x_443_, v_ref_441_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9(lean_object* v___x_446_, lean_object* v___x_447_, lean_object* v___x_448_, lean_object* v___x_449_, lean_object* v___x_450_, lean_object* v_x_451_){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v___x_452_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9___closed__0));
v___x_453_ = l_Lean_Name_mkStr4(v___x_446_, v___x_447_, v___x_448_, v___x_452_);
lean_inc(v_x_451_);
v___x_454_ = l_Lean_Syntax_isOfKind(v_x_451_, v___x_453_);
lean_dec(v___x_453_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; 
lean_dec(v_x_451_);
v___x_455_ = lean_box(0);
return v___x_455_;
}
else
{
lean_object* v_froms_456_; lean_object* v_tos_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v_froms_456_ = l_Lean_Syntax_getArg(v_x_451_, v___x_449_);
v_tos_457_ = l_Lean_Syntax_getArg(v_x_451_, v___x_450_);
lean_dec(v_x_451_);
v___x_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_458_, 0, v_froms_456_);
lean_ctor_set(v___x_458_, 1, v_tos_457_);
v___x_459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_459_, 0, v___x_458_);
return v___x_459_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9___boxed(lean_object* v___x_460_, lean_object* v___x_461_, lean_object* v___x_462_, lean_object* v___x_463_, lean_object* v___x_464_, lean_object* v_x_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9(v___x_460_, v___x_461_, v___x_462_, v___x_463_, v___x_464_, v_x_465_);
lean_dec(v___x_464_);
lean_dec(v___x_463_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__8(lean_object* v___x_467_, lean_object* v_toPure_468_, lean_object* v_a_469_){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_470_, 0, v___x_467_);
v___x_471_ = lean_apply_2(v_toPure_468_, lean_box(0), v___x_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__10(lean_object* v_snd_472_, lean_object* v_a_473_, lean_object* v_inst_474_, lean_object* v___y_475_, lean_object* v_toBind_476_, lean_object* v___f_477_, lean_object* v_a_478_){
_start:
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_479_ = l_Lean_Syntax_getId(v_snd_472_);
v___x_480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v_a_473_);
v___x_481_ = l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg(v_inst_474_, v___x_480_, v___y_475_);
v___x_482_ = lean_apply_4(v_toBind_476_, lean_box(0), lean_box(0), v___x_481_, v___f_477_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__10___boxed(lean_object* v_snd_483_, lean_object* v_a_484_, lean_object* v_inst_485_, lean_object* v___y_486_, lean_object* v_toBind_487_, lean_object* v___f_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__10(v_snd_483_, v_a_484_, v_inst_485_, v___y_486_, v_toBind_487_, v___f_488_, v_a_489_);
lean_dec(v___y_486_);
lean_dec(v_snd_483_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__11(lean_object* v_snd_491_, lean_object* v_a_492_, lean_object* v_inst_493_, lean_object* v_toBind_494_, lean_object* v___f_495_, lean_object* v_reportDeprecated_496_, lean_object* v_fst_497_, lean_object* v_____r_498_, lean_object* v___y_499_){
_start:
{
lean_object* v___f_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
lean_inc(v_toBind_494_);
lean_inc(v___y_499_);
lean_inc(v_a_492_);
v___f_500_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__10___boxed), 7, 6);
lean_closure_set(v___f_500_, 0, v_snd_491_);
lean_closure_set(v___f_500_, 1, v_a_492_);
lean_closure_set(v___f_500_, 2, v_inst_493_);
lean_closure_set(v___f_500_, 3, v___y_499_);
lean_closure_set(v___f_500_, 4, v_toBind_494_);
lean_closure_set(v___f_500_, 5, v___f_495_);
v___x_501_ = lean_apply_2(v_reportDeprecated_496_, v_fst_497_, v_a_492_);
v___x_502_ = lean_apply_4(v_toBind_494_, lean_box(0), lean_box(0), v___x_501_, v___f_500_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__11___boxed(lean_object* v_snd_503_, lean_object* v_a_504_, lean_object* v_inst_505_, lean_object* v_toBind_506_, lean_object* v___f_507_, lean_object* v_reportDeprecated_508_, lean_object* v_fst_509_, lean_object* v_____r_510_, lean_object* v___y_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__11(v_snd_503_, v_a_504_, v_inst_505_, v_toBind_506_, v___f_507_, v_reportDeprecated_508_, v_fst_509_, v_____r_510_, v___y_511_);
lean_dec(v___y_511_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__12(lean_object* v___f_513_, lean_object* v___y_514_, lean_object* v_a_515_){
_start:
{
lean_object* v___x_516_; 
lean_inc(v___y_514_);
v___x_516_ = lean_apply_2(v___f_513_, v_a_515_, v___y_514_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__12___boxed(lean_object* v___f_517_, lean_object* v___y_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__12(v___f_517_, v___y_518_, v_a_519_);
lean_dec(v___y_518_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__13(lean_object* v___x_521_, lean_object* v___x_522_, lean_object* v___x_523_, lean_object* v___x_524_, lean_object* v_snd_525_, lean_object* v_a_526_, lean_object* v___x_527_, lean_object* v___y_528_, lean_object* v_toBind_529_, lean_object* v___f_530_, lean_object* v_a_531_){
_start:
{
lean_object* v___x_3563__overap_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_3563__overap_532_ = l_Lean_Elab_addConstInfo___redArg(v___x_521_, v___x_522_, v___x_523_, v___x_524_, v_snd_525_, v_a_526_, v___x_527_);
lean_inc(v___y_528_);
v___x_533_ = lean_apply_1(v___x_3563__overap_532_, v___y_528_);
v___x_534_ = lean_apply_4(v_toBind_529_, lean_box(0), lean_box(0), v___x_533_, v___f_530_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__13___boxed(lean_object* v___x_535_, lean_object* v___x_536_, lean_object* v___x_537_, lean_object* v___x_538_, lean_object* v_snd_539_, lean_object* v_a_540_, lean_object* v___x_541_, lean_object* v___y_542_, lean_object* v_toBind_543_, lean_object* v___f_544_, lean_object* v_a_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__13(v___x_535_, v___x_536_, v___x_537_, v___x_538_, v_snd_539_, v_a_540_, v___x_541_, v___y_542_, v_toBind_543_, v___f_544_, v_a_545_);
lean_dec(v___y_542_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__14(lean_object* v___f_547_, lean_object* v___x_548_, lean_object* v___y_549_, lean_object* v___x_550_, lean_object* v___x_551_, lean_object* v___x_552_, lean_object* v___x_553_, lean_object* v_snd_554_, lean_object* v_a_555_, lean_object* v_toBind_556_, lean_object* v___f_557_, lean_object* v_fst_558_, lean_object* v_a_559_){
_start:
{
uint8_t v_enabled_560_; 
v_enabled_560_ = lean_ctor_get_uint8(v_a_559_, sizeof(void*)*3);
if (v_enabled_560_ == 0)
{
lean_object* v___x_561_; 
lean_dec(v_fst_558_);
lean_dec(v___f_557_);
lean_dec(v_toBind_556_);
lean_dec(v_a_555_);
lean_dec(v_snd_554_);
lean_dec_ref(v___x_553_);
lean_dec_ref(v___x_552_);
lean_dec_ref(v___x_551_);
lean_dec_ref(v___x_550_);
lean_inc(v___y_549_);
v___x_561_ = lean_apply_2(v___f_547_, v___x_548_, v___y_549_);
return v___x_561_;
}
else
{
lean_object* v___x_562_; lean_object* v___f_563_; lean_object* v___x_3578__overap_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
lean_dec(v___f_547_);
v___x_562_ = lean_box(0);
lean_inc(v_toBind_556_);
lean_inc_n(v___y_549_, 2);
lean_inc(v_a_555_);
lean_inc_ref(v___x_553_);
lean_inc_ref(v___x_552_);
lean_inc_ref(v___x_551_);
lean_inc_ref(v___x_550_);
v___f_563_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__13___boxed), 11, 10);
lean_closure_set(v___f_563_, 0, v___x_550_);
lean_closure_set(v___f_563_, 1, v___x_551_);
lean_closure_set(v___f_563_, 2, v___x_552_);
lean_closure_set(v___f_563_, 3, v___x_553_);
lean_closure_set(v___f_563_, 4, v_snd_554_);
lean_closure_set(v___f_563_, 5, v_a_555_);
lean_closure_set(v___f_563_, 6, v___x_562_);
lean_closure_set(v___f_563_, 7, v___y_549_);
lean_closure_set(v___f_563_, 8, v_toBind_556_);
lean_closure_set(v___f_563_, 9, v___f_557_);
v___x_3578__overap_564_ = l_Lean_Elab_addConstInfo___redArg(v___x_550_, v___x_551_, v___x_552_, v___x_553_, v_fst_558_, v_a_555_, v___x_562_);
v___x_565_ = lean_apply_1(v___x_3578__overap_564_, v___y_549_);
v___x_566_ = lean_apply_4(v_toBind_556_, lean_box(0), lean_box(0), v___x_565_, v___f_563_);
return v___x_566_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__14___boxed(lean_object* v___f_567_, lean_object* v___x_568_, lean_object* v___y_569_, lean_object* v___x_570_, lean_object* v___x_571_, lean_object* v___x_572_, lean_object* v___x_573_, lean_object* v_snd_574_, lean_object* v_a_575_, lean_object* v_toBind_576_, lean_object* v___f_577_, lean_object* v_fst_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__14(v___f_567_, v___x_568_, v___y_569_, v___x_570_, v___x_571_, v___x_572_, v___x_573_, v_snd_574_, v_a_575_, v_toBind_576_, v___f_577_, v_fst_578_, v_a_579_);
lean_dec_ref(v_a_579_);
lean_dec(v___y_569_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__15(lean_object* v_inst_581_, lean_object* v_snd_582_, lean_object* v_inst_583_, lean_object* v_toBind_584_, lean_object* v___f_585_, lean_object* v_reportDeprecated_586_, lean_object* v_fst_587_, lean_object* v___y_588_, lean_object* v___x_589_, lean_object* v___x_590_, lean_object* v___x_591_, lean_object* v___x_592_, lean_object* v___x_593_, lean_object* v_a_594_){
_start:
{
lean_object* v_getInfoState_595_; lean_object* v___f_596_; lean_object* v___f_597_; lean_object* v___f_598_; lean_object* v___x_599_; 
v_getInfoState_595_ = lean_ctor_get(v_inst_581_, 0);
lean_inc(v_getInfoState_595_);
lean_dec_ref(v_inst_581_);
lean_inc(v_fst_587_);
lean_inc_n(v_toBind_584_, 2);
lean_inc(v_a_594_);
lean_inc(v_snd_582_);
v___f_596_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__11___boxed), 9, 7);
lean_closure_set(v___f_596_, 0, v_snd_582_);
lean_closure_set(v___f_596_, 1, v_a_594_);
lean_closure_set(v___f_596_, 2, v_inst_583_);
lean_closure_set(v___f_596_, 3, v_toBind_584_);
lean_closure_set(v___f_596_, 4, v___f_585_);
lean_closure_set(v___f_596_, 5, v_reportDeprecated_586_);
lean_closure_set(v___f_596_, 6, v_fst_587_);
lean_inc_n(v___y_588_, 2);
lean_inc_ref(v___f_596_);
v___f_597_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__12___boxed), 3, 2);
lean_closure_set(v___f_597_, 0, v___f_596_);
lean_closure_set(v___f_597_, 1, v___y_588_);
v___f_598_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__14___boxed), 13, 12);
lean_closure_set(v___f_598_, 0, v___f_596_);
lean_closure_set(v___f_598_, 1, v___x_589_);
lean_closure_set(v___f_598_, 2, v___y_588_);
lean_closure_set(v___f_598_, 3, v___x_590_);
lean_closure_set(v___f_598_, 4, v___x_591_);
lean_closure_set(v___f_598_, 5, v___x_592_);
lean_closure_set(v___f_598_, 6, v___x_593_);
lean_closure_set(v___f_598_, 7, v_snd_582_);
lean_closure_set(v___f_598_, 8, v_a_594_);
lean_closure_set(v___f_598_, 9, v_toBind_584_);
lean_closure_set(v___f_598_, 10, v___f_597_);
lean_closure_set(v___f_598_, 11, v_fst_587_);
v___x_599_ = lean_apply_4(v_toBind_584_, lean_box(0), lean_box(0), v_getInfoState_595_, v___f_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__15___boxed(lean_object* v_inst_600_, lean_object* v_snd_601_, lean_object* v_inst_602_, lean_object* v_toBind_603_, lean_object* v___f_604_, lean_object* v_reportDeprecated_605_, lean_object* v_fst_606_, lean_object* v___y_607_, lean_object* v___x_608_, lean_object* v___x_609_, lean_object* v___x_610_, lean_object* v___x_611_, lean_object* v___x_612_, lean_object* v_a_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__15(v_inst_600_, v_snd_601_, v_inst_602_, v_toBind_603_, v___f_604_, v_reportDeprecated_605_, v_fst_606_, v___y_607_, v___x_608_, v___x_609_, v___x_610_, v___x_611_, v___x_612_, v_a_613_);
lean_dec(v___y_607_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__16(lean_object* v_inst_615_, lean_object* v_inst_616_, lean_object* v_toBind_617_, lean_object* v___f_618_, lean_object* v_reportDeprecated_619_, lean_object* v___x_620_, lean_object* v___x_621_, lean_object* v___x_622_, lean_object* v___x_623_, lean_object* v___x_624_, lean_object* v___x_625_, lean_object* v___x_626_, lean_object* v___x_627_, lean_object* v___f_628_, lean_object* v___x_629_, lean_object* v___x_630_, lean_object* v___x_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_x_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
lean_object* v_fst_637_; lean_object* v_snd_638_; lean_object* v___f_639_; lean_object* v___x_3616__overap_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v_fst_637_ = lean_ctor_get(v_a_633_, 0);
lean_inc_n(v_fst_637_, 2);
v_snd_638_ = lean_ctor_get(v_a_633_, 1);
lean_inc(v_snd_638_);
lean_dec_ref(v_a_633_);
lean_inc_ref(v___x_623_);
lean_inc_ref(v___x_621_);
lean_inc_n(v___y_636_, 2);
lean_inc(v_toBind_617_);
v___f_639_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__15___boxed), 14, 13);
lean_closure_set(v___f_639_, 0, v_inst_615_);
lean_closure_set(v___f_639_, 1, v_snd_638_);
lean_closure_set(v___f_639_, 2, v_inst_616_);
lean_closure_set(v___f_639_, 3, v_toBind_617_);
lean_closure_set(v___f_639_, 4, v___f_618_);
lean_closure_set(v___f_639_, 5, v_reportDeprecated_619_);
lean_closure_set(v___f_639_, 6, v_fst_637_);
lean_closure_set(v___f_639_, 7, v___y_636_);
lean_closure_set(v___f_639_, 8, v___x_620_);
lean_closure_set(v___f_639_, 9, v___x_621_);
lean_closure_set(v___f_639_, 10, v___x_622_);
lean_closure_set(v___f_639_, 11, v___x_623_);
lean_closure_set(v___f_639_, 12, v___x_624_);
v___x_3616__overap_640_ = l_Lean_Elab_OpenDecl_resolveId___redArg(v___x_621_, v___x_623_, v___x_625_, v___x_626_, v___x_627_, v___f_628_, v___x_629_, v___x_630_, v___x_631_, v_a_632_, v_fst_637_);
v___x_641_ = lean_apply_1(v___x_3616__overap_640_, v___y_636_);
v___x_642_ = lean_apply_4(v_toBind_617_, lean_box(0), lean_box(0), v___x_641_, v___f_639_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__16___boxed(lean_object** _args){
lean_object* v_inst_643_ = _args[0];
lean_object* v_inst_644_ = _args[1];
lean_object* v_toBind_645_ = _args[2];
lean_object* v___f_646_ = _args[3];
lean_object* v_reportDeprecated_647_ = _args[4];
lean_object* v___x_648_ = _args[5];
lean_object* v___x_649_ = _args[6];
lean_object* v___x_650_ = _args[7];
lean_object* v___x_651_ = _args[8];
lean_object* v___x_652_ = _args[9];
lean_object* v___x_653_ = _args[10];
lean_object* v___x_654_ = _args[11];
lean_object* v___x_655_ = _args[12];
lean_object* v___f_656_ = _args[13];
lean_object* v___x_657_ = _args[14];
lean_object* v___x_658_ = _args[15];
lean_object* v___x_659_ = _args[16];
lean_object* v_a_660_ = _args[17];
lean_object* v_a_661_ = _args[18];
lean_object* v_x_662_ = _args[19];
lean_object* v___y_663_ = _args[20];
lean_object* v___y_664_ = _args[21];
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__16(v_inst_643_, v_inst_644_, v_toBind_645_, v___f_646_, v_reportDeprecated_647_, v___x_648_, v___x_649_, v___x_650_, v___x_651_, v___x_652_, v___x_653_, v___x_654_, v___x_655_, v___f_656_, v___x_657_, v___x_658_, v___x_659_, v_a_660_, v_a_661_, v_x_662_, v___y_663_, v___y_664_);
lean_dec(v___y_664_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__17(lean_object* v_froms_666_, lean_object* v_tos_667_, lean_object* v_toPure_668_, lean_object* v_inst_669_, lean_object* v_inst_670_, lean_object* v_toBind_671_, lean_object* v_reportDeprecated_672_, lean_object* v___x_673_, lean_object* v___x_674_, lean_object* v___x_675_, lean_object* v___x_676_, lean_object* v___x_677_, lean_object* v___x_678_, lean_object* v___x_679_, lean_object* v___f_680_, lean_object* v___x_681_, lean_object* v___x_682_, lean_object* v___x_683_, lean_object* v_a_684_, size_t v___x_685_, lean_object* v_ref_686_, lean_object* v___f_687_, lean_object* v_a_688_){
_start:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___f_691_; lean_object* v___f_692_; size_t v_sz_693_; lean_object* v___x_3637__overap_694_; lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_689_ = l_Array_zip___redArg(v_froms_666_, v_tos_667_);
v___x_690_ = lean_box(0);
v___f_691_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__8), 3, 2);
lean_closure_set(v___f_691_, 0, v___x_690_);
lean_closure_set(v___f_691_, 1, v_toPure_668_);
lean_inc_ref(v___x_673_);
lean_inc(v_toBind_671_);
v___f_692_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__16___boxed), 22, 18);
lean_closure_set(v___f_692_, 0, v_inst_669_);
lean_closure_set(v___f_692_, 1, v_inst_670_);
lean_closure_set(v___f_692_, 2, v_toBind_671_);
lean_closure_set(v___f_692_, 3, v___f_691_);
lean_closure_set(v___f_692_, 4, v_reportDeprecated_672_);
lean_closure_set(v___f_692_, 5, v___x_690_);
lean_closure_set(v___f_692_, 6, v___x_673_);
lean_closure_set(v___f_692_, 7, v___x_674_);
lean_closure_set(v___f_692_, 8, v___x_675_);
lean_closure_set(v___f_692_, 9, v___x_676_);
lean_closure_set(v___f_692_, 10, v___x_677_);
lean_closure_set(v___f_692_, 11, v___x_678_);
lean_closure_set(v___f_692_, 12, v___x_679_);
lean_closure_set(v___f_692_, 13, v___f_680_);
lean_closure_set(v___f_692_, 14, v___x_681_);
lean_closure_set(v___f_692_, 15, v___x_682_);
lean_closure_set(v___f_692_, 16, v___x_683_);
lean_closure_set(v___f_692_, 17, v_a_684_);
v_sz_693_ = lean_array_size(v___x_689_);
v___x_3637__overap_694_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_673_, v___x_689_, v___f_692_, v_sz_693_, v___x_685_, v___x_690_);
v___x_695_ = lean_apply_1(v___x_3637__overap_694_, v_ref_686_);
v___x_696_ = lean_apply_4(v_toBind_671_, lean_box(0), lean_box(0), v___x_695_, v___f_687_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__17___boxed(lean_object** _args){
lean_object* v_froms_697_ = _args[0];
lean_object* v_tos_698_ = _args[1];
lean_object* v_toPure_699_ = _args[2];
lean_object* v_inst_700_ = _args[3];
lean_object* v_inst_701_ = _args[4];
lean_object* v_toBind_702_ = _args[5];
lean_object* v_reportDeprecated_703_ = _args[6];
lean_object* v___x_704_ = _args[7];
lean_object* v___x_705_ = _args[8];
lean_object* v___x_706_ = _args[9];
lean_object* v___x_707_ = _args[10];
lean_object* v___x_708_ = _args[11];
lean_object* v___x_709_ = _args[12];
lean_object* v___x_710_ = _args[13];
lean_object* v___f_711_ = _args[14];
lean_object* v___x_712_ = _args[15];
lean_object* v___x_713_ = _args[16];
lean_object* v___x_714_ = _args[17];
lean_object* v_a_715_ = _args[18];
lean_object* v___x_716_ = _args[19];
lean_object* v_ref_717_ = _args[20];
lean_object* v___f_718_ = _args[21];
lean_object* v_a_719_ = _args[22];
_start:
{
size_t v___x_4530__boxed_720_; lean_object* v_res_721_; 
v___x_4530__boxed_720_ = lean_unbox_usize(v___x_716_);
lean_dec(v___x_716_);
v_res_721_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__17(v_froms_697_, v_tos_698_, v_toPure_699_, v_inst_700_, v_inst_701_, v_toBind_702_, v_reportDeprecated_703_, v___x_704_, v___x_705_, v___x_706_, v___x_707_, v___x_708_, v___x_709_, v___x_710_, v___f_711_, v___x_712_, v___x_713_, v___x_714_, v_a_715_, v___x_4530__boxed_720_, v_ref_717_, v___f_718_, v_a_719_);
lean_dec_ref(v_tos_698_);
lean_dec_ref(v_froms_697_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__18(lean_object* v_froms_722_, lean_object* v_tos_723_, lean_object* v_toPure_724_, lean_object* v_inst_725_, lean_object* v_inst_726_, lean_object* v_toBind_727_, lean_object* v_reportDeprecated_728_, lean_object* v___x_729_, lean_object* v___x_730_, lean_object* v___x_731_, lean_object* v___x_732_, lean_object* v___x_733_, lean_object* v___x_734_, lean_object* v___x_735_, lean_object* v___f_736_, lean_object* v___x_737_, lean_object* v___x_738_, lean_object* v___x_739_, size_t v___x_740_, lean_object* v_ref_741_, lean_object* v___f_742_, lean_object* v___x_743_, lean_object* v_nsStx_744_, lean_object* v_a_745_){
_start:
{
lean_object* v___x_746_; lean_object* v___f_747_; lean_object* v___x_748_; lean_object* v___x_3657__overap_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v___x_746_ = lean_box_usize(v___x_740_);
lean_inc(v_ref_741_);
lean_inc(v_a_745_);
lean_inc_ref(v___x_739_);
lean_inc_ref(v___x_738_);
lean_inc_ref(v___x_737_);
lean_inc(v___f_736_);
lean_inc_ref(v___x_731_);
lean_inc_ref(v___x_729_);
lean_inc(v_toBind_727_);
v___f_747_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__17___boxed), 23, 22);
lean_closure_set(v___f_747_, 0, v_froms_722_);
lean_closure_set(v___f_747_, 1, v_tos_723_);
lean_closure_set(v___f_747_, 2, v_toPure_724_);
lean_closure_set(v___f_747_, 3, v_inst_725_);
lean_closure_set(v___f_747_, 4, v_inst_726_);
lean_closure_set(v___f_747_, 5, v_toBind_727_);
lean_closure_set(v___f_747_, 6, v_reportDeprecated_728_);
lean_closure_set(v___f_747_, 7, v___x_729_);
lean_closure_set(v___f_747_, 8, v___x_730_);
lean_closure_set(v___f_747_, 9, v___x_731_);
lean_closure_set(v___f_747_, 10, v___x_732_);
lean_closure_set(v___f_747_, 11, v___x_733_);
lean_closure_set(v___f_747_, 12, v___x_734_);
lean_closure_set(v___f_747_, 13, v___x_735_);
lean_closure_set(v___f_747_, 14, v___f_736_);
lean_closure_set(v___f_747_, 15, v___x_737_);
lean_closure_set(v___f_747_, 16, v___x_738_);
lean_closure_set(v___f_747_, 17, v___x_739_);
lean_closure_set(v___f_747_, 18, v_a_745_);
lean_closure_set(v___f_747_, 19, v___x_746_);
lean_closure_set(v___f_747_, 20, v_ref_741_);
lean_closure_set(v___f_747_, 21, v___f_742_);
v___x_748_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_748_, 0, v_a_745_);
lean_ctor_set(v___x_748_, 1, v___x_743_);
v___x_3657__overap_749_ = l_Lean_Linter_checkAmbiguousOpen___redArg(v___x_729_, v___x_731_, v___x_738_, v___x_737_, v___f_736_, v___x_739_, v_nsStx_744_, v___x_748_);
v___x_750_ = lean_apply_1(v___x_3657__overap_749_, v_ref_741_);
v___x_751_ = lean_apply_4(v_toBind_727_, lean_box(0), lean_box(0), v___x_750_, v___f_747_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__18___boxed(lean_object** _args){
lean_object* v_froms_752_ = _args[0];
lean_object* v_tos_753_ = _args[1];
lean_object* v_toPure_754_ = _args[2];
lean_object* v_inst_755_ = _args[3];
lean_object* v_inst_756_ = _args[4];
lean_object* v_toBind_757_ = _args[5];
lean_object* v_reportDeprecated_758_ = _args[6];
lean_object* v___x_759_ = _args[7];
lean_object* v___x_760_ = _args[8];
lean_object* v___x_761_ = _args[9];
lean_object* v___x_762_ = _args[10];
lean_object* v___x_763_ = _args[11];
lean_object* v___x_764_ = _args[12];
lean_object* v___x_765_ = _args[13];
lean_object* v___f_766_ = _args[14];
lean_object* v___x_767_ = _args[15];
lean_object* v___x_768_ = _args[16];
lean_object* v___x_769_ = _args[17];
lean_object* v___x_770_ = _args[18];
lean_object* v_ref_771_ = _args[19];
lean_object* v___f_772_ = _args[20];
lean_object* v___x_773_ = _args[21];
lean_object* v_nsStx_774_ = _args[22];
lean_object* v_a_775_ = _args[23];
_start:
{
size_t v___x_4587__boxed_776_; lean_object* v_res_777_; 
v___x_4587__boxed_776_ = lean_unbox_usize(v___x_770_);
lean_dec(v___x_770_);
v_res_777_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__18(v_froms_752_, v_tos_753_, v_toPure_754_, v_inst_755_, v_inst_756_, v_toBind_757_, v_reportDeprecated_758_, v___x_759_, v___x_760_, v___x_761_, v___x_762_, v___x_763_, v___x_764_, v___x_765_, v___f_766_, v___x_767_, v___x_768_, v___x_769_, v___x_4587__boxed_776_, v_ref_771_, v___f_772_, v___x_773_, v_nsStx_774_, v_a_775_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__19(uint8_t v___x_778_, uint8_t v___x_779_, lean_object* v_x1_780_, lean_object* v_x2_781_){
_start:
{
lean_object* v_fst_782_; uint8_t v___x_783_; 
v_fst_782_ = lean_ctor_get(v_x1_780_, 0);
v___x_783_ = lean_unbox(v_fst_782_);
if (v___x_783_ == 0)
{
lean_object* v_snd_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_792_; 
lean_dec(v_x2_781_);
v_snd_784_ = lean_ctor_get(v_x1_780_, 1);
v_isSharedCheck_792_ = !lean_is_exclusive(v_x1_780_);
if (v_isSharedCheck_792_ == 0)
{
lean_object* v_unused_793_; 
v_unused_793_ = lean_ctor_get(v_x1_780_, 0);
lean_dec(v_unused_793_);
v___x_786_ = v_x1_780_;
v_isShared_787_ = v_isSharedCheck_792_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_snd_784_);
lean_dec(v_x1_780_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_792_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_788_; lean_object* v___x_790_; 
v___x_788_ = lean_box(v___x_778_);
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 0, v___x_788_);
v___x_790_ = v___x_786_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v___x_788_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_snd_784_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
else
{
lean_object* v_snd_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_803_; 
v_snd_794_ = lean_ctor_get(v_x1_780_, 1);
v_isSharedCheck_803_ = !lean_is_exclusive(v_x1_780_);
if (v_isSharedCheck_803_ == 0)
{
lean_object* v_unused_804_; 
v_unused_804_ = lean_ctor_get(v_x1_780_, 0);
lean_dec(v_unused_804_);
v___x_796_ = v_x1_780_;
v_isShared_797_ = v_isSharedCheck_803_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_snd_794_);
lean_dec(v_x1_780_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_803_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_801_; 
v___x_798_ = lean_array_push(v_snd_794_, v_x2_781_);
v___x_799_ = lean_box(v___x_779_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 1, v___x_798_);
lean_ctor_set(v___x_796_, 0, v___x_799_);
v___x_801_ = v___x_796_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_799_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v___x_798_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
return v___x_801_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__19___boxed(lean_object* v___x_805_, lean_object* v___x_806_, lean_object* v_x1_807_, lean_object* v_x2_808_){
_start:
{
uint8_t v___x_4632__boxed_809_; uint8_t v___x_4633__boxed_810_; lean_object* v_res_811_; 
v___x_4632__boxed_809_ = lean_unbox(v___x_805_);
v___x_4633__boxed_810_ = lean_unbox(v___x_806_);
v_res_811_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__19(v___x_4632__boxed_809_, v___x_4633__boxed_810_, v_x1_807_, v_x2_808_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__21(lean_object* v_ids_812_, lean_object* v___f_813_, lean_object* v_a_814_, lean_object* v_inst_815_, lean_object* v_ref_816_, lean_object* v_toBind_817_, lean_object* v___f_818_, lean_object* v_a_819_){
_start:
{
lean_object* v___x_820_; size_t v_sz_821_; size_t v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_820_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__9));
v_sz_821_ = lean_array_size(v_ids_812_);
v___x_822_ = ((size_t)0ULL);
v___x_823_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_820_, v___f_813_, v_sz_821_, v___x_822_, v_ids_812_);
v___x_824_ = lean_array_to_list(v___x_823_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v_a_814_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
v___x_826_ = l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg(v_inst_815_, v___x_825_, v_ref_816_);
v___x_827_ = lean_apply_4(v_toBind_817_, lean_box(0), lean_box(0), v___x_826_, v___f_818_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__21___boxed(lean_object* v_ids_828_, lean_object* v___f_829_, lean_object* v_a_830_, lean_object* v_inst_831_, lean_object* v_ref_832_, lean_object* v_toBind_833_, lean_object* v___f_834_, lean_object* v_a_835_){
_start:
{
lean_object* v_res_836_; 
v_res_836_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__21(v_ids_828_, v___f_829_, v_a_830_, v_inst_831_, v_ref_832_, v_toBind_833_, v___f_834_, v_a_835_);
lean_dec(v_ref_832_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__22(lean_object* v___x_837_, lean_object* v_toPure_838_, lean_object* v___x_839_, lean_object* v___x_840_, lean_object* v___x_841_, lean_object* v___x_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v___y_845_, lean_object* v_toBind_846_, lean_object* v___f_847_, lean_object* v_a_848_){
_start:
{
uint8_t v_enabled_849_; 
v_enabled_849_ = lean_ctor_get_uint8(v_a_848_, sizeof(void*)*3);
if (v_enabled_849_ == 0)
{
lean_object* v___x_850_; lean_object* v___x_851_; 
lean_dec(v___f_847_);
lean_dec(v_toBind_846_);
lean_dec(v_a_844_);
lean_dec(v_a_843_);
lean_dec_ref(v___x_842_);
lean_dec_ref(v___x_841_);
lean_dec_ref(v___x_840_);
lean_dec_ref(v___x_839_);
v___x_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_850_, 0, v___x_837_);
v___x_851_ = lean_apply_2(v_toPure_838_, lean_box(0), v___x_850_);
return v___x_851_;
}
else
{
lean_object* v___x_852_; lean_object* v___x_3702__overap_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
lean_dec(v_toPure_838_);
v___x_852_ = lean_box(0);
v___x_3702__overap_853_ = l_Lean_Elab_addConstInfo___redArg(v___x_839_, v___x_840_, v___x_841_, v___x_842_, v_a_843_, v_a_844_, v___x_852_);
lean_inc(v___y_845_);
v___x_854_ = lean_apply_1(v___x_3702__overap_853_, v___y_845_);
v___x_855_ = lean_apply_4(v_toBind_846_, lean_box(0), lean_box(0), v___x_854_, v___f_847_);
return v___x_855_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__22___boxed(lean_object* v___x_856_, lean_object* v_toPure_857_, lean_object* v___x_858_, lean_object* v___x_859_, lean_object* v___x_860_, lean_object* v___x_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v___y_864_, lean_object* v_toBind_865_, lean_object* v___f_866_, lean_object* v_a_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__22(v___x_856_, v_toPure_857_, v___x_858_, v___x_859_, v___x_860_, v___x_861_, v_a_862_, v_a_863_, v___y_864_, v_toBind_865_, v___f_866_, v_a_867_);
lean_dec_ref(v_a_867_);
lean_dec(v___y_864_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__20(lean_object* v_inst_869_, lean_object* v___x_870_, lean_object* v_toPure_871_, lean_object* v___x_872_, lean_object* v___x_873_, lean_object* v___x_874_, lean_object* v___x_875_, lean_object* v_a_876_, lean_object* v___y_877_, lean_object* v_toBind_878_, lean_object* v___f_879_, lean_object* v_a_880_){
_start:
{
lean_object* v_getInfoState_881_; lean_object* v___f_882_; lean_object* v___x_883_; 
v_getInfoState_881_ = lean_ctor_get(v_inst_869_, 0);
lean_inc(v_getInfoState_881_);
lean_dec_ref(v_inst_869_);
lean_inc(v_toBind_878_);
lean_inc(v___y_877_);
v___f_882_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__22___boxed), 12, 11);
lean_closure_set(v___f_882_, 0, v___x_870_);
lean_closure_set(v___f_882_, 1, v_toPure_871_);
lean_closure_set(v___f_882_, 2, v___x_872_);
lean_closure_set(v___f_882_, 3, v___x_873_);
lean_closure_set(v___f_882_, 4, v___x_874_);
lean_closure_set(v___f_882_, 5, v___x_875_);
lean_closure_set(v___f_882_, 6, v_a_876_);
lean_closure_set(v___f_882_, 7, v_a_880_);
lean_closure_set(v___f_882_, 8, v___y_877_);
lean_closure_set(v___f_882_, 9, v_toBind_878_);
lean_closure_set(v___f_882_, 10, v___f_879_);
v___x_883_ = lean_apply_4(v_toBind_878_, lean_box(0), lean_box(0), v_getInfoState_881_, v___f_882_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__20___boxed(lean_object* v_inst_884_, lean_object* v___x_885_, lean_object* v_toPure_886_, lean_object* v___x_887_, lean_object* v___x_888_, lean_object* v___x_889_, lean_object* v___x_890_, lean_object* v_a_891_, lean_object* v___y_892_, lean_object* v_toBind_893_, lean_object* v___f_894_, lean_object* v_a_895_){
_start:
{
lean_object* v_res_896_; 
v_res_896_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__20(v_inst_884_, v___x_885_, v_toPure_886_, v___x_887_, v___x_888_, v___x_889_, v___x_890_, v_a_891_, v___y_892_, v_toBind_893_, v___f_894_, v_a_895_);
lean_dec(v___y_892_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__23(lean_object* v_inst_897_, lean_object* v___x_898_, lean_object* v_toPure_899_, lean_object* v___x_900_, lean_object* v___x_901_, lean_object* v___x_902_, lean_object* v___x_903_, lean_object* v_toBind_904_, lean_object* v___f_905_, lean_object* v___x_906_, lean_object* v___x_907_, lean_object* v___x_908_, lean_object* v___f_909_, lean_object* v___x_910_, lean_object* v___x_911_, lean_object* v___x_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_x_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
lean_object* v___f_918_; lean_object* v___x_3732__overap_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
lean_inc(v_toBind_904_);
lean_inc_n(v___y_917_, 2);
lean_inc(v_a_914_);
lean_inc_ref(v___x_902_);
lean_inc_ref(v___x_900_);
v___f_918_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__20___boxed), 12, 11);
lean_closure_set(v___f_918_, 0, v_inst_897_);
lean_closure_set(v___f_918_, 1, v___x_898_);
lean_closure_set(v___f_918_, 2, v_toPure_899_);
lean_closure_set(v___f_918_, 3, v___x_900_);
lean_closure_set(v___f_918_, 4, v___x_901_);
lean_closure_set(v___f_918_, 5, v___x_902_);
lean_closure_set(v___f_918_, 6, v___x_903_);
lean_closure_set(v___f_918_, 7, v_a_914_);
lean_closure_set(v___f_918_, 8, v___y_917_);
lean_closure_set(v___f_918_, 9, v_toBind_904_);
lean_closure_set(v___f_918_, 10, v___f_905_);
v___x_3732__overap_919_ = l_Lean_Elab_OpenDecl_resolveId___redArg(v___x_900_, v___x_902_, v___x_906_, v___x_907_, v___x_908_, v___f_909_, v___x_910_, v___x_911_, v___x_912_, v_a_913_, v_a_914_);
v___x_920_ = lean_apply_1(v___x_3732__overap_919_, v___y_917_);
v___x_921_ = lean_apply_4(v_toBind_904_, lean_box(0), lean_box(0), v___x_920_, v___f_918_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__23___boxed(lean_object** _args){
lean_object* v_inst_922_ = _args[0];
lean_object* v___x_923_ = _args[1];
lean_object* v_toPure_924_ = _args[2];
lean_object* v___x_925_ = _args[3];
lean_object* v___x_926_ = _args[4];
lean_object* v___x_927_ = _args[5];
lean_object* v___x_928_ = _args[6];
lean_object* v_toBind_929_ = _args[7];
lean_object* v___f_930_ = _args[8];
lean_object* v___x_931_ = _args[9];
lean_object* v___x_932_ = _args[10];
lean_object* v___x_933_ = _args[11];
lean_object* v___f_934_ = _args[12];
lean_object* v___x_935_ = _args[13];
lean_object* v___x_936_ = _args[14];
lean_object* v___x_937_ = _args[15];
lean_object* v_a_938_ = _args[16];
lean_object* v_a_939_ = _args[17];
lean_object* v_x_940_ = _args[18];
lean_object* v___y_941_ = _args[19];
lean_object* v___y_942_ = _args[20];
_start:
{
lean_object* v_res_943_; 
v_res_943_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__23(v_inst_922_, v___x_923_, v_toPure_924_, v___x_925_, v___x_926_, v___x_927_, v___x_928_, v_toBind_929_, v___f_930_, v___x_931_, v___x_932_, v___x_933_, v___f_934_, v___x_935_, v___x_936_, v___x_937_, v_a_938_, v_a_939_, v_x_940_, v___y_941_, v___y_942_);
lean_dec(v___y_942_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__24(lean_object* v_toPure_944_, lean_object* v_inst_945_, lean_object* v___x_946_, lean_object* v___x_947_, lean_object* v___x_948_, lean_object* v___x_949_, lean_object* v_toBind_950_, lean_object* v___x_951_, lean_object* v___x_952_, lean_object* v___x_953_, lean_object* v___f_954_, lean_object* v___x_955_, lean_object* v___x_956_, lean_object* v___x_957_, lean_object* v_a_958_, lean_object* v_ids_959_, lean_object* v_ref_960_, lean_object* v___f_961_, lean_object* v_a_962_){
_start:
{
lean_object* v___x_963_; lean_object* v___f_964_; lean_object* v___f_965_; size_t v_sz_966_; size_t v___x_967_; lean_object* v___x_3751__overap_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_963_ = lean_box(0);
lean_inc(v_toPure_944_);
v___f_964_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__8), 3, 2);
lean_closure_set(v___f_964_, 0, v___x_963_);
lean_closure_set(v___f_964_, 1, v_toPure_944_);
lean_inc(v_toBind_950_);
lean_inc_ref(v___x_946_);
v___f_965_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__23___boxed), 21, 17);
lean_closure_set(v___f_965_, 0, v_inst_945_);
lean_closure_set(v___f_965_, 1, v___x_963_);
lean_closure_set(v___f_965_, 2, v_toPure_944_);
lean_closure_set(v___f_965_, 3, v___x_946_);
lean_closure_set(v___f_965_, 4, v___x_947_);
lean_closure_set(v___f_965_, 5, v___x_948_);
lean_closure_set(v___f_965_, 6, v___x_949_);
lean_closure_set(v___f_965_, 7, v_toBind_950_);
lean_closure_set(v___f_965_, 8, v___f_964_);
lean_closure_set(v___f_965_, 9, v___x_951_);
lean_closure_set(v___f_965_, 10, v___x_952_);
lean_closure_set(v___f_965_, 11, v___x_953_);
lean_closure_set(v___f_965_, 12, v___f_954_);
lean_closure_set(v___f_965_, 13, v___x_955_);
lean_closure_set(v___f_965_, 14, v___x_956_);
lean_closure_set(v___f_965_, 15, v___x_957_);
lean_closure_set(v___f_965_, 16, v_a_958_);
v_sz_966_ = lean_array_size(v_ids_959_);
v___x_967_ = ((size_t)0ULL);
v___x_3751__overap_968_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_946_, v_ids_959_, v___f_965_, v_sz_966_, v___x_967_, v___x_963_);
v___x_969_ = lean_apply_1(v___x_3751__overap_968_, v_ref_960_);
v___x_970_ = lean_apply_4(v_toBind_950_, lean_box(0), lean_box(0), v___x_969_, v___f_961_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__24___boxed(lean_object** _args){
lean_object* v_toPure_971_ = _args[0];
lean_object* v_inst_972_ = _args[1];
lean_object* v___x_973_ = _args[2];
lean_object* v___x_974_ = _args[3];
lean_object* v___x_975_ = _args[4];
lean_object* v___x_976_ = _args[5];
lean_object* v_toBind_977_ = _args[6];
lean_object* v___x_978_ = _args[7];
lean_object* v___x_979_ = _args[8];
lean_object* v___x_980_ = _args[9];
lean_object* v___f_981_ = _args[10];
lean_object* v___x_982_ = _args[11];
lean_object* v___x_983_ = _args[12];
lean_object* v___x_984_ = _args[13];
lean_object* v_a_985_ = _args[14];
lean_object* v_ids_986_ = _args[15];
lean_object* v_ref_987_ = _args[16];
lean_object* v___f_988_ = _args[17];
lean_object* v_a_989_ = _args[18];
_start:
{
lean_object* v_res_990_; 
v_res_990_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__24(v_toPure_971_, v_inst_972_, v___x_973_, v___x_974_, v___x_975_, v___x_976_, v_toBind_977_, v___x_978_, v___x_979_, v___x_980_, v___f_981_, v___x_982_, v___x_983_, v___x_984_, v_a_985_, v_ids_986_, v_ref_987_, v___f_988_, v_a_989_);
return v_res_990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__25(lean_object* v___x_991_, lean_object* v___x_992_, lean_object* v___f_993_, lean_object* v_a_994_, lean_object* v_ref_995_, lean_object* v_toBind_996_, lean_object* v___f_997_, lean_object* v_a_998_){
_start:
{
lean_object* v___x_3757__overap_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_3757__overap_999_ = l_Lean_activateScoped___redArg(v___x_991_, v___x_992_, v___f_993_, v_a_994_);
v___x_1000_ = lean_apply_1(v___x_3757__overap_999_, v_ref_995_);
v___x_1001_ = lean_apply_4(v_toBind_996_, lean_box(0), lean_box(0), v___x_1000_, v___f_997_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__26(lean_object* v_ids_1002_, lean_object* v___f_1003_, lean_object* v_inst_1004_, lean_object* v_ref_1005_, lean_object* v_toBind_1006_, lean_object* v___f_1007_, lean_object* v_toPure_1008_, lean_object* v_inst_1009_, lean_object* v___x_1010_, lean_object* v___x_1011_, lean_object* v___x_1012_, lean_object* v___x_1013_, lean_object* v___x_1014_, lean_object* v___x_1015_, lean_object* v___x_1016_, lean_object* v___f_1017_, lean_object* v___x_1018_, lean_object* v___x_1019_, lean_object* v___x_1020_, lean_object* v___f_1021_, lean_object* v___x_1022_, lean_object* v_nsStx_1023_, lean_object* v_a_1024_){
_start:
{
lean_object* v___f_1025_; lean_object* v___f_1026_; lean_object* v___f_1027_; lean_object* v___x_1028_; lean_object* v___x_3780__overap_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; 
lean_inc_n(v_toBind_1006_, 3);
lean_inc_n(v_ref_1005_, 3);
lean_inc_n(v_a_1024_, 3);
lean_inc_ref(v_ids_1002_);
v___f_1025_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__21___boxed), 8, 7);
lean_closure_set(v___f_1025_, 0, v_ids_1002_);
lean_closure_set(v___f_1025_, 1, v___f_1003_);
lean_closure_set(v___f_1025_, 2, v_a_1024_);
lean_closure_set(v___f_1025_, 3, v_inst_1004_);
lean_closure_set(v___f_1025_, 4, v_ref_1005_);
lean_closure_set(v___f_1025_, 5, v_toBind_1006_);
lean_closure_set(v___f_1025_, 6, v___f_1007_);
lean_inc_ref(v___x_1020_);
lean_inc_ref(v___x_1019_);
lean_inc_ref(v___x_1018_);
lean_inc(v___f_1017_);
lean_inc_ref_n(v___x_1012_, 2);
lean_inc_ref_n(v___x_1010_, 2);
v___f_1026_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__24___boxed), 19, 18);
lean_closure_set(v___f_1026_, 0, v_toPure_1008_);
lean_closure_set(v___f_1026_, 1, v_inst_1009_);
lean_closure_set(v___f_1026_, 2, v___x_1010_);
lean_closure_set(v___f_1026_, 3, v___x_1011_);
lean_closure_set(v___f_1026_, 4, v___x_1012_);
lean_closure_set(v___f_1026_, 5, v___x_1013_);
lean_closure_set(v___f_1026_, 6, v_toBind_1006_);
lean_closure_set(v___f_1026_, 7, v___x_1014_);
lean_closure_set(v___f_1026_, 8, v___x_1015_);
lean_closure_set(v___f_1026_, 9, v___x_1016_);
lean_closure_set(v___f_1026_, 10, v___f_1017_);
lean_closure_set(v___f_1026_, 11, v___x_1018_);
lean_closure_set(v___f_1026_, 12, v___x_1019_);
lean_closure_set(v___f_1026_, 13, v___x_1020_);
lean_closure_set(v___f_1026_, 14, v_a_1024_);
lean_closure_set(v___f_1026_, 15, v_ids_1002_);
lean_closure_set(v___f_1026_, 16, v_ref_1005_);
lean_closure_set(v___f_1026_, 17, v___f_1025_);
v___f_1027_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__25), 8, 7);
lean_closure_set(v___f_1027_, 0, v___x_1010_);
lean_closure_set(v___f_1027_, 1, v___x_1012_);
lean_closure_set(v___f_1027_, 2, v___f_1021_);
lean_closure_set(v___f_1027_, 3, v_a_1024_);
lean_closure_set(v___f_1027_, 4, v_ref_1005_);
lean_closure_set(v___f_1027_, 5, v_toBind_1006_);
lean_closure_set(v___f_1027_, 6, v___f_1026_);
v___x_1028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1028_, 0, v_a_1024_);
lean_ctor_set(v___x_1028_, 1, v___x_1022_);
v___x_3780__overap_1029_ = l_Lean_Linter_checkAmbiguousOpen___redArg(v___x_1010_, v___x_1012_, v___x_1019_, v___x_1018_, v___f_1017_, v___x_1020_, v_nsStx_1023_, v___x_1028_);
v___x_1030_ = lean_apply_1(v___x_3780__overap_1029_, v_ref_1005_);
v___x_1031_ = lean_apply_4(v_toBind_1006_, lean_box(0), lean_box(0), v___x_1030_, v___f_1027_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__26___boxed(lean_object** _args){
lean_object* v_ids_1032_ = _args[0];
lean_object* v___f_1033_ = _args[1];
lean_object* v_inst_1034_ = _args[2];
lean_object* v_ref_1035_ = _args[3];
lean_object* v_toBind_1036_ = _args[4];
lean_object* v___f_1037_ = _args[5];
lean_object* v_toPure_1038_ = _args[6];
lean_object* v_inst_1039_ = _args[7];
lean_object* v___x_1040_ = _args[8];
lean_object* v___x_1041_ = _args[9];
lean_object* v___x_1042_ = _args[10];
lean_object* v___x_1043_ = _args[11];
lean_object* v___x_1044_ = _args[12];
lean_object* v___x_1045_ = _args[13];
lean_object* v___x_1046_ = _args[14];
lean_object* v___f_1047_ = _args[15];
lean_object* v___x_1048_ = _args[16];
lean_object* v___x_1049_ = _args[17];
lean_object* v___x_1050_ = _args[18];
lean_object* v___f_1051_ = _args[19];
lean_object* v___x_1052_ = _args[20];
lean_object* v_nsStx_1053_ = _args[21];
lean_object* v_a_1054_ = _args[22];
_start:
{
lean_object* v_res_1055_; 
v_res_1055_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__26(v_ids_1032_, v___f_1033_, v_inst_1034_, v_ref_1035_, v_toBind_1036_, v___f_1037_, v_toPure_1038_, v_inst_1039_, v___x_1040_, v___x_1041_, v___x_1042_, v___x_1043_, v___x_1044_, v___x_1045_, v___x_1046_, v___f_1047_, v___x_1048_, v___x_1049_, v___x_1050_, v___f_1051_, v___x_1052_, v_nsStx_1053_, v_a_1054_);
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__29(lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_inst_1058_, lean_object* v___y_1059_, lean_object* v_toBind_1060_, lean_object* v___f_1061_, lean_object* v_a_1062_){
_start:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1063_ = l_Lean_TSyntax_getId(v_a_1056_);
v___x_1064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
lean_ctor_set(v___x_1064_, 1, v_a_1057_);
v___x_1065_ = l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg(v_inst_1058_, v___x_1064_, v___y_1059_);
v___x_1066_ = lean_apply_4(v_toBind_1060_, lean_box(0), lean_box(0), v___x_1065_, v___f_1061_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__29___boxed(lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_inst_1069_, lean_object* v___y_1070_, lean_object* v_toBind_1071_, lean_object* v___f_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__29(v_a_1067_, v_a_1068_, v_inst_1069_, v___y_1070_, v_toBind_1071_, v___f_1072_, v_a_1073_);
lean_dec(v___y_1070_);
lean_dec(v_a_1067_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__27(lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_inst_1077_, lean_object* v_toBind_1078_, lean_object* v___f_1079_, lean_object* v_reportDeprecated_1080_, lean_object* v_____r_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v___f_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
lean_inc(v_toBind_1078_);
lean_inc(v___y_1082_);
lean_inc(v_a_1076_);
lean_inc(v_a_1075_);
v___f_1083_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__29___boxed), 7, 6);
lean_closure_set(v___f_1083_, 0, v_a_1075_);
lean_closure_set(v___f_1083_, 1, v_a_1076_);
lean_closure_set(v___f_1083_, 2, v_inst_1077_);
lean_closure_set(v___f_1083_, 3, v___y_1082_);
lean_closure_set(v___f_1083_, 4, v_toBind_1078_);
lean_closure_set(v___f_1083_, 5, v___f_1079_);
v___x_1084_ = lean_apply_2(v_reportDeprecated_1080_, v_a_1075_, v_a_1076_);
v___x_1085_ = lean_apply_4(v_toBind_1078_, lean_box(0), lean_box(0), v___x_1084_, v___f_1083_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__27___boxed(lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_inst_1088_, lean_object* v_toBind_1089_, lean_object* v___f_1090_, lean_object* v_reportDeprecated_1091_, lean_object* v_____r_1092_, lean_object* v___y_1093_){
_start:
{
lean_object* v_res_1094_; 
v_res_1094_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__27(v_a_1086_, v_a_1087_, v_inst_1088_, v_toBind_1089_, v___f_1090_, v_reportDeprecated_1091_, v_____r_1092_, v___y_1093_);
lean_dec(v___y_1093_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__30(lean_object* v___f_1095_, lean_object* v___x_1096_, lean_object* v___y_1097_, lean_object* v___x_1098_, lean_object* v___x_1099_, lean_object* v___x_1100_, lean_object* v___x_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_toBind_1104_, lean_object* v___f_1105_, lean_object* v_a_1106_){
_start:
{
uint8_t v_enabled_1107_; 
v_enabled_1107_ = lean_ctor_get_uint8(v_a_1106_, sizeof(void*)*3);
if (v_enabled_1107_ == 0)
{
lean_object* v___x_1108_; 
lean_dec(v___f_1105_);
lean_dec(v_toBind_1104_);
lean_dec(v_a_1103_);
lean_dec(v_a_1102_);
lean_dec_ref(v___x_1101_);
lean_dec_ref(v___x_1100_);
lean_dec_ref(v___x_1099_);
lean_dec_ref(v___x_1098_);
lean_inc(v___y_1097_);
v___x_1108_ = lean_apply_2(v___f_1095_, v___x_1096_, v___y_1097_);
return v___x_1108_;
}
else
{
lean_object* v___x_1109_; lean_object* v___x_3815__overap_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
lean_dec(v___f_1095_);
v___x_1109_ = lean_box(0);
v___x_3815__overap_1110_ = l_Lean_Elab_addConstInfo___redArg(v___x_1098_, v___x_1099_, v___x_1100_, v___x_1101_, v_a_1102_, v_a_1103_, v___x_1109_);
lean_inc(v___y_1097_);
v___x_1111_ = lean_apply_1(v___x_3815__overap_1110_, v___y_1097_);
v___x_1112_ = lean_apply_4(v_toBind_1104_, lean_box(0), lean_box(0), v___x_1111_, v___f_1105_);
return v___x_1112_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__30___boxed(lean_object* v___f_1113_, lean_object* v___x_1114_, lean_object* v___y_1115_, lean_object* v___x_1116_, lean_object* v___x_1117_, lean_object* v___x_1118_, lean_object* v___x_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_toBind_1122_, lean_object* v___f_1123_, lean_object* v_a_1124_){
_start:
{
lean_object* v_res_1125_; 
v_res_1125_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__30(v___f_1113_, v___x_1114_, v___y_1115_, v___x_1116_, v___x_1117_, v___x_1118_, v___x_1119_, v_a_1120_, v_a_1121_, v_toBind_1122_, v___f_1123_, v_a_1124_);
lean_dec_ref(v_a_1124_);
lean_dec(v___y_1115_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__28(lean_object* v_inst_1126_, lean_object* v_a_1127_, lean_object* v_inst_1128_, lean_object* v_toBind_1129_, lean_object* v___f_1130_, lean_object* v_reportDeprecated_1131_, lean_object* v___y_1132_, lean_object* v___x_1133_, lean_object* v___x_1134_, lean_object* v___x_1135_, lean_object* v___x_1136_, lean_object* v___x_1137_, lean_object* v_a_1138_){
_start:
{
lean_object* v_getInfoState_1139_; lean_object* v___f_1140_; lean_object* v___f_1141_; lean_object* v___f_1142_; lean_object* v___x_1143_; 
v_getInfoState_1139_ = lean_ctor_get(v_inst_1126_, 0);
lean_inc(v_getInfoState_1139_);
lean_dec_ref(v_inst_1126_);
lean_inc_n(v_toBind_1129_, 2);
lean_inc(v_a_1138_);
lean_inc(v_a_1127_);
v___f_1140_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__27___boxed), 8, 6);
lean_closure_set(v___f_1140_, 0, v_a_1127_);
lean_closure_set(v___f_1140_, 1, v_a_1138_);
lean_closure_set(v___f_1140_, 2, v_inst_1128_);
lean_closure_set(v___f_1140_, 3, v_toBind_1129_);
lean_closure_set(v___f_1140_, 4, v___f_1130_);
lean_closure_set(v___f_1140_, 5, v_reportDeprecated_1131_);
lean_inc_n(v___y_1132_, 2);
lean_inc_ref(v___f_1140_);
v___f_1141_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__12___boxed), 3, 2);
lean_closure_set(v___f_1141_, 0, v___f_1140_);
lean_closure_set(v___f_1141_, 1, v___y_1132_);
v___f_1142_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__30___boxed), 12, 11);
lean_closure_set(v___f_1142_, 0, v___f_1140_);
lean_closure_set(v___f_1142_, 1, v___x_1133_);
lean_closure_set(v___f_1142_, 2, v___y_1132_);
lean_closure_set(v___f_1142_, 3, v___x_1134_);
lean_closure_set(v___f_1142_, 4, v___x_1135_);
lean_closure_set(v___f_1142_, 5, v___x_1136_);
lean_closure_set(v___f_1142_, 6, v___x_1137_);
lean_closure_set(v___f_1142_, 7, v_a_1127_);
lean_closure_set(v___f_1142_, 8, v_a_1138_);
lean_closure_set(v___f_1142_, 9, v_toBind_1129_);
lean_closure_set(v___f_1142_, 10, v___f_1141_);
v___x_1143_ = lean_apply_4(v_toBind_1129_, lean_box(0), lean_box(0), v_getInfoState_1139_, v___f_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__28___boxed(lean_object* v_inst_1144_, lean_object* v_a_1145_, lean_object* v_inst_1146_, lean_object* v_toBind_1147_, lean_object* v___f_1148_, lean_object* v_reportDeprecated_1149_, lean_object* v___y_1150_, lean_object* v___x_1151_, lean_object* v___x_1152_, lean_object* v___x_1153_, lean_object* v___x_1154_, lean_object* v___x_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__28(v_inst_1144_, v_a_1145_, v_inst_1146_, v_toBind_1147_, v___f_1148_, v_reportDeprecated_1149_, v___y_1150_, v___x_1151_, v___x_1152_, v___x_1153_, v___x_1154_, v___x_1155_, v_a_1156_);
lean_dec(v___y_1150_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__31(lean_object* v_inst_1158_, lean_object* v_inst_1159_, lean_object* v_toBind_1160_, lean_object* v___f_1161_, lean_object* v_reportDeprecated_1162_, lean_object* v___x_1163_, lean_object* v___x_1164_, lean_object* v___x_1165_, lean_object* v___x_1166_, lean_object* v___x_1167_, lean_object* v___x_1168_, lean_object* v___x_1169_, lean_object* v___x_1170_, lean_object* v___f_1171_, lean_object* v___x_1172_, lean_object* v___x_1173_, lean_object* v___x_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_x_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_){
_start:
{
lean_object* v___f_1180_; lean_object* v___x_3849__overap_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
lean_inc_ref(v___x_1166_);
lean_inc_ref(v___x_1164_);
lean_inc_n(v___y_1179_, 2);
lean_inc(v_toBind_1160_);
lean_inc(v_a_1176_);
v___f_1180_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__28___boxed), 13, 12);
lean_closure_set(v___f_1180_, 0, v_inst_1158_);
lean_closure_set(v___f_1180_, 1, v_a_1176_);
lean_closure_set(v___f_1180_, 2, v_inst_1159_);
lean_closure_set(v___f_1180_, 3, v_toBind_1160_);
lean_closure_set(v___f_1180_, 4, v___f_1161_);
lean_closure_set(v___f_1180_, 5, v_reportDeprecated_1162_);
lean_closure_set(v___f_1180_, 6, v___y_1179_);
lean_closure_set(v___f_1180_, 7, v___x_1163_);
lean_closure_set(v___f_1180_, 8, v___x_1164_);
lean_closure_set(v___f_1180_, 9, v___x_1165_);
lean_closure_set(v___f_1180_, 10, v___x_1166_);
lean_closure_set(v___f_1180_, 11, v___x_1167_);
v___x_3849__overap_1181_ = l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg(v___x_1164_, v___x_1166_, v___x_1168_, v___x_1169_, v___x_1170_, v___f_1171_, v___x_1172_, v___x_1173_, v___x_1174_, v_a_1175_, v_a_1176_);
v___x_1182_ = lean_apply_1(v___x_3849__overap_1181_, v___y_1179_);
v___x_1183_ = lean_apply_4(v_toBind_1160_, lean_box(0), lean_box(0), v___x_1182_, v___f_1180_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__31___boxed(lean_object** _args){
lean_object* v_inst_1184_ = _args[0];
lean_object* v_inst_1185_ = _args[1];
lean_object* v_toBind_1186_ = _args[2];
lean_object* v___f_1187_ = _args[3];
lean_object* v_reportDeprecated_1188_ = _args[4];
lean_object* v___x_1189_ = _args[5];
lean_object* v___x_1190_ = _args[6];
lean_object* v___x_1191_ = _args[7];
lean_object* v___x_1192_ = _args[8];
lean_object* v___x_1193_ = _args[9];
lean_object* v___x_1194_ = _args[10];
lean_object* v___x_1195_ = _args[11];
lean_object* v___x_1196_ = _args[12];
lean_object* v___f_1197_ = _args[13];
lean_object* v___x_1198_ = _args[14];
lean_object* v___x_1199_ = _args[15];
lean_object* v___x_1200_ = _args[16];
lean_object* v_a_1201_ = _args[17];
lean_object* v_a_1202_ = _args[18];
lean_object* v_x_1203_ = _args[19];
lean_object* v___y_1204_ = _args[20];
lean_object* v___y_1205_ = _args[21];
_start:
{
lean_object* v_res_1206_; 
v_res_1206_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__31(v_inst_1184_, v_inst_1185_, v_toBind_1186_, v___f_1187_, v_reportDeprecated_1188_, v___x_1189_, v___x_1190_, v___x_1191_, v___x_1192_, v___x_1193_, v___x_1194_, v___x_1195_, v___x_1196_, v___f_1197_, v___x_1198_, v___x_1199_, v___x_1200_, v_a_1201_, v_a_1202_, v_x_1203_, v___y_1204_, v___y_1205_);
lean_dec(v___y_1205_);
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__32(lean_object* v_toPure_1207_, lean_object* v_inst_1208_, lean_object* v_inst_1209_, lean_object* v_toBind_1210_, lean_object* v_reportDeprecated_1211_, lean_object* v___x_1212_, lean_object* v___x_1213_, lean_object* v___x_1214_, lean_object* v___x_1215_, lean_object* v___x_1216_, lean_object* v___x_1217_, lean_object* v___x_1218_, lean_object* v___f_1219_, lean_object* v___x_1220_, lean_object* v___x_1221_, lean_object* v___x_1222_, lean_object* v_a_1223_, lean_object* v_ids_1224_, lean_object* v_ref_1225_, lean_object* v___f_1226_, lean_object* v_a_1227_){
_start:
{
lean_object* v___x_1228_; lean_object* v___f_1229_; lean_object* v___f_1230_; size_t v_sz_1231_; size_t v___x_1232_; lean_object* v___x_3869__overap_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1228_ = lean_box(0);
v___f_1229_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__8), 3, 2);
lean_closure_set(v___f_1229_, 0, v___x_1228_);
lean_closure_set(v___f_1229_, 1, v_toPure_1207_);
lean_inc_ref(v___x_1212_);
lean_inc(v_toBind_1210_);
v___f_1230_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__31___boxed), 22, 18);
lean_closure_set(v___f_1230_, 0, v_inst_1208_);
lean_closure_set(v___f_1230_, 1, v_inst_1209_);
lean_closure_set(v___f_1230_, 2, v_toBind_1210_);
lean_closure_set(v___f_1230_, 3, v___f_1229_);
lean_closure_set(v___f_1230_, 4, v_reportDeprecated_1211_);
lean_closure_set(v___f_1230_, 5, v___x_1228_);
lean_closure_set(v___f_1230_, 6, v___x_1212_);
lean_closure_set(v___f_1230_, 7, v___x_1213_);
lean_closure_set(v___f_1230_, 8, v___x_1214_);
lean_closure_set(v___f_1230_, 9, v___x_1215_);
lean_closure_set(v___f_1230_, 10, v___x_1216_);
lean_closure_set(v___f_1230_, 11, v___x_1217_);
lean_closure_set(v___f_1230_, 12, v___x_1218_);
lean_closure_set(v___f_1230_, 13, v___f_1219_);
lean_closure_set(v___f_1230_, 14, v___x_1220_);
lean_closure_set(v___f_1230_, 15, v___x_1221_);
lean_closure_set(v___f_1230_, 16, v___x_1222_);
lean_closure_set(v___f_1230_, 17, v_a_1223_);
v_sz_1231_ = lean_array_size(v_ids_1224_);
v___x_1232_ = ((size_t)0ULL);
v___x_3869__overap_1233_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1212_, v_ids_1224_, v___f_1230_, v_sz_1231_, v___x_1232_, v___x_1228_);
v___x_1234_ = lean_apply_1(v___x_3869__overap_1233_, v_ref_1225_);
v___x_1235_ = lean_apply_4(v_toBind_1210_, lean_box(0), lean_box(0), v___x_1234_, v___f_1226_);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__32___boxed(lean_object** _args){
lean_object* v_toPure_1236_ = _args[0];
lean_object* v_inst_1237_ = _args[1];
lean_object* v_inst_1238_ = _args[2];
lean_object* v_toBind_1239_ = _args[3];
lean_object* v_reportDeprecated_1240_ = _args[4];
lean_object* v___x_1241_ = _args[5];
lean_object* v___x_1242_ = _args[6];
lean_object* v___x_1243_ = _args[7];
lean_object* v___x_1244_ = _args[8];
lean_object* v___x_1245_ = _args[9];
lean_object* v___x_1246_ = _args[10];
lean_object* v___x_1247_ = _args[11];
lean_object* v___f_1248_ = _args[12];
lean_object* v___x_1249_ = _args[13];
lean_object* v___x_1250_ = _args[14];
lean_object* v___x_1251_ = _args[15];
lean_object* v_a_1252_ = _args[16];
lean_object* v_ids_1253_ = _args[17];
lean_object* v_ref_1254_ = _args[18];
lean_object* v___f_1255_ = _args[19];
lean_object* v_a_1256_ = _args[20];
_start:
{
lean_object* v_res_1257_; 
v_res_1257_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__32(v_toPure_1236_, v_inst_1237_, v_inst_1238_, v_toBind_1239_, v_reportDeprecated_1240_, v___x_1241_, v___x_1242_, v___x_1243_, v___x_1244_, v___x_1245_, v___x_1246_, v___x_1247_, v___f_1248_, v___x_1249_, v___x_1250_, v___x_1251_, v_a_1252_, v_ids_1253_, v_ref_1254_, v___f_1255_, v_a_1256_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__33(lean_object* v_toPure_1258_, lean_object* v_inst_1259_, lean_object* v_inst_1260_, lean_object* v_toBind_1261_, lean_object* v_reportDeprecated_1262_, lean_object* v___x_1263_, lean_object* v___x_1264_, lean_object* v___x_1265_, lean_object* v___x_1266_, lean_object* v___x_1267_, lean_object* v___x_1268_, lean_object* v___x_1269_, lean_object* v___f_1270_, lean_object* v___x_1271_, lean_object* v___x_1272_, lean_object* v___x_1273_, lean_object* v_ids_1274_, lean_object* v_ref_1275_, lean_object* v___f_1276_, lean_object* v_ns_1277_, lean_object* v_a_1278_){
_start:
{
lean_object* v___f_1279_; lean_object* v___x_3886__overap_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
lean_inc(v_ref_1275_);
lean_inc(v_a_1278_);
lean_inc_ref(v___x_1273_);
lean_inc_ref(v___x_1272_);
lean_inc_ref(v___x_1271_);
lean_inc(v___f_1270_);
lean_inc_ref(v___x_1265_);
lean_inc_ref(v___x_1263_);
lean_inc(v_toBind_1261_);
v___f_1279_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__32___boxed), 21, 20);
lean_closure_set(v___f_1279_, 0, v_toPure_1258_);
lean_closure_set(v___f_1279_, 1, v_inst_1259_);
lean_closure_set(v___f_1279_, 2, v_inst_1260_);
lean_closure_set(v___f_1279_, 3, v_toBind_1261_);
lean_closure_set(v___f_1279_, 4, v_reportDeprecated_1262_);
lean_closure_set(v___f_1279_, 5, v___x_1263_);
lean_closure_set(v___f_1279_, 6, v___x_1264_);
lean_closure_set(v___f_1279_, 7, v___x_1265_);
lean_closure_set(v___f_1279_, 8, v___x_1266_);
lean_closure_set(v___f_1279_, 9, v___x_1267_);
lean_closure_set(v___f_1279_, 10, v___x_1268_);
lean_closure_set(v___f_1279_, 11, v___x_1269_);
lean_closure_set(v___f_1279_, 12, v___f_1270_);
lean_closure_set(v___f_1279_, 13, v___x_1271_);
lean_closure_set(v___f_1279_, 14, v___x_1272_);
lean_closure_set(v___f_1279_, 15, v___x_1273_);
lean_closure_set(v___f_1279_, 16, v_a_1278_);
lean_closure_set(v___f_1279_, 17, v_ids_1274_);
lean_closure_set(v___f_1279_, 18, v_ref_1275_);
lean_closure_set(v___f_1279_, 19, v___f_1276_);
v___x_3886__overap_1280_ = l_Lean_Linter_checkAmbiguousOpen___redArg(v___x_1263_, v___x_1265_, v___x_1272_, v___x_1271_, v___f_1270_, v___x_1273_, v_ns_1277_, v_a_1278_);
v___x_1281_ = lean_apply_1(v___x_3886__overap_1280_, v_ref_1275_);
v___x_1282_ = lean_apply_4(v_toBind_1261_, lean_box(0), lean_box(0), v___x_1281_, v___f_1279_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__33___boxed(lean_object** _args){
lean_object* v_toPure_1283_ = _args[0];
lean_object* v_inst_1284_ = _args[1];
lean_object* v_inst_1285_ = _args[2];
lean_object* v_toBind_1286_ = _args[3];
lean_object* v_reportDeprecated_1287_ = _args[4];
lean_object* v___x_1288_ = _args[5];
lean_object* v___x_1289_ = _args[6];
lean_object* v___x_1290_ = _args[7];
lean_object* v___x_1291_ = _args[8];
lean_object* v___x_1292_ = _args[9];
lean_object* v___x_1293_ = _args[10];
lean_object* v___x_1294_ = _args[11];
lean_object* v___f_1295_ = _args[12];
lean_object* v___x_1296_ = _args[13];
lean_object* v___x_1297_ = _args[14];
lean_object* v___x_1298_ = _args[15];
lean_object* v_ids_1299_ = _args[16];
lean_object* v_ref_1300_ = _args[17];
lean_object* v___f_1301_ = _args[18];
lean_object* v_ns_1302_ = _args[19];
lean_object* v_a_1303_ = _args[20];
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__33(v_toPure_1283_, v_inst_1284_, v_inst_1285_, v_toBind_1286_, v_reportDeprecated_1287_, v___x_1288_, v___x_1289_, v___x_1290_, v___x_1291_, v___x_1292_, v___x_1293_, v___x_1294_, v___f_1295_, v___x_1296_, v___x_1297_, v___x_1298_, v_ids_1299_, v_ref_1300_, v___f_1301_, v_ns_1302_, v_a_1303_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__36(lean_object* v___x_1305_, lean_object* v___x_1306_, lean_object* v___f_1307_, lean_object* v_toBind_1308_, lean_object* v___f_1309_, lean_object* v_a_1310_, lean_object* v_x_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v___x_3901__overap_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_3901__overap_1314_ = l_Lean_activateScoped___redArg(v___x_1305_, v___x_1306_, v___f_1307_, v_a_1310_);
lean_inc(v___y_1313_);
v___x_1315_ = lean_apply_1(v___x_3901__overap_1314_, v___y_1313_);
v___x_1316_ = lean_apply_4(v_toBind_1308_, lean_box(0), lean_box(0), v___x_1315_, v___f_1309_);
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__36___boxed(lean_object* v___x_1317_, lean_object* v___x_1318_, lean_object* v___f_1319_, lean_object* v_toBind_1320_, lean_object* v___f_1321_, lean_object* v_a_1322_, lean_object* v_x_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__36(v___x_1317_, v___x_1318_, v___f_1319_, v_toBind_1320_, v___f_1321_, v_a_1322_, v_x_1323_, v___y_1324_, v___y_1325_);
lean_dec(v___y_1325_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__35(lean_object* v___x_1327_, lean_object* v___f_1328_, lean_object* v_a_1329_, lean_object* v___x_1330_, lean_object* v___y_1331_, lean_object* v_toBind_1332_, lean_object* v___f_1333_, lean_object* v_a_1334_){
_start:
{
lean_object* v___x_3911__overap_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_3911__overap_1335_ = l_List_forIn_x27_loop___redArg(v___x_1327_, v___f_1328_, v_a_1329_, v___x_1330_);
lean_inc(v___y_1331_);
v___x_1336_ = lean_apply_1(v___x_3911__overap_1335_, v___y_1331_);
v___x_1337_ = lean_apply_4(v_toBind_1332_, lean_box(0), lean_box(0), v___x_1336_, v___f_1333_);
return v___x_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__35___boxed(lean_object* v___x_1338_, lean_object* v___f_1339_, lean_object* v_a_1340_, lean_object* v___x_1341_, lean_object* v___y_1342_, lean_object* v_toBind_1343_, lean_object* v___f_1344_, lean_object* v_a_1345_){
_start:
{
lean_object* v_res_1346_; 
v_res_1346_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__35(v___x_1338_, v___f_1339_, v_a_1340_, v___x_1341_, v___y_1342_, v_toBind_1343_, v___f_1344_, v_a_1345_);
lean_dec(v___y_1342_);
lean_dec(v_a_1340_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__34(lean_object* v___x_1347_, lean_object* v___f_1348_, lean_object* v___x_1349_, lean_object* v___y_1350_, lean_object* v_toBind_1351_, lean_object* v___f_1352_, lean_object* v___x_1353_, lean_object* v___x_1354_, lean_object* v___x_1355_, lean_object* v___f_1356_, lean_object* v___x_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_){
_start:
{
lean_object* v___f_1360_; lean_object* v___x_3924__overap_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
lean_inc(v_toBind_1351_);
lean_inc_n(v___y_1350_, 2);
lean_inc(v_a_1359_);
lean_inc_ref(v___x_1347_);
v___f_1360_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__35___boxed), 8, 7);
lean_closure_set(v___f_1360_, 0, v___x_1347_);
lean_closure_set(v___f_1360_, 1, v___f_1348_);
lean_closure_set(v___f_1360_, 2, v_a_1359_);
lean_closure_set(v___f_1360_, 3, v___x_1349_);
lean_closure_set(v___f_1360_, 4, v___y_1350_);
lean_closure_set(v___f_1360_, 5, v_toBind_1351_);
lean_closure_set(v___f_1360_, 6, v___f_1352_);
v___x_3924__overap_1361_ = l_Lean_Linter_checkAmbiguousOpen___redArg(v___x_1347_, v___x_1353_, v___x_1354_, v___x_1355_, v___f_1356_, v___x_1357_, v_a_1358_, v_a_1359_);
v___x_1362_ = lean_apply_1(v___x_3924__overap_1361_, v___y_1350_);
v___x_1363_ = lean_apply_4(v_toBind_1351_, lean_box(0), lean_box(0), v___x_1362_, v___f_1360_);
return v___x_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__34___boxed(lean_object* v___x_1364_, lean_object* v___f_1365_, lean_object* v___x_1366_, lean_object* v___y_1367_, lean_object* v_toBind_1368_, lean_object* v___f_1369_, lean_object* v___x_1370_, lean_object* v___x_1371_, lean_object* v___x_1372_, lean_object* v___f_1373_, lean_object* v___x_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__34(v___x_1364_, v___f_1365_, v___x_1366_, v___y_1367_, v_toBind_1368_, v___f_1369_, v___x_1370_, v___x_1371_, v___x_1372_, v___f_1373_, v___x_1374_, v_a_1375_, v_a_1376_);
lean_dec(v___y_1367_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__37(lean_object* v___x_1378_, lean_object* v___f_1379_, lean_object* v___x_1380_, lean_object* v_toBind_1381_, lean_object* v___f_1382_, lean_object* v___x_1383_, lean_object* v___x_1384_, lean_object* v___x_1385_, lean_object* v___f_1386_, lean_object* v___x_1387_, lean_object* v___x_1388_, lean_object* v_a_1389_, lean_object* v_x_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_){
_start:
{
lean_object* v___f_1393_; lean_object* v___x_3940__overap_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; 
lean_inc(v_a_1389_);
lean_inc_ref(v___x_1387_);
lean_inc_ref(v___x_1383_);
lean_inc(v_toBind_1381_);
lean_inc_n(v___y_1392_, 2);
lean_inc_ref(v___x_1378_);
v___f_1393_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__34___boxed), 13, 12);
lean_closure_set(v___f_1393_, 0, v___x_1378_);
lean_closure_set(v___f_1393_, 1, v___f_1379_);
lean_closure_set(v___f_1393_, 2, v___x_1380_);
lean_closure_set(v___f_1393_, 3, v___y_1392_);
lean_closure_set(v___f_1393_, 4, v_toBind_1381_);
lean_closure_set(v___f_1393_, 5, v___f_1382_);
lean_closure_set(v___f_1393_, 6, v___x_1383_);
lean_closure_set(v___f_1393_, 7, v___x_1384_);
lean_closure_set(v___f_1393_, 8, v___x_1385_);
lean_closure_set(v___f_1393_, 9, v___f_1386_);
lean_closure_set(v___f_1393_, 10, v___x_1387_);
lean_closure_set(v___f_1393_, 11, v_a_1389_);
v___x_3940__overap_1394_ = l_Lean_resolveNamespace___redArg(v___x_1378_, v___x_1387_, v___x_1383_, v___x_1388_, v_a_1389_);
v___x_1395_ = lean_apply_1(v___x_3940__overap_1394_, v___y_1392_);
v___x_1396_ = lean_apply_4(v_toBind_1381_, lean_box(0), lean_box(0), v___x_1395_, v___f_1393_);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__37___boxed(lean_object* v___x_1397_, lean_object* v___f_1398_, lean_object* v___x_1399_, lean_object* v_toBind_1400_, lean_object* v___f_1401_, lean_object* v___x_1402_, lean_object* v___x_1403_, lean_object* v___x_1404_, lean_object* v___f_1405_, lean_object* v___x_1406_, lean_object* v___x_1407_, lean_object* v_a_1408_, lean_object* v_x_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_){
_start:
{
lean_object* v_res_1412_; 
v_res_1412_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__37(v___x_1397_, v___f_1398_, v___x_1399_, v_toBind_1400_, v___f_1401_, v___x_1402_, v___x_1403_, v___x_1404_, v___f_1405_, v___x_1406_, v___x_1407_, v_a_1408_, v_x_1409_, v___y_1410_, v___y_1411_);
lean_dec(v___y_1411_);
return v_res_1412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__40(lean_object* v___x_1413_, lean_object* v___x_1414_, lean_object* v___f_1415_, lean_object* v_a_1416_, lean_object* v___y_1417_, lean_object* v_toBind_1418_, lean_object* v___f_1419_, lean_object* v_a_1420_){
_start:
{
lean_object* v___x_3953__overap_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_3953__overap_1421_ = l_Lean_activateScoped___redArg(v___x_1413_, v___x_1414_, v___f_1415_, v_a_1416_);
lean_inc(v___y_1417_);
v___x_1422_ = lean_apply_1(v___x_3953__overap_1421_, v___y_1417_);
v___x_1423_ = lean_apply_4(v_toBind_1418_, lean_box(0), lean_box(0), v___x_1422_, v___f_1419_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__40___boxed(lean_object* v___x_1424_, lean_object* v___x_1425_, lean_object* v___f_1426_, lean_object* v_a_1427_, lean_object* v___y_1428_, lean_object* v_toBind_1429_, lean_object* v___f_1430_, lean_object* v_a_1431_){
_start:
{
lean_object* v_res_1432_; 
v_res_1432_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__40(v___x_1424_, v___x_1425_, v___f_1426_, v_a_1427_, v___y_1428_, v_toBind_1429_, v___f_1430_, v_a_1431_);
lean_dec(v___y_1428_);
return v_res_1432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__38(lean_object* v___x_1433_, lean_object* v___x_1434_, lean_object* v___f_1435_, lean_object* v_toBind_1436_, lean_object* v___f_1437_, lean_object* v___x_1438_, lean_object* v_inst_1439_, lean_object* v_a_1440_, lean_object* v_x_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_){
_start:
{
lean_object* v___f_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; 
lean_inc(v_toBind_1436_);
lean_inc(v___y_1443_);
lean_inc(v_a_1440_);
v___f_1444_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__40___boxed), 8, 7);
lean_closure_set(v___f_1444_, 0, v___x_1433_);
lean_closure_set(v___f_1444_, 1, v___x_1434_);
lean_closure_set(v___f_1444_, 2, v___f_1435_);
lean_closure_set(v___f_1444_, 3, v_a_1440_);
lean_closure_set(v___f_1444_, 4, v___y_1443_);
lean_closure_set(v___f_1444_, 5, v_toBind_1436_);
lean_closure_set(v___f_1444_, 6, v___f_1437_);
v___x_1445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1445_, 0, v_a_1440_);
lean_ctor_set(v___x_1445_, 1, v___x_1438_);
v___x_1446_ = l___private_Lean_Elab_Open_0__Lean_Elab_OpenDecl_addOpenDecl___redArg(v_inst_1439_, v___x_1445_, v___y_1443_);
v___x_1447_ = lean_apply_4(v_toBind_1436_, lean_box(0), lean_box(0), v___x_1446_, v___f_1444_);
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__38___boxed(lean_object* v___x_1448_, lean_object* v___x_1449_, lean_object* v___f_1450_, lean_object* v_toBind_1451_, lean_object* v___f_1452_, lean_object* v___x_1453_, lean_object* v_inst_1454_, lean_object* v_a_1455_, lean_object* v_x_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_){
_start:
{
lean_object* v_res_1459_; 
v_res_1459_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__38(v___x_1448_, v___x_1449_, v___f_1450_, v_toBind_1451_, v___f_1452_, v___x_1453_, v_inst_1454_, v_a_1455_, v_x_1456_, v___y_1457_, v___y_1458_);
lean_dec(v___y_1458_);
return v_res_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44(lean_object* v_toPure_1468_, lean_object* v_inst_1469_, lean_object* v_toBind_1470_, uint8_t v___x_1471_, lean_object* v___x_1472_, lean_object* v___x_1473_, lean_object* v___x_1474_, lean_object* v_stx_1475_, lean_object* v___f_1476_, lean_object* v___x_1477_, lean_object* v___x_1478_, lean_object* v___f_1479_, lean_object* v___f_1480_, lean_object* v_inst_1481_, lean_object* v_reportDeprecated_1482_, lean_object* v___x_1483_, lean_object* v___x_1484_, lean_object* v___x_1485_, lean_object* v___x_1486_, lean_object* v___x_1487_, lean_object* v___x_1488_, lean_object* v___f_1489_, lean_object* v___x_1490_, lean_object* v___x_1491_, lean_object* v___x_1492_, lean_object* v___f_1493_, lean_object* v___f_1494_, lean_object* v_ref_1495_){
_start:
{
lean_object* v___f_1496_; 
lean_inc(v_toBind_1470_);
lean_inc(v_inst_1469_);
lean_inc(v_ref_1495_);
lean_inc(v_toPure_1468_);
v___f_1496_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__5), 5, 4);
lean_closure_set(v___f_1496_, 0, v_toPure_1468_);
lean_closure_set(v___f_1496_, 1, v_ref_1495_);
lean_closure_set(v___f_1496_, 2, v_inst_1469_);
lean_closure_set(v___f_1496_, 3, v_toBind_1470_);
if (v___x_1471_ == 0)
{
lean_object* v___x_1497_; lean_object* v___x_1498_; uint8_t v___x_1499_; 
v___x_1497_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__0));
lean_inc_ref(v___x_1474_);
lean_inc_ref(v___x_1473_);
lean_inc_ref(v___x_1472_);
v___x_1498_ = l_Lean_Name_mkStr4(v___x_1472_, v___x_1473_, v___x_1474_, v___x_1497_);
lean_inc(v_stx_1475_);
v___x_1499_ = l_Lean_Syntax_isOfKind(v_stx_1475_, v___x_1498_);
lean_dec(v___x_1498_);
if (v___x_1499_ == 0)
{
lean_object* v___x_1500_; lean_object* v___x_1501_; uint8_t v___x_1502_; 
v___x_1500_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__1));
lean_inc_ref(v___x_1474_);
lean_inc_ref(v___x_1473_);
lean_inc_ref(v___x_1472_);
v___x_1501_ = l_Lean_Name_mkStr4(v___x_1472_, v___x_1473_, v___x_1474_, v___x_1500_);
lean_inc(v_stx_1475_);
v___x_1502_ = l_Lean_Syntax_isOfKind(v_stx_1475_, v___x_1501_);
lean_dec(v___x_1501_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1503_; lean_object* v___x_1504_; uint8_t v___x_1505_; 
v___x_1503_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__2));
lean_inc_ref(v___x_1474_);
lean_inc_ref(v___x_1473_);
lean_inc_ref(v___x_1472_);
v___x_1504_ = l_Lean_Name_mkStr4(v___x_1472_, v___x_1473_, v___x_1474_, v___x_1503_);
lean_inc(v_stx_1475_);
v___x_1505_ = l_Lean_Syntax_isOfKind(v_stx_1475_, v___x_1504_);
lean_dec(v___x_1504_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; 
lean_dec(v___f_1494_);
lean_dec_ref(v___f_1493_);
v___x_1506_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__3));
lean_inc_ref(v___x_1474_);
lean_inc_ref(v___x_1473_);
lean_inc_ref(v___x_1472_);
v___x_1507_ = l_Lean_Name_mkStr4(v___x_1472_, v___x_1473_, v___x_1474_, v___x_1506_);
lean_inc(v_stx_1475_);
v___x_1508_ = l_Lean_Syntax_isOfKind(v_stx_1475_, v___x_1507_);
lean_dec(v___x_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___f_1509_; lean_object* v___x_4044__overap_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
lean_dec_ref(v___x_1492_);
lean_dec_ref(v___x_1491_);
lean_dec_ref(v___x_1490_);
lean_dec(v___f_1489_);
lean_dec(v___x_1488_);
lean_dec_ref(v___x_1487_);
lean_dec_ref(v___x_1486_);
lean_dec_ref(v___x_1485_);
lean_dec_ref(v___x_1484_);
lean_dec_ref(v___x_1483_);
lean_dec(v_reportDeprecated_1482_);
lean_dec_ref(v_inst_1481_);
lean_dec_ref(v___f_1480_);
lean_dec_ref(v___f_1479_);
lean_dec_ref(v___x_1478_);
lean_dec(v_stx_1475_);
lean_dec_ref(v___x_1474_);
lean_dec_ref(v___x_1473_);
lean_dec_ref(v___x_1472_);
lean_dec(v_inst_1469_);
lean_dec(v_toPure_1468_);
lean_inc(v_ref_1495_);
v___f_1509_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__6), 3, 2);
lean_closure_set(v___f_1509_, 0, v___f_1476_);
lean_closure_set(v___f_1509_, 1, v_ref_1495_);
v___x_4044__overap_1510_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v___x_1477_);
v___x_1511_ = lean_apply_1(v___x_4044__overap_1510_, v_ref_1495_);
lean_inc(v_toBind_1470_);
v___x_1512_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1511_, v___f_1509_);
v___x_1513_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1512_, v___f_1496_);
return v___x_1513_;
}
else
{
lean_object* v___f_1514_; lean_object* v___f_1515_; lean_object* v___x_1516_; lean_object* v_nsStx_1517_; lean_object* v___x_1518_; lean_object* v___f_1519_; lean_object* v___y_1521_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; 
lean_inc_n(v_ref_1495_, 2);
lean_inc(v___f_1476_);
v___f_1514_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__7), 3, 2);
lean_closure_set(v___f_1514_, 0, v___f_1476_);
lean_closure_set(v___f_1514_, 1, v_ref_1495_);
v___f_1515_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__6), 3, 2);
lean_closure_set(v___f_1515_, 0, v___f_1476_);
lean_closure_set(v___f_1515_, 1, v_ref_1495_);
v___x_1516_ = lean_unsigned_to_nat(0u);
v_nsStx_1517_ = l_Lean_Syntax_getArg(v_stx_1475_, v___x_1516_);
v___x_1518_ = lean_unsigned_to_nat(2u);
v___f_1519_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__9___boxed), 6, 5);
lean_closure_set(v___f_1519_, 0, v___x_1472_);
lean_closure_set(v___f_1519_, 1, v___x_1473_);
lean_closure_set(v___f_1519_, 2, v___x_1474_);
lean_closure_set(v___f_1519_, 3, v___x_1516_);
lean_closure_set(v___f_1519_, 4, v___x_1518_);
v___x_1541_ = l_Lean_Syntax_getArg(v_stx_1475_, v___x_1518_);
lean_dec(v_stx_1475_);
v___x_1542_ = l_Lean_Syntax_getArgs(v___x_1541_);
lean_dec(v___x_1541_);
v___x_1543_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___closed__4));
v___x_1544_ = lean_array_get_size(v___x_1542_);
v___x_1545_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__9));
v___x_1546_ = lean_nat_dec_lt(v___x_1516_, v___x_1544_);
if (v___x_1546_ == 0)
{
lean_dec_ref(v___x_1542_);
v___y_1521_ = v___x_1543_;
goto v___jp_1520_;
}
else
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___f_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; size_t v___x_1552_; size_t v___x_1553_; lean_object* v___x_1554_; lean_object* v_snd_1555_; 
v___x_1547_ = lean_box(v___x_1508_);
v___x_1548_ = lean_box(v___x_1505_);
v___f_1549_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__19___boxed), 4, 2);
lean_closure_set(v___f_1549_, 0, v___x_1547_);
lean_closure_set(v___f_1549_, 1, v___x_1548_);
v___x_1550_ = lean_box(v___x_1546_);
v___x_1551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1550_);
lean_ctor_set(v___x_1551_, 1, v___x_1543_);
v___x_1552_ = ((size_t)0ULL);
v___x_1553_ = lean_usize_of_nat(v___x_1544_);
v___x_1554_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1545_, v___f_1549_, v___x_1542_, v___x_1552_, v___x_1553_, v___x_1551_);
v_snd_1555_ = lean_ctor_get(v___x_1554_, 1);
lean_inc(v_snd_1555_);
lean_dec(v___x_1554_);
v___y_1521_ = v_snd_1555_;
goto v___jp_1520_;
}
v___jp_1520_:
{
size_t v_sz_1522_; size_t v___x_1523_; lean_object* v___x_1524_; 
v_sz_1522_ = lean_array_size(v___y_1521_);
v___x_1523_ = ((size_t)0ULL);
v___x_1524_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1478_, v___f_1519_, v_sz_1522_, v___x_1523_, v___y_1521_);
if (!lean_is_scalar(v___x_1524_))
{
lean_object* v_val_1529_; lean_object* v___x_1530_; size_t v_sz_1531_; lean_object* v_tos_1532_; lean_object* v_froms_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___f_1536_; lean_object* v___x_4072__overap_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
lean_dec_ref(v___f_1515_);
v_val_1529_ = lean_ctor_get(v___x_1524_, 0);
lean_inc_n(v_val_1529_, 2);
lean_dec_ref_known(v___x_1524_, 1);
v___x_1530_ = ((lean_object*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg___lam__6___closed__9));
v_sz_1531_ = lean_array_size(v_val_1529_);
v_tos_1532_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1530_, v___f_1479_, v_sz_1531_, v___x_1523_, v_val_1529_);
v_froms_1533_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1530_, v___f_1480_, v_sz_1531_, v___x_1523_, v_val_1529_);
v___x_1534_ = lean_box(0);
v___x_1535_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___boxed__const__1));
lean_inc(v_nsStx_1517_);
lean_inc(v_ref_1495_);
lean_inc_ref(v___x_1492_);
lean_inc_ref(v___x_1486_);
lean_inc_ref(v___x_1485_);
lean_inc_ref(v___x_1483_);
lean_inc_n(v_toBind_1470_, 2);
v___f_1536_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__18___boxed), 24, 23);
lean_closure_set(v___f_1536_, 0, v_froms_1533_);
lean_closure_set(v___f_1536_, 1, v_tos_1532_);
lean_closure_set(v___f_1536_, 2, v_toPure_1468_);
lean_closure_set(v___f_1536_, 3, v_inst_1481_);
lean_closure_set(v___f_1536_, 4, v_inst_1469_);
lean_closure_set(v___f_1536_, 5, v_toBind_1470_);
lean_closure_set(v___f_1536_, 6, v_reportDeprecated_1482_);
lean_closure_set(v___f_1536_, 7, v___x_1483_);
lean_closure_set(v___f_1536_, 8, v___x_1484_);
lean_closure_set(v___f_1536_, 9, v___x_1485_);
lean_closure_set(v___f_1536_, 10, v___x_1486_);
lean_closure_set(v___f_1536_, 11, v___x_1477_);
lean_closure_set(v___f_1536_, 12, v___x_1487_);
lean_closure_set(v___f_1536_, 13, v___x_1488_);
lean_closure_set(v___f_1536_, 14, v___f_1489_);
lean_closure_set(v___f_1536_, 15, v___x_1490_);
lean_closure_set(v___f_1536_, 16, v___x_1491_);
lean_closure_set(v___f_1536_, 17, v___x_1492_);
lean_closure_set(v___f_1536_, 18, v___x_1535_);
lean_closure_set(v___f_1536_, 19, v_ref_1495_);
lean_closure_set(v___f_1536_, 20, v___f_1514_);
lean_closure_set(v___f_1536_, 21, v___x_1534_);
lean_closure_set(v___f_1536_, 22, v_nsStx_1517_);
v___x_4072__overap_1537_ = l_Lean_resolveUniqueNamespace___redArg(v___x_1483_, v___x_1492_, v___x_1485_, v___x_1486_, v_nsStx_1517_);
v___x_1538_ = lean_apply_1(v___x_4072__overap_1537_, v_ref_1495_);
v___x_1539_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1538_, v___f_1536_);
v___x_1540_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1539_, v___f_1496_);
return v___x_1540_;
}
else
{
lean_object* v___x_4056__overap_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
lean_dec(v_nsStx_1517_);
lean_dec_ref(v___f_1514_);
lean_dec_ref(v___x_1492_);
lean_dec_ref(v___x_1491_);
lean_dec_ref(v___x_1490_);
lean_dec(v___f_1489_);
lean_dec(v___x_1488_);
lean_dec_ref(v___x_1487_);
lean_dec_ref(v___x_1486_);
lean_dec_ref(v___x_1485_);
lean_dec_ref(v___x_1484_);
lean_dec_ref(v___x_1483_);
lean_dec(v_reportDeprecated_1482_);
lean_dec_ref(v_inst_1481_);
lean_dec_ref(v___f_1480_);
lean_dec_ref(v___f_1479_);
lean_dec(v_inst_1469_);
lean_dec(v_toPure_1468_);
v___x_4056__overap_1525_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v___x_1477_);
v___x_1526_ = lean_apply_1(v___x_4056__overap_1525_, v_ref_1495_);
lean_inc(v_toBind_1470_);
v___x_1527_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1526_, v___f_1515_);
v___x_1528_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1527_, v___f_1496_);
return v___x_1528_;
}
}
}
}
else
{
lean_object* v___f_1556_; lean_object* v___x_1557_; lean_object* v_nsStx_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v_ids_1562_; lean_object* v___f_1563_; lean_object* v___x_4101__overap_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; 
lean_dec(v_reportDeprecated_1482_);
lean_dec_ref(v___f_1480_);
lean_dec_ref(v___f_1479_);
lean_dec_ref(v___x_1478_);
lean_dec_ref(v___x_1474_);
lean_dec_ref(v___x_1473_);
lean_dec_ref(v___x_1472_);
lean_inc_n(v_ref_1495_, 2);
v___f_1556_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__6), 3, 2);
lean_closure_set(v___f_1556_, 0, v___f_1476_);
lean_closure_set(v___f_1556_, 1, v_ref_1495_);
v___x_1557_ = lean_unsigned_to_nat(0u);
v_nsStx_1558_ = l_Lean_Syntax_getArg(v_stx_1475_, v___x_1557_);
v___x_1559_ = lean_unsigned_to_nat(2u);
v___x_1560_ = l_Lean_Syntax_getArg(v_stx_1475_, v___x_1559_);
lean_dec(v_stx_1475_);
v___x_1561_ = lean_box(0);
v_ids_1562_ = l_Lean_Syntax_getArgs(v___x_1560_);
lean_dec(v___x_1560_);
lean_inc(v_nsStx_1558_);
lean_inc_ref(v___x_1492_);
lean_inc_ref(v___x_1486_);
lean_inc_ref(v___x_1485_);
lean_inc_ref(v___x_1483_);
lean_inc_n(v_toBind_1470_, 2);
v___f_1563_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__26___boxed), 23, 22);
lean_closure_set(v___f_1563_, 0, v_ids_1562_);
lean_closure_set(v___f_1563_, 1, v___f_1493_);
lean_closure_set(v___f_1563_, 2, v_inst_1469_);
lean_closure_set(v___f_1563_, 3, v_ref_1495_);
lean_closure_set(v___f_1563_, 4, v_toBind_1470_);
lean_closure_set(v___f_1563_, 5, v___f_1556_);
lean_closure_set(v___f_1563_, 6, v_toPure_1468_);
lean_closure_set(v___f_1563_, 7, v_inst_1481_);
lean_closure_set(v___f_1563_, 8, v___x_1483_);
lean_closure_set(v___f_1563_, 9, v___x_1484_);
lean_closure_set(v___f_1563_, 10, v___x_1485_);
lean_closure_set(v___f_1563_, 11, v___x_1486_);
lean_closure_set(v___f_1563_, 12, v___x_1477_);
lean_closure_set(v___f_1563_, 13, v___x_1487_);
lean_closure_set(v___f_1563_, 14, v___x_1488_);
lean_closure_set(v___f_1563_, 15, v___f_1489_);
lean_closure_set(v___f_1563_, 16, v___x_1490_);
lean_closure_set(v___f_1563_, 17, v___x_1491_);
lean_closure_set(v___f_1563_, 18, v___x_1492_);
lean_closure_set(v___f_1563_, 19, v___f_1494_);
lean_closure_set(v___f_1563_, 20, v___x_1561_);
lean_closure_set(v___f_1563_, 21, v_nsStx_1558_);
v___x_4101__overap_1564_ = l_Lean_resolveUniqueNamespace___redArg(v___x_1483_, v___x_1492_, v___x_1485_, v___x_1486_, v_nsStx_1558_);
v___x_1565_ = lean_apply_1(v___x_4101__overap_1564_, v_ref_1495_);
v___x_1566_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1565_, v___f_1563_);
v___x_1567_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1566_, v___f_1496_);
return v___x_1567_;
}
}
else
{
lean_object* v___f_1568_; lean_object* v___x_1569_; lean_object* v_ns_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v_ids_1573_; lean_object* v___f_1574_; lean_object* v___x_4109__overap_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
lean_dec(v___f_1494_);
lean_dec_ref(v___f_1493_);
lean_dec_ref(v___f_1480_);
lean_dec_ref(v___f_1479_);
lean_dec_ref(v___x_1478_);
lean_dec_ref(v___x_1474_);
lean_dec_ref(v___x_1473_);
lean_dec_ref(v___x_1472_);
lean_inc_n(v_ref_1495_, 2);
v___f_1568_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__7), 3, 2);
lean_closure_set(v___f_1568_, 0, v___f_1476_);
lean_closure_set(v___f_1568_, 1, v_ref_1495_);
v___x_1569_ = lean_unsigned_to_nat(0u);
v_ns_1570_ = l_Lean_Syntax_getArg(v_stx_1475_, v___x_1569_);
v___x_1571_ = lean_unsigned_to_nat(2u);
v___x_1572_ = l_Lean_Syntax_getArg(v_stx_1475_, v___x_1571_);
lean_dec(v_stx_1475_);
v_ids_1573_ = l_Lean_Syntax_getArgs(v___x_1572_);
lean_dec(v___x_1572_);
lean_inc(v_ns_1570_);
lean_inc_ref(v___x_1492_);
lean_inc_ref(v___x_1486_);
lean_inc_ref(v___x_1485_);
lean_inc_ref(v___x_1483_);
lean_inc_n(v_toBind_1470_, 2);
v___f_1574_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__33___boxed), 21, 20);
lean_closure_set(v___f_1574_, 0, v_toPure_1468_);
lean_closure_set(v___f_1574_, 1, v_inst_1481_);
lean_closure_set(v___f_1574_, 2, v_inst_1469_);
lean_closure_set(v___f_1574_, 3, v_toBind_1470_);
lean_closure_set(v___f_1574_, 4, v_reportDeprecated_1482_);
lean_closure_set(v___f_1574_, 5, v___x_1483_);
lean_closure_set(v___f_1574_, 6, v___x_1484_);
lean_closure_set(v___f_1574_, 7, v___x_1485_);
lean_closure_set(v___f_1574_, 8, v___x_1486_);
lean_closure_set(v___f_1574_, 9, v___x_1477_);
lean_closure_set(v___f_1574_, 10, v___x_1487_);
lean_closure_set(v___f_1574_, 11, v___x_1488_);
lean_closure_set(v___f_1574_, 12, v___f_1489_);
lean_closure_set(v___f_1574_, 13, v___x_1490_);
lean_closure_set(v___f_1574_, 14, v___x_1491_);
lean_closure_set(v___f_1574_, 15, v___x_1492_);
lean_closure_set(v___f_1574_, 16, v_ids_1573_);
lean_closure_set(v___f_1574_, 17, v_ref_1495_);
lean_closure_set(v___f_1574_, 18, v___f_1568_);
lean_closure_set(v___f_1574_, 19, v_ns_1570_);
v___x_4109__overap_1575_ = l_Lean_resolveNamespace___redArg(v___x_1483_, v___x_1492_, v___x_1485_, v___x_1486_, v_ns_1570_);
v___x_1576_ = lean_apply_1(v___x_4109__overap_1575_, v_ref_1495_);
v___x_1577_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1576_, v___f_1574_);
v___x_1578_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1577_, v___f_1496_);
return v___x_1578_;
}
}
else
{
lean_object* v___f_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v_nss_1582_; lean_object* v___x_1583_; lean_object* v___f_1584_; lean_object* v___f_1585_; lean_object* v___f_1586_; size_t v_sz_1587_; size_t v___x_1588_; lean_object* v___x_4121__overap_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_dec_ref(v___f_1493_);
lean_dec(v___x_1488_);
lean_dec_ref(v___x_1487_);
lean_dec_ref(v___x_1484_);
lean_dec(v_reportDeprecated_1482_);
lean_dec_ref(v_inst_1481_);
lean_dec_ref(v___f_1480_);
lean_dec_ref(v___f_1479_);
lean_dec_ref(v___x_1478_);
lean_dec_ref(v___x_1477_);
lean_dec_ref(v___x_1474_);
lean_dec_ref(v___x_1473_);
lean_dec_ref(v___x_1472_);
lean_dec(v_inst_1469_);
lean_inc(v_ref_1495_);
v___f_1579_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__7), 3, 2);
lean_closure_set(v___f_1579_, 0, v___f_1476_);
lean_closure_set(v___f_1579_, 1, v_ref_1495_);
v___x_1580_ = lean_unsigned_to_nat(1u);
v___x_1581_ = l_Lean_Syntax_getArg(v_stx_1475_, v___x_1580_);
lean_dec(v_stx_1475_);
v_nss_1582_ = l_Lean_Syntax_getArgs(v___x_1581_);
lean_dec(v___x_1581_);
v___x_1583_ = lean_box(0);
v___f_1584_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__8), 3, 2);
lean_closure_set(v___f_1584_, 0, v___x_1583_);
lean_closure_set(v___f_1584_, 1, v_toPure_1468_);
lean_inc_ref(v___f_1584_);
lean_inc_n(v_toBind_1470_, 3);
lean_inc_ref(v___x_1485_);
lean_inc_ref_n(v___x_1483_, 2);
v___f_1585_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__36___boxed), 9, 5);
lean_closure_set(v___f_1585_, 0, v___x_1483_);
lean_closure_set(v___f_1585_, 1, v___x_1485_);
lean_closure_set(v___f_1585_, 2, v___f_1494_);
lean_closure_set(v___f_1585_, 3, v_toBind_1470_);
lean_closure_set(v___f_1585_, 4, v___f_1584_);
v___f_1586_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__37___boxed), 15, 11);
lean_closure_set(v___f_1586_, 0, v___x_1483_);
lean_closure_set(v___f_1586_, 1, v___f_1585_);
lean_closure_set(v___f_1586_, 2, v___x_1583_);
lean_closure_set(v___f_1586_, 3, v_toBind_1470_);
lean_closure_set(v___f_1586_, 4, v___f_1584_);
lean_closure_set(v___f_1586_, 5, v___x_1485_);
lean_closure_set(v___f_1586_, 6, v___x_1491_);
lean_closure_set(v___f_1586_, 7, v___x_1490_);
lean_closure_set(v___f_1586_, 8, v___f_1489_);
lean_closure_set(v___f_1586_, 9, v___x_1492_);
lean_closure_set(v___f_1586_, 10, v___x_1486_);
v_sz_1587_ = lean_array_size(v_nss_1582_);
v___x_1588_ = ((size_t)0ULL);
v___x_4121__overap_1589_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1483_, v_nss_1582_, v___f_1586_, v_sz_1587_, v___x_1588_, v___x_1583_);
v___x_1590_ = lean_apply_1(v___x_4121__overap_1589_, v_ref_1495_);
v___x_1591_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1590_, v___f_1579_);
v___x_1592_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1591_, v___f_1496_);
return v___x_1592_;
}
}
else
{
lean_object* v___f_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v_nss_1597_; lean_object* v___x_1598_; lean_object* v___f_1599_; lean_object* v___f_1600_; lean_object* v___f_1601_; size_t v_sz_1602_; size_t v___x_1603_; lean_object* v___x_4134__overap_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
lean_dec_ref(v___f_1493_);
lean_dec(v___x_1488_);
lean_dec_ref(v___x_1487_);
lean_dec_ref(v___x_1484_);
lean_dec(v_reportDeprecated_1482_);
lean_dec_ref(v_inst_1481_);
lean_dec_ref(v___f_1480_);
lean_dec_ref(v___f_1479_);
lean_dec_ref(v___x_1478_);
lean_dec_ref(v___x_1477_);
lean_dec_ref(v___x_1474_);
lean_dec_ref(v___x_1473_);
lean_dec_ref(v___x_1472_);
lean_inc(v_ref_1495_);
v___f_1593_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__7), 3, 2);
lean_closure_set(v___f_1593_, 0, v___f_1476_);
lean_closure_set(v___f_1593_, 1, v_ref_1495_);
v___x_1594_ = lean_unsigned_to_nat(0u);
v___x_1595_ = l_Lean_Syntax_getArg(v_stx_1475_, v___x_1594_);
lean_dec(v_stx_1475_);
v___x_1596_ = lean_box(0);
v_nss_1597_ = l_Lean_Syntax_getArgs(v___x_1595_);
lean_dec(v___x_1595_);
v___x_1598_ = lean_box(0);
v___f_1599_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__8), 3, 2);
lean_closure_set(v___f_1599_, 0, v___x_1598_);
lean_closure_set(v___f_1599_, 1, v_toPure_1468_);
lean_inc_ref(v___f_1599_);
lean_inc_n(v_toBind_1470_, 3);
lean_inc_ref(v___x_1485_);
lean_inc_ref_n(v___x_1483_, 2);
v___f_1600_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__38___boxed), 11, 7);
lean_closure_set(v___f_1600_, 0, v___x_1483_);
lean_closure_set(v___f_1600_, 1, v___x_1485_);
lean_closure_set(v___f_1600_, 2, v___f_1494_);
lean_closure_set(v___f_1600_, 3, v_toBind_1470_);
lean_closure_set(v___f_1600_, 4, v___f_1599_);
lean_closure_set(v___f_1600_, 5, v___x_1596_);
lean_closure_set(v___f_1600_, 6, v_inst_1469_);
v___f_1601_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__37___boxed), 15, 11);
lean_closure_set(v___f_1601_, 0, v___x_1483_);
lean_closure_set(v___f_1601_, 1, v___f_1600_);
lean_closure_set(v___f_1601_, 2, v___x_1598_);
lean_closure_set(v___f_1601_, 3, v_toBind_1470_);
lean_closure_set(v___f_1601_, 4, v___f_1599_);
lean_closure_set(v___f_1601_, 5, v___x_1485_);
lean_closure_set(v___f_1601_, 6, v___x_1491_);
lean_closure_set(v___f_1601_, 7, v___x_1490_);
lean_closure_set(v___f_1601_, 8, v___f_1489_);
lean_closure_set(v___f_1601_, 9, v___x_1492_);
lean_closure_set(v___f_1601_, 10, v___x_1486_);
v_sz_1602_ = lean_array_size(v_nss_1597_);
v___x_1603_ = ((size_t)0ULL);
v___x_4134__overap_1604_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1483_, v_nss_1597_, v___f_1601_, v_sz_1602_, v___x_1603_, v___x_1598_);
v___x_1605_ = lean_apply_1(v___x_4134__overap_1604_, v_ref_1495_);
v___x_1606_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1605_, v___f_1593_);
v___x_1607_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1606_, v___f_1496_);
return v___x_1607_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___boxed(lean_object** _args){
lean_object* v_toPure_1608_ = _args[0];
lean_object* v_inst_1609_ = _args[1];
lean_object* v_toBind_1610_ = _args[2];
lean_object* v___x_1611_ = _args[3];
lean_object* v___x_1612_ = _args[4];
lean_object* v___x_1613_ = _args[5];
lean_object* v___x_1614_ = _args[6];
lean_object* v_stx_1615_ = _args[7];
lean_object* v___f_1616_ = _args[8];
lean_object* v___x_1617_ = _args[9];
lean_object* v___x_1618_ = _args[10];
lean_object* v___f_1619_ = _args[11];
lean_object* v___f_1620_ = _args[12];
lean_object* v_inst_1621_ = _args[13];
lean_object* v_reportDeprecated_1622_ = _args[14];
lean_object* v___x_1623_ = _args[15];
lean_object* v___x_1624_ = _args[16];
lean_object* v___x_1625_ = _args[17];
lean_object* v___x_1626_ = _args[18];
lean_object* v___x_1627_ = _args[19];
lean_object* v___x_1628_ = _args[20];
lean_object* v___f_1629_ = _args[21];
lean_object* v___x_1630_ = _args[22];
lean_object* v___x_1631_ = _args[23];
lean_object* v___x_1632_ = _args[24];
lean_object* v___f_1633_ = _args[25];
lean_object* v___f_1634_ = _args[26];
lean_object* v_ref_1635_ = _args[27];
_start:
{
uint8_t v___x_5477__boxed_1636_; lean_object* v_res_1637_; 
v___x_5477__boxed_1636_ = lean_unbox(v___x_1611_);
v_res_1637_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44(v_toPure_1608_, v_inst_1609_, v_toBind_1610_, v___x_5477__boxed_1636_, v___x_1612_, v___x_1613_, v___x_1614_, v_stx_1615_, v___f_1616_, v___x_1617_, v___x_1618_, v___f_1619_, v___f_1620_, v_inst_1621_, v_reportDeprecated_1622_, v___x_1623_, v___x_1624_, v___x_1625_, v___x_1626_, v___x_1627_, v___x_1628_, v___f_1629_, v___x_1630_, v___x_1631_, v___x_1632_, v___f_1633_, v___f_1634_, v_ref_1635_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__39(lean_object* v_toPure_1638_, lean_object* v_____x_1639_){
_start:
{
lean_object* v_fst_1640_; lean_object* v___x_1641_; 
v_fst_1640_ = lean_ctor_get(v_____x_1639_, 0);
lean_inc(v_fst_1640_);
lean_dec_ref(v_____x_1639_);
v___x_1641_ = lean_apply_2(v_toPure_1638_, lean_box(0), v_fst_1640_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41(lean_object* v_toApplicative_1651_, lean_object* v_stx_1652_, lean_object* v_____do__lift_1653_, lean_object* v_inst_1654_, lean_object* v_toBind_1655_, lean_object* v___f_1656_, lean_object* v___x_1657_, lean_object* v___x_1658_, lean_object* v___f_1659_, lean_object* v___f_1660_, lean_object* v_inst_1661_, lean_object* v_reportDeprecated_1662_, lean_object* v___x_1663_, lean_object* v___x_1664_, lean_object* v___x_1665_, lean_object* v___x_1666_, lean_object* v___x_1667_, lean_object* v___x_1668_, lean_object* v___f_1669_, lean_object* v___x_1670_, lean_object* v___x_1671_, lean_object* v___x_1672_, lean_object* v___f_1673_, lean_object* v___f_1674_, lean_object* v_____do__lift_1675_){
_start:
{
lean_object* v_toPure_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; uint8_t v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___f_1686_; lean_object* v___f_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v_toPure_1676_ = lean_ctor_get(v_toApplicative_1651_, 1);
lean_inc_n(v_toPure_1676_, 2);
lean_dec_ref(v_toApplicative_1651_);
v___x_1677_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__0));
v___x_1678_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__1));
v___x_1679_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__2));
v___x_1680_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___closed__4));
lean_inc(v_stx_1652_);
v___x_1681_ = l_Lean_Syntax_isOfKind(v_stx_1652_, v___x_1680_);
v___x_1682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1682_, 0, v_____do__lift_1653_);
lean_ctor_set(v___x_1682_, 1, v_____do__lift_1675_);
v___x_1683_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1683_, 0, lean_box(0));
lean_closure_set(v___x_1683_, 1, lean_box(0));
lean_closure_set(v___x_1683_, 2, v___x_1682_);
lean_inc(v_inst_1654_);
v___x_1684_ = lean_apply_2(v_inst_1654_, lean_box(0), v___x_1683_);
v___x_1685_ = lean_box(v___x_1681_);
lean_inc_n(v_toBind_1655_, 2);
v___f_1686_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__44___boxed), 28, 27);
lean_closure_set(v___f_1686_, 0, v_toPure_1676_);
lean_closure_set(v___f_1686_, 1, v_inst_1654_);
lean_closure_set(v___f_1686_, 2, v_toBind_1655_);
lean_closure_set(v___f_1686_, 3, v___x_1685_);
lean_closure_set(v___f_1686_, 4, v___x_1677_);
lean_closure_set(v___f_1686_, 5, v___x_1678_);
lean_closure_set(v___f_1686_, 6, v___x_1679_);
lean_closure_set(v___f_1686_, 7, v_stx_1652_);
lean_closure_set(v___f_1686_, 8, v___f_1656_);
lean_closure_set(v___f_1686_, 9, v___x_1657_);
lean_closure_set(v___f_1686_, 10, v___x_1658_);
lean_closure_set(v___f_1686_, 11, v___f_1659_);
lean_closure_set(v___f_1686_, 12, v___f_1660_);
lean_closure_set(v___f_1686_, 13, v_inst_1661_);
lean_closure_set(v___f_1686_, 14, v_reportDeprecated_1662_);
lean_closure_set(v___f_1686_, 15, v___x_1663_);
lean_closure_set(v___f_1686_, 16, v___x_1664_);
lean_closure_set(v___f_1686_, 17, v___x_1665_);
lean_closure_set(v___f_1686_, 18, v___x_1666_);
lean_closure_set(v___f_1686_, 19, v___x_1667_);
lean_closure_set(v___f_1686_, 20, v___x_1668_);
lean_closure_set(v___f_1686_, 21, v___f_1669_);
lean_closure_set(v___f_1686_, 22, v___x_1670_);
lean_closure_set(v___f_1686_, 23, v___x_1671_);
lean_closure_set(v___f_1686_, 24, v___x_1672_);
lean_closure_set(v___f_1686_, 25, v___f_1673_);
lean_closure_set(v___f_1686_, 26, v___f_1674_);
v___f_1687_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__39), 2, 1);
lean_closure_set(v___f_1687_, 0, v_toPure_1676_);
v___x_1688_ = lean_apply_4(v_toBind_1655_, lean_box(0), lean_box(0), v___x_1684_, v___f_1686_);
v___x_1689_ = lean_apply_4(v_toBind_1655_, lean_box(0), lean_box(0), v___x_1688_, v___f_1687_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___boxed(lean_object** _args){
lean_object* v_toApplicative_1690_ = _args[0];
lean_object* v_stx_1691_ = _args[1];
lean_object* v_____do__lift_1692_ = _args[2];
lean_object* v_inst_1693_ = _args[3];
lean_object* v_toBind_1694_ = _args[4];
lean_object* v___f_1695_ = _args[5];
lean_object* v___x_1696_ = _args[6];
lean_object* v___x_1697_ = _args[7];
lean_object* v___f_1698_ = _args[8];
lean_object* v___f_1699_ = _args[9];
lean_object* v_inst_1700_ = _args[10];
lean_object* v_reportDeprecated_1701_ = _args[11];
lean_object* v___x_1702_ = _args[12];
lean_object* v___x_1703_ = _args[13];
lean_object* v___x_1704_ = _args[14];
lean_object* v___x_1705_ = _args[15];
lean_object* v___x_1706_ = _args[16];
lean_object* v___x_1707_ = _args[17];
lean_object* v___f_1708_ = _args[18];
lean_object* v___x_1709_ = _args[19];
lean_object* v___x_1710_ = _args[20];
lean_object* v___x_1711_ = _args[21];
lean_object* v___f_1712_ = _args[22];
lean_object* v___f_1713_ = _args[23];
lean_object* v_____do__lift_1714_ = _args[24];
_start:
{
lean_object* v_res_1715_; 
v_res_1715_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41(v_toApplicative_1690_, v_stx_1691_, v_____do__lift_1692_, v_inst_1693_, v_toBind_1694_, v___f_1695_, v___x_1696_, v___x_1697_, v___f_1698_, v___f_1699_, v_inst_1700_, v_reportDeprecated_1701_, v___x_1702_, v___x_1703_, v___x_1704_, v___x_1705_, v___x_1706_, v___x_1707_, v___f_1708_, v___x_1709_, v___x_1710_, v___x_1711_, v___f_1712_, v___f_1713_, v_____do__lift_1714_);
return v_res_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__42(lean_object* v_toApplicative_1716_, lean_object* v_stx_1717_, lean_object* v_inst_1718_, lean_object* v_toBind_1719_, lean_object* v___f_1720_, lean_object* v___x_1721_, lean_object* v___x_1722_, lean_object* v___f_1723_, lean_object* v___f_1724_, lean_object* v_inst_1725_, lean_object* v_reportDeprecated_1726_, lean_object* v___x_1727_, lean_object* v___x_1728_, lean_object* v___x_1729_, lean_object* v___x_1730_, lean_object* v___x_1731_, lean_object* v___x_1732_, lean_object* v___f_1733_, lean_object* v___x_1734_, lean_object* v___x_1735_, lean_object* v___x_1736_, lean_object* v___f_1737_, lean_object* v___f_1738_, lean_object* v_getCurrNamespace_1739_, lean_object* v_____do__lift_1740_){
_start:
{
lean_object* v___f_1741_; lean_object* v___x_1742_; 
lean_inc(v_toBind_1719_);
v___f_1741_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__41___boxed), 25, 24);
lean_closure_set(v___f_1741_, 0, v_toApplicative_1716_);
lean_closure_set(v___f_1741_, 1, v_stx_1717_);
lean_closure_set(v___f_1741_, 2, v_____do__lift_1740_);
lean_closure_set(v___f_1741_, 3, v_inst_1718_);
lean_closure_set(v___f_1741_, 4, v_toBind_1719_);
lean_closure_set(v___f_1741_, 5, v___f_1720_);
lean_closure_set(v___f_1741_, 6, v___x_1721_);
lean_closure_set(v___f_1741_, 7, v___x_1722_);
lean_closure_set(v___f_1741_, 8, v___f_1723_);
lean_closure_set(v___f_1741_, 9, v___f_1724_);
lean_closure_set(v___f_1741_, 10, v_inst_1725_);
lean_closure_set(v___f_1741_, 11, v_reportDeprecated_1726_);
lean_closure_set(v___f_1741_, 12, v___x_1727_);
lean_closure_set(v___f_1741_, 13, v___x_1728_);
lean_closure_set(v___f_1741_, 14, v___x_1729_);
lean_closure_set(v___f_1741_, 15, v___x_1730_);
lean_closure_set(v___f_1741_, 16, v___x_1731_);
lean_closure_set(v___f_1741_, 17, v___x_1732_);
lean_closure_set(v___f_1741_, 18, v___f_1733_);
lean_closure_set(v___f_1741_, 19, v___x_1734_);
lean_closure_set(v___f_1741_, 20, v___x_1735_);
lean_closure_set(v___f_1741_, 21, v___x_1736_);
lean_closure_set(v___f_1741_, 22, v___f_1737_);
lean_closure_set(v___f_1741_, 23, v___f_1738_);
v___x_1742_ = lean_apply_4(v_toBind_1719_, lean_box(0), lean_box(0), v_getCurrNamespace_1739_, v___f_1741_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__42___boxed(lean_object** _args){
lean_object* v_toApplicative_1743_ = _args[0];
lean_object* v_stx_1744_ = _args[1];
lean_object* v_inst_1745_ = _args[2];
lean_object* v_toBind_1746_ = _args[3];
lean_object* v___f_1747_ = _args[4];
lean_object* v___x_1748_ = _args[5];
lean_object* v___x_1749_ = _args[6];
lean_object* v___f_1750_ = _args[7];
lean_object* v___f_1751_ = _args[8];
lean_object* v_inst_1752_ = _args[9];
lean_object* v_reportDeprecated_1753_ = _args[10];
lean_object* v___x_1754_ = _args[11];
lean_object* v___x_1755_ = _args[12];
lean_object* v___x_1756_ = _args[13];
lean_object* v___x_1757_ = _args[14];
lean_object* v___x_1758_ = _args[15];
lean_object* v___x_1759_ = _args[16];
lean_object* v___f_1760_ = _args[17];
lean_object* v___x_1761_ = _args[18];
lean_object* v___x_1762_ = _args[19];
lean_object* v___x_1763_ = _args[20];
lean_object* v___f_1764_ = _args[21];
lean_object* v___f_1765_ = _args[22];
lean_object* v_getCurrNamespace_1766_ = _args[23];
lean_object* v_____do__lift_1767_ = _args[24];
_start:
{
lean_object* v_res_1768_; 
v_res_1768_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__42(v_toApplicative_1743_, v_stx_1744_, v_inst_1745_, v_toBind_1746_, v___f_1747_, v___x_1748_, v___x_1749_, v___f_1750_, v___f_1751_, v_inst_1752_, v_reportDeprecated_1753_, v___x_1754_, v___x_1755_, v___x_1756_, v___x_1757_, v___x_1758_, v___x_1759_, v___f_1760_, v___x_1761_, v___x_1762_, v___x_1763_, v___f_1764_, v___f_1765_, v_getCurrNamespace_1766_, v_____do__lift_1767_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl___redArg(lean_object* v_inst_1793_, lean_object* v_inst_1794_, lean_object* v_inst_1795_, lean_object* v_inst_1796_, lean_object* v_inst_1797_, lean_object* v_inst_1798_, lean_object* v_inst_1799_, lean_object* v_inst_1800_, lean_object* v_inst_1801_, lean_object* v_inst_1802_, lean_object* v_stx_1803_, lean_object* v_reportDeprecated_1804_){
_start:
{
lean_object* v___x_1805_; lean_object* v_toApplicative_1806_; lean_object* v_toBind_1807_; lean_object* v_getCurrNamespace_1808_; lean_object* v_getOpenDecls_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1848_; 
v___x_1805_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__9));
v_toApplicative_1806_ = lean_ctor_get(v_inst_1793_, 0);
lean_inc_ref(v_toApplicative_1806_);
v_toBind_1807_ = lean_ctor_get(v_inst_1793_, 1);
lean_inc(v_toBind_1807_);
v_getCurrNamespace_1808_ = lean_ctor_get(v_inst_1801_, 0);
v_getOpenDecls_1809_ = lean_ctor_get(v_inst_1801_, 1);
v_isSharedCheck_1848_ = !lean_is_exclusive(v_inst_1801_);
if (v_isSharedCheck_1848_ == 0)
{
v___x_1811_ = v_inst_1801_;
v_isShared_1812_ = v_isSharedCheck_1848_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_getOpenDecls_1809_);
lean_inc(v_getCurrNamespace_1808_);
lean_dec(v_inst_1801_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1848_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___x_1813_; lean_object* v___f_1814_; lean_object* v___f_1815_; lean_object* v___x_1817_; 
lean_inc_ref(v_inst_1793_);
v___x_1813_ = l_StateRefT_x27_instMonad___redArg(v_inst_1793_);
lean_inc_ref(v_inst_1795_);
v___f_1814_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1814_, 0, v_inst_1795_);
v___f_1815_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1815_, 0, v_inst_1795_);
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 1, v___f_1815_);
lean_ctor_set(v___x_1811_, 0, v___f_1814_);
v___x_1817_ = v___x_1811_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v___f_1814_);
lean_ctor_set(v_reuseFailAlloc_1847_, 1, v___f_1815_);
v___x_1817_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
lean_object* v___x_1818_; lean_object* v_getEnv_1819_; lean_object* v_modifyEnv_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1846_; 
lean_inc(v_inst_1798_);
v___x_1818_ = l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg(v_inst_1793_, v_inst_1798_);
v_getEnv_1819_ = lean_ctor_get(v_inst_1794_, 0);
v_modifyEnv_1820_ = lean_ctor_get(v_inst_1794_, 1);
v_isSharedCheck_1846_ = !lean_is_exclusive(v_inst_1794_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1822_ = v_inst_1794_;
v_isShared_1823_ = v_isSharedCheck_1846_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_modifyEnv_1820_);
lean_inc(v_getEnv_1819_);
lean_dec(v_inst_1794_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1846_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___f_1824_; lean_object* v___f_1825_; lean_object* v___f_1826_; lean_object* v___f_1827_; lean_object* v___f_1828_; lean_object* v___x_1829_; lean_object* v___f_1830_; lean_object* v___x_1831_; lean_object* v___x_1833_; 
lean_inc_ref(v_toApplicative_1806_);
v___f_1824_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1824_, 0, v_toApplicative_1806_);
lean_inc(v_toBind_1807_);
lean_inc(v_inst_1798_);
v___f_1825_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1825_, 0, v_inst_1798_);
lean_closure_set(v___f_1825_, 1, v_toBind_1807_);
lean_closure_set(v___f_1825_, 2, v___f_1824_);
v___f_1826_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__10));
v___f_1827_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__11));
v___f_1828_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__12));
v___x_1829_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__13));
v___f_1830_ = lean_alloc_closure((void*)(l_Lean_instMonadEnvOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1830_, 0, v_modifyEnv_1820_);
lean_closure_set(v___f_1830_, 1, v___x_1829_);
v___x_1831_ = lean_alloc_closure((void*)(l_StateRefT_x27_lift___boxed), 6, 5);
lean_closure_set(v___x_1831_, 0, lean_box(0));
lean_closure_set(v___x_1831_, 1, lean_box(0));
lean_closure_set(v___x_1831_, 2, lean_box(0));
lean_closure_set(v___x_1831_, 3, lean_box(0));
lean_closure_set(v___x_1831_, 4, v_getEnv_1819_);
if (v_isShared_1823_ == 0)
{
lean_ctor_set(v___x_1822_, 1, v___f_1830_);
lean_ctor_set(v___x_1822_, 0, v___x_1831_);
v___x_1833_ = v___x_1822_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v___x_1831_);
lean_ctor_set(v_reuseFailAlloc_1845_, 1, v___f_1830_);
v___x_1833_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___f_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___f_1842_; lean_object* v___f_1843_; lean_object* v___x_1844_; 
v___x_1834_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__14));
v___x_1835_ = l_Lean_instMonadRefOfMonadLiftOfMonadFunctor___redArg(v___x_1829_, v___x_1834_, v_inst_1796_);
v___f_1836_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1836_, 0, v_inst_1797_);
lean_closure_set(v___f_1836_, 1, v___x_1829_);
lean_inc_ref(v___x_1813_);
lean_inc_ref(v___f_1836_);
v___x_1837_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_1836_, v___x_1813_);
lean_inc(v___x_1837_);
lean_inc_ref(v___x_1835_);
lean_inc_ref(v___x_1817_);
v___x_1838_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1838_, 0, v___x_1817_);
lean_ctor_set(v___x_1838_, 1, v___x_1835_);
lean_ctor_set(v___x_1838_, 2, v___x_1837_);
v___x_1839_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v___x_1829_, v_inst_1800_);
v___x_1840_ = l_Lean_instMonadLogOfMonadLift___redArg(v___x_1829_, v_inst_1799_);
lean_inc_ref(v_inst_1802_);
v___x_1841_ = l_Lean_Elab_instMonadInfoTreeOfMonadLift___redArg(v___x_1829_, v_inst_1802_);
lean_inc(v_inst_1798_);
v___f_1842_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1842_, 0, v_inst_1798_);
lean_closure_set(v___f_1842_, 1, v___x_1829_);
lean_inc(v_toBind_1807_);
v___f_1843_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___lam__42___boxed), 25, 24);
lean_closure_set(v___f_1843_, 0, v_toApplicative_1806_);
lean_closure_set(v___f_1843_, 1, v_stx_1803_);
lean_closure_set(v___f_1843_, 2, v_inst_1798_);
lean_closure_set(v___f_1843_, 3, v_toBind_1807_);
lean_closure_set(v___f_1843_, 4, v___f_1825_);
lean_closure_set(v___f_1843_, 5, v___x_1817_);
lean_closure_set(v___f_1843_, 6, v___x_1805_);
lean_closure_set(v___f_1843_, 7, v___f_1828_);
lean_closure_set(v___f_1843_, 8, v___f_1827_);
lean_closure_set(v___f_1843_, 9, v_inst_1802_);
lean_closure_set(v___f_1843_, 10, v_reportDeprecated_1804_);
lean_closure_set(v___f_1843_, 11, v___x_1813_);
lean_closure_set(v___f_1843_, 12, v___x_1841_);
lean_closure_set(v___f_1843_, 13, v___x_1833_);
lean_closure_set(v___f_1843_, 14, v___x_1838_);
lean_closure_set(v___f_1843_, 15, v___x_1835_);
lean_closure_set(v___f_1843_, 16, v___x_1837_);
lean_closure_set(v___f_1843_, 17, v___f_1836_);
lean_closure_set(v___f_1843_, 18, v___x_1840_);
lean_closure_set(v___f_1843_, 19, v___x_1839_);
lean_closure_set(v___f_1843_, 20, v___x_1818_);
lean_closure_set(v___f_1843_, 21, v___f_1826_);
lean_closure_set(v___f_1843_, 22, v___f_1842_);
lean_closure_set(v___f_1843_, 23, v_getCurrNamespace_1808_);
v___x_1844_ = lean_apply_4(v_toBind_1807_, lean_box(0), lean_box(0), v_getOpenDecls_1809_, v___f_1843_);
return v___x_1844_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_elabOpenDecl(lean_object* v_m_1849_, lean_object* v_inst_1850_, lean_object* v_inst_1851_, lean_object* v_inst_1852_, lean_object* v_inst_1853_, lean_object* v_inst_1854_, lean_object* v_inst_1855_, lean_object* v_inst_1856_, lean_object* v_inst_1857_, lean_object* v_inst_1858_, lean_object* v_inst_1859_, lean_object* v_stx_1860_, lean_object* v_reportDeprecated_1861_){
_start:
{
lean_object* v___x_1862_; 
v___x_1862_ = l_Lean_Elab_OpenDecl_elabOpenDecl___redArg(v_inst_1850_, v_inst_1851_, v_inst_1852_, v_inst_1853_, v_inst_1854_, v_inst_1855_, v_inst_1856_, v_inst_1857_, v_inst_1858_, v_inst_1859_, v_stx_1860_, v_reportDeprecated_1861_);
return v___x_1862_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName___lam__0(lean_object* v_ns_1863_, lean_object* v_idStx_1864_, lean_object* v_newName_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_){
_start:
{
uint8_t v___x_1874_; 
v___x_1874_ = l_Lean_Name_isPrefixOf(v_ns_1863_, v_newName_1865_);
if (v___x_1874_ == 0)
{
lean_dec(v_newName_1865_);
lean_dec(v_idStx_1864_);
goto v___jp_1871_;
}
else
{
uint8_t v___x_1875_; 
v___x_1875_ = lean_name_eq(v_newName_1865_, v_ns_1863_);
if (v___x_1875_ == 0)
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1876_ = lean_box(0);
v___x_1877_ = l_Lean_Name_replacePrefix(v_newName_1865_, v_ns_1863_, v___x_1876_);
v___x_1878_ = l_Lean_Name_toString(v___x_1877_, v___x_1874_);
return l_Lean_Linter_mkReplacementHint___redArg(v_idStx_1864_, v___x_1878_, v___y_1868_, v___y_1869_);
}
else
{
lean_dec(v_newName_1865_);
lean_dec(v_idStx_1864_);
goto v___jp_1871_;
}
}
v___jp_1871_:
{
lean_object* v___x_1872_; uint8_t v_tag_1873_; 
v___x_1872_ = l_Lean_MessageData_nil;
v_tag_1873_ = 0;
struct lean_results_1 _res = {v___x_1872_, v_tag_1873_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName___lam__0___boxed(lean_object* v_ns_1881_, lean_object* v_idStx_1882_, lean_object* v_newName_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
lean_object* v_res_1889_; 
{
struct lean_results_1 _res = l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName___lam__0(v_ns_1881_, v_idStx_1882_, v_newName_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
v_res_1889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1889_, 0, _res.v0);
}
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
lean_dec(v_ns_1881_);
return v_res_1889_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_OpenDecl_checkDeprecatedOpenedName_spec__0(lean_object* v_x_1890_, lean_object* v_x_1891_){
_start:
{
if (!lean_is_scalar(v_x_1891_))
{
lean_object* v_tail_1892_; lean_object* v___x_1893_; 
v_tail_1892_ = lean_ctor_get(v_x_1891_, 1);
v___x_1893_ = l_Lean_Name_getPrefix(v_x_1890_);
lean_dec(v_x_1890_);
v_x_1890_ = v___x_1893_;
v_x_1891_ = v_tail_1892_;
goto _start;
}
else
{
return v_x_1890_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_OpenDecl_checkDeprecatedOpenedName_spec__0___boxed(lean_object* v_x_1895_, lean_object* v_x_1896_){
_start:
{
lean_object* v_res_1897_; 
v_res_1897_ = l_List_foldl___at___00Lean_Elab_OpenDecl_checkDeprecatedOpenedName_spec__0(v_x_1895_, v_x_1896_);
lean_dec(v_x_1896_);
return v_res_1897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName(lean_object* v_idStx_1898_, lean_object* v_declName_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v_numParts_1907_; lean_object* v___x_1908_; lean_object* v_ns_1909_; lean_object* v___f_1910_; lean_object* v___x_1911_; lean_object* v___y_1912_; uint8_t v___y_1913_; 
v___x_1905_ = l_Lean_Syntax_getId(v_idStx_1898_);
v___x_1906_ = l_Lean_Name_eraseMacroScopes(v___x_1905_);
lean_dec(v___x_1905_);
v_numParts_1907_ = l_Lean_Name_getNumParts(v___x_1906_);
lean_dec(v___x_1906_);
v___x_1908_ = l_List_range(v_numParts_1907_);
lean_inc(v_declName_1899_);
v_ns_1909_ = l_List_foldl___at___00Lean_Elab_OpenDecl_checkDeprecatedOpenedName_spec__0(v_declName_1899_, v___x_1908_);
lean_dec(v___x_1908_);
lean_inc(v_idStx_1898_);
v___f_1910_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1910_, 0, v_ns_1909_);
lean_closure_set(v___f_1910_, 1, v_idStx_1898_);
v___x_1911_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1911_, 0, v___f_1910_);
{
struct lean_results_1 _res = l_Lean_Linter_checkDeprecatedAt(v_idStx_1898_, v_declName_1899_, v___x_1911_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1912_ = _res.v0;
v___y_1913_ = _res.v1;
}
lean_dec(v_idStx_1898_);
struct lean_results_1 _res = {v___y_1912_, v___y_1913_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName___boxed(lean_object* v_idStx_1914_, lean_object* v_declName_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_){
_start:
{
lean_object* v_res_1921_; 
{
struct lean_results_1 _res = l_Lean_Elab_OpenDecl_checkDeprecatedOpenedName(v_idStx_1914_, v_declName_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_);
v_res_1921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1921_, 0, _res.v0);
}
lean_dec(v_a_1919_);
lean_dec_ref(v_a_1918_);
lean_dec(v_a_1917_);
lean_dec_ref(v_a_1916_);
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__0(lean_object* v_a_1922_, lean_object* v_toPure_1923_, lean_object* v_s_1924_){
_start:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1925_, 0, v_a_1922_);
lean_ctor_set(v___x_1925_, 1, v_s_1924_);
v___x_1926_ = lean_apply_2(v_toPure_1923_, lean_box(0), v___x_1925_);
return v___x_1926_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__1(lean_object* v_toPure_1927_, lean_object* v_ref_1928_, lean_object* v_inst_1929_, lean_object* v_toBind_1930_, lean_object* v_a_1931_){
_start:
{
lean_object* v___f_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v___f_1932_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1932_, 0, v_a_1931_);
lean_closure_set(v___f_1932_, 1, v_toPure_1927_);
v___x_1933_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1933_, 0, lean_box(0));
lean_closure_set(v___x_1933_, 1, lean_box(0));
lean_closure_set(v___x_1933_, 2, v_ref_1928_);
v___x_1934_ = lean_apply_2(v_inst_1929_, lean_box(0), v___x_1933_);
v___x_1935_ = lean_apply_4(v_toBind_1930_, lean_box(0), lean_box(0), v___x_1934_, v___f_1932_);
return v___x_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__2(lean_object* v_toPure_1936_, lean_object* v_inst_1937_, lean_object* v_toBind_1938_, lean_object* v___x_1939_, lean_object* v___x_1940_, lean_object* v___x_1941_, lean_object* v___x_1942_, lean_object* v___x_1943_, lean_object* v___f_1944_, lean_object* v___x_1945_, lean_object* v___x_1946_, lean_object* v___x_1947_, lean_object* v_nss_1948_, lean_object* v_idStx_1949_, lean_object* v_ref_1950_){
_start:
{
lean_object* v___f_1951_; lean_object* v___x_107__overap_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; 
lean_inc(v_toBind_1938_);
lean_inc(v_ref_1950_);
v___f_1951_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1951_, 0, v_toPure_1936_);
lean_closure_set(v___f_1951_, 1, v_ref_1950_);
lean_closure_set(v___f_1951_, 2, v_inst_1937_);
lean_closure_set(v___f_1951_, 3, v_toBind_1938_);
v___x_107__overap_1952_ = l_Lean_Elab_OpenDecl_resolveNameUsingNamespacesCore___redArg(v___x_1939_, v___x_1940_, v___x_1941_, v___x_1942_, v___x_1943_, v___f_1944_, v___x_1945_, v___x_1946_, v___x_1947_, v_nss_1948_, v_idStx_1949_);
v___x_1953_ = lean_apply_1(v___x_107__overap_1952_, v_ref_1950_);
v___x_1954_ = lean_apply_4(v_toBind_1938_, lean_box(0), lean_box(0), v___x_1953_, v___f_1951_);
return v___x_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__3(lean_object* v_toPure_1955_, lean_object* v_____x_1956_){
_start:
{
lean_object* v_fst_1957_; lean_object* v___x_1958_; 
v_fst_1957_ = lean_ctor_get(v_____x_1956_, 0);
lean_inc(v_fst_1957_);
lean_dec_ref(v_____x_1956_);
v___x_1958_ = lean_apply_2(v_toPure_1955_, lean_box(0), v_fst_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__4(lean_object* v_toApplicative_1959_, lean_object* v_____do__lift_1960_, lean_object* v_inst_1961_, lean_object* v_toBind_1962_, lean_object* v___x_1963_, lean_object* v___x_1964_, lean_object* v___x_1965_, lean_object* v___x_1966_, lean_object* v___x_1967_, lean_object* v___f_1968_, lean_object* v___x_1969_, lean_object* v___x_1970_, lean_object* v___x_1971_, lean_object* v_nss_1972_, lean_object* v_idStx_1973_, lean_object* v_____do__lift_1974_){
_start:
{
lean_object* v_toPure_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___f_1979_; lean_object* v___f_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; 
v_toPure_1975_ = lean_ctor_get(v_toApplicative_1959_, 1);
lean_inc_n(v_toPure_1975_, 2);
lean_dec_ref(v_toApplicative_1959_);
v___x_1976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1976_, 0, v_____do__lift_1960_);
lean_ctor_set(v___x_1976_, 1, v_____do__lift_1974_);
v___x_1977_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1977_, 0, lean_box(0));
lean_closure_set(v___x_1977_, 1, lean_box(0));
lean_closure_set(v___x_1977_, 2, v___x_1976_);
lean_inc(v_inst_1961_);
v___x_1978_ = lean_apply_2(v_inst_1961_, lean_box(0), v___x_1977_);
lean_inc_n(v_toBind_1962_, 2);
v___f_1979_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__2), 15, 14);
lean_closure_set(v___f_1979_, 0, v_toPure_1975_);
lean_closure_set(v___f_1979_, 1, v_inst_1961_);
lean_closure_set(v___f_1979_, 2, v_toBind_1962_);
lean_closure_set(v___f_1979_, 3, v___x_1963_);
lean_closure_set(v___f_1979_, 4, v___x_1964_);
lean_closure_set(v___f_1979_, 5, v___x_1965_);
lean_closure_set(v___f_1979_, 6, v___x_1966_);
lean_closure_set(v___f_1979_, 7, v___x_1967_);
lean_closure_set(v___f_1979_, 8, v___f_1968_);
lean_closure_set(v___f_1979_, 9, v___x_1969_);
lean_closure_set(v___f_1979_, 10, v___x_1970_);
lean_closure_set(v___f_1979_, 11, v___x_1971_);
lean_closure_set(v___f_1979_, 12, v_nss_1972_);
lean_closure_set(v___f_1979_, 13, v_idStx_1973_);
v___f_1980_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__3), 2, 1);
lean_closure_set(v___f_1980_, 0, v_toPure_1975_);
v___x_1981_ = lean_apply_4(v_toBind_1962_, lean_box(0), lean_box(0), v___x_1978_, v___f_1979_);
v___x_1982_ = lean_apply_4(v_toBind_1962_, lean_box(0), lean_box(0), v___x_1981_, v___f_1980_);
return v___x_1982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__5(lean_object* v_toApplicative_1983_, lean_object* v_inst_1984_, lean_object* v_toBind_1985_, lean_object* v___x_1986_, lean_object* v___x_1987_, lean_object* v___x_1988_, lean_object* v___x_1989_, lean_object* v___x_1990_, lean_object* v___f_1991_, lean_object* v___x_1992_, lean_object* v___x_1993_, lean_object* v___x_1994_, lean_object* v_nss_1995_, lean_object* v_idStx_1996_, lean_object* v_getCurrNamespace_1997_, lean_object* v_____do__lift_1998_){
_start:
{
lean_object* v___f_1999_; lean_object* v___x_2000_; 
lean_inc(v_toBind_1985_);
v___f_1999_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__4), 16, 15);
lean_closure_set(v___f_1999_, 0, v_toApplicative_1983_);
lean_closure_set(v___f_1999_, 1, v_____do__lift_1998_);
lean_closure_set(v___f_1999_, 2, v_inst_1984_);
lean_closure_set(v___f_1999_, 3, v_toBind_1985_);
lean_closure_set(v___f_1999_, 4, v___x_1986_);
lean_closure_set(v___f_1999_, 5, v___x_1987_);
lean_closure_set(v___f_1999_, 6, v___x_1988_);
lean_closure_set(v___f_1999_, 7, v___x_1989_);
lean_closure_set(v___f_1999_, 8, v___x_1990_);
lean_closure_set(v___f_1999_, 9, v___f_1991_);
lean_closure_set(v___f_1999_, 10, v___x_1992_);
lean_closure_set(v___f_1999_, 11, v___x_1993_);
lean_closure_set(v___f_1999_, 12, v___x_1994_);
lean_closure_set(v___f_1999_, 13, v_nss_1995_);
lean_closure_set(v___f_1999_, 14, v_idStx_1996_);
v___x_2000_ = lean_apply_4(v_toBind_1985_, lean_box(0), lean_box(0), v_getCurrNamespace_1997_, v___f_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg(lean_object* v_inst_2001_, lean_object* v_inst_2002_, lean_object* v_inst_2003_, lean_object* v_inst_2004_, lean_object* v_inst_2005_, lean_object* v_inst_2006_, lean_object* v_inst_2007_, lean_object* v_inst_2008_, lean_object* v_inst_2009_, lean_object* v_nss_2010_, lean_object* v_idStx_2011_){
_start:
{
lean_object* v_toApplicative_2012_; lean_object* v_toBind_2013_; lean_object* v_getCurrNamespace_2014_; lean_object* v_getOpenDecls_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2046_; 
v_toApplicative_2012_ = lean_ctor_get(v_inst_2001_, 0);
lean_inc_ref(v_toApplicative_2012_);
v_toBind_2013_ = lean_ctor_get(v_inst_2001_, 1);
lean_inc(v_toBind_2013_);
v_getCurrNamespace_2014_ = lean_ctor_get(v_inst_2009_, 0);
v_getOpenDecls_2015_ = lean_ctor_get(v_inst_2009_, 1);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_inst_2009_);
if (v_isSharedCheck_2046_ == 0)
{
v___x_2017_ = v_inst_2009_;
v_isShared_2018_ = v_isSharedCheck_2046_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_getOpenDecls_2015_);
lean_inc(v_getCurrNamespace_2014_);
lean_dec(v_inst_2009_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2046_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2019_; lean_object* v_getEnv_2020_; lean_object* v_modifyEnv_2021_; lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2045_; 
lean_inc_ref(v_inst_2001_);
v___x_2019_ = l_StateRefT_x27_instMonad___redArg(v_inst_2001_);
v_getEnv_2020_ = lean_ctor_get(v_inst_2002_, 0);
v_modifyEnv_2021_ = lean_ctor_get(v_inst_2002_, 1);
v_isSharedCheck_2045_ = !lean_is_exclusive(v_inst_2002_);
if (v_isSharedCheck_2045_ == 0)
{
v___x_2023_ = v_inst_2002_;
v_isShared_2024_ = v_isSharedCheck_2045_;
goto v_resetjp_2022_;
}
else
{
lean_inc(v_modifyEnv_2021_);
lean_inc(v_getEnv_2020_);
lean_dec(v_inst_2002_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2045_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v___x_2025_; lean_object* v___f_2026_; lean_object* v___x_2027_; lean_object* v___x_2029_; 
v___x_2025_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__13));
v___f_2026_ = lean_alloc_closure((void*)(l_Lean_instMonadEnvOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2026_, 0, v_modifyEnv_2021_);
lean_closure_set(v___f_2026_, 1, v___x_2025_);
v___x_2027_ = lean_alloc_closure((void*)(l_StateRefT_x27_lift___boxed), 6, 5);
lean_closure_set(v___x_2027_, 0, lean_box(0));
lean_closure_set(v___x_2027_, 1, lean_box(0));
lean_closure_set(v___x_2027_, 2, lean_box(0));
lean_closure_set(v___x_2027_, 3, lean_box(0));
lean_closure_set(v___x_2027_, 4, v_getEnv_2020_);
if (v_isShared_2024_ == 0)
{
lean_ctor_set(v___x_2023_, 1, v___f_2026_);
lean_ctor_set(v___x_2023_, 0, v___x_2027_);
v___x_2029_ = v___x_2023_;
goto v_reusejp_2028_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v___x_2027_);
lean_ctor_set(v_reuseFailAlloc_2044_, 1, v___f_2026_);
v___x_2029_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2028_;
}
v_reusejp_2028_:
{
lean_object* v___f_2030_; lean_object* v___f_2031_; lean_object* v___x_2033_; 
lean_inc_ref(v_inst_2003_);
v___f_2030_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2030_, 0, v_inst_2003_);
v___f_2031_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2031_, 0, v_inst_2003_);
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 1, v___f_2031_);
lean_ctor_set(v___x_2017_, 0, v___f_2030_);
v___x_2033_ = v___x_2017_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v___f_2030_);
lean_ctor_set(v_reuseFailAlloc_2043_, 1, v___f_2031_);
v___x_2033_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___f_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___f_2041_; lean_object* v___x_2042_; 
v___x_2034_ = ((lean_object*)(l_Lean_Elab_OpenDecl_elabOpenDecl___redArg___closed__14));
v___x_2035_ = l_Lean_instMonadRefOfMonadLiftOfMonadFunctor___redArg(v___x_2025_, v___x_2034_, v_inst_2004_);
v___f_2036_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2036_, 0, v_inst_2005_);
lean_closure_set(v___f_2036_, 1, v___x_2025_);
lean_inc_ref(v___x_2019_);
lean_inc_ref(v___f_2036_);
v___x_2037_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_2036_, v___x_2019_);
v___x_2038_ = l_Lean_instMonadLogOfMonadLift___redArg(v___x_2025_, v_inst_2007_);
v___x_2039_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v___x_2025_, v_inst_2008_);
lean_inc(v_inst_2006_);
v___x_2040_ = l_Lean_Elab_OpenDecl_instMonadResolveNameM___redArg(v_inst_2001_, v_inst_2006_);
lean_inc(v_toBind_2013_);
v___f_2041_ = lean_alloc_closure((void*)(l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg___lam__5), 16, 15);
lean_closure_set(v___f_2041_, 0, v_toApplicative_2012_);
lean_closure_set(v___f_2041_, 1, v_inst_2006_);
lean_closure_set(v___f_2041_, 2, v_toBind_2013_);
lean_closure_set(v___f_2041_, 3, v___x_2019_);
lean_closure_set(v___f_2041_, 4, v___x_2029_);
lean_closure_set(v___f_2041_, 5, v___x_2033_);
lean_closure_set(v___f_2041_, 6, v___x_2035_);
lean_closure_set(v___f_2041_, 7, v___x_2037_);
lean_closure_set(v___f_2041_, 8, v___f_2036_);
lean_closure_set(v___f_2041_, 9, v___x_2038_);
lean_closure_set(v___f_2041_, 10, v___x_2039_);
lean_closure_set(v___f_2041_, 11, v___x_2040_);
lean_closure_set(v___f_2041_, 12, v_nss_2010_);
lean_closure_set(v___f_2041_, 13, v_idStx_2011_);
lean_closure_set(v___f_2041_, 14, v_getCurrNamespace_2014_);
v___x_2042_ = lean_apply_4(v_toBind_2013_, lean_box(0), lean_box(0), v_getOpenDecls_2015_, v___f_2041_);
return v___x_2042_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces(lean_object* v_m_2047_, lean_object* v_inst_2048_, lean_object* v_inst_2049_, lean_object* v_inst_2050_, lean_object* v_inst_2051_, lean_object* v_inst_2052_, lean_object* v_inst_2053_, lean_object* v_inst_2054_, lean_object* v_inst_2055_, lean_object* v_inst_2056_, lean_object* v_nss_2057_, lean_object* v_idStx_2058_){
_start:
{
lean_object* v___x_2059_; 
v___x_2059_ = l_Lean_Elab_OpenDecl_resolveNameUsingNamespaces___redArg(v_inst_2048_, v_inst_2049_, v_inst_2050_, v_inst_2051_, v_inst_2052_, v_inst_2053_, v_inst_2054_, v_inst_2055_, v_inst_2056_, v_nss_2057_, v_idStx_2058_);
return v___x_2059_;
}
}
lean_object* runtime_initialize_Lean_Elab_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_AmbiguousOpen(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Deprecated(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Open(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_AmbiguousOpen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Deprecated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Command(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Open(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Util(uint8_t builtin);
lean_object* initialize_Lean_Parser_Command(uint8_t builtin);
lean_object* initialize_Lean_Parser_Command(uint8_t builtin);
lean_object* initialize_Lean_Linter_AmbiguousOpen(uint8_t builtin);
lean_object* initialize_Lean_Linter_Deprecated(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Open(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_AmbiguousOpen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Deprecated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Open(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Open(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Open(builtin);
}
#ifdef __cplusplus
}
#endif
