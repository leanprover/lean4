// Lean compiler output
// Module: Lean.ParserCompiler
// Imports: public import Lean.Meta.ReduceEval public import Lean.Meta.WHNF public import Lean.KeyedDeclsAttribute public import Lean.ParserCompiler.Attribute public import Lean.Parser.Extension import Init.Data.Range.Polymorphic.Iterators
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isOptParam(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_replace_expr(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t lean_has_compile_error(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 l_Lean_Environment_evalConstCheck___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_meta_restrict;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_abortCommandExceptionId;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_ParserCompiler_CombinatorAttribute_getDeclFor_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Attribute_add(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_ParserCompiler_CombinatorAttribute_setDeclFor(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_ConstantInfo_value_x21(lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_TransparencyMode_lt(uint8_t, uint8_t);
struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_zipIdx___redArg(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_LocalContext_getFVar_x21(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Parser_registerParserAttributeHook(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_Context_tyName___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_Context_tyName___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_Context_tyName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_Context_tyName___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2_value_aux_1),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(114, 164, 180, 82, 232, 106, 164, 24)}};
static const lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "leadingNode"};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___closed__0 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__0_value;
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__1_value_aux_1),((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 41, 145, 230, 168, 227, 241, 30)}};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___closed__1 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__1_value;
static const lean_string_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "trailingNode"};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___closed__2 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__2_value;
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__3_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__3_value_aux_1),((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(11, 103, 4, 79, 164, 122, 74, 107)}};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___closed__3 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__3_value;
static const lean_string_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "node"};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___closed__4 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__4_value;
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__5_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__5_value_aux_1),((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(172, 125, 54, 68, 103, 5, 171, 140)}};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___closed__5 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__5_value;
static const lean_string_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "withAntiquot"};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___closed__6 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__6_value;
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__7_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ParserCompiler_parserNodeKind_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__7_value_aux_1),((lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(2, 88, 47, 17, 27, 77, 70, 127)}};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___closed__7 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___closed__7_value;
static const lean_array_object l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1___closed__0 = (const lean_object*)&l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_parserNodeKind_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_parserNodeKind_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ParserCompiler_compileParserExpr___redArg___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__1 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__1_value;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__0 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2_value_aux_1),((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2_value_aux_2),((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(107, 67, 254, 234, 65, 174, 209, 53)}};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2_value;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__3 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__3_value;
static const lean_ctor_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__4 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__4_value;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__9;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__8;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__11;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "refusing to generate code for imported parser declaration `"};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__12 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__12_value;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__13;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "`; use `@[run_parser_attribute_hooks]` on its definition instead."};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__14 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__14_value;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__15;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "don't know how to generate "};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__16 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__16_value;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = " for non-definition `"};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__18 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__18_value;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__19;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "TrailingParser"};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__20 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__20_value;
static const lean_ctor_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__21_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__21_value_aux_1),((lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__20_value),LEAN_SCALAR_PTR_LITERAL(232, 137, 139, 135, 36, 12, 238, 116)}};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__21 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__21_value;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = " for non-parser combinator `"};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__22 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__22_value;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__23;
static const lean_string_object l_Lean_ParserCompiler_compileParserExpr___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "call of unknown parser at `"};
static const lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__24 = (const lean_object*)&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__24_value;
static lean_once_cell_t l_Lean_ParserCompiler_compileParserExpr___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___closed__25;
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg___lam__1(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileEmbeddedParsers___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileEmbeddedParsers___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileEmbeddedParsers(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileEmbeddedParsers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1;
static const lean_array_object l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3;
static lean_once_cell_t l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__4;
static lean_once_cell_t l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__5;
static lean_once_cell_t l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6;
static lean_once_cell_t l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7;
static const lean_string_object l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ParserDescr"};
static const lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__8 = (const lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__8_value;
static const lean_ctor_object l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__9_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(92, 191, 134, 190, 206, 60, 55, 123)}};
static const lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__9 = (const lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__9_value;
static const lean_string_object l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "TrailingParserDescr"};
static const lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__10 = (const lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__10_value;
static const lean_ctor_object l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__11_value_aux_0),((lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(73, 30, 7, 95, 84, 115, 124, 250)}};
static const lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__11 = (const lean_object*)&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_registerParserCompiler___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_registerParserCompiler(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_registerParserCompiler___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_Context_tyName___redArg(lean_object* v_ctx_1_){
_start:
{
lean_object* v_categoryAttr_2_; lean_object* v_defn_3_; lean_object* v_valueTypeName_4_; 
v_categoryAttr_2_ = lean_ctor_get(v_ctx_1_, 1);
v_defn_3_ = lean_ctor_get(v_categoryAttr_2_, 0);
v_valueTypeName_4_ = lean_ctor_get(v_defn_3_, 3);
lean_inc(v_valueTypeName_4_);
return v_valueTypeName_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_Context_tyName___redArg___boxed(lean_object* v_ctx_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = l_Lean_ParserCompiler_Context_tyName___redArg(v_ctx_5_);
lean_dec_ref(v_ctx_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_Context_tyName(lean_object* v_00_u03b1_7_, lean_object* v_ctx_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = l_Lean_ParserCompiler_Context_tyName___redArg(v_ctx_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_Context_tyName___boxed(lean_object* v_00_u03b1_10_, lean_object* v_ctx_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Lean_ParserCompiler_Context_tyName(v_00_u03b1_10_, v_ctx_11_);
lean_dec_ref(v_ctx_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0(lean_object* v_ctx_18_, lean_object* v_e_19_){
_start:
{
lean_object* v___y_21_; uint8_t v___x_29_; 
v___x_29_ = l_Lean_Expr_isOptParam(v_e_19_);
if (v___x_29_ == 0)
{
v___y_21_ = v_e_19_;
goto v___jp_20_;
}
else
{
lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_30_ = l_Lean_Expr_appFn_x21(v_e_19_);
lean_dec_ref(v_e_19_);
v___x_31_ = l_Lean_Expr_appArg_x21(v___x_30_);
lean_dec_ref(v___x_30_);
v___y_21_ = v___x_31_;
goto v___jp_20_;
}
v___jp_20_:
{
lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_22_ = ((lean_object*)(l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2));
v___x_23_ = l_Lean_Expr_isConstOf(v___y_21_, v___x_22_);
lean_dec_ref(v___y_21_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; 
v___x_24_ = lean_box(0);
return v___x_24_;
}
else
{
lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_25_ = l_Lean_ParserCompiler_Context_tyName___redArg(v_ctx_18_);
v___x_26_ = lean_box(0);
v___x_27_ = l_Lean_mkConst(v___x_25_, v___x_26_);
v___x_28_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_28_, 0, v___x_27_);
return v___x_28_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___boxed(lean_object* v_ctx_32_, lean_object* v_e_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0(v_ctx_32_, v_e_33_);
lean_dec_ref(v_ctx_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg(lean_object* v_ctx_35_, lean_object* v_e_36_){
_start:
{
lean_object* v___f_37_; lean_object* v___x_38_; 
v___f_37_ = lean_alloc_closure((void*)(l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_37_, 0, v_ctx_35_);
v___x_38_ = lean_replace_expr(v___f_37_, v_e_36_);
lean_dec_ref(v___f_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___redArg___boxed(lean_object* v_ctx_39_, lean_object* v_e_40_){
_start:
{
lean_object* v_res_41_; 
v_res_41_ = l_Lean_ParserCompiler_replaceParserTy___redArg(v_ctx_39_, v_e_40_);
lean_dec_ref(v_e_40_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy(lean_object* v_00_u03b1_42_, lean_object* v_ctx_43_, lean_object* v_e_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_ParserCompiler_replaceParserTy___redArg(v_ctx_43_, v_e_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_replaceParserTy___boxed(lean_object* v_00_u03b1_46_, lean_object* v_ctx_47_, lean_object* v_e_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_ParserCompiler_replaceParserTy(v_00_u03b1_46_, v_ctx_47_, v_e_48_);
lean_dec_ref(v_e_48_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___lam__0(lean_object* v_k_50_, lean_object* v_b_51_, lean_object* v_c_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
lean_object* v___x_58_; 
lean_inc(v___y_56_);
lean_inc_ref(v___y_55_);
lean_inc(v___y_54_);
lean_inc_ref(v___y_53_);
v___x_58_ = lean_apply_7(v_k_50_, v_b_51_, v_c_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_58_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_58_);
lean_dec_ref(v___x_58_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___lam__0___boxed(lean_object* v_k_59_, lean_object* v_b_60_, lean_object* v_c_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___lam__0(v_k_59_, v_b_60_, v_c_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
return v_res_67_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg(lean_object* v_e_68_, lean_object* v_k_69_, uint8_t v_cleanupAnnotations_70_, uint8_t v_preserveNondepLet_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
lean_object* v___f_77_; uint8_t v___x_78_; uint8_t v___x_79_; lean_object* v___x_80_; lean_object* v___y_81_; uint8_t v___y_82_; 
v___f_77_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_77_, 0, v_k_69_);
v___x_78_ = 1;
v___x_79_ = 0;
v___x_80_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_68_, v___x_78_, v___x_78_, v_preserveNondepLet_71_, v___x_79_, v___x_80_, v___f_77_, v_cleanupAnnotations_70_, v___y_72_, v___y_73_, v___y_74_, v___y_75_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
uint8_t v_tag_83_; 
v_tag_83_ = 0;
struct lean_results_1 _res = {v___y_81_, v_tag_83_};
return _res;
}
else
{
uint8_t v_tag_84_; 
v_tag_84_ = 1;
struct lean_results_1 _res = {v___y_81_, v_tag_84_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___boxed(lean_object* v_e_85_, lean_object* v_k_86_, lean_object* v_cleanupAnnotations_87_, lean_object* v_preserveNondepLet_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_94_; uint8_t v_preserveNondepLet_boxed_95_; lean_object* v_res_96_; 
v_cleanupAnnotations_boxed_94_ = lean_unbox(v_cleanupAnnotations_87_);
v_preserveNondepLet_boxed_95_ = lean_unbox(v_preserveNondepLet_88_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg(v_e_85_, v_k_86_, v_cleanupAnnotations_boxed_94_, v_preserveNondepLet_boxed_95_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0(lean_object* v_00_u03b1_97_, lean_object* v_e_98_, lean_object* v_k_99_, uint8_t v_cleanupAnnotations_100_, uint8_t v_preserveNondepLet_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
return l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg(v_e_98_, v_k_99_, v_cleanupAnnotations_100_, v_preserveNondepLet_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___boxed(lean_object* v_00_u03b1_109_, lean_object* v_e_110_, lean_object* v_k_111_, lean_object* v_cleanupAnnotations_112_, lean_object* v_preserveNondepLet_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_119_; uint8_t v_preserveNondepLet_boxed_120_; lean_object* v_res_121_; 
v_cleanupAnnotations_boxed_119_ = lean_unbox(v_cleanupAnnotations_112_);
v_preserveNondepLet_boxed_120_ = lean_unbox(v_preserveNondepLet_113_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0(v_00_u03b1_109_, v_e_110_, v_k_111_, v_cleanupAnnotations_boxed_119_, v_preserveNondepLet_boxed_120_, v___y_114_, v___y_115_, v___y_116_, v___y_117_);
v_res_121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_121_, 0, _res.v0);
}
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec(v___y_115_);
lean_dec_ref(v___y_114_);
return v_res_121_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__1(lean_object* v_e_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
lean_object* v___y_129_; lean_object* v___x_134_; uint8_t v_transparency_135_; uint8_t v___x_136_; uint8_t v___x_137_; 
v___x_134_ = l_Lean_Meta_Context_config(v_a_123_);
v_transparency_135_ = lean_ctor_get_uint8(v___x_134_, 9);
lean_dec_ref(v___x_134_);
v___x_136_ = 1;
v___x_137_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_135_, v___x_136_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(v_e_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_);
v___x_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_138_, 0, _res.v0);
}
v___y_129_ = v___x_138_;
goto v___jp_128_;
}
else
{
lean_object* v_keyedConfig_139_; uint8_t v_trackZetaDelta_140_; lean_object* v_zetaDeltaSet_141_; lean_object* v_lctx_142_; lean_object* v_localInstances_143_; lean_object* v_defEqCtx_x3f_144_; lean_object* v_synthPendingDepth_145_; lean_object* v_customCanUnfoldPredicate_x3f_146_; uint8_t v_univApprox_147_; uint8_t v_inTypeClassResolution_148_; uint8_t v_cacheInferType_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; 
v_keyedConfig_139_ = lean_ctor_get(v_a_123_, 0);
v_trackZetaDelta_140_ = lean_ctor_get_uint8(v_a_123_, sizeof(void*)*7);
v_zetaDeltaSet_141_ = lean_ctor_get(v_a_123_, 1);
v_lctx_142_ = lean_ctor_get(v_a_123_, 2);
v_localInstances_143_ = lean_ctor_get(v_a_123_, 3);
v_defEqCtx_x3f_144_ = lean_ctor_get(v_a_123_, 4);
v_synthPendingDepth_145_ = lean_ctor_get(v_a_123_, 5);
v_customCanUnfoldPredicate_x3f_146_ = lean_ctor_get(v_a_123_, 6);
v_univApprox_147_ = lean_ctor_get_uint8(v_a_123_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_148_ = lean_ctor_get_uint8(v_a_123_, sizeof(void*)*7 + 2);
v_cacheInferType_149_ = lean_ctor_get_uint8(v_a_123_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_139_);
v___x_150_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_136_, v_keyedConfig_139_);
lean_inc(v_customCanUnfoldPredicate_x3f_146_);
lean_inc(v_synthPendingDepth_145_);
lean_inc(v_defEqCtx_x3f_144_);
lean_inc_ref(v_localInstances_143_);
lean_inc_ref(v_lctx_142_);
lean_inc(v_zetaDeltaSet_141_);
v___x_151_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_151_, 0, v___x_150_);
lean_ctor_set(v___x_151_, 1, v_zetaDeltaSet_141_);
lean_ctor_set(v___x_151_, 2, v_lctx_142_);
lean_ctor_set(v___x_151_, 3, v_localInstances_143_);
lean_ctor_set(v___x_151_, 4, v_defEqCtx_x3f_144_);
lean_ctor_set(v___x_151_, 5, v_synthPendingDepth_145_);
lean_ctor_set(v___x_151_, 6, v_customCanUnfoldPredicate_x3f_146_);
lean_ctor_set_uint8(v___x_151_, sizeof(void*)*7, v_trackZetaDelta_140_);
lean_ctor_set_uint8(v___x_151_, sizeof(void*)*7 + 1, v_univApprox_147_);
lean_ctor_set_uint8(v___x_151_, sizeof(void*)*7 + 2, v_inTypeClassResolution_148_);
lean_ctor_set_uint8(v___x_151_, sizeof(void*)*7 + 3, v_cacheInferType_149_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(v_e_122_, v___x_151_, v_a_124_, v_a_125_, v_a_126_);
v___x_152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_152_, 0, _res.v0);
}
lean_dec_ref_known(v___x_151_, 7);
v___y_129_ = v___x_152_;
goto v___jp_128_;
}
v___jp_128_:
{
if (lean_ptr_tag(v___y_129_) == 0)
{
lean_object* v_a_130_; uint8_t v_tag_131_; 
v_a_130_ = lean_ctor_get(v___y_129_, 0);
lean_inc(v_a_130_);
lean_dec_ref_known(v___y_129_, 1);
v_tag_131_ = 0;
struct lean_results_1 _res = {v_a_130_, v_tag_131_};
return _res;
}
else
{
lean_object* v_a_132_; uint8_t v_tag_133_; 
v_a_132_ = lean_ctor_get(v___y_129_, 0);
lean_inc(v_a_132_);
lean_dec_ref_known(v___y_129_, 1);
v_tag_133_ = 1;
struct lean_results_1 _res = {v_a_132_, v_tag_133_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__1___boxed(lean_object* v_e_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__1(v_e_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
lean_dec(v_a_157_);
lean_dec_ref(v_a_156_);
lean_dec(v_a_155_);
lean_dec_ref(v_a_154_);
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(lean_object* v_type_160_, lean_object* v_k_161_, uint8_t v_cleanupAnnotations_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v___f_168_; uint8_t v___x_169_; lean_object* v___x_170_; lean_object* v___y_171_; uint8_t v___y_172_; 
v___f_168_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_168_, 0, v_k_161_);
v___x_169_ = 0;
v___x_170_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_169_, v___x_170_, v_type_160_, v___f_168_, v_cleanupAnnotations_162_, v___x_169_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v___y_171_ = _res.v0;
v___y_172_ = _res.v1;
}
if (v___y_172_ == 0)
{
uint8_t v_tag_173_; 
v_tag_173_ = 0;
struct lean_results_1 _res = {v___y_171_, v_tag_173_};
return _res;
}
else
{
uint8_t v_tag_174_; 
v_tag_174_ = 1;
struct lean_results_1 _res = {v___y_171_, v_tag_174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg___boxed(lean_object* v_type_175_, lean_object* v_k_176_, lean_object* v_cleanupAnnotations_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_183_; lean_object* v_res_184_; 
v_cleanupAnnotations_boxed_183_ = lean_unbox(v_cleanupAnnotations_177_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(v_type_175_, v_k_176_, v_cleanupAnnotations_boxed_183_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
v_res_184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_184_, 0, _res.v0);
}
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
return v_res_184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3(lean_object* v_00_u03b1_185_, lean_object* v_type_186_, lean_object* v_k_187_, uint8_t v_cleanupAnnotations_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(v_type_186_, v_k_187_, v_cleanupAnnotations_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___boxed(lean_object* v_00_u03b1_196_, lean_object* v_type_197_, lean_object* v_k_198_, lean_object* v_cleanupAnnotations_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_205_; lean_object* v_res_206_; 
v_cleanupAnnotations_boxed_205_ = lean_unbox(v_cleanupAnnotations_199_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3(v_00_u03b1_196_, v_type_197_, v_k_198_, v_cleanupAnnotations_boxed_205_, v___y_200_, v___y_201_, v___y_202_, v___y_203_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v___y_203_);
lean_dec_ref(v___y_202_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__2(lean_object* v___x_207_, lean_object* v_as_208_, size_t v_i_209_, size_t v_stop_210_, lean_object* v_b_211_){
_start:
{
lean_object* v___y_213_; uint8_t v___x_217_; 
v___x_217_ = lean_usize_dec_eq(v_i_209_, v_stop_210_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; lean_object* v_fst_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_218_ = lean_array_uget_borrowed(v_as_208_, v_i_209_);
v_fst_219_ = lean_ctor_get(v___x_218_, 0);
v___x_220_ = l_Lean_LocalContext_getFVar_x21(v___x_207_, v_fst_219_);
v___x_221_ = l_Lean_LocalDecl_type(v___x_220_);
lean_dec_ref(v___x_220_);
v___x_222_ = ((lean_object*)(l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2));
v___x_223_ = l_Lean_Expr_isConstOf(v___x_221_, v___x_222_);
lean_dec_ref(v___x_221_);
if (v___x_223_ == 0)
{
v___y_213_ = v_b_211_;
goto v___jp_212_;
}
else
{
lean_object* v___x_224_; 
lean_inc(v___x_218_);
v___x_224_ = lean_array_push(v_b_211_, v___x_218_);
v___y_213_ = v___x_224_;
goto v___jp_212_;
}
}
else
{
return v_b_211_;
}
v___jp_212_:
{
size_t v___x_214_; size_t v___x_215_; 
v___x_214_ = ((size_t)1ULL);
v___x_215_ = lean_usize_add(v_i_209_, v___x_214_);
v_i_209_ = v___x_215_;
v_b_211_ = v___y_213_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__2___boxed(lean_object* v___x_225_, lean_object* v_as_226_, lean_object* v_i_227_, lean_object* v_stop_228_, lean_object* v_b_229_){
_start:
{
size_t v_i_boxed_230_; size_t v_stop_boxed_231_; lean_object* v_res_232_; 
v_i_boxed_230_ = lean_unbox_usize(v_i_227_);
lean_dec(v_i_227_);
v_stop_boxed_231_ = lean_unbox_usize(v_stop_228_);
lean_dec(v_stop_228_);
v_res_232_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__2(v___x_225_, v_as_226_, v_i_boxed_230_, v_stop_boxed_231_, v_b_229_);
lean_dec_ref(v_as_226_);
lean_dec_ref(v___x_225_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___lam__0___boxed(lean_object* v_x_233_, lean_object* v_e_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_ParserCompiler_parserNodeKind_x3f___lam__0(v_x_233_, v_e_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
lean_dec(v___y_236_);
lean_dec_ref(v___y_235_);
lean_dec_ref(v_x_233_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1(lean_object* v_a_263_, lean_object* v_params_264_, lean_object* v_x_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
lean_object* v___x_271_; lean_object* v___y_273_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v___x_287_ = l_Array_zipIdx___redArg(v_params_264_, v___x_271_);
v___x_288_ = lean_array_get_size(v___x_287_);
v___x_289_ = ((lean_object*)(l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1___closed__0));
v___x_290_ = lean_nat_dec_lt(v___x_271_, v___x_288_);
if (v___x_290_ == 0)
{
lean_dec_ref(v___x_287_);
v___y_273_ = v___x_289_;
goto v___jp_272_;
}
else
{
lean_object* v_lctx_291_; size_t v___x_292_; size_t v___x_293_; lean_object* v___x_294_; 
v_lctx_291_ = lean_ctor_get(v___y_266_, 2);
v___x_292_ = ((size_t)0ULL);
v___x_293_ = lean_usize_of_nat(v___x_288_);
v___x_294_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__2(v_lctx_291_, v___x_287_, v___x_292_, v___x_293_, v___x_289_);
lean_dec_ref(v___x_287_);
v___y_273_ = v___x_294_;
goto v___jp_272_;
}
v___jp_272_:
{
lean_object* v___x_274_; lean_object* v___x_275_; uint8_t v___x_276_; 
v___x_274_ = lean_array_get_size(v___y_273_);
v___x_275_ = lean_unsigned_to_nat(1u);
v___x_276_ = lean_nat_dec_eq(v___x_274_, v___x_275_);
if (v___x_276_ == 0)
{
lean_object* v___x_277_; uint8_t v_tag_278_; 
lean_dec_ref(v___y_273_);
v___x_277_ = lean_box(0);
v_tag_278_ = 0;
struct lean_results_1 _res = {v___x_277_, v_tag_278_};
return _res;
}
else
{
lean_object* v___x_279_; lean_object* v_snd_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_279_ = lean_array_fget(v___y_273_, v___x_271_);
lean_dec_ref(v___y_273_);
v_snd_280_ = lean_ctor_get(v___x_279_, 1);
lean_inc(v_snd_280_);
lean_dec(v___x_279_);
v___x_281_ = l_Lean_Expr_getAppNumArgs(v_a_263_);
v___x_282_ = lean_nat_sub(v___x_281_, v_snd_280_);
lean_dec(v_snd_280_);
lean_dec(v___x_281_);
v___x_283_ = lean_nat_sub(v___x_282_, v___x_275_);
lean_dec(v___x_282_);
v___x_284_ = l_Lean_Expr_getRevArg_x21(v_a_263_, v___x_283_);
return l_Lean_ParserCompiler_parserNodeKind_x3f(v___x_284_, v___y_266_, v___y_267_, v___y_268_, v___y_269_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1___boxed(lean_object* v_a_295_, lean_object* v_params_296_, lean_object* v_x_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1(v_a_295_, v_params_296_, v_x_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec_ref(v_x_297_);
lean_dec_ref(v_a_295_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_parserNodeKind_x3f(lean_object* v_e_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v___f_310_; lean_object* v___y_311_; uint8_t v___y_312_; 
v___f_310_ = lean_alloc_closure((void*)(l_Lean_ParserCompiler_parserNodeKind_x3f___lam__0___boxed), 7, 0);
{
struct lean_results_1 _res = l_Lean_Meta_whnfCore(v_e_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v___y_311_ = _res.v0;
v___y_312_ = _res.v1;
}
if (v___y_312_ == 0)
{
switch(lean_obj_tag(v___y_311_))
{
case 6:
{
goto v___jp_327_;
}
case 8:
{
goto v___jp_327_;
}
default: 
{
lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v___x_333_; 
lean_dec_ref(v___f_310_);
v___x_331_ = ((lean_object*)(l_Lean_ParserCompiler_parserNodeKind_x3f___closed__1));
v___x_332_ = lean_unsigned_to_nat(3u);
v___x_333_ = l_Lean_Expr_isAppOfArity(v___y_311_, v___x_331_, v___x_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_334_ = ((lean_object*)(l_Lean_ParserCompiler_parserNodeKind_x3f___closed__3));
v___x_335_ = lean_unsigned_to_nat(4u);
v___x_336_ = l_Lean_Expr_isAppOfArity(v___y_311_, v___x_334_, v___x_335_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_337_ = ((lean_object*)(l_Lean_ParserCompiler_parserNodeKind_x3f___closed__5));
v___x_338_ = lean_unsigned_to_nat(2u);
v___x_339_ = l_Lean_Expr_isAppOfArity(v___y_311_, v___x_337_, v___x_338_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; uint8_t v___x_341_; 
v___x_340_ = ((lean_object*)(l_Lean_ParserCompiler_parserNodeKind_x3f___closed__7));
v___x_341_ = l_Lean_Expr_isAppOfArity(v___y_311_, v___x_340_, v___x_338_);
if (v___x_341_ == 0)
{
lean_object* v___f_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
lean_inc(v___y_311_);
v___f_342_ = lean_alloc_closure((void*)(l_Lean_ParserCompiler_parserNodeKind_x3f___lam__1___boxed), 8, 1);
lean_closure_set(v___f_342_, 0, v___y_311_);
v___x_343_ = l_Lean_Expr_getAppFn(v___y_311_);
lean_dec(v___y_311_);
v___x_344_ = lean_infer_type(v___x_343_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
if (lean_ptr_tag(v___x_344_) == 0)
{
lean_object* v_a_345_; 
v_a_345_ = lean_ctor_get(v___x_344_, 0);
lean_inc(v_a_345_);
lean_dec_ref_known(v___x_344_, 1);
return l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(v_a_345_, v___f_342_, v___x_341_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
}
else
{
lean_object* v_a_348_; uint8_t v_tag_349_; 
lean_dec_ref(v___f_342_);
v_a_348_ = lean_ctor_get(v___x_344_, 0);
lean_inc(v_a_348_);
lean_dec_ref_known(v___x_344_, 1);
v_tag_349_ = 1;
struct lean_results_1 _res = {v_a_348_, v_tag_349_};
return _res;
}
}
else
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_350_ = lean_unsigned_to_nat(1u);
v___x_351_ = l_Lean_Expr_getAppNumArgs(v___y_311_);
v___x_352_ = lean_nat_sub(v___x_351_, v___x_350_);
lean_dec(v___x_351_);
v___x_353_ = lean_nat_sub(v___x_352_, v___x_350_);
lean_dec(v___x_352_);
v___x_354_ = l_Lean_Expr_getRevArg_x21(v___y_311_, v___x_353_);
lean_dec(v___y_311_);
v_e_304_ = v___x_354_;
goto _start;
}
}
else
{
goto v___jp_313_;
}
}
else
{
goto v___jp_313_;
}
}
else
{
goto v___jp_313_;
}
}
}
v___jp_313_:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___y_318_; uint8_t v___y_319_; 
v___x_314_ = l_Lean_Expr_getAppNumArgs(v___y_311_);
v___x_315_ = lean_unsigned_to_nat(1u);
v___x_316_ = lean_nat_sub(v___x_314_, v___x_315_);
lean_dec(v___x_314_);
v___x_317_ = l_Lean_Expr_getRevArg_x21(v___y_311_, v___x_316_);
lean_dec(v___y_311_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__1(v___x_317_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
if (v___y_319_ == 0)
{
lean_object* v___x_320_; uint8_t v_tag_321_; 
v___x_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_320_, 0, v___y_318_);
v_tag_321_ = 0;
struct lean_results_1 _res = {v___x_320_, v_tag_321_};
return _res;
}
else
{
lean_object* v___x_322_; uint8_t v___x_323_; 
lean_inc(v___y_318_);
v___x_322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_322_, 0, v___y_318_);
v___x_323_ = l_Lean_Exception_isInterrupt(v___y_318_);
if (v___x_323_ == 0)
{
uint8_t v___x_324_; 
v___x_324_ = l_Lean_Exception_isRuntime(v___y_318_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; uint8_t v_tag_326_; 
lean_dec_ref_known(v___x_322_, 1);
v___x_325_ = lean_box(0);
v_tag_326_ = 0;
struct lean_results_1 _res = {v___x_325_, v_tag_326_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_322_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_322_);
lean_dec_ref(v___x_322_);
return _res;
}
}
else
{
lean_dec(v___y_318_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_322_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_322_);
lean_dec_ref(v___x_322_);
return _res;
}
}
}
v___jp_327_:
{
uint8_t v___x_328_; 
v___x_328_ = 0;
return l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg(v___y_311_, v___f_310_, v___x_328_, v___x_328_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
}
}
else
{
uint8_t v_tag_357_; 
lean_dec_ref(v___f_310_);
v_tag_357_ = 1;
struct lean_results_1 _res = {v___y_311_, v_tag_357_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_parserNodeKind_x3f___lam__0(lean_object* v_x_358_, lean_object* v_e_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
return l_Lean_ParserCompiler_parserNodeKind_x3f(v_e_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_parserNodeKind_x3f___boxed(lean_object* v_e_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_res_373_; 
{
struct lean_results_1 _res = l_Lean_ParserCompiler_parserNodeKind_x3f(v_e_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_);
v_res_373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_373_, 0, _res.v0);
}
lean_dec(v_a_371_);
lean_dec_ref(v_a_370_);
lean_dec(v_a_369_);
lean_dec_ref(v_a_368_);
return v_res_373_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_374_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_375_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0);
v___x_376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_376_, 0, v___x_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg(){
_start:
{
lean_object* v___x_378_; 
v___x_378_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__1);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___boxed(lean_object* v___dummy_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg();
return v_res_380_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0(void){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg();
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5(lean_object* v_00_u03b2_382_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0);
return v___x_383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg___lam__0(lean_object* v_x_384_, lean_object* v_b_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
uint8_t v_tag_391_; 
v_tag_391_ = 0;
struct lean_results_1 _res = {v_b_385_, v_tag_391_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__0___boxed(lean_object* v_x_392_, lean_object* v_b_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg___lam__0(v_x_392_, v_b_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
lean_dec_ref(v_x_392_);
return v_res_399_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg(lean_object* v_ctx_403_, lean_object* v_as_404_, size_t v_i_405_, size_t v_stop_406_, lean_object* v_b_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
uint8_t v___x_413_; 
v___x_413_ = lean_usize_dec_eq(v_i_405_, v_stop_406_);
if (v___x_413_ == 0)
{
size_t v___x_414_; size_t v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_414_ = ((size_t)1ULL);
v___x_415_ = lean_usize_sub(v_i_405_, v___x_414_);
v___x_416_ = lean_array_uget_borrowed(v_as_404_, v___x_415_);
lean_inc(v___x_416_);
v___x_417_ = lean_infer_type(v___x_416_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
if (lean_ptr_tag(v___x_417_) == 0)
{
lean_object* v_a_418_; lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; lean_object* v___x_422_; 
v_a_418_ = lean_ctor_get(v___x_417_, 0);
lean_inc(v_a_418_);
lean_dec_ref_known(v___x_417_, 1);
lean_inc_ref(v_ctx_403_);
v___x_419_ = l_Lean_ParserCompiler_replaceParserTy___redArg(v_ctx_403_, v_a_418_);
lean_dec(v_a_418_);
v___x_420_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___closed__1));
v___x_421_ = 0;
v___x_422_ = l_Lean_mkForall(v___x_420_, v___x_421_, v___x_419_, v_b_407_);
v_i_405_ = v___x_415_;
v_b_407_ = v___x_422_;
goto _start;
}
else
{
lean_dec_ref(v_b_407_);
lean_dec_ref(v_ctx_403_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_417_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_417_);
lean_dec_ref(v___x_417_);
return _res;
}
}
else
{
uint8_t v_tag_425_; 
lean_dec_ref(v_ctx_403_);
v_tag_425_ = 0;
struct lean_results_1 _res = {v_b_407_, v_tag_425_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg___boxed(lean_object* v_ctx_426_, lean_object* v_as_427_, lean_object* v_i_428_, lean_object* v_stop_429_, lean_object* v_b_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
size_t v_i_boxed_436_; size_t v_stop_boxed_437_; lean_object* v_res_438_; 
v_i_boxed_436_ = lean_unbox_usize(v_i_428_);
lean_dec(v_i_428_);
v_stop_boxed_437_ = lean_unbox_usize(v_stop_429_);
lean_dec(v_stop_429_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg(v_ctx_426_, v_as_427_, v_i_boxed_436_, v_stop_boxed_437_, v_b_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
v_res_438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_438_, 0, _res.v0);
}
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
lean_dec_ref(v_as_427_);
return v_res_438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg___lam__3(lean_object* v_ctx_439_, lean_object* v_params_440_, lean_object* v_x_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_){
_start:
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_447_ = l_Lean_ParserCompiler_Context_tyName___redArg(v_ctx_439_);
v___x_448_ = lean_box(0);
v___x_449_ = l_Lean_mkConst(v___x_447_, v___x_448_);
v___x_450_ = lean_array_get_size(v_params_440_);
v___x_451_ = lean_unsigned_to_nat(0u);
v___x_452_ = lean_nat_dec_lt(v___x_451_, v___x_450_);
if (v___x_452_ == 0)
{
uint8_t v_tag_453_; 
lean_dec_ref(v_ctx_439_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_449_, v_tag_453_};
return _res;
}
else
{
size_t v___x_454_; size_t v___x_455_; 
v___x_454_ = lean_usize_of_nat(v___x_450_);
v___x_455_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg(v_ctx_439_, v_params_440_, v___x_454_, v___x_455_, v___x_449_, v___y_442_, v___y_443_, v___y_444_, v___y_445_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__3___boxed(lean_object* v_ctx_458_, lean_object* v_params_459_, lean_object* v_x_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
lean_object* v_res_466_; 
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg___lam__3(v_ctx_458_, v_params_459_, v_x_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
v_res_466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_466_, 0, _res.v0);
}
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec_ref(v_x_460_);
lean_dec_ref(v_params_459_);
return v_res_466_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_467_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0);
v___x_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_468_, 0, v___x_467_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg(){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg___closed__0);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg___boxed(lean_object* v___dummy_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg();
return v_res_472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2___lam__0(lean_object* v_k_473_, uint8_t v_usedLetOnly_474_, lean_object* v_xs_475_, lean_object* v_b_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v___x_482_; 
lean_inc(v___y_480_);
lean_inc_ref(v___y_479_);
lean_inc(v___y_478_);
lean_inc_ref(v___y_477_);
lean_inc_ref(v_xs_475_);
v___x_482_ = lean_apply_7(v_k_473_, v_xs_475_, v_b_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, lean_box(0));
if (lean_ptr_tag(v___x_482_) == 0)
{
lean_object* v_a_483_; uint8_t v___x_484_; uint8_t v___x_485_; lean_object* v___y_486_; uint8_t v___y_487_; 
v_a_483_ = lean_ctor_get(v___x_482_, 0);
lean_inc(v_a_483_);
lean_dec_ref_known(v___x_482_, 1);
v___x_484_ = 0;
v___x_485_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_475_, v_a_483_, v___x_484_, v_usedLetOnly_474_, v___x_484_, v___x_484_, v___x_485_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
lean_dec_ref(v_xs_475_);
struct lean_results_1 _res = {v___y_486_, v___y_487_};
return _res;
}
else
{
lean_dec_ref(v_xs_475_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_482_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_482_);
lean_dec_ref(v___x_482_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2___lam__0___boxed(lean_object* v_k_488_, lean_object* v_usedLetOnly_489_, lean_object* v_xs_490_, lean_object* v_b_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
uint8_t v_usedLetOnly_boxed_497_; lean_object* v_res_498_; 
v_usedLetOnly_boxed_497_ = lean_unbox(v_usedLetOnly_489_);
{
struct lean_results_1 _res = l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2___lam__0(v_k_488_, v_usedLetOnly_boxed_497_, v_xs_490_, v_b_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
return v_res_498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2(lean_object* v_e_499_, lean_object* v_k_500_, uint8_t v_cleanupAnnotations_501_, uint8_t v_preserveNondepLet_502_, uint8_t v_usedLetOnly_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
lean_object* v___x_509_; lean_object* v___f_510_; 
v___x_509_ = lean_box(v_usedLetOnly_503_);
v___f_510_ = lean_alloc_closure((void*)(l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2___lam__0___boxed), 9, 2);
lean_closure_set(v___f_510_, 0, v_k_500_);
lean_closure_set(v___f_510_, 1, v___x_509_);
return l_Lean_Meta_lambdaLetTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__0___redArg(v_e_499_, v___f_510_, v_cleanupAnnotations_501_, v_preserveNondepLet_502_, v___y_504_, v___y_505_, v___y_506_, v___y_507_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2___boxed(lean_object* v_e_513_, lean_object* v_k_514_, lean_object* v_cleanupAnnotations_515_, lean_object* v_preserveNondepLet_516_, lean_object* v_usedLetOnly_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_523_; uint8_t v_preserveNondepLet_boxed_524_; uint8_t v_usedLetOnly_boxed_525_; lean_object* v_res_526_; 
v_cleanupAnnotations_boxed_523_ = lean_unbox(v_cleanupAnnotations_515_);
v_preserveNondepLet_boxed_524_ = lean_unbox(v_preserveNondepLet_516_);
v_usedLetOnly_boxed_525_ = lean_unbox(v_usedLetOnly_517_);
{
struct lean_results_1 _res = l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2(v_e_513_, v_k_514_, v_cleanupAnnotations_boxed_523_, v_preserveNondepLet_boxed_524_, v_usedLetOnly_boxed_525_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v_res_526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_526_, 0, _res.v0);
}
lean_dec(v___y_521_);
lean_dec_ref(v___y_520_);
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
return v_res_526_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0(void){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0);
v___x_528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
return v___x_528_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_529_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0);
v___x_530_ = lean_unsigned_to_nat(0u);
v___x_531_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
lean_ctor_set(v___x_531_, 2, v___x_530_);
lean_ctor_set(v___x_531_, 3, v___x_530_);
lean_ctor_set(v___x_531_, 4, v___x_529_);
lean_ctor_set(v___x_531_, 5, v___x_529_);
lean_ctor_set(v___x_531_, 6, v___x_529_);
lean_ctor_set(v___x_531_, 7, v___x_529_);
lean_ctor_set(v___x_531_, 8, v___x_529_);
lean_ctor_set(v___x_531_, 9, v___x_529_);
lean_ctor_set(v___x_531_, 10, v___x_529_);
return v___x_531_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_532_ = lean_unsigned_to_nat(32u);
v___x_533_ = lean_mk_empty_array_with_capacity(v___x_532_);
v___x_534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_534_, 0, v___x_533_);
return v___x_534_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3(void){
_start:
{
size_t v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_535_ = ((size_t)5ULL);
v___x_536_ = lean_unsigned_to_nat(0u);
v___x_537_ = lean_unsigned_to_nat(32u);
v___x_538_ = lean_mk_empty_array_with_capacity(v___x_537_);
v___x_539_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__2);
v___x_540_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_540_, 0, v___x_539_);
lean_ctor_set(v___x_540_, 1, v___x_538_);
lean_ctor_set(v___x_540_, 2, v___x_536_);
lean_ctor_set(v___x_540_, 3, v___x_536_);
lean_ctor_set_usize(v___x_540_, 4, v___x_535_);
return v___x_540_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4(void){
_start:
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_541_ = lean_box(1);
v___x_542_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3);
v___x_543_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__0);
v___x_544_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_544_, 0, v___x_543_);
lean_ctor_set(v___x_544_, 1, v___x_542_);
lean_ctor_set(v___x_544_, 2, v___x_541_);
return v___x_544_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6(void){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__5));
v___x_547_ = l_Lean_stringToMessageData(v___x_546_);
return v___x_547_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8(void){
_start:
{
lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_549_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__7));
v___x_550_ = l_Lean_stringToMessageData(v___x_549_);
return v___x_550_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10(void){
_start:
{
lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_552_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__9));
v___x_553_ = l_Lean_stringToMessageData(v___x_552_);
return v___x_553_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12(void){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_555_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__11));
v___x_556_ = l_Lean_stringToMessageData(v___x_555_);
return v___x_556_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14(void){
_start:
{
lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_558_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__13));
v___x_559_ = l_Lean_stringToMessageData(v___x_558_);
return v___x_559_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16(void){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_561_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__15));
v___x_562_ = l_Lean_stringToMessageData(v___x_561_);
return v___x_562_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18(void){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_564_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__17));
v___x_565_ = l_Lean_stringToMessageData(v___x_564_);
return v___x_565_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20(void){
_start:
{
lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_567_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__19));
v___x_568_ = l_Lean_stringToMessageData(v___x_567_);
return v___x_568_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22(void){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_570_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__21));
v___x_571_ = l_Lean_stringToMessageData(v___x_570_);
return v___x_571_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24(void){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; 
v___x_573_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__23));
v___x_574_ = l_Lean_stringToMessageData(v___x_573_);
return v___x_574_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__25));
v___x_577_ = l_Lean_stringToMessageData(v___x_576_);
return v___x_577_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_msg_578_, lean_object* v_declHint_579_, lean_object* v___y_580_){
_start:
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v_env_584_; uint8_t v___x_585_; 
v___x_582_ = lean_box(0);
v___x_583_ = lean_st_ref_get(v___y_580_);
v_env_584_ = lean_ctor_get(v___x_583_, 0);
lean_inc_ref(v_env_584_);
lean_dec(v___x_583_);
v___x_585_ = l_Lean_Name_isAnonymous(v_declHint_579_);
if (v___x_585_ == 0)
{
uint8_t v_isExporting_586_; 
v_isExporting_586_ = lean_ctor_get_uint8(v_env_584_, sizeof(void*)*13);
if (v_isExporting_586_ == 0)
{
uint8_t v_tag_587_; 
lean_dec_ref(v_env_584_);
lean_dec(v_declHint_579_);
v_tag_587_ = 0;
struct lean_results_1 _res = {v_msg_578_, v_tag_587_};
return _res;
}
else
{
lean_object* v___x_588_; uint8_t v___x_589_; 
lean_inc_ref(v_env_584_);
v___x_588_ = l_Lean_Environment_setExporting(v_env_584_, v___x_585_);
v___x_589_ = l_Lean_Environment_contains(v___x_588_, v_declHint_579_, v_isExporting_586_);
if (v___x_589_ == 0)
{
uint8_t v_tag_590_; 
lean_dec_ref(v___x_588_);
lean_dec_ref(v_env_584_);
lean_dec(v_declHint_579_);
v_tag_590_ = 0;
struct lean_results_1 _res = {v_msg_578_, v_tag_590_};
return _res;
}
else
{
lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v_c_596_; lean_object* v___x_597_; 
v___x_591_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1);
v___x_592_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4);
v___x_593_ = l_Lean_Options_empty;
lean_inc_ref(v___x_588_);
v___x_594_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_594_, 0, v___x_588_);
lean_ctor_set(v___x_594_, 1, v___x_591_);
lean_ctor_set(v___x_594_, 2, v___x_592_);
lean_ctor_set(v___x_594_, 3, v___x_593_);
lean_inc(v_declHint_579_);
v___x_595_ = l_Lean_MessageData_ofConstName(v_declHint_579_, v___x_585_);
v_c_596_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_596_, 0, v___x_594_);
lean_ctor_set(v_c_596_, 1, v___x_595_);
v___x_597_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_588_, v_declHint_579_);
lean_dec_ref(v___x_588_);
if (!lean_is_scalar(v___x_597_))
{
lean_object* v_val_605_; lean_object* v___x_606_; lean_object* v_modules_607_; lean_object* v_moduleNames_608_; lean_object* v_mod_609_; uint8_t v___x_622_; 
v_val_605_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_val_605_);
lean_dec_ref_known(v___x_597_, 1);
v___x_606_ = l_Lean_Environment_header(v_env_584_);
lean_dec_ref(v_env_584_);
v_modules_607_ = lean_ctor_get(v___x_606_, 3);
lean_inc_ref(v_modules_607_);
v_moduleNames_608_ = lean_ctor_get(v___x_606_, 4);
lean_inc_ref(v_moduleNames_608_);
lean_dec_ref(v___x_606_);
v_mod_609_ = lean_array_get(v___x_582_, v_moduleNames_608_, v_val_605_);
lean_dec_ref(v_moduleNames_608_);
v___x_622_ = l_Lean_isPrivateName(v_declHint_579_);
lean_dec(v_declHint_579_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; uint8_t v___x_624_; 
v___x_623_ = lean_array_get_size(v_modules_607_);
v___x_624_ = lean_nat_dec_lt(v_val_605_, v___x_623_);
if (v___x_624_ == 0)
{
lean_dec_ref(v_modules_607_);
lean_dec(v_val_605_);
goto v___jp_610_;
}
else
{
lean_object* v___x_625_; lean_object* v_toImport_626_; uint8_t v_isExported_627_; 
v___x_625_ = lean_array_fget(v_modules_607_, v_val_605_);
lean_dec(v_val_605_);
lean_dec_ref(v_modules_607_);
v_toImport_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc_ref(v_toImport_626_);
lean_dec(v___x_625_);
v_isExported_627_ = lean_ctor_get_uint8(v_toImport_626_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_626_);
if (v_isExported_627_ == 0)
{
goto v___jp_610_;
}
else
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; uint8_t v_tag_641_; 
v___x_628_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16);
v___x_629_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
lean_ctor_set(v___x_629_, 1, v_c_596_);
v___x_630_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18);
v___x_631_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_629_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
v___x_632_ = l_Lean_MessageData_ofName(v_mod_609_);
lean_inc_ref(v___x_632_);
v___x_633_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_631_);
lean_ctor_set(v___x_633_, 1, v___x_632_);
v___x_634_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20);
v___x_635_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_635_, 0, v___x_633_);
lean_ctor_set(v___x_635_, 1, v___x_634_);
v___x_636_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v___x_632_);
v___x_637_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22);
v___x_638_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_638_, 0, v___x_636_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
v___x_639_ = l_Lean_MessageData_note(v___x_638_);
v___x_640_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_640_, 0, v_msg_578_);
lean_ctor_set(v___x_640_, 1, v___x_639_);
v_tag_641_ = 0;
struct lean_results_1 _res = {v___x_640_, v_tag_641_};
return _res;
}
}
}
else
{
lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; uint8_t v_tag_652_; 
lean_dec_ref(v_modules_607_);
lean_dec(v_val_605_);
v___x_642_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6);
v___x_643_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_642_);
lean_ctor_set(v___x_643_, 1, v_c_596_);
v___x_644_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24);
v___x_645_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_645_, 0, v___x_643_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
v___x_646_ = l_Lean_MessageData_ofName(v_mod_609_);
v___x_647_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_645_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
v___x_648_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26);
v___x_649_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_649_, 0, v___x_647_);
lean_ctor_set(v___x_649_, 1, v___x_648_);
v___x_650_ = l_Lean_MessageData_note(v___x_649_);
v___x_651_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_651_, 0, v_msg_578_);
lean_ctor_set(v___x_651_, 1, v___x_650_);
v_tag_652_ = 0;
struct lean_results_1 _res = {v___x_651_, v_tag_652_};
return _res;
}
v___jp_610_:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; uint8_t v_tag_621_; 
v___x_611_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10);
v___x_612_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
lean_ctor_set(v___x_612_, 1, v_c_596_);
v___x_613_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12);
v___x_614_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_614_, 0, v___x_612_);
lean_ctor_set(v___x_614_, 1, v___x_613_);
v___x_615_ = l_Lean_MessageData_ofName(v_mod_609_);
v___x_616_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_616_, 0, v___x_614_);
lean_ctor_set(v___x_616_, 1, v___x_615_);
v___x_617_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14);
v___x_618_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_618_, 0, v___x_616_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
v___x_619_ = l_Lean_MessageData_note(v___x_618_);
v___x_620_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_620_, 0, v_msg_578_);
lean_ctor_set(v___x_620_, 1, v___x_619_);
v_tag_621_ = 0;
struct lean_results_1 _res = {v___x_620_, v_tag_621_};
return _res;
}
}
else
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v_tag_604_; 
lean_dec_ref(v_env_584_);
lean_dec(v_declHint_579_);
v___x_598_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6);
v___x_599_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_598_);
lean_ctor_set(v___x_599_, 1, v_c_596_);
v___x_600_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8);
v___x_601_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_599_);
lean_ctor_set(v___x_601_, 1, v___x_600_);
v___x_602_ = l_Lean_MessageData_note(v___x_601_);
v___x_603_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_603_, 0, v_msg_578_);
lean_ctor_set(v___x_603_, 1, v___x_602_);
v_tag_604_ = 0;
struct lean_results_1 _res = {v___x_603_, v_tag_604_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_653_; 
lean_dec_ref(v_env_584_);
lean_dec(v_declHint_579_);
v_tag_653_ = 0;
struct lean_results_1 _res = {v_msg_578_, v_tag_653_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___boxed(lean_object* v_msg_654_, lean_object* v_declHint_655_, lean_object* v___y_656_, lean_object* v___y_657_){
_start:
{
lean_object* v_res_658_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg(v_msg_654_, v_declHint_655_, v___y_656_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v___y_656_);
return v_res_658_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11(lean_object* v_msg_659_, lean_object* v_declHint_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
lean_object* v___y_666_; uint8_t v___y_667_; lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v_tag_670_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg(v_msg_659_, v_declHint_660_, v___y_664_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
v___x_668_ = l_Lean_unknownIdentifierMessageTag;
v___x_669_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_669_, 0, v___x_668_);
lean_ctor_set(v___x_669_, 1, v___y_666_);
v_tag_670_ = 0;
struct lean_results_1 _res = {v___x_669_, v_tag_670_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11___boxed(lean_object* v_msg_671_, lean_object* v_declHint_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v_res_678_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11(v_msg_671_, v_declHint_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_);
v_res_678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_678_, 0, _res.v0);
}
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
return v_res_678_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6_spec__8(lean_object* v_msgData_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
lean_object* v___x_685_; lean_object* v_env_686_; uint8_t v___x_687_; lean_object* v_env_688_; lean_object* v___x_689_; lean_object* v_toCold_690_; lean_object* v_mctx_691_; lean_object* v_lctx_692_; lean_object* v_options_693_; lean_object* v___x_694_; lean_object* v___x_695_; uint8_t v_tag_696_; 
v___x_685_ = lean_st_ref_get(v___y_683_);
v_env_686_ = lean_ctor_get(v___x_685_, 0);
lean_inc_ref(v_env_686_);
lean_dec(v___x_685_);
v___x_687_ = 0;
v_env_688_ = l_Lean_Environment_setRecordingDeps(v_env_686_, v___x_687_);
v___x_689_ = lean_st_ref_get(v___y_681_);
v_toCold_690_ = lean_ctor_get(v___y_682_, 0);
v_mctx_691_ = lean_ctor_get(v___x_689_, 0);
lean_inc_ref(v_mctx_691_);
lean_dec(v___x_689_);
v_lctx_692_ = lean_ctor_get(v___y_680_, 2);
v_options_693_ = lean_ctor_get(v_toCold_690_, 2);
lean_inc_ref(v_options_693_);
lean_inc_ref(v_lctx_692_);
v___x_694_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_694_, 0, v_env_688_);
lean_ctor_set(v___x_694_, 1, v_mctx_691_);
lean_ctor_set(v___x_694_, 2, v_lctx_692_);
lean_ctor_set(v___x_694_, 3, v_options_693_);
v___x_695_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_695_, 0, v___x_694_);
lean_ctor_set(v___x_695_, 1, v_msgData_679_);
v_tag_696_ = 0;
struct lean_results_1 _res = {v___x_695_, v_tag_696_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6_spec__8___boxed(lean_object* v_msgData_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
lean_object* v_res_703_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6_spec__8(v_msgData_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_);
v_res_703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_703_, 0, _res.v0);
}
lean_dec(v___y_701_);
lean_dec_ref(v___y_700_);
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
return v_res_703_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(lean_object* v_msg_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
lean_object* v_ref_710_; lean_object* v___y_711_; uint8_t v___y_712_; lean_object* v___x_713_; uint8_t v_tag_714_; 
v_ref_710_ = lean_ctor_get(v___y_707_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6_spec__8(v_msg_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
lean_inc(v_ref_710_);
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v_ref_710_);
lean_ctor_set(v___x_713_, 1, v___y_711_);
v_tag_714_ = 1;
struct lean_results_1 _res = {v___x_713_, v_tag_714_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg___boxed(lean_object* v_msg_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_){
_start:
{
lean_object* v_res_721_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(v_msg_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec(v___y_719_);
lean_dec_ref(v___y_718_);
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
return v_res_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___redArg(lean_object* v_ref_722_, lean_object* v_msg_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_){
_start:
{
lean_object* v_toCold_729_; lean_object* v_currRecDepth_730_; lean_object* v_ref_731_; uint16_t v_optionFlags_732_; uint8_t v_suppressElabErrors_733_; uint8_t v_checkDeprecated_734_; uint8_t v_isRecordingDeps_735_; lean_object* v_ref_736_; lean_object* v___x_737_; lean_object* v___y_738_; uint8_t v___y_739_; 
v_toCold_729_ = lean_ctor_get(v___y_726_, 0);
v_currRecDepth_730_ = lean_ctor_get(v___y_726_, 1);
v_ref_731_ = lean_ctor_get(v___y_726_, 2);
v_optionFlags_732_ = lean_ctor_get_uint16(v___y_726_, sizeof(void*)*3);
v_suppressElabErrors_733_ = lean_ctor_get_uint8(v___y_726_, sizeof(void*)*3 + 2);
v_checkDeprecated_734_ = lean_ctor_get_uint8(v___y_726_, sizeof(void*)*3 + 3);
v_isRecordingDeps_735_ = lean_ctor_get_uint8(v___y_726_, sizeof(void*)*3 + 4);
v_ref_736_ = l_Lean_replaceRef(v_ref_722_, v_ref_731_);
lean_inc(v_currRecDepth_730_);
lean_inc_ref(v_toCold_729_);
v___x_737_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_737_, 0, v_toCold_729_);
lean_ctor_set(v___x_737_, 1, v_currRecDepth_730_);
lean_ctor_set(v___x_737_, 2, v_ref_736_);
lean_ctor_set_uint16(v___x_737_, sizeof(void*)*3, v_optionFlags_732_);
lean_ctor_set_uint8(v___x_737_, sizeof(void*)*3 + 2, v_suppressElabErrors_733_);
lean_ctor_set_uint8(v___x_737_, sizeof(void*)*3 + 3, v_checkDeprecated_734_);
lean_ctor_set_uint8(v___x_737_, sizeof(void*)*3 + 4, v_isRecordingDeps_735_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(v_msg_723_, v___y_724_, v___y_725_, v___x_737_, v___y_727_);
v___y_738_ = _res.v0;
v___y_739_ = _res.v1;
}
lean_dec_ref_known(v___x_737_, 3);
struct lean_results_1 _res = {v___y_738_, v___y_739_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___redArg___boxed(lean_object* v_ref_740_, lean_object* v_msg_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_){
_start:
{
lean_object* v_res_747_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___redArg(v_ref_740_, v_msg_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_);
v_res_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_747_, 0, _res.v0);
}
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec(v___y_743_);
lean_dec_ref(v___y_742_);
lean_dec(v_ref_740_);
return v_res_747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___redArg(lean_object* v_ref_748_, lean_object* v_msg_749_, lean_object* v_declHint_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
lean_object* v___y_756_; uint8_t v___y_757_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11(v_msg_749_, v_declHint_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
v___y_756_ = _res.v0;
v___y_757_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___redArg(v_ref_748_, v___y_756_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___redArg___boxed(lean_object* v_ref_760_, lean_object* v_msg_761_, lean_object* v_declHint_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v_res_768_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___redArg(v_ref_760_, v_msg_761_, v_declHint_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_);
v_res_768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_768_, 0, _res.v0);
}
lean_dec(v___y_766_);
lean_dec_ref(v___y_765_);
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
lean_dec(v_ref_760_);
return v_res_768_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_770_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__0));
v___x_771_ = l_Lean_stringToMessageData(v___x_770_);
return v___x_771_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_773_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__2));
v___x_774_ = l_Lean_stringToMessageData(v___x_773_);
return v___x_774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg(lean_object* v_ref_775_, lean_object* v_constName_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
lean_object* v___x_782_; uint8_t v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_782_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1);
v___x_783_ = 0;
lean_inc(v_constName_776_);
v___x_784_ = l_Lean_MessageData_ofConstName(v_constName_776_, v___x_783_);
v___x_785_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_785_, 0, v___x_782_);
lean_ctor_set(v___x_785_, 1, v___x_784_);
v___x_786_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3);
v___x_787_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_787_, 0, v___x_785_);
lean_ctor_set(v___x_787_, 1, v___x_786_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___redArg(v_ref_775_, v___x_787_, v_constName_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___boxed(lean_object* v_ref_790_, lean_object* v_constName_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_){
_start:
{
lean_object* v_res_797_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg(v_ref_790_, v_constName_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_);
v_res_797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_797_, 0, _res.v0);
}
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v_ref_790_);
return v_res_797_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___redArg(lean_object* v_constName_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_){
_start:
{
lean_object* v_ref_804_; 
v_ref_804_ = lean_ctor_get(v___y_801_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg(v_ref_804_, v_constName_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___redArg___boxed(lean_object* v_constName_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_){
_start:
{
lean_object* v_res_813_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___redArg(v_constName_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v_res_813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_813_, 0, _res.v0);
}
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
return v_res_813_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3(lean_object* v_constName_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v___x_820_; lean_object* v_env_821_; uint8_t v___x_822_; lean_object* v___x_823_; 
v___x_820_ = lean_st_ref_get(v___y_818_);
v_env_821_ = lean_ctor_get(v___x_820_, 0);
lean_inc_ref(v_env_821_);
lean_dec(v___x_820_);
v___x_822_ = 0;
v___x_823_ = l_Lean_Environment_find_x3f(v_env_821_, v_constName_814_, v___x_822_);
lean_dec_ref(v_env_821_);
if (!lean_is_scalar(v___x_823_))
{
lean_object* v_val_826_; uint8_t v_tag_827_; 
lean_dec(v_constName_814_);
v_val_826_ = lean_ctor_get(v___x_823_, 0);
lean_inc(v_val_826_);
lean_dec_ref_known(v___x_823_, 1);
v_tag_827_ = 0;
struct lean_results_1 _res = {v_val_826_, v_tag_827_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___redArg(v_constName_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3___boxed(lean_object* v_constName_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
lean_object* v_res_834_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3(v_constName_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
return v_res_834_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___lam__1(lean_object* v_b_835_, lean_object* v_arg_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_){
_start:
{
lean_object* v___x_842_; lean_object* v___x_843_; uint8_t v_tag_844_; 
v___x_842_ = l_Lean_Expr_app___override(v_b_835_, v_arg_836_);
v___x_843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_843_, 0, v___x_842_);
v_tag_844_ = 0;
struct lean_results_1 _res = {v___x_843_, v_tag_844_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___lam__1___boxed(lean_object* v_b_845_, lean_object* v_arg_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_){
_start:
{
lean_object* v_res_852_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___lam__1(v_b_845_, v_arg_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
v_res_852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_852_, 0, _res.v0);
}
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec(v___y_848_);
lean_dec_ref(v___y_847_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__1___boxed(lean_object* v_ctx_854_, lean_object* v_builtin_855_, lean_object* v_force_856_, lean_object* v_x_857_, lean_object* v_b_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
uint8_t v_builtin_boxed_864_; uint8_t v_force_boxed_865_; lean_object* v_res_866_; 
v_builtin_boxed_864_ = lean_unbox(v_builtin_855_);
v_force_boxed_865_ = lean_unbox(v_force_856_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg___lam__1(v_ctx_854_, v_builtin_boxed_864_, v_force_boxed_865_, v_x_857_, v_b_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_);
v_res_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_866_, 0, _res.v0);
}
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec_ref(v_x_857_);
return v_res_866_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg(lean_object* v_upperBound_867_, lean_object* v_params_868_, lean_object* v___y_869_, lean_object* v_ctx_870_, uint8_t v_builtin_871_, uint8_t v_force_872_, lean_object* v_a_873_, lean_object* v_b_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v___y_881_; uint8_t v___x_892_; 
v___x_892_ = lean_nat_dec_lt(v_a_873_, v_upperBound_867_);
if (v___x_892_ == 0)
{
uint8_t v_tag_893_; 
lean_dec(v_a_873_);
lean_dec_ref(v_ctx_870_);
v_tag_893_ = 0;
struct lean_results_1 _res = {v_b_874_, v_tag_893_};
return _res;
}
else
{
lean_object* v___f_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v___f_894_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___closed__0));
v___x_895_ = l_Lean_instInhabitedExpr;
v___x_896_ = lean_array_get_borrowed(v___x_895_, v_params_868_, v_a_873_);
v___x_897_ = lean_array_get_borrowed(v___x_895_, v___y_869_, v_a_873_);
lean_inc(v___x_896_);
v___x_898_ = lean_infer_type(v___x_896_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
if (lean_ptr_tag(v___x_898_) == 0)
{
lean_object* v_a_899_; uint8_t v___x_900_; lean_object* v___y_901_; uint8_t v___y_902_; 
v_a_899_ = lean_ctor_get(v___x_898_, 0);
lean_inc(v_a_899_);
lean_dec_ref_known(v___x_898_, 1);
v___x_900_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(v_a_899_, v___f_894_, v___x_900_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v___y_901_ = _res.v0;
v___y_902_ = _res.v1;
}
if (v___y_902_ == 0)
{
lean_object* v___x_903_; uint8_t v___x_904_; 
v___x_903_ = l_Lean_ParserCompiler_Context_tyName___redArg(v_ctx_870_);
v___x_904_ = l_Lean_Expr_isConstOf(v___y_901_, v___x_903_);
lean_dec(v___x_903_);
lean_dec(v___y_901_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; 
lean_inc(v___x_897_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___lam__1(v_b_874_, v___x_897_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v___x_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_905_, 0, _res.v0);
}
v___y_881_ = v___x_905_;
goto v___jp_880_;
}
else
{
lean_object* v___y_906_; uint8_t v___y_907_; 
lean_inc(v___x_897_);
lean_inc_ref(v_ctx_870_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg(v_ctx_870_, v_builtin_871_, v_force_872_, v___x_897_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v___y_906_ = _res.v0;
v___y_907_ = _res.v1;
}
if (v___y_907_ == 0)
{
lean_object* v___x_908_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___lam__1(v_b_874_, v___y_906_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v___x_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_908_, 0, _res.v0);
}
v___y_881_ = v___x_908_;
goto v___jp_880_;
}
else
{
lean_dec_ref(v_b_874_);
lean_dec(v_a_873_);
lean_dec_ref(v_ctx_870_);
struct lean_results_1 _res = {v___y_906_, v___y_907_};
return _res;
}
}
}
else
{
lean_dec_ref(v_b_874_);
lean_dec(v_a_873_);
lean_dec_ref(v_ctx_870_);
struct lean_results_1 _res = {v___y_901_, v___y_902_};
return _res;
}
}
else
{
lean_dec_ref(v_b_874_);
lean_dec(v_a_873_);
lean_dec_ref(v_ctx_870_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_898_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_898_);
lean_dec_ref(v___x_898_);
return _res;
}
}
v___jp_880_:
{
if (lean_ptr_tag(v___y_881_) == 0)
{
lean_object* v_a_882_; 
v_a_882_ = lean_ctor_get(v___y_881_, 0);
lean_inc(v_a_882_);
lean_dec_ref_known(v___y_881_, 1);
if (lean_obj_tag(v_a_882_) == 0)
{
lean_object* v_a_883_; uint8_t v_tag_884_; 
lean_dec(v_a_873_);
lean_dec_ref(v_ctx_870_);
v_a_883_ = lean_ctor_get(v_a_882_, 0);
lean_inc(v_a_883_);
lean_dec_ref_known(v_a_882_, 1);
v_tag_884_ = 0;
struct lean_results_1 _res = {v_a_883_, v_tag_884_};
return _res;
}
else
{
lean_object* v_a_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
v_a_885_ = lean_ctor_get(v_a_882_, 0);
lean_inc(v_a_885_);
lean_dec_ref_known(v_a_882_, 1);
v___x_886_ = lean_unsigned_to_nat(1u);
v___x_887_ = lean_nat_add(v_a_873_, v___x_886_);
lean_dec(v_a_873_);
v_a_873_ = v___x_887_;
v_b_874_ = v_a_885_;
goto _start;
}
}
else
{
lean_object* v_a_890_; uint8_t v_tag_891_; 
lean_dec(v_a_873_);
lean_dec_ref(v_ctx_870_);
v_a_890_ = lean_ctor_get(v___y_881_, 0);
lean_inc(v_a_890_);
lean_dec_ref_known(v___y_881_, 1);
v_tag_891_ = 1;
struct lean_results_1 _res = {v_a_890_, v_tag_891_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2(lean_object* v_ctx_911_, uint8_t v_builtin_912_, uint8_t v_force_913_, lean_object* v___x_914_, lean_object* v_a_915_, lean_object* v_params_916_, lean_object* v_x_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_930_; uint8_t v___x_934_; 
v___x_934_ = l_Lean_Expr_isApp(v_a_915_);
if (v___x_934_ == 0)
{
lean_object* v___x_935_; 
v___x_935_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2___closed__0));
v___y_930_ = v___x_935_;
goto v___jp_929_;
}
else
{
lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_936_ = l_Lean_Expr_getAppNumArgs(v_a_915_);
v___x_937_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_936_, v_a_915_);
lean_dec(v___x_936_);
v___y_930_ = v___x_937_;
goto v___jp_929_;
}
v___jp_923_:
{
lean_object* v___x_926_; lean_object* v___y_927_; uint8_t v___y_928_; 
v___x_926_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg(v___y_925_, v_params_916_, v___y_924_, v_ctx_911_, v_builtin_912_, v_force_913_, v___x_926_, v___x_914_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
lean_dec_ref(v___y_924_);
lean_dec(v___y_925_);
struct lean_results_1 _res = {v___y_927_, v___y_928_};
return _res;
}
v___jp_929_:
{
lean_object* v___x_931_; lean_object* v___x_932_; uint8_t v___x_933_; 
v___x_931_ = lean_array_get_size(v_params_916_);
v___x_932_ = lean_array_get_size(v___y_930_);
v___x_933_ = lean_nat_dec_le(v___x_931_, v___x_932_);
if (v___x_933_ == 0)
{
v___y_924_ = v___y_930_;
v___y_925_ = v___x_932_;
goto v___jp_923_;
}
else
{
v___y_924_ = v___y_930_;
v___y_925_ = v___x_931_;
goto v___jp_923_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2___boxed(lean_object* v_ctx_938_, lean_object* v_builtin_939_, lean_object* v_force_940_, lean_object* v___x_941_, lean_object* v_a_942_, lean_object* v_params_943_, lean_object* v_x_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
uint8_t v_builtin_boxed_950_; uint8_t v_force_boxed_951_; lean_object* v_res_952_; 
v_builtin_boxed_950_ = lean_unbox(v_builtin_939_);
v_force_boxed_951_ = lean_unbox(v_force_940_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2(v_ctx_938_, v_builtin_boxed_950_, v_force_boxed_951_, v___x_941_, v_a_942_, v_params_943_, v_x_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_);
v_res_952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_952_, 0, _res.v0);
}
lean_dec(v___y_948_);
lean_dec_ref(v___y_947_);
lean_dec(v___y_946_);
lean_dec_ref(v___y_945_);
lean_dec_ref(v_x_944_);
lean_dec_ref(v_params_943_);
lean_dec_ref(v_a_942_);
return v_res_952_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5(void){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0);
v___x_964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_964_, 0, v___x_963_);
return v___x_964_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6(void){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5);
v___x_966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
lean_ctor_set(v___x_966_, 1, v___x_965_);
return v___x_966_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0);
v___x_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_968_, 0, v___x_967_);
lean_ctor_set(v___x_968_, 1, v___x_967_);
return v___x_968_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__9(void){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_969_ = lean_unsigned_to_nat(0u);
v___x_970_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5);
v___x_971_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_971_, 0, v___x_970_);
lean_ctor_set(v___x_971_, 1, v___x_970_);
lean_ctor_set(v___x_971_, 2, v___x_969_);
return v___x_971_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__8(void){
_start:
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5);
v___x_973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
lean_ctor_set(v___x_973_, 1, v___x_972_);
return v___x_973_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7(void){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5___redArg();
return v___x_974_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__11(void){
_start:
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_975_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0);
v___x_976_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10);
v___x_977_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__9, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__9_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__9);
v___x_978_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__8, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__8_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__8);
v___x_979_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__5);
v___x_980_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7);
v___x_981_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
lean_ctor_set(v___x_981_, 1, v___x_979_);
lean_ctor_set(v___x_981_, 2, v___x_978_);
lean_ctor_set(v___x_981_, 3, v___x_979_);
lean_ctor_set(v___x_981_, 4, v___x_979_);
lean_ctor_set(v___x_981_, 5, v___x_979_);
lean_ctor_set(v___x_981_, 6, v___x_977_);
lean_ctor_set(v___x_981_, 7, v___x_976_);
lean_ctor_set(v___x_981_, 8, v___x_975_);
return v___x_981_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__13(void){
_start:
{
lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_983_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__12));
v___x_984_ = l_Lean_stringToMessageData(v___x_983_);
return v___x_984_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__15(void){
_start:
{
lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_986_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__14));
v___x_987_ = l_Lean_stringToMessageData(v___x_986_);
return v___x_987_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17(void){
_start:
{
lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_989_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__16));
v___x_990_ = l_Lean_stringToMessageData(v___x_989_);
return v___x_990_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__19(void){
_start:
{
lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_992_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__18));
v___x_993_ = l_Lean_stringToMessageData(v___x_992_);
return v___x_993_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__23(void){
_start:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_1000_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__22));
v___x_1001_ = l_Lean_stringToMessageData(v___x_1000_);
return v___x_1001_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__25(void){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; 
v___x_1003_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__24));
v___x_1004_ = l_Lean_stringToMessageData(v___x_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg(lean_object* v_ctx_1005_, uint8_t v_builtin_1006_, uint8_t v_force_1007_, lean_object* v_e_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
lean_object* v___f_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___f_1017_; lean_object* v___f_1018_; lean_object* v___y_1019_; uint8_t v___y_1020_; 
v___f_1014_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___closed__0));
v___x_1015_ = lean_box(v_builtin_1006_);
v___x_1016_ = lean_box(v_force_1007_);
lean_inc_ref_n(v_ctx_1005_, 2);
v___f_1017_ = lean_alloc_closure((void*)(l_Lean_ParserCompiler_compileParserExpr___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_1017_, 0, v_ctx_1005_);
lean_closure_set(v___f_1017_, 1, v___x_1015_);
lean_closure_set(v___f_1017_, 2, v___x_1016_);
v___f_1018_ = lean_alloc_closure((void*)(l_Lean_ParserCompiler_compileParserExpr___redArg___lam__3___boxed), 8, 1);
lean_closure_set(v___f_1018_, 0, v_ctx_1005_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfCore(v_e_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v___y_1019_ = _res.v0;
v___y_1020_ = _res.v1;
}
if (v___y_1020_ == 0)
{
lean_object* v_p_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; 
switch(lean_obj_tag(v___y_1019_))
{
case 6:
{
uint8_t v___x_1037_; uint8_t v___x_1038_; 
lean_dec_ref(v___f_1018_);
lean_dec_ref(v_ctx_1005_);
v___x_1037_ = 0;
v___x_1038_ = 1;
return l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2(v___y_1019_, v___f_1017_, v___x_1037_, v___x_1037_, v___x_1038_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
}
case 8:
{
uint8_t v___x_1041_; uint8_t v___x_1042_; 
lean_dec_ref(v___f_1018_);
lean_dec_ref(v_ctx_1005_);
v___x_1041_ = 0;
v___x_1042_ = 1;
return l_Lean_Meta_mapLambdaLetTelescope___at___00Lean_ParserCompiler_compileParserExpr_spec__2(v___y_1019_, v___f_1017_, v___x_1041_, v___x_1041_, v___x_1042_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
}
case 1:
{
lean_dec_ref(v___f_1018_);
lean_dec_ref(v___f_1017_);
lean_dec_ref(v_ctx_1005_);
struct lean_results_1 _res = {v___y_1019_, v___y_1020_};
return _res;
}
default: 
{
lean_object* v___x_1045_; 
lean_dec_ref(v___f_1017_);
v___x_1045_ = l_Lean_Expr_getAppFn(v___y_1019_);
if (lean_ptr_tag(v___x_1045_) == 4)
{
lean_object* v_declName_1046_; lean_object* v___x_1047_; lean_object* v_env_1048_; lean_object* v_varName_1049_; lean_object* v_categoryAttr_1050_; lean_object* v_combinatorAttr_1051_; lean_object* v___x_1052_; 
v_declName_1046_ = lean_ctor_get(v___x_1045_, 0);
lean_inc(v_declName_1046_);
lean_dec_ref_known(v___x_1045_, 2);
v___x_1047_ = lean_st_ref_get(v_a_1012_);
v_env_1048_ = lean_ctor_get(v___x_1047_, 0);
lean_inc_ref(v_env_1048_);
lean_dec(v___x_1047_);
v_varName_1049_ = lean_ctor_get(v_ctx_1005_, 0);
v_categoryAttr_1050_ = lean_ctor_get(v_ctx_1005_, 1);
v_combinatorAttr_1051_ = lean_ctor_get(v_ctx_1005_, 2);
v___x_1052_ = l_Lean_ParserCompiler_CombinatorAttribute_getDeclFor_x3f(v_combinatorAttr_1051_, v_env_1048_, v_declName_1046_);
if (!lean_is_scalar(v___x_1052_))
{
lean_object* v_val_1208_; 
lean_dec_ref(v_env_1048_);
lean_dec(v_declName_1046_);
lean_dec_ref(v___f_1018_);
v_val_1208_ = lean_ctor_get(v___x_1052_, 0);
lean_inc(v_val_1208_);
lean_dec_ref_known(v___x_1052_, 1);
v_p_1022_ = v_val_1208_;
v___y_1023_ = v_a_1009_;
v___y_1024_ = v_a_1010_;
v___y_1025_ = v_a_1011_;
v___y_1026_ = v_a_1012_;
goto v___jp_1021_;
}
else
{
lean_object* v___x_1053_; lean_object* v___y_1054_; uint8_t v___y_1055_; 
lean_inc(v_varName_1049_);
lean_inc_n(v_declName_1046_, 2);
v___x_1053_ = l_Lean_Name_append(v_declName_1046_, v_varName_1049_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3(v_declName_1046_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v___y_1054_ = _res.v0;
v___y_1055_ = _res.v1;
}
if (v___y_1055_ == 0)
{
lean_object* v___x_1056_; uint8_t v___x_1057_; lean_object* v___y_1058_; uint8_t v___y_1059_; 
v___x_1056_ = l_Lean_ConstantInfo_type(v___y_1054_);
v___x_1057_ = 0;
lean_inc_ref(v___x_1056_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(v___x_1056_, v___f_1014_, v___x_1057_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v___y_1058_ = _res.v0;
v___y_1059_ = _res.v1;
}
if (v___y_1059_ == 0)
{
lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; uint8_t v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v___y_1089_; lean_object* v___y_1090_; lean_object* v___y_1091_; uint8_t v___y_1159_; lean_object* v___y_1160_; uint8_t v___y_1170_; lean_object* v___x_1186_; uint8_t v___x_1187_; 
v___x_1186_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__21));
v___x_1187_ = l_Lean_Expr_isConstOf(v___y_1058_, v___x_1186_);
if (v___x_1187_ == 0)
{
lean_object* v___x_1188_; uint8_t v___x_1189_; 
v___x_1188_ = ((lean_object*)(l_Lean_ParserCompiler_replaceParserTy___redArg___lam__0___closed__2));
v___x_1189_ = l_Lean_Expr_isConstOf(v___y_1058_, v___x_1188_);
lean_dec(v___y_1058_);
if (v___x_1189_ == 0)
{
lean_object* v___y_1190_; uint8_t v___y_1191_; 
lean_dec_ref(v___x_1056_);
lean_dec(v___y_1054_);
lean_dec(v___x_1053_);
lean_dec_ref(v_env_1048_);
lean_dec(v_declName_1046_);
lean_dec_ref(v___f_1018_);
lean_inc(v___y_1019_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v___y_1019_, v___x_1057_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v___y_1190_ = _res.v0;
v___y_1191_ = _res.v1;
}
if (v___y_1191_ == 0)
{
if (lean_obj_tag(v___y_1190_) == 1)
{
lean_object* v_val_1192_; 
lean_dec(v___y_1019_);
v_val_1192_ = lean_ctor_get(v___y_1190_, 0);
lean_inc(v_val_1192_);
lean_dec_ref_known(v___y_1190_, 1);
v_e_1008_ = v_val_1192_;
goto _start;
}
else
{
lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
lean_inc(v_varName_1049_);
lean_dec(v___y_1190_);
lean_dec_ref(v_ctx_1005_);
v___x_1195_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17);
v___x_1196_ = l_Lean_MessageData_ofName(v_varName_1049_);
v___x_1197_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1195_);
lean_ctor_set(v___x_1197_, 1, v___x_1196_);
v___x_1198_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__23, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__23_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__23);
v___x_1199_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1197_);
lean_ctor_set(v___x_1199_, 1, v___x_1198_);
v___x_1200_ = l_Lean_MessageData_ofExpr(v___y_1019_);
v___x_1201_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1199_);
lean_ctor_set(v___x_1201_, 1, v___x_1200_);
v___x_1202_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3);
v___x_1203_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1201_);
lean_ctor_set(v___x_1203_, 1, v___x_1202_);
return l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(v___x_1203_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
}
}
else
{
uint8_t v_tag_1206_; 
lean_dec(v___y_1019_);
lean_dec_ref(v_ctx_1005_);
v_tag_1206_ = 1;
struct lean_results_1 _res = {v___y_1190_, v_tag_1206_};
return _res;
}
}
else
{
v___y_1170_ = v___x_1189_;
goto v___jp_1169_;
}
}
else
{
lean_dec(v___y_1058_);
v___y_1170_ = v___x_1187_;
goto v___jp_1169_;
}
v___jp_1060_:
{
lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; lean_object* v___y_1082_; uint8_t v___y_1083_; 
v___x_1067_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__2));
lean_inc(v___y_1066_);
v___x_1068_ = l_Lean_mkIdent(v___y_1066_);
v___x_1069_ = l_Lean_mkIdent(v___y_1064_);
v___x_1070_ = lean_unsigned_to_nat(1u);
v___x_1071_ = lean_mk_empty_array_with_capacity(v___x_1070_);
v___x_1072_ = lean_array_push(v___x_1071_, v___x_1069_);
v___x_1073_ = ((lean_object*)(l_Lean_ParserCompiler_compileParserExpr___redArg___closed__4));
v___x_1074_ = lean_box(2);
v___x_1075_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1074_);
lean_ctor_set(v___x_1075_, 1, v___x_1073_);
lean_ctor_set(v___x_1075_, 2, v___x_1072_);
v___x_1076_ = lean_unsigned_to_nat(2u);
v___x_1077_ = lean_mk_empty_array_with_capacity(v___x_1076_);
v___x_1078_ = lean_array_push(v___x_1077_, v___x_1068_);
v___x_1079_ = lean_array_push(v___x_1078_, v___x_1075_);
v___x_1080_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1074_);
lean_ctor_set(v___x_1080_, 1, v___x_1067_);
lean_ctor_set(v___x_1080_, 2, v___x_1079_);
v___x_1081_ = 0;
lean_inc(v___x_1053_);
{
struct lean_results_1 _res = l_Lean_Attribute_add(v___x_1053_, v___y_1066_, v___x_1080_, v___x_1081_, v___y_1065_, v___y_1062_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
if (v___y_1083_ == 0)
{
lean_dec(v___y_1082_);
v_p_1022_ = v___x_1053_;
v___y_1023_ = v___y_1061_;
v___y_1024_ = v___y_1063_;
v___y_1025_ = v___y_1065_;
v___y_1026_ = v___y_1062_;
goto v___jp_1021_;
}
else
{
uint8_t v_tag_1084_; 
lean_dec(v___x_1053_);
lean_dec(v___y_1019_);
lean_dec_ref(v_ctx_1005_);
v_tag_1084_ = 1;
struct lean_results_1 _res = {v___y_1082_, v_tag_1084_};
return _res;
}
}
v___jp_1085_:
{
lean_object* v___x_1092_; lean_object* v___y_1093_; uint8_t v___y_1094_; 
lean_inc_ref_n(v_ctx_1005_, 2);
v___x_1092_ = l_Lean_ParserCompiler_replaceParserTy___redArg(v_ctx_1005_, v___y_1087_);
lean_dec_ref(v___y_1087_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg(v_ctx_1005_, v_builtin_1006_, v_force_1007_, v___x_1092_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_);
v___y_1093_ = _res.v0;
v___y_1094_ = _res.v1;
}
if (v___y_1094_ == 0)
{
lean_object* v___y_1095_; uint8_t v___y_1096_; 
lean_inc_ref(v___x_1056_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(v___x_1056_, v___f_1018_, v___x_1057_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_);
v___y_1095_ = _res.v0;
v___y_1096_ = _res.v1;
}
if (v___y_1096_ == 0)
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v_env_1105_; lean_object* v___x_1106_; uint8_t v___x_1107_; lean_object* v___y_1108_; uint8_t v___y_1109_; 
v___x_1097_ = lean_box(0);
lean_inc_n(v___x_1053_, 2);
v___x_1098_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1053_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
lean_ctor_set(v___x_1098_, 2, v___y_1095_);
v___x_1099_ = lean_box(0);
v___x_1100_ = 1;
v___x_1101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1053_);
lean_ctor_set(v___x_1101_, 1, v___x_1097_);
v___x_1102_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1102_, 0, v___x_1098_);
lean_ctor_set(v___x_1102_, 1, v___y_1093_);
lean_ctor_set(v___x_1102_, 2, v___x_1099_);
lean_ctor_set(v___x_1102_, 3, v___x_1101_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*4, v___x_1100_);
v___x_1103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1102_);
v___x_1104_ = lean_st_ref_get(v___y_1091_);
v_env_1105_ = lean_ctor_get(v___x_1104_, 0);
lean_inc_ref(v_env_1105_);
lean_dec(v___x_1104_);
v___x_1106_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1105_, v_declName_1046_);
lean_inc(v_declName_1046_);
v___x_1107_ = l_Lean_isMarkedMeta(v_env_1105_, v_declName_1046_, v___x_1106_);
lean_dec(v___x_1106_);
lean_dec_ref(v_env_1105_);
{
struct lean_results_1 _res = l_Lean_addAndCompile(v___x_1103_, v___y_1086_, v___x_1107_, v___y_1090_, v___y_1091_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
lean_object* v___x_1110_; lean_object* v_env_1111_; lean_object* v_nextMacroScope_1112_; lean_object* v_ngen_1113_; lean_object* v_auxDeclNGen_1114_; lean_object* v_traceState_1115_; lean_object* v_recordedDeps_1116_; lean_object* v_messages_1117_; lean_object* v_infoState_1118_; lean_object* v_snapshotTasks_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1155_; 
lean_dec(v___y_1108_);
v___x_1110_ = lean_st_ref_take(v___y_1091_);
v_env_1111_ = lean_ctor_get(v___x_1110_, 0);
v_nextMacroScope_1112_ = lean_ctor_get(v___x_1110_, 1);
v_ngen_1113_ = lean_ctor_get(v___x_1110_, 2);
v_auxDeclNGen_1114_ = lean_ctor_get(v___x_1110_, 3);
v_traceState_1115_ = lean_ctor_get(v___x_1110_, 4);
v_recordedDeps_1116_ = lean_ctor_get(v___x_1110_, 6);
v_messages_1117_ = lean_ctor_get(v___x_1110_, 7);
v_infoState_1118_ = lean_ctor_get(v___x_1110_, 8);
v_snapshotTasks_1119_ = lean_ctor_get(v___x_1110_, 9);
v_isSharedCheck_1155_ = !lean_is_exclusive(v___x_1110_);
if (v_isSharedCheck_1155_ == 0)
{
lean_object* v_unused_1156_; 
v_unused_1156_ = lean_ctor_get(v___x_1110_, 5);
lean_dec(v_unused_1156_);
v___x_1121_ = v___x_1110_;
v_isShared_1122_ = v_isSharedCheck_1155_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_snapshotTasks_1119_);
lean_inc(v_infoState_1118_);
lean_inc(v_messages_1117_);
lean_inc(v_recordedDeps_1116_);
lean_inc(v_traceState_1115_);
lean_inc(v_auxDeclNGen_1114_);
lean_inc(v_ngen_1113_);
lean_inc(v_nextMacroScope_1112_);
lean_inc(v_env_1111_);
lean_dec(v___x_1110_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1155_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1126_; 
lean_inc(v___x_1053_);
lean_inc_ref(v_combinatorAttr_1051_);
v___x_1123_ = l_Lean_ParserCompiler_CombinatorAttribute_setDeclFor(v_combinatorAttr_1051_, v_env_1111_, v_declName_1046_, v___x_1053_);
v___x_1124_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6);
if (v_isShared_1122_ == 0)
{
lean_ctor_set(v___x_1121_, 5, v___x_1124_);
lean_ctor_set(v___x_1121_, 0, v___x_1123_);
v___x_1126_ = v___x_1121_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1154_, 1, v_nextMacroScope_1112_);
lean_ctor_set(v_reuseFailAlloc_1154_, 2, v_ngen_1113_);
lean_ctor_set(v_reuseFailAlloc_1154_, 3, v_auxDeclNGen_1114_);
lean_ctor_set(v_reuseFailAlloc_1154_, 4, v_traceState_1115_);
lean_ctor_set(v_reuseFailAlloc_1154_, 5, v___x_1124_);
lean_ctor_set(v_reuseFailAlloc_1154_, 6, v_recordedDeps_1116_);
lean_ctor_set(v_reuseFailAlloc_1154_, 7, v_messages_1117_);
lean_ctor_set(v_reuseFailAlloc_1154_, 8, v_infoState_1118_);
lean_ctor_set(v_reuseFailAlloc_1154_, 9, v_snapshotTasks_1119_);
v___x_1126_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v_mctx_1129_; lean_object* v_zetaDeltaFVarIds_1130_; lean_object* v_postponed_1131_; lean_object* v_diag_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1152_; 
v___x_1127_ = lean_st_ref_put(v___y_1091_, v___x_1126_);
v___x_1128_ = lean_st_ref_take(v___y_1089_);
v_mctx_1129_ = lean_ctor_get(v___x_1128_, 0);
v_zetaDeltaFVarIds_1130_ = lean_ctor_get(v___x_1128_, 2);
v_postponed_1131_ = lean_ctor_get(v___x_1128_, 3);
v_diag_1132_ = lean_ctor_get(v___x_1128_, 4);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1152_ == 0)
{
lean_object* v_unused_1153_; 
v_unused_1153_ = lean_ctor_get(v___x_1128_, 1);
lean_dec(v_unused_1153_);
v___x_1134_ = v___x_1128_;
v_isShared_1135_ = v_isSharedCheck_1152_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_diag_1132_);
lean_inc(v_postponed_1131_);
lean_inc(v_zetaDeltaFVarIds_1130_);
lean_inc(v_mctx_1129_);
lean_dec(v___x_1128_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1152_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v___x_1136_; lean_object* v___x_1138_; 
v___x_1136_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__11, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__11_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__11);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 1, v___x_1136_);
v___x_1138_ = v___x_1134_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v_mctx_1129_);
lean_ctor_set(v_reuseFailAlloc_1151_, 1, v___x_1136_);
lean_ctor_set(v_reuseFailAlloc_1151_, 2, v_zetaDeltaFVarIds_1130_);
lean_ctor_set(v_reuseFailAlloc_1151_, 3, v_postponed_1131_);
lean_ctor_set(v_reuseFailAlloc_1151_, 4, v_diag_1132_);
v___x_1138_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
lean_object* v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = lean_st_ref_put(v___y_1089_, v___x_1138_);
v___x_1140_ = l_Lean_Expr_isConst(v___x_1056_);
lean_dec_ref(v___x_1056_);
if (v___x_1140_ == 0)
{
lean_dec(v___y_1054_);
v_p_1022_ = v___x_1053_;
v___y_1023_ = v___y_1088_;
v___y_1024_ = v___y_1089_;
v___y_1025_ = v___y_1090_;
v___y_1026_ = v___y_1091_;
goto v___jp_1021_;
}
else
{
lean_object* v___x_1141_; lean_object* v___y_1142_; uint8_t v___y_1143_; 
v___x_1141_ = l_Lean_ConstantInfo_value_x21(v___y_1054_, v___x_1057_);
lean_dec(v___y_1054_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_parserNodeKind_x3f(v___x_1141_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
if (v___y_1143_ == 0)
{
if (lean_obj_tag(v___y_1142_) == 1)
{
if (v_builtin_1006_ == 0)
{
lean_object* v_defn_1144_; lean_object* v_val_1145_; lean_object* v_name_1146_; 
v_defn_1144_ = lean_ctor_get(v_categoryAttr_1050_, 0);
v_val_1145_ = lean_ctor_get(v___y_1142_, 0);
lean_inc(v_val_1145_);
lean_dec_ref_known(v___y_1142_, 1);
v_name_1146_ = lean_ctor_get(v_defn_1144_, 1);
lean_inc(v_name_1146_);
v___y_1061_ = v___y_1088_;
v___y_1062_ = v___y_1091_;
v___y_1063_ = v___y_1089_;
v___y_1064_ = v_val_1145_;
v___y_1065_ = v___y_1090_;
v___y_1066_ = v_name_1146_;
goto v___jp_1060_;
}
else
{
lean_object* v_defn_1147_; lean_object* v_val_1148_; lean_object* v_builtinName_1149_; 
v_defn_1147_ = lean_ctor_get(v_categoryAttr_1050_, 0);
v_val_1148_ = lean_ctor_get(v___y_1142_, 0);
lean_inc(v_val_1148_);
lean_dec_ref_known(v___y_1142_, 1);
v_builtinName_1149_ = lean_ctor_get(v_defn_1147_, 0);
lean_inc(v_builtinName_1149_);
v___y_1061_ = v___y_1088_;
v___y_1062_ = v___y_1091_;
v___y_1063_ = v___y_1089_;
v___y_1064_ = v_val_1148_;
v___y_1065_ = v___y_1090_;
v___y_1066_ = v_builtinName_1149_;
goto v___jp_1060_;
}
}
else
{
lean_dec(v___y_1142_);
v_p_1022_ = v___x_1053_;
v___y_1023_ = v___y_1088_;
v___y_1024_ = v___y_1089_;
v___y_1025_ = v___y_1090_;
v___y_1026_ = v___y_1091_;
goto v___jp_1021_;
}
}
else
{
uint8_t v_tag_1150_; 
lean_dec(v___x_1053_);
lean_dec(v___y_1019_);
lean_dec_ref(v_ctx_1005_);
v_tag_1150_ = 1;
struct lean_results_1 _res = {v___y_1142_, v_tag_1150_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1157_; 
lean_dec_ref(v___x_1056_);
lean_dec(v___y_1054_);
lean_dec(v___x_1053_);
lean_dec(v_declName_1046_);
lean_dec(v___y_1019_);
lean_dec_ref(v_ctx_1005_);
v_tag_1157_ = 1;
struct lean_results_1 _res = {v___y_1108_, v_tag_1157_};
return _res;
}
}
else
{
lean_dec(v___y_1093_);
lean_dec_ref(v___x_1056_);
lean_dec(v___y_1054_);
lean_dec(v___x_1053_);
lean_dec(v_declName_1046_);
lean_dec(v___y_1019_);
lean_dec_ref(v_ctx_1005_);
struct lean_results_1 _res = {v___y_1095_, v___y_1096_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1056_);
lean_dec(v___y_1054_);
lean_dec(v___x_1053_);
lean_dec(v_declName_1046_);
lean_dec(v___y_1019_);
lean_dec_ref(v___f_1018_);
lean_dec_ref(v_ctx_1005_);
struct lean_results_1 _res = {v___y_1093_, v___y_1094_};
return _res;
}
}
v___jp_1158_:
{
if (v_force_1007_ == 0)
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___y_1166_; uint8_t v___y_1167_; 
v___x_1161_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__13, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__13_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__13);
lean_inc(v_declName_1046_);
v___x_1162_ = l_Lean_MessageData_ofName(v_declName_1046_);
v___x_1163_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1161_);
lean_ctor_set(v___x_1163_, 1, v___x_1162_);
v___x_1164_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__15, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__15_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__15);
v___x_1165_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1165_, 0, v___x_1163_);
lean_ctor_set(v___x_1165_, 1, v___x_1164_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(v___x_1165_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v___y_1166_ = _res.v0;
v___y_1167_ = _res.v1;
}
if (v___y_1167_ == 0)
{
lean_dec(v___y_1166_);
v___y_1086_ = v___y_1159_;
v___y_1087_ = v___y_1160_;
v___y_1088_ = v_a_1009_;
v___y_1089_ = v_a_1010_;
v___y_1090_ = v_a_1011_;
v___y_1091_ = v_a_1012_;
goto v___jp_1085_;
}
else
{
uint8_t v_tag_1168_; 
lean_dec_ref(v___y_1160_);
lean_dec_ref(v___x_1056_);
lean_dec(v___y_1054_);
lean_dec(v___x_1053_);
lean_dec(v_declName_1046_);
lean_dec(v___y_1019_);
lean_dec_ref(v___f_1018_);
lean_dec_ref(v_ctx_1005_);
v_tag_1168_ = 1;
struct lean_results_1 _res = {v___y_1166_, v_tag_1168_};
return _res;
}
}
else
{
v___y_1086_ = v___y_1159_;
v___y_1087_ = v___y_1160_;
v___y_1088_ = v_a_1009_;
v___y_1089_ = v_a_1010_;
v___y_1090_ = v_a_1011_;
v___y_1091_ = v_a_1012_;
goto v___jp_1085_;
}
}
v___jp_1169_:
{
lean_object* v___x_1171_; 
lean_inc(v___y_1054_);
v___x_1171_ = l_Lean_ConstantInfo_value_x3f(v___y_1054_, v___x_1057_);
if (lean_obj_tag(v___x_1171_) == 1)
{
lean_object* v_val_1172_; uint8_t v___x_1173_; lean_object* v___x_1174_; 
v_val_1172_ = lean_ctor_get(v___x_1171_, 0);
lean_inc(v_val_1172_);
lean_dec_ref_known(v___x_1171_, 1);
v___x_1173_ = 1;
v___x_1174_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1048_, v_declName_1046_);
lean_dec_ref(v_env_1048_);
if (!lean_is_scalar(v___x_1174_))
{
lean_dec_ref_known(v___x_1174_, 1);
v___y_1159_ = v___x_1173_;
v___y_1160_ = v_val_1172_;
goto v___jp_1158_;
}
else
{
if (v___y_1170_ == 0)
{
v___y_1159_ = v___x_1173_;
v___y_1160_ = v_val_1172_;
goto v___jp_1158_;
}
else
{
v___y_1086_ = v___x_1173_;
v___y_1087_ = v_val_1172_;
v___y_1088_ = v_a_1009_;
v___y_1089_ = v_a_1010_;
v___y_1090_ = v_a_1011_;
v___y_1091_ = v_a_1012_;
goto v___jp_1085_;
}
}
}
else
{
lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
lean_inc(v_varName_1049_);
lean_dec(v___x_1171_);
lean_dec_ref(v___x_1056_);
lean_dec(v___y_1054_);
lean_dec(v___x_1053_);
lean_dec_ref(v_env_1048_);
lean_dec(v_declName_1046_);
lean_dec_ref(v___f_1018_);
lean_dec_ref(v_ctx_1005_);
v___x_1175_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__17);
v___x_1176_ = l_Lean_MessageData_ofName(v_varName_1049_);
v___x_1177_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1175_);
lean_ctor_set(v___x_1177_, 1, v___x_1176_);
v___x_1178_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__19, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__19_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__19);
v___x_1179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1177_);
lean_ctor_set(v___x_1179_, 1, v___x_1178_);
v___x_1180_ = l_Lean_MessageData_ofExpr(v___y_1019_);
v___x_1181_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1179_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v___x_1182_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3);
v___x_1183_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1181_);
lean_ctor_set(v___x_1183_, 1, v___x_1182_);
return l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(v___x_1183_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
}
}
}
else
{
lean_dec_ref(v___x_1056_);
lean_dec(v___y_1054_);
lean_dec(v___x_1053_);
lean_dec_ref(v_env_1048_);
lean_dec(v_declName_1046_);
lean_dec(v___y_1019_);
lean_dec_ref(v___f_1018_);
lean_dec_ref(v_ctx_1005_);
struct lean_results_1 _res = {v___y_1058_, v___y_1059_};
return _res;
}
}
else
{
uint8_t v_tag_1207_; 
lean_dec(v___x_1053_);
lean_dec_ref(v_env_1048_);
lean_dec(v_declName_1046_);
lean_dec(v___y_1019_);
lean_dec_ref(v___f_1018_);
lean_dec_ref(v_ctx_1005_);
v_tag_1207_ = 1;
struct lean_results_1 _res = {v___y_1054_, v_tag_1207_};
return _res;
}
}
}
else
{
lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; 
lean_dec_ref(v___x_1045_);
lean_dec_ref(v___f_1018_);
lean_dec_ref(v_ctx_1005_);
v___x_1209_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__25, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__25_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__25);
v___x_1210_ = l_Lean_MessageData_ofExpr(v___y_1019_);
v___x_1211_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1209_);
lean_ctor_set(v___x_1211_, 1, v___x_1210_);
v___x_1212_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3);
v___x_1213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1211_);
lean_ctor_set(v___x_1213_, 1, v___x_1212_);
return l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(v___x_1213_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
}
}
}
v___jp_1021_:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___f_1031_; lean_object* v___x_1032_; 
v___x_1027_ = lean_box(0);
v___x_1028_ = l_Lean_mkConst(v_p_1022_, v___x_1027_);
v___x_1029_ = lean_box(v_builtin_1006_);
v___x_1030_ = lean_box(v_force_1007_);
lean_inc_ref(v___x_1028_);
v___f_1031_ = lean_alloc_closure((void*)(l_Lean_ParserCompiler_compileParserExpr___redArg___lam__2___boxed), 12, 5);
lean_closure_set(v___f_1031_, 0, v_ctx_1005_);
lean_closure_set(v___f_1031_, 1, v___x_1029_);
lean_closure_set(v___f_1031_, 2, v___x_1030_);
lean_closure_set(v___f_1031_, 3, v___x_1028_);
lean_closure_set(v___f_1031_, 4, v___y_1019_);
v___x_1032_ = lean_infer_type(v___x_1028_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_);
if (lean_ptr_tag(v___x_1032_) == 0)
{
lean_object* v_a_1033_; uint8_t v___x_1034_; 
v_a_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_a_1033_);
lean_dec_ref_known(v___x_1032_, 1);
v___x_1034_ = 0;
return l_Lean_Meta_forallTelescope___at___00Lean_ParserCompiler_parserNodeKind_x3f_spec__3___redArg(v_a_1033_, v___f_1031_, v___x_1034_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_);
}
else
{
lean_dec_ref(v___f_1031_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1032_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1032_);
lean_dec_ref(v___x_1032_);
return _res;
}
}
}
else
{
lean_dec_ref(v___f_1018_);
lean_dec_ref(v___f_1017_);
lean_dec_ref(v_ctx_1005_);
struct lean_results_1 _res = {v___y_1019_, v___y_1020_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr___redArg___lam__1(lean_object* v_ctx_1216_, uint8_t v_builtin_1217_, uint8_t v_force_1218_, lean_object* v_x_1219_, lean_object* v_b_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
return l_Lean_ParserCompiler_compileParserExpr___redArg(v_ctx_1216_, v_builtin_1217_, v_force_1218_, v_b_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg___boxed(lean_object* v_upperBound_1228_, lean_object* v_params_1229_, lean_object* v___y_1230_, lean_object* v_ctx_1231_, lean_object* v_builtin_1232_, lean_object* v_force_1233_, lean_object* v_a_1234_, lean_object* v_b_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
uint8_t v_builtin_boxed_1241_; uint8_t v_force_boxed_1242_; lean_object* v_res_1243_; 
v_builtin_boxed_1241_ = lean_unbox(v_builtin_1232_);
v_force_boxed_1242_ = lean_unbox(v_force_1233_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg(v_upperBound_1228_, v_params_1229_, v___y_1230_, v_ctx_1231_, v_builtin_boxed_1241_, v_force_boxed_1242_, v_a_1234_, v_b_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
v_res_1243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1243_, 0, _res.v0);
}
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec_ref(v___y_1230_);
lean_dec_ref(v_params_1229_);
lean_dec(v_upperBound_1228_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___redArg___boxed(lean_object* v_ctx_1244_, lean_object* v_builtin_1245_, lean_object* v_force_1246_, lean_object* v_e_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_){
_start:
{
uint8_t v_builtin_boxed_1253_; uint8_t v_force_boxed_1254_; lean_object* v_res_1255_; 
v_builtin_boxed_1253_ = lean_unbox(v_builtin_1245_);
v_force_boxed_1254_ = lean_unbox(v_force_1246_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg(v_ctx_1244_, v_builtin_boxed_1253_, v_force_boxed_1254_, v_e_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_);
v_res_1255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1255_, 0, _res.v0);
}
lean_dec(v_a_1251_);
lean_dec_ref(v_a_1250_);
lean_dec(v_a_1249_);
lean_dec_ref(v_a_1248_);
return v_res_1255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileParserExpr(lean_object* v_00_u03b1_1256_, lean_object* v_ctx_1257_, uint8_t v_builtin_1258_, uint8_t v_force_1259_, lean_object* v_e_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_){
_start:
{
return l_Lean_ParserCompiler_compileParserExpr___redArg(v_ctx_1257_, v_builtin_1258_, v_force_1259_, v_e_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileParserExpr___boxed(lean_object* v_00_u03b1_1268_, lean_object* v_ctx_1269_, lean_object* v_builtin_1270_, lean_object* v_force_1271_, lean_object* v_e_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_){
_start:
{
uint8_t v_builtin_boxed_1278_; uint8_t v_force_boxed_1279_; lean_object* v_res_1280_; 
v_builtin_boxed_1278_ = lean_unbox(v_builtin_1270_);
v_force_boxed_1279_ = lean_unbox(v_force_1271_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr(v_00_u03b1_1268_, v_ctx_1269_, v_builtin_boxed_1278_, v_force_boxed_1279_, v_e_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_);
v_res_1280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1280_, 0, _res.v0);
}
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
return v_res_1280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0(lean_object* v_00_u03b1_1281_, lean_object* v_ctx_1282_, lean_object* v_as_1283_, size_t v_i_1284_, size_t v_stop_1285_, lean_object* v_b_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___redArg(v_ctx_1282_, v_as_1283_, v_i_1284_, v_stop_1285_, v_b_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0___boxed(lean_object* v_00_u03b1_1294_, lean_object* v_ctx_1295_, lean_object* v_as_1296_, lean_object* v_i_1297_, lean_object* v_stop_1298_, lean_object* v_b_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
size_t v_i_boxed_1305_; size_t v_stop_boxed_1306_; lean_object* v_res_1307_; 
v_i_boxed_1305_ = lean_unbox_usize(v_i_1297_);
lean_dec(v_i_1297_);
v_stop_boxed_1306_ = lean_unbox_usize(v_stop_1298_);
lean_dec(v_stop_1298_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_ParserCompiler_compileParserExpr_spec__0(v_00_u03b1_1294_, v_ctx_1295_, v_as_1296_, v_i_boxed_1305_, v_stop_boxed_1306_, v_b_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
v_res_1307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1307_, 0, _res.v0);
}
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec_ref(v_as_1296_);
return v_res_1307_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1(lean_object* v_upperBound_1308_, lean_object* v_params_1309_, lean_object* v___y_1310_, lean_object* v_00_u03b1_1311_, lean_object* v_ctx_1312_, uint8_t v_builtin_1313_, uint8_t v_force_1314_, lean_object* v_inst_1315_, lean_object* v_R_1316_, lean_object* v_a_1317_, lean_object* v_b_1318_, lean_object* v_c_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___redArg(v_upperBound_1308_, v_params_1309_, v___y_1310_, v_ctx_1312_, v_builtin_1313_, v_force_1314_, v_a_1317_, v_b_1318_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_1327_ = _args[0];
lean_object* v_params_1328_ = _args[1];
lean_object* v___y_1329_ = _args[2];
lean_object* v_00_u03b1_1330_ = _args[3];
lean_object* v_ctx_1331_ = _args[4];
lean_object* v_builtin_1332_ = _args[5];
lean_object* v_force_1333_ = _args[6];
lean_object* v_inst_1334_ = _args[7];
lean_object* v_R_1335_ = _args[8];
lean_object* v_a_1336_ = _args[9];
lean_object* v_b_1337_ = _args[10];
lean_object* v_c_1338_ = _args[11];
lean_object* v___y_1339_ = _args[12];
lean_object* v___y_1340_ = _args[13];
lean_object* v___y_1341_ = _args[14];
lean_object* v___y_1342_ = _args[15];
lean_object* v___y_1343_ = _args[16];
_start:
{
uint8_t v_builtin_boxed_1344_; uint8_t v_force_boxed_1345_; lean_object* v_res_1346_; 
v_builtin_boxed_1344_ = lean_unbox(v_builtin_1332_);
v_force_boxed_1345_ = lean_unbox(v_force_1333_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_ParserCompiler_compileParserExpr_spec__1(v_upperBound_1327_, v_params_1328_, v___y_1329_, v_00_u03b1_1330_, v_ctx_1331_, v_builtin_boxed_1344_, v_force_boxed_1345_, v_inst_1334_, v_R_1335_, v_a_1336_, v_b_1337_, v_c_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
v_res_1346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1346_, 0, _res.v0);
}
lean_dec(v___y_1342_);
lean_dec_ref(v___y_1341_);
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
lean_dec_ref(v___y_1329_);
lean_dec_ref(v_params_1328_);
lean_dec(v_upperBound_1327_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4_spec__5(lean_object* v_00_u03b2_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4___redArg(){
_start:
{
lean_object* v___x_1350_; 
v___x_1350_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4___redArg___boxed(lean_object* v___dummy_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4___redArg();
return v_res_1352_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ParserCompiler_compileParserExpr_spec__4(lean_object* v_00_u03b2_1353_){
_start:
{
lean_object* v___x_1354_; 
v___x_1354_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7);
return v___x_1354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6(lean_object* v_00_u03b1_1355_, lean_object* v_msg_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
return l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___redArg(v_msg_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6___boxed(lean_object* v_00_u03b1_1364_, lean_object* v_msg_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_){
_start:
{
lean_object* v_res_1371_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ParserCompiler_compileParserExpr_spec__6(v_00_u03b1_1364_, v_msg_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_);
v_res_1371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1371_, 0, _res.v0);
}
lean_dec(v___y_1369_);
lean_dec_ref(v___y_1368_);
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
return v_res_1371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3(lean_object* v_00_u03b1_1372_, lean_object* v_constName_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___redArg(v_constName_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3___boxed(lean_object* v_00_u03b1_1381_, lean_object* v_constName_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
lean_object* v_res_1388_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3(v_00_u03b1_1381_, v_constName_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_);
v_res_1388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1388_, 0, _res.v0);
}
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
return v_res_1388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5(lean_object* v_00_u03b1_1389_, lean_object* v_ref_1390_, lean_object* v_constName_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg(v_ref_1390_, v_constName_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1399_, lean_object* v_ref_1400_, lean_object* v_constName_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_){
_start:
{
lean_object* v_res_1407_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5(v_00_u03b1_1399_, v_ref_1400_, v_constName_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
v_res_1407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1407_, 0, _res.v0);
}
lean_dec(v___y_1405_);
lean_dec_ref(v___y_1404_);
lean_dec(v___y_1403_);
lean_dec_ref(v___y_1402_);
lean_dec(v_ref_1400_);
return v_res_1407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10(lean_object* v_00_u03b1_1408_, lean_object* v_ref_1409_, lean_object* v_msg_1410_, lean_object* v_declHint_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___redArg(v_ref_1409_, v_msg_1410_, v_declHint_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10___boxed(lean_object* v_00_u03b1_1419_, lean_object* v_ref_1420_, lean_object* v_msg_1421_, lean_object* v_declHint_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_){
_start:
{
lean_object* v_res_1428_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10(v_00_u03b1_1419_, v_ref_1420_, v_msg_1421_, v_declHint_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
v_res_1428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1428_, 0, _res.v0);
}
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec(v_ref_1420_);
return v_res_1428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12(lean_object* v_msg_1429_, lean_object* v_declHint_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg(v_msg_1429_, v_declHint_1430_, v___y_1434_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___boxed(lean_object* v_msg_1438_, lean_object* v_declHint_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
lean_object* v_res_1445_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12(v_msg_1438_, v_declHint_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v_res_1445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1445_, 0, _res.v0);
}
lean_dec(v___y_1443_);
lean_dec_ref(v___y_1442_);
lean_dec(v___y_1441_);
lean_dec_ref(v___y_1440_);
return v_res_1445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12(lean_object* v_00_u03b1_1446_, lean_object* v_ref_1447_, lean_object* v_msg_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___redArg(v_ref_1447_, v_msg_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12___boxed(lean_object* v_00_u03b1_1456_, lean_object* v_ref_1457_, lean_object* v_msg_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__12(v_00_u03b1_1456_, v_ref_1457_, v_msg_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
lean_dec(v_ref_1457_);
return v_res_1464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileEmbeddedParsers___redArg(lean_object* v_ctx_1465_, uint8_t v_builtin_1466_, lean_object* v_x_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_){
_start:
{
lean_object* v_p_1474_; lean_object* v_psep_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; 
switch(lean_ptr_tag(v_x_1467_))
{
case 1:
{
lean_object* v_p_1484_; 
v_p_1484_ = lean_ctor_get(v_x_1467_, 1);
lean_inc_ref(v_p_1484_);
lean_dec_ref_known(v_x_1467_, 2);
v_x_1467_ = v_p_1484_;
goto _start;
}
case 2:
{
lean_object* v_p_u2081_1487_; lean_object* v_p_u2082_1488_; lean_object* v___y_1489_; uint8_t v___y_1490_; 
v_p_u2081_1487_ = lean_ctor_get(v_x_1467_, 1);
lean_inc_ref(v_p_u2081_1487_);
v_p_u2082_1488_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_p_u2082_1488_);
lean_dec_ref_known(v_x_1467_, 3);
lean_inc_ref(v_ctx_1465_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileEmbeddedParsers___redArg(v_ctx_1465_, v_builtin_1466_, v_p_u2081_1487_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_);
v___y_1489_ = _res.v0;
v___y_1490_ = _res.v1;
}
if (v___y_1490_ == 0)
{
lean_dec(v___y_1489_);
v_x_1467_ = v_p_u2082_1488_;
goto _start;
}
else
{
lean_dec_ref(v_p_u2082_1488_);
lean_dec_ref(v_ctx_1465_);
struct lean_results_1 _res = {v___y_1489_, v___y_1490_};
return _res;
}
}
case 3:
{
lean_object* v_p_1493_; 
v_p_1493_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_p_1493_);
lean_dec_ref_known(v_x_1467_, 3);
v_x_1467_ = v_p_1493_;
goto _start;
}
case 4:
{
lean_object* v_p_1496_; 
v_p_1496_ = lean_ctor_get(v_x_1467_, 3);
lean_inc_ref(v_p_1496_);
lean_dec_ref_known(v_x_1467_, 4);
v_x_1467_ = v_p_1496_;
goto _start;
}
case 8:
{
lean_object* v_declName_1499_; uint8_t v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___y_1504_; uint8_t v___y_1505_; 
v_declName_1499_ = lean_ctor_get(v_x_1467_, 0);
lean_inc(v_declName_1499_);
lean_dec_ref_known(v_x_1467_, 1);
v___x_1500_ = 0;
v___x_1501_ = lean_box(0);
v___x_1502_ = l_Lean_mkConst(v_declName_1499_, v___x_1501_);
v___x_1503_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg(v_ctx_1465_, v_builtin_1466_, v___x_1500_, v___x_1502_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
if (v___y_1505_ == 0)
{
uint8_t v_tag_1506_; 
lean_dec(v___y_1504_);
v_tag_1506_ = 0;
struct lean_results_1 _res = {v___x_1503_, v_tag_1506_};
return _res;
}
else
{
uint8_t v_tag_1507_; 
v_tag_1507_ = 1;
struct lean_results_1 _res = {v___y_1504_, v_tag_1507_};
return _res;
}
}
case 9:
{
lean_object* v_p_1508_; 
v_p_1508_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_p_1508_);
lean_dec_ref_known(v_x_1467_, 3);
v_x_1467_ = v_p_1508_;
goto _start;
}
case 10:
{
lean_object* v_p_1511_; lean_object* v_psep_1512_; 
v_p_1511_ = lean_ctor_get(v_x_1467_, 0);
lean_inc_ref(v_p_1511_);
v_psep_1512_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_psep_1512_);
lean_dec_ref_known(v_x_1467_, 3);
v_p_1474_ = v_p_1511_;
v_psep_1475_ = v_psep_1512_;
v___y_1476_ = v_a_1468_;
v___y_1477_ = v_a_1469_;
v___y_1478_ = v_a_1470_;
v___y_1479_ = v_a_1471_;
goto v___jp_1473_;
}
case 11:
{
lean_object* v_p_1513_; lean_object* v_psep_1514_; 
v_p_1513_ = lean_ctor_get(v_x_1467_, 0);
lean_inc_ref(v_p_1513_);
v_psep_1514_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_psep_1514_);
lean_dec_ref_known(v_x_1467_, 3);
v_p_1474_ = v_p_1513_;
v_psep_1475_ = v_psep_1514_;
v___y_1476_ = v_a_1468_;
v___y_1477_ = v_a_1469_;
v___y_1478_ = v_a_1470_;
v___y_1479_ = v_a_1471_;
goto v___jp_1473_;
}
default: 
{
lean_object* v___x_1515_; uint8_t v_tag_1516_; 
lean_dec_ref(v_x_1467_);
lean_dec_ref(v_ctx_1465_);
v___x_1515_ = lean_box(0);
v_tag_1516_ = 0;
struct lean_results_1 _res = {v___x_1515_, v_tag_1516_};
return _res;
}
}
v___jp_1473_:
{
lean_object* v___y_1480_; uint8_t v___y_1481_; 
lean_inc_ref(v_ctx_1465_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileEmbeddedParsers___redArg(v_ctx_1465_, v_builtin_1466_, v_p_1474_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
if (v___y_1481_ == 0)
{
lean_dec(v___y_1480_);
v_x_1467_ = v_psep_1475_;
v_a_1468_ = v___y_1476_;
v_a_1469_ = v___y_1477_;
v_a_1470_ = v___y_1478_;
v_a_1471_ = v___y_1479_;
goto _start;
}
else
{
lean_dec_ref(v_psep_1475_);
lean_dec_ref(v_ctx_1465_);
struct lean_results_1 _res = {v___y_1480_, v___y_1481_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileEmbeddedParsers___redArg___boxed(lean_object* v_ctx_1517_, lean_object* v_builtin_1518_, lean_object* v_x_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_){
_start:
{
uint8_t v_builtin_boxed_1525_; lean_object* v_res_1526_; 
v_builtin_boxed_1525_ = lean_unbox(v_builtin_1518_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileEmbeddedParsers___redArg(v_ctx_1517_, v_builtin_boxed_1525_, v_x_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_);
v_res_1526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1526_, 0, _res.v0);
}
lean_dec(v_a_1523_);
lean_dec_ref(v_a_1522_);
lean_dec(v_a_1521_);
lean_dec_ref(v_a_1520_);
return v_res_1526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_compileEmbeddedParsers(lean_object* v_00_u03b1_1527_, lean_object* v_ctx_1528_, uint8_t v_builtin_1529_, lean_object* v_x_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_){
_start:
{
return l_Lean_ParserCompiler_compileEmbeddedParsers___redArg(v_ctx_1528_, v_builtin_1529_, v_x_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_compileEmbeddedParsers___boxed(lean_object* v_00_u03b1_1538_, lean_object* v_ctx_1539_, lean_object* v_builtin_1540_, lean_object* v_x_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_){
_start:
{
uint8_t v_builtin_boxed_1547_; lean_object* v_res_1548_; 
v_builtin_boxed_1547_ = lean_unbox(v_builtin_1540_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileEmbeddedParsers(v_00_u03b1_1538_, v_ctx_1539_, v_builtin_boxed_1547_, v_x_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v_a_1545_);
lean_dec_ref(v_a_1544_);
lean_dec(v_a_1543_);
lean_dec_ref(v_a_1542_);
return v_res_1548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4_spec__8(lean_object* v_msgData_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_){
_start:
{
lean_object* v___x_1553_; lean_object* v_toCold_1554_; lean_object* v_env_1555_; lean_object* v_options_1556_; uint8_t v___x_1557_; lean_object* v_env_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; uint8_t v_tag_1565_; 
v___x_1553_ = lean_st_ref_get(v___y_1551_);
v_toCold_1554_ = lean_ctor_get(v___y_1550_, 0);
v_env_1555_ = lean_ctor_get(v___x_1553_, 0);
lean_inc_ref(v_env_1555_);
lean_dec(v___x_1553_);
v_options_1556_ = lean_ctor_get(v_toCold_1554_, 2);
v___x_1557_ = 0;
v_env_1558_ = l_Lean_Environment_setRecordingDeps(v_env_1555_, v___x_1557_);
v___x_1559_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1);
v___x_1560_ = lean_unsigned_to_nat(32u);
v___x_1561_ = lean_mk_empty_array_with_capacity(v___x_1560_);
lean_dec_ref(v___x_1561_);
v___x_1562_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4);
lean_inc_ref(v_options_1556_);
v___x_1563_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1563_, 0, v_env_1558_);
lean_ctor_set(v___x_1563_, 1, v___x_1559_);
lean_ctor_set(v___x_1563_, 2, v___x_1562_);
lean_ctor_set(v___x_1563_, 3, v_options_1556_);
v___x_1564_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
lean_ctor_set(v___x_1564_, 1, v_msgData_1549_);
v_tag_1565_ = 0;
struct lean_results_1 _res = {v___x_1564_, v_tag_1565_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4_spec__8___boxed(lean_object* v_msgData_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v_res_1570_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4_spec__8(v_msgData_1566_, v___y_1567_, v___y_1568_);
v_res_1570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1570_, 0, _res.v0);
}
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
return v_res_1570_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg(lean_object* v_msg_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
lean_object* v_ref_1575_; lean_object* v___y_1576_; uint8_t v___y_1577_; lean_object* v___x_1578_; uint8_t v_tag_1579_; 
v_ref_1575_ = lean_ctor_get(v___y_1572_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4_spec__8(v_msg_1571_, v___y_1572_, v___y_1573_);
v___y_1576_ = _res.v0;
v___y_1577_ = _res.v1;
}
lean_inc(v_ref_1575_);
v___x_1578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1578_, 0, v_ref_1575_);
lean_ctor_set(v___x_1578_, 1, v___y_1576_);
v_tag_1579_ = 1;
struct lean_results_1 _res = {v___x_1578_, v_tag_1579_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_msg_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_){
_start:
{
lean_object* v_res_1584_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg(v_msg_1580_, v___y_1581_, v___y_1582_);
v_res_1584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1584_, 0, _res.v0);
}
lean_dec(v___y_1582_);
lean_dec_ref(v___y_1581_);
return v_res_1584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___redArg(lean_object* v_x_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
if (lean_ptr_tag(v_x_1585_) == 0)
{
lean_object* v_a_1589_; lean_object* v___x_1590_; 
v_a_1589_ = lean_ctor_get(v_x_1585_, 0);
lean_inc(v_a_1589_);
lean_dec_ref_known(v_x_1585_, 1);
v___x_1590_ = l_Lean_stringToMessageData(v_a_1589_);
return l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg(v___x_1590_, v___y_1586_, v___y_1587_);
}
else
{
lean_object* v_a_1593_; uint8_t v_tag_1594_; 
v_a_1593_ = lean_ctor_get(v_x_1585_, 0);
lean_inc(v_a_1593_);
lean_dec_ref_known(v_x_1585_, 1);
v_tag_1594_ = 0;
struct lean_results_1 _res = {v_a_1593_, v_tag_1594_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___redArg___boxed(lean_object* v_x_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_){
_start:
{
lean_object* v_res_1599_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___redArg(v_x_1595_, v___y_1596_, v___y_1597_);
v_res_1599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1599_, 0, _res.v0);
}
lean_dec(v___y_1597_);
lean_dec_ref(v___y_1596_);
return v_res_1599_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1600_ = lean_box(0);
v___x_1601_ = l_Lean_Elab_abortCommandExceptionId;
v___x_1602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
lean_ctor_set(v___x_1602_, 1, v___x_1600_);
return v___x_1602_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg(){
_start:
{
lean_object* v___x_1604_; uint8_t v_tag_1605_; 
v___x_1604_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg___closed__0);
v_tag_1605_ = 1;
struct lean_results_1 _res = {v___x_1604_, v_tag_1605_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg___boxed(lean_object* v___y_1606_){
_start:
{
lean_object* v_res_1607_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg();
v_res_1607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1607_, 0, _res.v0);
}
return v_res_1607_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__6(lean_object* v_opts_1608_, lean_object* v_opt_1609_){
_start:
{
lean_object* v_name_1610_; lean_object* v_defValue_1611_; lean_object* v_map_1612_; lean_object* v___x_1613_; 
v_name_1610_ = lean_ctor_get(v_opt_1609_, 0);
v_defValue_1611_ = lean_ctor_get(v_opt_1609_, 1);
v_map_1612_ = lean_ctor_get(v_opts_1608_, 0);
v___x_1613_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1612_, v_name_1610_);
if (!lean_is_scalar(v___x_1613_))
{
lean_object* v_val_1615_; 
v_val_1615_ = lean_ctor_get(v___x_1613_, 0);
lean_inc(v_val_1615_);
lean_dec_ref_known(v___x_1613_, 1);
if (lean_obj_tag(v_val_1615_) == 1)
{
uint8_t v_v_1616_; 
v_v_1616_ = lean_ctor_get_uint8(v_val_1615_, 0);
lean_dec_ref_known(v_val_1615_, 0);
return v_v_1616_;
}
else
{
uint8_t v___x_1617_; 
lean_dec(v_val_1615_);
v___x_1617_ = lean_unbox(v_defValue_1611_);
return v___x_1617_;
}
}
else
{
uint8_t v___x_1614_; 
v___x_1614_ = lean_unbox(v_defValue_1611_);
return v___x_1614_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__6___boxed(lean_object* v_opts_1618_, lean_object* v_opt_1619_){
_start:
{
uint8_t v_res_1620_; lean_object* v_r_1621_; 
v_res_1620_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__6(v_opts_1618_, v_opt_1619_);
lean_dec_ref(v_opt_1619_);
lean_dec_ref(v_opts_1618_);
v_r_1621_ = lean_box(v_res_1620_);
return v_r_1621_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1623_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__0));
v___x_1624_ = l_Lean_stringToMessageData(v___x_1623_);
return v___x_1624_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___x_1626_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__2));
v___x_1627_ = l_Lean_stringToMessageData(v___x_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg(lean_object* v_constName_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; uint8_t v___x_1634_; 
v___x_1632_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1629_);
v___x_1633_ = l_Lean_meta_restrict;
v___x_1634_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__6(v___x_1632_, v___x_1633_);
lean_dec_ref(v___x_1632_);
if (v___x_1634_ == 0)
{
lean_dec(v_constName_1628_);
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg();
}
else
{
lean_object* v___x_1637_; uint8_t v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___y_1643_; uint8_t v___y_1644_; uint8_t v_tag_1645_; 
v___x_1637_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__1);
v___x_1638_ = 0;
v___x_1639_ = l_Lean_MessageData_ofConstName(v_constName_1628_, v___x_1638_);
v___x_1640_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1637_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
v___x_1641_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___closed__3);
v___x_1642_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1640_);
lean_ctor_set(v___x_1642_, 1, v___x_1641_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg(v___x_1642_, v___y_1629_, v___y_1630_);
v___y_1643_ = _res.v0;
v___y_1644_ = _res.v1;
}
v_tag_1645_ = 1;
struct lean_results_1 _res = {v___y_1643_, v_tag_1645_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg___boxed(lean_object* v_constName_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_){
_start:
{
lean_object* v_res_1650_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg(v_constName_1646_, v___y_1647_, v___y_1648_);
v_res_1650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1650_, 0, _res.v0);
}
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
return v_res_1650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___redArg(lean_object* v_typeName_1651_, lean_object* v_constName_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_){
_start:
{
lean_object* v___x_1656_; lean_object* v_env_1657_; uint8_t v___x_1658_; 
v___x_1656_ = lean_st_ref_get(v___y_1654_);
v_env_1657_ = lean_ctor_get(v___x_1656_, 0);
lean_inc_ref(v_env_1657_);
lean_dec(v___x_1656_);
v___x_1658_ = lean_has_compile_error(v_env_1657_, v_constName_1652_);
lean_dec_ref(v_env_1657_);
if (v___x_1658_ == 0)
{
lean_object* v___x_1659_; lean_object* v_env_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1659_ = lean_st_ref_get(v___y_1654_);
v_env_1660_ = lean_ctor_get(v___x_1659_, 0);
lean_inc_ref(v_env_1660_);
lean_dec(v___x_1659_);
v___x_1661_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1653_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConstCheck___redArg(v_env_1660_, v___x_1661_, v_typeName_1651_, v_constName_1652_);
v___x_1662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1662_, 0, _res.v0);
}
lean_dec_ref(v___x_1661_);
lean_dec_ref(v_env_1660_);
return l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___redArg(v___x_1662_, v___y_1653_, v___y_1654_);
}
else
{
lean_object* v___y_1665_; uint8_t v___y_1666_; 
lean_inc(v_constName_1652_);
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg(v_constName_1652_, v___y_1653_, v___y_1654_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
if (v___y_1666_ == 0)
{
lean_object* v___x_1667_; lean_object* v_env_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
lean_dec(v___y_1665_);
v___x_1667_ = lean_st_ref_get(v___y_1654_);
v_env_1668_ = lean_ctor_get(v___x_1667_, 0);
lean_inc_ref(v_env_1668_);
lean_dec(v___x_1667_);
v___x_1669_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1653_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConstCheck___redArg(v_env_1668_, v___x_1669_, v_typeName_1651_, v_constName_1652_);
v___x_1670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1670_, 0, _res.v0);
}
lean_dec_ref(v___x_1669_);
lean_dec_ref(v_env_1668_);
return l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___redArg(v___x_1670_, v___y_1653_, v___y_1654_);
}
else
{
uint8_t v_tag_1673_; 
lean_dec(v_constName_1652_);
lean_dec(v_typeName_1651_);
v_tag_1673_ = 1;
struct lean_results_1 _res = {v___y_1665_, v_tag_1673_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___redArg___boxed(lean_object* v_typeName_1674_, lean_object* v_constName_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_){
_start:
{
lean_object* v_res_1679_; 
{
struct lean_results_1 _res = l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___redArg(v_typeName_1674_, v_constName_1675_, v___y_1676_, v___y_1677_);
v_res_1679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1679_, 0, _res.v0);
}
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
return v_res_1679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___redArg(lean_object* v_ref_1680_, lean_object* v_msg_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v_toCold_1685_; lean_object* v_currRecDepth_1686_; lean_object* v_ref_1687_; uint16_t v_optionFlags_1688_; uint8_t v_suppressElabErrors_1689_; uint8_t v_checkDeprecated_1690_; uint8_t v_isRecordingDeps_1691_; lean_object* v_ref_1692_; lean_object* v___x_1693_; lean_object* v___y_1694_; uint8_t v___y_1695_; 
v_toCold_1685_ = lean_ctor_get(v___y_1682_, 0);
v_currRecDepth_1686_ = lean_ctor_get(v___y_1682_, 1);
v_ref_1687_ = lean_ctor_get(v___y_1682_, 2);
v_optionFlags_1688_ = lean_ctor_get_uint16(v___y_1682_, sizeof(void*)*3);
v_suppressElabErrors_1689_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 2);
v_checkDeprecated_1690_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1691_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 4);
v_ref_1692_ = l_Lean_replaceRef(v_ref_1680_, v_ref_1687_);
lean_inc(v_currRecDepth_1686_);
lean_inc_ref(v_toCold_1685_);
v___x_1693_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1693_, 0, v_toCold_1685_);
lean_ctor_set(v___x_1693_, 1, v_currRecDepth_1686_);
lean_ctor_set(v___x_1693_, 2, v_ref_1692_);
lean_ctor_set_uint16(v___x_1693_, sizeof(void*)*3, v_optionFlags_1688_);
lean_ctor_set_uint8(v___x_1693_, sizeof(void*)*3 + 2, v_suppressElabErrors_1689_);
lean_ctor_set_uint8(v___x_1693_, sizeof(void*)*3 + 3, v_checkDeprecated_1690_);
lean_ctor_set_uint8(v___x_1693_, sizeof(void*)*3 + 4, v_isRecordingDeps_1691_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg(v_msg_1681_, v___x_1693_, v___y_1683_);
v___y_1694_ = _res.v0;
v___y_1695_ = _res.v1;
}
lean_dec_ref_known(v___x_1693_, 3);
struct lean_results_1 _res = {v___y_1694_, v___y_1695_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___redArg___boxed(lean_object* v_ref_1696_, lean_object* v_msg_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v_res_1701_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___redArg(v_ref_1696_, v_msg_1697_, v___y_1698_, v___y_1699_);
v_res_1701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1701_, 0, _res.v0);
}
lean_dec(v___y_1699_);
lean_dec_ref(v___y_1698_);
lean_dec(v_ref_1696_);
return v_res_1701_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___redArg(lean_object* v_msg_1702_, lean_object* v_declHint_1703_, lean_object* v___y_1704_){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v_env_1708_; uint8_t v___x_1709_; 
v___x_1706_ = lean_box(0);
v___x_1707_ = lean_st_ref_get(v___y_1704_);
v_env_1708_ = lean_ctor_get(v___x_1707_, 0);
lean_inc_ref(v_env_1708_);
lean_dec(v___x_1707_);
v___x_1709_ = l_Lean_Name_isAnonymous(v_declHint_1703_);
if (v___x_1709_ == 0)
{
uint8_t v_isExporting_1710_; 
v_isExporting_1710_ = lean_ctor_get_uint8(v_env_1708_, sizeof(void*)*13);
if (v_isExporting_1710_ == 0)
{
uint8_t v_tag_1711_; 
lean_dec_ref(v_env_1708_);
lean_dec(v_declHint_1703_);
v_tag_1711_ = 0;
struct lean_results_1 _res = {v_msg_1702_, v_tag_1711_};
return _res;
}
else
{
lean_object* v___x_1712_; uint8_t v___x_1713_; 
lean_inc_ref(v_env_1708_);
v___x_1712_ = l_Lean_Environment_setExporting(v_env_1708_, v___x_1709_);
v___x_1713_ = l_Lean_Environment_contains(v___x_1712_, v_declHint_1703_, v_isExporting_1710_);
if (v___x_1713_ == 0)
{
uint8_t v_tag_1714_; 
lean_dec_ref(v___x_1712_);
lean_dec_ref(v_env_1708_);
lean_dec(v_declHint_1703_);
v_tag_1714_ = 0;
struct lean_results_1 _res = {v_msg_1702_, v_tag_1714_};
return _res;
}
else
{
lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v_c_1722_; lean_object* v___x_1723_; 
v___x_1715_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__1);
v___x_1716_ = lean_unsigned_to_nat(32u);
v___x_1717_ = lean_mk_empty_array_with_capacity(v___x_1716_);
lean_dec_ref(v___x_1717_);
v___x_1718_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__4);
v___x_1719_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1712_);
v___x_1720_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1720_, 0, v___x_1712_);
lean_ctor_set(v___x_1720_, 1, v___x_1715_);
lean_ctor_set(v___x_1720_, 2, v___x_1718_);
lean_ctor_set(v___x_1720_, 3, v___x_1719_);
lean_inc(v_declHint_1703_);
v___x_1721_ = l_Lean_MessageData_ofConstName(v_declHint_1703_, v___x_1709_);
v_c_1722_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1722_, 0, v___x_1720_);
lean_ctor_set(v_c_1722_, 1, v___x_1721_);
v___x_1723_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1712_, v_declHint_1703_);
lean_dec_ref(v___x_1712_);
if (!lean_is_scalar(v___x_1723_))
{
lean_object* v_val_1731_; lean_object* v___x_1732_; lean_object* v_modules_1733_; lean_object* v_moduleNames_1734_; lean_object* v_mod_1735_; uint8_t v___x_1748_; 
v_val_1731_ = lean_ctor_get(v___x_1723_, 0);
lean_inc(v_val_1731_);
lean_dec_ref_known(v___x_1723_, 1);
v___x_1732_ = l_Lean_Environment_header(v_env_1708_);
lean_dec_ref(v_env_1708_);
v_modules_1733_ = lean_ctor_get(v___x_1732_, 3);
lean_inc_ref(v_modules_1733_);
v_moduleNames_1734_ = lean_ctor_get(v___x_1732_, 4);
lean_inc_ref(v_moduleNames_1734_);
lean_dec_ref(v___x_1732_);
v_mod_1735_ = lean_array_get(v___x_1706_, v_moduleNames_1734_, v_val_1731_);
lean_dec_ref(v_moduleNames_1734_);
v___x_1748_ = l_Lean_isPrivateName(v_declHint_1703_);
lean_dec(v_declHint_1703_);
if (v___x_1748_ == 0)
{
lean_object* v___x_1749_; uint8_t v___x_1750_; 
v___x_1749_ = lean_array_get_size(v_modules_1733_);
v___x_1750_ = lean_nat_dec_lt(v_val_1731_, v___x_1749_);
if (v___x_1750_ == 0)
{
lean_dec_ref(v_modules_1733_);
lean_dec(v_val_1731_);
goto v___jp_1736_;
}
else
{
lean_object* v___x_1751_; lean_object* v_toImport_1752_; uint8_t v_isExported_1753_; 
v___x_1751_ = lean_array_fget(v_modules_1733_, v_val_1731_);
lean_dec(v_val_1731_);
lean_dec_ref(v_modules_1733_);
v_toImport_1752_ = lean_ctor_get(v___x_1751_, 0);
lean_inc_ref(v_toImport_1752_);
lean_dec(v___x_1751_);
v_isExported_1753_ = lean_ctor_get_uint8(v_toImport_1752_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1752_);
if (v_isExported_1753_ == 0)
{
goto v___jp_1736_;
}
else
{
lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; uint8_t v_tag_1767_; 
v___x_1754_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__16);
v___x_1755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1755_, 0, v___x_1754_);
lean_ctor_set(v___x_1755_, 1, v_c_1722_);
v___x_1756_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__18);
v___x_1757_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1757_, 0, v___x_1755_);
lean_ctor_set(v___x_1757_, 1, v___x_1756_);
v___x_1758_ = l_Lean_MessageData_ofName(v_mod_1735_);
lean_inc_ref(v___x_1758_);
v___x_1759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1757_);
lean_ctor_set(v___x_1759_, 1, v___x_1758_);
v___x_1760_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__20);
v___x_1761_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1759_);
lean_ctor_set(v___x_1761_, 1, v___x_1760_);
v___x_1762_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1761_);
lean_ctor_set(v___x_1762_, 1, v___x_1758_);
v___x_1763_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__22);
v___x_1764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1764_, 0, v___x_1762_);
lean_ctor_set(v___x_1764_, 1, v___x_1763_);
v___x_1765_ = l_Lean_MessageData_note(v___x_1764_);
v___x_1766_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1766_, 0, v_msg_1702_);
lean_ctor_set(v___x_1766_, 1, v___x_1765_);
v_tag_1767_ = 0;
struct lean_results_1 _res = {v___x_1766_, v_tag_1767_};
return _res;
}
}
}
else
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; uint8_t v_tag_1778_; 
lean_dec_ref(v_modules_1733_);
lean_dec(v_val_1731_);
v___x_1768_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6);
v___x_1769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1768_);
lean_ctor_set(v___x_1769_, 1, v_c_1722_);
v___x_1770_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__24);
v___x_1771_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1769_);
lean_ctor_set(v___x_1771_, 1, v___x_1770_);
v___x_1772_ = l_Lean_MessageData_ofName(v_mod_1735_);
v___x_1773_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1771_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
v___x_1774_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__26);
v___x_1775_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1773_);
lean_ctor_set(v___x_1775_, 1, v___x_1774_);
v___x_1776_ = l_Lean_MessageData_note(v___x_1775_);
v___x_1777_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1777_, 0, v_msg_1702_);
lean_ctor_set(v___x_1777_, 1, v___x_1776_);
v_tag_1778_ = 0;
struct lean_results_1 _res = {v___x_1777_, v_tag_1778_};
return _res;
}
v___jp_1736_:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; uint8_t v_tag_1747_; 
v___x_1737_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__10);
v___x_1738_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1737_);
lean_ctor_set(v___x_1738_, 1, v_c_1722_);
v___x_1739_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__12);
v___x_1740_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1738_);
lean_ctor_set(v___x_1740_, 1, v___x_1739_);
v___x_1741_ = l_Lean_MessageData_ofName(v_mod_1735_);
v___x_1742_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1740_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
v___x_1743_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__14);
v___x_1744_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1742_);
lean_ctor_set(v___x_1744_, 1, v___x_1743_);
v___x_1745_ = l_Lean_MessageData_note(v___x_1744_);
v___x_1746_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1746_, 0, v_msg_1702_);
lean_ctor_set(v___x_1746_, 1, v___x_1745_);
v_tag_1747_ = 0;
struct lean_results_1 _res = {v___x_1746_, v_tag_1747_};
return _res;
}
}
else
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; uint8_t v_tag_1730_; 
lean_dec_ref(v_env_1708_);
lean_dec(v_declHint_1703_);
v___x_1724_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__6);
v___x_1725_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1725_, 0, v___x_1724_);
lean_ctor_set(v___x_1725_, 1, v_c_1722_);
v___x_1726_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__8);
v___x_1727_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1727_, 0, v___x_1725_);
lean_ctor_set(v___x_1727_, 1, v___x_1726_);
v___x_1728_ = l_Lean_MessageData_note(v___x_1727_);
v___x_1729_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1729_, 0, v_msg_1702_);
lean_ctor_set(v___x_1729_, 1, v___x_1728_);
v_tag_1730_ = 0;
struct lean_results_1 _res = {v___x_1729_, v_tag_1730_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1779_; 
lean_dec_ref(v_env_1708_);
lean_dec(v_declHint_1703_);
v_tag_1779_ = 0;
struct lean_results_1 _res = {v_msg_1702_, v_tag_1779_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___redArg___boxed(lean_object* v_msg_1780_, lean_object* v_declHint_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_){
_start:
{
lean_object* v_res_1784_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___redArg(v_msg_1780_, v_declHint_1781_, v___y_1782_);
v_res_1784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1784_, 0, _res.v0);
}
lean_dec(v___y_1782_);
return v_res_1784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10(lean_object* v_msg_1785_, lean_object* v_declHint_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
lean_object* v___y_1790_; uint8_t v___y_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; uint8_t v_tag_1794_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___redArg(v_msg_1785_, v_declHint_1786_, v___y_1788_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
v___x_1792_ = l_Lean_unknownIdentifierMessageTag;
v___x_1793_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1792_);
lean_ctor_set(v___x_1793_, 1, v___y_1790_);
v_tag_1794_ = 0;
struct lean_results_1 _res = {v___x_1793_, v_tag_1794_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10___boxed(lean_object* v_msg_1795_, lean_object* v_declHint_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_){
_start:
{
lean_object* v_res_1800_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10(v_msg_1795_, v_declHint_1796_, v___y_1797_, v___y_1798_);
v_res_1800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1800_, 0, _res.v0);
}
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
return v_res_1800_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_ref_1801_, lean_object* v_msg_1802_, lean_object* v_declHint_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_){
_start:
{
lean_object* v___y_1807_; uint8_t v___y_1808_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10(v_msg_1802_, v_declHint_1803_, v___y_1804_, v___y_1805_);
v___y_1807_ = _res.v0;
v___y_1808_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___redArg(v_ref_1801_, v___y_1807_, v___y_1804_, v___y_1805_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_ref_1811_, lean_object* v_msg_1812_, lean_object* v_declHint_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_res_1817_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___redArg(v_ref_1811_, v_msg_1812_, v_declHint_1813_, v___y_1814_, v___y_1815_);
v_res_1817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1817_, 0, _res.v0);
}
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec(v_ref_1811_);
return v_res_1817_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_1818_, lean_object* v_constName_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_){
_start:
{
lean_object* v___x_1823_; uint8_t v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; 
v___x_1823_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__1);
v___x_1824_ = 0;
lean_inc(v_constName_1819_);
v___x_1825_ = l_Lean_MessageData_ofConstName(v_constName_1819_, v___x_1824_);
v___x_1826_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1826_, 0, v___x_1823_);
lean_ctor_set(v___x_1826_, 1, v___x_1825_);
v___x_1827_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5___redArg___closed__3);
v___x_1828_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1826_);
lean_ctor_set(v___x_1828_, 1, v___x_1827_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___redArg(v_ref_1818_, v___x_1828_, v_constName_1819_, v___y_1820_, v___y_1821_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1831_, lean_object* v_constName_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_){
_start:
{
lean_object* v_res_1836_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___redArg(v_ref_1831_, v_constName_1832_, v___y_1833_, v___y_1834_);
v_res_1836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1836_, 0, _res.v0);
}
lean_dec(v___y_1834_);
lean_dec_ref(v___y_1833_);
lean_dec(v_ref_1831_);
return v_res_1836_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___redArg(lean_object* v_constName_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_){
_start:
{
lean_object* v_ref_1841_; 
v_ref_1841_ = lean_ctor_get(v___y_1838_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___redArg(v_ref_1841_, v_constName_1837_, v___y_1838_, v___y_1839_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_){
_start:
{
lean_object* v_res_1848_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___redArg(v_constName_1844_, v___y_1845_, v___y_1846_);
v_res_1848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1848_, 0, _res.v0);
}
lean_dec(v___y_1846_);
lean_dec_ref(v___y_1845_);
return v_res_1848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0(lean_object* v_constName_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v___x_1853_; lean_object* v_env_1854_; uint8_t v___x_1855_; lean_object* v___x_1856_; 
v___x_1853_ = lean_st_ref_get(v___y_1851_);
v_env_1854_ = lean_ctor_get(v___x_1853_, 0);
lean_inc_ref(v_env_1854_);
lean_dec(v___x_1853_);
v___x_1855_ = 0;
v___x_1856_ = l_Lean_Environment_find_x3f(v_env_1854_, v_constName_1849_, v___x_1855_);
lean_dec_ref(v_env_1854_);
if (!lean_is_scalar(v___x_1856_))
{
lean_object* v_val_1859_; uint8_t v_tag_1860_; 
lean_dec(v_constName_1849_);
v_val_1859_ = lean_ctor_get(v___x_1856_, 0);
lean_inc(v_val_1859_);
lean_dec_ref_known(v___x_1856_, 1);
v_tag_1860_ = 0;
struct lean_results_1 _res = {v_val_1859_, v_tag_1860_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___redArg(v_constName_1849_, v___y_1850_, v___y_1851_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0___boxed(lean_object* v_constName_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v_res_1865_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0(v_constName_1861_, v___y_1862_, v___y_1863_);
v_res_1865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1865_, 0, _res.v0);
}
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
return v_res_1865_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; 
v___x_1866_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___redArg___closed__0);
v___x_1867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1866_);
return v___x_1867_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1868_ = lean_box(1);
v___x_1869_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3);
v___x_1870_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0);
v___x_1871_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
lean_ctor_set(v___x_1871_, 1, v___x_1869_);
lean_ctor_set(v___x_1871_, 2, v___x_1868_);
return v___x_1871_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1874_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0);
v___x_1875_ = lean_unsigned_to_nat(0u);
v___x_1876_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v___x_1875_);
lean_ctor_set(v___x_1876_, 2, v___x_1875_);
lean_ctor_set(v___x_1876_, 3, v___x_1875_);
lean_ctor_set(v___x_1876_, 4, v___x_1874_);
lean_ctor_set(v___x_1876_, 5, v___x_1874_);
lean_ctor_set(v___x_1876_, 6, v___x_1874_);
lean_ctor_set(v___x_1876_, 7, v___x_1874_);
lean_ctor_set(v___x_1876_, 8, v___x_1874_);
lean_ctor_set(v___x_1876_, 9, v___x_1874_);
lean_ctor_set(v___x_1876_, 10, v___x_1874_);
return v___x_1876_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1877_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0);
v___x_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
lean_ctor_set(v___x_1878_, 1, v___x_1877_);
return v___x_1878_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1879_ = lean_unsigned_to_nat(0u);
v___x_1880_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0);
v___x_1881_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1880_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
lean_ctor_set(v___x_1881_, 2, v___x_1879_);
return v___x_1881_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6(void){
_start:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1882_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ParserCompiler_compileParserExpr_spec__5___closed__0);
v___x_1883_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__10);
v___x_1884_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__5, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__5_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__5);
v___x_1885_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__4, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__4_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__4);
v___x_1886_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0);
v___x_1887_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__7);
v___x_1888_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1887_);
lean_ctor_set(v___x_1888_, 1, v___x_1886_);
lean_ctor_set(v___x_1888_, 2, v___x_1885_);
lean_ctor_set(v___x_1888_, 3, v___x_1886_);
lean_ctor_set(v___x_1888_, 4, v___x_1886_);
lean_ctor_set(v___x_1888_, 5, v___x_1886_);
lean_ctor_set(v___x_1888_, 6, v___x_1884_);
lean_ctor_set(v___x_1888_, 7, v___x_1883_);
lean_ctor_set(v___x_1888_, 8, v___x_1882_);
return v___x_1888_;
}
}
static lean_object* _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1889_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__0);
v___x_1890_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1889_);
lean_ctor_set(v___x_1890_, 1, v___x_1889_);
lean_ctor_set(v___x_1890_, 2, v___x_1889_);
lean_ctor_set(v___x_1890_, 3, v___x_1889_);
lean_ctor_set(v___x_1890_, 4, v___x_1889_);
return v___x_1890_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0(lean_object* v___x_1899_, lean_object* v_ctx_1900_, uint8_t v_builtin_1901_, lean_object* v_constName_1902_, lean_object* v_catName_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_){
_start:
{
uint8_t v___y_1908_; uint8_t v___y_1909_; lean_object* v_a_1910_; lean_object* v___y_1933_; uint8_t v___y_1934_; 
lean_inc(v_constName_1902_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0(v_constName_1902_, v___y_1904_, v___y_1905_);
v___y_1933_ = _res.v0;
v___y_1934_ = _res.v1;
}
if (v___y_1934_ == 0)
{
lean_object* v___x_1935_; lean_object* v___x_1936_; uint8_t v___y_1938_; uint8_t v___x_1950_; 
v___x_1935_ = l_Lean_ConstantInfo_type(v___y_1933_);
lean_dec(v___y_1933_);
v___x_1936_ = ((lean_object*)(l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__9));
v___x_1950_ = l_Lean_Expr_isConstOf(v___x_1935_, v___x_1936_);
if (v___x_1950_ == 0)
{
lean_object* v___x_1951_; uint8_t v___x_1952_; 
v___x_1951_ = ((lean_object*)(l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__11));
v___x_1952_ = l_Lean_Expr_isConstOf(v___x_1935_, v___x_1951_);
lean_dec_ref(v___x_1935_);
if (v___x_1952_ == 0)
{
uint8_t v___x_1953_; uint8_t v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; uint8_t v___x_1957_; uint8_t v___x_1958_; uint8_t v___x_1959_; lean_object* v___x_1960_; uint64_t v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___y_1975_; uint8_t v___y_1976_; 
v___x_1953_ = 1;
v___x_1954_ = l_Lean_Name_isAnonymous(v_catName_1903_);
v___x_1955_ = lean_box(0);
v___x_1956_ = l_Lean_mkConst(v_constName_1902_, v___x_1955_);
v___x_1957_ = 1;
v___x_1958_ = 0;
v___x_1959_ = 2;
v___x_1960_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_1960_, 0, v___x_1952_);
lean_ctor_set_uint8(v___x_1960_, 1, v___x_1952_);
lean_ctor_set_uint8(v___x_1960_, 2, v___x_1952_);
lean_ctor_set_uint8(v___x_1960_, 3, v___x_1952_);
lean_ctor_set_uint8(v___x_1960_, 4, v___x_1952_);
lean_ctor_set_uint8(v___x_1960_, 5, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 6, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 7, v___x_1952_);
lean_ctor_set_uint8(v___x_1960_, 8, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 9, v___x_1957_);
lean_ctor_set_uint8(v___x_1960_, 10, v___x_1958_);
lean_ctor_set_uint8(v___x_1960_, 11, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 12, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 13, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 14, v___x_1959_);
lean_ctor_set_uint8(v___x_1960_, 15, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 16, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 17, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 18, v___x_1953_);
lean_ctor_set_uint8(v___x_1960_, 19, v___x_1952_);
lean_ctor_set_uint8(v___x_1960_, 20, v___x_1953_);
v___x_1961_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1960_);
v___x_1962_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1962_, 0, v___x_1960_);
lean_ctor_set_uint64(v___x_1962_, sizeof(void*)*1, v___x_1961_);
v___x_1963_ = lean_unsigned_to_nat(0u);
v___x_1964_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3);
v___x_1965_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1);
v___x_1966_ = ((lean_object*)(l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__2));
v___x_1967_ = lean_box(0);
lean_inc(v___x_1899_);
v___x_1968_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1968_, 0, v___x_1962_);
lean_ctor_set(v___x_1968_, 1, v___x_1899_);
lean_ctor_set(v___x_1968_, 2, v___x_1965_);
lean_ctor_set(v___x_1968_, 3, v___x_1966_);
lean_ctor_set(v___x_1968_, 4, v___x_1967_);
lean_ctor_set(v___x_1968_, 5, v___x_1963_);
lean_ctor_set(v___x_1968_, 6, v___x_1967_);
lean_ctor_set_uint8(v___x_1968_, sizeof(void*)*7, v___x_1952_);
lean_ctor_set_uint8(v___x_1968_, sizeof(void*)*7 + 1, v___x_1952_);
lean_ctor_set_uint8(v___x_1968_, sizeof(void*)*7 + 2, v___x_1952_);
lean_ctor_set_uint8(v___x_1968_, sizeof(void*)*7 + 3, v___x_1953_);
v___x_1969_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3);
v___x_1970_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6);
v___x_1971_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7);
v___x_1972_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1969_);
lean_ctor_set(v___x_1972_, 1, v___x_1970_);
lean_ctor_set(v___x_1972_, 2, v___x_1899_);
lean_ctor_set(v___x_1972_, 3, v___x_1964_);
lean_ctor_set(v___x_1972_, 4, v___x_1971_);
v___x_1973_ = lean_box(0);
v___x_1974_ = lean_st_mk_ref(v___x_1972_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileParserExpr___redArg(v_ctx_1900_, v_builtin_1901_, v___x_1954_, v___x_1956_, v___x_1968_, v___x_1974_, v___y_1904_, v___y_1905_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
lean_dec_ref_known(v___x_1968_, 7);
if (v___y_1976_ == 0)
{
lean_object* v___x_1977_; uint8_t v_tag_1978_; 
lean_dec(v___y_1975_);
v___x_1977_ = lean_st_ref_get(v___x_1974_);
lean_dec(v___x_1974_);
lean_dec(v___x_1977_);
v_tag_1978_ = 0;
struct lean_results_1 _res = {v___x_1973_, v_tag_1978_};
return _res;
}
else
{
uint8_t v_tag_1979_; 
lean_dec(v___x_1974_);
v_tag_1979_ = 1;
struct lean_results_1 _res = {v___y_1975_, v_tag_1979_};
return _res;
}
}
else
{
v___y_1938_ = v___x_1952_;
goto v___jp_1937_;
}
}
else
{
lean_dec_ref(v___x_1935_);
v___y_1938_ = v___x_1950_;
goto v___jp_1937_;
}
v___jp_1937_:
{
uint8_t v___x_1939_; lean_object* v___y_1940_; uint8_t v___y_1941_; 
v___x_1939_ = 1;
lean_inc(v_constName_1902_);
{
struct lean_results_1 _res = l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___redArg(v___x_1936_, v_constName_1902_, v___y_1904_, v___y_1905_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
if (v___y_1941_ == 0)
{
lean_dec(v_constName_1902_);
v___y_1908_ = v___x_1939_;
v___y_1909_ = v___y_1938_;
v_a_1910_ = v___y_1940_;
goto v___jp_1907_;
}
else
{
uint8_t v___x_1942_; 
v___x_1942_ = l_Lean_Exception_isInterrupt(v___y_1940_);
if (v___x_1942_ == 0)
{
uint8_t v___x_1943_; 
lean_inc(v___y_1940_);
v___x_1943_ = l_Lean_Exception_isRuntime(v___y_1940_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1944_; lean_object* v___y_1945_; uint8_t v___y_1946_; 
lean_dec(v___y_1940_);
v___x_1944_ = ((lean_object*)(l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__11));
{
struct lean_results_1 _res = l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___redArg(v___x_1944_, v_constName_1902_, v___y_1904_, v___y_1905_);
v___y_1945_ = _res.v0;
v___y_1946_ = _res.v1;
}
if (v___y_1946_ == 0)
{
v___y_1908_ = v___x_1939_;
v___y_1909_ = v___y_1938_;
v_a_1910_ = v___y_1945_;
goto v___jp_1907_;
}
else
{
uint8_t v_tag_1947_; 
lean_dec_ref(v_ctx_1900_);
lean_dec(v___x_1899_);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v___y_1945_, v_tag_1947_};
return _res;
}
}
else
{
uint8_t v_tag_1948_; 
lean_dec(v_constName_1902_);
lean_dec_ref(v_ctx_1900_);
lean_dec(v___x_1899_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1940_, v_tag_1948_};
return _res;
}
}
else
{
uint8_t v_tag_1949_; 
lean_dec(v_constName_1902_);
lean_dec_ref(v_ctx_1900_);
lean_dec(v___x_1899_);
v_tag_1949_ = 1;
struct lean_results_1 _res = {v___y_1940_, v_tag_1949_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1980_; 
lean_dec(v_constName_1902_);
lean_dec_ref(v_ctx_1900_);
lean_dec(v___x_1899_);
v_tag_1980_ = 1;
struct lean_results_1 _res = {v___y_1933_, v_tag_1980_};
return _res;
}
v___jp_1907_:
{
uint8_t v___x_1911_; uint8_t v___x_1912_; uint8_t v___x_1913_; uint8_t v___x_1914_; lean_object* v___x_1915_; uint64_t v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___y_1929_; uint8_t v___y_1930_; 
v___x_1911_ = 0;
v___x_1912_ = 1;
v___x_1913_ = 0;
v___x_1914_ = 2;
v___x_1915_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_1915_, 0, v___x_1911_);
lean_ctor_set_uint8(v___x_1915_, 1, v___x_1911_);
lean_ctor_set_uint8(v___x_1915_, 2, v___x_1911_);
lean_ctor_set_uint8(v___x_1915_, 3, v___x_1911_);
lean_ctor_set_uint8(v___x_1915_, 4, v___x_1911_);
lean_ctor_set_uint8(v___x_1915_, 5, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 6, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 7, v___x_1911_);
lean_ctor_set_uint8(v___x_1915_, 8, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 9, v___x_1912_);
lean_ctor_set_uint8(v___x_1915_, 10, v___x_1913_);
lean_ctor_set_uint8(v___x_1915_, 11, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 12, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 13, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 14, v___x_1914_);
lean_ctor_set_uint8(v___x_1915_, 15, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 16, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 17, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 18, v___y_1909_);
lean_ctor_set_uint8(v___x_1915_, 19, v___x_1911_);
lean_ctor_set_uint8(v___x_1915_, 20, v___y_1909_);
v___x_1916_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1915_);
v___x_1917_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1917_, 0, v___x_1915_);
lean_ctor_set_uint64(v___x_1917_, sizeof(void*)*1, v___x_1916_);
v___x_1918_ = lean_unsigned_to_nat(0u);
v___x_1919_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_compileParserExpr_spec__3_spec__3_spec__5_spec__10_spec__11_spec__12___redArg___closed__3);
v___x_1920_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__1);
v___x_1921_ = ((lean_object*)(l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__2));
v___x_1922_ = lean_box(0);
lean_inc(v___x_1899_);
v___x_1923_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1923_, 0, v___x_1917_);
lean_ctor_set(v___x_1923_, 1, v___x_1899_);
lean_ctor_set(v___x_1923_, 2, v___x_1920_);
lean_ctor_set(v___x_1923_, 3, v___x_1921_);
lean_ctor_set(v___x_1923_, 4, v___x_1922_);
lean_ctor_set(v___x_1923_, 5, v___x_1918_);
lean_ctor_set(v___x_1923_, 6, v___x_1922_);
lean_ctor_set_uint8(v___x_1923_, sizeof(void*)*7, v___x_1911_);
lean_ctor_set_uint8(v___x_1923_, sizeof(void*)*7 + 1, v___x_1911_);
lean_ctor_set_uint8(v___x_1923_, sizeof(void*)*7 + 2, v___x_1911_);
lean_ctor_set_uint8(v___x_1923_, sizeof(void*)*7 + 3, v___y_1908_);
v___x_1924_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__3);
v___x_1925_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__6);
v___x_1926_ = lean_obj_once(&l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7, &l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7_once, _init_l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___closed__7);
v___x_1927_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1924_);
lean_ctor_set(v___x_1927_, 1, v___x_1925_);
lean_ctor_set(v___x_1927_, 2, v___x_1899_);
lean_ctor_set(v___x_1927_, 3, v___x_1919_);
lean_ctor_set(v___x_1927_, 4, v___x_1926_);
v___x_1928_ = lean_st_mk_ref(v___x_1927_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_compileEmbeddedParsers___redArg(v_ctx_1900_, v_builtin_1901_, v_a_1910_, v___x_1923_, v___x_1928_, v___y_1904_, v___y_1905_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
lean_dec_ref_known(v___x_1923_, 7);
if (v___y_1930_ == 0)
{
lean_object* v___x_1931_; uint8_t v_tag_1932_; 
v___x_1931_ = lean_st_ref_get(v___x_1928_);
lean_dec(v___x_1928_);
lean_dec(v___x_1931_);
v_tag_1932_ = 0;
struct lean_results_1 _res = {v___y_1929_, v_tag_1932_};
return _res;
}
else
{
lean_dec(v___x_1928_);
struct lean_results_1 _res = {v___y_1929_, v___y_1930_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___boxed(lean_object* v___x_1981_, lean_object* v_ctx_1982_, lean_object* v_builtin_1983_, lean_object* v_constName_1984_, lean_object* v_catName_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
uint8_t v_builtin_boxed_1989_; lean_object* v_res_1990_; 
v_builtin_boxed_1989_ = lean_unbox(v_builtin_1983_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0(v___x_1981_, v_ctx_1982_, v_builtin_boxed_1989_, v_constName_1984_, v_catName_1985_, v___y_1986_, v___y_1987_);
v_res_1990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1990_, 0, _res.v0);
}
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v_catName_1985_);
return v_res_1990_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___lam__0(lean_object* v___y_1991_, uint8_t v_isExporting_1992_, lean_object* v___x_1993_, lean_object* v_a_x3f_1994_){
_start:
{
lean_object* v___x_1996_; lean_object* v_env_1997_; lean_object* v_nextMacroScope_1998_; lean_object* v_ngen_1999_; lean_object* v_auxDeclNGen_2000_; lean_object* v_traceState_2001_; lean_object* v_recordedDeps_2002_; lean_object* v_messages_2003_; lean_object* v_infoState_2004_; lean_object* v_snapshotTasks_2005_; lean_object* v___x_2007_; uint8_t v_isShared_2008_; uint8_t v_isSharedCheck_2016_; 
v___x_1996_ = lean_st_ref_take(v___y_1991_);
v_env_1997_ = lean_ctor_get(v___x_1996_, 0);
v_nextMacroScope_1998_ = lean_ctor_get(v___x_1996_, 1);
v_ngen_1999_ = lean_ctor_get(v___x_1996_, 2);
v_auxDeclNGen_2000_ = lean_ctor_get(v___x_1996_, 3);
v_traceState_2001_ = lean_ctor_get(v___x_1996_, 4);
v_recordedDeps_2002_ = lean_ctor_get(v___x_1996_, 6);
v_messages_2003_ = lean_ctor_get(v___x_1996_, 7);
v_infoState_2004_ = lean_ctor_get(v___x_1996_, 8);
v_snapshotTasks_2005_ = lean_ctor_get(v___x_1996_, 9);
v_isSharedCheck_2016_ = !lean_is_exclusive(v___x_1996_);
if (v_isSharedCheck_2016_ == 0)
{
lean_object* v_unused_2017_; 
v_unused_2017_ = lean_ctor_get(v___x_1996_, 5);
lean_dec(v_unused_2017_);
v___x_2007_ = v___x_1996_;
v_isShared_2008_ = v_isSharedCheck_2016_;
goto v_resetjp_2006_;
}
else
{
lean_inc(v_snapshotTasks_2005_);
lean_inc(v_infoState_2004_);
lean_inc(v_messages_2003_);
lean_inc(v_recordedDeps_2002_);
lean_inc(v_traceState_2001_);
lean_inc(v_auxDeclNGen_2000_);
lean_inc(v_ngen_1999_);
lean_inc(v_nextMacroScope_1998_);
lean_inc(v_env_1997_);
lean_dec(v___x_1996_);
v___x_2007_ = lean_box(0);
v_isShared_2008_ = v_isSharedCheck_2016_;
goto v_resetjp_2006_;
}
v_resetjp_2006_:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2012_; 
v___x_2009_ = lean_box(0);
v___x_2010_ = l_Lean_Environment_setExporting(v_env_1997_, v_isExporting_1992_);
if (v_isShared_2008_ == 0)
{
lean_ctor_set(v___x_2007_, 5, v___x_1993_);
lean_ctor_set(v___x_2007_, 0, v___x_2010_);
v___x_2012_ = v___x_2007_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v___x_2010_);
lean_ctor_set(v_reuseFailAlloc_2015_, 1, v_nextMacroScope_1998_);
lean_ctor_set(v_reuseFailAlloc_2015_, 2, v_ngen_1999_);
lean_ctor_set(v_reuseFailAlloc_2015_, 3, v_auxDeclNGen_2000_);
lean_ctor_set(v_reuseFailAlloc_2015_, 4, v_traceState_2001_);
lean_ctor_set(v_reuseFailAlloc_2015_, 5, v___x_1993_);
lean_ctor_set(v_reuseFailAlloc_2015_, 6, v_recordedDeps_2002_);
lean_ctor_set(v_reuseFailAlloc_2015_, 7, v_messages_2003_);
lean_ctor_set(v_reuseFailAlloc_2015_, 8, v_infoState_2004_);
lean_ctor_set(v_reuseFailAlloc_2015_, 9, v_snapshotTasks_2005_);
v___x_2012_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
lean_object* v___x_2013_; uint8_t v_tag_2014_; 
v___x_2013_ = lean_st_ref_put(v___y_1991_, v___x_2012_);
v_tag_2014_ = 0;
struct lean_results_1 _res = {v___x_2009_, v_tag_2014_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___lam__0___boxed(lean_object* v___y_2018_, lean_object* v_isExporting_2019_, lean_object* v___x_2020_, lean_object* v_a_x3f_2021_, lean_object* v___y_2022_){
_start:
{
uint8_t v_isExporting_boxed_2023_; lean_object* v_res_2024_; 
v_isExporting_boxed_2023_ = lean_unbox(v_isExporting_2019_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___lam__0(v___y_2018_, v_isExporting_boxed_2023_, v___x_2020_, v_a_x3f_2021_);
v_res_2024_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2024_, 0, _res.v0);
}
lean_dec(v_a_x3f_2021_);
lean_dec(v___y_2018_);
return v_res_2024_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg(lean_object* v_x_2025_, uint8_t v_isExporting_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_){
_start:
{
lean_object* v___x_2030_; lean_object* v_env_2031_; lean_object* v___x_2032_; uint8_t v_isModule_2033_; 
v___x_2030_ = lean_st_ref_get(v___y_2028_);
v_env_2031_ = lean_ctor_get(v___x_2030_, 0);
lean_inc_ref(v_env_2031_);
lean_dec(v___x_2030_);
v___x_2032_ = l_Lean_Environment_header(v_env_2031_);
v_isModule_2033_ = lean_ctor_get_uint8(v___x_2032_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2032_);
if (v_isModule_2033_ == 0)
{
lean_object* v___x_2034_; 
lean_dec_ref(v_env_2031_);
lean_inc(v___y_2028_);
lean_inc_ref(v___y_2027_);
v___x_2034_ = lean_apply_3(v_x_2025_, v___y_2027_, v___y_2028_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2034_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2034_);
lean_dec_ref(v___x_2034_);
return _res;
}
else
{
uint8_t v_isExporting_2035_; 
v_isExporting_2035_ = lean_ctor_get_uint8(v_env_2031_, sizeof(void*)*13);
lean_dec_ref(v_env_2031_);
if (v_isExporting_2026_ == 0)
{
if (v_isExporting_2035_ == 0)
{
lean_object* v___x_2075_; 
lean_inc(v___y_2028_);
lean_inc_ref(v___y_2027_);
v___x_2075_ = lean_apply_3(v_x_2025_, v___y_2027_, v___y_2028_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2075_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2075_);
lean_dec_ref(v___x_2075_);
return _res;
}
else
{
goto v___jp_2036_;
}
}
else
{
if (v_isExporting_2035_ == 0)
{
goto v___jp_2036_;
}
else
{
lean_object* v___x_2076_; 
lean_inc(v___y_2028_);
lean_inc_ref(v___y_2027_);
v___x_2076_ = lean_apply_3(v_x_2025_, v___y_2027_, v___y_2028_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2076_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2076_);
lean_dec_ref(v___x_2076_);
return _res;
}
}
v___jp_2036_:
{
lean_object* v___x_2037_; lean_object* v_env_2038_; lean_object* v_nextMacroScope_2039_; lean_object* v_ngen_2040_; lean_object* v_auxDeclNGen_2041_; lean_object* v_traceState_2042_; lean_object* v_recordedDeps_2043_; lean_object* v_messages_2044_; lean_object* v_infoState_2045_; lean_object* v_snapshotTasks_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2073_; 
v___x_2037_ = lean_st_ref_take(v___y_2028_);
v_env_2038_ = lean_ctor_get(v___x_2037_, 0);
v_nextMacroScope_2039_ = lean_ctor_get(v___x_2037_, 1);
v_ngen_2040_ = lean_ctor_get(v___x_2037_, 2);
v_auxDeclNGen_2041_ = lean_ctor_get(v___x_2037_, 3);
v_traceState_2042_ = lean_ctor_get(v___x_2037_, 4);
v_recordedDeps_2043_ = lean_ctor_get(v___x_2037_, 6);
v_messages_2044_ = lean_ctor_get(v___x_2037_, 7);
v_infoState_2045_ = lean_ctor_get(v___x_2037_, 8);
v_snapshotTasks_2046_ = lean_ctor_get(v___x_2037_, 9);
v_isSharedCheck_2073_ = !lean_is_exclusive(v___x_2037_);
if (v_isSharedCheck_2073_ == 0)
{
lean_object* v_unused_2074_; 
v_unused_2074_ = lean_ctor_get(v___x_2037_, 5);
lean_dec(v_unused_2074_);
v___x_2048_ = v___x_2037_;
v_isShared_2049_ = v_isSharedCheck_2073_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_snapshotTasks_2046_);
lean_inc(v_infoState_2045_);
lean_inc(v_messages_2044_);
lean_inc(v_recordedDeps_2043_);
lean_inc(v_traceState_2042_);
lean_inc(v_auxDeclNGen_2041_);
lean_inc(v_ngen_2040_);
lean_inc(v_nextMacroScope_2039_);
lean_inc(v_env_2038_);
lean_dec(v___x_2037_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2073_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2053_; 
v___x_2050_ = l_Lean_Environment_setExporting(v_env_2038_, v_isExporting_2026_);
v___x_2051_ = lean_obj_once(&l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6, &l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6_once, _init_l_Lean_ParserCompiler_compileParserExpr___redArg___closed__6);
if (v_isShared_2049_ == 0)
{
lean_ctor_set(v___x_2048_, 5, v___x_2051_);
lean_ctor_set(v___x_2048_, 0, v___x_2050_);
v___x_2053_ = v___x_2048_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v_nextMacroScope_2039_);
lean_ctor_set(v_reuseFailAlloc_2072_, 2, v_ngen_2040_);
lean_ctor_set(v_reuseFailAlloc_2072_, 3, v_auxDeclNGen_2041_);
lean_ctor_set(v_reuseFailAlloc_2072_, 4, v_traceState_2042_);
lean_ctor_set(v_reuseFailAlloc_2072_, 5, v___x_2051_);
lean_ctor_set(v_reuseFailAlloc_2072_, 6, v_recordedDeps_2043_);
lean_ctor_set(v_reuseFailAlloc_2072_, 7, v_messages_2044_);
lean_ctor_set(v_reuseFailAlloc_2072_, 8, v_infoState_2045_);
lean_ctor_set(v_reuseFailAlloc_2072_, 9, v_snapshotTasks_2046_);
v___x_2053_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
lean_object* v___x_2054_; lean_object* v_r_2055_; 
v___x_2054_ = lean_st_ref_put(v___y_2028_, v___x_2053_);
lean_inc(v___y_2028_);
lean_inc_ref(v___y_2027_);
v_r_2055_ = lean_apply_3(v_x_2025_, v___y_2027_, v___y_2028_, lean_box(0));
if (lean_ptr_tag(v_r_2055_) == 0)
{
lean_object* v_a_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2066_; 
v_a_2056_ = lean_ctor_get(v_r_2055_, 0);
v_isSharedCheck_2066_ = !lean_is_exclusive(v_r_2055_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2058_ = v_r_2055_;
v_isShared_2059_ = v_isSharedCheck_2066_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_a_2056_);
lean_dec(v_r_2055_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2066_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v___x_2061_; 
lean_inc(v_a_2056_);
if (v_isShared_2059_ == 0)
{
lean_ctor_set_tag(v___x_2058_, 1);
v___x_2061_ = v___x_2058_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_a_2056_);
v___x_2061_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
lean_object* v___y_2062_; uint8_t v___y_2063_; uint8_t v_tag_2064_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___lam__0(v___y_2028_, v_isExporting_2035_, v___x_2051_, v___x_2061_);
v___y_2062_ = _res.v0;
v___y_2063_ = _res.v1;
}
lean_dec_ref(v___x_2061_);
lean_dec(v___y_2062_);
v_tag_2064_ = 0;
struct lean_results_1 _res = {v_a_2056_, v_tag_2064_};
return _res;
}
}
}
else
{
lean_object* v_a_2067_; lean_object* v___x_2068_; lean_object* v___y_2069_; uint8_t v___y_2070_; uint8_t v_tag_2071_; 
v_a_2067_ = lean_ctor_get(v_r_2055_, 0);
lean_inc(v_a_2067_);
lean_dec_ref_known(v_r_2055_, 1);
v___x_2068_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___lam__0(v___y_2028_, v_isExporting_2035_, v___x_2051_, v___x_2068_);
v___y_2069_ = _res.v0;
v___y_2070_ = _res.v1;
}
lean_dec(v___y_2069_);
v_tag_2071_ = 1;
struct lean_results_1 _res = {v_a_2067_, v_tag_2071_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg___boxed(lean_object* v_x_2077_, lean_object* v_isExporting_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_){
_start:
{
uint8_t v_isExporting_boxed_2082_; lean_object* v_res_2083_; 
v_isExporting_boxed_2082_ = lean_unbox(v_isExporting_2078_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg(v_x_2077_, v_isExporting_boxed_2082_, v___y_2079_, v___y_2080_);
v_res_2083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2083_, 0, _res.v0);
}
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
return v_res_2083_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___redArg(lean_object* v_x_2084_, uint8_t v_when_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
if (v_when_2085_ == 0)
{
lean_object* v___x_2089_; 
lean_inc(v___y_2087_);
lean_inc_ref(v___y_2086_);
v___x_2089_ = lean_apply_3(v_x_2084_, v___y_2086_, v___y_2087_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2089_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2089_);
lean_dec_ref(v___x_2089_);
return _res;
}
else
{
uint8_t v___x_2090_; 
v___x_2090_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg(v_x_2084_, v___x_2090_, v___y_2086_, v___y_2087_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___redArg___boxed(lean_object* v_x_2093_, lean_object* v_when_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_){
_start:
{
uint8_t v_when_boxed_2098_; lean_object* v_res_2099_; 
v_when_boxed_2098_ = lean_unbox(v_when_2094_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___redArg(v_x_2093_, v_when_boxed_2098_, v___y_2095_, v___y_2096_);
v_res_2099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2099_, 0, _res.v0);
}
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
return v_res_2099_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__1(lean_object* v___x_2100_, lean_object* v_ctx_2101_, lean_object* v_catName_2102_, lean_object* v_constName_2103_, uint8_t v_builtin_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_){
_start:
{
lean_object* v___x_2108_; lean_object* v___f_2109_; uint8_t v___x_2110_; 
v___x_2108_ = lean_box(v_builtin_2104_);
v___f_2109_ = lean_alloc_closure((void*)(l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__0___boxed), 8, 5);
lean_closure_set(v___f_2109_, 0, v___x_2100_);
lean_closure_set(v___f_2109_, 1, v_ctx_2101_);
lean_closure_set(v___f_2109_, 2, v___x_2108_);
lean_closure_set(v___f_2109_, 3, v_constName_2103_);
lean_closure_set(v___f_2109_, 4, v_catName_2102_);
v___x_2110_ = 1;
return l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___redArg(v___f_2109_, v___x_2110_, v___y_2105_, v___y_2106_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__1___boxed(lean_object* v___x_2113_, lean_object* v_ctx_2114_, lean_object* v_catName_2115_, lean_object* v_constName_2116_, lean_object* v_builtin_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_){
_start:
{
uint8_t v_builtin_boxed_2121_; lean_object* v_res_2122_; 
v_builtin_boxed_2121_ = lean_unbox(v_builtin_2117_);
{
struct lean_results_1 _res = l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__1(v___x_2113_, v_ctx_2114_, v_catName_2115_, v_constName_2116_, v_builtin_boxed_2121_, v___y_2118_, v___y_2119_);
v_res_2122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2122_, 0, _res.v0);
}
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
return v_res_2122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_registerParserCompiler___redArg(lean_object* v_ctx_2123_){
_start:
{
lean_object* v___x_2125_; lean_object* v___f_2126_; 
v___x_2125_ = lean_box(1);
v___f_2126_ = lean_alloc_closure((void*)(l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__1___boxed), 8, 2);
lean_closure_set(v___f_2126_, 0, v___x_2125_);
lean_closure_set(v___f_2126_, 1, v_ctx_2123_);
return l_Lean_Parser_registerParserAttributeHook(v___f_2126_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_registerParserCompiler___redArg___boxed(lean_object* v_ctx_2129_, lean_object* v_a_2130_){
_start:
{
lean_object* v_res_2131_; 
{
struct lean_results_1 _res = l_Lean_ParserCompiler_registerParserCompiler___redArg(v_ctx_2129_);
v_res_2131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2131_, 0, _res.v0);
}
return v_res_2131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParserCompiler_registerParserCompiler(lean_object* v_00_u03b1_2132_, lean_object* v_ctx_2133_){
_start:
{
return l_Lean_ParserCompiler_registerParserCompiler___redArg(v_ctx_2133_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParserCompiler_registerParserCompiler___boxed(lean_object* v_00_u03b1_2137_, lean_object* v_ctx_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v_res_2140_; 
{
struct lean_results_1 _res = l_Lean_ParserCompiler_registerParserCompiler(v_00_u03b1_2137_, v_ctx_2138_);
v_res_2140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2140_, 0, _res.v0);
}
return v_res_2140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1(lean_object* v_00_u03b1_2141_, lean_object* v_typeName_2142_, lean_object* v_constName_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_){
_start:
{
return l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___redArg(v_typeName_2142_, v_constName_2143_, v___y_2144_, v___y_2145_);
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1___boxed(lean_object* v_00_u03b1_2149_, lean_object* v_typeName_2150_, lean_object* v_constName_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v_res_2155_; 
{
struct lean_results_1 _res = l_Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1(v_00_u03b1_2149_, v_typeName_2150_, v_constName_2151_, v___y_2152_, v___y_2153_);
v_res_2155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2155_, 0, _res.v0);
}
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
return v_res_2155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5(lean_object* v_00_u03b1_2156_, lean_object* v_x_2157_, uint8_t v_isExporting_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___redArg(v_x_2157_, v_isExporting_2158_, v___y_2159_, v___y_2160_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5___boxed(lean_object* v_00_u03b1_2164_, lean_object* v_x_2165_, lean_object* v_isExporting_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
uint8_t v_isExporting_boxed_2170_; lean_object* v_res_2171_; 
v_isExporting_boxed_2170_ = lean_unbox(v_isExporting_2166_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2_spec__5(v_00_u03b1_2164_, v_x_2165_, v_isExporting_boxed_2170_, v___y_2167_, v___y_2168_);
v_res_2171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2171_, 0, _res.v0);
}
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
return v_res_2171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2(lean_object* v_00_u03b1_2172_, lean_object* v_x_2173_, uint8_t v_when_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___redArg(v_x_2173_, v_when_2174_, v___y_2175_, v___y_2176_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2___boxed(lean_object* v_00_u03b1_2180_, lean_object* v_x_2181_, lean_object* v_when_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_){
_start:
{
uint8_t v_when_boxed_2186_; lean_object* v_res_2187_; 
v_when_boxed_2186_ = lean_unbox(v_when_2182_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_ParserCompiler_registerParserCompiler_spec__2(v_00_u03b1_2180_, v_x_2181_, v_when_boxed_2186_, v___y_2183_, v___y_2184_);
v_res_2187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2187_, 0, _res.v0);
}
lean_dec(v___y_2184_);
lean_dec_ref(v___y_2183_);
return v_res_2187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0(lean_object* v_00_u03b1_2188_, lean_object* v_constName_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___redArg(v_constName_2189_, v___y_2190_, v___y_2191_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2195_, lean_object* v_constName_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v_res_2200_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0(v_00_u03b1_2195_, v_constName_2196_, v___y_2197_, v___y_2198_);
v_res_2200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2200_, 0, _res.v0);
}
lean_dec(v___y_2198_);
lean_dec_ref(v___y_2197_);
return v_res_2200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2(lean_object* v_00_u03b1_2201_, lean_object* v_x_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
return l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___redArg(v_x_2202_, v___y_2203_, v___y_2204_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2208_, lean_object* v_x_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v_res_2213_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2(v_00_u03b1_2208_, v_x_2209_, v___y_2210_, v___y_2211_);
v_res_2213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2213_, 0, _res.v0);
}
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
return v_res_2213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7(lean_object* v_00_u03b1_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_){
_start:
{
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7___boxed(lean_object* v_00_u03b1_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_){
_start:
{
lean_object* v_res_2224_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3_spec__7(v_00_u03b1_2220_, v___y_2221_, v___y_2222_);
v_res_2224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2224_, 0, _res.v0);
}
lean_dec(v___y_2222_);
lean_dec_ref(v___y_2221_);
return v_res_2224_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3(lean_object* v_00_u03b1_2225_, lean_object* v_constName_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_){
_start:
{
return l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___redArg(v_constName_2226_, v___y_2227_, v___y_2228_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3___boxed(lean_object* v_00_u03b1_2232_, lean_object* v_constName_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_){
_start:
{
lean_object* v_res_2237_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__3(v_00_u03b1_2232_, v_constName_2233_, v___y_2234_, v___y_2235_);
v_res_2237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2237_, 0, _res.v0);
}
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
return v_res_2237_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2238_, lean_object* v_ref_2239_, lean_object* v_constName_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___redArg(v_ref_2239_, v_constName_2240_, v___y_2241_, v___y_2242_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2246_, lean_object* v_ref_2247_, lean_object* v_constName_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v_res_2252_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1(v_00_u03b1_2246_, v_ref_2247_, v_constName_2248_, v___y_2249_, v___y_2250_);
v_res_2252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2252_, 0, _res.v0);
}
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
lean_dec(v_ref_2247_);
return v_res_2252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_2253_, lean_object* v_msg_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_){
_start:
{
return l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___redArg(v_msg_2254_, v___y_2255_, v___y_2256_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_2260_, lean_object* v_msg_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_){
_start:
{
lean_object* v_res_2265_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00Lean_ParserCompiler_registerParserCompiler_spec__1_spec__2_spec__4(v_00_u03b1_2260_, v_msg_2261_, v___y_2262_, v___y_2263_);
v_res_2265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2265_, 0, _res.v0);
}
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
return v_res_2265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b1_2266_, lean_object* v_ref_2267_, lean_object* v_msg_2268_, lean_object* v_declHint_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___redArg(v_ref_2267_, v_msg_2268_, v_declHint_2269_, v___y_2270_, v___y_2271_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03b1_2275_, lean_object* v_ref_2276_, lean_object* v_msg_2277_, lean_object* v_declHint_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_){
_start:
{
lean_object* v_res_2282_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5(v_00_u03b1_2275_, v_ref_2276_, v_msg_2277_, v_declHint_2278_, v___y_2279_, v___y_2280_);
v_res_2282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2282_, 0, _res.v0);
}
lean_dec(v___y_2280_);
lean_dec_ref(v___y_2279_);
lean_dec(v_ref_2276_);
return v_res_2282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13(lean_object* v_msg_2283_, lean_object* v_declHint_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___redArg(v_msg_2283_, v_declHint_2284_, v___y_2286_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13___boxed(lean_object* v_msg_2290_, lean_object* v_declHint_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_){
_start:
{
lean_object* v_res_2295_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__10_spec__13(v_msg_2290_, v_declHint_2291_, v___y_2292_, v___y_2293_);
v_res_2295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2295_, 0, _res.v0);
}
lean_dec(v___y_2293_);
lean_dec_ref(v___y_2292_);
return v_res_2295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11(lean_object* v_00_u03b1_2296_, lean_object* v_ref_2297_, lean_object* v_msg_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___redArg(v_ref_2297_, v_msg_2298_, v___y_2299_, v___y_2300_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11___boxed(lean_object* v_00_u03b1_2304_, lean_object* v_ref_2305_, lean_object* v_msg_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_){
_start:
{
lean_object* v_res_2310_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_ParserCompiler_registerParserCompiler_spec__0_spec__0_spec__1_spec__5_spec__11(v_00_u03b1_2304_, v_ref_2305_, v_msg_2306_, v___y_2307_, v___y_2308_);
v_res_2310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2310_, 0, _res.v0);
}
lean_dec(v___y_2308_);
lean_dec_ref(v___y_2307_);
lean_dec(v_ref_2305_);
return v_res_2310_;
}
}
lean_object* runtime_initialize_Lean_Meta_ReduceEval(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_KeyedDeclsAttribute(uint8_t builtin);
lean_object* runtime_initialize_Lean_ParserCompiler_Attribute(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Extension(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_ParserCompiler(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_ReduceEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_KeyedDeclsAttribute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ParserCompiler_Attribute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_ParserCompiler(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_ReduceEval(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Lean_KeyedDeclsAttribute(uint8_t builtin);
lean_object* initialize_Lean_ParserCompiler_Attribute(uint8_t builtin);
lean_object* initialize_Lean_Parser_Extension(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_ParserCompiler(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_ReduceEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_KeyedDeclsAttribute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ParserCompiler_Attribute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ParserCompiler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_ParserCompiler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_ParserCompiler(builtin);
}
#ifdef __cplusplus
}
#endif
